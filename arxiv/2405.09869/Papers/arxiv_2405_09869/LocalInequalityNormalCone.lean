module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09869.Defs
public import Papers.arxiv_2405_09869.ProblemDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Inequality Normal Cone and Weak-Pareto KKT Rules for `arXiv:2405.09869`

Formalizes the local normal-cone inclusion for finitely many locally Lipschitz inequality
constraints (`[Mordukhovich2006, Corollary 4.36]`, used at `main.tex:420-423`) and the local
KKT multiplier rule for weak Pareto minimizers (`[Mordukhovich2018, Corollary 6.6]`, used at
`main.tex:574-578`) directly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_09869.innerLimitingNormalCone_ineqSet_subset_with_slack`:
  `N_C(x̄) ⊆ pos {∂g_j(x̄)}` with complementary slackness `g_j(x̄) < 0 → β_j = 0`.
- `Papers.arxiv_2405_09869.innerLimitingNormalCone_ineqSet_subset`:
  `N_C(x̄) ⊆ posFamily (fun j ↦ ∂g_j(x̄))` (`[Mordukhovich2006, Corollary 4.36]`).
- `Papers.arxiv_2405_09869.local_weakPareto_kkt_of_cq`:
  local weak-Pareto KKT system with unit total multiplier sum
  (`∑ α_i + ∑ β_j = 1`, `[Mordukhovich2018, Corollary 6.6]`).

## Source correspondence

- `main.tex:420-423`: `innerLimitingNormalCone_ineqSet_subset`.
- `main.tex:574-578`: `local_weakPareto_kkt_of_cq`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

section LocalInequalityNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma mem_finset_sum_set_iff' {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (S : ι → Set M) (x : M) :
    x ∈ ∑ i ∈ s, S i ↔ ∃ a : ι → M, (∀ i ∈ s, a i ∈ S i) ∧ ∑ i ∈ s, a i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const]
    exact eq_comm
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih v).1 hv
      refine ⟨fun i ↦ if i = b then u else a i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hu
        · have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simpa [hne] using ha i hit
      · rw [Finset.sum_insert hb]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hit ↦ by
          have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simp [hne]
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.sum_insert hb]
      exact ⟨a b, ha b (Finset.mem_insert_self b t), ∑ i ∈ t, a i,
        (ih _).2 ⟨a, fun i hit ↦ ha i (Finset.mem_insert_of_mem hit), rfl⟩, rfl⟩

omit [FiniteDimensional ℝ H] in
private lemma tendsto_finset_sum_loc {ι M α : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simpa [Finset.sum_insert hb] using
      (hf b (Finset.mem_insert_self b t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma isLocallyLipschitzAt_const_mul' (c : ℝ) {f : H → ℝ} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ c * f z) xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  calc |c * f y - c * f z| = |c| * |f y - f z| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := by ring

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma continuousAt_of_isLocallyLipschitzAt {f : H → ℝ} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) : ContinuousAt f xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min δ₀ (ε / (K + 1)), lt_min hδ₀ (by positivity), fun {b} hx ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound := hlip b (hball (Metric.mem_ball.2 (lt_of_lt_of_le hx (min_le_left _ _))))
    xBar (mem_of_mem_nhds hU)
  rw [← dist_eq_norm] at hbound
  have h1 : K * dist b xBar ≤ K * (ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left (lt_of_lt_of_le hx (min_le_right _ _)).le hK
  have h2 : K * (ε / (K + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

omit [FiniteDimensional ℝ H] in
private lemma mem_innerLimitingSubdiff_of_tendsto {f : H → ℝ} {xBar u : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar)
    {y v : ℕ → H} (hv_mem : ∀ k, v k ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (f z : EReal)) (y k))
    (hy : Tendsto y atTop (𝓝 xBar)) (hv : Tendsto v atTop (𝓝 u)) :
    u ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  have hval : Tendsto (fun k ↦ ((f (y k) : EReal)).toReal) atTop
      (𝓝 ((f xBar : EReal)).toReal) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      (continuousAt_of_isLocallyLipschitzAt hf).tendsto.comp hy
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (fun k ↦ (VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 (hv_mem k)) hy hval
    ((innerSL ℝ).continuous.tendsto u |>.comp hv)

omit [FiniteDimensional ℝ H] in
private lemma innerLimitingSubdiff_const_zero (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun _ : H ↦ ((0 : ℝ) : EReal)) x = {0} := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (contDiffAt_const (c := (0 : ℝ))),
    Set.mem_singleton_iff, Set.mem_singleton_iff, fderiv_const_apply, ← map_zero (innerSL ℝ)]
  exact innerSL_inj

private lemma norm_le_of_ball_lipschitz {L : ℝ} (hL : 0 ≤ L) {f : H → ℝ} {U : Set H} {x v : H}
    (hU : U ∈ 𝓝 x) (hlip : ∀ a ∈ U, ∀ b ∈ U, |f a - f b| ≤ L * ‖a - b‖)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖v‖ ≤ L := by
  have hwith : VariationalAnalysis.IsLocallyLipschitzWithAt L f x := ⟨hL, U, hU, hlip⟩
  have hclarke : v ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      hwith.isLocallyLipschitzAt]
    exact subset_convexHull ℝ _ hv
  exact hwith.norm_le_of_mem_clarkeGradSubdiff hclarke

private lemma local_cq_ball_of_local_cq {p : ℕ} {g : Fin p → H → ℝ} {L r : ℝ}
    {xCenter : H} (hL : 0 ≤ L) (hr : 0 < r)
    (hlip : ∀ j, ∀ a ∈ Metric.ball xCenter r, ∀ b ∈ Metric.ball xCenter r,
      |g j a - g j b| ≤ L * ‖a - b‖)
    (hcq : ∀ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j xCenter < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xCenter) →
      ∑ j, beta j • v j = 0 → ∀ j, beta j = 0) :
    ∃ r₁ > (0 : ℝ), r₁ ≤ r / 2 ∧ ∀ y ∈ ineqSet g ∩ Metric.ball xCenter r₁,
      ∀ (beta : Fin p → ℝ) (v : Fin p → H),
        (∀ j, 0 ≤ beta j) → (∀ j, g j y < 0 → beta j = 0) →
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) y) →
        ∑ j, beta j • v j = 0 → ∀ j, beta j = 0 := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ y ∈ ineqSet g ∩ Metric.ball xCenter (min (r / 2) ((1 : ℝ) / ((k : ℝ) + 1))),
      ∃ (beta : Fin p → ℝ) (v : Fin p → H),
        (∀ j, 0 ≤ beta j) ∧ (∀ j, g j y < 0 → beta j = 0) ∧
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) y) ∧
        ∑ j, beta j • v j = 0 ∧ ∃ j₀, beta j₀ ≠ 0 := fun k ↦
    hno (min (r / 2) ((1 : ℝ) / ((k : ℝ) + 1))) (lt_min (half_pos hr) (by positivity))
      (min_le_left _ _)
  choose y hy beta v hnn hslack hv hsum hj₀ using hex
  let B : ℕ → ℝ := fun k ↦ ∑ j, beta k j
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by
    obtain ⟨j₀, hj₀_ne⟩ := hj₀ k
    have hj₀_pos : 0 < beta k j₀ := lt_of_le_of_ne (hnn k j₀) (Ne.symm hj₀_ne)
    exact lt_of_lt_of_le hj₀_pos
      (Finset.single_le_sum (fun j _ ↦ hnn k j) (Finset.mem_univ j₀))
  let beta' : ℕ → Fin p → ℝ := fun k j ↦ (B k)⁻¹ * beta k j
  have hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} := by
    intro k j
    have hnn_j : 0 ≤ beta' k j := mul_nonneg (inv_nonneg.2 (hB_pos k).le) (hnn k j)
    refine ⟨hnn_j, ?_⟩
    have hle : beta k j ≤ B k := Finset.single_le_sum (fun i _ ↦ hnn k i) (Finset.mem_univ j)
    calc (B k)⁻¹ * beta k j ≤ (B k)⁻¹ * B k :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hB_pos k).le)
      _ = 1 := inv_mul_cancel₀ (hB_pos k).ne'
  have hv_mem : ∀ k : ℕ, v k ∈ {u : Fin p → H | ∀ j, u j ∈ Metric.closedBall (0 : H) L} := by
    intro k j
    rw [mem_closedBall_zero_iff]
    have hy_ball : y k ∈ Metric.ball xCenter r :=
      Metric.ball_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)).le (hy k).2
    exact norm_le_of_ball_lipschitz hL (Metric.isOpen_ball.mem_nhds hy_ball) (hlip j) (hv k j)
  obtain ⟨beta₀, hbeta₀_mem, φ₁, hφ₁_mono, hbeta_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      hbeta'_mem
  obtain ⟨v₀, _, φ₂, hφ₂_mono, hv_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L).tendsto_subseq
      (fun k ↦ hv_mem (φ₁ k))
  let ρ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hρ_mono : StrictMono ρ := hφ₁_mono.comp hφ₂_mono
  have hy_lim : Tendsto (y ∘ ρ) atTop (𝓝 xCenter) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hρ_mono.tendsto_atTop)
    have hd := (hy (ρ k)).2
    rw [Metric.mem_ball] at hd
    exact hd.le.trans (min_le_right _ _)
  have hbeta_lim_j : ∀ j, Tendsto (fun k ↦ beta' (ρ k) j) atTop (𝓝 (beta₀ j)) := fun j ↦
    ((continuous_apply j).tendsto beta₀).comp (hbeta_lim.comp hφ₂_mono.tendsto_atTop)
  have hv_lim_j : ∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j)) := fun j ↦
    ((continuous_apply j).tendsto v₀).comp hv_lim
  have hg_lip : ∀ j, VariationalAnalysis.IsLocallyLipschitzAt (g j) xCenter := fun j ↦
    ⟨L, hL, Metric.ball xCenter r, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr), hlip j⟩
  have hv₀_mem : ∀ j, v₀ j ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (g j z : EReal)) xCenter := fun j ↦
    mem_innerLimitingSubdiff_of_tendsto (hg_lip j) (fun k ↦ hv (ρ k) j) hy_lim (hv_lim_j j)
  have hslack₀ : ∀ j, g j xCenter < 0 → beta₀ j = 0 := fun j hj ↦ by
    have hcont := (continuousAt_of_isLocallyLipschitzAt (hg_lip j)).tendsto.comp hy_lim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hcont.eventually (Iio_mem_nhds hj))
    have hzero : ∀ k ≥ N, beta' (ρ k) j = 0 := fun k hk ↦ by
      dsimp [beta']
      rw [hslack (ρ k) j (hN k hk), mul_zero]
    exact tendsto_nhds_unique (hbeta_lim_j j) (tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨N, fun k hk ↦ (hzero k hk).symm⟩))
  have hsum₀ : ∑ j, beta₀ j • v₀ j = 0 := by
    have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦
      (hbeta_lim_j j).smul (hv_lim_j j)
    have hzero : (fun k ↦ ∑ j, beta' (ρ k) j • v (ρ k) j) = fun _ ↦ 0 := funext fun k ↦ by
      have heq : ∑ j, beta' (ρ k) j • v (ρ k) j =
          (B (ρ k))⁻¹ • ∑ j, beta (ρ k) j • v (ρ k) j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [beta']
        rw [smul_smul]
      rw [heq, hsum (ρ k), smul_zero]
    rw [hzero] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hbeta₀_sum : ∑ j, beta₀ j = 1 := by
    have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦ hbeta_lim_j j
    have hone : (fun k ↦ ∑ j, beta' (ρ k) j) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      dsimp [beta']
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (hB_pos (ρ k)).ne'
    rw [hone] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hall0 := hcq beta₀ v₀ (fun j ↦ (hbeta₀_mem j).1) hslack₀ hv₀_mem hsum₀
  simp [hall0] at hbeta₀_sum

private lemma frechet_ineqSet_approx {p : ℕ} {g : Fin p → H → ℝ} {L r : ℝ}
    {xCenter : H} (hL : 0 ≤ L) (hr : 0 < r)
    (hlip : ∀ j, ∀ a ∈ Metric.ball xCenter r, ∀ b ∈ Metric.ball xCenter r,
      |g j a - g j b| ≤ L * ‖a - b‖)
    {y w : H} (hyC : y ∈ ineqSet g) (hy_ball : y ∈ Metric.ball xCenter (r / 2))
    (hw : w ∈ VariationalAnalysis.innerFrechetNormalCone (ineqSet g) y)
    (hcq_y : ∀ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j y < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) y) →
      ∑ j, beta j • v j = 0 → ∀ j, beta j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z e : H) (beta : Fin p → ℝ) (v : Fin p → H),
      z ∈ ineqSet g ∧ ‖z - y‖ < ε ∧ ‖e‖ ≤ ε ∧
      (∀ j, 0 ≤ beta j) ∧ (∀ j, g j z < 0 → beta j = 0) ∧
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z' ↦ (g j z' : EReal)) z) ∧
      w - e = ∑ j, beta j • v j := by
  obtain ⟨_, hball⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hw
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := hball (ε / 2) (half_pos hε)
  let δ : ℝ := min (min (δ₁ / 2) (r / 4)) (ε / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (by positivity)) (half_pos hε)
  have hδ_lt_δ₁ : δ < δ₁ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hδ_ball_sub : Metric.closedBall y δ ⊆ Metric.ball xCenter r := fun a ha ↦ by
    rw [Metric.mem_closedBall] at ha
    rw [Metric.mem_ball]
    have hyx : dist y xCenter < r / 2 := hy_ball
    have hδr : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [dist_triangle a y xCenter]
  let h : Option (Fin p) → H → ℝ := fun a z ↦ Option.elim a (0 : ℝ) (fun j ↦ g j z)
  let G : H → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ h a z)
  have hG_nonneg : ∀ z, 0 ≤ G z := fun z ↦
    (le_rfl : (0 : ℝ) ≤ h none z).trans (Finset.le_sup' (fun a ↦ h a z) (Finset.mem_univ none))
  have hG_eq_zero_iff : ∀ z, G z = 0 ↔ z ∈ ineqSet g := fun z ↦ by
    refine ⟨fun h0 j ↦ ?_, fun hz ↦ le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (hG_nonneg z)⟩
    · have hle : g j z ≤ G z := Finset.le_sup' (fun a ↦ h a z) (Finset.mem_univ (some j))
      linarith
    · cases a with
      | none => exact le_rfl
      | some j => exact hz j
  have hh_lip_ball : ∀ a : Option (Fin p), ∀ u₁ ∈ Metric.ball xCenter r,
      ∀ u₂ ∈ Metric.ball xCenter r, |h a u₁ - h a u₂| ≤ L * ‖u₁ - u₂‖ := by
    intro a u₁ hu₁ u₂ hu₂
    cases a with
    | none =>
      change |0 - 0| ≤ L * ‖u₁ - u₂‖
      rw [sub_self, abs_zero]
      exact mul_nonneg hL (norm_nonneg _)
    | some j => exact hlip j u₁ hu₁ u₂ hu₂
  have hG_lip_ball : ∀ u₁ ∈ Metric.ball xCenter r, ∀ u₂ ∈ Metric.ball xCenter r,
      |G u₁ - G u₂| ≤ L * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hside : ∀ a b : H, a ∈ Metric.ball xCenter r → b ∈ Metric.ball xCenter r →
        G a - G b ≤ L * ‖a - b‖ := fun a b ha hb ↦ by
      have hsup : G a ≤ G b + L * ‖a - b‖ := Finset.sup'_le _ _ fun i _ ↦ by
        have h1 := (abs_le.1 (hh_lip_ball i a ha b hb)).2
        have h2 := Finset.le_sup' (fun j ↦ h j b) (Finset.mem_univ i)
        linarith
      linarith
    exact abs_le.2 ⟨by have h := hside u₂ u₁ hu₂ hu₁; rw [norm_sub_rev] at h; linarith,
      hside u₁ u₂ hu₁ hu₂⟩
  have hG_cont : ContinuousOn G (Metric.closedBall y δ) := by
    rw [Metric.continuousOn_iff]
    intro a ha ε' hε'
    refine ⟨ε' / (L + 1), by positivity, fun b hb hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hG_lip_ball b (hδ_ball_sub hb) a (hδ_ball_sub ha)
    rw [← dist_eq_norm] at h1
    have h2 : L * dist b a ≤ L * (ε' / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    have h3 : L * (ε' / (L + 1)) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  let K : Set H := Metric.closedBall y δ
  have hK_ne : K.Nonempty := ⟨y, Metric.mem_closedBall_self hδ.le⟩
  have hK_cpt : IsCompact K := isCompact_closedBall y δ
  let φ : ℕ → H → ℝ := fun n z ↦ -⟪w, z - y⟫_ℝ + (3 * ε / 4) * ‖z - y‖ + ((n : ℝ) + 1) * G z
  have hφ_cont : ∀ n : ℕ, ContinuousOn (φ n) K := fun n ↦ by
    have h1 : Continuous (fun z : H ↦ -⟪w, z - y⟫_ℝ + (3 * ε / 4) * ‖z - y‖) :=
      ((innerSL ℝ w).continuous.comp (continuous_id.sub continuous_const)).neg.add
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    exact h1.continuousOn.add (continuousOn_const.mul hG_cont)
  have hex_min : ∀ n : ℕ, ∃ z ∈ K, IsMinOn (φ n) K z := fun n ↦
    hK_cpt.exists_isMinOn hK_ne (hφ_cont n)
  choose z hzK hz_min using hex_min
  have hφ_le_0 : ∀ n : ℕ, φ n (z n) ≤ 0 := fun n ↦ by
    have h1 := hz_min n (Metric.mem_closedBall_self hδ.le)
    simpa [φ, (hG_eq_zero_iff y).2 hyC] using h1
  have hG_lim : Tendsto (fun n ↦ G (z n)) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, G (z n) ≤ (‖w‖ * δ) / ((n : ℝ) + 1) := fun n ↦ by
      have h1 := hφ_le_0 n
      have hdist : ‖z n - y‖ ≤ δ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hzK n
      have hinner : -⟪w, z n - y⟫_ℝ ≥ -(‖w‖ * δ) := by
        have hcs : |⟪w, z n - y⟫_ℝ| ≤ ‖w‖ * ‖z n - y‖ := abs_real_inner_le_norm _ _
        have hle1 := (abs_le.1 hcs).2
        nlinarith [norm_nonneg w]
      have hn : 0 ≤ (3 * ε / 4) * ‖z n - y‖ := mul_nonneg (by positivity) (norm_nonneg _)
      have hprod : ((n : ℝ) + 1) * G (z n) ≤ ‖w‖ * δ := by dsimp [φ] at h1; linarith
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 hprod
    refine squeeze_zero (fun n ↦ hG_nonneg (z n)) hle ?_
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := ‖w‖ * δ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto z atTop (𝓝 y) := by
    by_contra hno
    rw [Metric.tendsto_atTop] at hno
    push Not at hno
    obtain ⟨s, hs, hfreq⟩ := hno
    have hex_sub : ∀ k : ℕ, ∃ m ≥ k, s ≤ dist (z m) y := hfreq
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
      fun _ prev ↦ Classical.choose (hex_sub (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
      have hge := (Classical.choose_spec (hex_sub (ψ k + 1))).1
      change ψ k < Classical.choose (hex_sub (ψ k + 1))
      omega
    have hψ_dist : ∀ k : ℕ, s ≤ dist (z (ψ k)) y := fun k ↦ by
      cases k with
      | zero => dsimp [ψ]; exact (Classical.choose_spec (hex_sub 0)).2
      | succ k => exact (Classical.choose_spec (hex_sub (ψ k + 1))).2
    obtain ⟨zBar, hzBar_K, φ_sub, hφ_mono, hzBar_lim⟩ :=
      hK_cpt.tendsto_subseq (fun k ↦ hzK (ψ k))
    have hzBar_dist : s ≤ ‖zBar - y‖ := by
      have hdist_lim : Tendsto (fun k ↦ dist (z (ψ (φ_sub k))) y) atTop (𝓝 (dist zBar y)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hzBar_lim
      rw [← dist_eq_norm]
      exact ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hψ_dist (φ_sub k))
    have hGzBar : G zBar = 0 := by
      have h1 : Tendsto (fun k ↦ G (z (ψ (φ_sub k)))) atTop (𝓝 (G zBar)) :=
        (hG_cont.continuousWithinAt hzBar_K).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hzBar_lim, Eventually.of_forall fun k ↦ hzK (ψ (φ_sub k))⟩)
      exact tendsto_nhds_unique h1 (hG_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    have hzBar_C : zBar ∈ ineqSet g := (hG_eq_zero_iff zBar).1 hGzBar
    have hzBar_δ₁ : ‖zBar - y‖ < δ₁ := by
      have h1 : dist zBar y ≤ δ := hzBar_K
      rw [dist_eq_norm] at h1
      exact h1.trans_lt hδ_lt_δ₁
    have hw_ineq : ⟪w, zBar - y⟫_ℝ ≤ (ε / 2) * ‖zBar - y‖ :=
      hδ₁_ball zBar hzBar_C hzBar_δ₁
    have hneg_lim : -⟪w, zBar - y⟫_ℝ + (3 * ε / 4) * ‖zBar - y‖ ≤ 0 := by
      have hcont_lin : Continuous (fun u : H ↦ -⟪w, u - y⟫_ℝ + (3 * ε / 4) * ‖u - y‖) :=
        ((innerSL ℝ w).continuous.comp (continuous_id.sub continuous_const)).neg.add
          (continuous_const.mul (continuous_id.sub continuous_const).norm)
      refine le_of_tendsto (hcont_lin.continuousAt.tendsto.comp hzBar_lim)
        (Eventually.of_forall fun k ↦ ?_)
      have h1 := hφ_le_0 (ψ (φ_sub k))
      dsimp [φ] at h1
      change -⟪w, z (ψ (φ_sub k)) - y⟫_ℝ + (3 * ε / 4) * ‖z (ψ (φ_sub k)) - y‖ ≤ 0
      linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (ψ (φ_sub k))) zero_le_one)
        (hG_nonneg (z (ψ (φ_sub k))))]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hz_lim.eventually (Metric.ball_mem_nhds y hδ))
  have hsub_n : ∀ n ≥ N₀, ∃ (e : H) (α : Option (Fin p) → ℝ) (u : Fin p → H),
      ‖e‖ ≤ 3 * ε / 4 ∧
      (∀ a, 0 ≤ α a) ∧ ∑ a, α a = 1 ∧
      (∀ a, α a * (h a (z n) - G (z n)) = 0) ∧
      (∀ j, u j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z' ↦ (g j z' : EReal)) (z n)) ∧
      (∀ j, ‖u j‖ ≤ L) ∧
      w - e = ((n : ℝ) + 1) • ∑ j : Fin p, α (some j) • u j := by
    intro n hn
    have hzn_ball : z n ∈ Metric.ball y δ := hN₀ n hn
    have hzn_big : z n ∈ Metric.ball xCenter r :=
      hδ_ball_sub (Metric.ball_subset_closedBall hzn_ball)
    have hloc_min : IsLocalMin (fun u : H ↦ ((φ n u : ℝ) : EReal)) (z n) := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Metric.isOpen_ball.mem_nhds hzn_ball] with u hu
      exact EReal.coe_le_coe_iff.2 (hz_min n (Metric.ball_subset_closedBall hu))
    have h0_lim : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun u : H ↦ ((φ n u : ℝ) : EReal)) (z n) := by
      have hfer := @lemma22_fermatRule H _ _ (fun u : H ↦ ((φ n u : ℝ) : EReal)) (z n)
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hloc_min
      exact hfer.2 hfer.1
    let fLin : H → ℝ := fun u ↦ -⟪w, u - y⟫_ℝ
    let fRest : H → ℝ := fun u ↦ (3 * ε / 4) * ‖u - y‖ + ((n : ℝ) + 1) * G u
    have hfLin_eq : fLin = fun u ↦ -(innerSL ℝ w u) + ⟪w, y⟫_ℝ := funext fun u ↦ by
      dsimp [fLin]
      simp only [inner_sub_right, neg_sub]
      ring
    have hfLin_fderiv : HasFDerivAt fLin (innerSL ℝ (-w)) (z n) := by
      rw [hfLin_eq]
      have h1 := ((innerSL ℝ w).hasFDerivAt (x := z n)).neg.add_const (⟪w, y⟫_ℝ)
      exact h1.congr_fderiv (by ext v; simp)
    have hfLin_cd : ContDiffAt ℝ 1 fLin (z n) := by
      rw [hfLin_eq]
      exact ((innerSL ℝ w).contDiff.neg.add contDiff_const).contDiffAt
    have hφ_split : (fun u : H ↦ ((φ n u : ℝ) : EReal)) =
        fun u ↦ (fRest u : EReal) + (fLin u : EReal) := funext fun u ↦ by
      rw [← EReal.coe_add]
      congr 1
      dsimp [φ, fLin, fRest]
      ring
    rw [hφ_split, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hfLin_cd,
      hfLin_fderiv.fderiv] at h0_lim
    have hw_rest : w ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun u : H ↦ ((fRest u : ℝ) : EReal)) (z n) := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
      have heq : innerSL ℝ w = 0 - innerSL ℝ (-w) := by ext v; simp
      rw [heq, ← map_zero (innerSL ℝ)]
      exact h0_lim
    let pairF : Bool → H → ℝ := fun b u ↦ bif b then (3 * ε / 4) * ‖u - y‖ else ((n : ℝ) + 1) * G u
    have hnorm_lip : VariationalAnalysis.IsLocallyLipschitzAt (fun u : H ↦ (3 * ε / 4) * ‖u - y‖)
        (z n) :=
      ⟨3 * ε / 4, by positivity, Set.univ, Filter.univ_mem, fun u₁ _ u₂ _ ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * ε / 4)]
        have hsub : ‖(u₁ - y) - (u₂ - y)‖ = ‖u₁ - u₂‖ := by rw [sub_sub_sub_cancel_right]
        exact mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le (u₁ - y) (u₂ - y)).trans_eq hsub) (by positivity)⟩
    have hG_loc : VariationalAnalysis.IsLocallyLipschitzAt G (z n) :=
      ⟨L, hL, Metric.ball xCenter r, Metric.isOpen_ball.mem_nhds hzn_big, hG_lip_ball⟩
    have hpair_lip : ∀ b ∈ (Finset.univ : Finset Bool),
        VariationalAnalysis.IsLocallyLipschitzAt (pairF b) (z n) := fun b _ ↦ by
      cases b
      · simpa [pairF] using isLocallyLipschitzAt_const_mul' ((n : ℝ) + 1) hG_loc
      · simpa [pairF] using hnorm_lip
    have hfRest_sum : (fun u : H ↦ ((fRest u : ℝ) : EReal)) =
        fun u ↦ ((∑ b : Bool, pairF b u : ℝ) : EReal) := funext fun u ↦ by
      rw [Fintype.sum_bool]
      rfl
    rw [hfRest_sum] at hw_rest
    have hw_sum := VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
      Finset.univ hpair_lip hw_rest
    rw [Fintype.sum_bool] at hw_sum
    obtain ⟨e, he_mem, d, hd_mem, hed⟩ := hw_sum
    simp only [pairF, Bool.cond_true, Bool.cond_false] at he_mem hd_mem
    have he_norm : ‖e‖ ≤ 3 * ε / 4 :=
      norm_le_of_ball_lipschitz (by positivity) Filter.univ_mem
        (fun u₁ _ u₂ _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * ε / 4)]
          have hsub : ‖(u₁ - y) - (u₂ - y)‖ = ‖u₁ - u₂‖ := by rw [sub_sub_sub_cancel_right]
          exact mul_le_mul_of_nonneg_left
            ((abs_norm_sub_norm_le (u₁ - y) (u₂ - y)).trans_eq hsub) (by positivity)) he_mem
    rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)
      hG_loc] at hd_mem
    obtain ⟨d₀, hd₀_mem, hd_eq⟩ := hd_mem
    have hh_loc : ∀ a : Option (Fin p), VariationalAnalysis.IsLocallyLipschitzAt (h a) (z n) :=
      fun a ↦ ⟨L, hL, Metric.ball xCenter r, Metric.isOpen_ball.mem_nhds hzn_big, hh_lip_ball a⟩
    obtain ⟨α, hα_mem, hd₀_w⟩ := Set.mem_iUnion₂.1
      (VariationalAnalysis.innerLimitingSubdiff_sup'_subset hh_loc hd₀_mem)
    rcases hα_mem with ⟨hα_nn, hα_sum, hα_slack⟩
    have hprod_lip : ∀ a ∈ (Finset.univ : Finset (Option (Fin p))),
        VariationalAnalysis.IsLocallyLipschitzAt (fun u ↦ α a * h a u) (z n) := fun a _ ↦
      isLocallyLipschitzAt_const_mul' (α a) (hh_loc a)
    have hd₀_sum := VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
      Finset.univ hprod_lip hd₀_w
    obtain ⟨q, hq_mem, hq_sum⟩ := (mem_finset_sum_set_iff' Finset.univ _ d₀).1 hd₀_sum
    have hq_ex : ∀ a : Option (Fin p),
        ∃ v₀ ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (h a u : EReal)) (z n),
          α a • v₀ = q a := fun a ↦ by
      have ha := hq_mem a (Finset.mem_univ a)
      rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg (hα_nn a) (hh_loc a)] at ha
      exact ha
    choose vFull hvFull_mem hvFull_eq using hq_ex
    have hvNone0 : vFull none = 0 := by
      have h1 := hvFull_mem none
      rw [show (fun u ↦ (h none u : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
        innerLimitingSubdiff_const_zero] at h1
      exact h1
    let u : Fin p → H := fun j ↦ vFull (some j)
    have hu_mem : ∀ j, u j ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z' ↦ (g j z' : EReal)) (z n) := fun j ↦ hvFull_mem (some j)
    have hu_norm : ∀ j, ‖u j‖ ≤ L := fun j ↦
      norm_le_of_ball_lipschitz hL (Metric.isOpen_ball.mem_nhds hzn_big) (hlip j) (hu_mem j)
    have hd_repr : d = ((n : ℝ) + 1) • ∑ j : Fin p, α (some j) • u j := by
      rw [← hd_eq, ← hq_sum, Fintype.sum_option, ← hvFull_eq none, hvNone0, smul_zero, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (hvFull_eq (some j)).symm
    refine ⟨e, α, u, he_norm, hα_nn, hα_sum, hα_slack, hu_mem, hu_norm, ?_⟩
    have hwe : w - e = d := (eq_sub_of_add_eq' hed).symm
    rw [hwe, hd_repr]
  have hex_feas : ∃ n ≥ N₀, z n ∈ ineqSet g := by
    by_contra hno
    push Not at hno
    have hpick : ∀ k : ℕ, ∃ (e : H) (α : Option (Fin p) → ℝ) (u : Fin p → H),
        ‖e‖ ≤ 3 * ε / 4 ∧ (∀ a, 0 ≤ α a) ∧ ∑ a, α a = 1 ∧
        (∀ a, α a * (h a (z (N₀ + k)) - G (z (N₀ + k))) = 0) ∧
        (∀ j, u j ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z' ↦ (g j z' : EReal)) (z (N₀ + k))) ∧
        (∀ j, ‖u j‖ ≤ L) ∧
        w - e = ((N₀ + k : ℕ) + (1 : ℝ)) •
          ∑ j : Fin p, α (some j) • u j := fun k ↦ by
      simpa [Nat.cast_add] using hsub_n (N₀ + k) (Nat.le_add_right N₀ k)
    choose e α u he_norm hα_nn hα_sum hα_slack hu_mem hu_norm hwe using hpick
    have hα_none0 : ∀ k : ℕ, α k none = 0 := fun k ↦ by
      have hnot := hno (N₀ + k) (Nat.le_add_right N₀ k)
      have hG_pos : 0 < G (z (N₀ + k)) :=
        lt_of_le_of_ne (hG_nonneg _) (Ne.symm (mt (hG_eq_zero_iff _).1 hnot))
      have hdiff : h none (z (N₀ + k)) - G (z (N₀ + k)) ≠ 0 := by
        change 0 - G (z (N₀ + k)) ≠ 0
        linarith
      exact (mul_eq_zero.1 (hα_slack k none)).resolve_right hdiff
    have hα_some_sum : ∀ k : ℕ, ∑ j : Fin p, α k (some j) = 1 := fun k ↦ by
      have h1 := hα_sum k
      rw [Fintype.sum_option, hα_none0 k, zero_add] at h1
      exact h1
    let α' : ℕ → Fin p → ℝ := fun k j ↦ α k (some j)
    have hα'_mem : ∀ k : ℕ, α' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} := fun k j ↦ by
      refine ⟨hα_nn k (some j), ?_⟩
      rw [← hα_some_sum k]
      exact Finset.single_le_sum (fun i _ ↦ hα_nn k (some i)) (Finset.mem_univ j)
    have hu_ball_mem : ∀ k : ℕ, u k ∈ {v : Fin p → H | ∀ j, v j ∈ Metric.closedBall (0 : H) L} :=
      fun k j ↦ mem_closedBall_zero_iff.2 (hu_norm k j)
    obtain ⟨α₀, hα₀_mem, φ₁, hφ₁_mono, hα_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        hα'_mem
    obtain ⟨u₀, _, φ₂, hφ₂_mono, hu_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L).tendsto_subseq
        (fun k ↦ hu_ball_mem (φ₁ k))
    let ρ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
    have hρ_mono : StrictMono ρ := hφ₁_mono.comp hφ₂_mono
    have hα_lim_j : ∀ j, Tendsto (fun k ↦ α' (ρ k) j) atTop (𝓝 (α₀ j)) := fun j ↦
      ((continuous_apply j).tendsto α₀).comp (hα_lim.comp hφ₂_mono.tendsto_atTop)
    have hu_lim_j : ∀ j, Tendsto (fun k ↦ u (ρ k) j) atTop (𝓝 (u₀ j)) := fun j ↦
      ((continuous_apply j).tendsto u₀).comp hu_lim
    have hz_shift : Tendsto (fun k ↦ z (N₀ + ρ k)) atTop (𝓝 y) := by
      simpa only [Function.comp_def, add_comm] using
        hz_lim.comp ((tendsto_add_atTop_nat N₀).comp hρ_mono.tendsto_atTop)
    have hg_loc_y : ∀ j, VariationalAnalysis.IsLocallyLipschitzAt (g j) y := fun j ↦
      ⟨L, hL, Metric.ball xCenter r, Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (half_lt_self hr).le hy_ball), hlip j⟩
    have hu₀_mem : ∀ j, u₀ j ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z' ↦ (g j z' : EReal)) y := fun j ↦
      mem_innerLimitingSubdiff_of_tendsto (hg_loc_y j) (fun k ↦ hu_mem (ρ k) j)
        hz_shift (hu_lim_j j)
    have hslack₀ : ∀ j, g j y < 0 → α₀ j = 0 := fun j hj ↦ by
      have hcont := (continuousAt_of_isLocallyLipschitzAt (hg_loc_y j)).tendsto.comp hz_shift
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hcont.eventually (Iio_mem_nhds hj))
      have hzero : ∀ k ≥ N₁, α' (ρ k) j = 0 := fun k hk ↦ by
        have hlt : g j (z (N₀ + ρ k)) < G (z (N₀ + ρ k)) :=
          lt_of_lt_of_le (hN₁ k hk) (hG_nonneg _)
        exact (mul_eq_zero.1 (hα_slack (ρ k) (some j))).resolve_right (sub_ne_zero.2 hlt.ne)
      exact tendsto_nhds_unique (hα_lim_j j) (tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨N₁, fun k hk ↦ (hzero k hk).symm⟩))
    have hsum₀ : ∑ j, α₀ j • u₀ j = 0 := by
      have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦
        (hα_lim_j j).smul (hu_lim_j j)
      have hscale_lim : Tendsto (fun k ↦ ∑ j : Fin p, α' (ρ k) j • u (ρ k) j) atTop (𝓝 0) := by
        have heq : (fun k ↦ ∑ j : Fin p, α' (ρ k) j • u (ρ k) j) =
            fun k ↦ (((N₀ + ρ k : ℕ) + (1 : ℝ))⁻¹) • (w - e (ρ k)) := funext fun k ↦ by
          have h1 := hwe (ρ k)
          dsimp [α']
          rw [h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [heq]
        have hadd : Tendsto (fun k : ℕ ↦ N₀ + ρ k) atTop atTop := by
          simpa only [Function.comp_def, add_comm] using
            (tendsto_add_atTop_nat N₀).comp hρ_mono.tendsto_atTop
        have hinv : Tendsto (fun k : ℕ ↦ ((N₀ + ρ k : ℕ) + (1 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hadd).atTop_add tendsto_const_nhds)
        have hbound : Tendsto (fun k : ℕ ↦ ((N₀ + ρ k : ℕ) + (1 : ℝ))⁻¹ * (‖w‖ + 3 * ε / 4))
            atTop (𝓝 0) := by
          simpa using hinv.mul tendsto_const_nhds
        refine tendsto_iff_norm_sub_tendsto_zero.2 <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
        rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hnorm_we : ‖w - e (ρ k)‖ ≤ ‖w‖ + 3 * ε / 4 :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (he_norm (ρ k)))
        exact mul_le_mul_of_nonneg_left hnorm_we (by positivity)
      exact tendsto_nhds_unique hlim_sum hscale_lim
    have hα₀_sum : ∑ j, α₀ j = 1 := by
      have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦ hα_lim_j j
      have hone : (fun k ↦ ∑ j, α' (ρ k) j) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hα_some_sum (ρ k)
      rw [hone] at hlim_sum
      exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
    have hall0 := hcq_y α₀ u₀ (fun j ↦ (hα₀_mem j).1) hslack₀ hu₀_mem hsum₀
    simp [hall0] at hα₀_sum
  obtain ⟨n, hnN₀, hnC⟩ := hex_feas
  obtain ⟨e, α, u, he_norm, hα_nn, _, hα_slack, hu_mem, _, hwe⟩ := hsub_n n hnN₀
  refine ⟨z n, e, fun j ↦ ((n : ℝ) + 1) * α (some j), u, hnC, ?_, he_norm.trans (by linarith),
    fun j ↦ mul_nonneg (by positivity) (hα_nn (some j)), fun j hj ↦ ?_, hu_mem, ?_⟩
  · have hdist : dist (z n) y < δ := hN₀ n hnN₀
    rw [dist_eq_norm] at hdist
    exact hdist.trans hδ_lt_ε
  · have hG0 : G (z n) = 0 := (hG_eq_zero_iff (z n)).2 hnC
    have hdiff : h (some j) (z n) - G (z n) ≠ 0 := by
      change g j (z n) - G (z n) ≠ 0
      linarith
    change ((n : ℝ) + 1) * α (some j) = 0
    rw [(mul_eq_zero.1 (hα_slack (some j))).resolve_right hdiff, mul_zero]
  · rw [hwe, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _

/-- **Local inequality normal cone rule with complementary slackness**
(`[Mordukhovich2006, Corollary 4.36]`): if `g j` are locally Lipschitz at `xBar`
and the active-constraint qualification holds at `xBar`, then every `u ∈ N_C(xBar)` lies in
`pos {∂g_j(xBar)}` with `g_j(xBar) < 0 → beta j = 0`. -/
theorem innerLimitingNormalCone_ineqSet_subset_with_slack
    {p : ℕ} {g : Fin p → H → ℝ} {xBar : H}
    (hg : ∀ j, VariationalAnalysis.IsLocallyLipschitzAt (g j) xBar)
    (hcq : ∀ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j xBar < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) →
      ∑ j, beta j • v j = 0 → ∀ j, beta j = 0) :
    VariationalAnalysis.innerLimitingNormalCone (ineqSet g) xBar ⊆
      {u | ∃ (beta : Fin p → ℝ) (v : Fin p → H),
        (∀ j, 0 ≤ beta j) ∧ (∀ j, g j xBar < 0 → beta j = 0) ∧
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) ∧
        u = ∑ j, beta j • v j} := by
  intro u hu
  have hgx := hg
  choose Kj hKj Uj hUj hlipj using hgx
  let L : ℝ := 1 + ∑ j : Fin p, max (Kj j) 0
  have hL : 0 ≤ L := by positivity
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (Filter.iInter_mem.2 hUj)
  have hlip : ∀ j, ∀ a ∈ Metric.ball xBar r, ∀ b ∈ Metric.ball xBar r,
      |g j a - g j b| ≤ L * ‖a - b‖ := fun j a ha b hb ↦ by
    have h1 := hlipj j a (Set.mem_iInter.1 (hr_ball ha) j) b (Set.mem_iInter.1 (hr_ball hb) j)
    have hKj_le : Kj j ≤ L := by
      have hmax : Kj j ≤ max (Kj j) 0 := le_max_left _ _
      have hsum : max (Kj j) 0 ≤ ∑ i : Fin p, max (Kj i) 0 :=
        Finset.single_le_sum (fun i _ ↦ le_max_right (Kj i) 0) (Finset.mem_univ j)
      dsimp [L]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hKj_le (norm_nonneg _))
  obtain ⟨r₁, hr₁, hr₁_le, hcq_ball⟩ :=
    local_cq_ball_of_local_cq hL hr hlip hcq
  obtain ⟨y, w, hyC, hy_lim, hw_lim, hw_fre⟩ :=
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hy_lim.eventually (Metric.ball_mem_nhds xBar hr₁))
  have happrox : ∀ k : ℕ, ∃ (z e : H) (beta : Fin p → ℝ) (v : Fin p → H),
      z ∈ ineqSet g ∧ ‖z - y (N₀ + k)‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ‖e‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
      (∀ j, 0 ≤ beta j) ∧ (∀ j, g j z < 0 → beta j = 0) ∧
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z' ↦ (g j z' : EReal)) z) ∧
      w (N₀ + k) - e = ∑ j, beta j • v j := fun k ↦ by
    have hyk_r₁ : y (N₀ + k) ∈ Metric.ball xBar r₁ := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    have hyk_half : y (N₀ + k) ∈ Metric.ball xBar (r / 2) :=
      Metric.ball_subset_ball hr₁_le hyk_r₁
    exact frechet_ineqSet_approx hL hr hlip (hyC (N₀ + k)) hyk_half (hw_fre (N₀ + k))
      (hcq_ball (y (N₀ + k)) ⟨hyC (N₀ + k), hyk_r₁⟩) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  choose z e beta v hzC hzy he hnn hslack hv hwe using happrox
  have hz_lim : Tendsto z atTop (𝓝 xBar) := by
    have hadd : Tendsto (fun k : ℕ ↦ N₀ + k) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat N₀
    have hdist : Tendsto (fun k : ℕ ↦ dist (y (N₀ + k)) xBar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (hy_lim.comp hadd)
    have hlim_bound :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (y (N₀ + k)) xBar) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hdist
    refine tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hlim_bound
    calc dist (z k) xBar ≤ dist (z k) (y (N₀ + k)) + dist (y (N₀ + k)) xBar :=
          dist_triangle _ _ _
      _ ≤ (1 : ℝ) / ((k : ℝ) + 1) + dist (y (N₀ + k)) xBar :=
          add_le_add (by simpa [dist_eq_norm] using (hzy k).le) le_rfl
  have he_lim : Tendsto e atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using he k) tendsto_one_div_add_atTop_nhds_zero_nat
  have hwe_lim : Tendsto (fun k ↦ w (N₀ + k) - e k) atTop (𝓝 u) := by
    simpa [Function.comp_def, add_comm] using (hw_lim.comp (tendsto_add_atTop_nat N₀)).sub he_lim
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hz_lim.eventually (Metric.ball_mem_nhds xBar hr))
  have hv_norm : ∀ k ≥ N₁, ∀ j, ‖v k j‖ ≤ L := fun k hk j ↦
    norm_le_of_ball_lipschitz hL (Metric.isOpen_ball.mem_nhds (hN₁ k hk)) (hlip j) (hv k j)
  let B : ℕ → ℝ := fun k ↦ ∑ j, beta k j
  have hB_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∃ k ≥ N, B k ≤ M := by
    by_contra hno
    push Not at hno
    have hB_inf : Tendsto B atTop atTop := by
      refine tendsto_atTop.2 fun R ↦ ?_
      obtain ⟨N, hN⟩ := hno (max R 1) (by positivity)
      exact eventually_atTop.2 ⟨N, fun k hk ↦ le_trans (le_max_left R 1) (hN k hk).le⟩
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hB_inf 1)
    let N₃ : ℕ := max N₁ N₂
    have hB_pos : ∀ k : ℕ, 0 < B (N₃ + k) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₂ (N₃ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    let beta' : ℕ → Fin p → ℝ := fun k j ↦ (B (N₃ + k))⁻¹ * beta (N₃ + k) j
    have hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} :=
      fun k j ↦ by
        refine ⟨mul_nonneg (inv_nonneg.2 (hB_pos k).le) (hnn (N₃ + k) j), ?_⟩
        have hle : beta (N₃ + k) j ≤ B (N₃ + k) :=
          Finset.single_le_sum (fun i _ ↦ hnn (N₃ + k) i) (Finset.mem_univ j)
        calc (B (N₃ + k))⁻¹ * beta (N₃ + k) j ≤ (B (N₃ + k))⁻¹ * B (N₃ + k) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hB_pos k).le)
          _ = 1 := inv_mul_cancel₀ (hB_pos k).ne'
    have hv_shift_mem : ∀ k : ℕ,
        v (N₃ + k) ∈ {q : Fin p → H | ∀ j, q j ∈ Metric.closedBall (0 : H) L} := fun k j ↦
      mem_closedBall_zero_iff.2 (hv_norm (N₃ + k)
        (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) j)
    obtain ⟨beta₀, hbeta₀_mem, φ₁, hφ₁_mono, hbeta_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        hbeta'_mem
    obtain ⟨v₀, _, φ₂, hφ₂_mono, hv_lim⟩ :=
      (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L).tendsto_subseq
        (fun k ↦ hv_shift_mem (φ₁ k))
    let ρ : ℕ → ℕ := fun k ↦ N₃ + φ₁ (φ₂ k)
    have hρ_mono : StrictMono ρ := fun a b hab ↦
      Nat.add_lt_add_left (hφ₁_mono (hφ₂_mono hab)) N₃
    have hbeta_lim_j : ∀ j, Tendsto (fun k ↦ beta' (φ₁ (φ₂ k)) j) atTop (𝓝 (beta₀ j)) := fun j ↦
      ((continuous_apply j).tendsto beta₀).comp (hbeta_lim.comp hφ₂_mono.tendsto_atTop)
    have hv_lim_j : ∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j)) := fun j ↦
      ((continuous_apply j).tendsto v₀).comp hv_lim
    have hv₀_mem : ∀ j, v₀ j ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z' ↦ (g j z' : EReal)) xBar := fun j ↦
      mem_innerLimitingSubdiff_of_tendsto (hg j) (fun k ↦ hv (ρ k) j)
        (hz_lim.comp hρ_mono.tendsto_atTop) (hv_lim_j j)
    have hslack₀ : ∀ j, g j xBar < 0 → beta₀ j = 0 := fun j hj ↦ by
      have hcont := (continuousAt_of_isLocallyLipschitzAt (hg j)).tendsto.comp
        (hz_lim.comp hρ_mono.tendsto_atTop)
      obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 (hcont.eventually (Iio_mem_nhds hj))
      have hzero : ∀ k ≥ N₄, beta' (φ₁ (φ₂ k)) j = 0 := fun k hk ↦ by
        dsimp [beta']
        rw [hslack (ρ k) j (hN₄ k hk), mul_zero]
      exact tendsto_nhds_unique (hbeta_lim_j j) (tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨N₄, fun k hk ↦ (hzero k hk).symm⟩))
    have hsum₀ : ∑ j, beta₀ j • v₀ j = 0 := by
      have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦
        (hbeta_lim_j j).smul (hv_lim_j j)
      have hscale_lim : Tendsto (fun k ↦ ∑ j : Fin p, beta' (φ₁ (φ₂ k)) j • v (ρ k) j)
          atTop (𝓝 0) := by
        have heq : (fun k ↦ ∑ j : Fin p, beta' (φ₁ (φ₂ k)) j • v (ρ k) j) =
            fun k ↦ (B (ρ k))⁻¹ • (w (N₀ + ρ k) - e (ρ k)) := funext fun k ↦ by
          rw [hwe (ρ k), Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [beta', ρ]
          rw [smul_smul]
        rw [heq]
        have hinv : Tendsto (fun k ↦ (B (ρ k))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (hB_inf.comp hρ_mono.tendsto_atTop)
        simpa using hinv.smul (hwe_lim.comp hρ_mono.tendsto_atTop)
      exact tendsto_nhds_unique hlim_sum hscale_lim
    have hbeta₀_sum : ∑ j, beta₀ j = 1 := by
      have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦ hbeta_lim_j j
      have hone : (fun k ↦ ∑ j, beta' (φ₁ (φ₂ k)) j) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
        dsimp [beta']
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ (hB_pos (φ₁ (φ₂ k))).ne'
      rw [hone] at hlim_sum
      exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
    have hall0 := hcq beta₀ v₀ (fun j ↦ (hbeta₀_mem j).1) hslack₀ hv₀_mem hsum₀
    simp [hall0] at hbeta₀_sum
  obtain ⟨M, _, hM⟩ := hB_bdd
  have hex_sub : ∀ k : ℕ, ∃ m ≥ max N₁ k, B m ≤ M := fun k ↦ hM (max N₁ k)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
    fun _ prev ↦ Classical.choose (hex_sub (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (Classical.choose_spec (hex_sub (ψ k + 1))).1
    change ψ k < Classical.choose (hex_sub (ψ k + 1))
    omega
  have hψ_ge : ∀ k : ℕ, N₁ ≤ ψ k := fun k ↦ by
    cases k with
    | zero => exact le_trans (le_max_left _ _) (Classical.choose_spec (hex_sub 0)).1
    | succ k => exact le_trans (le_max_left _ _) (Classical.choose_spec (hex_sub (ψ k + 1))).1
  have hψ_bdd : ∀ k : ℕ, B (ψ k) ≤ M := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex_sub 0)).2
    | succ k => exact (Classical.choose_spec (hex_sub (ψ k + 1))).2
  have hbeta_box : ∀ k : ℕ, beta (ψ k) ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) M} :=
    fun k j ↦ ⟨hnn (ψ k) j, le_trans
      (Finset.single_le_sum (fun i _ ↦ hnn (ψ k) i) (Finset.mem_univ j)) (hψ_bdd k)⟩
  have hv_box : ∀ k : ℕ, v (ψ k) ∈ {q : Fin p → H | ∀ j, q j ∈ Metric.closedBall (0 : H) L} :=
    fun k j ↦ mem_closedBall_zero_iff.2 (hv_norm (ψ k) (hψ_ge k) j)
  obtain ⟨beta₀, hbeta₀_mem, φ₁, hφ₁_mono, hbeta_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq
      hbeta_box
  obtain ⟨v₀, _, φ₂, hφ₂_mono, hv_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L).tendsto_subseq
      (fun k ↦ hv_box (φ₁ k))
  let ρ : ℕ → ℕ := fun k ↦ ψ (φ₁ (φ₂ k))
  have hρ_mono : StrictMono ρ := hψ_mono.comp (hφ₁_mono.comp hφ₂_mono)
  have hbeta_lim_j : ∀ j, Tendsto (fun k ↦ beta (ρ k) j) atTop (𝓝 (beta₀ j)) := fun j ↦
    ((continuous_apply j).tendsto beta₀).comp (hbeta_lim.comp hφ₂_mono.tendsto_atTop)
  have hv_lim_j : ∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j)) := fun j ↦
    ((continuous_apply j).tendsto v₀).comp hv_lim
  have hv₀_mem : ∀ j, v₀ j ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z' ↦ (g j z' : EReal)) xBar := fun j ↦
    mem_innerLimitingSubdiff_of_tendsto (hg j) (fun k ↦ hv (ρ k) j)
      (hz_lim.comp hρ_mono.tendsto_atTop) (hv_lim_j j)
  have hslack₀ : ∀ j, g j xBar < 0 → beta₀ j = 0 := fun j hj ↦ by
    have hcont := (continuousAt_of_isLocallyLipschitzAt (hg j)).tendsto.comp
      (hz_lim.comp hρ_mono.tendsto_atTop)
    obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 (hcont.eventually (Iio_mem_nhds hj))
    have hzero : ∀ k ≥ N₄, beta (ρ k) j = 0 := fun k hk ↦ hslack (ρ k) j (hN₄ k hk)
    exact tendsto_nhds_unique (hbeta_lim_j j) (tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨N₄, fun k hk ↦ (hzero k hk).symm⟩))
  have hu_eq : u = ∑ j, beta₀ j • v₀ j := by
    have hlim_sum := tendsto_finset_sum_loc Finset.univ fun j _ ↦
      (hbeta_lim_j j).smul (hv_lim_j j)
    have hseq_eq : (fun k ↦ ∑ j, beta (ρ k) j • v (ρ k) j) = fun k ↦ w (N₀ + ρ k) - e (ρ k) :=
      funext fun k ↦ (hwe (ρ k)).symm
    rw [hseq_eq] at hlim_sum
    exact tendsto_nhds_unique (hwe_lim.comp hρ_mono.tendsto_atTop) hlim_sum
  exact ⟨beta₀, v₀, fun j ↦ (hbeta₀_mem j).1, hslack₀, hv₀_mem, hu_eq⟩

/-- **Local inequality normal cone rule** (`[Mordukhovich2006, Corollary 4.36]`,
`main.tex:420-423`): under local constraint qualification at `xBar`,
`N_C(xBar) ⊆ pos {∂ g_j(xBar)}`. -/
theorem innerLimitingNormalCone_ineqSet_subset
    {p : ℕ} {g : Fin p → H → ℝ} {xBar : H}
    (hg : ∀ j, VariationalAnalysis.IsLocallyLipschitzAt (g j) xBar)
    (hcq : ∀ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j xBar < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) →
      ∑ j, beta j • v j = 0 → ∀ j, beta j = 0) :
    VariationalAnalysis.innerLimitingNormalCone (ineqSet g) xBar ⊆
      posFamily (fun j ↦ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) :=
  fun _ hu ↦
    let ⟨beta, v, hnn, _, hv, hu_eq⟩ :=
      innerLimitingNormalCone_ineqSet_subset_with_slack hg hcq hu
    ⟨beta, v, hnn, hv, hu_eq⟩

/-- **Local weak-Pareto KKT necessary condition** (`[Mordukhovich2018, Corollary 6.6]`,
used in `Thrm-sufficient-1` at `main.tex:574-578`): if `xBar` is a weak Pareto minimizer of `f`
on `F = feasibleSet Ω g`, `Ω` is closed, `g_j` are lower semicontinuous, `f_i` and `g_j` are
locally Lipschitz at `xBar`, and local CQ holds at `xBar`, then there exist multipliers
`α_i ≥ 0`, `β_j ≥ 0` with `∑ α_i + ∑ β_j = 1`, `u_i ∈ ∂f_i(xBar)`, `v_j ∈ ∂g_j(xBar)`, and
`w ∈ N_Ω(xBar)` such that `∑ α_i • u_i + ∑ β_j • v_j + w = 0`. -/
theorem local_weakPareto_kkt_of_cq
    {m p : ℕ} [NeZero m] {Ω : Set H} (hΩ_cl : IsClosed Ω)
    {f : Fin m → H → ℝ} {g : Fin p → H → ℝ} {xBar : H}
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (f i) xBar)
    (hg_lip : ∀ j, VariationalAnalysis.IsLocallyLipschitzAt (g j) xBar)
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hxBar_weak : ∀ x ∈ feasibleSet Ω g, ∃ i, f i xBar ≤ f i x)
    (hcq : ∀ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j xBar < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) →
      w ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar →
      ∑ j, beta j • v j + w = 0 → ∀ j, beta j = 0) :
    ∃ (alpha : Fin m → ℝ) (u : Fin m → H) (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
      (∀ i, 0 ≤ alpha i) ∧ (∀ j, 0 ≤ beta j) ∧ ∑ i, alpha i + ∑ j, beta j = 1 ∧
      (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f i z : EReal)) xBar) ∧
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) ∧
      w ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar ∧
      ∑ i, alpha i • u i + ∑ j, beta j • v j + w = 0 := by
  let ψ : H → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ f i z - f i xBar
  have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ_cl hg_lsc
  have hψ_min :
      IsMinOn (fun z ↦ (ψ z : EReal) + VariationalAnalysis.charIndicator (feasibleSet Ω g) z)
        Set.univ xBar := by
    intro z _
    change (ψ xBar : EReal) + VariationalAnalysis.charIndicator (feasibleSet Ω g) xBar ≤
      (ψ z : EReal) + VariationalAnalysis.charIndicator (feasibleSet Ω g) z
    by_cases hz : z ∈ feasibleSet Ω g
    · have hψx : ψ xBar = 0 := by
        simp only [ψ, sub_self]
        exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
          (Finset.le_sup' (fun _ : Fin m ↦ (0 : ℝ)) (Finset.mem_univ (0 : Fin m)))
      rw [VariationalAnalysis.charIndicator_of_mem hz,
        VariationalAnalysis.charIndicator_of_mem hxBar, add_zero, add_zero,
        EReal.coe_le_coe_iff, hψx]
      obtain ⟨i, hi⟩ := hxBar_weak z hz
      exact (sub_nonneg.2 hi).trans (Finset.le_sup' (fun j ↦ f j z - f j xBar) (Finset.mem_univ i))
    · rw [VariationalAnalysis.charIndicator_of_notMem hz,
        VariationalAnalysis.charIndicator_of_mem hxBar, add_zero,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have h0_lim : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ VariationalAnalysis.charIndicator (feasibleSet Ω g) z + (ψ z : EReal)) xBar := by
    have hmin' : IsLocalMin
        (fun z ↦ VariationalAnalysis.charIndicator (feasibleSet Ω g) z + (ψ z : EReal)) xBar := by
      have heq : (fun z ↦ VariationalAnalysis.charIndicator (feasibleSet Ω g) z + (ψ z : EReal)) =
          fun z ↦ (ψ z : EReal) + VariationalAnalysis.charIndicator (feasibleSet Ω g) z :=
        funext fun z ↦ add_comm _ _
      rw [heq]
      exact hψ_min.isLocalMin Filter.univ_mem
    have hfer := lemma22_fermatRule
      (by simp [hxBar]) (by simp [hxBar]) hmin'
    exact hfer.2 hfer.1
  have hshift_lip : ∀ i : Fin m, VariationalAnalysis.IsLocallyLipschitzAt
      (fun z ↦ f i z - f i xBar) xBar := fun i ↦ by
    obtain ⟨K, hK, U, hU, hlip⟩ := hf_lip i
    exact ⟨K, hK, U, hU, fun a ha b hb ↦ by simpa [sub_sub_sub_cancel_right] using hlip a ha b hb⟩
  have hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ xBar :=
    VariationalAnalysis.isLocallyLipschitzAt_sup' Finset.univ Finset.univ_nonempty
      fun i _ ↦ hshift_lip i
  have hsum_mem := VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_lowerSemicontinuous
    (VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hF_cl)
    (Eventually.of_forall (VariationalAnalysis.charIndicator_ne_bot (feasibleSet Ω g)))
    hψ_lip h0_lim
  obtain ⟨nVec, hnVec, d, hd, hnd⟩ := hsum_mem
  rw [(indicator_subdiff_eq_normalCone hxBar).1] at hnVec
  have hψ_ereal : (fun z ↦ (ψ z : EReal)) =
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((f i z - f i xBar : ℝ) : EReal) :=
    funext fun z ↦ le_antisymm
      (by
        obtain ⟨i, hi, hle⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j ↦ f j z - f j xBar)
        rw [show ψ z = f i z - f i xBar from hle]
        exact Finset.le_sup' (fun j ↦ ((f j z - f j xBar : ℝ) : EReal)) hi)
      (Finset.sup'_le _ _ fun i hi ↦
        EReal.coe_le_coe_iff.2 (Finset.le_sup' (fun j ↦ f j z - f j xBar) hi))
  obtain ⟨lam, u, hlam_nn, _, hlam_sum, hu_shift, hd_eq⟩ :=
    lemma23_maxSubdiff_of_neZero
      (fun i ↦ ⟨fun z ↦ f i z - f i xBar, hshift_lip i, Eventually.of_forall fun _ ↦ rfl⟩)
      (hψ_ereal ▸ hd)
  have hu_mem : ∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (f i z : EReal)) xBar := fun i ↦ by
    have hi := hu_shift i
    have heq : (fun z ↦ ((f i z - f i xBar : ℝ) : EReal)) =
        fun z ↦ (f i z : EReal) + ((-f i xBar : ℝ) : EReal) := funext fun z ↦ by
      rw [← EReal.coe_add]; rfl
    rw [heq, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
      fderiv_const_apply, sub_zero] at hi
    exact (VariationalAnalysis.mem_innerLimitingSubdiff_iff).2 hi
  have hact_univ :
      (Finset.univ.filter fun i : Fin m ↦ ((f i xBar - f i xBar : ℝ) : EReal) =
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((f j xBar - f j xBar : ℝ) : EReal)) =
        Finset.univ := by
    ext i
    simp [sub_self]
  rw [hact_univ] at hlam_sum hd_eq
  have hC_cq : ∀ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) → (∀ j, g j xBar < 0 → beta j = 0) →
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) xBar) →
      ∑ j, beta j • v j = 0 → ∀ j, beta j = 0 := fun beta v hnn hslack hv hsum ↦
    hcq beta v 0 hnn hslack hv
      (VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone Ω xBar
        (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hxBar.1))
      (by simpa using hsum)
  have hinter_cq : VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩
      (-VariationalAnalysis.innerLimitingNormalCone (ineqSet g) xBar) ⊆ {0} := by
    intro q ⟨hqΩ, hqC⟩
    rw [Set.mem_neg] at hqC
    obtain ⟨beta, v, hnn, hslack, hv, hq_eq⟩ :=
      innerLimitingNormalCone_ineqSet_subset_with_slack hg_lip hC_cq hqC
    have hsum0 : ∑ j, beta j • v j + q = 0 := by rw [← hq_eq, neg_add_cancel]
    have h0 := hcq beta v q hnn hslack hv hqΩ hsum0
    simp only [Set.mem_singleton_iff]
    rw [← neg_eq_zero, hq_eq]
    simp only [h0, zero_smul, Finset.sum_const_zero]
  have hF_inter := VariationalAnalysis.innerLimitingNormalCone_inter_subset
    ⟨1, zero_lt_one, hΩ_cl.inter Metric.isClosed_closedBall⟩
    ⟨1, zero_lt_one, (isClosed_ineqSet hg_lsc).inter Metric.isClosed_closedBall⟩
    hinter_cq
  rw [← feasibleSet_eq_inter] at hF_inter
  obtain ⟨w₀, hw₀, a₀, ha₀, hwa⟩ := hF_inter hnVec
  obtain ⟨mu, v, hmu_nn, _, hv_mem, ha₀_eq⟩ :=
    innerLimitingNormalCone_ineqSet_subset_with_slack hg_lip hC_cq ha₀
  let S : ℝ := 1 + ∑ j, mu j
  have hS_pos : 0 < S := by
    have hmu_sum : 0 ≤ ∑ j, mu j := Finset.sum_nonneg fun j _ ↦ hmu_nn j
    dsimp [S]; linarith
  refine ⟨fun i ↦ S⁻¹ * lam i, u, fun j ↦ S⁻¹ * mu j, v, S⁻¹ • w₀,
    fun i ↦ mul_nonneg (inv_nonneg.2 hS_pos.le) (hlam_nn i),
    fun j ↦ mul_nonneg (inv_nonneg.2 hS_pos.le) (hmu_nn j), ?_, hu_mem, hv_mem,
    VariationalAnalysis.smul_mem_innerLimitingNormalCone (inv_nonneg.2 hS_pos.le) hw₀, ?_⟩
  · rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hlam_sum]
    exact inv_mul_cancel₀ hS_pos.ne'
  · have hzero : d + a₀ + w₀ = 0 := by
      have h1 : nVec + d = 0 := by simpa using hnd
      have h2 : w₀ + a₀ = nVec := hwa
      have : nVec = w₀ + a₀ := h2.symm
      rw [this] at h1
      calc d + a₀ + w₀ = (w₀ + a₀) + d := by abel
        _ = 0 := h1
    have hscaled : ∑ i, (S⁻¹ * lam i) • u i + ∑ j, (S⁻¹ * mu j) • v j + S⁻¹ • w₀ =
        S⁻¹ • (d + a₀ + w₀) := by
      rw [hd_eq, ha₀_eq, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
    rw [hscaled, hzero, smul_zero]

end LocalInequalityNormalCone

end Papers.arxiv_2405_09869
