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

public import Papers.arxiv_2405_09869.InfinityOptimality
public import Papers.arxiv_2405_09869.LocalInequalityNormalCone

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3 Minimax Optimality Conditions at Infinity for `arXiv:2405.09869`

Formalizes Section 3 of Nguyen Van Tuyen, Kwan Deok Bae, and Do Sang Kim, *"Optimality
conditions at infinity for nonsmooth minimax programming"* (`arXiv:2405.09869`): the asymptotic
local constraint qualification implied by `(CQ)` at infinity, normal cone inclusions at infinity
for inequality and feasible sets (`equa-4`, `equa-5`), the Karush--Kuhn--Tucker necessary
optimality condition at infinity (`KKT-necessary-theorem`), the worked 1D minimax example
(`Example`), and the sufficient condition for nonemptiness and compactness of the minimax solution
set (`main.tex:474-480`).

## Main declarations

- `Papers.arxiv_2405_09869.eventually_local_cq_of_satisfiesCQAtInfinity`:
  asymptotic local constraint qualification at large norm implied by `SatisfiesCQAtInfinity Ω g`.
- `Papers.arxiv_2405_09869.normalConeAtInfinity_ineqSet_subset`:
  `N_C(∞) ⊆ pos {∂ g_j(∞)}` (`equa-4`).
- `Papers.arxiv_2405_09869.normalConeAtInfinity_feasibleSet_subset`:
  `N_F(∞) ⊆ pos {∂ g_j(∞)} + N_Ω(∞)` (`equa-5`).
- `Papers.arxiv_2405_09869.kktNecessaryAtInfinity` (`KKT-necessary-theorem`).
- `Papers.arxiv_2405_09869.example_minimax_infinity` (`Example`, `main.tex:464-472`).
- `Papers.arxiv_2405_09869.minimaxSufficientAtInfinity` (`main.tex:474-480`).

## Source correspondence

- `main.tex:414-443`: `normalConeAtInfinity_ineqSet_subset`.
- `main.tex:445-456`: `normalConeAtInfinity_feasibleSet_subset`.
- `main.tex:395-462`: `kktNecessaryAtInfinity`.
- `main.tex:464-472` (`Example`): `example_minimax_infinity`.
- `main.tex:474-480`: `minimaxSufficientAtInfinity`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

section MinimaxOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma nontrivial_of_not_isBounded {S : Set H} (hS : ¬ Bornology.IsBounded S) :
    Nontrivial H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hS
  refine isBounded_iff_forall_norm_le.2 ⟨0, fun z _ ↦ ?_⟩
  rw [Subsingleton.elim z 0, norm_zero]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma lsc_coe_ereal_min {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun z ↦ (f z : EReal)) := by
  intro x a ha
  cases a with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha not_top_lt
  | coe r =>
    have har : r < f x := EReal.coe_lt_coe_iff.1 ha
    filter_upwards [hf x r har] with z hz
    exact EReal.coe_lt_coe_iff.2 hz

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma lsc_finset_sup' {α ι : Type*} [TopologicalSpace α] [Fintype ι] [Nonempty ι]
    {f : ι → α → ℝ} (hf : ∀ i, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)) := by
  intro x r hr
  simp only [Finset.lt_sup'_iff, Finset.mem_univ, true_and] at hr ⊢
  obtain ⟨i, hi⟩ := hr
  filter_upwards [hf i x r hi] with z hz
  exact ⟨i, hz⟩

omit [FiniteDimensional ℝ H] in
private lemma tendsto_finset_sum_min {ι M α : Type*} [AddCommMonoid M] [TopologicalSpace M]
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
private lemma isLocallyLipschitzWithAt_of_lip_at_inf {f : H → ℝ} {L R : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖)
    {x : H} (hx : R + 1 < ‖x‖) :
    VariationalAnalysis.IsLocallyLipschitzWithAt L f x := by
  refine ⟨hL, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, fun a ha b hb ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  have haR : R < ‖a‖ := by
    have htri : ‖x‖ ≤ ‖a‖ + ‖a - x‖ := by
      calc ‖x‖ = ‖a - (a - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖a‖ + ‖a - x‖ := norm_sub_le _ _
    linarith
  have hbR : R < ‖b‖ := by
    have htri : ‖x‖ ≤ ‖b‖ + ‖b - x‖ := by
      calc ‖x‖ = ‖b - (b - x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖b‖ + ‖b - x‖ := norm_sub_le _ _
    linarith
  exact hlip a b haR hbR

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma isLocallyLipschitzAt_of_lip_at_inf {f : H → ℝ} {L R : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖)
    {x : H} (hx : R + 1 < ‖x‖) :
    VariationalAnalysis.IsLocallyLipschitzAt f x :=
  (isLocallyLipschitzWithAt_of_lip_at_inf hL hlip hx).isLocallyLipschitzAt

private lemma norm_le_of_lip_at_inf {f : H → ℝ} {L R : ℝ} (hL : 0 < L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖)
    {x v : H} (hx : R + 1 < ‖x‖)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x) :
    ‖v‖ ≤ L := by
  have hwith := isLocallyLipschitzWithAt_of_lip_at_inf hL.le hlip hx
  have hclarke : v ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      hwith.isLocallyLipschitzAt]
    exact subset_convexHull ℝ _ hv
  exact hwith.norm_le_of_mem_clarkeGradSubdiff hclarke

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma uniform_lip_at_inf_fin {p : ℕ} [Nonempty (Fin p)] {g : Fin p → H → ℝ}
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j)) :
    ∃ L > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ (j : Fin p) (x x' : H), R₀ < ‖x‖ → R₀ < ‖x'‖ →
      |g j x - g j x'| ≤ L * ‖x - x'‖ := by
  choose Lj hLj Rj hRj hlipj using hg_lip
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty Lj
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Rj
  obtain ⟨j₁⟩ := ‹Nonempty (Fin p)›
  refine ⟨L, lt_of_lt_of_le (hLj j₁) (Finset.le_sup' Lj (Finset.mem_univ j₁)),
    R₀, lt_of_lt_of_le (hRj j₁) (Finset.le_sup' Rj (Finset.mem_univ j₁)),
    fun j x x' hx hx' ↦ ?_⟩
  have h1 := hlipj j x x' (lt_of_le_of_lt (Finset.le_sup' Rj (Finset.mem_univ j)) hx)
    (lt_of_le_of_lt (Finset.le_sup' Rj (Finset.mem_univ j)) hx')
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Lj (Finset.mem_univ j))
    (norm_nonneg _))

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma mem_pi_Icc_zero_one_div_sum {p : ℕ} {beta : Fin p → ℝ}
    (hnn : ∀ j, 0 ≤ beta j) (hB : 0 < ∑ j, beta j) :
    (fun j ↦ (∑ i, beta i)⁻¹ * beta j) ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} := by
  intro j
  refine ⟨mul_nonneg (inv_nonneg.2 hB.le) (hnn j), ?_⟩
  have hle : beta j ≤ ∑ i, beta i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
  calc (∑ i, beta i)⁻¹ * beta j ≤ (∑ i, beta i)⁻¹ * ∑ i, beta i :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hB.le)
    _ = 1 := inv_mul_cancel₀ hB.ne'

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma sum_eq_one_of_normalized_tendsto {p : ℕ} {beta : ℕ → Fin p → ℝ}
    {beta₀ : Fin p → ℝ} {ρ : ℕ → ℕ}
    (hB_pos : ∀ k, 0 < ∑ j, beta k j)
    (hlim : ∀ j, Tendsto (fun k ↦ (∑ i, beta (ρ k) i)⁻¹ * beta (ρ k) j) atTop (𝓝 (beta₀ j))) :
    ∑ j, beta₀ j = 1 := by
  have hlim_sum := tendsto_finset_sum_min Finset.univ fun j _ ↦ hlim j
  have hone : (fun k ↦ ∑ j, (∑ i, beta (ρ k) i)⁻¹ * beta (ρ k) j) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (hB_pos (ρ k)).ne'
  rw [hone] at hlim_sum
  exact tendsto_nhds_unique hlim_sum tendsto_const_nhds

private lemma extract_subseq_beta_v_lim {p : ℕ} {g : Fin p → H → ℝ} {L : ℝ}
    {xSeq : ℕ → H} {beta' : ℕ → Fin p → ℝ} {v : ℕ → Fin p → H}
    (hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1})
    (hv_mem : ∀ k : ℕ, v k ∈ {q : Fin p → H | ∀ j, q j ∈ Metric.closedBall (0 : H) L})
    (hx_inf : Tendsto (fun k ↦ ‖xSeq k‖) atTop atTop)
    (hv_sub : ∀ k j, v k j ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (g j z : EReal)) (xSeq k)) :
    ∃ (beta₀ : Fin p → ℝ) (v₀ : Fin p → H) (ρ : ℕ → ℕ),
      StrictMono ρ ∧
      (∀ j, beta₀ j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, Tendsto (fun k ↦ beta' (ρ k) j) atTop (𝓝 (beta₀ j))) ∧
      (∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j))) ∧
      (∀ j, v₀ j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) := by
  obtain ⟨beta₀, hbeta₀_mem, φ₁, hφ₁_mono, hbeta_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      hbeta'_mem
  obtain ⟨v₀, _, φ₂, hφ₂_mono, hv_lim⟩ :=
    (isCompact_pi_infinite fun _ : Fin p ↦ isCompact_closedBall (0 : H) L).tendsto_subseq
      (fun k ↦ hv_mem (φ₁ k))
  let ρ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hρ_mono : StrictMono ρ := hφ₁_mono.comp hφ₂_mono
  have hbeta_lim_j : ∀ j, Tendsto (fun k ↦ beta' (ρ k) j) atTop (𝓝 (beta₀ j)) := fun j ↦
    ((continuous_apply j).tendsto beta₀).comp (hbeta_lim.comp hφ₂_mono.tendsto_atTop)
  have hv_lim_j : ∀ j, Tendsto (fun k ↦ v (ρ k) j) atTop (𝓝 (v₀ j)) := fun j ↦
    ((continuous_apply j).tendsto v₀).comp hv_lim
  have hv₀_mem : ∀ j, v₀ j ∈ VariationalAnalysis.limitingSubdiffAtInfinity
      (fun z ↦ (g j z : EReal)) := fun j ↦
    VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
      ⟨xSeq ∘ ρ, fun k ↦ v (ρ k) j, fun k ↦ hv_sub (ρ k) j,
        hx_inf.comp hρ_mono.tendsto_atTop, hv_lim_j j⟩
  exact ⟨beta₀, v₀, ρ, hρ_mono, hbeta₀_mem, hbeta_lim_j, hv_lim_j, hv₀_mem⟩

/-- Asymptotic local constraint qualification on `Ω`: if `Ω` is closed and `g j` are Lipschitz at
infinity, then `(CQ)` at infinity (`SatisfiesCQAtInfinity Ω g`) forces the local constraint
qualification at every `x ∈ Ω` outside a sufficiently large ball. -/
theorem eventually_local_cq_of_satisfiesCQAtInfinity
    {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g) :
    ∃ R > (0 : ℝ), ∀ x ∈ Ω, R < ‖x‖ →
      ∀ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
        (∀ j, 0 ≤ beta j) →
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) x) →
        w ∈ VariationalAnalysis.innerLimitingNormalCone Ω x →
        ∑ j, beta j • v j + w = 0 → ∀ j, beta j = 0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ j ↦ Fin.elim0 j⟩
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hp)
  obtain ⟨L, hL, R₀, _, hglip⟩ := uniform_lip_at_inf_fin hg_lip
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ x ∈ Ω, max R₀ 0 + 1 + (k : ℝ) < ‖x‖ ∧
      ∃ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
        (∀ j, 0 ≤ beta j) ∧
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) x) ∧
        w ∈ VariationalAnalysis.innerLimitingNormalCone Ω x ∧
        ∑ j, beta j • v j + w = 0 ∧ ∃ j₀, beta j₀ ≠ 0 := fun k ↦
    hno (max R₀ 0 + 1 + (k : ℝ)) (by positivity)
  choose x hxΩ hx_norm beta v w hnn hv hw hsum hj₀ using hex
  let B : ℕ → ℝ := fun k ↦ ∑ j, beta k j
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by
    obtain ⟨j₀, hj₀_ne⟩ := hj₀ k
    exact lt_of_lt_of_le (lt_of_le_of_ne (hnn k j₀) (Ne.symm hj₀_ne))
      (Finset.single_le_sum (fun j _ ↦ hnn k j) (Finset.mem_univ j₀))
  let beta' : ℕ → Fin p → ℝ := fun k j ↦ (B k)⁻¹ * beta k j
  let w' : ℕ → H := fun k ↦ (B k)⁻¹ • w k
  have hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} :=
    fun k ↦ mem_pi_Icc_zero_one_div_sum (hnn k) (hB_pos k)
  have hv_mem : ∀ k : ℕ, v k ∈ {u : Fin p → H | ∀ j, u j ∈ Metric.closedBall (0 : H) L} := by
    intro k j
    rw [mem_closedBall_zero_iff]
    have hxk : R₀ + 1 < ‖x k‖ := by
      linarith [hx_norm k, le_max_left R₀ 0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact norm_le_of_lip_at_inf hL (hglip j) hxk (hv k j)
  have hx_base : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by linarith [hx_norm k, le_max_right R₀ 0])
      tendsto_natCast_atTop_atTop
  obtain ⟨beta₀, v₀, ρ, hρ_mono, hbeta₀_mem, hbeta_lim_j, hv_lim_j, hv₀_mem⟩ :=
    extract_subseq_beta_v_lim hbeta'_mem hv_mem hx_base hv
  have hx_inf : Tendsto (fun k ↦ ‖x (ρ k)‖) atTop atTop := hx_base.comp hρ_mono.tendsto_atTop
  let w₀ : H := -∑ j, beta₀ j • v₀ j
  have hw'_lim : Tendsto (fun k ↦ w' (ρ k)) atTop (𝓝 w₀) := by
    have heq : (fun k ↦ w' (ρ k)) = fun k ↦ -∑ j, beta' (ρ k) j • v (ρ k) j := funext fun k ↦ by
      have hscaled : ∑ j, beta' (ρ k) j • v (ρ k) j + w' (ρ k) = 0 := by
        calc ∑ j, beta' (ρ k) j • v (ρ k) j + w' (ρ k)
            = (B (ρ k))⁻¹ • (∑ j, beta (ρ k) j • v (ρ k) j + w (ρ k)) := by
              rw [smul_add, Finset.smul_sum]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp [beta']; rw [smul_smul]
          _ = 0 := by rw [hsum (ρ k), smul_zero]
      exact eq_neg_of_add_eq_zero_right hscaled
    rw [heq]
    exact (tendsto_finset_sum_min Finset.univ fun j _ ↦ (hbeta_lim_j j).smul (hv_lim_j j)).neg
  have hw₀_mem : w₀ ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
    (VariationalAnalysis.mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone
      fun z _ ↦ ⟨1, zero_lt_one, hΩ_cl.inter Metric.isClosed_closedBall⟩).2
      ⟨x ∘ ρ, fun k ↦ w' (ρ k), fun k ↦ hxΩ (ρ k), hx_inf,
        fun k ↦ VariationalAnalysis.smul_mem_innerLimitingNormalCone (inv_nonneg.2 (hB_pos _).le)
          (hw (ρ k)), hw'_lim⟩
  have hbeta₀_sum : ∑ j, beta₀ j = 1 :=
    sum_eq_one_of_normalized_tendsto hB_pos hbeta_lim_j
  have hall0 := (satisfiesCQAtInfinity_iff.1 hcq) beta₀ v₀ w₀ (fun j ↦ (hbeta₀_mem j).1)
    hv₀_mem hw₀_mem (add_neg_cancel _)
  simp [hall0] at hbeta₀_sum

private lemma eventually_local_cq_ineqSet
    {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ}
    (hΩ_unbdd : ¬ Bornology.IsBounded Ω)
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g) :
    ∃ R > (0 : ℝ), ∀ x : H, R < ‖x‖ →
      ∀ (beta : Fin p → ℝ) (v : Fin p → H),
        (∀ j, 0 ≤ beta j) →
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) x) →
        ∑ j, beta j • v j = 0 → ∀ j, beta j = 0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ j ↦ Fin.elim0 j⟩
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hp)
  have h0Ω : (0 : H) ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
    VariationalAnalysis.zero_mem_normalConeAtInfinity_of_not_isBounded hΩ_unbdd
  obtain ⟨L, hL, R₀, _, hglip⟩ := uniform_lip_at_inf_fin hg_lip
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ x : H, max R₀ 0 + 1 + (k : ℝ) < ‖x‖ ∧
      ∃ (beta : Fin p → ℝ) (v : Fin p → H),
        (∀ j, 0 ≤ beta j) ∧
        (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal)) x) ∧
        ∑ j, beta j • v j = 0 ∧ ∃ j₀, beta j₀ ≠ 0 := fun k ↦
    hno (max R₀ 0 + 1 + (k : ℝ)) (by positivity)
  choose x hx_norm beta v hnn hv hsum hj₀ using hex
  let B : ℕ → ℝ := fun k ↦ ∑ j, beta k j
  have hB_pos : ∀ k, 0 < B k := fun k ↦ by
    obtain ⟨j₀, hj₀_ne⟩ := hj₀ k
    exact lt_of_lt_of_le (lt_of_le_of_ne (hnn k j₀) (Ne.symm hj₀_ne))
      (Finset.single_le_sum (fun j _ ↦ hnn k j) (Finset.mem_univ j₀))
  let beta' : ℕ → Fin p → ℝ := fun k j ↦ (B k)⁻¹ * beta k j
  have hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} :=
    fun k ↦ mem_pi_Icc_zero_one_div_sum (hnn k) (hB_pos k)
  have hv_mem : ∀ k : ℕ, v k ∈ {u : Fin p → H | ∀ j, u j ∈ Metric.closedBall (0 : H) L} := by
    intro k j
    rw [mem_closedBall_zero_iff]
    have hxk : R₀ + 1 < ‖x k‖ := by
      linarith [hx_norm k, le_max_left R₀ 0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact norm_le_of_lip_at_inf hL (hglip j) hxk (hv k j)
  have hx_base : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by linarith [hx_norm k, le_max_right R₀ 0])
      tendsto_natCast_atTop_atTop
  obtain ⟨beta₀, v₀, ρ, hρ_mono, hbeta₀_mem, hbeta_lim_j, hv_lim_j, hv₀_mem⟩ :=
    extract_subseq_beta_v_lim hbeta'_mem hv_mem hx_base hv
  have hsum₀ : ∑ j, beta₀ j • v₀ j = 0 := by
    have hlim_sum := tendsto_finset_sum_min Finset.univ fun j _ ↦
      (hbeta_lim_j j).smul (hv_lim_j j)
    have hzero : (fun k ↦ ∑ j, beta' (ρ k) j • v (ρ k) j) = fun _ ↦ 0 := funext fun k ↦ by
      have heq : ∑ j, beta' (ρ k) j • v (ρ k) j =
          (B (ρ k))⁻¹ • ∑ j, beta (ρ k) j • v (ρ k) j := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [beta']; rw [smul_smul]
      rw [heq, hsum (ρ k), smul_zero]
    rw [hzero] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hbeta₀_sum : ∑ j, beta₀ j = 1 :=
    sum_eq_one_of_normalized_tendsto hB_pos hbeta_lim_j
  have hall0 := (satisfiesCQAtInfinity_iff.1 hcq) beta₀ v₀ 0 (fun j ↦ (hbeta₀_mem j).1)
    hv₀_mem h0Ω (by simpa using hsum₀)
  simp [hall0] at hbeta₀_sum

/-- **Normal cone inclusion at infinity for inequality sets** (`equa-4`, `main.tex:414-443`):
when `Ω` is unbounded, every `g j` is Lipschitz at infinity, and `(CQ)` holds at infinity,
`N_C(∞) ⊆ pos {∂ g_j(∞)}` for `C = ineqSet g`. -/
theorem normalConeAtInfinity_ineqSet_subset
    {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ}
    (hΩ_unbdd : ¬ Bornology.IsBounded Ω)
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g) :
    VariationalAnalysis.normalConeAtInfinity (ineqSet g) ⊆
      posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (g j z : EReal))) := by
  have : Nontrivial H := nontrivial_of_not_isBounded hΩ_unbdd
  have h0Ω : (0 : H) ∈ VariationalAnalysis.normalConeAtInfinity Ω :=
    VariationalAnalysis.zero_mem_normalConeAtInfinity_of_not_isBounded hΩ_unbdd
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    exact zero_mem_posFamily fun j ↦
      VariationalAnalysis.nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity (hg_lip j)
  by_cases hp : p = 0
  · subst hp
    have hC_univ : ineqSet g = Set.univ := by ext x; simp
    rw [hC_univ, VariationalAnalysis.normalConeAtInfinity_univ, Set.mem_singleton_iff] at hu
    exact absurd hu hu0
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hp)
  obtain ⟨x, uSeq, _, hx_inf, hu_fre, hu_lim⟩ :=
    VariationalAnalysis.mem_normalConeAtInfinity_iff.1 hu
  obtain ⟨R_cq, _, hR_cq⟩ := eventually_local_cq_ineqSet hΩ_unbdd hg_lip hcq
  obtain ⟨L, hL, R₀, _, hglip⟩ := uniform_lip_at_inf_fin hg_lip
  let R : ℝ := max R_cq (R₀ + 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hpos_norm : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hu_lim.eventually (Metric.ball_mem_nhds u hpos_norm))
  let N₀ : ℕ := max N₁ N₂
  have hdecomp : ∀ k : ℕ, ∃ (beta : Fin p → ℝ) (v : Fin p → H),
      (∀ j, 0 ≤ beta j) ∧
      (∀ j, v j ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g j z : EReal))
        (x (N₀ + k))) ∧
      (∀ j, ‖v j‖ ≤ L) ∧
      uSeq (N₀ + k) = ∑ j, beta j • v j ∧
      0 < ∑ j, beta j := fun k ↦ by
    have hk_ge : N₀ ≤ N₀ + k := Nat.le_add_right N₀ k
    have hR_lt : R < ‖x (N₀ + k)‖ :=
      lt_of_lt_of_le (lt_add_one R) (hN₁ (N₀ + k) (le_trans (le_max_left _ _) hk_ge))
    have hR_cq_lt : R_cq < ‖x (N₀ + k)‖ := lt_of_le_of_lt (le_max_left _ _) hR_lt
    have hR₀_lt : R₀ + 1 < ‖x (N₀ + k)‖ := lt_of_le_of_lt (le_max_right _ _) hR_lt
    have hu_lim_k : uSeq (N₀ + k) ∈ VariationalAnalysis.innerLimitingNormalCone (ineqSet g)
        (x (N₀ + k)) :=
      VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        (hu_fre (N₀ + k))
    obtain ⟨beta, v, hnn, hv, hu_eq⟩ := innerLimitingNormalCone_ineqSet_subset
      (fun j ↦ isLocallyLipschitzAt_of_lip_at_inf hL.le (hglip j) hR₀_lt)
      (fun beta v hnn' _ hv' hsum' ↦ hR_cq _ hR_cq_lt beta v hnn' hv' hsum') hu_lim_k
    have hne0 : uSeq (N₀ + k) ≠ 0 := by
      intro h0
      have hball := hN₂ (N₀ + k) (le_trans (le_max_right _ _) hk_ge)
      rw [h0, dist_zero_left] at hball
      exact lt_irrefl _ hball
    have hj_nz : ∃ j₀, beta j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne0
      rw [hu_eq]
      simp [hall]
    obtain ⟨j₀, hj₀_ne⟩ := hj_nz
    have hB_pos : 0 < ∑ j, beta j :=
      lt_of_lt_of_le (lt_of_le_of_ne (hnn j₀) (Ne.symm hj₀_ne))
        (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₀))
    exact ⟨beta, v, hnn, hv, fun j ↦ norm_le_of_lip_at_inf hL (hglip j) hR₀_lt (hv j),
      hu_eq, hB_pos⟩
  choose beta v hnn hv hv_norm hu_eq hB_pos using hdecomp
  let B : ℕ → ℝ := fun k ↦ ∑ j, beta k j
  let beta' : ℕ → Fin p → ℝ := fun k j ↦ (B k)⁻¹ * beta k j
  have hbeta'_mem : ∀ k : ℕ, beta' k ∈ {μ : Fin p → ℝ | ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1} :=
    fun k ↦ mem_pi_Icc_zero_one_div_sum (hnn k) (hB_pos k)
  have hv_box : ∀ k : ℕ, v k ∈ {q : Fin p → H | ∀ j, q j ∈ Metric.closedBall (0 : H) L} :=
    fun k j ↦ mem_closedBall_zero_iff.2 (hv_norm k j)
  have hadd_N₀ : Tendsto (fun k : ℕ ↦ N₀ + k) atTop atTop := by
    simpa only [add_comm] using tendsto_add_atTop_nat N₀
  have hx_N₀ : Tendsto (fun k ↦ ‖x (N₀ + k)‖) atTop atTop := hx_inf.comp hadd_N₀
  obtain ⟨beta₀, v₀, ρ, hρ_mono, hbeta₀_mem, hbeta_lim_j, hv_lim_j, hv₀_mem⟩ :=
    extract_subseq_beta_v_lim hbeta'_mem hv_box hx_N₀ hv
  have hbeta₀_sum : ∑ j, beta₀ j = 1 :=
    sum_eq_one_of_normalized_tendsto hB_pos hbeta_lim_j
  have hu_shift : Tendsto (fun k ↦ uSeq (N₀ + ρ k)) atTop (𝓝 u) := by
    have hadd : Tendsto (fun k : ℕ ↦ N₀ + ρ k) atTop atTop := by
      simpa only [Function.comp_def, add_comm] using
        (tendsto_add_atTop_nat N₀).comp hρ_mono.tendsto_atTop
    exact hu_lim.comp hadd
  have hB_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∃ k ≥ N, B (ρ k) ≤ M := by
    by_contra hno
    push Not at hno
    have hB_inf : Tendsto (fun k ↦ B (ρ k)) atTop atTop := by
      refine tendsto_atTop.2 fun R' ↦ ?_
      obtain ⟨N, hN⟩ := hno (max R' 0) (le_max_right _ _)
      exact eventually_atTop.2 ⟨N, fun k hk ↦ le_trans (le_max_left R' 0) (hN k hk).le⟩
    have hinv0 : Tendsto (fun k ↦ (B (ρ k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hB_inf
    have hleft : Tendsto (fun k ↦ ∑ j, beta' (ρ k) j • v (ρ k) j) atTop (𝓝 0) := by
      have heq : (fun k ↦ ∑ j, beta' (ρ k) j • v (ρ k) j) =
          fun k ↦ (B (ρ k))⁻¹ • uSeq (N₀ + ρ k) := funext fun k ↦ by
        rw [hu_eq (ρ k), Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [beta']
        rw [smul_smul]
      rw [heq]
      simpa using hinv0.smul hu_shift
    have hright := tendsto_finset_sum_min Finset.univ fun j _ ↦
      (hbeta_lim_j j).smul (hv_lim_j j)
    have hsum0 : ∑ j, beta₀ j • v₀ j = 0 := tendsto_nhds_unique hright hleft
    have hall0 := (satisfiesCQAtInfinity_iff.1 hcq) beta₀ v₀ 0 (fun j ↦ (hbeta₀_mem j).1)
      hv₀_mem h0Ω (by simpa using hsum0)
    simp [hall0] at hbeta₀_sum
  obtain ⟨M, _, hM⟩ := hB_bdd
  have hex_sub : ∀ k : ℕ, ∃ m ≥ k, B (ρ m) ≤ M := hM
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
    fun _ prev ↦ Classical.choose (hex_sub (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (Classical.choose_spec (hex_sub (ψ k + 1))).1
    change ψ k < Classical.choose (hex_sub (ψ k + 1))
    omega
  have hψ_box : ∀ k : ℕ, B (ρ (ψ k)) ∈ Set.Icc (0 : ℝ) M := fun k ↦ by
    refine ⟨(hB_pos _).le, ?_⟩
    cases k with
    | zero => exact (Classical.choose_spec (hex_sub 0)).2
    | succ k => exact (Classical.choose_spec (hex_sub (ψ k + 1))).2
  obtain ⟨b₀, hb₀_mem, φ₃, hφ₃_mono, hb₀_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq hψ_box
  let σ : ℕ → ℕ := fun k ↦ ψ (φ₃ k)
  have hσ_mono : StrictMono σ := hψ_mono.comp hφ₃_mono
  have hu_sub_lim : Tendsto (fun k ↦ uSeq (N₀ + ρ (σ k))) atTop (𝓝 u) :=
    hu_shift.comp hσ_mono.tendsto_atTop
  have hsum_lim : Tendsto (fun k ↦ ∑ j, beta' (ρ (σ k)) j • v (ρ (σ k)) j) atTop
      (𝓝 (∑ j, beta₀ j • v₀ j)) :=
    (tendsto_finset_sum_min Finset.univ fun j _ ↦
      (hbeta_lim_j j).smul (hv_lim_j j)).comp hσ_mono.tendsto_atTop
  have hu_prod_lim : Tendsto (fun k ↦ uSeq (N₀ + ρ (σ k))) atTop
      (𝓝 (b₀ • ∑ j, beta₀ j • v₀ j)) := by
    have heq : (fun k ↦ uSeq (N₀ + ρ (σ k))) =
        fun k ↦ B (ρ (σ k)) • ∑ j, beta' (ρ (σ k)) j • v (ρ (σ k)) j := funext fun k ↦ by
      rw [hu_eq (ρ (σ k)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [beta', B]
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hB_pos _).ne', one_mul]
    rw [heq]
    exact hb₀_lim.smul hsum_lim
  have hu_eq_final : u = ∑ j, (b₀ * beta₀ j) • v₀ j := by
    have heq := tendsto_nhds_unique hu_sub_lim hu_prod_lim
    rw [heq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  exact ⟨fun j ↦ b₀ * beta₀ j, v₀, fun j ↦ mul_nonneg hb₀_mem.1 (hbeta₀_mem j).1,
    hv₀_mem, hu_eq_final⟩

/-- **Normal cone inclusion at infinity for the feasible set** (`equa-5`, `main.tex:445-456`):
under `(CQ)` at infinity, `N_F(∞) ⊆ pos {∂ g_j(∞)} + N_Ω(∞)` for `F = feasibleSet Ω g`. -/
theorem normalConeAtInfinity_feasibleSet_subset
    {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_unbdd : ¬ Bornology.IsBounded Ω)
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hcq : SatisfiesCQAtInfinity Ω g) :
    VariationalAnalysis.normalConeAtInfinity (feasibleSet Ω g) ⊆
      posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ (g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω := by
  have hC_cl : IsClosed (ineqSet g) := isClosed_ineqSet hg_lsc
  have hinter_cq : VariationalAnalysis.normalConeAtInfinity (ineqSet g) ∩
      (-VariationalAnalysis.normalConeAtInfinity Ω) ⊆ {0} := by
    intro u ⟨huC, huΩ⟩
    rw [Set.mem_neg] at huΩ
    obtain ⟨beta, v, hnn, hv, rfl⟩ :=
      normalConeAtInfinity_ineqSet_subset hΩ_unbdd hg_lip hcq huC
    have hsum0 : ∑ j, beta j • v j + (-∑ j, beta j • v j) = 0 := add_neg_cancel _
    have h0 := (satisfiesCQAtInfinity_iff.1 hcq) beta v (-∑ j, beta j • v j) hnn hv huΩ hsum0
    simp [h0]
  have hsplit := VariationalAnalysis.normalConeAtInfinity_inter_subset
    (fun z _ ↦ ⟨1, zero_lt_one, hC_cl.inter Metric.isClosed_closedBall⟩)
    (fun z _ ↦ ⟨1, zero_lt_one, hΩ_cl.inter Metric.isClosed_closedBall⟩)
    hinter_cq
  rw [feasibleSet_eq_inter, Set.inter_comm]
  exact hsplit.trans (Set.add_subset_add_right
    (normalConeAtInfinity_ineqSet_subset hΩ_unbdd hg_lip hcq))

private lemma sInf_image_coe_ereal_eq_iInf {α : Type*} (S : Set α) (φ : α → ℝ)
    (hS : S.Nonempty) (hbdd : ∃ M : ℝ, ∀ x ∈ S, M ≤ φ x) :
    ((sInf (φ '' S) : ℝ) : EReal) = ⨅ y ∈ S, (φ y : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨M, hM⟩ := hbdd
  have hne : (φ '' S).Nonempty := ⟨φ x₀, mem_image_of_mem φ hx₀⟩
  have hbelow : BddBelow (φ '' S) := ⟨M, fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hM z hz⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
    exact csInf_le hbelow (mem_image_of_mem φ hy)
  · have hle : ∀ y ∈ S, (⨅ z ∈ S, (φ z : EReal)) ≤ (φ y : EReal) := fun y hy ↦ iInf₂_le y hy
    have hbot : (⨅ z ∈ S, (φ z : EReal)) ≠ ⊥ :=
      ne_of_gt <| (EReal.bot_lt_coe M).trans_le
        (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (hM y hy))
    have htop : (⨅ z ∈ S, (φ z : EReal)) ≠ ⊤ :=
      ne_of_lt <| (iInf₂_le x₀ hx₀).trans_lt (EReal.coe_lt_top _)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact hle y hy

/-- **KKT necessary optimality condition at infinity** (`KKT-necessary-theorem`,
`main.tex:395-462`): under `(CQ)` at infinity, if `x k ∈ F` is a minimizing sequence for
`φ(x) = max_i f_i(x)` with `‖x k‖ → ∞`, then there exist `α ∈ ℝ^m_+ \ {0}`, `β ∈ ℝ^p_+`,
`u_i ∈ ∂ f_i(∞)`, `v_j ∈ ∂ g_j(∞)`, and `w ∈ N_Ω(∞)` with
`∑ α_i u_i + ∑ β_j v_j + w = 0`. -/
theorem kktNecessaryAtInfinity
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hbdd : ∃ M : ℝ, ∀ x ∈ feasibleSet Ω g,
      M ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x))
    (hcq : SatisfiesCQAtInfinity Ω g)
    {x : ℕ → H} (hx_mem : ∀ k, x k ∈ feasibleSet Ω g)
    (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hfx_lim : Tendsto (fun k ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i (x k)))
      atTop (𝓝 (sInf ((fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)) ''
        feasibleSet Ω g)))) :
    ∃ (alpha : Fin m → ℝ) (u : Fin m → H) (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
      (∀ i, 0 ≤ alpha i) ∧ alpha ≠ 0 ∧ (∀ j, 0 ≤ beta j) ∧
      (∀ i, u i ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) ∧
      (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) ∧
      w ∈ VariationalAnalysis.normalConeAtInfinity Ω ∧
      ∑ i, alpha i • u i + ∑ j, beta j • v j + w = 0 := by
  let φ : H → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)
  have hF_unbdd : ¬ Bornology.IsBounded (feasibleSet Ω g) := by
    intro hb
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 hx_inf (R + 1)).exists
    linarith [hR (x k) (hx_mem k)]
  have hΩ_unbdd : ¬ Bornology.IsBounded Ω := fun hb ↦
    hF_unbdd (hb.subset (fun z hz ↦ hz.1))
  have : Nontrivial H := nontrivial_of_not_isBounded hΩ_unbdd
  have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ_cl hg_lsc
  have hφ_lsc : LowerSemicontinuous φ := lsc_finset_sup' hf_lsc
  have hmax := maxRuleAtInfinity hf_lip
  have hfermat : (0 : H) ∈
      VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (φ z : EReal)) +
        VariationalAnalysis.normalConeAtInfinity (feasibleSet Ω g) := by
    refine thm56_fermatRuleAtInfinity (lsc_coe_ereal_min hφ_lsc) (fun _ ↦ EReal.coe_ne_bot _)
      hF_cl ?_ ?_ ?_ hx_mem hx_inf ?_
    · refine fun hb ↦ hF_unbdd (hb.subset fun z hz ↦ ⟨hz, EReal.coe_ne_top _⟩)
    · rw [hmax.2]
      rintro q ⟨hq0, _⟩
      exact hq0
    · obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, fun z hz ↦ EReal.coe_le_coe_iff.2 (hM z hz)⟩
    · rw [← sInf_image_coe_ereal_eq_iInf (feasibleSet Ω g) φ ⟨x 0, hx_mem 0⟩ hbdd]
      exact EReal.tendsto_coe.2 hfx_lim
  obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := hfermat
  obtain ⟨alpha, u, halpha_nn, halpha_sum, hu_mem, rfl⟩ := hmax.1 ha_mem
  have hb_sub := normalConeAtInfinity_feasibleSet_subset hΩ_cl hΩ_unbdd hg_lsc hg_lip hcq hb_mem
  obtain ⟨_, ⟨beta, v, hbeta_nn, hv_mem, rfl⟩, w, hw_mem, rfl⟩ := hb_sub
  have halpha_ne : alpha ≠ 0 := by
    intro h0
    simp [h0] at halpha_sum
  refine ⟨alpha, u, beta, v, w, halpha_nn, halpha_ne, hbeta_nn, hu_mem, hv_mem, hw_mem, ?_⟩
  simpa [add_assoc] using hab

/-- **Worked 1D minimax example at infinity** (`Example`, `main.tex:464-472`):
`f₁(x) = 1 / (|x| + 1)`, `f₂(x) = 0`, `g(x) = x`, `Ω = ℝ`, where `φ(x) = 1 / (|x| + 1)` has
infimum `0` not attained on `F`, satisfies `(CQ)` at infinity, and satisfies the KKT condition
at infinity. -/
theorem example_minimax_infinity :
    let f₁ : ℝ → ℝ := fun x ↦ 1 / (|x| + 1)
    let f₂ : ℝ → ℝ := fun _ ↦ 0
    let f : Fin 2 → ℝ → ℝ := ![f₁, f₂]
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let Ω : Set ℝ := Set.univ
    let φ : ℝ → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)
    VariationalAnalysis.IsLipschitzAtInfinity f₁ ∧
    VariationalAnalysis.IsLipschitzAtInfinity f₂ ∧
    VariationalAnalysis.IsLipschitzAtInfinity (g 0) ∧
    VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f₁ x : EReal)) = {0} ∧
    VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f₂ x : EReal)) = {0} ∧
    VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (g 0 x : EReal)) = {1} ∧
    VariationalAnalysis.normalConeAtInfinity Ω = {0} ∧
    SatisfiesCQAtInfinity Ω g ∧
    (∀ x : ℝ, φ x = 1 / (|x| + 1)) ∧
    sInf (φ '' feasibleSet Ω g) = 0 ∧
    (∀ x ∈ feasibleSet Ω g, φ x ≠ 0) ∧
    ∃ (alpha : Fin 2 → ℝ) (u : Fin 2 → ℝ) (beta : Fin 1 → ℝ) (v : Fin 1 → ℝ) (w : ℝ),
      (∀ i, 0 ≤ alpha i) ∧ alpha ≠ 0 ∧ (∀ j, 0 ≤ beta j) ∧
      (∀ i, u i ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) ∧
      (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) ∧
      w ∈ VariationalAnalysis.normalConeAtInfinity Ω ∧
      ∑ i, alpha i • u i + ∑ j, beta j • v j + w = 0 := by
  intro f₁ f₂ f g Ω φ
  have hf₁_lip : VariationalAnalysis.IsLipschitzAtInfinity f₁ := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x y hx hy ↦ ?_⟩
    dsimp [f₁]
    have hx_pos : (0 : ℝ) < |x| + 1 := by positivity
    have hy_pos : (0 : ℝ) < |y| + 1 := by positivity
    have hdiff : 1 / (|x| + 1) - 1 / (|y| + 1) = (|y| - |x|) / ((|x| + 1) * (|y| + 1)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hx_pos hy_pos), one_mul]
    have hnum : |(|y| - |x|)| ≤ |x - y| := by
      rw [abs_sub_comm x y]
      exact abs_abs_sub_abs_le_abs_sub y x
    have hden : (1 : ℝ) ≤ (|x| + 1) * (|y| + 1) := by nlinarith [abs_nonneg x, abs_nonneg y]
    exact (div_le_self (abs_nonneg _) hden).trans' (div_le_div_of_nonneg_right hnum (by positivity))
  have hf₂_lip : VariationalAnalysis.IsLipschitzAtInfinity f₂ :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simp [f₂]⟩
  have hg_lip : VariationalAnalysis.IsLipschitzAtInfinity (g 0) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun x y _ _ ↦ by simp [g]⟩
  have hf₁_sub :
      VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f₁ x : EReal)) = {0} := by
    ext u
    rw [Set.mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨x, d, hd, hx_inf, hd_lim⟩ :=
        VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.1 hu
      obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf 2)
      have hd_le : ∀ k ≥ N, ‖d k‖ ≤ (|x k| ^ 2)⁻¹ := by
        intro k hk
        have hxk2 : (2 : ℝ) ≤ |x k| := by simpa [Real.norm_eq_abs] using hN k hk
        have hwith : VariationalAnalysis.IsLocallyLipschitzWithAt ((|x k| ^ 2)⁻¹) f₁ (x k) := by
          refine ⟨by positivity, Metric.ball (x k) 1, Metric.ball_mem_nhds _ zero_lt_one,
            fun a ha b hb ↦ ?_⟩
          rw [Metric.mem_ball, Real.dist_eq] at ha hb
          have ha_ge : |x k| ≤ |a| + 1 := by
            have ha' : |x k - a| < 1 := by rwa [abs_sub_comm] at ha
            linarith [(abs_le.1 (abs_abs_sub_abs_le_abs_sub (x k) a)).2]
          have hb_ge : |x k| ≤ |b| + 1 := by
            have hb' : |x k - b| < 1 := by rwa [abs_sub_comm] at hb
            linarith [(abs_le.1 (abs_abs_sub_abs_le_abs_sub (x k) b)).2]
          have hden : |x k| ^ 2 ≤ (|a| + 1) * (|b| + 1) := by nlinarith
          have ha_pos : (0 : ℝ) < |a| + 1 := by positivity
          have hb_pos : (0 : ℝ) < |b| + 1 := by positivity
          have hdiff : f₁ a - f₁ b = (|b| - |a|) / ((|a| + 1) * (|b| + 1)) := by
            dsimp [f₁]; field_simp; ring
          rw [hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos), Real.norm_eq_abs]
          have hnum : |(|b| - |a|)| ≤ |a - b| := by
            rw [abs_sub_comm a b]; exact abs_abs_sub_abs_le_abs_sub b a
          calc |(|b| - |a|)| / ((|a| + 1) * (|b| + 1))
              ≤ |a - b| / ((|a| + 1) * (|b| + 1)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ |a - b| / |x k| ^ 2 :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
            _ = (|x k| ^ 2)⁻¹ * |a - b| := by ring
        have hclarke : d k ∈ VariationalAnalysis.clarkeGradSubdiff f₁ (x k) := by
          rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
            hwith.isLocallyLipschitzAt]
          exact subset_convexHull ℝ _ (hd k)
        exact hwith.norm_le_of_mem_clarkeGradSubdiff hclarke
      have hsq_lim : Tendsto (fun k ↦ (|x k| ^ 2)⁻¹) atTop (𝓝 0) := by
        have hnorm_sq : Tendsto (fun k ↦ |x k| ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (by simpa [Real.norm_eq_abs] using hx_inf)
        exact tendsto_inv_atTop_zero.comp hnorm_sq
      have hd_norm0 : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.2 ⟨N, hd_le⟩)
      exact norm_eq_zero.1 (tendsto_nhds_unique hd_lim.norm hd_norm0)
    · rintro rfl
      refine VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2 ?_
      let x : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
      let d : ℕ → ℝ := fun k ↦ -(((x k + 1) ^ 2)⁻¹)
      have hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
        have heq : (fun k ↦ ‖x k‖) = fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦ by
          dsimp [x]; exact Real.norm_of_nonneg (by positivity)
        rw [heq]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hd_lim : Tendsto d atTop (𝓝 0) := by
        have hadd : Tendsto (fun k : ℕ ↦ (x k + 1) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
              tendsto_const_nhds)
        simpa [d] using (tendsto_inv_atTop_zero.comp hadd).neg
      refine ⟨x, d, fun k ↦ ?_, hx_inf, hd_lim⟩
      have hloc : f₁ =ᶠ[𝓝 (x k)] fun t : ℝ ↦ (t + 1)⁻¹ := by
        filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < x k)] with t ht
        simp [f₁, abs_of_pos ht, one_div]
      have hderiv : HasDerivAt f₁ (d k) (x k) := by
        have hinv : HasDerivAt (fun t : ℝ ↦ (t + 1)⁻¹) (d k) (x k) := by
          rw [hasDerivAt_iff_tendsto_slope]
          have hxpos : 0 < x k + 1 := by dsimp [x]; positivity
          have hslope : slope (fun t : ℝ ↦ (t + 1)⁻¹) (x k) =ᶠ[𝓝[≠] (x k)]
              fun t : ℝ ↦ -(((t + 1) * (x k + 1))⁻¹) := by
            have hgt : Ioi (0 : ℝ) ∈ 𝓝[≠] (x k) :=
              nhdsWithin_le_nhds (eventually_gt_nhds (by dsimp [x]; positivity : (0 : ℝ) < x k))
            filter_upwards [self_mem_nhdsWithin, hgt] with t hne (ht0 : 0 < t)
            have hne' : t - x k ≠ 0 := sub_ne_zero.2 hne
            have hxne : x k + 1 ≠ 0 := hxpos.ne'
            have htpos : t + 1 ≠ 0 := by positivity
            rw [slope_def_field]
            field_simp
            ring
          refine Tendsto.congr' hslope.symm ?_
          have hlim : Tendsto (fun t : ℝ ↦ -(((t + 1) * (x k + 1))⁻¹)) (𝓝[≠] (x k))
              (𝓝 (-(((x k + 1) * (x k + 1))⁻¹))) :=
            ((((continuousAt_id.add continuousAt_const).mul
              continuousAt_const).tendsto.inv₀ (mul_pos hxpos hxpos).ne').neg).mono_left
              nhdsWithin_le_nhds
          simpa [d, sq] using hlim
        exact hinv.congr_of_eventuallyEq hloc
      have hfderiv : HasFDerivAt f₁ (innerSL ℝ (d k)) (x k) :=
        hderiv.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hfderiv.mem_frechetSubdiff
  have hf₂_sub :
      VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (f₂ x : EReal)) = {0} := by
    ext u
    rw [VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, d, hd, _, hd_lim⟩
      have hd0 : d = fun _ ↦ 0 := funext fun k ↦ by
        have hk := hd k
        rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
          VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
            (contDiffAt_const (c := (0 : ℝ))),
          Set.mem_singleton_iff, fderiv_const_apply, ← map_zero (innerSL ℝ)] at hk
        exact innerSL_inj.1 hk
      rw [hd0] at hd_lim
      exact (tendsto_nhds_unique hd_lim tendsto_const_nhds)
    · rintro rfl
      refine ⟨fun k ↦ (k : ℝ) + 1, fun _ ↦ 0, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
      · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
          VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
            (contDiffAt_const (c := (0 : ℝ))),
          Set.mem_singleton_iff, fderiv_const_apply, map_zero]
      · have heq : (fun k : ℕ ↦ ‖(k : ℝ) + 1‖) = fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦
          Real.norm_of_nonneg (by positivity)
        rw [heq]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hg_sub :
      VariationalAnalysis.limitingSubdiffAtInfinity (fun x ↦ (g 0 x : EReal)) = {1} := by
    ext u
    rw [VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, d, hd, _, hd_lim⟩
      have hd1 : d = fun _ ↦ 1 := funext fun k ↦ by
        have hk := hd k
        have heq : (fun x : ℝ ↦ (g 0 x : EReal)) = fun x ↦ ((id x : ℝ) : EReal) := rfl
        rw [heq, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
          VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_id,
          Set.mem_singleton_iff, fderiv_id] at hk
        have hid : ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (1 : ℝ) :=
          ContinuousLinearMap.ext fun _ ↦ by simp
        rw [hid] at hk
        exact innerSL_inj.1 hk
      rw [hd1] at hd_lim
      exact tendsto_nhds_unique hd_lim tendsto_const_nhds
    · rintro rfl
      refine ⟨fun k ↦ (k : ℝ) + 1, fun _ ↦ 1, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
      · have heq : (fun x : ℝ ↦ (g 0 x : EReal)) = fun x ↦ ((id x : ℝ) : EReal) := rfl
        rw [heq, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
          VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_id,
          Set.mem_singleton_iff, fderiv_id]
        exact ContinuousLinearMap.ext fun _ ↦ by simp
      · have heq : (fun k : ℕ ↦ ‖(k : ℝ) + 1‖) = fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦
          Real.norm_of_nonneg (by positivity)
        rw [heq]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hΩ_norm : VariationalAnalysis.normalConeAtInfinity Ω = {0} :=
    VariationalAnalysis.normalConeAtInfinity_univ
  have hcq : SatisfiesCQAtInfinity Ω g := by
    rw [satisfiesCQAtInfinity_iff]
    intro beta v w _ hv hw hsum j
    fin_cases j
    have hv0 : v 0 = 1 := by simpa [hg_sub] using hv 0
    have hw0 : w = 0 := by simpa [hΩ_norm] using hw
    simpa [hv0, hw0] using hsum
  have hφ_eq : ∀ x : ℝ, φ x = 1 / (|x| + 1) := fun x ↦ by
    have hf1_nonneg : 0 ≤ f₁ x := by dsimp [f₁]; positivity
    have hsup : φ x = max (f 0 x) (f 1 x) := by
      dsimp only [φ]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_univ 0))
          (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_univ 1))
    rw [hsup]
    simpa [f, f₁, f₂] using max_eq_left hf1_nonneg
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ by rw [hφ_eq x]; positivity
  have hF_iff : ∀ x, x ∈ feasibleSet Ω g ↔ x ≤ 0 := fun x ↦ by
    simp [mem_feasibleSet_iff, Ω, g]
  have hφ_inf : sInf (φ '' feasibleSet Ω g) = 0 := by
    have hne : (φ '' feasibleSet Ω g).Nonempty := ⟨φ 0, mem_image_of_mem φ ((hF_iff 0).2 le_rfl)⟩
    refine le_antisymm ?_ (le_csInf hne fun _ ⟨x, _, hfx⟩ ↦ hfx ▸ hφ_nonneg x)
    have hseq : Tendsto (fun k : ℕ ↦ φ (-(k : ℝ))) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ φ (-(k : ℝ))) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := funext fun k ↦ by
        rw [hφ_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto hseq (Eventually.of_forall fun k ↦
      csInf_le ⟨0, fun _ ⟨x, _, h⟩ ↦ h ▸ hφ_nonneg x⟩
        (mem_image_of_mem φ ((hF_iff _).2 (by simp))))
  have hφ_ne0 : ∀ x ∈ feasibleSet Ω g, φ x ≠ 0 := fun x _ ↦ by
    rw [hφ_eq x]
    positivity
  have hφ_lim : Tendsto (fun k : ℕ ↦ φ (-(k : ℝ))) atTop (𝓝 (sInf (φ '' feasibleSet Ω g))) := by
    rw [hφ_inf]
    have heq : (fun k : ℕ ↦ φ (-(k : ℝ))) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := funext fun k ↦ by
      rw [hφ_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hkkt := kktNecessaryAtInfinity (H := ℝ) (Ω := Ω) (f := f) (g := g)
    isClosed_univ
    (fun i ↦ by
      fin_cases i
      · exact (continuous_const.div (continuous_abs.add continuous_const) fun z ↦
          (add_pos_of_nonneg_of_pos (abs_nonneg z) zero_lt_one).ne').lowerSemicontinuous
      · exact continuous_const.lowerSemicontinuous)
    (fun j ↦ by fin_cases j; exact continuous_id.lowerSemicontinuous)
    (fun i ↦ by fin_cases i <;> [exact hf₁_lip; exact hf₂_lip])
    (fun j ↦ by fin_cases j; exact hg_lip)
    ⟨0, fun x _ ↦ hφ_nonneg x⟩
    hcq
    (x := fun k : ℕ ↦ -(k : ℝ))
    (fun k ↦ (hF_iff _).2 (by simp))
    (by
      have heq : (fun k : ℕ ↦ ‖-(k : ℝ)‖) = Nat.cast := funext fun k ↦ by
        rw [norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      rw [heq]
      exact tendsto_natCast_atTop_atTop)
    hφ_lim
  exact ⟨hf₁_lip, hf₂_lip, hg_lip, hf₁_sub, hf₂_sub, hg_sub, hΩ_norm, hcq, hφ_eq,
    hφ_inf, hφ_ne0, hkkt⟩

/-- **Sufficient optimality condition at infinity for minimax programming**
(`main.tex:474-480`): if `Ω` is closed, `f_i` and `g_j` are l.s.c. and Lipschitz at infinity,
`F = feasibleSet Ω g` is nonempty, `φ = max_i f_i` is bounded below on `F`, `(CQ)` holds at
infinity, and `0 ∉ co {∂ f_i(∞)} + pos {∂ g_j(∞)} + N_Ω(∞)`, then the global solution set of
`(P)` is nonempty and compact. -/
theorem minimaxSufficientAtInfinity
    {m p : ℕ} [NeZero m] {Ω : Set H} {f : Fin m → H → ℝ} {g : Fin p → H → ℝ}
    (hΩ_cl : IsClosed Ω)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hg_lsc : ∀ j, LowerSemicontinuous (g j))
    (hf_lip : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i))
    (hg_lip : ∀ j, VariationalAnalysis.IsLipschitzAtInfinity (g j))
    (hF_ne : (feasibleSet Ω g).Nonempty)
    (hbdd : ∃ M : ℝ, ∀ x ∈ feasibleSet Ω g,
      M ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x))
    (hcq : SatisfiesCQAtInfinity Ω g)
    (hno0 : (0 : H) ∉
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) +
        posFamily (fun j ↦ VariationalAnalysis.limitingSubdiffAtInfinity
          (fun z ↦ (g j z : EReal))) +
        VariationalAnalysis.normalConeAtInfinity Ω) :
    let φ : H → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)
    let sol : Set H := {x ∈ feasibleSet Ω g | IsMinOn φ (feasibleSet Ω g) x}
    sol.Nonempty ∧ IsCompact sol := by
  intro φ sol
  have hF_cl : IsClosed (feasibleSet Ω g) := isClosed_feasibleSet hΩ_cl hg_lsc
  have hφ_lsc : LowerSemicontinuous φ := lsc_finset_sup' hf_lsc
  by_cases hF_bdd : Bornology.IsBounded (feasibleSet Ω g)
  · have hF_cpt : IsCompact (feasibleSet Ω g) :=
      Metric.isCompact_iff_isClosed_bounded.2 ⟨hF_cl, hF_bdd⟩
    obtain ⟨xBar, hxBar_F, hxBar_min⟩ :=
      (hφ_lsc.lowerSemicontinuousOn (feasibleSet Ω g)).exists_isMinOn hF_ne hF_cpt
    have hsol_eq : sol = feasibleSet Ω g ∩ {z | φ z ≤ φ xBar} := by
      ext z
      constructor
      · rintro ⟨hzF, hz_min⟩
        exact ⟨hzF, hz_min hxBar_F⟩
      · rintro ⟨hzF, hle⟩
        exact ⟨hzF, fun y hy ↦ hle.trans (hxBar_min hy)⟩
    have hsol_cl : IsClosed sol := by
      rw [hsol_eq]
      exact hF_cl.inter (hφ_lsc.isClosed_preimage (φ xBar))
    exact ⟨⟨xBar, hxBar_F, hxBar_min⟩,
      hF_cpt.of_isClosed_subset hsol_cl (fun _ h ↦ h.1)⟩
  · have hΩ_unbdd : ¬ Bornology.IsBounded Ω := fun hb ↦
      hF_bdd (hb.subset (fun _ hz ↦ hz.1))
    have : Nontrivial H := nontrivial_of_not_isBounded hΩ_unbdd
    have hmax := maxRuleAtInfinity hf_lip
    have hno0_abs : (0 : H) ∉
        VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (φ z : EReal)) +
          VariationalAnalysis.normalConeAtInfinity (feasibleSet Ω g) := by
      intro h0
      apply hno0
      rw [add_assoc]
      exact (Set.add_subset_add hmax.1
        (normalConeAtInfinity_feasibleSet_subset hΩ_cl hΩ_unbdd hg_lsc hg_lip hcq)) h0
    have hcq_abs : VariationalAnalysis.horizonSubdiffAtInfinity (fun z ↦ (φ z : EReal)) ∩
        (-VariationalAnalysis.normalConeAtInfinity (feasibleSet Ω g)) ⊆ {0} := by
      rw [hmax.2]
      rintro q ⟨hq0, _⟩
      exact hq0
    obtain ⟨x₀, hx₀⟩ := hF_ne
    obtain ⟨M, hM⟩ := hbdd
    have habs := abstractSufficientCondition (lsc_coe_ereal_min hφ_lsc)
      (fun _ ↦ EReal.coe_ne_bot _) hF_cl ⟨x₀, hx₀, EReal.coe_ne_top _⟩ hcq_abs
      ⟨M, fun z hz ↦ EReal.coe_le_coe_iff.2 (hM z hz)⟩ hno0_abs
    have hsol_eq : {x ∈ feasibleSet Ω g | IsMinOn (fun z ↦ (φ z : EReal)) (feasibleSet Ω g) x} =
        sol := by
      ext z
      simp only [sol, Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal,
        EReal.coe_le_coe_iff]
    simpa only [hsol_eq] using habs

end MinimaxOptimality

end Papers.arxiv_2405_09869
