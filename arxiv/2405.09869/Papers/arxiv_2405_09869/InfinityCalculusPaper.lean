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
# Section 2.2 Normal Cone Intersection, Representations, and Sum Rules for `arXiv:2405.09869`

Formalizes the normal-cone intersection rule at infinity for coordinate projections
(`intersection-normal-cones`), limiting representations (`pro42`, `Remark`), and the sum rule at
infinity (`pro54`, `Remark`) from Section 2.2 of Nguyen Van Tuyen, Kwan Deok Bae, and Do Sang Kim,
*"Optimality conditions at infinity for nonsmooth minimax programming"* (`arXiv:2405.09869`).

## Main declarations

- `Papers.arxiv_2405_09869.normalConeAtInfinityProj_inter_subset` (`intersection-normal-cones`).
- `Papers.arxiv_2405_09869.prop42_limitingSubdiff`,
  `Papers.arxiv_2405_09869.prop42_horizonSubdiff`,
  `Papers.arxiv_2405_09869.prop42_horizonSubdiff_limsup_subset`,
  `Papers.arxiv_2405_09869.remark_charIndicator_infinity`.
- `Papers.arxiv_2405_09869.prop54_sum_rule`,
  `Papers.arxiv_2405_09869.remark_sum_qualification`.

## Source correspondence

- `main.tex:220-229`:
  `normalConeAtInfinityProj_inter_subset`.
- `main.tex:242-257` (`\label{pro42}`, Remark):
  `prop42_limitingSubdiff`, `prop42_horizonSubdiff`, `prop42_horizonSubdiff_limsup_subset`,
  `remark_charIndicator_infinity`.
- `main.tex:272-287` (`\label{pro54}`, Remark):
  `prop54_sum_rule`, `remark_sum_qualification`.

## Formalization Notes

- In `prop42_horizonSubdiff_limsup_subset` (`main.tex:247`), the singular subdifferential
  `∂^∞ f(x)` is interpreted via the repaired Mordukhovich definition
  `VariationalAnalysis.innerHorizonSubdiff` (see `Defs.lean` for the `def21` erratum witness).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

/-! ### Coordinate-Projected Intersection Rule at Infinity -/

section ProjectedIntersection

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma tendsto_proj_norm_atTop_of_dist_lt_one {n : ℕ} (I : Finset (Fin n))
    {x y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx_inf : Tendsto (fun k ↦ ‖coordProj I (x k)‖) atTop atTop)
    (hyx : ∀ k : ℕ, ‖y k - x k‖ < 1) :
    Tendsto (fun k ↦ ‖coordProj I (y k)‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (hx_inf.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hdiff : ‖coordProj I (y k) - coordProj I (x k)‖ < 1 := by
    rw [← map_sub]
    exact (norm_coordProj_le I (y k - x k)).trans_lt (hyx k)
  have htri : ‖coordProj I (x k)‖ ≤
      ‖coordProj I (y k)‖ + ‖coordProj I (y k) - coordProj I (x k)‖ := by
    calc ‖coordProj I (x k)‖ = ‖coordProj I (y k) - (coordProj I (y k) - coordProj I (x k))‖ :=
          by rw [sub_sub_cancel]
      _ ≤ ‖coordProj I (y k)‖ + ‖coordProj I (y k) - coordProj I (x k)‖ := norm_sub_le _ _
  linarith

private lemma mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (I : Finset (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ normalConeAtInfinityProj Ω I ↔
      ∃ (x w : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, x k ∈ Ω) ∧
        Tendsto (fun k ↦ ‖coordProj I (x k)‖) atTop atTop ∧
        (∀ k, w k ∈ VariationalAnalysis.innerLimitingNormalCone Ω (x k)) ∧
        Tendsto w atTop (𝓝 v) := by
  constructor
  · rintro ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩
    exact ⟨x, w, hxΩ, hx_inf,
      fun k ↦ VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone Ω _ (hw k),
      hw_lim⟩
  · rintro ⟨x, w, hxΩ, hx_inf, hw, hw_lim⟩
    have hex : ∀ k : ℕ, ∃ y ∈ Ω, ‖y - x k‖ < 1 ∧
        ∃ η ∈ VariationalAnalysis.innerFrechetNormalCone Ω y,
          dist η (w k) < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨u, η, huΩ, hu_lim, hη_lim, hη⟩ :=
        VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 (hw k)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hu_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hη_lim |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
      let m : ℕ := max N₁ N₂
      refine ⟨u m, huΩ m, ?_, η m, hη m, hN₂ m (le_max_right _ _)⟩
      simpa [dist_eq_norm] using hN₁ m (le_max_left _ _)
    choose y hyΩ hyx η hη hηw using hex
    exact ⟨y, η, hyΩ, tendsto_proj_norm_atTop_of_dist_lt_one I hx_inf hyx, hη,
      tendsto_of_dist_lt_one_div hηw hw_lim⟩

/-- **Normal cone intersection rule at infinity** for projected coordinates
(`intersection-normal-cones`, `main.tex:220-229`): if `Ω₁, Ω₂` are locally closed in `ℝ^n` and
satisfy `N_{Ω₁}(∞_I) ∩ (-N_{Ω₂}(∞_I)) ⊆ {0}` (in particular when `= {0}`), then
`N_{Ω₁ ∩ Ω₂}(∞_I) ⊆ N_{Ω₁}(∞_I) + N_{Ω₂}(∞_I)`. -/
theorem normalConeAtInfinityProj_inter_subset {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    (hΩ₁ : ∀ x ∈ Ω₁, ∃ r > (0 : ℝ), IsClosed (Ω₁ ∩ Metric.closedBall x r))
    (hΩ₂ : ∀ x ∈ Ω₂, ∃ r > (0 : ℝ), IsClosed (Ω₂ ∩ Metric.closedBall x r))
    (hcq : normalConeAtInfinityProj Ω₁ I ∩ (-normalConeAtInfinityProj Ω₂ I) ⊆ {0}) :
    normalConeAtInfinityProj (Ω₁ ∩ Ω₂) I ⊆
      normalConeAtInfinityProj Ω₁ I + normalConeAtInfinityProj Ω₂ I := by
  have hloc_cq : ∃ R > (0 : ℝ), ∀ x ∈ Ω₁ ∩ Ω₂, R < ‖coordProj I x‖ →
      VariationalAnalysis.innerLimitingNormalCone Ω₁ x ∩
        (-VariationalAnalysis.innerLimitingNormalCone Ω₂ x) ⊆ {0} := by
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ z ∈ Ω₁ ∩ Ω₂, (k : ℝ) + 1 < ‖coordProj I z‖ ∧
        ∃ u ∈ VariationalAnalysis.innerLimitingNormalCone Ω₁ z ∩
          (-VariationalAnalysis.innerLimitingNormalCone Ω₂ z), u ≠ 0 := by
      intro k
      obtain ⟨z, hz, hznorm, hnot_sub⟩ := hno ((k : ℝ) + 1) (by positivity)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨u, hu, hu0⟩ := hnot_sub
      simp only [mem_singleton_iff] at hu0
      exact ⟨z, hz, hznorm, u, hu, hu0⟩
    choose z hz hznorm u hu hu0 using hex
    let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖u k‖⁻¹ • u k
    have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu0 k))]
    obtain ⟨e₀, he₀_sphere, φ, hφ_mono, he_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq he_sphere
    have hz_inf : Tendsto (fun k ↦ ‖coordProj I (z (φ k))‖) atTop atTop :=
      (tendsto_atTop_mono (fun k ↦ (hznorm k).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
    have he₀_mem₁ : e₀ ∈ normalConeAtInfinityProj Ω₁ I :=
      (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨z ∘ φ, e ∘ φ, fun k ↦ (hz (φ k)).1, hz_inf,
          fun k ↦ VariationalAnalysis.smul_mem_innerLimitingNormalCone (by positivity)
            (hu (φ k)).1, he_lim⟩
    have he₀_mem₂ : -e₀ ∈ normalConeAtInfinityProj Ω₂ I :=
      (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨z ∘ φ, fun k ↦ -(e (φ k)), fun k ↦ (hz (φ k)).2, hz_inf,
          fun k ↦ by
            have hneg : -u (φ k) ∈ VariationalAnalysis.innerLimitingNormalCone Ω₂ (z (φ k)) :=
              (hu (φ k)).2
            simpa [e, smul_neg] using
              VariationalAnalysis.smul_mem_innerLimitingNormalCone (by positivity) hneg,
          he_lim.neg⟩
    have he₀_zero : e₀ = 0 := hcq ⟨he₀_mem₁, by simpa using he₀_mem₂⟩
    rw [mem_sphere_zero_iff_norm, he₀_zero, norm_zero] at he₀_sphere
    norm_num at he₀_sphere
  obtain ⟨R, _, hR⟩ := hloc_cq
  intro v ⟨x, w, hx, hx_inf, hw, hw_lim⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hsplit : ∀ k : ℕ, ∃ a b : EuclideanSpace ℝ (Fin n),
      (N₀ ≤ k → a ∈ VariationalAnalysis.innerLimitingNormalCone Ω₁ (x k) ∧
        b ∈ VariationalAnalysis.innerLimitingNormalCone Ω₂ (x k) ∧ a + b = w k) := by
    intro k
    by_cases hk : N₀ ≤ k
    · have hmem : w k ∈ VariationalAnalysis.innerLimitingNormalCone Ω₁ (x k) +
          VariationalAnalysis.innerLimitingNormalCone Ω₂ (x k) :=
        VariationalAnalysis.innerLimitingNormalCone_inter_subset
          (hΩ₁ _ (hx k).1) (hΩ₂ _ (hx k).2)
          (hR _ (hx k) (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk)))
          (VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ (hw k))
      obtain ⟨a, ha, b, hb, hab⟩ := hmem
      exact ⟨a, b, fun _ ↦ ⟨ha, hb, hab⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose a b hab using hsplit
  by_cases ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∃ k ≥ N, ‖a k‖ ≤ M
  · obtain ⟨M, _, hM⟩ := ha_bdd
    have hex_sub : ∀ k : ℕ, ∃ m ≥ N₀ + k, ‖a m‖ ≤ M := fun k ↦ hM (N₀ + k)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
      fun _ prev ↦ Classical.choose (hex_sub (prev + 1))
    have hψ_ge : ∀ k : ℕ, N₀ ≤ ψ k := by
      intro k
      induction k with
      | zero => exact le_trans (Nat.le_add_right N₀ 0) (Classical.choose_spec (hex_sub 0)).1
      | succ k _ =>
        exact le_trans (Nat.le_add_right N₀ _) (Classical.choose_spec (hex_sub (ψ k + 1))).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
      have hspec : N₀ + (ψ k + 1) ≤ Classical.choose (hex_sub (ψ k + 1)) :=
        (Classical.choose_spec (hex_sub (ψ k + 1))).1
      change ψ k < Classical.choose (hex_sub (ψ k + 1))
      omega
    have ha_ball : ∀ k : ℕ, a (ψ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M := by
      intro k
      rw [mem_closedBall_zero_iff]
      induction k with
      | zero => exact (Classical.choose_spec (hex_sub 0)).2
      | succ k _ => exact (Classical.choose_spec (hex_sub (ψ k + 1))).2
    obtain ⟨a₀, _, φ, hφ_mono, ha_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) M).tendsto_subseq ha_ball
    let ρ : ℕ → ℕ := ψ ∘ φ
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have hρ_ge : ∀ k : ℕ, N₀ ≤ ρ k := fun k ↦ hψ_ge (φ k)
    have hb_lim : Tendsto (b ∘ ρ) atTop (𝓝 (v - a₀)) := by
      have heq : (b ∘ ρ) = fun k ↦ w (ρ k) - a (ρ k) := funext fun k ↦
        eq_sub_of_add_eq' (hab (ρ k) (hρ_ge k)).2.2
      rw [heq]
      exact (hw_lim.comp hρ_mono.tendsto_atTop).sub ha_lim
    refine ⟨a₀, ?_, v - a₀, ?_, add_sub_cancel a₀ v⟩
    · exact (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨x ∘ ρ, a ∘ ρ, fun k ↦ (hx (ρ k)).1, hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ (hab (ρ k) (hρ_ge k)).1, ha_lim⟩
    · exact (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨x ∘ ρ, b ∘ ρ, fun k ↦ (hx (ρ k)).2, hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ (hab (ρ k) (hρ_ge k)).2.1, hb_lim⟩
  · push Not at ha_bdd
    have ha_inf : Tendsto (fun k ↦ ‖a k‖) atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := ha_bdd (max B 0) (le_max_right _ _)
      exact eventually_atTop.2 ⟨N, fun k hk ↦ le_trans (le_max_left B 0) (hN k hk).le⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 ha_inf 1)
    let N₂ : ℕ := max N₀ N₁
    let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖a (N₂ + k)‖⁻¹ • a (N₂ + k)
    have ha_pos : ∀ k : ℕ, 0 < ‖a (N₂ + k)‖ := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (ha_pos k).ne']
    obtain ⟨e₀, he₀_sphere, φ, hφ_mono, he_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq he_sphere
    let ρ : ℕ → ℕ := fun k ↦ N₂ + φ k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left (hφ_mono hij) N₂
    have hρ_ge : ∀ k : ℕ, N₀ ≤ ρ k := fun k ↦
      le_trans (le_max_left _ _) (Nat.le_add_right _ _)
    have hb_scale_lim : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k)) atTop (𝓝 (-e₀)) := by
      have hdiff : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹ • w (ρ k)) atTop (𝓝 0) := by
        have hinv0 : Tendsto (fun k ↦ ‖a (ρ k)‖⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (ha_inf.comp hρ_mono.tendsto_atTop)
        simpa using hinv0.smul (hw_lim.comp hρ_mono.tendsto_atTop)
      have heq : (fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k)) =
          fun k ↦ ‖a (ρ k)‖⁻¹ • w (ρ k) - e (φ k) := by
        funext k
        have hsum : a (ρ k) + b (ρ k) = w (ρ k) := (hab (ρ k) (hρ_ge k)).2.2
        calc ‖a (ρ k)‖⁻¹ • b (ρ k)
            = ‖a (ρ k)‖⁻¹ • (w (ρ k) - a (ρ k)) := by rw [← hsum, add_sub_cancel_left]
          _ = ‖a (ρ k)‖⁻¹ • w (ρ k) - e (φ k) := by simp [e, ρ, smul_sub]
      rw [heq]
      simpa using hdiff.sub he_lim
    have he₀_mem₁ : e₀ ∈ normalConeAtInfinityProj Ω₁ I :=
      (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨x ∘ ρ, e ∘ φ, fun k ↦ (hx (ρ k)).1, hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ VariationalAnalysis.smul_mem_innerLimitingNormalCone
            (inv_nonneg.2 (ha_pos (φ k)).le) (hab (ρ k) (hρ_ge k)).1, he_lim⟩
    have he₀_mem₂ : -e₀ ∈ normalConeAtInfinityProj Ω₂ I :=
      (mem_normalConeAtInfinityProj_iff_exists_innerLimitingNormalCone I).2
        ⟨x ∘ ρ, fun k ↦ ‖a (ρ k)‖⁻¹ • b (ρ k), fun k ↦ (hx (ρ k)).2,
          hx_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ VariationalAnalysis.smul_mem_innerLimitingNormalCone
            (inv_nonneg.2 (ha_pos (φ k)).le) (hab (ρ k) (hρ_ge k)).2.1, hb_scale_lim⟩
    have he₀_zero : e₀ = 0 := hcq ⟨he₀_mem₁, by simpa using he₀_mem₂⟩
    rw [mem_sphere_zero_iff_norm, he₀_zero, norm_zero] at he₀_sphere
    norm_num at he₀_sphere

end ProjectedIntersection

/-! ### Limiting Representations (`pro42`), Indicator Remark, and Sum Rules (`pro54`) -/

section SubdiffAtInfinityProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Limiting representation of `∂f(∞)`** (`pro42`, `main.tex:245`):
`∂f(∞) = Limsup_{x → ∞} ∂f(x)`. -/
theorem prop42_limitingSubdiff (f : H → EReal) :
    VariationalAnalysis.limitingSubdiffAtInfinity f =
      {u | ∃ (x d : ℕ → H), (∀ k, d k ∈ VariationalAnalysis.innerLimitingSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto d atTop (𝓝 u)} := by
  ext u
  exact VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff

/-- **Limiting representation of `∂^∞ f(∞)`** (`pro42`, `main.tex:246`):
`∂^∞ f(∞) = Limsup_{x → ∞, r ↓ 0} r ∂f(x)`. -/
theorem prop42_horizonSubdiff [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥) :
    VariationalAnalysis.horizonSubdiffAtInfinity f =
      {u | ∃ (x d : ℕ → H) (r : ℕ → ℝ), (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
        (∀ k, d k ∈ VariationalAnalysis.innerLimitingSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ r k • d k) atTop (𝓝 u)} := by
  ext u
  exact VariationalAnalysis.mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff hf hbot

/-- **Outer-limit inclusion for `∂^∞ f(∞)`** (`pro42`, `main.tex:247`, using repaired
`VariationalAnalysis.innerHorizonSubdiff`): `Limsup_{x → ∞} ∂^∞ f(x) ⊆ ∂^∞ f(∞)`. -/
theorem prop42_horizonSubdiff_limsup_subset [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : LowerSemicontinuous f) :
    {u | ∃ (x w : ℕ → H), (∀ k, w k ∈ VariationalAnalysis.innerHorizonSubdiff f (x k)) ∧
        Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto w atTop (𝓝 u)} ⊆
      VariationalAnalysis.horizonSubdiffAtInfinity f := by
  rintro u ⟨x, w, hw, hx_inf, hw_lim⟩
  have hfin : ∀ k : ℕ, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤ := fun k ↦ by
    have hk := VariationalAnalysis.mem_innerHorizonSubdiff_iff.1 (hw k)
    exact ⟨VariationalAnalysis.ne_bot_of_mem_horizonSubdiff hk,
      VariationalAnalysis.ne_top_of_mem_horizonSubdiff hk⟩
  refine ⟨x, fun k ↦ WithLp.toLp 2 (w k, (0 : ℝ)), hfin, hx_inf, fun k ↦ ?_, hw_lim,
    tendsto_const_nhds⟩
  exact (VariationalAnalysis.mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    (hf.isLocallyLowerSemicontinuousAt (hfin k).1 (hfin k).2)).1 (hw k)

/-- **Remark on indicator functions at infinity** (`main.tex:250-257`):
`∂ δ_Ω(∞) = ∂^∞ δ_Ω(∞) = N_Ω(∞)`. -/
theorem remark_charIndicator_infinity [CompleteSpace H] (Ω : Set H) :
    VariationalAnalysis.limitingSubdiffAtInfinity (VariationalAnalysis.charIndicator Ω) =
        VariationalAnalysis.normalConeAtInfinity Ω ∧
      VariationalAnalysis.horizonSubdiffAtInfinity (VariationalAnalysis.charIndicator Ω) =
        VariationalAnalysis.normalConeAtInfinity Ω :=
  ⟨VariationalAnalysis.limitingSubdiffAtInfinity_charIndicator,
    VariationalAnalysis.horizonSubdiffAtInfinity_charIndicator⟩

/-- **Sum rules at infinity** (`pro54`, `main.tex:272-282`): under the singular qualification
condition at infinity, `∂(∑ f_i)(∞) ⊆ ∑ ∂f_i(∞)` and `∂^∞(∑ f_i)(∞) ⊆ ∑ ∂^∞ f_i(∞)`. -/
theorem prop54_sum_rule [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]
    {f : ι → H → EReal} (hf : ∀ i, LowerSemicontinuous (f i)) (hbot : ∀ i z, f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i, u i ∈ VariationalAnalysis.horizonSubdiffAtInfinity (f i)) →
      ∑ i, u i = 0 → ∀ i, u i = 0) :
    VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ ∑ i, f i z) ⊆
        ∑ i, VariationalAnalysis.limitingSubdiffAtInfinity (f i) ∧
      VariationalAnalysis.horizonSubdiffAtInfinity (fun z ↦ ∑ i, f i z) ⊆
        ∑ i, VariationalAnalysis.horizonSubdiffAtInfinity (f i) :=
  ⟨VariationalAnalysis.limitingSubdiffAtInfinity_sum_ereal_subset hf hbot hcq,
    VariationalAnalysis.horizonSubdiffAtInfinity_sum_ereal_subset hf hbot hcq⟩

/-- **Automatic sum qualification remark** (`main.tex:283-287`): the singular qualification
condition holds at infinity when all summands except possibly one `i₀` are Lipschitz at
infinity. -/
theorem remark_sum_qualification [CompleteSpace H] [Nontrivial H] {ι : Type*} [Fintype ι]
    (i₀ : ι) {f : ι → H → EReal}
    (hf_lip : ∀ i ≠ i₀, ∃ g : H → ℝ, VariationalAnalysis.IsLipschitzAtInfinity g ∧
      f i = fun z ↦ (g z : EReal)) :
    ∀ u : ι → H, (∀ i, u i ∈ VariationalAnalysis.horizonSubdiffAtInfinity (f i)) →
      ∑ i, u i = 0 → ∀ i, u i = 0 :=
  VariationalAnalysis.singularQualificationAtInfinity_of_isLipschitzAtInfinity i₀ hf_lip

end SubdiffAtInfinityProps

end Papers.arxiv_2405_09869
