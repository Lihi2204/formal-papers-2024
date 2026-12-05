module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v1), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_04860.SmoothConvex

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Deterministic and Separable-Hilbert Stochastic Opial Weak Convergence (`arxiv-2403.04860`)

Deterministic Opial weak convergence in real Hilbert spaces and separable-Hilbert almost-sure weak
convergence to a Borel-measurable minimizer-valued random variable, used in Section 4.1 of Hedy
Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient
method with general extrapolation coefficients"* (`arXiv:2403.04860v1`).

## Main declarations

- `Papers.«arxiv-2403.04860».existsUnique_mem_and_tendsto_toWeakSpace_of_exists_tendsto_norm`:
  deterministic Opial weak convergence on real Hilbert spaces.
- `Papers.«arxiv-2403.04860».ae_exists_measurable_argmin_tendsto_toWeakSpace`: separable-Hilbert
  almost-sure weak convergence to a Borel-measurable minimizer-valued random variable.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v1`):
- Opial's lemma and countable-dense uniformity argument in separable Hilbert spaces
  (proof of `\label{thm:SNAG}`, claim `\label{thm:Thm-Nest-stoch-claim3}`, lines 1056–1116):
  `Papers.«arxiv-2403.04860».existsUnique_mem_and_tendsto_toWeakSpace_of_exists_tendsto_norm`,
  `Papers.«arxiv-2403.04860».ae_exists_measurable_argmin_tendsto_toWeakSpace`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2403_04860

section DeterministicOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma eq_of_tendsto_subseq_toWeakSpace_of_exists_tendsto_norm
    {S : Set H} {x : ℕ → H}
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun j ↦ toWeakSpace ℝ H (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hnorm z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hnorm z₂ hz₂
  have hdiff : Tendsto (fun k ↦ ‖x k - z₁‖ ^ 2 - ‖x k - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun j ↦ ‖x (φ j) - z₁‖ ^ 2 - ‖x (φ j) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun j ↦ ‖x (ψ j) - z₁‖ ^ 2 - ‖x (ψ j) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun j ↦ ⟪z₁ - z₂, x (φ j)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun j ↦ ⟪z₁ - z₂, x (ψ j)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun j ↦ ‖x (φ j) - z₁‖ ^ 2 - ‖x (φ j) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun j ↦ (hid (x (φ j))).symm
  have hψ_rhs : Tendsto (fun j ↦ ‖x (ψ j) - z₁‖ ^ 2 - ‖x (ψ j) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun j ↦ (hid (x (ψ j))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Opial's lemma (deterministic weak convergence)**: in a complete real inner product space `H`,
if `x : ℕ → H` is bounded, `k ↦ ‖x k - z‖` converges for every `z ∈ S`, and every weak cluster
point of `x` belongs to `S`, then `x` converges weakly to a unique `x_star ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_exists_tendsto_norm
    {S : Set H} {x : ℕ → H}
    (hbdd : Bornology.IsBounded (Set.range x))
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! x_star : H,
      x_star ∈ S ∧ Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
    let D := (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
    let v : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp D)
    refine ⟨v, ContinuousLinearMap.ext fun ℓ ↦ ?_⟩
    set w : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hℓ : ℓ = InnerProductSpace.toDual ℝ H w :=
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply ℓ).symm
    have hv : InnerProductSpace.toDual ℝ H v = Φ.comp D :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply (Φ.comp D)
    calc NormedSpace.inclusionInDoubleDual ℝ H v ℓ
        = ℓ v := rfl
      _ = ⟪w, v⟫_ℝ := by rw [hℓ, InnerProductSpace.toDual_apply_apply]
      _ = ⟪v, w⟫_ℝ := real_inner_comm v w
      _ = (Φ.comp D) w := by rw [← hv, InnerProductSpace.toDual_apply_apply]
      _ = Φ ℓ := by
          have hDw : D w = ℓ := by
            rw [hℓ]
            rfl
          rw [ContinuousLinearMap.comp_apply, hDw]
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨x_star, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hx_star_mem : x_star ∈ S := hcluster φ₀ hφ₀ x_star hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = x_star :=
      eq_of_tendsto_subseq_toWeakSpace_of_exists_tendsto_norm hnorm hψ hφ₀ hz_mem hx_star_mem
        hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end DeterministicOpial

section StochasticOpial

private lemma closedBall_eq_iInter_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} (hD : Dense D) (y : H) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall y r = ⋂ u ∈ D, {x : H | ⟪x - y, u - y⟫_ℝ ≤ r * ‖u - y‖} := by
  ext x
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx u _
    exact (real_inner_le_norm (x - y) (u - y)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · intro h
    have hxcl : x ∈ seqClosure D := seqClosure_eq_closure D ▸ hD x
    obtain ⟨u, huD, hu_lim⟩ := hxcl
    have hlim_lhs : Tendsto (fun n ↦ ⟪x - y, u n - y⟫_ℝ) atTop (𝓝 ⟪x - y, x - y⟫_ℝ) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).tendsto x |>.comp hu_lim
    have hlim_rhs : Tendsto (fun n ↦ r * ‖u n - y‖) atTop (𝓝 (r * ‖x - y‖)) :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x |>.comp hu_lim
    have hle : ⟪x - y, x - y⟫_ℝ ≤ r * ‖x - y‖ :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ h (u n) (huD n))
    rw [real_inner_self_eq_norm_sq] at hle
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · exact h0.symm.trans_le hr
    · exact le_of_mul_le_mul_right (by simpa [sq] using hle) hpos

private lemma measurable_of_forall_measurable_inner_right
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {g : Ω → H} (hg : ∀ v : H, Measurable fun ω ↦ ⟪g ω, v⟫_ℝ) :
    Measurable g := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hball_meas : ∀ y : H, ∀ r : ℝ, 0 ≤ r → MeasurableSet (g ⁻¹' Metric.closedBall y r) := by
    intro y r hr
    rw [closedBall_eq_iInter_inner hDd y hr, preimage_iInter₂]
    refine MeasurableSet.biInter hDc fun u _ ↦ ?_
    have hset : g ⁻¹' {x : H | ⟪x - y, u - y⟫_ℝ ≤ r * ‖u - y‖} =
        {ω : Ω | ⟪g ω, u - y⟫_ℝ ≤ ⟪y, u - y⟫_ℝ + r * ‖u - y‖} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_sub_left]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset]
    exact measurableSet_le (hg (u - y)) measurable_const
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hU_eq : U = ⋃ y ∈ D, ⋃ n : ℕ, ⋃ (_ : Metric.closedBall y (1 / ((n : ℝ) + 1)) ⊆ U),
      Metric.closedBall y (1 / ((n : ℝ) + 1)) := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ ↦ iUnion_subset fun _ ↦
      iUnion_subset fun hsub ↦ hsub)
    intro x hxU
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr_pos)
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hyD, hy_ball⟩ := Metric.mem_closure_iff.mp (hDd x) (1 / ((n : ℝ) + 1)) hn_pos
    have hsub : Metric.closedBall y (1 / ((n : ℝ) + 1)) ⊆ U := by
      intro z hz
      rw [Metric.mem_closedBall] at hz
      have hdist : dist z x < r := calc
        dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ ≤ 1 / ((n : ℝ) + 1) + dist x y := by rw [dist_comm y x]; exact add_le_add hz le_rfl
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by gcongr
        _ < r / 2 + r / 2 := by
            have hn' : 1 / ((n : ℝ) + 1) < r / 2 := by simpa [one_div] using hn
            exact add_lt_add hn' hn'
        _ = r := add_halves r
      exact hrU hdist
    refine mem_iUnion₂.mpr ⟨y, hyD, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hsub, ?_⟩⟩⟩
    rw [Metric.mem_closedBall]
    exact hy_ball.le
  rw [hU_eq, preimage_iUnion₂]
  refine MeasurableSet.biUnion hDc fun y _ ↦ ?_
  rw [preimage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ ↦ hball_meas y (1 / ((n : ℝ) + 1)) (by positivity)

/-- **Separable-Hilbert stochastic Opial weak convergence theorem**: on a separable real Hilbert
space `H` with measure `μ`, if `hf : IsConvexLSmoothMin f L` and
`x : ℕ → Ω → H` is measurable, `μ`-a.e. bounded, `μ`-a.e. minimizing (`f (x k ω) → ⨅ z, f z`),
and for every `x_star ∈ argmin f` satisfies `∀ᵐ ω ∂μ, ∃ l, ‖x k ω - x_star‖ → l`, then there
exists a Borel-measurable random variable `x_inf : Ω → H` valued everywhere in `argmin f` such that
`x k ω ⇀ x_inf ω` weakly for `μ`-almost every `ω`. -/
theorem ae_exists_measurable_argmin_tendsto_toWeakSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {x : ℕ → Ω → H}
    (hx_meas : ∀ k, Measurable (x k))
    (hx_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun k ↦ x k ω))
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 (⨅ z, f z)))
    (hanchor : ∀ x_star ∈ {z : H | IsMinOn f Set.univ z},
      ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - x_star‖) atTop (𝓝 l)) :
    ∃ x_inf : Ω → H, Measurable x_inf ∧ (∀ ω, IsMinOn f Set.univ (x_inf ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (x_inf ω))) := by
  classical
  let S : Set H := {z : H | IsMinOn f Set.univ z}
  obtain ⟨U_sub, hU_sub_c, hU_sub_dense⟩ := TopologicalSpace.exists_countable_dense S
  let U : Set H := Subtype.val '' U_sub
  have hUS : U ⊆ S := Subtype.coe_image_subset S U_sub
  have hUc : U.Countable := hU_sub_c.image Subtype.val
  have hSU : S ⊆ closure U := fun z hz ↦ by
    have hmem : (⟨z, hz⟩ : S) ∈ closure U_sub := by
      rw [hU_sub_dense.closure_eq]
      exact Set.mem_univ _
    have himg : z ∈ Subtype.val '' closure U_sub := ⟨⟨z, hz⟩, hmem, rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val himg
  let Ω_bdd : Set Ω := {ω | ∃ C : ℕ, ∀ k : ℕ, ‖x k ω‖ ≤ (C : ℝ)}
  let Ω_lim : Set Ω := {ω | ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
    |f (x k ω) - ⨅ z, f z| < (1 : ℝ) / ((m : ℝ) + 1)}
  let Ω_cauchy : H → Set Ω := fun u ↦ {ω | ∀ m : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
    |‖x p ω - u‖ - ‖x q ω - u‖| < (1 : ℝ) / ((m : ℝ) + 1)}
  let Ω_anc : Set Ω := ⋂ u ∈ U, Ω_cauchy u
  let Ω_good : Set Ω := Ω_bdd ∩ Ω_lim ∩ Ω_anc
  have hΩ_bdd_meas : MeasurableSet Ω_bdd := by
    have heq : Ω_bdd = ⋃ C : ℕ, ⋂ k : ℕ, {ω | ‖x k ω‖ ≤ (C : ℝ)} := by
      ext ω; simp [Ω_bdd]
    rw [heq]
    exact MeasurableSet.iUnion fun C ↦ MeasurableSet.iInter fun k ↦
      measurableSet_le (continuous_norm.measurable.comp (hx_meas k)) measurable_const
  have hΩ_lim_meas : MeasurableSet Ω_lim := by
    have heq : Ω_lim = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N,
        {ω | |f (x k ω) - ⨅ z, f z| < (1 : ℝ) / ((m : ℝ) + 1)} := by
      ext ω; simp [Ω_lim]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt
      ((continuous_abs.comp (hf.continuous.sub continuous_const)).measurable.comp (hx_meas k))
      measurable_const
  have hΩ_cauchy_meas : ∀ u : H, MeasurableSet (Ω_cauchy u) := fun u ↦ by
    have heq : Ω_cauchy u = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ p ≥ N, ⋂ q ≥ N,
        {ω | |‖x p ω - u‖ - ‖x q ω - u‖| < (1 : ℝ) / ((m : ℝ) + 1)} := by
      ext ω; simp [Ω_cauchy]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hp : Measurable fun ω ↦ ‖x p ω - u‖ :=
      (continuous_id.sub continuous_const).norm.measurable.comp (hx_meas p)
    have hq : Measurable fun ω ↦ ‖x q ω - u‖ :=
      (continuous_id.sub continuous_const).norm.measurable.comp (hx_meas q)
    exact measurableSet_lt (continuous_abs.measurable.comp (hp.sub hq)) measurable_const
  have hΩ_good_meas : MeasurableSet Ω_good :=
    (hΩ_bdd_meas.inter hΩ_lim_meas).inter (MeasurableSet.biInter hUc fun u _ ↦ hΩ_cauchy_meas u)
  have hΩ_bdd_ae : ∀ᵐ ω ∂μ, ω ∈ Ω_bdd := by
    filter_upwards [hx_bdd] with ω hω
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hω
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact ⟨N, fun k ↦ (hC (x k ω) (Set.mem_range_self k)).trans hN⟩
  have hΩ_lim_ae : ∀ᵐ ω ∂μ, ω ∈ Ω_lim := by
    filter_upwards [hf_lim] with ω hω m
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨N, fun k hk ↦ by simpa only [Real.dist_eq] using hN k hk⟩
  have hΩ_anc_ae : ∀ᵐ ω ∂μ, ω ∈ Ω_anc := by
    have hu_ae : ∀ u ∈ U, ∀ᵐ ω ∂μ, ω ∈ Ω_cauchy u := fun u hu ↦ by
      filter_upwards [hanchor u (hUS hu)] with ω ⟨l, hl⟩ m
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun p hp q hq ↦ by simpa only [Real.dist_eq] using hN p hp q hq⟩
    have hball := (ae_ball_iff hUc).mpr hu_ae
    filter_upwards [hball] with ω hω
    exact Set.mem_iInter₂.mpr hω
  have hΩ_good_ae : ∀ᵐ ω ∂μ, ω ∈ Ω_good := by
    filter_upwards [hΩ_bdd_ae, hΩ_lim_ae, hΩ_anc_ae] with ω h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  have h_opial : ∀ ω ∈ Ω_good, ∃! x_star : H,
      x_star ∈ S ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    rintro ω ⟨⟨hω_bdd, hω_lim⟩, hω_anc⟩
    have hbdd_ω : Bornology.IsBounded (Set.range fun k ↦ x k ω) := by
      obtain ⟨C, hC⟩ := hω_bdd
      refine isBounded_iff_forall_norm_le.mpr ⟨(C : ℝ), ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hC k
    have hlim_ω : Tendsto (fun k ↦ f (x k ω)) atTop (𝓝 (⨅ z, f z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hω_lim m
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN k hk).trans (by simpa [one_div] using hm)
    have hnorm_ω : ∀ x_star ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - x_star‖) atTop (𝓝 l) := by
      intro x_star hx_star
      have hcauchy : CauchySeq (fun k ↦ ‖x k ω - x_star‖) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨u, huU, hu_dist⟩ := Metric.mem_closure_iff.mp (hSU hx_star) (ε / 3) (by positivity)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
        obtain ⟨N, hN⟩ := Set.mem_iInter₂.mp hω_anc u huU m
        refine ⟨N, fun p hp q hq ↦ ?_⟩
        have h1 : |‖x p ω - x_star‖ - ‖x p ω - u‖| ≤ ‖u - x_star‖ :=
          (abs_norm_sub_norm_le (x p ω - x_star) (x p ω - u)).trans_eq
            (by rw [sub_sub_sub_cancel_left])
        have h2 : |‖x q ω - u‖ - ‖x q ω - x_star‖| ≤ ‖u - x_star‖ :=
          (abs_norm_sub_norm_le (x q ω - u) (x q ω - x_star)).trans_eq
            (by rw [sub_sub_sub_cancel_left, norm_sub_rev])
        have hu_norm : ‖u - x_star‖ < ε / 3 := by
          simpa only [dist_eq_norm, norm_sub_rev] using hu_dist
        have hmid : |‖x p ω - u‖ - ‖x q ω - u‖| < ε / 3 :=
          (hN p hp q hq).trans (by simpa [one_div] using hm)
        rw [Real.dist_eq]
        calc |‖x p ω - x_star‖ - ‖x q ω - x_star‖|
            = |(‖x p ω - x_star‖ - ‖x p ω - u‖) +
                ((‖x p ω - u‖ - ‖x q ω - u‖) + (‖x q ω - u‖ - ‖x q ω - x_star‖))| := by
              congr 1; ring
          _ ≤ |‖x p ω - x_star‖ - ‖x p ω - u‖| +
                |(‖x p ω - u‖ - ‖x q ω - u‖) + (‖x q ω - u‖ - ‖x q ω - x_star‖)| :=
              abs_add_le _ _
          _ ≤ |‖x p ω - x_star‖ - ‖x p ω - u‖| +
                (|‖x p ω - u‖ - ‖x q ω - u‖| + |‖x q ω - u‖ - ‖x q ω - x_star‖|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ < ε := by linarith
      exact cauchySeq_tendsto_of_complete hcauchy
    have hcluster_ω : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
        Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j) ω)) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S := by
      intro φ hφ z hz_weak
      have hf_sub : Tendsto (fun j ↦ f (x (φ j) ω)) atTop (𝓝 (⨅ y, f y)) :=
        hlim_ω.comp hφ.tendsto_atTop
      have htan : ∀ j, f z + ⟪gradient f z, x (φ j) ω - z⟫_ℝ ≤ f (x (φ j) ω) := fun j ↦
        apply_add_inner_gradient_le hf.convexOn hf.differentiable (x (φ j) ω) z
      have hinner_lim : Tendsto (fun j ↦ ⟪gradient f z, x (φ j) ω - z⟫_ℝ) atTop (𝓝 0) := by
        have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak)
          (innerSL ℝ (gradient f z))
        simpa only [innerSL_apply_apply, sub_self, inner_sub_right] using
          hev.sub_const ⟪gradient f z, z⟫_ℝ
      have hle_inf : f z ≤ ⨅ y, f y := by
        simpa only [add_zero] using le_of_tendsto_of_tendsto (tendsto_const_nhds.add hinner_lim)
          hf_sub (Eventually.of_forall htan)
      have heq_inf : f z = ⨅ y, f y := le_antisymm hle_inf (ciInf_le hf.bddBelow_range z)
      exact hf.mem_argmin_iff_eq_iInf.mpr heq_inf
    exact existsUnique_mem_and_tendsto_toWeakSpace_of_exists_tendsto_norm
      hbdd_ω hnorm_ω hcluster_ω
  obtain ⟨x₀, hx₀⟩ := hf.argmin_nonempty
  let x_inf : Ω → H := fun ω ↦ if hω : ω ∈ Ω_good then Classical.choose (h_opial ω hω) else x₀
  have hx_inf_meas : Measurable x_inf := by
    refine measurable_of_forall_measurable_inner_right fun v ↦ ?_
    have heq : (fun ω ↦ ⟪x_inf ω, v⟫_ℝ) =
        fun ω ↦ if ω ∈ Ω_good then
          (liminf (fun k ↦ (⟪x k ω, v⟫_ℝ : EReal)) atTop).toReal
        else ⟪x₀, v⟫_ℝ := by
      ext ω
      by_cases hω : ω ∈ Ω_good
      · have hx_eq : x_inf ω = Classical.choose (h_opial ω hω) := dite_eq_left hω
        have hite_eq : (if ω ∈ Ω_good then
            (liminf (fun k ↦ (⟪x k ω, v⟫_ℝ : EReal)) atTop).toReal else ⟪x₀, v⟫_ℝ) =
            (liminf (fun k ↦ (⟪x k ω, v⟫_ℝ : EReal)) atTop).toReal :=
          ite_eq_left hω
        rw [hite_eq]
        have hweak := (Classical.choose_spec (h_opial ω hω)).1.2
        have hlim_inner : Tendsto (fun k ↦ ⟪x k ω, v⟫_ℝ) atTop (𝓝 ⟪x_inf ω, v⟫_ℝ) := by
          have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ v)
          simpa only [hx_eq, innerSL_apply_apply, real_inner_comm v] using hev
        have hlim_ereal :
            Tendsto (fun k ↦ (⟪x k ω, v⟫_ℝ : EReal)) atTop (𝓝 (⟪x_inf ω, v⟫_ℝ : EReal)) :=
          (continuous_coe_real_ereal.tendsto _).comp hlim_inner
        rw [hlim_ereal.liminf_eq, EReal.toReal_coe]
      · have hx_eq : x_inf ω = x₀ := dite_eq_right hω
        have hite_eq : (if ω ∈ Ω_good then
            (liminf (fun k ↦ (⟪x k ω, v⟫_ℝ : EReal)) atTop).toReal else ⟪x₀, v⟫_ℝ) =
            ⟪x₀, v⟫_ℝ :=
          ite_eq_right hω
        rw [hx_eq, hite_eq]
    rw [heq]
    refine Measurable.ite hΩ_good_meas ?_ measurable_const
    have hterm : ∀ k : ℕ, Measurable fun ω ↦ (⟪x k ω, v⟫_ℝ : EReal) := fun k ↦
      measurable_coe_real_ereal.comp
        ((continuous_id.inner continuous_const).measurable.comp (hx_meas k))
    exact measurable_ereal_toReal.comp (Measurable.liminf hterm)
  refine ⟨x_inf, hx_inf_meas, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ Ω_good
    · have hx_eq : x_inf ω = Classical.choose (h_opial ω hω) := dite_eq_left hω
      rw [hx_eq]
      exact (Classical.choose_spec (h_opial ω hω)).1.1
    · have hx_eq : x_inf ω = x₀ := dite_eq_right hω
      rw [hx_eq]
      exact hx₀
  · filter_upwards [hΩ_good_ae] with ω hω
    have hx_eq : x_inf ω = Classical.choose (h_opial ω hω) := dite_eq_left hω
    rw [hx_eq]
    exact (Classical.choose_spec (h_opial ω hω)).1.2

end StochasticOpial

end Papers.arxiv_2403_04860
