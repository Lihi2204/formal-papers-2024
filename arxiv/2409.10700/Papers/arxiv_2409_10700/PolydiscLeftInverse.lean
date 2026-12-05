module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Zwonek, "Burns-Krantz rigidity
   in non-smooth domains", arXiv:2409.10700, https://arxiv.org/abs/2409.10700, DOI:
   https://doi.org/10.4153/S0008439525000311. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2409_10700.DiscRigidity

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.RadialUniqueness

/-!
# Polydisc Left-Inverse Uniqueness and Unimodular Boundary Coordinate Rigidity

This module formalizes the left-inverse uniqueness remark and unimodular boundary coordinate
rigidity step of Section 2 of Włodzimierz Zwonek's *Burns-Krantz rigidity in non-smooth domains*
(`arXiv:2409.10700`) on `Metric.ball (0 : Fin n → ℂ) 1`.

## Main declarations

- `mem_polydisc_iff`, `norm_le_one_of_mem_frontier_polydisc`, `mem_frontier_polydisc_iff`,
  `polydisc_eq_coord_of_eqOn_single`: open unit polydisc boundary geometry and slice-to-polydisc
  coordinate extension via Carathéodory bounds and F. & M. Riesz radial uniqueness.
- `polydisc_isComplexGeodesic_of_coord_id`, `polydisc_unique_left_inverse`,
  `polydisc_unique_left_inverse_at`, `polydisc_isLeftInverse_iff`: existence of complex geodesics
  and full `↔` characterization of the coordinate projection as the unique left inverse for
  polydisc geodesics whose other components are non-automorphisms.
- `exists_nonaut_geodesic_coord`, `polydisc_burns_krantz_boundary_coords`: boundary-regular
  non-automorphism coordinate interpolation and rigidity of unimodular boundary coordinates
  `‖p i‖ = 1` under `IsBurnsKrantzAt`.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 2 Remark (lines
  312–321) and the first part of the proof of Theorem 2.2 (`\label{theorem:burns-krantz-polydisc}`,
  lines 330–343).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate NNReal

/-! ### Polydisc geometry, slice extension, and fixed-point Schwarz helpers -/

section Helpers

/-- Membership characterization for the open unit polydisc `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem mem_polydisc_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ Metric.ball (0 : Fin n → ℂ) 1 ↔ ∀ i : Fin n, ‖z i‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]

/-- Every coordinate of a boundary point of `Metric.ball (0 : Fin n → ℂ) 1` has norm at most
`1`. -/
theorem norm_le_one_of_mem_frontier_polydisc {n : ℕ} {p : Fin n → ℂ}
    (hp : p ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1)) (i : Fin n) : ‖p i‖ ≤ 1 := by
  have hs : p ∈ Metric.sphere (0 : Fin n → ℂ) 1 := Metric.frontier_ball_subset_sphere hp
  rw [Metric.mem_sphere, dist_zero_right] at hs
  exact (norm_le_pi_norm p i).trans_eq hs

/-- Boundary characterization for `Metric.ball (0 : Fin n → ℂ) 1` when `n ≥ 1`. -/
theorem mem_frontier_polydisc_iff {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℂ} :
    p ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1) ↔
      (∀ i : Fin n, ‖p i‖ ≤ 1) ∧ ∃ i : Fin n, ‖p i‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [frontier_ball (0 : Fin n → ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun hp ↦ ⟨fun i ↦ (norm_le_pi_norm p i).trans_eq hp, ?_⟩, fun ⟨hle, i₀, hi₀⟩ ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hnorm : ‖p‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i ↦
      ((norm_le_pi_norm p i).trans_eq hp).lt_of_ne (hlt i)
    linarith
  · exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hle) (hi₀ ▸ norm_le_pi_norm p i₀)

private lemma one_sub_ne_zero_of_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h0
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hz1
  exact lt_irrefl 1 hz1

private lemma circleMap_zero_eq (r θ : ℝ) :
    circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [circleMap]

/-- **Slice-to-polydisc coordinate extension**: if `H : (Fin n → ℂ) → ℂ` is a holomorphic map
from `Metric.ball (0 : Fin n → ℂ) 1` into `Metric.ball (0 : ℂ) 1` satisfying
`H (Pi.single i₀ ζ) = ζ` on `Metric.ball (0 : ℂ) 1`, then `H z = z i₀` on the entire polydisc
`Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisc_eq_coord_of_eqOn_single {n : ℕ} {H : (Fin n → ℂ) → ℂ} {i₀ : Fin n}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : Fin n → ℂ) 1))
    (hH_maps : Set.MapsTo H (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hsingle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, H (Pi.single i₀ ζ) = ζ) :
    ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, H z = z i₀ := by
  intro z hz
  let z' : Fin n → ℂ := Function.update z i₀ 0
  have hz'_mem : z' ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    rw [mem_polydisc_iff] at hz ⊢
    intro j
    by_cases hj : j = i₀ <;> simp [z', hj, hz j]
  let r : ℝ := ‖z'‖
  have hr_lt : r < 1 := by simpa [r, Metric.mem_ball, dist_zero_right] using hz'_mem
  rcases eq_or_lt_of_le (norm_nonneg z') with hr0 | hr_pos
  · have hz'0 : z' = 0 := norm_eq_zero.mp hr0.symm
    have hzeq : z = Pi.single i₀ (z i₀) := by
      ext j
      by_cases hj : j = i₀
      · simp [hj]
      · simpa [z', hj] using congrFun hz'0 j
    rw [hzeq, Pi.single_eq_same]
    exact hsingle (z i₀)
      (by simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz i₀)
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let emb : ℂ → (Fin n → ℂ) := fun w ↦ Function.update z i₀ w
    let h : ℂ → ℂ := fun w ↦ H (emb w) - w
    have hemb_diff : Differentiable ℂ emb := differentiable_pi.mpr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [emb]
      · simp [emb, hj, differentiable_const]
    have hemb_maps : Set.MapsTo emb (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
      fun w hw ↦ by
        rw [mem_polydisc_iff] at hz ⊢
        intro j
        by_cases hj : j = i₀
        · subst hj; simpa [emb, Metric.mem_ball, dist_zero_right] using hw
        · simpa [emb, hj] using hz j
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
      (hH_diff.comp hemb_diff.differentiableOn hemb_maps).sub differentiableOn_id
    have hh_bdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ 2 := fun w hw ↦ by
      have h1 : ‖H (emb w)‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hH_maps (hemb_maps hw)
      have h2 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      calc
        ‖h w‖ ≤ ‖H (emb w)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h1.le h2.le
        _ = 2 := by norm_num
    have hE_vol : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; simp
    have hlim : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun ρ : ℝ ↦ h (circleMap 0 ρ θ)) (𝓝[<] 1) (𝓝 0) := by
      intro θ _
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds
      have hbound_lim :
          Tendsto (fun ρ : ℝ ↦ (1 - ρ) * ((1 + r) / (1 - r)) + (1 - ρ)) (𝓝[<] 1) (𝓝 0) := by
        simpa using (h1.mul_const ((1 + r) / (1 - r))).add h1
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
      let u : ℂ → (Fin n → ℂ) :=
        fun ζ ↦ Function.update ((ζ / (r : ℂ)) • z') i₀ (circleMap 0 ρ θ)
      have hu_diff : Differentiable ℂ u := differentiable_pi.mpr fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp [u, differentiable_const]
        · simp only [u, Function.update_of_ne hj, Pi.smul_apply, smul_eq_mul]
          exact (differentiable_id.div_const (r : ℂ)).mul_const (z' j)
      have hu_maps : Set.MapsTo u (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
        fun ζ hζ ↦ mem_polydisc_iff.mpr fun j ↦ by
          by_cases hj : j = i₀
          · subst hj
            simpa [u, circleMap_zero_eq, norm_mul, Complex.norm_exp_ofReal_mul_I,
              Real.norm_of_nonneg hρ0.le] using hρ1
          · simp only [u, Function.update_of_ne hj, Pi.smul_apply, smul_eq_mul, norm_mul, norm_div,
              Complex.norm_real]
            rw [Real.norm_of_nonneg hr_pos.le]
            have hζ_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
            calc
              ‖ζ‖ / r * ‖z' j‖ ≤ ‖ζ‖ / r * r :=
                mul_le_mul_of_nonneg_left (norm_le_pi_norm z' j) (by positivity)
              _ = ‖ζ‖ := div_mul_cancel₀ _ hr_pos.ne'
              _ < 1 := hζ_lt
      let Fcar : ℂ → ℂ := fun ζ ↦ 1 - Complex.exp (-(θ : ℂ) * Complex.I) * H (u ζ)
      have hFcar_car : Complex.IsCaratheodoryOnDisc Fcar := by
        rw [Complex.isCaratheodoryOnDisc_iff]
        refine ⟨(differentiableOn_const 1).sub ((differentiableOn_const _).mul
          (hH_diff.comp hu_diff.differentiableOn hu_maps)), fun ζ hζ ↦ ?_⟩
        have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
          simpa [neg_mul] using Complex.norm_exp_ofReal_mul_I (-θ)
        have hHu : ‖H (u ζ)‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hH_maps (hu_maps hζ)
        have hre_le : (Complex.exp (-(θ : ℂ) * Complex.I) * H (u ζ)).re ≤ 1 :=
          (Complex.re_le_norm _).trans (by rw [norm_mul, hexp, one_mul]; exact hHu.le)
        dsimp only [Fcar]
        rw [Complex.sub_re, Complex.one_re]
        linarith
      have hFcar0 : Fcar 0 = ((1 - ρ : ℝ) : ℂ) := by
        have hu0 : u 0 = Pi.single i₀ (circleMap 0 ρ θ) := by
          ext j; by_cases hj : j = i₀ <;> simp [u, hj]
        have hcir_mem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, circleMap_zero_eq, norm_mul,
            Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hρ0.le]
          exact hρ1
        dsimp only [Fcar]
        rw [hu0, hsingle _ hcir_mem, circleMap_zero_eq]
        have hmul_exp : Complex.exp (-(θ : ℂ) * Complex.I) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (ρ : ℂ) := by
          calc
            _ = (ρ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
                  Complex.exp ((θ : ℂ) * Complex.I)) := by ring
            _ = (ρ : ℂ) := by rw [← Complex.exp_add]; simp
        rw [hmul_exp]; push_cast; ring
      have hFcar0_re : (Fcar 0).re = 1 - ρ := by rw [hFcar0]; simp
      have hcar_bd := hFcar_car.norm_le_re_zero_mul_one_add_div_one_sub
        (by rw [hFcar0]; simp) (by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          exact hr_lt)
      rw [hFcar0_re, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hcar_bd
      have hur : u (r : ℂ) = emb (circleMap 0 ρ θ) := by
        ext j; by_cases hj : j = i₀ <;> simp [u, emb, z', hj, div_self hr_ne]
      have hF_diff_eq : ‖H (emb (circleMap 0 ρ θ)) - circleMap 0 1 θ‖ = ‖Fcar (r : ℂ)‖ := by
        have hmul_exp : Complex.exp ((θ : ℂ) * Complex.I) * Fcar (r : ℂ) =
            circleMap 0 1 θ - H (emb (circleMap 0 ρ θ)) := by
          dsimp only [Fcar]; rw [hur, mul_sub, mul_one, ← mul_assoc, ← Complex.exp_add]
          simp [circleMap_zero_eq]
        rw [← norm_sub_rev (circleMap 0 1 θ), ← hmul_exp, norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have hcir_diff : ‖circleMap 0 1 θ - circleMap 0 ρ θ‖ = 1 - ρ := by
        rw [circleMap_zero_eq, circleMap_zero_eq]
        have hsub : ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
            ((1 - ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sub_pos.mpr hρ1).le]
      have htri : h (circleMap 0 ρ θ) =
          (H (emb (circleMap 0 ρ θ)) - circleMap 0 1 θ) +
            (circleMap 0 1 θ - circleMap 0 ρ θ) := by dsimp only [h]; ring
      calc
        ‖h (circleMap 0 ρ θ)‖ ≤ ‖H (emb (circleMap 0 ρ θ)) - circleMap 0 1 θ‖ +
              ‖circleMap 0 1 θ - circleMap 0 ρ θ‖ := htri ▸ norm_add_le _ _
        _ ≤ (1 - ρ) * ((1 + r) / (1 - r)) + (1 - ρ) := by rw [hF_diff_eq, hcir_diff]; gcongr
    have heq0 := TauCeti.eqOn_const_ball_of_tendsto_circleMap hh_diff hh_bdd hE_vol hlim
    have hz_eq := heq0 (by
      simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz i₀)
    dsimp only [h, emb] at hz_eq
    simpa [Function.update_self] using sub_eq_zero.mp hz_eq

end Helpers

/-! ### Uniqueness of left inverses on the polydisc (Section 2, Remark) -/

section UniqueLeftInverse

private lemma not_isBiholomorphicOn_ball_implies_norm_deriv_lt_one_at_zero {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hφ0 : φ 0 = 0)
    (hnot : ¬ Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ‖deriv φ 0‖ < 1 := by
  have hmaps_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ 0) 1) :=
    hφ0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hφ_maps hw)
  have hle : ‖deriv φ 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hφ_diff hmaps_cl one_pos
  refine hle.lt_of_ne fun heq ↦ hnot ?_
  obtain ⟨c, hc, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hφ_diff hmaps_cl ⟨0, Metric.mem_ball_self one_pos, by simpa [dslope_same] using heq⟩
  have hc_norm : ‖c‖ = 1 := by simpa using hc
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  have hinv_maps : Set.MapsTo (fun w : ℂ ↦ c⁻¹ * w) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hc_norm, inv_one, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  refine Complex.IsBiholomorphicOn.of_inv hφ_diff (differentiableOn_id.const_mul c⁻¹)
    hφ_maps hinv_maps (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · have hw_eq := haff hw
    simp only [hφ0, zero_add, sub_zero, smul_eq_mul] at hw_eq
    rw [hw_eq, mul_comm w c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  · have hw_eq := haff (hinv_maps hw)
    simp only [hφ0, zero_add, sub_zero, smul_eq_mul] at hw_eq
    rw [hw_eq, mul_comm (c⁻¹ * w) c, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

/-- **Uniqueness of left inverses on the polydisc (coordinate-general form)**: if `a i₀ = id`
and for each `j ≠ i₀`, `a j` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1` that is not
biholomorphic onto `Metric.ball 0 1`, then the `i₀`-th coordinate projection `z ↦ z i₀` is the
unique left inverse of `λ ↦ (fun j ↦ a j λ)` on `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisc_unique_left_inverse_at {n : ℕ} (i₀ : Fin n)
    {a : Fin n → ℂ → ℂ} (ha₀ : a i₀ = id)
    (ha_diff : ∀ j, j ≠ i₀ → DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1))
    (ha_maps : ∀ j, j ≠ i₀ → Set.MapsTo (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (ha_not : ∀ j, j ≠ i₀ →
      ¬ Complex.IsBiholomorphicOn (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {G : (Fin n → ℂ) → ℂ}
    (hG : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a j lam) G) :
    ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, G z = z i₀ := by
  have ha_diff_all : ∀ j, DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; rw [ha₀]; exact differentiableOn_id
    · exact ha_diff j hj
  have ha_maps_all : ∀ j, Set.MapsTo (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; rw [ha₀]; exact Set.mapsTo_id _
      · exact ha_maps j hj
  let b : Fin n → ℂ := fun j ↦ a j 0
  have hb_mem : b ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    rw [mem_polydisc_iff]
    intro j
    simpa [b, Metric.mem_ball, dist_zero_right] using ha_maps_all j (Metric.mem_ball_self one_pos)
  have hnb_mem : -b ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hb_mem
  have hb_i₀ : b i₀ = 0 := by simp [b, ha₀]
  let a' : Fin n → ℂ → ℂ := fun j lam ↦
    (a j lam - b j) / (1 - starRingEnd ℂ (b j) * a j lam)
  have ha'_i₀ : a' i₀ = id := by ext lam; simp [a', ha₀, hb_i₀]
  have ha'_zero : ∀ j, a' j 0 = 0 := fun j ↦ by simp [a', b]
  have ha'_diff : ∀ j, DifferentiableOn ℂ (a' j) (Metric.ball (0 : ℂ) 1) := fun j ↦
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_polydisc_iff.mp hb_mem j))
      |>.comp (ha_diff_all j) (ha_maps_all j)
  have ha'_maps : ∀ j, Set.MapsTo (a' j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun j ↦ (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_polydisc_iff.mp hb_mem j)).comp (ha_maps_all j)
  have ha'_not : ∀ j, j ≠ i₀ →
      ¬ Complex.IsBiholomorphicOn (a' j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro j hj hbih
    have hbj_lt : ‖b j‖ < 1 := mem_polydisc_iff.mp hb_mem j
    have hnbj_lt : ‖-b j‖ < 1 := by simpa using hbj_lt
    let m_inv : ℂ → ℂ := fun w ↦ (w - (-b j)) / (1 - starRingEnd ℂ (-b j) * w)
    have hm_inv_bih :
        Complex.IsBiholomorphicOn m_inv (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      Complex.IsBiholomorphicOn.of_inv
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnbj_lt)
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hbj_lt)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnbj_lt)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hbj_lt)
        (by simpa [m_inv] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnbj_lt)
        (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hbj_lt)
    have hcomp_bih := hm_inv_bih.comp hbih
    have heq_a : ∀ lam ∈ Metric.ball (0 : ℂ) 1, (m_inv ∘ a' j) lam = a j lam := fun lam hlam ↦
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hbj_lt (ha_maps_all j hlam)
    rw [Complex.isBiholomorphicOn_iff] at hcomp_bih
    obtain ⟨_, hbij, g, hg_diff, hleft, hright⟩ := hcomp_bih
    have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw
      rw [hleft hx]
      exact hx
    refine ha_not j hj ?_
    rw [Complex.isBiholomorphicOn_iff]
    exact ⟨ha_diff_all j, hbij.congr heq_a, g, hg_diff,
      fun lam hlam ↦ by rw [← heq_a lam hlam]; exact hleft hlam,
      fun w hw ↦ by rw [← heq_a (g w) (hg_maps hw)]; exact hright hw⟩
  have ha'_deriv_lt : ∀ j, j ≠ i₀ → ‖deriv (a' j) 0‖ < 1 := fun j hj ↦
    not_isBiholomorphicOn_ball_implies_norm_deriv_lt_one_at_zero
      (ha'_diff j) (ha'_maps j) (ha'_zero j) (ha'_not j hj)
  obtain ⟨G', hG'_def⟩ : ∃ G' : (Fin n → ℂ) → ℂ, G' = G ∘ Complex.polydiscMoebius (-b) := ⟨_, rfl⟩
  have hG'_diff : DifferentiableOn ℂ G' (Metric.ball (0 : Fin n → ℂ) 1) := by
    rw [hG'_def]
    exact hG.1.comp (Complex.differentiableOn_polydiscMoebius_ball hnb_mem)
      (Complex.mapsTo_polydiscMoebius_ball hnb_mem)
  have hG'_maps : Set.MapsTo G' (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    rw [hG'_def]
    exact hG.2.1.comp (Complex.mapsTo_polydiscMoebius_ball hnb_mem)
  have hG'_inv : ∀ lam ∈ Metric.ball (0 : ℂ) 1, G' (fun j ↦ a' j lam) = lam := fun lam hlam ↦ by
    have hmem : (fun j ↦ a j lam) ∈ Metric.ball (0 : Fin n → ℂ) 1 :=
      mem_polydisc_iff.mpr fun j ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using ha_maps_all j hlam
    have hTeq : Complex.polydiscMoebius b (fun j ↦ a j lam) = fun j ↦ a' j lam := by
      ext j; simp [a']
    rw [hG'_def, Function.comp_apply, ← hTeq, Complex.polydiscMoebius_neg_apply hb_mem hmem]
    exact hG.2.2 lam hlam
  have hG'0 : G' 0 = 0 := by
    have h0 := hG'_inv 0 (Metric.mem_ball_self one_pos)
    rwa [show (fun j : Fin n ↦ a' j 0) = 0 from funext ha'_zero] at h0
  let L : (Fin n → ℂ) →L[ℂ] ℂ := fderiv ℂ G' 0
  have hL_fderiv : HasFDerivAt G' L 0 :=
    (hG'_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasFDerivAt
  let c : Fin n → ℂ := fun j ↦ L (Pi.single j 1)
  have hL_apply : ∀ v : Fin n → ℂ, L v = ∑ j : Fin n, v j * c j := fun v ↦ by
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [c, smul_eq_mul]
  have hsum_one : ∑ j : Fin n, c j * deriv (a' j) 0 = 1 := by
    have ha'_vec_deriv : HasDerivAt (fun lam : ℂ ↦ fun j : Fin n ↦ a' j lam)
        (fun j : Fin n ↦ deriv (a' j) 0) 0 := hasDerivAt_pi.mpr fun j ↦
      ((ha'_diff j).differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)))
        |>.hasDerivAt
    have hcomp_deriv : HasDerivAt (fun lam ↦ G' (fun j ↦ a' j lam))
        (L (fun j ↦ deriv (a' j) 0)) 0 :=
      ((show (fun j : Fin n ↦ a' j 0) = 0 from funext ha'_zero) ▸ hL_fderiv).comp_hasDerivAt
        0 ha'_vec_deriv
    have hid_deriv : HasDerivAt (fun lam ↦ G' (fun j ↦ a' j lam)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) hG'_inv)
    have heq := hcomp_deriv.unique hid_deriv
    rw [hL_apply] at heq
    simpa [mul_comm] using heq
  have hsum_norm_le : ∑ j : Fin n, ‖c j‖ ≤ 1 := by
    let u : Fin n → ℂ := fun j ↦ if c j = 0 then 0 else starRingEnd ℂ (c j) / (‖c j‖ : ℂ)
    have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ by
      by_cases hcj : c j = 0
      · simp [u, hcj]
      · have hpos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj
        simp [u, hcj]
    have hu_mul : ∀ j, u j * c j = (‖c j‖ : ℂ) := fun j ↦ by
      by_cases hcj : c j = 0
      · simp [u, hcj]
      · have hpos : (‖c j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hcj).ne'
        simp only [u, hcj, ↓reduceIte]
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (c j)) (c j),
          Complex.mul_conj', div_eq_iff hpos]
        ring
    let ψ : ℂ → ℂ := fun lam ↦ G' (lam • u)
    have hsmul_maps : Set.MapsTo (fun lam : ℂ ↦ lam • u)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) := fun lam hlam ↦ by
      rw [mem_polydisc_iff]
      intro j
      have hlam_lt : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
      calc
        ‖(lam • u) j‖ = ‖lam‖ * ‖u j‖ := by simp
        _ ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left (hu_norm j) (norm_nonneg lam)
        _ < 1 := by linarith
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
      hG'_diff.comp (differentiableOn_id.smul_const u) hsmul_maps
    have hψ0 : ψ 0 = 0 := by simpa [ψ] using hG'0
    have hψ_cl : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (ψ 0) 1) :=
      hψ0.symm ▸ fun _ hlam ↦ Metric.ball_subset_closedBall (hG'_maps (hsmul_maps hlam))
    have hψ_deriv_bd : ‖deriv ψ 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hψ_diff hψ_cl one_pos
    have hψ_deriv : deriv ψ 0 = ((∑ j : Fin n, ‖c j‖ : ℝ) : ℂ) := by
      have hsmul0 : HasDerivAt (fun lam : ℂ ↦ lam • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const u
      have hd : HasDerivAt ψ (L u) 0 :=
        ((zero_smul ℂ u).symm ▸ hL_fderiv).comp_hasDerivAt 0 hsmul0
      rw [hd.deriv, hL_apply u]
      simp [hu_mul]
    rw [hψ_deriv, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg (c j))] at hψ_deriv_bd
    exact hψ_deriv_bd
  have hda'_le : ∀ j, ‖deriv (a' j) 0‖ ≤ 1 := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp [ha'_i₀]
    · exact (ha'_deriv_lt j hj).le
  have hterm_le : ∀ j : Fin n, ‖c j * deriv (a' j) 0‖ ≤ ‖c j‖ := fun j ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hda'_le j)
  have hsum_norm_eq : ∑ j : Fin n, ‖c j * deriv (a' j) 0‖ = ∑ j : Fin n, ‖c j‖ := by
    have h1 : (1 : ℝ) ≤ ∑ j : Fin n, ‖c j * deriv (a' j) 0‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖∑ j : Fin n, c j * deriv (a' j) 0‖ := by rw [hsum_one]
        _ ≤ ∑ j : Fin n, ‖c j * deriv (a' j) 0‖ := norm_sum_le _ _
    linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_le j]
  have hc_zero : ∀ j, j ≠ i₀ → c j = 0 := fun j hj ↦ by
    have hterm_eq : ‖c j * deriv (a' j) 0‖ = ‖c j‖ := by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun k _ ↦ hterm_le k)
        ⟨j, Finset.mem_univ j, (hterm_le j).lt_of_ne hne⟩
      linarith
    rw [norm_mul] at hterm_eq
    have h1d : 1 - ‖deriv (a' j) 0‖ ≠ 0 := (sub_pos.mpr (ha'_deriv_lt j hj)).ne'
    exact norm_eq_zero.mp ((mul_eq_zero.mp (by linarith : ‖c j‖ * (1 - ‖deriv (a' j) 0‖) = 0))
      |>.resolve_right h1d)
  have hci₀ : c i₀ = 1 := by
    have hsum : ∑ j : Fin n, c j * deriv (a' j) 0 = c i₀ * deriv (a' i₀) 0 :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hc_zero j hj])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)
    rw [ha'_i₀, deriv_id, mul_one] at hsum
    exact hsum.symm.trans hsum_one
  have hsingle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G' (Pi.single i₀ ζ) = ζ := by
    let φ : ℂ → ℂ := fun ζ ↦ G' (Pi.single i₀ ζ)
    have hsingle_maps : Set.MapsTo (fun ζ : ℂ ↦ Pi.single i₀ ζ)
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) := fun ζ hζ ↦ by
      rw [mem_polydisc_iff]
      intro j
      by_cases hj : j = i₀
      · subst hj; simpa [Metric.mem_ball, dist_zero_right] using hζ
      · simp [hj]
    let singleCLM : ℂ →L[ℂ] (Fin n → ℂ) :=
      (LinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i₀).toContinuousLinearMap
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      hG'_diff.comp singleCLM.differentiable.differentiableOn hsingle_maps
    have hφ_deriv : deriv φ 0 = 1 := by
      have hd := ((map_zero singleCLM).symm ▸ hL_fderiv |>.comp_hasDerivAt 0
        singleCLM.hasDerivAt).deriv
      change deriv φ 0 = L (singleCLM 1) at hd
      simpa [singleCLM, c, hci₀] using hd
    have hφ0 : φ 0 = 0 := by simpa [φ] using hG'0
    have hφ_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ 0) 1) :=
      hφ0.symm ▸ fun _ hζ ↦ Metric.ball_subset_closedBall (hG'_maps (hsingle_maps hζ))
    obtain ⟨k, _, hk⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hφ_diff hφ_cl ⟨0, Metric.mem_ball_self one_pos, by simp [dslope_same, hφ_deriv]⟩
    have hk1 : k = 1 := by
      have hd_k : HasDerivAt φ k 0 :=
        mul_one k ▸ ((hasDerivAt_id (0 : ℂ)).const_mul k).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
            fun ζ hζ ↦ by
              have hζ' := hk hζ
              simp only [hφ0, zero_add, sub_zero, smul_eq_mul, mul_comm ζ k] at hζ'
              exact hζ')
      rw [← hφ_deriv, hd_k.deriv]
    intro ζ hζ
    simpa [φ, hφ0, hk1] using hk hζ
  have hG'_eq := polydisc_eq_coord_of_eqOn_single hG'_diff hG'_maps hsingle
  intro z hz
  have hTz : Complex.polydiscMoebius b z ∈ Metric.ball (0 : Fin n → ℂ) 1 :=
    Complex.mapsTo_polydiscMoebius_ball hb_mem hz
  calc
    G z = G' (Complex.polydiscMoebius b z) := by
      rw [hG'_def, Function.comp_apply, Complex.polydiscMoebius_neg_apply hb_mem hz]
    _ = Complex.polydiscMoebius b z i₀ := hG'_eq _ hTz
    _ = z i₀ := by simp [hb_i₀]

/-- **Uniqueness of left inverses on the polydisc**: if `n ≥ 1`, `a : Fin n → ℂ → ℂ` satisfies
`a ⟨0, hn⟩ = id`, and for each `j ≠ ⟨0, hn⟩`, `a j` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` that is not biholomorphic onto `Metric.ball 0 1`, then the first-coordinate
projection `z ↦ z ⟨0, hn⟩` is the unique left inverse of `λ ↦ (fun j ↦ a j λ)` on
`Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisc_unique_left_inverse {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℂ → ℂ} (ha₀ : a ⟨0, hn⟩ = id)
    (ha_diff : ∀ j, j ≠ ⟨0, hn⟩ → DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1))
    (ha_maps : ∀ j, j ≠ ⟨0, hn⟩ →
      Set.MapsTo (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (ha_not : ∀ j, j ≠ ⟨0, hn⟩ →
      ¬ Complex.IsBiholomorphicOn (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {G : (Fin n → ℂ) → ℂ}
    (hG : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a j lam) G) :
    ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, G z = z ⟨0, hn⟩ :=
  polydisc_unique_left_inverse_at ⟨0, hn⟩ ha₀ ha_diff ha_maps ha_not hG

/-- Every holomorphic map `λ ↦ (fun j ↦ a j λ)` into `Metric.ball (0 : Fin n → ℂ) 1` with
`a i₀ = id` is a complex geodesic in `Metric.ball (0 : Fin n → ℂ) 1` with left inverse
`z ↦ z i₀`. -/
theorem polydisc_isComplexGeodesic_of_coord_id {n : ℕ} (i₀ : Fin n)
    {a : Fin n → ℂ → ℂ} (ha₀ : a i₀ = id)
    (ha_diff : ∀ j, j ≠ i₀ → DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1))
    (ha_maps : ∀ j, j ≠ i₀ → Set.MapsTo (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a j lam) (fun z ↦ z i₀) ∧
      IsComplexGeodesic (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a j lam) := by
  have hleft : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1)
      (fun lam j ↦ a j lam) (fun z ↦ z i₀) :=
    ⟨(differentiable_apply i₀).differentiableOn,
      fun z hz ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz i₀,
      fun z _ ↦ by simp [ha₀]⟩
  have hf_diff : DifferentiableOn ℂ (fun lam j ↦ a j lam) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_pi.mpr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj
        rw [ha₀]
        exact differentiableOn_id
      · exact ha_diff j hj
  have hf_maps : Set.MapsTo (fun lam j ↦ a j lam)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) := by
    intro lam hlam
    refine mem_polydisc_iff.mpr fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      simpa [ha₀, Metric.mem_ball, dist_zero_right] using hlam
    · simpa [Metric.mem_ball, dist_zero_right] using ha_maps j hj hlam
  exact ⟨hleft, hf_diff, hf_maps, fun z ↦ z i₀, hleft⟩

/-- **Full `↔` characterization of Remark 2.1**: when `a i₀ = id` and each `a j` (`j ≠ i₀`) is a
non-automorphism holomorphic self-map of `Metric.ball (0 : ℂ) 1`, a map `G : (Fin n → ℂ) → ℂ` is a
left inverse to `λ ↦ (fun j ↦ a j λ)` on `Metric.ball (0 : Fin n → ℂ) 1` if and only if `G` is
complex differentiable on `Metric.ball (0 : Fin n → ℂ) 1` and agrees with `z ↦ z i₀` there. -/
theorem polydisc_isLeftInverse_iff {n : ℕ} (i₀ : Fin n)
    {a : Fin n → ℂ → ℂ} (ha₀ : a i₀ = id)
    (ha_diff : ∀ j, j ≠ i₀ → DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1))
    (ha_maps : ∀ j, j ≠ i₀ → Set.MapsTo (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (ha_not : ∀ j, j ≠ i₀ →
      ¬ Complex.IsBiholomorphicOn (a j) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {G : (Fin n → ℂ) → ℂ} :
    IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a j lam) G ↔
      DifferentiableOn ℂ G (Metric.ball (0 : Fin n → ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, G z = z i₀ := by
  refine ⟨fun hG ↦ ⟨hG.1, polydisc_unique_left_inverse_at i₀ ha₀ ha_diff ha_maps ha_not hG⟩, ?_⟩
  rintro ⟨hG_diff, hG_eq⟩
  have hgeo := polydisc_isComplexGeodesic_of_coord_id i₀ ha₀ ha_diff ha_maps
  refine ⟨hG_diff, fun z hz ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [hG_eq z hz]
    simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz i₀
  · rw [hG_eq _ (hgeo.2.2.1 hlam)]
    simp [ha₀]

end UniqueLeftInverse

/-! ### Rigidity of unimodular boundary coordinates -/

section BoundaryCoords

/-- Boundary-regular non-automorphism interpolation on the unit disc (`main.tex`, Section 2,
line 339): for any `lam₀, w ∈ Metric.ball (0 : ℂ) 1` and `‖q‖ ≤ 1`, there exists a holomorphic
self-map `a` of `Metric.ball (0 : ℂ) 1` that is Lipschitz at `1` with `a 1 = q`, satisfies
`a lam₀ = w`, and is not biholomorphic onto `Metric.ball (0 : ℂ) 1`. -/
theorem exists_nonaut_geodesic_coord (lam₀ w q : ℂ)
    (hlam₀ : lam₀ ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) (hq : ‖q‖ ≤ 1) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo a (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 a q ∧
      a lam₀ = w ∧
      ¬ Complex.IsBiholomorphicOn a (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hlam₀_lt : ‖lam₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam₀
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h1lam₀ : 1 - lam₀ ≠ 0 := one_sub_ne_zero_of_ball hlam₀
  have h1clam₀ : 1 - starRingEnd ℂ lam₀ ≠ 0 := fun h0 ↦ h1lam₀ <| by
    simpa using congrArg (starRingEnd ℂ) h0
  let u : ℂ := (1 - starRingEnd ℂ lam₀) / (1 - lam₀)
  have hu_norm : ‖u‖ = 1 := by
    have hconj : 1 - starRingEnd ℂ lam₀ = starRingEnd ℂ (1 - lam₀) := by simp
    rw [show u = (1 - starRingEnd ℂ lam₀) / (1 - lam₀) from rfl, hconj, norm_div,
      RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr h1lam₀)]
  let φ : ℂ → ℂ := fun lam ↦ u * ((lam - lam₀) / (1 - starRingEnd ℂ lam₀ * lam))
  have hφ_den_ne : ∀ lam, ‖lam‖ ≤ 1 → 1 - starRingEnd ℂ lam₀ * lam ≠ 0 := fun lam hlam ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hlam hlam₀_lt
  let Uφ : Set ℂ := {lam : ℂ | 1 - starRingEnd ℂ lam₀ * lam ≠ 0}
  have hUφ_open : IsOpen Uφ :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hφ_diff_U : DifferentiableOn ℂ φ Uφ :=
    (differentiableOn_const u).mul <| (differentiableOn_id.sub (differentiableOn_const lam₀)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      (fun _ hlam ↦ hlam)
  have hball_Uφ : Metric.ball (0 : ℂ) 1 ⊆ Uφ := fun lam hlam ↦
    hφ_den_ne lam (by simpa [Metric.mem_ball, dist_zero_right] using hlam : ‖lam‖ < 1).le
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun lam hlam ↦ by
    have hmob : ‖(lam - lam₀) / (1 - starRingEnd ℂ lam₀ * lam)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using
        TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hlam₀_lt hlam
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [φ]
    rw [norm_mul, hu_norm, one_mul]
    exact hmob
  have hφ_lam₀ : φ lam₀ = 0 := by simp [φ]
  have hφ_one : φ 1 = 1 := by dsimp only [φ, u]; rw [mul_one]; field_simp [h1lam₀, h1clam₀]
  let η : ℂ := (q - w) / (1 - starRingEnd ℂ w * q)
  have hη_den : 1 - starRingEnd ℂ w * q ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hq hw_lt
  have hη_norm : ‖η‖ ≤ 1 := by
    have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub q w
    have hnn : 0 ≤ (1 - ‖q‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg q]) (by nlinarith [norm_nonneg w])
    have hle : ‖q - w‖ ≤ ‖1 - starRingEnd ℂ w * q‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [show η = (q - w) / (1 - starRingEnd ℂ w * q) from rfl, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hη_den)).mpr hle
  let b : ℂ → ℂ := fun ζ ↦ (η * ζ ^ 2 - (-w)) / (1 - starRingEnd ℂ (-w) * (η * ζ ^ 2))
  let Ub : Set ℂ := {ζ : ℂ | 1 - starRingEnd ℂ (-w) * (η * ζ ^ 2) ≠ 0}
  have hUb_open : IsOpen Ub :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_const.mul
      (continuous_id.pow 2))))
  have hb_diff_U : DifferentiableOn ℂ b Ub :=
    (((differentiableOn_const η).mul (differentiableOn_id.pow 2)).sub
      (differentiableOn_const (-w))).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul
        ((differentiableOn_const η).mul (differentiableOn_id.pow 2))))
      (fun _ hζ ↦ hζ)
  have hnw_lt : ‖-w‖ < 1 := by simpa using hw_lt
  have hcl_Ub : ∀ ζ, ‖ζ‖ ≤ 1 → ζ ∈ Ub := fun ζ hζ ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (by
      calc
        ‖η * ζ ^ 2‖ = ‖η‖ * ‖ζ‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ 1 * 1 ^ 2 := mul_le_mul hη_norm (pow_le_pow_left₀ (norm_nonneg _) hζ 2)
            (sq_nonneg _) zero_le_one
        _ = 1 := by norm_num) hnw_lt
  have hb_maps : Set.MapsTo b (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hζ_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hsq_mem : η * ζ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow]
      calc
        ‖η‖ * ‖ζ‖ ^ 2 ≤ 1 * ‖ζ‖ ^ 2 := mul_le_mul_of_nonneg_right hη_norm (sq_nonneg _)
        _ = ‖ζ‖ * ‖ζ‖ := by ring
        _ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hζ_lt.le (norm_nonneg _)
        _ < 1 := by linarith
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnw_lt hsq_mem
  have hb0 : b 0 = w := by simp [b]
  have hb1 : b 1 = q := by
    have h1w : 1 - w * starRingEnd ℂ w ≠ 0 := by
      rw [mul_comm]
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_lt.le hw_lt
    dsimp only [b]
    simp only [one_pow, mul_one, sub_neg_eq_add, map_neg, neg_mul]
    rw [show η + w = q * (1 - w * starRingEnd ℂ w) / (1 - starRingEnd ℂ w * q) by
        dsimp only [η]; rw [div_add' _ _ _ hη_den]; congr 1; ring,
      show 1 + starRingEnd ℂ w * η = (1 - w * starRingEnd ℂ w) / (1 - starRingEnd ℂ w * q) by
        dsimp only [η]; rw [mul_div_assoc', one_add_div hη_den]; congr 1; ring,
      div_div_div_cancel_right₀ hη_den, mul_div_cancel_right₀ q h1w]
  have hb_at0 : HasDerivAt b 0 0 := by
    have hsq_deriv : HasDerivAt (fun ζ : ℂ ↦ η * ζ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul η
    have hnum : HasDerivAt (fun ζ : ℂ ↦ η * ζ ^ 2 - (-w)) 0 0 := hsq_deriv.sub_const (-w)
    have hden : HasDerivAt (fun ζ : ℂ ↦ 1 - starRingEnd ℂ (-w) * (η * ζ ^ 2)) 0 0 := by
      simpa using (hsq_deriv.const_mul (starRingEnd ℂ (-w))).const_sub 1
    exact ((hnum.div hden (hcl_Ub 0 (by norm_num))).congr_deriv (by simp) : HasDerivAt b 0 0)
  let a : ℂ → ℂ := b ∘ φ
  have ha_diff : DifferentiableOn ℂ a (Metric.ball (0 : ℂ) 1) :=
    (hb_diff_U.mono fun ζ hζ ↦ hcl_Ub ζ
      (by simpa [Metric.mem_ball, dist_zero_right] using hζ : ‖ζ‖ < 1).le).comp
      (hφ_diff_U.mono hball_Uφ) hφ_maps
  have ha_maps : Set.MapsTo a (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hb_maps.comp hφ_maps
  have ha_one : a 1 = q := by simp [a, hφ_one, hb1]
  have ha_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 a q := by
    let U : Set ℂ := Uφ ∩ φ ⁻¹' Ub
    have hU_open : IsOpen U := hφ_diff_U.continuousOn.isOpen_inter_preimage hUφ_open hUb_open
    have h1U : (1 : ℂ) ∈ U :=
      ⟨hφ_den_ne 1 (by norm_num), by rw [Set.mem_preimage, hφ_one]; exact hcl_Ub 1 (by norm_num)⟩
    have ha_U : DifferentiableOn ℂ a U :=
      hb_diff_U.comp (hφ_diff_U.mono Set.inter_subset_left) fun _ h ↦ h.2
    rw [← ha_one]
    exact IsLipschitzAtBoundaryPt.of_differentiableOn_nhds (Metric.ball (0 : ℂ) 1)
      ha_U (hU_open.mem_nhds h1U)
  have ha_not_bih :
      ¬ Complex.IsBiholomorphicOn a (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro hbih
    rw [Complex.isBiholomorphicOn_iff] at hbih
    obtain ⟨_, _, g, hg_diff, hleft, _⟩ := hbih
    have hφ_at : HasDerivAt φ (deriv φ lam₀) lam₀ :=
      ((hφ_diff_U.mono hball_Uφ).differentiableAt (isOpen_ball.mem_nhds hlam₀)).hasDerivAt
    have ha_at : HasDerivAt a 0 lam₀ := by
      simpa using (show HasDerivAt b 0 (φ lam₀) by rw [hφ_lam₀]; exact hb_at0).comp lam₀ hφ_at
    have hg_at : HasDerivAt g (deriv g (a lam₀)) (a lam₀) :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds (ha_maps hlam₀))).hasDerivAt
    have hga_at : HasDerivAt (g ∘ a) (deriv g (a lam₀) * 0) lam₀ := hg_at.comp lam₀ ha_at
    have hid_at : HasDerivAt (g ∘ a) 1 lam₀ :=
      (hasDerivAt_id lam₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hlam₀) fun ζ hζ ↦ hleft hζ)
    have h01 := hga_at.unique hid_at
    norm_num at h01
  exact ⟨a, ha_diff, ha_maps, ha_lip, by simp [a, hφ_lam₀, hb0], ha_not_bih⟩

/-- **Rigidity of unimodular boundary coordinates on the polydisc**: if `F` satisfies the
Burns–Krantz condition at `p ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1)`, and `i : Fin n`
satisfies `‖p i‖ = 1`, then `F z i = z i` for all `z ∈ Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisc_burns_krantz_boundary_coords {n : ℕ}
    {p : Fin n → ℂ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : IsBurnsKrantzAt (Metric.ball (0 : Fin n → ℂ) 1) p F)
    {i : Fin n} (hpi : ‖p i‖ = 1) :
    ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, F z i = z i := by
  intro z hz
  let lam₀ : ℂ := starRingEnd ℂ (p i) * z i
  have hlam₀ : lam₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, RCLike.norm_conj, hpi, one_mul]
    exact mem_polydisc_iff.mp hz i
  have ha_ex : ∀ j : Fin n,
      ∃ aj : ℂ → ℂ, DifferentiableOn ℂ aj (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo aj (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
        IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 aj (p j) ∧
        aj lam₀ = z j ∧
        ¬ Complex.IsBiholomorphicOn aj (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun j ↦
    exists_nonaut_geodesic_coord lam₀ (z j) (p j) hlam₀
      (by simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz j)
      (norm_le_one_of_mem_frontier_polydisc hF.1 j)
  choose a ha_diff ha_maps ha_lip ha_lam₀ ha_not using ha_ex
  let f : ℂ → (Fin n → ℂ) := fun lam j ↦ if j = i then p i * lam else a j lam
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_pi.mpr fun j ↦ by
      by_cases hj : j = i
      · simp only [f, hj, ↓reduceIte]; exact differentiableOn_id.const_mul (p i)
      · simp only [f, hj, ↓reduceIte]; exact ha_diff j
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
    fun lam hlam ↦ mem_polydisc_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · simp only [f, hj, ↓reduceIte, norm_mul, hpi, one_mul]
        simpa [Metric.mem_ball, dist_zero_right] using hlam
      · simp only [f, hj, ↓reduceIte]
        simpa [Metric.mem_ball, dist_zero_right] using ha_maps j hlam
  have hpi_conj : p i * starRingEnd ℂ (p i) = 1 := by
    rw [mul_comm, Complex.conj_mul', hpi]; norm_num
  have hconj_pi : starRingEnd ℂ (p i) * p i = 1 := by
    rw [Complex.conj_mul', hpi]; norm_num
  have hf_lam₀ : f lam₀ = z := by
    ext j
    by_cases hj : j = i
    · subst hj; simp only [f, ↓reduceIte, lam₀, ← mul_assoc, hpi_conj, one_mul]
    · simp [f, hj, ha_lam₀ j]
  have hf_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 f p := by
    have hcoord_lip : ∀ j : Fin n, IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1
        (fun lam ↦ f lam j) (p j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have hLip : LipschitzWith ‖p j‖₊ (fun lam : ℂ ↦ p j * lam) :=
          LipschitzWith.of_dist_le_mul fun x y ↦ by
            rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]; rfl
        simpa [f, mul_one] using IsLipschitzAtBoundaryPt.of_lipschitzWith (Metric.ball (0 : ℂ) 1)
          hLip
      · simpa [f, hj] using ha_lip j
    choose U hU_open h1U hU_val K hK using hcoord_lip
    let V : Set ℂ := ⋂ j : Fin n, U j
    let M : ℝ≥0 := Finset.univ.sup K
    have hLip : LipschitzOnWith M f (V ∩ insert 1 (Metric.ball (0 : ℂ) 1)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [dist_pi_le_iff (by positivity)]
      intro j
      exact ((hK j).dist_le_mul x ⟨Set.mem_iInter.mp hx.1 j, hx.2⟩ y
        ⟨Set.mem_iInter.mp hy.1 j, hy.2⟩).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j)))
          dist_nonneg)
    exact ⟨V, isOpen_iInter_of_finite hU_open, Set.mem_iInter.mpr h1U, funext hU_val, M, hLip⟩
  let G_clm : (Fin n → ℂ) →L[ℂ] ℂ := (starRingEnd ℂ (p i)) • ContinuousLinearMap.proj i
  have hG_inv : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) f G_clm :=
    ⟨G_clm.differentiable.differentiableOn, fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [G_clm, norm_mul, RCLike.norm_conj, hpi] using mem_polydisc_iff.mp hw i,
      fun lam _ ↦ by simp [G_clm, f, ← mul_assoc, hconj_pi]⟩
  have hG_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : Fin n → ℂ) 1) p G_clm 1 := by
    have hGp : G_clm p = 1 := by simp [G_clm, hconj_pi]
    simpa [hGp] using IsLipschitzAtBoundaryPt.of_continuousLinearMap
      (Metric.ball (0 : Fin n → ℂ) 1) p G_clm
  have hinv_Ff : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (F ∘ f) G_clm :=
    (proposition_invariance_left_inverse hF hf_diff hf_maps hf_lip hG_inv hG_lip).1
  let R : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w j ↦ if j = i then p i * w i else w j
        map_add' := fun x y ↦ by ext j; by_cases hj : j = i <;> simp [hj, mul_add]
        map_smul' := fun c x ↦ by ext j; by_cases hj : j = i <;> simp [hj]; ring }
  have hR_maps : Set.MapsTo R (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
    fun w hw ↦ mem_polydisc_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · simp [R, hj, hpi, mem_polydisc_iff.mp hw i]
      · simp [R, hj, mem_polydisc_iff.mp hw j]
  let a' : Fin n → ℂ → ℂ := fun j lam ↦ if j = i then lam else a j lam
  have hRa' : ∀ lam, R (fun j ↦ a' j lam) = f lam := fun lam ↦ by
    ext j; by_cases hj : j = i <;> simp [R, a', f, hj]
  let H : (Fin n → ℂ) → ℂ := fun w ↦ G_clm (F (R w))
  have hH_inv : IsLeftInverse (Metric.ball (0 : Fin n → ℂ) 1) (fun lam j ↦ a' j lam) H :=
    ⟨hinv_Ff.1.comp (hF.2.1.comp R.differentiable.differentiableOn hR_maps)
      (hF.2.2.1.comp hR_maps), fun w hw ↦ hinv_Ff.2.1 (hF.2.2.1 (hR_maps hw)),
      fun lam hlam ↦ by dsimp only [H]; rw [hRa' lam]; exact hinv_Ff.2.2 lam hlam⟩
  have hH_eq : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1, H w = w i :=
    polydisc_unique_left_inverse_at i (by ext lam; simp [a'])
      (fun j hj ↦ by simpa [a', hj] using ha_diff j)
      (fun j hj ↦ by simpa [a', hj] using ha_maps j)
      (fun j hj ↦ by simpa [a', hj] using ha_not j) hH_inv
  have hlam₀_mem : (fun j ↦ a' j lam₀) ∈ Metric.ball (0 : Fin n → ℂ) 1 :=
    mem_polydisc_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · simpa [a', hj, Metric.mem_ball, dist_zero_right] using hlam₀
      · simpa [a', hj, Metric.mem_ball, dist_zero_right] using ha_maps j hlam₀
  have heq := hH_eq (fun j ↦ a' j lam₀) hlam₀_mem
  dsimp only [H] at heq
  rw [hRa' lam₀, hf_lam₀] at heq
  have hG_Fz : G_clm (F z) = lam₀ := by simpa [a'] using heq
  calc
    F z i = p i * (starRingEnd ℂ (p i) * F z i) := by rw [← mul_assoc, hpi_conj, one_mul]
    _ = p i * G_clm (F z) := rfl
    _ = p i * lam₀ := by rw [hG_Fz]
    _ = z i := by simp only [lam₀, ← mul_assoc, hpi_conj, one_mul]

end BoundaryCoords

end

end Papers.arxiv_2409_10700
