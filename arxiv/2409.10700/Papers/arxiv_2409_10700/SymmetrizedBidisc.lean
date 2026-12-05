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

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import Papers.arxiv_2409_10700.DiscRigidity
public import Papers.arxiv_2409_10700.SymmetrizedBidiscGeodesics
public import Papers.arxiv_2409_10700.SymmetrizedBidiscShilov

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Sqrt

/-!
# Burns–Krantz Rigidity at Shilov Boundary Points of the Symmetrized Bidisc

This module formalizes Section 3 (Theorem 3.1 and the full Kosiński–Zwonek global left-inverse
uniqueness characterization for `geodesicFt`) of Włodzimierz Zwonek's *Burns-Krantz rigidity in
non-smooth domains* (`arXiv:2409.10700`), establishing Burns–Krantz rigidity at every Shilov
boundary point of `Complex.symmetrizedBidisc` under standard Lean axioms.

## Main declarations

- `geodesicFt_isComplexGeodesic`, `psi_geodesicFt_isLeftInverseUpToAut_iff`,
  `geodesicFt_isLeftInverse_iff`: full Kosiński–Zwonek uniqueness characterization showing `-psi 1`
  is the unique holomorphic left inverse on `Complex.symmetrizedBidisc` to `geodesicFt t`.
- `symmetrizedBidisc_burns_krantz_at_one_add_ne_one`: rigidity at `(1 + ω, ω)` for `‖ω‖ = 1`,
  `ω ≠ 1` using the flat geodesic family and one-dimensional identity principle on convex slices.
- `symmetrizedBidisc_burns_krantz_at_two_one`: rigidity at `(2, 1)` via invariance of
  `royalGeodesic`, Huang's lemma along `geodesicFt t`, and the inverse function theorem.
- `theorem_burns_krantz_symmetrized_bidisc`: Burns–Krantz rigidity at every point of
  `symmetrizedBidiscShilovBoundary`.
- `symmetrizedBidisc_shilov_witnesses`,
  `not_isBurnsKrantzAt_rot_neg_one_symmetrizedBidisc`: positive and negative non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 3 Remark 3.2 uniqueness
  (lines 433–439) and Theorem 3.1 (`\label{theorem:burns-krantz-property-symmetrized-bidisc}`,
  lines 404–405 and proof lines 442–480).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter Metric Set Topology
open scoped Asymptotics

/-! ### Shared private helpers -/

section Helpers

private lemma snd_mem_ball_of_mem_symmetrizedBidisc {q : ℂ × ℂ}
    (hq : q ∈ Complex.symmetrizedBidisc) : q.2 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Complex.mem_symmetrizedBidisc_iff] at hq; rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖q.2‖ ^ 2 < 1 := by linarith [norm_nonneg (q.1 - starRingEnd ℂ q.1 * q.2)]
  exact (abs_lt_of_sq_lt_sq' (by linarith) zero_le_one).2

private lemma radial_tendsto_nhdsWithin_ball_one :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball (0 : ℂ) 1] 1) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1

private lemma one_sub_le_norm_one_sub_mul {t : ℝ} (ht0 : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - t ≤ ‖1 - (t : ℂ) * z‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have htz : ‖(t : ℂ) * z‖ ≤ t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 hz.le
  have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z); rw [norm_one] at htri; linarith

private lemma tendsto_add_div_nhdsWithin_ne (x : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ((x + d / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n heq ↦ ?_⟩
  · have hzero : Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr : Tendsto (fun n : ℕ ↦ x + d / ((n : ℝ) + 2)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hzero
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto x).comp hr
  · have hre := congrArg Complex.re (Set.mem_singleton_iff.mp heq)
    simp only [Complex.ofReal_re] at hre
    linarith [div_pos hd (by positivity : (0 : ℝ) < (n : ℝ) + 2)]

private lemma exists_sqrt_neg_unit_of_ne_one {ω : ℂ} (hω : ‖ω‖ = 1) (hne : ω ≠ 1) :
    ∃ u : ℂ, u ^ 2 = -ω ∧ ‖u‖ = 1 ∧ 0 < u.re ∧ starRingEnd ℂ u * ω = -u := by
  let u : ℂ := Complex.sqrt (-ω)
  have hu_sq : u ^ 2 = -ω := Complex.sq_sqrt (-ω)
  have hu_norm : ‖u‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [← norm_pow, hu_sq, norm_neg, hω, one_pow])
  have hu_re : 0 < u.re := lt_of_le_of_ne (Complex.sqrt_re_nonneg (-ω)) fun h0 ↦ by
    have hns : u.re ^ 2 + u.im ^ 2 = 1 := by
      simp only [sq]; rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu_norm, one_pow]
    have hω_eq : ω = -u ^ 2 := by rw [hu_sq, neg_neg]
    exact hne <| Complex.ext
      (by simp only [hω_eq, sq, Complex.neg_re, Complex.mul_re, ← h0, Complex.one_re]; nlinarith)
      (by simp only [hω_eq, sq, Complex.neg_im, Complex.mul_im, ← h0, Complex.one_im]; ring)
  have hconj : starRingEnd ℂ u * ω = -u := by
    have hcu : starRingEnd ℂ u * u = 1 := by simp [Complex.conj_mul', hu_norm]
    calc starRingEnd ℂ u * ω = -(starRingEnd ℂ u * u) * u := by rw [← neg_neg ω, ← hu_sq]; ring
      _ = -u := by rw [hcu, neg_one_mul]
  exact ⟨u, hu_sq, hu_norm, hu_re, hconj⟩

private lemma one_add_mul_mem_ball_of_Ioo {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (-2 * u.re) 0) : 1 + (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hns : u.re ^ 2 + u.im ^ 2 = 1 := by
    simp only [sq]; rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hsq : ‖1 + (r : ℂ) * u‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add, add_zero]
    have hneg : r * (r + 2 * u.re) < 0 := mul_neg_of_neg_of_pos hr.2 (by linarith [hr.1])
    have hexp : (1 + r * u.re) * (1 + r * u.re) + r * u.im * (r * u.im) =
        1 + r * (r + 2 * u.re) := by linear_combination r ^ 2 * hns
    linarith
  exact (abs_lt_of_sq_lt_sq' (by linarith) zero_le_one).2

private lemma slice_eqOn_of_eq_on_flatGeodesic {u p : ℂ} (hu : ‖u‖ = 1) (hu_re : 0 < u.re)
    (hp : p ∈ Metric.ball (0 : ℂ) 1) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ {s : ℂ | (s, p) ∈ Complex.symmetrizedBidisc})
    (hh₂ : DifferentiableOn ℂ h₂ {s : ℂ | (s, p) ∈ Complex.symmetrizedBidisc})
    (heq : ∀ r ∈ Set.Ioo (-2 * u.re) 0,
      h₁ (flatGeodesic (1 + (r : ℂ) * u) p).1 = h₂ (flatGeodesic (1 + (r : ℂ) * u) p).1) :
    Set.EqOn h₁ h₂ {s : ℂ | (s, p) ∈ Complex.symmetrizedBidisc} := by
  let S : Set ℂ := {s : ℂ | (s, p) ∈ Complex.symmetrizedBidisc}
  have hS_open : IsOpen S :=
    Complex.isOpen_symmetrizedBidisc.preimage (continuous_id.prodMk continuous_const)
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun s ↦ s - starRingEnd ℂ s * p
      map_add' := fun x y ↦ by simp only [map_add]; ring
      map_smul' := fun c x ↦ by
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]; ring }
  have hS_preconn : IsPreconnected S := by
    have hS_eq : S = L ⁻¹' Metric.ball (0 : ℂ) (1 - ‖p‖ ^ 2) := by
      ext s; simp [S, L, Complex.mem_symmetrizedBidisc_iff, Metric.mem_ball, dist_zero_right]
    rw [hS_eq]; exact ((convex_ball (0 : ℂ) (1 - ‖p‖ ^ 2)).linear_preimage L).isPreconnected
  let v : ℂ := u + starRingEnd ℂ u * p
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, Complex.norm_conj, hu, one_mul] at hnorm
    linarith [(by simpa [Metric.mem_ball, dist_zero_right] using hp : ‖p‖ < 1)]
  let aff : ℂ → ℂ := fun z ↦ (1 + p) + z * v
  have hγ_eq (r : ℝ) : (flatGeodesic (1 + (r : ℂ) * u) p).1 = aff (r : ℂ) := by
    simp only [aff, flatGeodesic_apply, map_add, map_one, map_mul, Complex.conj_ofReal, v]; ring
  let r₀ : ℝ := -u.re
  let seq : ℕ → ℝ := fun n ↦ r₀ + u.re / ((n : ℝ) + 2)
  have hseq_mem (n : ℕ) : seq n ∈ Set.Ioo (-2 * u.re) 0 := by
    have hpos : 0 < u.re / ((n : ℝ) + 2) := div_pos hu_re (by positivity)
    have hlt : u.re / ((n : ℝ) + 2) < u.re := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact ⟨by dsimp only [seq, r₀]; linarith, by dsimp only [seq, r₀]; linarith⟩
  have haff_tend : Tendsto (fun n : ℕ ↦ aff (seq n : ℂ)) atTop (𝓝[≠] (aff (r₀ : ℂ))) := by
    have ht := tendsto_add_div_nhdsWithin_ne r₀ hu_re
    refine tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous aff).tendsto _).comp
      (tendsto_nhdsWithin_iff.mp ht).1, Eventually.of_forall fun n hmem ↦ ?_⟩
    have heq0 : (seq n : ℂ) * v = (r₀ : ℂ) * v := by
      linear_combination Set.mem_singleton_iff.mp hmem
    have hre : seq n ≠ r₀ := by
      dsimp only [seq]; linarith [div_pos hu_re (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    exact hre (Complex.ofReal_injective (mul_right_cancel₀ hv_ne heq0))
  have hs₀ : aff (r₀ : ℂ) ∈ S := by
    rw [← hγ_eq r₀]
    exact flatGeodesic_mapsTo (one_add_mul_mem_ball_of_Ioo hu ⟨by linarith, by linarith⟩) hp
  exact (hh₁.analyticOnNhd_of_finiteDimensional hS_open).eqOn_of_preconnected_of_frequently_eq
    (hh₂.analyticOnNhd_of_finiteDimensional hS_open) hS_preconn hs₀
    (haff_tend.frequently (Frequently.of_forall fun n ↦ by
      rw [← hγ_eq (seq n)]; exact heq (seq n) (hseq_mem n)))

end Helpers

/-! ### Case 1: Shilov boundary points `(1 + ω, ω)` with `‖ω‖ = 1`, `ω ≠ 1` -/

section CaseOne

/-- **Burns–Krantz rigidity at off-diagonal Shilov boundary points**: `Complex.symmetrizedBidisc`
has Burns–Krantz rigidity at every Shilov boundary point `(1 + ω, ω)` with `‖ω‖ = 1` and
`ω ≠ 1`. -/
theorem symmetrizedBidisc_burns_krantz_at_one_add_ne_one {ω : ℂ} (hω : ‖ω‖ = 1) (hne : ω ≠ 1) :
    HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc (1 + ω, ω) := by
  have hshilov : (1 + ω, ω) ∈ symmetrizedBidiscShilovBoundary :=
    mem_symmetrizedBidiscShilovBoundary_iff.mpr ⟨1, ω, norm_one, hω, by simp⟩
  refine ⟨symmetrizedBidiscShilovBoundary_subset_frontier hshilov, fun F hF ↦ ?_⟩
  obtain ⟨u, _, hu_norm, hu_re, hu_conj⟩ := exists_sqrt_neg_unit_of_ne_one hω hne
  have hωc : starRingEnd ℂ ω * ω = 1 := by simp [Complex.conj_mul', hω]
  have hωc' : ω * starRingEnd ℂ ω = 1 := by rw [mul_comm]; exact hωc
  let β : ℝ → ℂ := fun r ↦ 1 + (r : ℂ) * u
  have hβ_rel (r : ℝ) : β r + starRingEnd ℂ (β r) * ω = 1 + ω := by
    simp only [β, map_add, map_one, map_mul, Complex.conj_ofReal]
    calc 1 + (r : ℂ) * u + (1 + (r : ℂ) * starRingEnd ℂ u) * ω
        = 1 + ω + (r : ℂ) * (u + starRingEnd ℂ u * ω) := by ring
      _ = 1 + ω := by rw [hu_conj, add_neg_cancel, mul_zero, add_zero]
  have hrot_maps : Set.MapsTo (fun z : ℂ ↦ ω * z) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hω] using hz
  have hflat_inv {r : ℝ} (hr : r ∈ Set.Ioo (-2 * u.re) 0) {G : ℂ × ℂ → ℂ}
      (hG_inv : IsLeftInverse Complex.symmetrizedBidisc (fun z ↦ flatGeodesic (β r) (ω * z)) G)
      (hG_lip : IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (1 + ω, ω) G 1)
      {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      G (F (flatGeodesic (β r) z)) = starRingEnd ℂ ω * z := by
    have hf_ent : Differentiable ℂ (fun z ↦ flatGeodesic (β r) (ω * z)) :=
      (differentiable_flatGeodesic (β r)).comp ((differentiable_const ω).mul differentiable_id)
    have hf1 : flatGeodesic (β r) (ω * 1) = (1 + ω, ω) := by
      simp only [mul_one, flatGeodesic_apply, hβ_rel r]
    have hinv := (proposition_invariance_left_inverse hF
      hf_ent.differentiableOn
      ((flatGeodesic_mapsTo (one_add_mul_mem_ball_of_Ioo hu_norm hr)).comp hrot_maps)
      (hf1 ▸ .of_differentiableOn_nhds (Metric.ball (0 : ℂ) 1) hf_ent.differentiableOn univ_mem)
      hG_inv hG_lip).1.2.2
    have hres := hinv (starRingEnd ℂ ω * z)
      (by simpa [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_conj, hω] using hz)
    simpa only [Function.comp_apply, ← mul_assoc, hωc', one_mul] using hres
  have hslice_diff (p : ℂ) : DifferentiableOn ℂ (fun x : ℂ ↦ F (x, p))
      {x : ℂ | (x, p) ∈ Complex.symmetrizedBidisc} :=
    hF.2.1.comp (differentiable_id.prodMk (differentiable_const p)).differentiableOn fun _ hx ↦ hx
  -- Step 1: Along each flat geodesic through `(1 + ω, ω)`, `(F (flatGeodesic (β r) z)).2 = z`.
  have hF2_flat (r : ℝ) (hr : r ∈ Set.Ioo (-2 * u.re) 0) :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (F (flatGeodesic (β r) z)).2 = z := by
    let G_lin : (ℂ × ℂ) →L[ℂ] ℂ := (starRingEnd ℂ ω) • ContinuousLinearMap.snd ℂ ℂ ℂ
    have hG_apply (q : ℂ × ℂ) : G_lin q = starRingEnd ℂ ω * q.2 := rfl
    have hG_inv : IsLeftInverse Complex.symmetrizedBidisc
        (fun z ↦ flatGeodesic (β r) (ω * z)) G_lin :=
      ⟨G_lin.differentiable.differentiableOn,
        fun q hq ↦ by
          rw [hG_apply]
          simpa [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_conj, hω] using
            snd_mem_ball_of_mem_symmetrizedBidisc hq,
        fun z _ ↦ by dsimp only; rw [hG_apply, flatGeodesic_apply, ← mul_assoc, hωc, one_mul]⟩
    have hG1 : G_lin (1 + ω, ω) = 1 := by rw [hG_apply]; exact hωc
    intro z hz
    have hres := hflat_inv hr hG_inv
      (hG1 ▸ .of_continuousLinearMap Complex.symmetrizedBidisc (1 + ω, ω) G_lin) hz
    rw [hG_apply] at hres
    simpa only [← mul_assoc, hωc', one_mul] using congrArg (ω * ·) hres
  -- Step 2: By the 1D identity principle on horizontal slices, `(F q).2 = q.2` everywhere.
  have hF2 : ∀ q ∈ Complex.symmetrizedBidisc, (F q).2 = q.2 := by
    rintro ⟨s, p⟩ hsp
    have hp := snd_mem_ball_of_mem_symmetrizedBidisc hsp
    exact slice_eqOn_of_eq_on_flatGeodesic hu_norm hu_re hp
      (differentiable_snd.differentiableOn.comp (hslice_diff p) fun _ _ ↦ Set.mem_univ _)
      (differentiableOn_const p) (fun r hr ↦ hF2_flat r hr p hp) hsp
  -- Step 3: Along each flat geodesic through `(1 + ω, ω)`, `(F (flatGeodesic (β r) z)).1` agrees.
  have hF1_flat (r : ℝ) (hr : r ∈ Set.Ioo (-2 * u.re) 0) :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (F (flatGeodesic (β r) z)).1 = (flatGeodesic (β r) z).1 := by
    have hβr : β r ∈ Metric.ball (0 : ℂ) 1 := one_add_mul_mem_ball_of_Ioo hu_norm hr
    obtain ⟨g, hg_diff, hg_maps, hg_left, hg_right, hg_reg, hg_val⟩ :=
      exists_flatGeodesic_inv_psi_one hβr
    obtain ⟨hpsi1, hg_neg1⟩ := hg_val ω hω hne (hβ_rel r)
    let G : ℂ × ℂ → ℂ := fun q ↦ starRingEnd ℂ ω * g (psi 1 q)
    have hG_inv : IsLeftInverse Complex.symmetrizedBidisc
        (fun z ↦ flatGeodesic (β r) (ω * z)) G :=
      ⟨(hg_diff.comp (differentiableOn_psi_symmetrizedBidisc norm_one.le)
          (psi_mapsTo_ball norm_one.le)).const_mul (starRingEnd ℂ ω),
        fun q hq ↦ by
          simpa [G, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_conj, hω] using
            hg_maps (psi_mem_ball_of_mem_symmetrizedBidisc (ω := 1) norm_one.le hq),
        fun z hz ↦ by
          have hgz : g (psi 1 (flatGeodesic (β r) (ω * z))) = ω * z := hg_left (hrot_maps hz)
          simp only [G, hgz, ← mul_assoc, hωc, one_mul]⟩
    have hG_lip : IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (1 + ω, ω) G 1 := by
      have hne_pt : (1 + ω, ω) ≠ (2 * (1 : ℂ), (1 : ℂ) ^ 2) := fun heq ↦
        hne (by simpa using congrArg Prod.snd heq)
      have hpsi_lip :
          IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (1 + ω, ω) (psi 1) (-1) :=
        hpsi1 ▸ psi_lipschitzAtBoundary_of_ne norm_one.le (frontier_subset_closure hF.1) hne_pt
      have hcomp1 := isLipschitzAtBoundaryPt_comp (psi_mapsTo_ball norm_one.le) hpsi_lip
        (hg_neg1 ▸ (hg_reg (-1) (by simp)).2)
      let M : ℂ →L[ℂ] ℂ := (starRingEnd ℂ ω) • ContinuousLinearMap.id ℂ ℂ
      have hM1 : M ω = 1 := by simp [M, hωc]
      exact isLipschitzAtBoundaryPt_comp (hg_maps.comp (psi_mapsTo_ball norm_one.le)) hcomp1
        (hM1 ▸ .of_continuousLinearMap (Metric.ball (0 : ℂ) 1) ω M)
    intro z hz
    have hg_eq : g (psi 1 (F (flatGeodesic (β r) z))) = z := by
      simpa only [G, ← mul_assoc, hωc', one_mul] using
        congrArg (ω * ·) (hflat_inv hr hG_inv hG_lip hz)
    have hq_mem : flatGeodesic (β r) z ∈ Complex.symmetrizedBidisc := flatGeodesic_mapsTo hβr hz
    have hFq_mem : F (flatGeodesic (β r) z) ∈ Complex.symmetrizedBidisc := hF.2.2.1 hq_mem
    have hpsi_eq : psi 1 (F (flatGeodesic (β r) z)) = psi 1 (flatGeodesic (β r) z) := by
      have hr_inv := hg_right (psi_mem_ball_of_mem_symmetrizedBidisc (ω := 1) norm_one.le hFq_mem)
      rw [hg_eq] at hr_inv; exact hr_inv.symm
    have hFq_prod : ((F (flatGeodesic (β r) z)).1, z) = F (flatGeodesic (β r) z) :=
      Prod.ext rfl (hF2 _ hq_mem).symm
    exact psi_eq_psi_imp_fst_eq (u := 1) norm_one hz hq_mem
      (hFq_prod.symm ▸ hFq_mem) (by rwa [hFq_prod])
  -- Step 4: By the 1D identity principle on horizontal slices, `(F q).1 = q.1` everywhere.
  have hF1 : ∀ q ∈ Complex.symmetrizedBidisc, (F q).1 = q.1 := by
    rintro ⟨s, p⟩ hsp
    have hp := snd_mem_ball_of_mem_symmetrizedBidisc hsp
    exact slice_eqOn_of_eq_on_flatGeodesic hu_norm hu_re hp
      (differentiable_fst.differentiableOn.comp (hslice_diff p) fun _ _ ↦ Set.mem_univ _)
      differentiableOn_id (fun r hr ↦ hF1_flat r hr p hp) hsp
  intro q hq
  exact Prod.ext (hF1 q hq) (hF2 q hq)

end CaseOne

/-! ### Case 2: The Shilov boundary point `(2, 1)` -/

section CaseTwo

private noncomputable def geodesicFamilyMap (w : ℂ × ℂ) : ℂ × ℂ :=
  (2 * w.2 * (1 - w.1) / (1 - w.1 * w.2), w.2 * (w.2 - w.1) / (1 - w.1 * w.2))

private lemma differentiableOn_geodesicFamilyMap :
    DifferentiableOn ℂ geodesicFamilyMap {w : ℂ × ℂ | 1 - w.1 * w.2 ≠ 0} := by
  rw [show geodesicFamilyMap = fun x : ℂ × ℂ ↦
      (2 * x.2 * (1 - x.1) * (1 - x.1 * x.2)⁻¹, x.2 * (x.2 - x.1) * (1 - x.1 * x.2)⁻¹) from
    funext fun x ↦ by simp [geodesicFamilyMap, div_eq_mul_inv]]
  intro w hw
  set U : Set (ℂ × ℂ) := {w | 1 - w.1 * w.2 ≠ 0}
  have hinv := (differentiableAt_inv hw).comp_differentiableWithinAt w
    (by fun_prop : DifferentiableWithinAt ℂ (fun x : ℂ × ℂ ↦ 1 - x.1 * x.2) U w)
  have h1 : DifferentiableWithinAt ℂ (fun x : ℂ × ℂ ↦ 2 * x.2 * (1 - x.1)) U w := by fun_prop
  have h2 : DifferentiableWithinAt ℂ (fun x : ℂ × ℂ ↦ x.2 * (x.2 - x.1)) U w := by fun_prop
  exact (h1.mul hinv).prodMk (h2.mul hinv)

private lemma differentiableOn_geodesicFt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (geodesicFt t) (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_geodesicFamilyMap.comp
    ((differentiable_const (t : ℂ)).prodMk differentiable_id).differentiableOn fun _ hz ↦
    norm_pos_iff.mp ((sub_pos.mpr ht.2).trans_le (one_sub_le_norm_one_sub_mul ht.1.le hz))

private lemma royalGeodesic_invariant_of_burnsKrantz_at_two_one {F : ℂ × ℂ → ℂ × ℂ}
    (hF : IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1) F) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F (royalGeodesic z) = royalGeodesic z := by
  have hcl : (2, 1) ∈ closure Complex.symmetrizedBidisc := frontier_subset_closure hF.1
  have hroy_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 royalGeodesic (2, 1) := by
    simpa [royalGeodesic_apply] using royalGeodesic_lipschitzAtBoundary 1
  have hpsi_neg1_lip : IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (2, 1) (psi (-1)) 1 := by
    have hne : ((2 : ℂ), (1 : ℂ)) ≠ (2 * (-1 : ℂ), (-1 : ℂ) ^ 2) := fun h ↦ by
      have := congrArg Prod.fst h; norm_num at this
    simpa [psi_apply] using psi_lipschitzAtBoundary_of_ne (ω := -1) (by simp) hcl hne
  have hpsi_I_lip : IsLipschitzAtBoundaryPt Complex.symmetrizedBidisc (2, 1)
      (fun q ↦ Complex.I * psi Complex.I q) 1 := by
    have hne : ((2 : ℂ), (1 : ℂ)) ≠ (2 * Complex.I, Complex.I ^ 2) := fun h ↦ by
      have h2 := congrArg Prod.snd h; rw [Complex.I_sq] at h2; norm_num at h2
    have hval : psi Complex.I (2, 1) = -Complex.I := by
      simp only [psi_apply, Complex.conj_I, neg_mul, sub_neg_eq_add]
      have hden : (2 : ℂ) + Complex.I * 2 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; norm_num at this
      rw [div_eq_iff hden]; ring_nf; simp [Complex.I_sq]; ring
    let M : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
    exact isLipschitzAtBoundaryPt_comp (psi_mapsTo_ball (by simp))
      (hval ▸ psi_lipschitzAtBoundary_of_ne (by simp) hcl hne)
      ((show M (-Complex.I) = 1 by simp [M]) ▸
        .of_continuousLinearMap (Metric.ball (0 : ℂ) 1) (-Complex.I) M)
  have hinv1 := (proposition_invariance_left_inverse hF
    differentiable_royalGeodesic.differentiableOn royalGeodesic_mapsTo hroy_lip
    royalGeodesic_isLeftInverse_neg_one hpsi_neg1_lip).1.2.2
  have hinv2 := (proposition_invariance_left_inverse hF
    differentiable_royalGeodesic.differentiableOn royalGeodesic_mapsTo hroy_lip
    royalGeodesic_isLeftInverse_I hpsi_I_lip).1.2.2
  intro z hz
  set q := F (royalGeodesic z)
  have hq_mem : q ∈ Complex.symmetrizedBidisc := hF.2.2.1 (royalGeodesic_mapsTo hz)
  have h1 : psi (-1) q = z := hinv1 z hz
  have h2 : Complex.I * psi Complex.I q = z := hinv2 z hz
  have h2' : psi Complex.I q = -(Complex.I * z) := by
    simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using
      congrArg (-Complex.I * ·) h2
  have hd1 := two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc (ω := -1) (by simp) hq_mem
  have hd2 := two_sub_conj_mul_ne_zero_of_mem_symmetrizedBidisc (ω := Complex.I) (by simp) hq_mem
  simp only [psi_apply, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] at h1 hd1
  simp only [psi_apply, Complex.conj_I, neg_mul, sub_neg_eq_add] at h2' hd2
  rw [div_eq_iff hd1] at h1; rw [div_eq_iff hd2] at h2'
  have hI_ne : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; norm_num at this
  have hS : q.1 = 2 * z := sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linear_combination h1 - h2' + z * q.1 * Complex.I_sq :
      (1 + Complex.I) * (q.1 - 2 * z) = 0)).resolve_left hI_ne
  have hP : q.2 = z ^ 2 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linear_combination h1 + (z - 1) * hS :
      2 * (q.2 - z ^ 2) = 0)).resolve_left two_ne_zero
  exact Prod.ext hS hP

private lemma geodesicFt_isLittleO_cube {F : ℂ × ℂ → ℂ × ℂ}
    (hF : IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1) F)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (fun z ↦ F (geodesicFt t z) - geodesicFt t z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) := by
  have hlip := geodesicFt_lipschitzAtBoundary ht
  have htend : Tendsto (geodesicFt t) (𝓝[Metric.ball (0 : ℂ) 1] 1)
      (𝓝[Complex.symmetrizedBidisc] (2, 1)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hlip.tendsto, eventually_nhdsWithin_of_forall fun _ hz ↦ geodesicFt_mapsTo ht hz⟩
  have hbig : (fun z ↦ ‖geodesicFt t z - (2, 1)‖ ^ 3) =O[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hlip.isBigO_sub.norm_left).pow 3
  exact (hF.2.2.2.comp_tendsto htend).trans_isBigO hbig

private lemma neg_psi_one_comp_geodesicFt_eq_id {F : ℂ × ℂ → ℂ × ℂ}
    (hF : IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1) F)
    (hF0 : F (0, 0) = (0, 0)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, -psi 1 (F (geodesicFt t z)) = z := by
  let φ : ℂ → ℂ := fun z ↦ -psi 1 (F (geodesicFt t z))
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_psi_symmetrizedBidisc norm_one.le).comp
      (hF.2.1.comp (differentiableOn_geodesicFt ht) (geodesicFt_mapsTo ht))
      (hF.2.2.1.comp (geodesicFt_mapsTo ht))).neg
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa [φ, Metric.mem_ball, dist_zero_right] using psi_mem_ball_of_mem_symmetrizedBidisc
      (ω := 1) norm_one.le (hF.2.2.1 (geodesicFt_mapsTo ht hz))
  have hFg_o := geodesicFt_isLittleO_cube hF ht
  have hS_o : (fun z ↦ (F (geodesicFt t z)).1 - (geodesicFt t z).1) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      simpa using norm_fst_le (F (geodesicFt t z) - geodesicFt t z))).trans_isLittleO hFg_o
  have hP_o : (fun z ↦ (F (geodesicFt t z)).2 - (geodesicFt t z).2) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) :=
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      simpa using norm_snd_le (F (geodesicFt t z) - geodesicFt t z))).trans_isLittleO hFg_o
  have hS_o1 : (fun z ↦ (F (geodesicFt t z)).1 - (geodesicFt t z).1) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖) :=
    hS_o.trans_isBigO <| Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)] with z hz
      have hle : ‖z - 1‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - 1‖ < 1).le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), Real.norm_of_nonneg (norm_nonneg _),
        one_mul]
      nlinarith [sq_nonneg ‖z - 1‖, norm_nonneg (z - 1)]
  have hφ_o : (fun z ↦ φ z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖ ^ 2) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    let ε : ℝ := c * (1 - t) / 16
    filter_upwards [Asymptotics.isLittleO_iff.mp hS_o (by positivity : 0 < ε),
      Asymptotics.isLittleO_iff.mp hP_o (by positivity : 0 < ε),
      Asymptotics.isLittleO_iff.mp hS_o1 (show (0 : ℝ) < 1 / 2 by norm_num),
      self_mem_nhdsWithin] with z hSz hPz hSz1 hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      rw [h, norm_one] at hz_lt; exact lt_irrefl 1 hz_lt)
    have hd_lo : 1 - t ≤ ‖1 - (t : ℂ) * z‖ := one_sub_le_norm_one_sub_mul ht.1.le hz
    have hd_hi : ‖1 - (t : ℂ) * z‖ ≤ 2 := (norm_sub_le _ _).trans <| by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2, hz_lt, norm_nonneg z]
    have hd_ne : 1 - (t : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1t.trans_le hd_lo)
    set s := (geodesicFt t z).1; set p := (geodesicFt t z).2
    set S := (F (geodesicFt t z)).1; set P := (F (geodesicFt t z)).2
    have h2s_eq : 2 - s = 2 * (1 - z) / (1 - (t : ℂ) * z) := by
      simp only [s, geodesicFt_apply]; rw [eq_div_iff hd_ne, sub_mul, div_mul_cancel₀ _ hd_ne]; ring
    have h1p_eq : 1 - p = (1 - z) * (1 + z) / (1 - (t : ℂ) * z) := by
      simp only [p, geodesicFt_apply]
      rw [eq_div_iff hd_ne, sub_mul, one_mul, div_mul_cancel₀ _ hd_ne]; ring
    have h2s_lo : ‖z - 1‖ ≤ ‖2 - s‖ := by
      rw [h2s_eq, norm_div, norm_mul, Complex.norm_ofNat, norm_sub_rev,
        le_div_iff₀ (h1t.trans_le hd_lo)]
      nlinarith [norm_nonneg (1 - z)]
    have h2s_hi : ‖2 - s‖ ≤ 2 / (1 - t) * ‖z - 1‖ := by
      rw [h2s_eq, norm_div, norm_mul, Complex.norm_ofNat, norm_sub_rev, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) h1t hd_lo
    have h1p_hi : ‖1 - p‖ ≤ 2 / (1 - t) * ‖z - 1‖ := by
      have h1z : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      rw [h1p_eq, norm_div, norm_mul, norm_sub_rev, div_mul_eq_mul_div]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1z hz1_pos.le)
        h1t hd_lo).trans_eq (by ring)
    have h2S_lo : 1 / 2 * ‖z - 1‖ ≤ ‖2 - S‖ := by
      have htri := norm_sub_norm_le (2 - s) (S - s)
      rw [show (2 - s) - (S - s) = 2 - S by ring] at htri
      linarith [(by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hSz1 :
        ‖S - s‖ ≤ 1 / 2 * ‖z - 1‖)]
    have hφ_sub : φ z - z =
        (2 * (S - s) * (1 - p) - 2 * (P - p) * (2 - s)) / ((2 - s) * (2 - S)) := by
      have hφ_eq : φ z - z = psi 1 (s, p) - psi 1 (S, P) := by
        rw [show φ z = -psi 1 (S, P) from rfl, ← neg_psi_one_geodesicFt ht hz]; ring
      rw [hφ_eq]; simp only [psi_apply, map_one, one_mul]
      rw [div_sub_div _ _ (norm_pos_iff.mp (hz1_pos.trans_le h2s_lo))
        (norm_pos_iff.mp ((by positivity : 0 < 1 / 2 * ‖z - 1‖).trans_le h2S_lo))]
      congr 1; ring
    have hterm {a b : ℂ} (ha : ‖a‖ ≤ ε * ‖z - 1‖ ^ 3) (hb : ‖b‖ ≤ 2 / (1 - t) * ‖z - 1‖) :
        ‖2 * a * b‖ ≤ 4 * ε / (1 - t) * ‖z - 1‖ ^ 4 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖a‖ * ‖b‖ ≤ 2 * (ε * ‖z - 1‖ ^ 3) * (2 / (1 - t) * ‖z - 1‖) := by gcongr
        _ = 4 * ε / (1 - t) * ‖z - 1‖ ^ 4 := by ring
    have hnum_hi : ‖2 * (S - s) * (1 - p) - 2 * (P - p) * (2 - s)‖ ≤
        8 * ε / (1 - t) * ‖z - 1‖ ^ 4 := by
      have ht1 := hterm
        (by simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hSz) h1p_hi
      have ht2 := hterm
        (by simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hPz) h2s_hi
      exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hden_lo : 1 / 2 * ‖z - 1‖ ^ 2 ≤ ‖(2 - s) * (2 - S)‖ := by
      rw [norm_mul]
      calc 1 / 2 * ‖z - 1‖ ^ 2 = ‖z - 1‖ * (1 / 2 * ‖z - 1‖) := by ring
        _ ≤ ‖2 - s‖ * ‖2 - S‖ := by gcongr
    rw [hφ_sub, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖2 * (S - s) * (1 - p) - 2 * (P - p) * (2 - s)‖ / ‖(2 - s) * (2 - S)‖
        ≤ (8 * ε / (1 - t) * ‖z - 1‖ ^ 4) / (1 / 2 * ‖z - 1‖ ^ 2) :=
          div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo
      _ = c * ‖z - 1‖ ^ 2 := by dsimp only [ε]; field_simp [h1t.ne', hz1_pos.ne']; ring
  exact unitDisc_huang_lemma hφ_diff hφ_maps (by simp [hF0, psi_apply]) hφ_o

private lemma geodesicFt_invariant_of_burnsKrantz_at_two_one {F : ℂ × ℂ → ℂ × ℂ}
    (hF : IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1) F)
    (hF0 : F (0, 0) = (0, 0)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F (geodesicFt t z) = geodesicFt t z := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t_c : (1 : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hnt_norm : ‖(-(t : ℂ))‖ < 1 := by simpa using ht_norm
  have hneg_psi := neg_psi_one_comp_geodesicFt_eq_id hF hF0 ht
  let P : ℂ → ℂ := fun z ↦ (F (geodesicFt t z)).2
  let m : ℂ → ℂ := fun z ↦ (z - (t : ℂ)) / (1 - starRingEnd ℂ (t : ℂ) * z)
  let minv : ℂ → ℂ := fun w ↦ (w - (-(t : ℂ))) / (1 - starRingEnd ℂ (-(t : ℂ)) * w)
  let q : ℂ → ℂ := dslope P 0
  have hm_eq (z : ℂ) : m z = (z - (t : ℂ)) / (1 - (t : ℂ) * z) := by simp [m]
  have hminv_eq (w : ℂ) : minv w = (w + (t : ℂ)) / (1 + (t : ℂ) * w) := by
    simp only [minv, map_neg, Complex.conj_ofReal, sub_neg_eq_add, neg_mul]
  have hP_diff : DifferentiableOn ℂ P (Metric.ball (0 : ℂ) 1) :=
    differentiable_snd.differentiableOn.comp
      (hF.2.1.comp (differentiableOn_geodesicFt ht) (geodesicFt_mapsTo ht)) fun _ _ ↦ Set.mem_univ _
  have hP_maps : Set.MapsTo P (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ snd_mem_ball_of_mem_symmetrizedBidisc (hF.2.2.1 (geodesicFt_mapsTo ht hz))
  have hP0 : P 0 = 0 := by simp [P, hF0]
  have hP_maps_cl : Set.MapsTo P (Metric.ball (0 : ℂ) 1) (Metric.closedBall (P 0) 1) :=
    hP0.symm ▸ fun _ hz ↦ Metric.ball_subset_closedBall (hP_maps hz)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).mpr
      hP_diff
  have hq_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦ by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hP_diff hP_maps_cl hz
  have hq_o : (fun z ↦ q z - m z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖ ^ 3) := by
    have hP_o : (fun z ↦ P z - (geodesicFt t z).2) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
        (fun z ↦ ‖z - 1‖ ^ 3) :=
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
        simpa [P] using norm_snd_le (F (geodesicFt t z) - geodesicFt t z))).trans_isLittleO
        (geodesicFt_isLittleO_cube hF ht)
    have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds 1 (by norm_num)
    have hinv_O : (fun z : ℂ ↦ z⁻¹) =O[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun _ : ℂ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound 2 <| by
        filter_upwards [nhdsWithin_le_nhds hball] with z hz
        have hlt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hge : 1 / 2 ≤ ‖z‖ := by
          have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, norm_sub_rev] at this; linarith
        rw [norm_inv, norm_one, mul_one]; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge
    refine (hinv_O.mul_isLittleO hP_o).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [nhdsWithin_le_nhds hball] with z hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hlt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [h0, zero_sub, norm_neg, norm_one] at hlt; norm_num at hlt
    simp only [q, hm_eq, dslope_of_ne _ hz_ne, slope_def_field, hP0, sub_zero, geodesicFt_apply]
    field_simp [hz_ne]
  have hq_maps : Set.MapsTo q (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    by_contra hnot
    simp only [Set.MapsTo, Metric.mem_ball, dist_zero_right] at hnot; push Not at hnot
    obtain ⟨z₀, hz₀_lt, hge⟩ := hnot
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz₀_lt
    obtain ⟨c, _, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hP_diff hP_maps_cl ⟨z₀, hz₀, by simpa [q] using le_antisymm (hq_le z₀ hz₀) hge⟩
    have hc_o : (fun r : ℝ ↦ c - m (r : ℂ)) =o[𝓝[<] 1] (fun r : ℝ ↦ ‖(r : ℂ) - 1‖ ^ 3) := by
      refine (hq_o.comp_tendsto radial_tendsto_nhdsWithin_ball_one).congr' ?_
        (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hPr : P (r : ℂ) = (r : ℂ) * c := by simpa [hP0, smul_eq_mul] using haff hr_mem
      simp only [Function.comp_apply, q, dslope_of_ne _ hr_ne, slope_def_field, hP0, sub_zero,
        hPr, mul_div_cancel_left₀ _ hr_ne]
    have hc_eq1 : c = 1 := by
      have hm_tend : Tendsto (fun r : ℝ ↦ m (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
        have hcont : ContinuousAt (fun r : ℝ ↦ ((r : ℂ) - (t : ℂ)) / (1 - (t : ℂ) * (r : ℂ))) 1 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h1t_c)
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simp only [Complex.ofReal_one, mul_one, div_self h1t_c] at h
        exact h.congr fun r ↦ (hm_eq (r : ℂ)).symm
      have hzero : Tendsto (fun r : ℝ ↦ c - m (r : ℂ)) (𝓝[<] 1) (𝓝 0) :=
        hc_o.trans_tendsto <| by
          simpa using ((by fun_prop : Continuous fun r : ℝ ↦ ‖(r : ℂ) - 1‖ ^ 3).tendsto
            (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hzero.add hm_tend
    subst hc_eq1
    obtain ⟨r, ⟨hr0, hr1⟩, hbd⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (Asymptotics.isLittleO_iff.mp hc_o (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1tr_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
    have hn : ‖(r : ℂ) - 1‖ = 1 - r := by
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), neg_sub]
    have hdiff_eq : (1 : ℂ) - m (r : ℂ) = (((1 + t) * (1 - r) / (1 - t * r) : ℝ) : ℂ) := by
      have htr_c : (1 : ℂ) - (t : ℂ) * (r : ℂ) ≠ 0 := by exact_mod_cast h1tr_pos.ne'
      rw [hm_eq]; push_cast; rw [eq_div_iff htr_c, sub_mul, one_mul, div_mul_cancel₀ _ htr_c]; ring
    rw [hdiff_eq, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith [ht.1]) h1r.le) h1tr_pos.le),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hn] at hbd
    have hlo : 1 - r ≤ (1 + t) * (1 - r) / (1 - t * r) := by
      rw [le_div_iff₀ h1tr_pos]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [ht.1, hr0] : 1 - t * r ≤ 1 + t) h1r.le]
    nlinarith [sq_nonneg (1 - r)]
  have hm_maps : Set.MapsTo m (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht_norm
  have hminv_m : Set.LeftInvOn minv m (Metric.ball (0 : ℂ) 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht_norm
  have hm_minv : Set.LeftInvOn m minv (Metric.ball (0 : ℂ) 1) := by
    simpa only [m, minv, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnt_norm
  have hψ_cond : IsBurnsKrantzAt (Metric.ball (0 : ℂ) 1) 1 (minv ∘ q) := by
    refine ⟨by rw [frontier_ball (0 : ℂ) one_ne_zero]; simp,
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnt_norm).comp
        hq_diff hq_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnt_norm).comp hq_maps, ?_⟩
    have hadd_lo {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - t ≤ ‖1 + (t : ℂ) * w‖ := by
      simpa [mul_neg, sub_neg_eq_add] using one_sub_le_norm_one_sub_mul ht.1.le
        (show -w ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hbig : (fun z ↦ minv (q z) - z) =O[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ q z - m z) :=
      Asymptotics.IsBigO.of_bound ((1 - t ^ 2) / (1 - t) ^ 2) <| by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hdq := hadd_lo (hq_maps hz); have hdm := hadd_lo (hm_maps hz)
        have hid : minv (q z) - z =
            ((1 - (t : ℂ) ^ 2) * (q z - m z)) / ((1 + (t : ℂ) * q z) * (1 + (t : ℂ) * m z)) := by
          rw [show minv (q z) - z = minv (q z) - minv (m z) by rw [hminv_m hz],
            hminv_eq, hminv_eq, div_sub_div _ _ (norm_pos_iff.mp (h1t.trans_le hdq))
              (norm_pos_iff.mp (h1t.trans_le hdm))]
          congr 1; ring
        have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [hid, norm_div, norm_mul, norm_mul,
          show (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h1t2_nn, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg h1t2_nn (norm_nonneg _)) (sq_pos_of_pos h1t)
          (by rw [sq]; exact mul_le_mul hdq hdm h1t.le (h1t.le.trans hdq))
    exact hbig.trans_isLittleO hq_o
  have hψ_id := unitDisc_burns_krantz_at_one.2 (minv ∘ q) hψ_cond
  intro z hz
  have hq_eq : q z = m z := by rw [← hm_minv (hq_maps hz)]; exact congrArg m (hψ_id hz)
  have hP_eq : P z = (geodesicFt t z).2 := by
    by_cases hz0 : z = 0
    · subst hz0; simp [hP0]
    · have h1 := congrArg (z * ·) hq_eq
      simp only [q, hm_eq, dslope_of_ne _ hz0, slope_def_field, hP0, sub_zero, geodesicFt_apply]
        at h1 ⊢
      field_simp [hz0] at h1 ⊢; linear_combination h1
  have hq_mem := geodesicFt_mapsTo ht hz
  have hpsi_eq : psi 1 (F (geodesicFt t z)) = psi 1 (geodesicFt t z) := by
    linear_combination -((hneg_psi z hz).trans (neg_psi_one_geodesicFt ht hz).symm)
  have hFq_prod : ((F (geodesicFt t z)).1, (geodesicFt t z).2) = F (geodesicFt t z) :=
    Prod.ext rfl hP_eq.symm
  exact Prod.ext
    (psi_eq_psi_imp_fst_eq (u := 1) norm_one (snd_mem_ball_of_mem_symmetrizedBidisc hq_mem)
      hq_mem (hFq_prod.symm ▸ hF.2.2.1 hq_mem) (by rwa [hFq_prod]))
    hP_eq

private noncomputable def geodesicFamilyDerivEquiv : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun v := (-(8 / 9 : ℂ) * v.1 + (16 / 9 : ℂ) * v.2, -(2 / 3 : ℂ) * v.1 + (2 / 3 : ℂ) * v.2)
  invFun u := ((9 / 8 : ℂ) * u.1 - 3 * u.2, (9 / 8 : ℂ) * u.1 - (3 / 2 : ℂ) * u.2)
  left_inv v := by ext <;> dsimp <;> ring
  right_inv u := by ext <;> dsimp <;> ring
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasStrictFDerivAt_geodesicFamilyMap :
    HasStrictFDerivAt geodesicFamilyMap (geodesicFamilyDerivEquiv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
      ((1 / 2 : ℂ), (1 / 2 : ℂ)) := by
  let w₀ : ℂ × ℂ := (1 / 2, 1 / 2)
  have hfst := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt (x := w₀)
  have hsnd := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt (x := w₀)
  have hinv := (hasStrictDerivAt_inv (by norm_num [w₀] :
    (1 : ℂ) - w₀.1 * w₀.2 ≠ 0)).hasStrictFDerivAt.comp w₀
      ((hasStrictFDerivAt_const (1 : ℂ) w₀).fun_sub (hfst.fun_mul hsnd))
  have hnum1 := (hsnd.const_mul (2 : ℂ)).fun_mul ((hasStrictFDerivAt_const (1 : ℂ) w₀).fun_sub hfst)
  rw [show geodesicFamilyMap = fun w : ℂ × ℂ ↦
      (2 * w.2 * (1 - w.1) * (1 - w.1 * w.2)⁻¹, w.2 * (w.2 - w.1) * (1 - w.1 * w.2)⁻¹) from
    funext fun w ↦ by simp [geodesicFamilyMap, div_eq_mul_inv]]
  refine Eq.mp (congrArg (fun L ↦ HasStrictFDerivAt _ L w₀) ?_)
    ((hnum1.fun_mul hinv).prodMk ((hsnd.fun_mul (hsnd.fun_sub hfst)).fun_mul hinv))
  apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
  apply Prod.ext <;> simp [geodesicFamilyDerivEquiv, w₀] <;> ring

private lemma eqOn_symmetrizedBidisc_of_eq_on_geodesicFt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {h₁ h₂ : ℂ × ℂ → E}
    (hh₁ : DifferentiableOn ℂ h₁ Complex.symmetrizedBidisc)
    (hh₂ : DifferentiableOn ℂ h₂ Complex.symmetrizedBidisc)
    (heq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      h₁ (geodesicFt s z) = h₂ (geodesicFt s z)) :
    Set.EqOn h₁ h₂ Complex.symmetrizedBidisc := by
  let w₀ : ℂ × ℂ := (1 / 2, 1 / 2)
  have hw₀_mem : geodesicFamilyMap w₀ ∈ Complex.symmetrizedBidisc := by
    rw [show geodesicFamilyMap w₀ = geodesicFt (1 / 2) (1 / 2) by
      simp [geodesicFamilyMap, geodesicFt_apply, w₀]]
    exact geodesicFt_mapsTo (by norm_num) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
  have hopen_good : IsOpen ({w : ℂ × ℂ | 1 - w.1 * w.2 ≠ 0} ∩
      geodesicFamilyMap ⁻¹' Complex.symmetrizedBidisc) :=
    differentiableOn_geodesicFamilyMap.continuousOn.isOpen_inter_preimage
      (isOpen_ne.preimage (by fun_prop)) Complex.isOpen_symmetrizedBidisc
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    Metric.isOpen_iff.mp hopen_good w₀ ⟨by norm_num [w₀], hw₀_mem⟩
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hprod_sub : Metric.ball (1 / 2 : ℂ) δ ×ˢ Metric.ball (1 / 2 : ℂ) δ ⊆
      {w : ℂ × ℂ | 1 - w.1 * w.2 ≠ 0} ∩ geodesicFamilyMap ⁻¹' Complex.symmetrizedBidisc :=
    fun ⟨_, _⟩ ⟨ht, hz⟩ ↦ hδ₀_sub <| Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]
      exact max_lt (ht.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
  have heq_prod : ∀ w ∈ Metric.ball (1 / 2 : ℂ) δ ×ˢ Metric.ball (1 / 2 : ℂ) δ,
      h₁ (geodesicFamilyMap w) = h₂ (geodesicFamilyMap w) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have htri := norm_add_le (z - 1 / 2) (1 / 2 : ℂ)
      rw [sub_add_cancel] at htri
      linarith [min_le_right δ₀ (1 / 4 : ℝ), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hΦz_diff : DifferentiableOn ℂ (fun s : ℂ ↦ geodesicFamilyMap (s, z))
        (Metric.ball (1 / 2 : ℂ) δ) :=
      differentiableOn_geodesicFamilyMap.comp
        (differentiable_id.prodMk (differentiable_const z)).differentiableOn
        fun s hs ↦ (hprod_sub (show (s, z) ∈ _ from ⟨hs, hz⟩)).1
    have hh₁_diff : DifferentiableOn ℂ (fun s : ℂ ↦ h₁ (geodesicFamilyMap (s, z)))
        (Metric.ball (1 / 2 : ℂ) δ) :=
      hh₁.comp hΦz_diff fun s hs ↦ (hprod_sub (show (s, z) ∈ _ from ⟨hs, hz⟩)).2
    have hh₂_diff : DifferentiableOn ℂ (fun s : ℂ ↦ h₂ (geodesicFamilyMap (s, z)))
        (Metric.ball (1 / 2 : ℂ) δ) :=
      hh₂.comp hΦz_diff fun s hs ↦ (hprod_sub (show (s, z) ∈ _ from ⟨hs, hz⟩)).2
    have hseq_Ioo (n : ℕ) : (1 / 2 : ℝ) + δ / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
      have hlt : δ / ((n : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact ⟨by linarith, by linarith [min_le_right δ₀ (1 / 4 : ℝ)]⟩
    have hh₁_an := hh₁_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
    have hh₂_an := hh₂_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
    exact hh₁_an.eqOn_of_preconnected_of_frequently_eq hh₂_an
      (convex_ball (1 / 2 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ_pos)
      ((by simpa using tendsto_add_div_nhdsWithin_ne (1 / 2 : ℝ) hδ_pos :
          Tendsto (fun n : ℕ ↦ (((1 / 2 : ℝ) + δ / ((n : ℝ) + 2) : ℝ) : ℂ))
            atTop (𝓝[≠] (1 / 2 : ℂ))).frequently
        (Frequently.of_forall fun n ↦ heq _ (hseq_Ioo n) z hz_ball)) ht
  have hev_tgt : h₁ =ᶠ[𝓝 (geodesicFamilyMap w₀)] h₂ := by
    have hmap : ∀ᶠ y in Filter.map geodesicFamilyMap (𝓝 w₀), h₁ y = h₂ y :=
      Filter.eventually_map.mpr <| by
        filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds _ hδ_pos)
          (Metric.ball_mem_nhds _ hδ_pos)] with w hw using heq_prod w hw
    rwa [hasStrictFDerivAt_geodesicFamilyMap.map_nhds_eq_of_equiv] at hmap
  have hh₁_an := hh₁.analyticOnNhd_of_finiteDimensional Complex.isOpen_symmetrizedBidisc
  have hh₂_an := hh₂.analyticOnNhd_of_finiteDimensional Complex.isOpen_symmetrizedBidisc
  exact hh₁_an.eqOn_of_preconnected_of_eventuallyEq hh₂_an
    isConnected_symmetrizedBidisc.isPreconnected hw₀_mem hev_tgt

/-- For `t ∈ Ioo 0 1`, `geodesicFt t` is a complex geodesic in `Complex.symmetrizedBidisc` with
strict left inverse `-psi 1`. -/
theorem geodesicFt_isComplexGeodesic {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeftInverse Complex.symmetrizedBidisc (geodesicFt t) (fun q ↦ -psi 1 q) ∧
      IsComplexGeodesic Complex.symmetrizedBidisc (geodesicFt t) := by
  have hleft : IsLeftInverse Complex.symmetrizedBidisc (geodesicFt t) (fun q ↦ -psi 1 q) :=
    ⟨(differentiableOn_psi_symmetrizedBidisc norm_one.le).neg,
      fun q hq ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using
          psi_mem_ball_of_mem_symmetrizedBidisc (ω := 1) norm_one.le hq,
      fun z hz ↦ neg_psi_one_geodesicFt ht hz⟩
  exact ⟨hleft, differentiableOn_geodesicFt ht, geodesicFt_mapsTo ht, fun q ↦ -psi 1 q, hleft⟩

/-- **Remark 3.2 (Uniqueness of `psi 1` among `{psi ω | ‖ω‖ ≤ 1}` as left inverse up to
automorphism for `geodesicFt t`)**: for `t ∈ Ioo 0 1` and `‖ω‖ ≤ 1`, `psi ω` is a left inverse up
to disc automorphism to `geodesicFt t` if and only if `ω = 1`. -/
theorem psi_geodesicFt_isLeftInverseUpToAut_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ω : ℂ}
    (hω : ‖ω‖ ≤ 1) :
    IsLeftInverseUpToAut Complex.symmetrizedBidisc (geodesicFt t) (psi ω) ↔ ω = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← psi_geodesicFt_deriv_zero_iff ht hω]
    have hbih := h.2.2
    rw [Complex.isBiholomorphicOn_iff] at hbih
    obtain ⟨hφ_diff, hφ_bij, g, hg_diff, hleft, _⟩ := hbih
    let φ : ℂ → ℂ := psi ω ∘ geodesicFt t
    have hφ0 : φ 0 = 0 := by simp [φ, psi_apply]
    have hg0 : g 0 = 0 := by
      have h0 : g (φ 0) = 0 := hleft (Metric.mem_ball_self one_pos)
      rwa [hφ0] at h0
    have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hφ_bij.surjOn hw
      rw [hleft hz]
      exact hz
    have hφ_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ 0) 1) :=
      hφ0.symm ▸ fun _ hz ↦ Metric.ball_subset_closedBall (hφ_bij.mapsTo hz)
    have hg_cl : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (g 0) 1) :=
      hg0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hg_maps hw)
    have hdφ : ‖deriv φ 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hφ_diff hφ_cl one_pos
    have hdg : ‖deriv g 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff hg_cl one_pos
    have h0_nhds := isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℂ)) one_pos)
    have hprod : deriv g 0 * deriv φ 0 = 1 := by
      have hd1 : HasDerivAt φ (deriv φ 0) 0 := (hφ_diff.differentiableAt h0_nhds).hasDerivAt
      have hd2 : HasDerivAt g (deriv g 0) (φ 0) :=
        hφ0.symm ▸ (hg_diff.differentiableAt h0_nhds).hasDerivAt
      have hcomp := (hd2.comp 0 hd1).congr_of_eventuallyEq
        (Filter.eventually_of_mem h0_nhds fun z hz ↦ (hleft hz).symm)
      exact hcomp.unique (hasDerivAt_id 0)
    have hnorm_prod : ‖deriv g 0‖ * ‖deriv φ 0‖ = 1 := by
      rw [← norm_mul, hprod, norm_one]
    exact le_antisymm hdφ (by nlinarith [norm_nonneg (deriv φ 0), norm_nonneg (deriv g 0)])
  · rintro rfl
    refine ⟨differentiableOn_psi_symmetrizedBidisc norm_one.le, psi_mapsTo_ball norm_one.le, ?_⟩
    have hf_diff := (differentiableOn_psi_symmetrizedBidisc norm_one.le).comp
      (differentiableOn_geodesicFt ht) (geodesicFt_mapsTo ht)
    have hf_maps := (psi_mapsTo_ball norm_one.le).comp (geodesicFt_mapsTo ht)
    have hneg_maps : Set.MapsTo (fun z : ℂ ↦ -z) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine Complex.IsBiholomorphicOn.of_inv hf_diff differentiable_neg.differentiableOn
      hf_maps hneg_maps (fun z hz ↦ neg_psi_one_geodesicFt ht hz) (fun w hw ↦ ?_)
    have h := neg_psi_one_geodesicFt ht (hneg_maps hw)
    simpa using neg_eq_iff_eq_neg.mp h

/-- **Kosiński–Zwonek global left-inverse uniqueness for `geodesicFt t` (`main.tex`, Remark 3.2,
line 436)**: for every `t ∈ Ioo 0 1`, a map `G : ℂ × ℂ → ℂ` is a left inverse to `geodesicFt t` on
`Complex.symmetrizedBidisc` if and only if `G` is complex differentiable on
`Complex.symmetrizedBidisc` and coincides with `q ↦ -psi 1 q` on `Complex.symmetrizedBidisc`. -/
theorem geodesicFt_isLeftInverse_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {G : ℂ × ℂ → ℂ} :
    IsLeftInverse Complex.symmetrizedBidisc (geodesicFt t) G ↔
      DifferentiableOn ℂ G Complex.symmetrizedBidisc ∧
        ∀ q ∈ Complex.symmetrizedBidisc, G q = -psi 1 q := by
  refine ⟨fun hG ↦ ⟨hG.1, ?_⟩, fun ⟨hG_diff, hG_eq⟩ ↦ ?_⟩
  · have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ Complex.symmetrizedBidisc := by
      rw [Complex.mem_symmetrizedBidisc_iff]
      norm_num
    have hG0 : G (0, 0) = 0 := by
      simpa [geodesicFt_zero] using hG.2.2 0 (Metric.mem_ball_self one_pos)
    let L : (ℂ × ℂ) →L[ℂ] ℂ := fderiv ℂ G (0, 0)
    have hL : HasFDerivAt G L (0, 0) :=
      (hG.1.differentiableAt (Complex.isOpen_symmetrizedBidisc.mem_nhds h0_mem)).hasFDerivAt
    let a : ℂ := L (1, 0)
    let b : ℂ := L (0, 1)
    have hL_apply (u v : ℂ) : L (u, v) = u * a + v * b := by
      have hdecomp : (u, v) = u • ((1 : ℂ), (0 : ℂ)) + v • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp
      conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
      simp [a, b, smul_eq_mul]
    have h2a_le : ‖2 * a‖ ≤ 1 := by
      let φ₁ : ℂ → ℂ := G ∘ royalGeodesic
      have hφ₁_diff : DifferentiableOn ℂ φ₁ (Metric.ball (0 : ℂ) 1) :=
        hG.1.comp differentiable_royalGeodesic.differentiableOn royalGeodesic_mapsTo
      have hφ₁_0 : φ₁ 0 = 0 := by simpa [φ₁, royalGeodesic_apply] using hG0
      have hφ₁_cl : Set.MapsTo φ₁ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ₁ 0) 1) :=
        hφ₁_0.symm ▸ fun _ hz ↦ Metric.ball_subset_closedBall (hG.2.1 (royalGeodesic_mapsTo hz))
      have hd_roy : HasDerivAt royalGeodesic (2, 0) 0 := by
        change HasDerivAt (fun z : ℂ ↦ (2 * z, z ^ 2)) (2, 0) 0
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).prodMk (hasDerivAt_pow 2 (0 : ℂ))
      have hd_φ₁ : HasDerivAt φ₁ (2 * a) 0 := by
        have hcomp := (show HasFDerivAt G L (royalGeodesic 0) by
          simpa [royalGeodesic_apply] using hL).comp_hasDerivAt 0 hd_roy
        simpa [φ₁, hL_apply, zero_mul, add_zero] using hcomp
      rw [← hd_φ₁.deriv]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hφ₁_diff hφ₁_cl one_pos
    have hb_le : ‖b‖ ≤ 1 := by
      let φ₂ : ℂ → ℂ := G ∘ flatGeodesic 0
      have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
      have hφ₂_diff : DifferentiableOn ℂ φ₂ (Metric.ball (0 : ℂ) 1) :=
        hG.1.comp (differentiable_flatGeodesic 0).differentiableOn (flatGeodesic_mapsTo h0_ball)
      have hφ₂_0 : φ₂ 0 = 0 := by simpa [φ₂, flatGeodesic_apply] using hG0
      have hφ₂_cl : Set.MapsTo φ₂ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ₂ 0) 1) :=
        hφ₂_0.symm ▸ fun _ hz ↦
          Metric.ball_subset_closedBall (hG.2.1 (flatGeodesic_mapsTo h0_ball hz))
      have hd_flat : HasDerivAt (flatGeodesic 0) (0, 1) 0 := by
        change HasDerivAt (fun z : ℂ ↦ (0 + starRingEnd ℂ 0 * z, z)) (0, 1) 0
        simpa using (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id (0 : ℂ))
      have hd_φ₂ : HasDerivAt φ₂ b 0 := by
        have hcomp := (show HasFDerivAt G L (flatGeodesic 0 0) by
          simpa [flatGeodesic_apply] using hL).comp_hasDerivAt 0 hd_flat
        simpa [φ₂, hL_apply, zero_mul, zero_add, one_mul] using hcomp
      rw [← hd_φ₂.deriv]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hφ₂_diff hφ₂_cl one_pos
    have hd_ft (s : ℝ) : HasDerivAt (geodesicFt s) (2 * (1 - (s : ℂ)), -(s : ℂ)) 0 := by
      have hd : HasDerivAt (fun z : ℂ ↦ 1 - (s : ℂ) * z) (-(s : ℂ)) 0 := by
        simpa using
          (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ))
      have hf1 : HasDerivAt (fun z : ℂ ↦ (geodesicFt s z).1) (2 * (1 - (s : ℂ))) 0 := by
        simpa [geodesicFt_apply] using
          (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).mul_const (1 - (s : ℂ))).fun_div hd
            (by simp)
      have hf2 : HasDerivAt (fun z : ℂ ↦ (geodesicFt s z).2) (-(s : ℂ)) 0 := by
        simpa [geodesicFt_apply] using
          ((hasDerivAt_id (0 : ℂ)).fun_mul
            ((hasDerivAt_id (0 : ℂ)).sub_const (s : ℂ))).fun_div hd (by simp)
      exact hf1.prodMk hf2
    have hconv : (1 - (t : ℂ)) * (2 * a) + (t : ℂ) * (-b) = 1 := by
      have hcomp := (show HasFDerivAt G L (geodesicFt t 0) by
        simpa [geodesicFt_zero] using hL).comp_hasDerivAt 0 (hd_ft t)
      have hid_at : HasDerivAt (G ∘ geodesicFt t) 1 0 :=
        (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℂ)) one_pos))
            fun z hz ↦ hG.2.2 z hz)
      have heq := hcomp.unique hid_at
      rw [hL_apply] at heq
      linear_combination heq
    have hre_eq : (1 - t) * (2 * a).re + t * (-b).re = 1 := by
      have hre := congrArg Complex.re hconv
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat, sub_zero, zero_mul] at hre ⊢
      exact hre
    have h2a_re_le : (2 * a).re ≤ 1 := (Complex.re_le_norm (2 * a)).trans h2a_le
    have hnb_re_le : (-b).re ≤ 1 := (Complex.re_le_norm (-b)).trans (by simpa using hb_le)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h2a_re1 : (2 * a).re = 1 := by nlinarith [ht.1]
    have hnb_re1 : (-b).re = 1 := by nlinarith [ht.1]
    have h2a_eq1 : 2 * a = 1 := by
      have hns : (2 * a).re ^ 2 + (2 * a).im ^ 2 ≤ 1 := by
        simp only [sq]
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) h2a_le
      rw [h2a_re1, one_pow] at hns
      exact Complex.ext h2a_re1 (by rw [Complex.one_im]; nlinarith [sq_nonneg (2 * a).im])
    have hb_eq : b = -1 := by
      have hns : (-b).re ^ 2 + (-b).im ^ 2 ≤ 1 := by
        simp only [sq]
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_neg]
        exact pow_le_one₀ (norm_nonneg _) hb_le
      rw [hnb_re1, one_pow] at hns
      have hnb1 : -b = 1 :=
        Complex.ext hnb_re1 (by rw [Complex.one_im]; nlinarith [sq_nonneg (-b).im])
      linear_combination -hnb1
    have ha_eq : a = 1 / 2 := by linear_combination h2a_eq1 / 2
    have hG_ft (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        G (geodesicFt s z) = -psi 1 (geodesicFt s z) := by
      let ψ : ℂ → ℂ := G ∘ geodesicFt s
      have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
        hG.1.comp (differentiableOn_geodesicFt hs) (geodesicFt_mapsTo hs)
      have hψ_0 : ψ 0 = 0 := by simpa [ψ, geodesicFt_zero] using hG0
      have hψ_cl : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (ψ 0) 1) :=
        hψ_0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hG.2.1 (geodesicFt_mapsTo hs hw))
      have hd_ψ : HasDerivAt ψ 1 0 := by
        have hcomp := (show HasFDerivAt G L (geodesicFt s 0) by
          simpa [geodesicFt_zero] using hL).comp_hasDerivAt 0 (hd_ft s)
        have hval : L (2 * (1 - (s : ℂ)), -(s : ℂ)) = 1 := by
          rw [hL_apply, ha_eq, hb_eq]
          ring
        rwa [hval] at hcomp
      have hderiv0 : deriv ψ 0 = 1 := hd_ψ.deriv
      obtain ⟨c, _, hc⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
        hψ_diff hψ_cl ⟨0, Metric.mem_ball_self one_pos, by simp [dslope_same, hderiv0]⟩
      have hc1 : c = 1 := by
        have hd_c : HasDerivAt ψ c 0 :=
          mul_one c ▸ ((hasDerivAt_id (0 : ℂ)).const_mul c).congr_of_eventuallyEq
            (Filter.eventually_of_mem
              (isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℂ)) one_pos))
              fun ζ hζ ↦ by
                have hζ' := hc hζ
                simpa [hψ_0, mul_comm ζ c] using hζ')
        rw [← hderiv0, hd_c.deriv]
      have hψz : ψ z = z := by simpa [hψ_0, hc1] using hc hz
      exact hψz.trans (neg_psi_one_geodesicFt hs hz).symm
    exact eqOn_symmetrizedBidisc_of_eq_on_geodesicFt hG.1
      (differentiableOn_psi_symmetrizedBidisc norm_one.le).neg hG_ft
  · have hbase := (geodesicFt_isComplexGeodesic ht).1
    exact ⟨hG_diff, fun q hq ↦ by rw [hG_eq q hq]; exact hbase.2.1 hq,
      fun z hz ↦ by rw [hG_eq _ (geodesicFt_mapsTo ht hz)]; exact hbase.2.2 z hz⟩

/-- **Burns–Krantz rigidity at the royal Shilov boundary point `(2, 1)`**:
`Complex.symmetrizedBidisc` has Burns–Krantz rigidity at `(2, 1)`. -/
theorem symmetrizedBidisc_burns_krantz_at_two_one :
    HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc (2, 1) := by
  have hshilov : ((2 : ℂ), (1 : ℂ)) ∈ symmetrizedBidiscShilovBoundary :=
    mem_symmetrizedBidiscShilovBoundary_iff.mpr ⟨1, 1, norm_one, norm_one, by norm_num⟩
  refine ⟨symmetrizedBidiscShilovBoundary_subset_frontier hshilov, fun F hF ↦ ?_⟩
  have hF0 : F (0, 0) = (0, 0) := by
    simpa [royalGeodesic_apply] using
      royalGeodesic_invariant_of_burnsKrantz_at_two_one hF 0 (Metric.mem_ball_self one_pos)
  exact eqOn_symmetrizedBidisc_of_eq_on_geodesicFt hF.2.1 differentiableOn_id
    fun s hs z hz ↦ geodesicFt_invariant_of_burnsKrantz_at_two_one hF hF0 hs z hz

end CaseTwo

/-! ### Main rigidity theorem on the Shilov boundary and witnesses -/

section MainTheorem

/-- **Theorem 3.1 (Burns–Krantz rigidity on the Shilov boundary of the symmetrized bidisc)**: the
Burns–Krantz rigidity property holds for `(Complex.symmetrizedBidisc, w)` at every point `w` of
`symmetrizedBidiscShilovBoundary`. -/
theorem theorem_burns_krantz_symmetrized_bidisc :
    ∀ w ∈ symmetrizedBidiscShilovBoundary,
      HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc w := by
  intro w hw
  obtain ⟨u, ω, hu, hω, hrot⟩ := exists_rot_eq_one_add_of_mem_shilov hw
  rw [← hasBurnsKrantzRigidityAt_symmetrizedBidiscRot_iff hu w, hrot]
  by_cases h1 : ω = 1
  · subst h1
    rw [show ((1 : ℂ) + 1, (1 : ℂ)) = (2, 1) by norm_num]
    exact symmetrizedBidisc_burns_krantz_at_two_one
  · exact symmetrizedBidisc_burns_krantz_at_one_add_ne_one hω h1

end MainTheorem

section Witnesses

/-- Positive witnesses on `Complex.symmetrizedBidisc`: both `(2, 1)` and `(0, -1)` belong to
`symmetrizedBidiscShilovBoundary`, `id` satisfies the Burns–Krantz condition at `(2, 1)`, and
Burns–Krantz rigidity holds at both points. -/
theorem symmetrizedBidisc_shilov_witnesses :
    IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1) id ∧
      HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc (2, 1) ∧
      HasBurnsKrantzRigidityAt Complex.symmetrizedBidisc (0, -1) := by
  have hw1 : ((2 : ℂ), (1 : ℂ)) ∈ symmetrizedBidiscShilovBoundary :=
    mem_symmetrizedBidiscShilovBoundary_iff.mpr ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  have hw2 : ((0 : ℂ), (-1 : ℂ)) ∈ symmetrizedBidiscShilovBoundary :=
    mem_symmetrizedBidiscShilovBoundary_iff.mpr ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  exact ⟨isBurnsKrantzAt_id (symmetrizedBidiscShilovBoundary_subset_frontier hw1),
    theorem_burns_krantz_symmetrized_bidisc _ hw1,
    theorem_burns_krantz_symmetrized_bidisc _ hw2⟩

/-- Negative witness: the nontrivial rotational automorphism `symmetrizedBidiscRot (-1)` does not
satisfy the Burns–Krantz condition at `(2, 1)` on `Complex.symmetrizedBidisc`. -/
theorem not_isBurnsKrantzAt_rot_neg_one_symmetrizedBidisc :
    ¬ IsBurnsKrantzAt Complex.symmetrizedBidisc (2, 1)
      (symmetrizedBidiscRot (-1)) := by
  intro h
  have hmem : ((1 / 2 : ℂ), (0 : ℂ)) ∈ Complex.symmetrizedBidisc := by
    rw [Complex.mem_symmetrizedBidisc_iff]; norm_num
  have heq := congrArg Prod.fst (symmetrizedBidisc_burns_krantz_at_two_one.2 _ h hmem)
  simp [symmetrizedBidiscRot_apply] at heq
  norm_num at heq

end Witnesses

end

end Papers.arxiv_2409_10700
