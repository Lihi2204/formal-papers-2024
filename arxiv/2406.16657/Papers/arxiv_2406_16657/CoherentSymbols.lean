module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.CoherentStates

/-!
# Covariant Symbols of `-Δ` and Eroded-Domain Overfilling (Section 2.3)

Formalization of the covariant symbol identities and eroded-domain overfilling theorem in
Section 2.3 (`main.tex:171–206`) of Timon Ruben Weinmann, *The Coherent State Transform and an
Application to the Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under standard Lean axioms:

- **Covariant symbols (`Lemma 2.6` at `main.tex:171–185` and `Lemma 2.7` at `main.tex:186–191`)**:
  coordinate derivatives `∂_{x_j}` and `∂_{x_j}²` of coherent states `e_{ξ,y}`, the quadratic-form
  identity `∫ ‖∂_{x_j} e_{ξ,y}(x)‖² dx = ξ_j² + ∫ (∂_{z_j} g(z))² dz`, and the inner-product
  identities `⟪e_{ξ,y}, -∂_{x_j}² e_{ξ,y}⟫ = ξ_j² + ∫ (∂_{z_j} g(z))² dz` and
  `⟪e_{ξ,y}, -Δ e_{ξ,y}⟫ = ‖ξ‖² + ∑_j ∫ (∂_{z_j} g(z))² dz`.
- **Eroded domains and overfilling (`Proposition 2.8` at `main.tex:192–206`)**:
  `Ω_ε = {x ∈ Ω | closedBall x ε ⊆ Ω}`, openness of `Ω_ε`, boundary-distance characterization
  `Ω_ε = {x ∈ Ω | ε < infDist x (frontier Ω)}`, iterated erosion `(Ω_ε)_ε = Ω_{2ε}`, support
  localization of `e^ε_{ξ,y}` in `Ω_ε` for `y ∈ Ω_{2ε}`, and overfilling of `(e^ε_{ξ,y})` in
  `L²(Ω_ε)` (`isOverfilling_coherentState_eroded`, proved for arbitrary open `Ω ⊆ ℝᵈ`, generalizing
  `Proposition 2.8` by removing the finite-volume hypothesis).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Interval NNReal lp

namespace Papers.arxiv_2406_16657

/-! ### Section 2.3: Covariant Symbols of `-∂_{x_j}²` and `-Δ` (Lemmas 2.6 and 2.7) -/

section CovariantSymbols

variable {d : ℕ}

/-- Coordinate partial derivative `∂_{z_j} f(z)` of a real-valued function on `ℝᵈ`. -/
@[expose] def partialCoord (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single j 1)

/-- Definitional unfolding of `partialCoord`. -/
theorem partialCoord_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    partialCoord f j z = fderiv ℝ f z (EuclideanSpace.single j 1) :=
  rfl

/-- Coordinate partial derivative `∂_{x_j} f(x)` of a complex-valued function on `ℝᵈ`. -/
@[expose] def partialCoordComplex (f : EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `partialCoordComplex`. -/
theorem partialCoordComplex_def (f : EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialCoordComplex f j x = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  rfl

private lemma contDiff_partialCoord {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (j : Fin d) :
    ContDiff ℝ n (partialCoord f j) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma hasCompactSupport_partialCoord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : HasCompactSupport f) (j : Fin d) :
    HasCompactSupport (partialCoord f j) := by
  refine hf_supp.of_isClosed_subset (isClosed_tsupport _)
    ((isClosed_tsupport _).closure_subset_iff.mpr fun z hz ↦ ?_)
  by_contra hnot
  have hzero : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfderiv : fderiv ℝ f z = 0 := by
    rw [hzero.fderiv_eq]; simp
  rw [Function.mem_support, partialCoord, hfderiv, zero_apply] at hz
  exact hz rfl

private lemma partialCoordComplex_exp_mul {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 1 h) (ξ y x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoordComplex
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(h (w - y))) j x =
      Complex.I * ↑(ξ j) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(h (x - y))) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord h j (x - y)) := by
  let mulI : ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun z := Complex.I * z
          map_add' z₁ z₂ := mul_add Complex.I z₁ z₂
          map_smul' r z := by simp [Complex.real_smul]; ring }
      cont := continuous_const.mul continuous_id }
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ))
      ((Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) •
        (mulI.comp (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x := by
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Complex.I * ↑⟪ξ, w⟫_ℝ)
        (mulI.comp (Complex.ofRealCLM.comp (innerSL ℝ ξ))) x :=
      mulI.hasFDerivAt.comp x (Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt
    exact hlin.cexp
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (h (w - y) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ h (x - y)).comp (ContinuousLinearMap.id ℝ _))) x := by
    have hh_at : HasFDerivAt h (fderiv ℝ h (x - y)) (x - y) :=
      (hh.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp x (hh_at.comp x ((hasFDerivAt_id x).sub_const y))
  have hmul : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(h (w - y))) _ x := h1.mul h2
  rw [partialCoordComplex, hmul.fderiv]
  simp only [mulI, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul, smul_eq_mul, partialCoord]
  ring

private lemma contDiff_exp_mul {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (ξ y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(h (w - y))) := by
  have h1 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * Complex.ofRealCLM (innerSL ℝ ξ w))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff)).cexp
  have h2 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦ Complex.ofRealCLM (h (w - y))) :=
    Complex.ofRealCLM.contDiff.comp (hh.comp (contDiff_id.sub contDiff_const))
  exact h1.mul h2

private lemma partialCoordComplex_coherentStateFun (g : CoherentWindow d)
    (ξ y x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoordComplex (coherentStateFun g ξ y) j x =
      Complex.I * ↑(ξ j) * coherentStateFun g ξ y x +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord g j (x - y)) :=
  partialCoordComplex_exp_mul (g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) ξ y x j

private lemma partialCoordComplex_second_coherentStateFun (g : CoherentWindow d)
    (ξ y x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j x =
      -(↑(ξ j) ^ 2) * coherentStateFun g ξ y x +
        2 * Complex.I * ↑(ξ j) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          ↑(partialCoord g j (x - y)) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          ↑(partialCoord (partialCoord g j) j (x - y)) := by
  have hg0 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg2 : ContDiff ℝ (1 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 (partialCoord g j) := contDiff_partialCoord hg2 j
  have hfn : partialCoordComplex (coherentStateFun g ξ y) j =
      (fun w ↦ (Complex.I * ↑(ξ j)) *
        (Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(g (w - y)))) +
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) := by
    ext w
    simp only [Pi.add_apply]
    exact partialCoordComplex_coherentStateFun g ξ y w j
  have hd_base : DifferentiableAt ℝ
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(g (w - y))) x :=
    ((contDiff_exp_mul hg0 ξ y).differentiable one_ne_zero).differentiableAt
  have hd1 : DifferentiableAt ℝ
      (fun w ↦ (Complex.I * ↑(ξ j)) *
        (Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(g (w - y)))) x :=
    hd_base.const_mul _
  have hd2 : DifferentiableAt ℝ
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) x :=
    ((contDiff_exp_mul hg1 ξ y).differentiable one_ne_zero).differentiableAt
  rw [partialCoordComplex, hfn, fderiv_add hd1 hd2, add_apply,
    fderiv_const_mul hd_base, smul_apply, smul_eq_mul]
  change (Complex.I * ↑(ξ j)) *
      partialCoordComplex (coherentStateFun g ξ y) j x +
    partialCoordComplex
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) j x = _
  rw [partialCoordComplex_coherentStateFun, partialCoordComplex_exp_mul hg1]
  simp only [coherentStateFun_apply]
  have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  ring_nf
  rw [hI2]
  ring

/-- `L²` membership of `∂_{x_j}² e_{ξ,y}`. -/
lemma memLp_coordSecondDerivFun (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    MemLp (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hg2 : ContDiff ℝ (1 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg3 : ContDiff ℝ (2 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1_cont : Continuous (partialCoord g j) := (contDiff_partialCoord hg2 j).continuous
  have hg2_cont : Continuous (partialCoord (partialCoord g j) j) :=
    (contDiff_partialCoord (contDiff_partialCoord hg3 j) j).continuous
  have hcont : Continuous
      (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j) := by
    have heq : partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j =
        fun x ↦ -(↑(ξ j) ^ 2) * coherentStateFun g ξ y x +
          2 * Complex.I * ↑(ξ j) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
            ↑(partialCoord g j (x - y)) +
          Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
            ↑(partialCoord (partialCoord g j) j (x - y)) := by
      ext x; exact partialCoordComplex_second_coherentStateFun g ξ y x j
    rw [heq]
    have hcexp : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ ξ).continuous))
    exact (((continuous_const.mul (hcexp.mul (Complex.continuous_ofReal.comp
      (g.continuous.comp (continuous_sub_right y))))).add
      (((continuous_const.mul hcexp).mul (Complex.continuous_ofReal.comp
        (hg1_cont.comp (continuous_sub_right y)))))).add
      (hcexp.mul (Complex.continuous_ofReal.comp
        (hg2_cont.comp (continuous_sub_right y)))))
  have hsupp : HasCompactSupport
      (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j) := by
    obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall 0
    refine (isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport _)
      (Metric.isClosed_closedBall.closure_subset_iff.mpr fun x hx ↦ ?_)
    have hnot_ball : x - y ∉ Metric.closedBall 0 R → False := by
      intro hnb
      have hnot0 : x - y ∉ tsupport g := fun h ↦ hnb (hR h)
      have hg0_ev : g =ᶠ[𝓝 (x - y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot0
      have hz0 : g (x - y) = 0 := hg0_ev.eq_of_nhds
      have hpc1 : partialCoord g j =ᶠ[𝓝 (x - y)] 0 := by
        filter_upwards [hg0_ev.eventuallyEq_nhds] with w hw
        simp [partialCoord, hw.fderiv_eq]
      have hz1 : partialCoord g j (x - y) = 0 := hpc1.eq_of_nhds
      have hfd1 : fderiv ℝ (partialCoord g j) (x - y) = 0 := by rw [hpc1.fderiv_eq]; simp
      have hz2 : partialCoord (partialCoord g j) j (x - y) = 0 := by
        simp [partialCoord, hfd1]
      have hval : partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j x = 0 := by
        rw [partialCoordComplex_second_coherentStateFun, coherentStateFun_apply, hz0, hz1, hz2]
        simp
      exact hx hval
    by_contra hxy
    apply hnot_ball
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxy
  exact hcont.memLp_of_hasCompactSupport hsupp

/-- Second coordinate derivative `∂_{x_j}² e_{ξ,y}` as an element of `Lp ℂ 2 volume`. -/
def coordSecondDerivLp (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_coordSecondDerivFun g ξ y j).toLp
    (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j)

/-- Definitional unfolding of `coordSecondDerivLp`. -/
theorem coordSecondDerivLp_def (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSecondDerivLp g ξ y j =
      (memLp_coordSecondDerivFun g ξ y j).toLp
        (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j) := by
  rfl

private lemma coeFn_coordSecondDerivLp (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (coordSecondDerivLp g ξ y j : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j :=
  (memLp_coordSecondDerivFun g ξ y j).coeFn_toLp

/-- 1D integration by parts along coordinate `j` for compactly supported `C¹` functions. -/
private lemma integral_partialCoord_mul_add_mul_partialCoord_eq_zero
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) (j : Fin d) :
    ∫ z, (partialCoord u j z * v z + u z * partialCoord v j z) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel j.pos).symm⟩
  obtain ⟨R₀, hR₀⟩ := (hu_supp.union hv_supp).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 1]
  have hR₀_lt : R₀ < R := by linarith [le_max_left R₀ 1]
  let slice (w : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (j.insertNth t w)
  have hslice_line (w : Fin m → ℝ) (t : ℝ) :
      slice w t = slice w 0 + t • EuclideanSpace.single j 1 := by
    ext i
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [slice, Fin.insertNth_apply_below hlt, hlt.ne]
    · simp [slice]
    · simp [slice, Fin.insertNth_apply_above hgt, hgt.ne']
  have hslice_deriv (w : Fin m → ℝ) (t : ℝ) :
      HasDerivAt (slice w) (EuclideanSpace.single j 1) t := by
    have heq : slice w = fun s ↦ slice w 0 + s • EuclideanSpace.single j 1 :=
      funext (hslice_line w)
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
      (slice w 0)
  have hslice_out (w : Fin m → ℝ) {t : ℝ} (ht : R ≤ |t|) :
      u (slice w t) = 0 ∧ v (slice w t) = 0 ∧
        partialCoord u j (slice w t) = 0 ∧ partialCoord v j (slice w t) = 0 := by
    have hnorm_gt : R₀ < ‖slice w t‖ := by
      have hcoord : |t| ≤ ‖slice w t‖ := by
        simpa [slice, Real.norm_eq_abs] using PiLp.norm_apply_le (slice w t) j
      linarith
    have hnot_ball : slice w t ∉ Metric.closedBall 0 R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_gt
    have hu0 : u =ᶠ[𝓝 (slice w t)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_ball (hR₀ (Or.inl h))
    have hv0 : v =ᶠ[𝓝 (slice w t)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_ball (hR₀ (Or.inr h))
    refine ⟨hu0.eq_of_nhds, hv0.eq_of_nhds, ?_, ?_⟩
    · have : fderiv ℝ u (slice w t) = 0 := by rw [hu0.fderiv_eq]; simp
      simp [partialCoord, this]
    · have : fderiv ℝ v (slice w t) = 0 := by rw [hv0.fderiv_eq]; simp
      simp [partialCoord, this]
  have hline_int (w : Fin m → ℝ) :
      (∫ t : ℝ, (partialCoord u j (slice w t) * v (slice w t) +
        u (slice w t) * partialCoord v j (slice w t))) = 0 := by
    have hcompl_zero : ∀ t ∉ Set.Ioc (-R) R,
        partialCoord u j (slice w t) * v (slice w t) +
          u (slice w t) * partialCoord v j (slice w t) = 0 := by
      intro t ht
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      have habs : R ≤ |t| := by
        rcases ht with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h2.le)
      obtain ⟨hu0, hv0, hdu0, hdv0⟩ := hslice_out w habs
      simp [hu0, hv0, hdu0, hdv0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hdu : ∀ t ∈ [[(-R), R]],
        HasDerivAt (fun s ↦ u (slice w s)) (partialCoord u j (slice w t)) t := by
      intro t _
      have hu_at : HasFDerivAt u (fderiv ℝ u (slice w t)) (slice w t) :=
        (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      exact hu_at.comp_hasDerivAt t (hslice_deriv w t)
    have hdv : ∀ t ∈ [[(-R), R]],
        HasDerivAt (fun s ↦ v (slice w s)) (partialCoord v j (slice w t)) t := by
      intro t _
      have hv_at : HasFDerivAt v (fderiv ℝ v (slice w t)) (slice w t) :=
        (hv.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      exact hv_at.comp_hasDerivAt t (hslice_deriv w t)
    have hslice_cont : Continuous (slice w) := by
      have heq : slice w = fun s ↦ slice w 0 + s • EuclideanSpace.single j 1 :=
        funext (hslice_line w)
      rw [heq]; fun_prop
    have hdu_int : IntervalIntegrable (fun t ↦ partialCoord u j (slice w t)) volume (-R) R :=
      ((contDiff_partialCoord hu j).continuous.comp hslice_cont).intervalIntegrable _ _
    have hdv_int : IntervalIntegrable (fun t ↦ partialCoord v j (slice w t)) volume (-R) R :=
      ((contDiff_partialCoord hv j).continuous.comp hslice_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_deriv_mul_eq_sub hdu hdv hdu_int hdv_int]
    obtain ⟨huR, hvR, _, _⟩ := hslice_out w (by rw [abs_of_pos hR_pos])
    obtain ⟨humR, hvmR, _, _⟩ := hslice_out w (by rw [abs_neg, abs_of_pos hR_pos])
    simp [huR, hvR, humR, hvmR]
  let eSplit : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (PiLp.homeomorph 2 (fun _ : Fin (m + 1) ↦ ℝ)).toMeasurableEquiv.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)
  have hmp : MeasurePreserving eSplit volume (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    partialCoord u j z * v z + u z * partialCoord v j z
  have hF_int : Integrable F volume := by
    have hF_cont : Continuous F :=
      ((contDiff_partialCoord hu j).continuous.mul hv.continuous).add
        (hu.continuous.mul (contDiff_partialCoord hv j).continuous)
    have hF_supp : HasCompactSupport F :=
      ((hasCompactSupport_partialCoord hu_supp j).mul_right).add
        ((hasCompactSupport_partialCoord hv_supp j).mul_left)
    exact hF_cont.integrable_of_hasCompactSupport hF_supp
  let G : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ F (slice p.2 p.1)
  have hG_comp : ∀ z, G (eSplit z) = F z := by
    intro z
    change F (WithLp.toLp 2 (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℝ) j
      ((Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℝ) j).symm z.ofLp))) = F z
    rw [Equiv.apply_symm_apply, WithLp.toLp_ofLp]
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb eSplit.measurableEmbedding]
    simpa [Function.comp_def, hG_comp] using hF_int
  have hint_eq : (∫ z, F z) = ∫ z, G (eSplit z) := by
    congr 1; ext z; exact (hG_comp z).symm
  change ∫ z, F z = 0
  rw [hint_eq, hmp.integral_comp' G, integral_prod_symm _ hG_int]
  dsimp only [G, F]
  simp [hline_int]

private lemma integral_partialCoord_mul_self_eq_zero (g : CoherentWindow d) (j : Fin d) :
    ∫ z, partialCoord g j z * g z = 0 := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h := integral_partialCoord_mul_add_mul_partialCoord_eq_zero
    hg1 g.compactSupport hg1 g.compactSupport j
  have h2 : (fun z ↦ partialCoord g j z * g z + g z * partialCoord g j z) =
      fun z ↦ 2 * (partialCoord g j z * g z) := by
    ext z; ring
  rw [h2, integral_const_mul] at h
  linarith

private lemma integral_partialCoord_second_mul_self (g : CoherentWindow d) (j : Fin d) :
    ∫ z, partialCoord (partialCoord g j) j z * g z = - ∫ z, (partialCoord g j z) ^ 2 := by
  have hg0 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg2 : ContDiff ℝ (1 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 (partialCoord g j) := contDiff_partialCoord hg2 j
  have h := integral_partialCoord_mul_add_mul_partialCoord_eq_zero
    hg1 (hasCompactSupport_partialCoord g.compactSupport j) hg0 g.compactSupport j
  have hint1 : Integrable (fun z ↦ partialCoord (partialCoord g j) j z * g z) volume :=
    ((contDiff_partialCoord hg1 j).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_partialCoord
        (hasCompactSupport_partialCoord g.compactSupport j) j).mul_right
  have hint2 : Integrable (fun z ↦ partialCoord g j z * partialCoord g j z) volume :=
    (hg1.continuous.mul hg1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_partialCoord g.compactSupport j).mul_right
  rw [integral_add hint1 hint2] at h
  have hsq : (∫ z, partialCoord g j z * partialCoord g j z) = ∫ z, (partialCoord g j z) ^ 2 := by
    simp_rw [sq]
  linarith

private lemma integrable_ofReal_mul_of_hasCompactSupport
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) (hu_supp : HasCompactSupport u) (hv : Continuous v) :
    Integrable (fun z ↦ (↑(u z * v z) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (hu.mul hv)).integrable_of_hasCompactSupport
    (hu_supp.mul_right.comp_left Complex.ofReal_zero)

private lemma algebra_step {E₁ E₂ a b c s : ℂ} (hexp : E₂ * E₁ = 1) :
    (-(s ^ 2) * (E₁ * a) + 2 * Complex.I * s * E₁ * b + E₁ * c) * (E₂ * a) =
      -(s ^ 2 * a ^ 2) + 2 * Complex.I * s * (b * a) + c * a := by
  calc (-(s ^ 2) * (E₁ * a) + 2 * Complex.I * s * E₁ * b + E₁ * c) * (E₂ * a)
      = (E₂ * E₁) * (-(s ^ 2 * a ^ 2) + 2 * Complex.I * s * (b * a) + c * a) := by ring
    _ = -(s ^ 2 * a ^ 2) + 2 * Complex.I * s * (b * a) + c * a := by rw [hexp, one_mul]

private lemma inner_coherentState_coordSecondDeriv_ae (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin d) → ℂ) x,
      (coordSecondDerivLp g ξ y j : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
    fun x ↦ (-(↑((ξ j) ^ 2) * ↑(g (x - y) ^ 2)) +
      2 * Complex.I * ↑(ξ j) * ↑(partialCoord g j (x - y) * g (x - y))) +
      ↑(partialCoord (partialCoord g j) j (x - y) * g (x - y)) := by
  filter_upwards [coeFn_coherentState g ξ y, coeFn_coordSecondDerivLp g ξ y j] with x hx1 hx2
  have hpt := partialCoordComplex_second_coherentStateFun g ξ y x j
  rw [RCLike.inner_apply, hx1, hx2, hpt, coherentStateFun_apply, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  have hexp : Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) *
      Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  push_cast
  exact algebra_step hexp

/-- Covariant symbol of `-∂_{x_j}²` on coherent states `e_{ξ,y}`. -/
theorem inner_coherentState_neg_coordSecondDeriv (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪coherentState g ξ y, -coordSecondDerivLp g ξ y j⟫_ℂ =
      ↑((ξ j) ^ 2 + ∫ z, (partialCoord g j z) ^ 2) := by
  rw [inner_neg_right, L2.inner_def,
    integral_congr_ae (inner_coherentState_coordSecondDeriv_ae g ξ y j)]
  have hint0_base : Integrable (fun z ↦ (↑(g z ^ 2) : ℂ)) volume := by
    simpa only [sq] using
      integrable_ofReal_mul_of_hasCompactSupport g.continuous g.compactSupport g.continuous
  have hint0 : Integrable (fun x ↦ -(↑((ξ j) ^ 2) * (↑(g (x - y) ^ 2) : ℂ))) volume :=
    Integrable.neg ((hint0_base.comp_sub_right y).const_mul (↑((ξ j) ^ 2) : ℂ))
  have hg2 : ContDiff ℝ (1 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 (partialCoord g j) := contDiff_partialCoord hg2 j
  have hint1 : Integrable
      (fun x ↦ 2 * Complex.I * ↑(ξ j) * (↑(partialCoord g j (x - y) * g (x - y)) : ℂ)) volume :=
    ((integrable_ofReal_mul_of_hasCompactSupport hg1.continuous
      (hasCompactSupport_partialCoord g.compactSupport j) g.continuous).comp_sub_right
      y).const_mul _
  have hint2 : Integrable
      (fun x ↦ (↑(partialCoord (partialCoord g j) j (x - y) * g (x - y)) : ℂ)) volume :=
    (integrable_ofReal_mul_of_hasCompactSupport (contDiff_partialCoord hg1 j).continuous
      (hasCompactSupport_partialCoord (hasCompactSupport_partialCoord g.compactSupport j) j)
      g.continuous).comp_sub_right y
  have hi0 : (∫ x, -(↑((ξ j) ^ 2) * (↑(g (x - y) ^ 2) : ℂ))) = -(↑((ξ j) ^ 2) : ℂ) := by
    rw [integral_neg, integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ (↑(g z ^ 2) : ℂ)) y]
    have hof : (∫ x, (↑(g x ^ 2) : ℂ)) = ↑(∫ x, g x ^ 2) :=
      Complex.ofRealCLM.integral_comp_comm g.integrable_sq
    rw [hof, g.l2_norm_sq, Complex.ofReal_one, mul_one]
  have hi1 : (∫ x, 2 * Complex.I * ↑(ξ j) * (↑(partialCoord g j (x - y) * g (x - y)) : ℂ)) = 0 := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ (↑(partialCoord g j z * g z) : ℂ)) y]
    have hint_r : Integrable (fun z ↦ partialCoord g j z * g z) volume :=
      (hg1.continuous.mul g.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_partialCoord g.compactSupport j).mul_right
    have hof : (∫ x, (↑(partialCoord g j x * g x) : ℂ)) = ↑(∫ x, partialCoord g j x * g x) :=
      Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hof, integral_partialCoord_mul_self_eq_zero g j, Complex.ofReal_zero, mul_zero]
  have hi2 : (∫ x, (↑(partialCoord (partialCoord g j) j (x - y) * g (x - y)) : ℂ)) =
      -↑(∫ z, (partialCoord g j z) ^ 2) := by
    rw [integral_sub_right_eq_self (fun z ↦ (↑(partialCoord (partialCoord g j) j z * g z) : ℂ)) y]
    have hint_r : Integrable (fun z ↦ partialCoord (partialCoord g j) j z * g z) volume :=
      ((contDiff_partialCoord hg1 j).continuous.mul g.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_partialCoord
          (hasCompactSupport_partialCoord g.compactSupport j) j).mul_right
    have hof : (∫ x, (↑(partialCoord (partialCoord g j) j x * g x) : ℂ)) =
        ↑(∫ x, partialCoord (partialCoord g j) j x * g x) :=
      Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hof, integral_partialCoord_second_mul_self g j, Complex.ofReal_neg]
  have hint01 : Integrable
      (fun x ↦ -(↑((ξ j) ^ 2) * (↑(g (x - y) ^ 2) : ℂ)) +
        2 * Complex.I * ↑(ξ j) * (↑(partialCoord g j (x - y) * g (x - y)) : ℂ)) volume :=
    hint0.add hint1
  rw [integral_add hint01 hint2, integral_add hint0 hint1, hi0, hi1, hi2]
  push_cast
  ring

/-- Quadratic-form directional derivative norm identity for coherent states:
`∫ ‖∂_{x_j} e_{ξ,y}(x)‖² dx = ξ_j² + ∫ (∂_{z_j} g(z))² dz`. -/
theorem integral_norm_partialCoordComplex_coherentStateFun_sq (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∫ x, ‖partialCoordComplex (coherentStateFun g ξ y) j x‖ ^ 2 =
      (ξ j) ^ 2 + ∫ z, (partialCoord g j z) ^ 2 := by
  have heq : (fun x ↦ ‖partialCoordComplex (coherentStateFun g ξ y) j x‖ ^ 2) =
      fun x ↦ (ξ j) ^ 2 * g (x - y) ^ 2 + (partialCoord g j (x - y)) ^ 2 := by
    ext x
    rw [partialCoordComplex_coherentStateFun, coherentStateFun_apply]
    have hfac : Complex.I * ↑(ξ j) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y))) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord g j (x - y)) =
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          (↑(partialCoord g j (x - y)) + ↑(ξ j * g (x - y)) * Complex.I) := by
      push_cast; ring
    rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  rw [heq]
  have hint1 : Integrable (fun x ↦ (ξ j) ^ 2 * g (x - y) ^ 2) volume :=
    (g.integrable_sq.comp_sub_right y).const_mul _
  have hg2 : ContDiff ℝ (1 + 1) g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 (partialCoord g j) := contDiff_partialCoord hg2 j
  have hsupp_sq : HasCompactSupport (fun z ↦ (partialCoord g j z) ^ 2) :=
    (hasCompactSupport_partialCoord g.compactSupport j).comp_left
      (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hint2_base : Integrable (fun z ↦ (partialCoord g j z) ^ 2) volume :=
    (hg1.continuous.pow 2).integrable_of_hasCompactSupport hsupp_sq
  have hint2 : Integrable (fun x ↦ (partialCoord g j (x - y)) ^ 2) volume :=
    hint2_base.comp_sub_right y
  rw [integral_add hint1 hint2, integral_const_mul,
    integral_sub_right_eq_self (fun z ↦ g z ^ 2) y,
    integral_sub_right_eq_self (fun z ↦ (partialCoord g j z) ^ 2) y,
    g.l2_norm_sq, mul_one]

/-- Euclidean Laplacian `Δ e_{ξ,y} = ∑_j ∂_{x_j}² e_{ξ,y}` in `Lp ℂ 2 volume`. -/
def laplacianCoherentLp (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑ j : Fin d, coordSecondDerivLp g ξ y j

/-- Definitional unfolding of `laplacianCoherentLp`. -/
theorem laplacianCoherentLp_def (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    laplacianCoherentLp g ξ y = ∑ j : Fin d, coordSecondDerivLp g ξ y j := by
  rfl

/-- Covariant symbol of `-Δ` on coherent states `e_{ξ,y}`. -/
theorem inner_coherentState_neg_laplacian (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) :
    ⟪coherentState g ξ y, -laplacianCoherentLp g ξ y⟫_ℂ =
      ↑(‖ξ‖ ^ 2 + ∑ j : Fin d, ∫ z, (partialCoord g j z) ^ 2) := by
  rw [laplacianCoherentLp, ← Finset.sum_neg_distrib, inner_sum]
  simp_rw [inner_coherentState_neg_coordSecondDeriv]
  rw [← Complex.ofReal_sum, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]

end CovariantSymbols

/-! ### Section 2.3: Eroded Domains and Overfilling on `Ω_ε` (Proposition 2.8) -/

section ErodedDomains

variable {d : ℕ}

/-- Eroded domain `Ω_ε = {x ∈ Ω | closedBall x ε ⊆ Ω}`. -/
@[expose] def erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Ω | Metric.closedBall x ε ⊆ Ω}

/-- Definitional unfolding of `erodedDomain`. -/
theorem erodedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    erodedDomain Ω ε = {x ∈ Ω | Metric.closedBall x ε ⊆ Ω} :=
  rfl

/-- Membership characterization of `erodedDomain Ω ε`. -/
theorem erodedDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ erodedDomain Ω ε ↔ x ∈ Ω ∧ Metric.closedBall x ε ⊆ Ω :=
  Iff.rfl

/-- If `Ω` is open, then `Ω_ε` is open for every `ε : ℝ`. -/
theorem isOpen_erodedDomain {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (ε : ℝ) :
    IsOpen (erodedDomain Ω ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxΩ, hxB⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + p.2) := continuous_add
  have hsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Metric.closedBall 0 ε ⊆
      (fun p ↦ p.1 + p.2) ⁻¹' Ω := by
    rintro ⟨y, w⟩ ⟨rfl, hw⟩
    apply hxB
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  obtain ⟨U, _, hU_open, _, hxU, hBV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall 0 ε) (hΩ.preimage hcont) hsub
  refine Filter.mem_of_superset (IsOpen.mem_nhds (hU_open.inter hΩ) ⟨hxU (mem_singleton x), hxΩ⟩) ?_
  rintro y ⟨hyU, hyΩ⟩
  refine ⟨hyΩ, fun z hz ↦ ?_⟩
  have hw : z - y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hmem := hUV (Set.mk_mem_prod hyU (hBV hw))
  simpa [add_sub_cancel] using hmem

/-- Characterization `Ω_ε = {x ∈ Ω | ε < infDist x (frontier Ω)}` for open `Ω ≠ Set.univ`. -/
theorem erodedDomain_eq_infDist_frontier {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hne : Ω ≠ Set.univ) (ε : ℝ) :
    erodedDomain Ω ε = {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · ext x; simp [erodedDomain]
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_closure_inter_closure,
      hΩ.isClosed_compl.closure_eq] at hemp
    have hcl : IsClosed Ω := by
      rw [← closure_subset_iff_isClosed]
      intro x hx
      by_contra hxΩ
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxΩ⟩
    rcases isClopen_iff.mp ⟨hcl, hΩ⟩ with h1 | h2
    · exact hΩ_ne.ne_empty h1
    · exact hne h2
  ext x
  simp only [erodedDomain, mem_ofPred_eq]
  refine and_congr_right fun hxΩ ↦ ⟨fun hxB ↦ ?_, fun hlt y hy ↦ ?_⟩
  · obtain ⟨p, hp, hdist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
    have hp_not : p ∉ Ω := by
      rw [frontier_eq_closure_inter_closure, hΩ.isClosed_compl.closure_eq] at hp
      exact hp.2
    have hp_notB : p ∉ Metric.closedBall x ε := fun h ↦ hp_not (hxB h)
    rw [Metric.mem_closedBall, dist_comm, not_le] at hp_notB
    rwa [hdist]
  · by_contra hyΩ
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous γ := by fun_prop
    let S : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' Ωᶜ
    have hS_comp : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hΩ.isClosed_compl.preimage hγ_cont))
        inter_subset_left
    have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hyΩ⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_comp.exists_isMinOn ⟨1, h1S⟩ continuous_id.continuousOn
    have ht₀_pos : 0 < t₀ := by
      rcases lt_or_eq_of_le ht₀_mem.1.1 with hlt0 | heq0
      · exact hlt0
      · exfalso
        have h0 : γ 0 ∈ Ωᶜ := by simpa [heq0] using ht₀_mem.2
        simp [γ, hxΩ] at h0
    have hfr : γ t₀ ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      refine ⟨?_, ht₀_mem.2⟩
      rw [mem_closure_iff_seq_limit]
      let u : ℕ → ℝ := fun n ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))
      refine ⟨fun n ↦ γ (u n), fun n ↦ ?_, ?_⟩
      · by_contra hnot
        have hu_mem : u n ∈ S := by
          refine ⟨⟨?_, ?_⟩, hnot⟩
          · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one this]; linarith
            exact mul_nonneg ht₀_mem.1.1 (sub_nonneg.mpr this)
          · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
            nlinarith [ht₀_mem.1.2]
        have hle : t₀ ≤ u n := ht₀_min hu_mem
        have hlt_u : u n < t₀ := by
          have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        linarith
      · have hu_lim : Tendsto u atTop (𝓝 t₀) := by
          have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hcomp := hbase.comp (tendsto_add_atTop_nat 1)
            convert hcomp using 2 with n
            simp only [Function.comp_apply]
            congr 1
            push_cast
            ring
          have h1 : Tendsto (fun n : ℕ ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))) atTop
              (𝓝 (t₀ * (1 - 0))) :=
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t₀) atTop (𝓝 t₀)).mul
              ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub h0)
          simpa [u] using h1
        exact hγ_cont.continuousAt.tendsto.comp hu_lim
    have hdist_le : Metric.infDist x (frontier Ω) ≤ ε := by
      calc Metric.infDist x (frontier Ω)
          ≤ dist x (γ t₀) := Metric.infDist_le_dist_of_mem hfr
        _ = ‖t₀ • (x - y)‖ := by
            rw [dist_eq_norm]; congr 1; simp only [γ]; module
        _ = t₀ * dist x y := by
            rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le, dist_eq_norm]
        _ ≤ 1 * ε := by
            have hy_dist : dist x y ≤ ε := by simpa [Metric.mem_closedBall, dist_comm] using hy
            exact mul_le_mul ht₀_mem.1.2 hy_dist dist_nonneg zero_le_one
        _ = ε := one_mul ε
    linarith

/-- Iterated erosion identity `(Ω_ε)_ε = Ω_{2ε}` for `0 ≤ ε`. -/
theorem erodedDomain_erodedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 ≤ ε) :
    erodedDomain (erodedDomain Ω ε) ε = erodedDomain Ω (2 * ε) := by
  ext y
  simp only [erodedDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hyΩ, _⟩, hyB⟩
    refine ⟨hyΩ, fun z hz ↦ ?_⟩
    let m : EuclideanSpace ℝ (Fin d) := y + (1 / 2 : ℝ) • (z - y)
    have hm_dist : dist m y ≤ ε := by
      rw [dist_eq_norm, show m - y = (1 / 2 : ℝ) • (z - y) by simp [m], norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      have hz_dist : ‖z - y‖ ≤ 2 * ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith
    have hm_in : m ∈ {x ∈ Ω | Metric.closedBall x ε ⊆ Ω} := hyB hm_dist
    have hz_dist_m : dist z m ≤ ε := by
      rw [dist_eq_norm, show z - m = (1 / 2 : ℝ) • (z - y) by simp only [m]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hz_dist : ‖z - y‖ ≤ 2 * ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith
    exact hm_in.2 hz_dist_m
  · rintro ⟨hyΩ, hy2B⟩
    refine ⟨⟨hyΩ, fun z hz ↦ hy2B (Metric.closedBall_subset_closedBall (by linarith) hz)⟩,
      fun w hw ↦ ?_⟩
    refine ⟨hy2B (Metric.closedBall_subset_closedBall (by linarith) hw), fun z hz ↦ hy2B ?_⟩
    rw [Metric.mem_closedBall] at hw hz ⊢
    linarith [dist_triangle z w y]

/-- For `y ∈ Ω_{2ε}` and `tsupport g ⊆ ball 0 1`, `e^ε_{ξ,y}` is supported inside `Ω_ε`. -/
theorem tsupport_coherentStateFun_dilate_subset_erodedDomain
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : CoherentWindow d} (hg : g.IsUnitBallSupported)
    {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ erodedDomain Ω (2 * ε)) :
    tsupport (coherentStateFun (g.dilate hε) ξ y) ⊆ erodedDomain Ω ε := by
  rw [← erodedDomain_erodedDomain Ω hε.le] at hy
  intro x hx
  have hxy : x - y ∈ tsupport (g.dilate hε) := by
    by_contra hnot
    have hzero : g.dilate hε =ᶠ[𝓝 (x - y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hpre : (fun w ↦ w - y) ⁻¹' {z | (g.dilate hε) z = 0} ∈ 𝓝 x :=
      (continuous_sub_right y).continuousAt.preimage_mem_nhds hzero
    have hcs0 : coherentStateFun (g.dilate hε) ξ y =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset hpre fun w hw ↦ by
        simp [coherentStateFun_apply, show (g.dilate hε) (w - y) = 0 from hw]
    exact notMem_tsupport_iff_eventuallyEq.mpr hcs0 hx
  have hx_ball : x ∈ Metric.closedBall y ε := by
    have hlt := g.tsupport_dilate_subset_ball hg hε hxy
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_zero_right] at hlt
    exact hlt.le
  exact hy.2 hx_ball

/-- Coherent state `e^ε_{ξ,y}` restricted to `Lp ℂ 2 (volume.restrict Ω_ε)`. -/
@[expose] def coherentStateEroded (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : CoherentWindow d)
    {ε : ℝ} (hε : 0 < ε) (ξ y : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume.restrict (erodedDomain Ω ε)) :=
  ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (erodedDomain Ω ε)).toLp
    (coherentStateFun (g.dilate hε) ξ y)

/-- Definitional unfolding of `coherentStateEroded`. -/
theorem coherentStateEroded_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : CoherentWindow d)
    {ε : ℝ} (hε : 0 < ε) (ξ y : EuclideanSpace ℝ (Fin d)) :
    coherentStateEroded Ω g hε ξ y =
      ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (erodedDomain Ω ε)).toLp
        (coherentStateFun (g.dilate hε) ξ y) :=
  rfl

private lemma coeFn_coherentStateEroded (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : CoherentWindow d)
    {ε : ℝ} (hε : 0 < ε) (ξ y : EuclideanSpace ℝ (Fin d)) :
    (coherentStateEroded Ω g hε ξ y : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
      volume.restrict (erodedDomain Ω ε)]
      coherentStateFun (g.dilate hε) ξ y :=
  ((memLp_coherentStateFun (g.dilate hε) ξ y).restrict (erodedDomain Ω ε)).coeFn_toLp

/-- Overfilling on eroded domains: for any open set `Ω ⊆ ℝᵈ`, `tsupport g ⊆ ball 0 1`, and
`ε > 0`, the restricted dilated coherent states `e^ε_{ξ,y}` form an overfilling family in
`Lp ℂ 2 (volume.restrict Ω_ε)` with respect to `(2π)⁻ᵈ dξ ⊗ dy|_{Ω}` (generalizing
`Proposition 2.8` by removing the finite-volume hypothesis). -/
theorem isOverfilling_coherentState_eroded {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω)
    {g : CoherentWindow d} (hg : g.IsUnitBallSupported) {ε : ℝ} (hε : 0 < ε) :
    IsOverfilling ℂ ((freqMeasure d).prod (volume.restrict Ω))
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        coherentStateEroded Ω g hε p.1 p.2) := by
  have : SFinite (freqMeasure d) := by rw [freqMeasure_def]; infer_instance
  let Ωε := erodedDomain Ω ε
  have hΩε_open : IsOpen Ωε := isOpen_erodedDomain hΩ_open ε
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      coherentStateEroded Ω g hε p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    intro p₀
    change Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        coherentStateEroded Ω g hε p.1 p.2) (𝓝 p₀) (𝓝 (coherentStateEroded Ω g hε p₀.1 p₀.2))
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hcont₀ : Tendsto (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        coherentState (g.dilate hε) p.1 p.2) (𝓝 p₀) (𝓝 (coherentState (g.dilate hε) p₀.1 p₀.2)) :=
      (continuous_coherentState (g.dilate hε)).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp hcont₀ δ hδ] with p hp
    refine lt_of_le_of_lt ?_ hp
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    let F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      coherentState (g.dilate hε) p.1 p.2 - coherentState (g.dilate hε) p₀.1 p₀.2
    have hae_vol : (F : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ coherentStateFun (g.dilate hε) p.1 p.2 x -
          coherentStateFun (g.dilate hε) p₀.1 p₀.2 x := by
      filter_upwards [Lp.coeFn_sub (coherentState (g.dilate hε) p.1 p.2)
        (coherentState (g.dilate hε) p₀.1 p₀.2),
        coeFn_coherentState (g.dilate hε) p.1 p.2,
        coeFn_coherentState (g.dilate hε) p₀.1 p₀.2] with x hsub hx1 hx2
      rw [hsub, Pi.sub_apply, hx1, hx2]
    have hae_sub : (fun x ↦ ((coherentStateEroded Ω g hε p.1 p.2 -
          coherentStateEroded Ω g hε p₀.1 p₀.2 :
          Lp ℂ 2 (volume.restrict Ωε)) : EuclideanSpace ℝ (Fin d) → ℂ) x) =ᵐ[
          volume.restrict Ωε] (F : EuclideanSpace ℝ (Fin d) → ℂ) := by
      filter_upwards [Lp.coeFn_sub (coherentStateEroded Ω g hε p.1 p.2)
        (coherentStateEroded Ω g hε p₀.1 p₀.2),
        coeFn_coherentStateEroded Ω g hε p.1 p.2,
        coeFn_coherentStateEroded Ω g hε p₀.1 p₀.2,
        ae_restrict_of_ae hae_vol] with x hsub hx1 hx2 hvol
      rw [hsub, Pi.sub_apply, hx1, hx2, ← hvol]
    exact (eLpNorm_congr_ae hae_sub).trans_le
      (eLpNorm_restrict_le (F : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume Ωε)
  rw [isOverfilling_iff_norm_sq_eq]
  refine ⟨hcont.stronglyMeasurable, fun f ↦ ?_⟩
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := Ωε.indicator (f : EuclideanSpace ℝ (Fin d) → ℂ)
  have hf₀_mem₂ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hΩε_open.measurableSet.nullMeasurableSet).2 (Lp.memLp f)
  let F₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hf₀_mem₂.toLp f₀
  have hF₀_norm : ‖F₀‖ ^ 2 = ‖f‖ ^ 2 := by
    have hnorm : ‖F₀‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict hΩε_open.measurableSet.nullMeasurableSet]
    rw [hnorm]
  have hinner_eq (ξ y : EuclideanSpace ℝ (Fin d)) :
      ⟪coherentStateEroded Ω g hε ξ y, f⟫_ℂ = ⟪coherentState (g.dilate hε) ξ y, F₀⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hae_res : (fun x ↦ ⟪(coherentStateEroded Ω g hε ξ y :
          EuclideanSpace ℝ (Fin d) → ℂ) x, (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[
          volume.restrict Ωε]
        fun x ↦ ⟪coherentStateFun (g.dilate hε) ξ y x,
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ := by
      filter_upwards [coeFn_coherentStateEroded Ω g hε ξ y] with x hx
      rw [hx]
    have hae_vol : (fun x ↦ ⟪(coherentState (g.dilate hε) ξ y :
          EuclideanSpace ℝ (Fin d) → ℂ) x, (F₀ : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
        Ωε.indicator fun x ↦ ⟪coherentStateFun (g.dilate hε) ξ y x,
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ := by
      filter_upwards [coeFn_coherentState (g.dilate hε) ξ y, hf₀_mem₂.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hx : x ∈ Ωε <;> simp [f₀, hx]
    rw [integral_congr_ae hae_res, integral_congr_ae hae_vol,
      integral_indicator hΩε_open.measurableSet]
  have hvanish : ∀ (ξ y : EuclideanSpace ℝ (Fin d)), y ∉ Ω →
      ⟪coherentStateEroded Ω g hε ξ y, f⟫_ℂ = 0 := by
    intro ξ y hyΩ
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_coherentStateEroded Ω g hε ξ y,
      ae_restrict_mem hΩε_open.measurableSet] with x hx hxΩε
    rw [hx, coherentStateFun_apply]
    have hnot_ball : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε := by
      intro hmem
      have hdist : y ∈ Metric.closedBall x ε := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        rw [Metric.mem_ball, dist_zero_right] at hmem
        exact hmem.le
      exact hyΩ (hxΩε.2 hdist)
    have hg0 : (g.dilate hε) (x - y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot_ball (g.tsupport_dilate_subset_ball hg hε h)
    simp [hg0]
  have hmeas_prod : (freqMeasure d).prod (volume.restrict Ω) =
      (liouvilleMeasure d).restrict (Set.univ ×ˢ Ω) := by
    have h1 : freqMeasure d = (freqMeasure d).restrict Set.univ := Measure.restrict_univ.symm
    rw [liouvilleMeasure_eq_prod, h1, Measure.prod_restrict, ← h1]
  rw [hmeas_prod, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
  · simp_rw [hinner_eq]
    rw [← (isOverfilling_coherentState (g.dilate hε)).norm_sq_eq_integral F₀, hF₀_norm]
  · have hyΩ : p.2 ∉ Ω := fun hy ↦ hp ⟨Set.mem_univ _, hy⟩
    rw [hvanish p.1 p.2 hyΩ, norm_zero, sq, mul_zero]

end ErodedDomains

end Papers.arxiv_2406_16657
