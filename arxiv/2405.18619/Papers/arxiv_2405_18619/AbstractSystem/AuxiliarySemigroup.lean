module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.DampedSecondOrder

/-!
# Auxiliary Viscous Semigroup and Exponential Stability for the Abstract System

Formalizes the auxiliary viscous system `\eqref{606}` (`u'' + A u + u' = 0`, Proposition 3.1,
energy identity `\eqref{607}`–`\eqref{608}`, and Section 4.2 exponential decay
`‖e^{t \mathcal{A}_0}‖ ≤ C e^{-δt}`) of `arXiv:2405.18619v1` at the abstract Hilbert-space level
`WithLp 2 (V × H)` by specializing `TauCeti.Semigroups.dampedWaveSemigroup` with
`B = ContinuousLinearMap.id ℂ H`.

## Main declarations

- `Papers.arxiv_2405_18619.auxiliary_hB_acc`: accretivity of the identity damping operator.
- `Papers.arxiv_2405_18619.auxiliaryWaveGenerator`,
  `Papers.arxiv_2405_18619.auxiliaryWaveSemigroup`: abstract auxiliary generator `𝒜₀` and
  contraction semigroup on `WithLp 2 (V × H)`.
- `Papers.arxiv_2405_18619.hasDerivAt_half_norm_sq_auxiliaryWaveSemigroup`,
  `Papers.arxiv_2405_18619.antitoneOn_half_norm_sq_auxiliaryWaveSemigroup`: exact auxiliary
  energy dissipation identity `\eqref{608}` and monotonicity.
- `Papers.arxiv_2405_18619.isUniformlyExponentiallyStable_auxiliaryWaveSemigroup`: uniform
  exponential stability `‖e^{t \mathcal{A}_0}‖ ≤ C e^{-δt}` under Poincaré coercivity.
-/

@[expose] public section

noncomputable section

open Complex Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-- Accretivity of the identity damping operator `ContinuousLinearMap.id ℂ H`. -/
lemma auxiliary_hB_acc (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : 0 ≤ (⟪v, ContinuousLinearMap.id ℂ H v⟫_ℂ).re := by
  simpa using (@inner_self_nonneg ℂ H _ _ _ v)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Auxiliary viscous generator `𝒜₀` on `WithLp 2 (V × H)` corresponding to `u'' + A u + u' = 0`
(`B = id`), modeling the abstract form of `\eqref{304bis}`. -/
def auxiliaryWaveGenerator {j : V →L[ℂ] H} (hj : Function.Injective j) (L : V →ₗ.[ℂ] H) :
    WithLp 2 (V × H) →ₗ.[ℂ] WithLp 2 (V × H) :=
  dampedWaveGenerator hj L (ContinuousLinearMap.id ℂ H)

/-- Auxiliary viscous contraction semigroup `(e^{t 𝒜₀})_{t ≥ 0}` on `WithLp 2 (V × H)`
(abstract form of Proposition 3.1). -/
def auxiliaryWaveSemigroup {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ContractionSemigroup (WithLp 2 (V × H)) :=
  dampedWaveSemigroup hj hL_symm hL_surj (B := ContinuousLinearMap.id ℂ H)
    (auxiliary_hB_acc H) hdenseL hdensej

/-- Exact auxiliary energy dissipation identity `\eqref{608}`:
`d/dt ((1/2) ‖S₀(t) U₀‖²) = -‖vel(S₀(t) U₀)‖²`. -/
theorem hasDerivAt_half_norm_sq_auxiliaryWaveSemigroup {j : V →L[ℂ] H}
    (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
    (U₀ : (auxiliaryWaveGenerator hj L).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖(auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator s (U₀ : WithLp 2 (V × H))‖ ^ 2)
      (-‖(WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2‖ ^ 2)
      t := by
  have h := hasDerivAt_half_norm_sq_dampedWaveSemigroup hj hL_symm hL_surj
    (B := ContinuousLinearMap.id ℂ H) (auxiliary_hB_acc H) hdenseL hdensej U₀ ht
  refine h.congr_deriv ?_
  have hnorm : (⟪(WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
      hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2,
      ContinuousLinearMap.id ℂ H (WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
        hdensej).toStronglyContinuousSemigroup.realOperator t
          (U₀ : WithLp 2 (V × H)))).2⟫_ℂ).re =
      ‖(WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
        hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2‖ ^ 2 := by
    simpa [ContinuousLinearMap.id_apply] using inner_self_eq_norm_sq (𝕜 := ℂ)
      (WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
        hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2
  change -(⟪(WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
      hdensej).toStronglyContinuousSemigroup.realOperator t (U₀ : WithLp 2 (V × H)))).2,
      ContinuousLinearMap.id ℂ H (WithLp.ofLp ((auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
        hdensej).toStronglyContinuousSemigroup.realOperator t
          (U₀ : WithLp 2 (V × H)))).2⟫_ℂ).re = _
  rw [hnorm]

/-- Monotonicity of the auxiliary energy `E₀(t) = (1/2) ‖S₀(t) U₀‖²` on `[0, ∞)`. -/
theorem antitoneOn_half_norm_sq_auxiliaryWaveSemigroup {j : V →L[ℂ] H}
    (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
    (U₀ : WithLp 2 (V × H)) :
    AntitoneOn
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ‖(auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t U₀‖ ^ 2)
      (Ici 0) := by
  intro s hs t ht hst
  set Csg := auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL hdensej
  have hsplit : Csg.toStronglyContinuousSemigroup.realOperator t U₀ =
      Csg.toStronglyContinuousSemigroup.realOperator (t - s)
        (Csg.toStronglyContinuousSemigroup.realOperator s U₀) := by
    rw [← ContinuousLinearMap.comp_apply,
      ← Csg.toStronglyContinuousSemigroup.realOperator_add _ _ (sub_nonneg.mpr hst) hs,
      sub_add_cancel]
  have hle : ‖Csg.toStronglyContinuousSemigroup.realOperator t U₀‖ ≤
      ‖Csg.toStronglyContinuousSemigroup.realOperator s U₀‖ := by
    rw [hsplit]
    exact ((Csg.toStronglyContinuousSemigroup.realOperator (t - s)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Csg.contracting_real (t - s)))
  linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]

/-- **Section 4.2 exponential stability of the auxiliary semigroup**: under Poincaré coercivity
`c₀ * ‖j u‖ ≤ ‖u‖_V`, `auxiliaryWaveSemigroup` is uniformly exponentially stable, i.e., there
exist `C > 0` and `δ > 0` such that `‖S₀(t)‖ ≤ C e^{-δ t}` for all `t ≥ 0`. -/
theorem isUniformlyExponentiallyStable_auxiliaryWaveSemigroup {j : V →L[ℂ] H}
    (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (auxiliaryWaveSemigroup hj hL_symm hL_surj hdenseL
      hdensej).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  have hB_dom : ∀ v : H,
      ‖ContinuousLinearMap.id ℂ H v‖ ^ 2 ≤ 1 * (⟪v, ContinuousLinearMap.id ℂ H v⟫_ℂ).re :=
    fun v ↦ by
      have h1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
      rw [ContinuousLinearMap.id_apply, h1, one_mul]
  rw [auxiliaryWaveSemigroup,
    dampedWaveSemigroup_isUniformlyExponentiallyStable_iff hj hL_symm hL_surj
      (auxiliary_hB_acc H) (M_B := 1) zero_le_one hB_dom hc₀ hcoerc hdenseL hdensej]
  set K : ℝ := 1 / c₀ ^ 2 + 2
  have hK_pos : 0 < K := by positivity
  refine ⟨1 / Real.sqrt K, by positivity, fun ω u ↦ ?_⟩
  set F : H := L u - ((ω ^ 2 : ℝ) : ℂ) • j (u : V)
  have hinner : (⟪(u : V), (u : V)⟫_ℂ).re =
      (⟪j (u : V), F⟫_ℂ).re + ω ^ 2 * ‖j (u : V)‖ ^ 2 := by
    rw [← hL_symm u (u : V)]
    have hL_eq : L u = F + ((ω ^ 2 : ℝ) : ℂ) • j (u : V) := by dsimp [F]; abel
    rw [hL_eq, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
    have hj_sq : (⟪j (u : V), j (u : V)⟫_ℂ).re = ‖j (u : V)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (j (u : V))
    rw [hj_sq]
  have hu_sq : ‖(u : V)‖ ^ 2 ≤ ‖j (u : V)‖ * ‖F‖ + (|ω| * ‖j (u : V)‖) ^ 2 := by
    have h0 : (⟪(u : V), (u : V)⟫_ℂ).re = ‖(u : V)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (u : V)
    have hcs : (⟪j (u : V), F⟫_ℂ).re ≤ ‖j (u : V)‖ * ‖F‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq : ω ^ 2 * ‖j (u : V)‖ ^ 2 = (|ω| * ‖j (u : V)‖) ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith [h0, hinner, hcs, hsq]
  have hj_le : ‖j (u : V)‖ ≤ c₀⁻¹ * ‖(u : V)‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]; exact hcoerc (u : V)
  have hprod : ‖j (u : V)‖ * ‖F‖ ≤ (1 / 2 : ℝ) * ‖(u : V)‖ ^ 2 + (1 / (2 * c₀ ^ 2)) * ‖F‖ ^ 2 := by
    have h1 : ‖j (u : V)‖ * ‖F‖ ≤ ‖(u : V)‖ * (c₀⁻¹ * ‖F‖) := by
      calc ‖j (u : V)‖ * ‖F‖ ≤ (c₀⁻¹ * ‖(u : V)‖) * ‖F‖ :=
            mul_le_mul_of_nonneg_right hj_le (norm_nonneg _)
        _ = ‖(u : V)‖ * (c₀⁻¹ * ‖F‖) := by ring
    have h2 : ‖(u : V)‖ * (c₀⁻¹ * ‖F‖) ≤
        (1 / 2 : ℝ) * ‖(u : V)‖ ^ 2 + (1 / 2 : ℝ) * (c₀⁻¹ * ‖F‖) ^ 2 := by
      nlinarith [sq_nonneg (‖(u : V)‖ - c₀⁻¹ * ‖F‖)]
    refine h1.trans (h2.trans_eq ?_)
    ring
  have hmain_sq : ‖(u : V)‖ ^ 2 ≤ K * (‖F‖ + |ω| * ‖j (u : V)‖) ^ 2 := by
    have hcomb : (1 / 2 : ℝ) * ‖(u : V)‖ ^ 2 ≤
        (1 / (2 * c₀ ^ 2)) * ‖F‖ ^ 2 + (|ω| * ‖j (u : V)‖) ^ 2 := by linarith
    have h2 : ‖(u : V)‖ ^ 2 ≤ (1 / c₀ ^ 2) * ‖F‖ ^ 2 + 2 * (|ω| * ‖j (u : V)‖) ^ 2 := by
      calc ‖(u : V)‖ ^ 2 = 2 * ((1 / 2 : ℝ) * ‖(u : V)‖ ^ 2) := by ring
        _ ≤ 2 * ((1 / (2 * c₀ ^ 2)) * ‖F‖ ^ 2 + (|ω| * ‖j (u : V)‖) ^ 2) := by linarith
        _ = (1 / c₀ ^ 2) * ‖F‖ ^ 2 + 2 * (|ω| * ‖j (u : V)‖) ^ 2 := by ring
    have hc_le : 1 / c₀ ^ 2 ≤ K := by dsimp [K]; linarith
    have h2_le : 2 ≤ K := by dsimp [K]; linarith [show (0 : ℝ) ≤ 1 / c₀ ^ 2 by positivity]
    have hcross : 0 ≤ K * (‖F‖ * (|ω| * ‖j (u : V)‖)) := by positivity
    nlinarith [sq_nonneg ‖F‖, sq_nonneg (|ω| * ‖j (u : V)‖)]
  have hsqrt : ‖(u : V)‖ ≤ Real.sqrt K * (‖F‖ + |ω| * ‖j (u : V)‖) := by
    have hsq_eq : (Real.sqrt K * (‖F‖ + |ω| * ‖j (u : V)‖)) ^ 2 =
        K * (‖F‖ + |ω| * ‖j (u : V)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_pos.le]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hmain_sq.trans_eq hsq_eq.symm)
  have hj_id : Real.sqrt (⟪j (u : V), ContinuousLinearMap.id ℂ H (j (u : V))⟫_ℂ).re =
      ‖j (u : V)‖ := by
    have h1 : (⟪j (u : V), j (u : V)⟫_ℂ).re = ‖j (u : V)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (j (u : V))
    rw [ContinuousLinearMap.id_apply, h1, Real.sqrt_sq (norm_nonneg _)]
  rw [hj_id, one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hK_pos)]
  exact hsqrt

end Papers.arxiv_2405_18619

end
