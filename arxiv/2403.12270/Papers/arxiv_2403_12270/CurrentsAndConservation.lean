module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv-2403.12270/README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.EhlersDivergence

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Relativistic Currents, Entropy Production & Energy-Momentum Balance Laws

Section 3.3 (`\label{mean_particle}`, `\label{J_conserved}`, Theorems 11–13, and Corollary 14) of
`arXiv:2403.12270v1` on `(U^m_x M, σ^m_x)` with genuine Levi-Civita divergences and zero unproved
transport or integration-by-parts binders (`DeSitterBalanceLaws.lean` and
`README.md#formalization-notes` cover
Cauchy flux conservation and the `1/m²` mass-scaling erratum in Theorem 13).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. `(0, 2)`-Tensor Ehlers Transport Divergence Identity -/

section TensorEhlers

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mdifferentiableAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    MDiffAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)))
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Genuine `(0, 2)`-Tensor Ehlers Transport Divergence Identity**:
Let `B` be a field of continuous bilinear forms on a boundaryless time-oriented Lorentzian manifold
`(M, g, τ_or)` given near `x₀` by the fiber second moment
`B_y(u₁, u₂) = m⁻¹ ∫_{U^m_y M} g_y(u₁, v) g_y(u₂, v) Φ(y, v) dσ^m_y(v)`.
Under local `C¹` regularity and exponential decay of `fderiv (chartTrivializedScalar x₀ Φ)` along
`MassShellFiber`, `B` pairs smooth vector fields to differentiable functions at `x₀` and its
intrinsic Levi-Civita divergence `g.divBilin g.leviCivitaConnection B` satisfies
`(div_g B)_{x₀}(z₀) = m⁻¹ ∫_{U^m_{x₀} M} (𝓛_{L_m} Φ)(x₀, v) g_{x₀}(z₀, v) dσ^m_{x₀}(v)`. -/
theorem divBilin_fiberSecondMomentTensor [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m) {x₀ : M}
    {Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB_eval : ∀ᶠ y in 𝓝 x₀, ∀ u₁ u₂ : TangentSpace I y,
      B y u₁ u₂ =
        m⁻¹ * ∫ v : MassShellFiber τ_or m y,
          g y u₁ v.1 * g y u₂ v.1 * Φ ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y))
    (hΦ_int2 : ∀ u₁ u₂ : TangentSpace I x₀,
      Integrable (fun v : MassShellFiber τ_or m x₀ ↦ g x₀ u₁ v.1 * g x₀ u₂ v.1 * Φ ⟨x₀, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x₀))
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ Φ)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1))) :
    (∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x₀ → MDiffAt (T% τ) x₀ →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x₀) ∧
    ∀ z₀_vec : TangentSpace I x₀,
      g.divBilin g.leviCivitaConnection B x₀ z₀_vec =
        m⁻¹ * ∫ v : MassShellFiber τ_or m x₀,
          massShellGeodesicSprayDeriv g Φ ⟨x₀, v.1⟩ * g x₀ z₀_vec v.1
          ∂(massShellHyperbolicMeasure hg τ_or hm x₀) := by
  obtain ⟨U, E_vec, b_loc, hU_open, hx₀_U, hU_sub, hE_smooth, hb_single, hb_ortho, hE_par⟩ :=
    exists_local_parallel_orthochronousFrame hg τ_or x₀
  let V : (Fin n → ℝ) → (y : M) → TangentSpace I y :=
    fun w y ↦ ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • E_vec L y
  have hV_eq_b : ∀ (y : M) (hy : y ∈ U) (w : Fin n → ℝ),
      V w y = (massShellCoordHomeomorph hg (hb_ortho y hy) hm w).1 := by
    intro y hy w
    rw [massShellCoordHomeomorph_apply_coe]
    dsimp only [V]
    have hp : prependCoord (massShellTimeCoord m w) w =
        ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • Pi.single L 1 := by
      ext L; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hp, map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, hb_single y hy L]
  have hEK_mdiff : ∀ K : Fin (1 + n), MDiffAt (T% (E_vec K)) x₀ := fun K ↦
    ((hE_smooth K x₀ hx₀_U).contMDiffAt (hU_open.mem_nhds hx₀_U)).mdifferentiableAt (by simp)
  have hVw_mdiff : ∀ w : Fin n → ℝ, MDiffAt (T% (V w)) x₀ := fun w ↦ by
    simpa [V, Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ)
        (t := fun (L : Fin (1 + n)) (y : M) ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y)
        fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
  have hVw_par : ∀ w : Fin n → ℝ, g.leviCivitaConnection (V w) x₀ = 0 := fun w ↦ by
    have hsum := TauCeti.Manifold.covariantDerivative_sum
      (s := Finset.univ)
      (τ := fun (L : Fin (1 + n)) (y : M) ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y)
      g.leviCivitaConnection.isCovariantDerivativeOnUniv (mem_univ x₀)
      fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
    have hfun : (∑ L ∈ Finset.univ,
        fun y : M ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y) = V w := by
      ext y; simp [V, Finset.sum_apply]
    rw [← hfun, hsum]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    change g.leviCivitaConnection (prependCoord (massShellTimeCoord m w) w L • E_vec L) x₀ = 0
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const _ (hEK_mdiff L),
      hE_par L, smul_zero]
  have hsign_abs : ∀ K : Fin (1 + n), |minkowskiSign n K| = 1 := fun K ↦ by
    rcases K with ⟨_ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
      rw [h0, minkowskiSign_zero]; norm_num
    · have hL : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
        Fin.ext (Nat.add_comm i 1)
      rw [hL, minkowskiSign_natAdd]; norm_num
  have hpair_frame : ∀ y ∈ U, ∀ K : Fin (1 + n), ∀ w : Fin n → ℝ,
      g y (E_vec K y) (V w y) =
        minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K := by
    intro y hy K w
    have hEK : E_vec K y = b_loc y (Pi.single K 1) := (hb_single y hy K).symm
    have hVw : V w y = b_loc y (prependCoord (massShellTimeCoord m w) w) := by
      rw [hV_eq_b y hy w, massShellCoordHomeomorph_apply_coe]
    rw [hEK, hVw, g_orthochronousFrame_sum (hb_ortho y hy), Finset.sum_eq_single K]
    · simp
    · intro L _ hLK; simp [Pi.single_eq_of_ne hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  let κ₂ : Fin (1 + n) → Fin (1 + n) → (Fin n → ℝ) → ℝ := fun K L w ↦
    (m / massShellTimeCoord m w) *
      (minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K) *
      (minkowskiSign n L * prependCoord (massShellTimeCoord m w) w L)
  have hκ₂_cont : ∀ K L : Fin (1 + n), Continuous (κ₂ K L) := fun K L ↦
    ((continuous_const.div (contDiff_massShellTimeCoord hm).continuous
      fun w ↦ (massShellTimeCoord_pos hm w).ne').mul
      (continuous_const.mul (continuous_prependCoord_massShellTimeCoord hm K))).mul
      (continuous_const.mul (continuous_prependCoord_massShellTimeCoord hm L))
  have hκ₂_le : ∀ K L : Fin (1 + n), ∀ w : Fin n → ℝ,
      |κ₂ K L w| ≤ m * (massShellTimeCoord m w) ^ 1 := by
    intro K L w
    set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    dsimp only [κ₂]
    rw [pow_one, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos),
      hsign_abs K, hsign_abs L, one_mul, one_mul]
    calc (m / R) * |prependCoord R w K| * |prependCoord R w L|
        ≤ (m / R) * R * R := by
          gcongr
          · exact abs_prependCoord_massShellTimeCoord_le hm w K
          · exact abs_prependCoord_massShellTimeCoord_le hm w L
      _ = m * R := by rw [div_mul_cancel₀ m hR_pos.ne']
  have hB_KL_ev : ∀ K L : Fin (1 + n),
      (fun y : M ↦ B y (E_vec K y) (E_vec L y)) =ᶠ[𝓝 x₀]
        fun y : M ↦ m⁻¹ * ∫ w : Fin n → ℝ, κ₂ K L w * Φ ⟨y, V w y⟩ ∂volume := by
    intro K L
    filter_upwards [hU_open.mem_nhds hx₀_U, hB_eval] with y hy hBy
    rw [hBy (E_vec K y) (E_vec L y), integral_massShellHyperbolicMeasure_eq hg (hb_ortho y hy) hm]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b y hy w, hpair_frame y hy K w, hpair_frame y hy L w]
    dsimp only [κ₂]
    ring
  have hκ₂_int : ∀ K L : Fin (1 + n),
      Integrable (fun w : Fin n → ℝ ↦ κ₂ K L w * Φ ⟨x₀, V w x₀⟩) volume := by
    intro K L
    have hi := (integrable_massShellHyperbolicMeasure_iff hg (hb_ortho x₀ hx₀_U) hm _).mp
      (hΦ_int2 (E_vec K x₀) (E_vec L x₀))
    refine hi.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b x₀ hx₀_U w, hpair_frame x₀ hx₀_U K w, hpair_frame x₀ hx₀_U L w]
    dsimp only [κ₂]
    ring
  have hmaster₂ : ∀ K L : Fin (1 + n),
      MDiffAt (fun y : M ↦ ∫ w : Fin n → ℝ, κ₂ K L w * Φ ⟨y, V w y⟩ ∂volume) x₀ ∧
        ∀ u : TangentSpace I x₀,
          Integrable (fun w : Fin n → ℝ ↦ κ₂ K L w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u)
            volume ∧
          mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κ₂ K L w * Φ ⟨y, V w y⟩ ∂volume) x₀ u =
            ∫ w : Fin n → ℝ, κ₂ K L w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u ∂volume :=
    fun K L ↦ mvfderiv_integral_massShellFrameSection (hg := hg) hm hU_open hx₀_U hU_sub hE_smooth
      hb_single hb_ortho (hκ₂_cont K L) (hκ₂_le K L) (hκ₂_int K L) hU_dom_nhds hc_exp hΦ_c1 hΦ_dom
  have hB_KL_mdiff : ∀ K L : Fin (1 + n), MDiffAt (fun y : M ↦ B y (E_vec K y) (E_vec L y)) x₀ :=
    fun K L ↦ (MDifferentiableAt.const_smul (hmaster₂ K L).1 m⁻¹).congr_of_eventuallyEq
      (hB_KL_ev K L)
  have hb_reg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x₀ → MDiffAt (T% τ) x₀ →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x₀ := by
    intro σ τ hσ hτ
    have hB_exp :
        (fun y : M ↦ B y (σ y) (τ y)) =ᶠ[𝓝 x₀]
          fun y : M ↦ ∑ K : Fin (1 + n), ∑ L : Fin (1 + n),
            ((minkowskiSign n K * g y (σ y) (E_vec K y)) *
              (minkowskiSign n L * g y (τ y) (E_vec L y))) *
              B y (E_vec K y) (E_vec L y) := by
      filter_upwards [hU_open.mem_nhds hx₀_U] with y hy
      have hσ_y : σ y = ∑ K : Fin (1 + n),
          (minkowskiSign n K * g y (σ y) (E_vec K y)) • E_vec K y := by
        simpa [hb_single y hy] using orthochronous_frame_expand (hb_ortho y hy) (σ y)
      have hτ_y : τ y = ∑ L : Fin (1 + n),
          (minkowskiSign n L * g y (τ y) (E_vec L y)) • E_vec L y := by
        simpa [hb_single y hy] using orthochronous_frame_expand (hb_ortho y hy) (τ y)
      change B y (σ y) (τ y) = ∑ K : Fin (1 + n), ∑ L : Fin (1 + n),
        ((minkowskiSign n K * g y (σ y) (E_vec K y)) *
          (minkowskiSign n L * g y (τ y) (E_vec L y))) * B y (E_vec K y) (E_vec L y)
      conv_lhs => rw [hσ_y, hτ_y]
      rw [map_sum (B y), FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [map_smul (B y), smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hsum_md : MDiffAt
        (fun y : M ↦ ∑ K : Fin (1 + n), ∑ L : Fin (1 + n),
          ((minkowskiSign n K * g y (σ y) (E_vec K y)) *
            (minkowskiSign n L * g y (τ y) (E_vec L y))) *
            B y (E_vec K y) (E_vec L y)) x₀ := by
      refine mdifferentiableAt_sum_finset Finset.univ fun K _ ↦
        mdifferentiableAt_sum_finset Finset.univ fun L _ ↦ ?_
      have hcK : MDiffAt (fun y : M ↦ minkowskiSign n K * g y (σ y) (E_vec K y)) x₀ :=
        MDifferentiableAt.const_smul
          (g.mdifferentiableAt_apply hσ (hEK_mdiff K)) (minkowskiSign n K)
      have hcL : MDiffAt (fun y : M ↦ minkowskiSign n L * g y (τ y) (E_vec L y)) x₀ :=
        MDifferentiableAt.const_smul
          (g.mdifferentiableAt_apply hτ (hEK_mdiff L)) (minkowskiSign n L)
      exact (hcK.mul hcL).mul (hB_KL_mdiff K L)
    exact hsum_md.congr_of_eventuallyEq hB_exp
  refine ⟨hb_reg, fun z₀_vec ↦ ?_⟩
  let κZ : Fin (1 + n) → (Fin n → ℝ) → ℝ := fun K w ↦
    (m / massShellTimeCoord m w) *
      (minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K) *
      g x₀ z₀_vec (V w x₀)
  have hκZ_cont : ∀ K : Fin (1 + n), Continuous (κZ K) := by
    intro K
    have hV_lin : ∀ w : Fin n → ℝ,
        g x₀ z₀_vec (V w x₀) =
          ∑ L : Fin (1 + n),
            prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀) := fun w ↦ by
      dsimp only [V]
      rw [map_sum]
      exact Finset.sum_congr rfl fun L _ ↦ by rw [map_smul, smul_eq_mul]
    have hcont_gV : Continuous (fun w : Fin n → ℝ ↦ g x₀ z₀_vec (V w x₀)) := by
      rw [funext hV_lin]
      suffices ∀ s : Finset (Fin (1 + n)),
          Continuous (fun w : Fin n → ℝ ↦
            ∑ L ∈ s, prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀)) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert L s hLs ih =>
        simp_rw [Finset.sum_insert hLs]
        exact ((continuous_prependCoord_massShellTimeCoord hm L).mul continuous_const).add ih
    exact ((continuous_const.div (contDiff_massShellTimeCoord hm).continuous
      fun w ↦ (massShellTimeCoord_pos hm w).ne').mul
      (continuous_const.mul (continuous_prependCoord_massShellTimeCoord hm K))).mul hcont_gV
  let C_z : ℝ := ∑ L : Fin (1 + n), |g x₀ z₀_vec (E_vec L x₀)|
  have hκZ_le : ∀ K : Fin (1 + n), ∀ w : Fin n → ℝ,
      |κZ K w| ≤ (m * C_z) * (massShellTimeCoord m w) ^ 1 := by
    intro K w
    set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have hgV_le : |g x₀ z₀_vec (V w x₀)| ≤ C_z * R := by
      have hexp : g x₀ z₀_vec (V w x₀) =
          ∑ L : Fin (1 + n), prependCoord R w L * g x₀ z₀_vec (E_vec L x₀) := by
        dsimp only [V]; rw [map_sum]
        exact Finset.sum_congr rfl fun L _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hexp, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ ↦ ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_prependCoord_massShellTimeCoord_le hm w L) (abs_nonneg _)
    dsimp only [κZ]
    rw [pow_one, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos), hsign_abs K, one_mul]
    calc (m / R) * |prependCoord R w K| * |g x₀ z₀_vec (V w x₀)|
        ≤ (m / R) * R * (C_z * R) := by
          gcongr
          exact abs_prependCoord_massShellTimeCoord_le hm w K
      _ = (m * C_z) * R := by
          rw [div_mul_cancel₀ m hR_pos.ne']
          ring
  let Z_sec : (y : M) → TangentSpace I y := fun y ↦
    ∑ L : Fin (1 + n), (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L y
  have hZ_at : Z_sec x₀ = z₀_vec := by
    symm
    simpa [Z_sec, hb_single x₀ hx₀_U] using orthochronous_frame_expand (hb_ortho x₀ hx₀_U) z₀_vec
  have hZ_mdiff : MDiffAt (T% Z_sec) x₀ := by
    simpa [Z_sec, Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ)
        (t := fun (L : Fin (1 + n)) (y : M) ↦
          (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L y)
        fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
  have hZ_par : g.leviCivitaConnection Z_sec x₀ = 0 := by
    have hsum := TauCeti.Manifold.covariantDerivative_sum
      (s := Finset.univ)
      (τ := fun (L : Fin (1 + n)) (y : M) ↦
        (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L y)
      g.leviCivitaConnection.isCovariantDerivativeOnUniv (mem_univ x₀)
      fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
    have hfun : (∑ L ∈ Finset.univ,
        fun y : M ↦ (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L y) = Z_sec := by
      ext y; simp [Z_sec, Finset.sum_apply]
    rw [← hfun, hsum]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    change g.leviCivitaConnection ((minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L) x₀ = 0
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const _ (hEK_mdiff L),
      hE_par L, smul_zero]
  have hZ_pair_const : ∀ y ∈ U, ∀ w : Fin n → ℝ,
      g y (Z_sec y) (V w y) = g x₀ z₀_vec (V w x₀) := by
    intro y hy w
    have hlhs : g y (Z_sec y) (V w y) =
        ∑ L : Fin (1 + n),
          prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀) := by
      have hz_def : Z_sec y =
          ∑ L : Fin (1 + n), (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) • E_vec L y := rfl
      conv_lhs => rw [hz_def]
      rw [map_sum (g y), FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [map_smul (g y), smul_apply, smul_eq_mul, hpair_frame y hy L w]
      calc (minkowskiSign n L * g x₀ z₀_vec (E_vec L x₀)) *
            (minkowskiSign n L * prependCoord (massShellTimeCoord m w) w L)
          = (minkowskiSign n L * minkowskiSign n L) *
              (prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀)) := by ring
        _ = prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀) := by
            rw [minkowskiSign_mul_self, one_mul]
    have hrhs : g x₀ z₀_vec (V w x₀) =
        ∑ L : Fin (1 + n),
          prependCoord (massShellTimeCoord m w) w L * g x₀ z₀_vec (E_vec L x₀) := by
      have hv_def : V w x₀ =
          ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • E_vec L x₀ := rfl
      rw [hv_def, map_sum]
      exact Finset.sum_congr rfl fun L _ ↦ by rw [map_smul, smul_eq_mul]
    exact hlhs.trans hrhs.symm
  have hBZ_ev : ∀ K : Fin (1 + n),
      (fun y : M ↦ B y (E_vec K y) (Z_sec y)) =ᶠ[𝓝 x₀]
        fun y : M ↦ m⁻¹ * ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume := by
    intro K
    filter_upwards [hU_open.mem_nhds hx₀_U, hB_eval] with y hy hBy
    rw [hBy (E_vec K y) (Z_sec y), integral_massShellHyperbolicMeasure_eq hg (hb_ortho y hy) hm]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b y hy w, hpair_frame y hy K w, hZ_pair_const y hy w]
    dsimp only [κZ]
    ring
  have hκZ_int : ∀ K : Fin (1 + n),
      Integrable (fun w : Fin n → ℝ ↦ κZ K w * Φ ⟨x₀, V w x₀⟩) volume := by
    intro K
    have hi := (integrable_massShellHyperbolicMeasure_iff hg (hb_ortho x₀ hx₀_U) hm _).mp
      (hΦ_int2 (E_vec K x₀) z₀_vec)
    refine hi.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b x₀ hx₀_U w, hpair_frame x₀ hx₀_U K w]
    dsimp only [κZ]
    ring
  have hmasterZ : ∀ K : Fin (1 + n),
      MDiffAt (fun y : M ↦ ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume) x₀ ∧
        ∀ u : TangentSpace I x₀,
          Integrable (fun w : Fin n → ℝ ↦ κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u)
            volume ∧
          mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume) x₀ u =
            ∫ w : Fin n → ℝ, κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u ∂volume :=
    fun K ↦ mvfderiv_integral_massShellFrameSection (hg := hg) hm hU_open hx₀_U hU_sub hE_smooth
      hb_single hb_ortho (hκZ_cont K) (hκZ_le K) (hκZ_int K) hU_dom_nhds hc_exp hΦ_c1 hΦ_dom
  let b_x0 : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I x₀) :=
    (Pi.basisFun ℝ (Fin (1 + n))).map (b_loc x₀)
  have hb_x0_apply : ∀ K : Fin (1 + n), b_x0 K = E_vec K x₀ := fun K ↦ by
    rw [Module.Basis.map_apply, Pi.basisFun_apply, hb_single x₀ hx₀_U K]
  have hb_x0_orth : ∀ I₁ J₁ : Fin (1 + n),
      g x₀ (b_x0 I₁) (b_x0 J₁) = if I₁ = J₁ then minkowskiSign n I₁ else 0 := by
    intro I₁ J₁
    dsimp only [b_x0]
    rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      (hb_ortho x₀ hx₀_U).1 I₁ J₁, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
  have hε_sq : ∀ K : Fin (1 + n), (minkowskiSign n K) ^ 2 = 1 := fun K ↦ by
    rw [sq]; exact minkowskiSign_mul_self n K
  rw [g.divBilin_eq_sum_pseudoOrthonormal g.leviCivitaConnection B x₀ b_x0 (minkowskiSign n)
    hε_sq hb_x0_orth z₀_vec]
  have hterm : ∀ K : Fin (1 + n),
      g.leviCivitaConnection.derivBilinearTensor B x₀ (b_x0 K) z₀_vec (b_x0 K) =
        m⁻¹ * ∫ w : Fin n → ℝ,
          κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀) ∂volume := by
    intro K
    rw [hb_x0_apply K, ← hZ_at,
      g.leviCivitaConnection.derivBilinearTensor_apply hb_reg (hEK_mdiff K) hZ_mdiff (E_vec K x₀),
      hE_par K, hZ_par, zero_apply, map_zero, zero_apply, map_zero, sub_zero, sub_zero,
      (hBZ_ev K).mvfderiv_eq]
    have hsm_app :
        mvfderiv I (fun y : M ↦ m⁻¹ * ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
            (E_vec K x₀) =
          m⁻¹ * mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
            (E_vec K x₀) := by
      change mvfderiv I (m⁻¹ • fun y : M ↦ ∫ w : Fin n → ℝ, κZ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
          (E_vec K x₀) = _
      rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    rw [hsm_app, ((hmasterZ K).2 (E_vec K x₀)).2]
  simp_rw [hterm]
  have hpull :
      (∑ K : Fin (1 + n),
        minkowskiSign n K *
          (m⁻¹ * ∫ w : Fin n → ℝ,
            κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀) ∂volume)) =
      m⁻¹ * ∑ K : Fin (1 + n),
        ∫ w : Fin n → ℝ,
          minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
          ∂volume := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hsum_int :
      (∑ K : Fin (1 + n),
        ∫ w : Fin n → ℝ,
          minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
          ∂volume) =
      ∫ w : Fin n → ℝ,
        (∑ K : Fin (1 + n),
          minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)))
        ∂volume := by
    let g_fn : Fin (1 + n) → (Fin n → ℝ) → ℝ := fun K w ↦
      minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
    have hg_int : ∀ K : Fin (1 + n), Integrable (g_fn K) volume := fun K ↦
      (((hmasterZ K).2 (E_vec K x₀)).1).const_mul (minkowskiSign n K)
    suffices ∀ s : Finset (Fin (1 + n)),
        Integrable (fun w ↦ ∑ K ∈ s, g_fn K w) volume ∧
        (∑ K ∈ s, ∫ w, g_fn K w ∂volume) = ∫ w, (∑ K ∈ s, g_fn K w) ∂volume from
      (this Finset.univ).2
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert K s hKs ih =>
      simp_rw [Finset.sum_insert hKs]
      refine ⟨((hg_int K).add ih.1).congr (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
      rw [ih.2, ← integral_add (hg_int K) ih.1]
  rw [hpull, hsum_int, integral_massShellHyperbolicMeasure_eq hg (hb_ortho x₀ hx₀_U) hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  have hsum_w :
      (∑ K : Fin (1 + n),
        minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))) =
      (m / massShellTimeCoord m w) *
        (mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (V w x₀) * g x₀ z₀_vec (V w x₀)) := by
    have hk_eq : ∀ K : Fin (1 + n),
        minkowskiSign n K * (κZ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)) =
          ((m / massShellTimeCoord m w) * g x₀ z₀_vec (V w x₀)) *
            mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀
              (prependCoord (massShellTimeCoord m w) w K • E_vec K x₀) := by
      intro K
      rw [map_smul, smul_eq_mul]
      dsimp only [κZ]
      calc minkowskiSign n K *
            (((m / massShellTimeCoord m w) *
                (minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K) *
                g x₀ z₀_vec (V w x₀)) *
              mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
          = ((m / massShellTimeCoord m w) * g x₀ z₀_vec (V w x₀)) *
              ((minkowskiSign n K * minkowskiSign n K) *
                prependCoord (massShellTimeCoord m w) w K *
                mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)) := by ring
        _ = ((m / massShellTimeCoord m w) * g x₀ z₀_vec (V w x₀)) *
              (prependCoord (massShellTimeCoord m w) w K *
                mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)) := by
            rw [minkowskiSign_mul_self, one_mul]
    simp_rw [hk_eq, ← Finset.mul_sum, ← map_sum]
    dsimp only [V]
    ring
  rw [hsum_w]
  let v_mem : MassShellFiber τ_or m x₀ :=
    massShellCoordHomeomorph hg (hb_ortho x₀ hx₀_U) hm w
  have hv_eq : V w x₀ = v_mem.1 := hV_eq_b x₀ hx₀_U w
  have hΦ_diff_at :
      DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ)
        (extChartAt I x₀ x₀,
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ (V w x₀)) := by
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx₀_base, hv_eq]
    exact (hΦ_c1 x₀ (mem_of_mem_nhds hU_dom_nhds) v_mem).differentiableAt one_ne_zero
  rw [mvfderiv_comp_parallelSection_eq_sprayDeriv g (hVw_mdiff w) (hVw_par w) hΦ_diff_at, hv_eq]

end TensorEhlers

/-! ### 2. Particle Current `𝒥` & Theorem 11 (`div_g 𝒥 = 0`) -/

section RelativisticCurrents

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {τ_or : TimeOrientation g}

/-- The preimage hypersurface `𝒮_Σ = π_m⁻¹(Σ) = {v ∈ U^m M | π_m(v) ∈ Σ}` over a spacelike
hypersurface `Σ ⊂ M` (Section 3.3, eq. on line 748). -/
def cauchyHypersurfaceLift (τ_or : TimeOrientation g) (m : ℝ) (S : Set M) :
    Set (MassShellBundle τ_or m) :=
  {v : MassShellBundle τ_or m | v.1.1 ∈ S}

/-- Pointwise evaluation `𝒥_x^♭(α) = m⁻¹ ∫_{U^m_x M} α(v) f(x, v) dσ^m_x(v)` (`m > 0`, line 757). -/
@[expose] def particleCurrentEval [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ) : ℝ :=
  m⁻¹ * ∫ v : MassShellFiber τ_or m x, α v.1 * f ⟨x, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm x)

theorem particleCurrentEval_def [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ) :
    particleCurrentEval (hg := hg) (τ_or := τ_or) hm f x α =
      m⁻¹ * ∫ v : MassShellFiber τ_or m x, α v.1 * f ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure hg τ_or hm x) := rfl

/-- The particle current covector `𝒥_x^♭ ∈ T_x^* M`. -/
@[expose] def particleCurrentCovector [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x)) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := particleCurrentEval (hg := hg) (τ_or := τ_or) hm f x (g x v).toLinearMap
  map_add' v₁ v₂ := by
    have hfun : (fun w : MassShellFiber τ_or m x ↦
        (g x (v₁ + v₂)).toLinearMap w.1 * f ⟨x, w.1⟩) = fun w ↦
        (g x v₁).toLinearMap w.1 * f ⟨x, w.1⟩ + (g x v₂).toLinearMap w.1 * f ⟨x, w.1⟩ := by
      ext w; simp [map_add, add_mul]
    simp only [particleCurrentEval, hfun]
    rw [integral_add (hf_int x (g x v₁)) (hf_int x (g x v₂)), mul_add]
  map_smul' r v := by
    have hfun : (fun w : MassShellFiber τ_or m x ↦ (g x (r • v)).toLinearMap w.1 * f ⟨x, w.1⟩) =
        fun w ↦ r * ((g x v).toLinearMap w.1 * f ⟨x, w.1⟩) := by ext w; simp [map_smul, mul_assoc]
    simp only [particleCurrentEval, hfun, integral_const_mul, RingHom.id_apply]; ring

/-- The particle current vector field `𝒥_x = g♯(𝒥_x^♭) ∈ T_x M` on `(U^m_x M, σ^m_x)`. -/
@[expose] def particleCurrentVec [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x)) (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricSharp (g.nondegenerate x)
    (particleCurrentCovector g (hg := hg) (τ_or := τ_or) hm f hf_int x)

/-- Metric pairing `g_x(𝒥_x, w) = m⁻¹ ∫_{U^m_x M} g_x(w, v) f(x, v) dσ^m_x(v)`
(`\label{mean_particle}`, lines 753, 762). -/
theorem particleCurrentVec_apply [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x)) (x : M) (w : TangentSpace I x) :
    g x (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int x) w =
      m⁻¹ * ∫ v : MassShellFiber τ_or m x, g x w v.1 * f ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure hg τ_or hm x) := by
  rw [particleCurrentVec]
  exact LinearMap.BilinForm.apply_metricSharp_apply (g x).toBilinForm (g.nondegenerate x)
    (particleCurrentCovector g (hg := hg) (τ_or := τ_or) hm f hf_int x) w

/-- Average number of particle world lines crossing a Cauchy hypersurface `Σ`:
`𝓝(Σ) := m⁻¹ ∫_Σ g(𝒥, n_Σ) vol_Σ` (Section 3.3, line 796). -/
@[expose] def cauchyParticleFlux [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (μHyp : Measure M) (nHyp : ∀ x : M, TangentSpace I x) : ℝ :=
  m⁻¹ * ∫ x : M, g x (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int x) (nHyp x) ∂μHyp

theorem cauchyParticleFlux_def [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (μHyp : Measure M) (nHyp : ∀ x : M, TangentSpace I x) :
    cauchyParticleFlux g (hg := hg) (τ_or := τ_or) hm f hf_int μHyp nHyp =
      m⁻¹ * ∫ x : M,
        g x (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int x) (nHyp x) ∂μHyp := rfl

/-- Expansion `𝓝(Σ) = m⁻¹ ∫_Σ (m⁻¹ ∫_{U^m_x M} g(n_x, v) f(v) dσ^m_x(v)) vol_Σ(x)`
connecting `cauchyParticleFlux` to `\label{mean_particle}` (lines 753, 796). -/
theorem cauchyParticleFlux_eq_fiber_integral [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (μHyp : Measure M) (nHyp : ∀ x : M, TangentSpace I x) :
    cauchyParticleFlux g (hg := hg) (τ_or := τ_or) hm f hf_int μHyp nHyp =
      m⁻¹ * ∫ x : M,
        (m⁻¹ * ∫ v : MassShellFiber τ_or m x, g x (nHyp x) v.1 * f ⟨x, v.1⟩
          ∂(massShellHyperbolicMeasure hg τ_or hm x)) ∂μHyp := by
  simp only [cauchyParticleFlux, particleCurrentVec_apply]

/-- **Theorem 11 (`div_g 𝒥 = 0`, Section 3.3, lines 776–793)**:
For any solution `f` of `SatisfiesMassShellFokkerPlanck g m σ f` (`m > 0`) on a boundaryless
time-oriented Lorentzian manifold `(M, g, τ_or, o)` satisfying local `C¹` exponential domination
near `x₀` and `C²` fiber regularity with `L¹` hyperbolic Laplacian flux on `U^m_{x₀} M`, the
particle current `𝒥 = particleCurrentVec` is differentiable at `x₀` and satisfies
`spacetimeDivergence g 𝒥 x₀ = 0` with ZERO unproved Ehlers or IBP binders. -/
theorem div_particleCurrent_eq_zero [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) {x₀ : M}
    (hne : Nonempty (RestrictedFrameFiber hg τ_or o x₀))
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x₀} (hb : IsOrthochronousFrame τ_or n x₀ b)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ f)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ f)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1)))
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩))
    (hW_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩) i) volume)
    (hdW_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩) i) w (Pi.single i 1)) volume) :
    MDiffAt (T% (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int)) x₀ ∧
      spacetimeDivergence g (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int) x₀ =
        0 := by
  have hpair : ∀ᶠ y in 𝓝 x₀, ∀ u : TangentSpace I y,
      g y (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int y) u =
        m⁻¹ * ∫ v : MassShellFiber τ_or m y,
          g y u v.1 * f ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y) :=
    Filter.Eventually.of_forall fun y u ↦
      particleCurrentVec_apply g (hg := hg) (τ_or := τ_or) hm f hf_int y u
  have hehlers := spacetimeDivergence_fiberMomentVec (hg := hg) (τ_or := τ_or) hm hpair
    (fun u ↦ hf_int x₀ (g x₀ u).toLinearMap) hU_dom_nhds hc_exp hΦ_c1 hΦ_dom
  refine ⟨hehlers.1, ?_⟩
  rw [hehlers.2,
    integral_sprayDeriv_massShellFiber_eq_zero hm hne hb f hfp hf_c2 hW_int hdW_int, mul_zero]

/-- Global spacetime region integral vanishing `∫_{x ∈ Ω} div_g 𝒥 ∂μ = 0` whenever
`div_particleCurrent_eq_zero` holds on `Ω`. -/
theorem integral_div_particleCurrent_eq_zero [I.Boundaryless]
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) (μ : Measure M) (Ω : Set M)
    (hne : ∀ x ∈ Ω, Nonempty (RestrictedFrameFiber hg τ_or o x))
    {b_of : (x : M) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb_of : ∀ x ∈ Ω, IsOrthochronousFrame τ_or n x (b_of x))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    {C_dom : M → ℝ} {c_exp : M → ℝ} {k_deg : M → ℕ} {U_dom : M → Set M}
    (hU_dom : ∀ x ∈ Ω, U_dom x ∈ 𝓝 x) (hc_exp : ∀ x ∈ Ω, 0 < c_exp x)
    (hΦ_c1 : ∀ x ∈ Ω, ∀ y ∈ U_dom x, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x f)
        (extChartAt I x y, (trivializationAt E (TangentSpace I) x ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ x ∈ Ω, ∀ y ∈ U_dom x, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x f)
          (extChartAt I x y, (trivializationAt E (TangentSpace I) x ⟨y, v.1⟩).2)‖ ≤
        C_dom x * (-g y (τ_or y) v.1) ^ (k_deg x) *
          Real.exp (-(c_exp x) * (-g y (τ_or y) v.1)))
    (hf_c2 : ∀ x ∈ Ω, ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hW_int : ∀ (x : M) (hx : x ∈ Ω) (i : Fin n), Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg (hb_of x hx) hm w').1⟩) i) volume)
    (hdW_int : ∀ (x : M) (hx : x ∈ Ω) (i : Fin n), Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg (hb_of x hx) hm w').1⟩) i) w
        (Pi.single i 1)) volume)
    (hΩ_meas : MeasurableSet Ω) :
    ∫ x in Ω, spacetimeDivergence g (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int) x
      ∂μ = 0 := by
  have hzero : ∀ x ∈ Ω,
      spacetimeDivergence g (particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int) x = 0 :=
    fun x hx ↦ (div_particleCurrent_eq_zero hm (hne x hx) (hb_of x hx) f hf_int hfp
      (hU_dom x hx) (hc_exp x hx) (hΦ_c1 x hx) (hΦ_dom x hx) (hf_c2 x hx)
      (hW_int x hx) (hdW_int x hx)).2
  rw [setIntegral_congr_fun hΩ_meas hzero, integral_zero]

/-! ### 3. Entropy Current `𝒮` & Theorem 12 (`div_g 𝒮 ≥ 0`) -/

/-- Pointwise evaluation `𝒮_x^♭(α) = -(k_B / m) ∫_{U^m_x M} α(v) f(x, v) log(f(x, v)) dσ^m_x(v)`
of the entropy current for mass `m > 0` (Section 3.3, eq. on line 802). -/
@[expose] def entropyCurrentEval [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    (k_B : ℝ) {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ) : ℝ :=
  -(k_B / m) * ∫ v : MassShellFiber τ_or m x,
    α v.1 * (f ⟨x, v.1⟩ * Real.log (f ⟨x, v.1⟩)) ∂(massShellHyperbolicMeasure hg τ_or hm x)

/-- The entropy current covector `𝒮_x^♭ ∈ T_x^* M` on `(U^m_x M, σ^m_x)`. -/
@[expose] def entropyCurrentCovector [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    (k_B : ℝ) {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦
        α w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩)))
        (massShellHyperbolicMeasure hg τ_or hm x))
    (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := entropyCurrentEval (hg := hg) (τ_or := τ_or) k_B hm f x (g x v).toLinearMap
  map_add' v₁ v₂ := by
    have hfun : (fun w : MassShellFiber τ_or m x ↦
        (g x (v₁ + v₂)).toLinearMap w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩))) =
        fun w : MassShellFiber τ_or m x ↦
          (g x v₁).toLinearMap w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩)) +
            (g x v₂).toLinearMap w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩)) := by
      ext w; simp [map_add, add_mul]
    simp only [entropyCurrentEval, hfun]
    rw [integral_add (hf_int x (g x v₁)) (hf_int x (g x v₂)), mul_add]
  map_smul' r v := by
    have hfun : (fun w : MassShellFiber τ_or m x ↦
        (g x (r • v)).toLinearMap w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩))) =
        fun w : MassShellFiber τ_or m x ↦
          r * ((g x v).toLinearMap w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩))) := by
      ext w; simp [map_smul, mul_assoc]
    simp only [entropyCurrentEval, hfun, integral_const_mul, RingHom.id_apply]
    ring

/-- The entropy current vector field `𝒮_x = g♯(𝒮_x^♭) ∈ T_x M`. -/
@[expose] def entropyCurrentVec [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    (k_B : ℝ) {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦
        α v.1 * (f ⟨x, v.1⟩ * Real.log (f ⟨x, v.1⟩)))
        (massShellHyperbolicMeasure hg τ_or hm x))
    (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricSharp (g.nondegenerate x)
    (entropyCurrentCovector g (hg := hg) (τ_or := τ_or) k_B hm f hf_int x)

theorem entropyCurrentVec_apply [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    (k_B : ℝ) {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦
        α v.1 * (f ⟨x, v.1⟩ * Real.log (f ⟨x, v.1⟩)))
        (massShellHyperbolicMeasure hg τ_or hm x))
    (x : M) (w : TangentSpace I x) :
    g x (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int x) w =
      -(k_B / m) * ∫ v : MassShellFiber τ_or m x,
        g x w v.1 * (f ⟨x, v.1⟩ * Real.log (f ⟨x, v.1⟩))
        ∂(massShellHyperbolicMeasure hg τ_or hm x) := by
  rw [entropyCurrentVec]
  exact LinearMap.BilinForm.apply_metricSharp_apply
    (g x).toBilinForm (g.nondegenerate x)
    (entropyCurrentCovector g (hg := hg) (τ_or := τ_or) k_B hm f hf_int x) w

/-- Total entropy `s(Σ) := ∫_Σ g(𝒮, n) vol_Σ` across an oriented spacelike hypersurface `Σ ⊂ M`
(Section 3.3, eq. on line 822). -/
def totalHypersurfaceEntropy
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [MeasurableSpace M]
    (μHyp : Measure M) (nHyp : ∀ x : M, TangentSpace I x)
    (S_vec : ∀ x : M, TangentSpace I x) : ℝ :=
  ∫ x : M, g x (S_vec x) (nHyp x) ∂μHyp

private theorem sprayDeriv_entropy_pointwise
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {k_B m σ : ℝ} {x₀ : M} {v : MassShellFiber τ_or m x₀}
    (u : RestrictedFrameBundle hg τ_or o)
    (hu_pt : (⟨u.1, m • frameBasisVec u 0⟩ :
      TotalSpace E (TangentSpace I (M := M))) = ⟨x₀, v.1⟩)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) (hf_pos : 0 < f ⟨x₀, v.1⟩)
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    (hf_c1_at : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ f)
      (extChartAt I x₀ x₀,
        (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ v.1))
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩)) :
    massShellGeodesicSprayDeriv g (fun p ↦ -k_B * (f p * Real.log (f p))) ⟨x₀, v.1⟩ =
      (-k_B * (σ ^ 2 / 2)) *
        (massShellVerticalLaplacian m (fun p ↦ f p * Real.log (f p)) u -
          massShellFiberGradNormSq m f u / f ⟨x₀, v.1⟩) := by
  have h1 :
      massShellGeodesicSprayDeriv g (fun p ↦ -k_B * (f p * Real.log (f p))) ⟨x₀, v.1⟩ =
        -k_B * (massShellGeodesicSprayDeriv g f ⟨x₀, v.1⟩ * (Real.log (f ⟨x₀, v.1⟩) + 1)) := by
    rw [massShellGeodesicSprayDeriv_const_mul,
      massShellGeodesicSprayDeriv_mul_log g hf_c1_at hf_pos]
  rcases u with ⟨x', f_u⟩
  have hx' : x₀ = x' := (congrArg TotalSpace.proj hu_pt).symm
  cases hx'
  have hfp_v : massShellGeodesicSprayDeriv g f ⟨x₀, v.1⟩ =
      (σ ^ 2 / 2) * massShellVerticalLaplacian m f ⟨x₀, f_u⟩ := by
    rw [← hu_pt]; exact hfp ⟨x₀, f_u⟩
  have hpos_u : 0 < f ⟨x₀, m • frameBasisVec ⟨x₀, f_u⟩ 0⟩ := by
    rw [hu_pt]; exact hf_pos
  have hchain := massShellVerticalLaplacian_mul_log m f ⟨x₀, f_u⟩ hf_c2.contDiffAt hpos_u
  rw [hu_pt] at hchain
  rw [h1, hfp_v, mul_assoc (σ ^ 2 / 2), eq_sub_of_add_eq hchain.symm, ← mul_assoc]

private theorem spacetimeDivergence_entropyCurrentVec_raw [I.Boundaryless]
    [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {k_B m : ℝ} (hm : 0 < m) {x₀ : M}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦
        α w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩)))
        (massShellHyperbolicMeasure hg τ_or hm x))
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hflog_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)))
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hflog_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)))
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1))) :
    MDiffAt (T% (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int)) x₀ ∧
      spacetimeDivergence g (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int) x₀ =
        m⁻¹ * ∫ v : MassShellFiber τ_or m x₀,
          massShellGeodesicSprayDeriv g (fun p ↦ -k_B * (f p * Real.log (f p))) ⟨x₀, v.1⟩
          ∂(massShellHyperbolicMeasure hg τ_or hm x₀) := by
  let Φ_S : TotalSpace E (TangentSpace I (M := M)) → ℝ :=
    fun p ↦ -k_B * (f p * Real.log (f p))
  have hS_pair : ∀ᶠ y in 𝓝 x₀, ∀ u : TangentSpace I y,
      g y (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int y) u =
        m⁻¹ * ∫ v : MassShellFiber τ_or m y,
          g y u v.1 * Φ_S ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y) := by
    refine Filter.Eventually.of_forall fun y u ↦ ?_
    rw [entropyCurrentVec_apply]
    have hpull_k :
        (∫ v : MassShellFiber τ_or m y,
          g y u v.1 * Φ_S ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y)) =
        (-k_B) * ∫ v : MassShellFiber τ_or m y,
          g y u v.1 * (f ⟨y, v.1⟩ * Real.log (f ⟨y, v.1⟩))
          ∂(massShellHyperbolicMeasure hg τ_or hm y) := by
      have hcongr : (fun v : MassShellFiber τ_or m y ↦ g y u v.1 * Φ_S ⟨y, v.1⟩) =
          fun v ↦ (-k_B) * (g y u v.1 * (f ⟨y, v.1⟩ * Real.log (f ⟨y, v.1⟩))) := by
        ext v; dsimp only [Φ_S]; ring
      rw [hcongr, integral_const_mul]
    rw [hpull_k]; ring
  have hΦS_int : ∀ u : TangentSpace I x₀,
      Integrable (fun v : MassShellFiber τ_or m x₀ ↦ g x₀ u v.1 * Φ_S ⟨x₀, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x₀) := fun u ↦ by
    refine ((hf_int x₀ (g x₀ u).toLinearMap).const_mul (-k_B)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [Φ_S, ContinuousLinearMap.coe_coe]; ring
  have hΦS_eq : chartTrivializedScalar (I := I) x₀ Φ_S =
      fun q ↦ -k_B * chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)) q := rfl
  have hΦS_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ Φ_S)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2) := by
    intro y hy v; rw [hΦS_eq]; exact contDiffAt_const.mul (hflog_c1 y hy v)
  have hΦS_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ_S)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        (|k_B| * C_dom) * (-g y (τ_or y) v.1) ^ k_deg *
          Real.exp (-c_exp * (-g y (τ_or y) v.1)) := by
    intro y hy v; rw [hΦS_eq]
    have hsm : fderiv ℝ
        (fun q ↦ -k_B * chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)) q)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2) =
        (-k_B) • fderiv ℝ (chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)))
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2) :=
      congrFun (fderiv_const_smul_field (𝕜 := ℝ)
        (f := chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p))) (-k_B)) _
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hflog_dom y hy v) (abs_nonneg k_B)
  exact spacetimeDivergence_fiberMomentVec (hg := hg) (τ_or := τ_or) hm hS_pair hΦS_int
    hU_dom_nhds hc_exp hΦS_c1 hΦS_dom

/-- **Theorem 12 (H-theorem / nonnegative entropy production `div_g 𝒮 ≥ 0`, lines 808–819)**:
`spacetimeDivergence g 𝒮 x₀ = (k_B σ² / (2 m)) ∫_{U^m_{x₀} M} (‖grad f‖² / f) dσ^m_{x₀} ≥ 0`. -/
theorem div_entropyCurrent_nonneg [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {k_B m σ : ℝ} (hkB : 0 ≤ k_B) (hm : 0 < m) {x₀ : M}
    (u₀ : RestrictedFrameFiber hg τ_or o x₀)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x₀} (hb : IsOrthochronousFrame τ_or n x₀ b)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_pos : ∀ z : TangentSpace I x₀, 0 < f ⟨x₀, z⟩)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦
        α w.1 * (f ⟨x, w.1⟩ * Real.log (f ⟨x, w.1⟩)))
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hf_c1_at : ∀ v : MassShellFiber τ_or m x₀,
      DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ f)
        (extChartAt I x₀ x₀,
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ v.1))
    (hflog_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)))
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hflog_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ (fun p ↦ f p * Real.log (f p)))
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1)))
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩))
    (hW_flog_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩ *
        Real.log (f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩)) i) volume)
    (hdW_flog_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m
        (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩ *
          Real.log (f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩)) i) w (Pi.single i 1))
      volume)
    (hint_flog : Integrable (fun v : MassShellFiber τ_or m x₀ ↦
      massShellVerticalLaplacian m (fun p ↦ f p * Real.log (f p))
        (boostToMassShellFrame hm u₀ v)) (massShellHyperbolicMeasure hg τ_or hm x₀))
    (hint_grad : Integrable (fun v : MassShellFiber τ_or m x₀ ↦
      massShellFiberGradNormSq m f (boostToMassShellFrame hm u₀ v) / f ⟨x₀, v.1⟩)
      (massShellHyperbolicMeasure hg τ_or hm x₀)) :
    MDiffAt (T% (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int)) x₀ ∧
      spacetimeDivergence g (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int) x₀ =
        (k_B * σ ^ 2 / (2 * m)) *
          ∫ v : MassShellFiber τ_or m x₀,
            massShellFiberGradNormSq m f (boostToMassShellFrame hm u₀ v) / f ⟨x₀, v.1⟩
            ∂(massShellHyperbolicMeasure hg τ_or hm x₀) ∧
      0 ≤ spacetimeDivergence g
        (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int) x₀ := by
  have hehlers := spacetimeDivergence_entropyCurrentVec_raw hm f hf_int
    hU_dom_nhds hc_exp hflog_c1 hflog_dom (k_B := k_B)
  have hflog_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩ * Real.log (f ⟨x₀, z⟩)) :=
    hf_c2.mul (contDiff_iff_contDiffAt.mpr fun z ↦ by
      have hc : ContDiffAt ℝ 2 (Real.log ∘ fun z' : E ↦ f ⟨x₀, z'⟩) z :=
        (Real.contDiffAt_log.mpr (hf_pos z).ne').comp z hf_c2.contDiffAt
      exact hc)
  have hibp_flog := integral_massShellVerticalLaplacian_eq_zero hm hb
    (boostToMassShellFrame hm u₀) (fun v ↦ boostToMassShellFrame_fst hm u₀ v)
    (fun v ↦ boostToMassShellFrame_vel hm u₀ v)
    (fun p ↦ f p * Real.log (f p)) hflog_c2 hW_flog_int hdW_flog_int
  have hpoint :
      (fun v : MassShellFiber τ_or m x₀ ↦
        massShellGeodesicSprayDeriv g (fun p ↦ -k_B * (f p * Real.log (f p))) ⟨x₀, v.1⟩) =
      fun v ↦ (-k_B * (σ ^ 2 / 2)) *
        (massShellVerticalLaplacian m (fun p ↦ f p * Real.log (f p))
            (boostToMassShellFrame hm u₀ v) -
          massShellFiberGradNormSq m f (boostToMassShellFrame hm u₀ v) / f ⟨x₀, v.1⟩) :=
    funext fun v ↦ sprayDeriv_entropy_pointwise (boostToMassShellFrame hm u₀ v)
      (by rw [boostToMassShellFrame_vel hm u₀ v]; rfl)
      f (hf_pos v.1) hfp (hf_c1_at v) hf_c2
  have hformula :
      spacetimeDivergence g (entropyCurrentVec g (hg := hg) (τ_or := τ_or) k_B hm f hf_int) x₀ =
        (k_B * σ ^ 2 / (2 * m)) *
          ∫ v : MassShellFiber τ_or m x₀,
            massShellFiberGradNormSq m f (boostToMassShellFrame hm u₀ v) / f ⟨x₀, v.1⟩
            ∂(massShellHyperbolicMeasure hg τ_or hm x₀) := by
    rw [hehlers.2, hpoint,
      integral_const_mul, integral_sub hint_flog hint_grad, hibp_flog, zero_sub]
    generalize
      (∫ v : MassShellFiber τ_or m x₀,
        massShellFiberGradNormSq m f (boostToMassShellFrame hm u₀ v) / f ⟨x₀, v.1⟩
        ∂(massShellHyperbolicMeasure hg τ_or hm x₀)) = I_grad
    ring
  refine ⟨hehlers.1, hformula, ?_⟩
  rw [hformula]
  exact mul_nonneg (div_nonneg (mul_nonneg hkB (sq_nonneg σ)) (by positivity))
    (integral_nonneg fun v ↦
      div_nonneg (massShellFiberGradNormSq_nonneg m f (boostToMassShellFrame hm u₀ v))
        (hf_pos v.1).le)

/-! ### 4. Energy-Momentum Tensor `𝒯`, Sharp Theorem 13 & Corollary 14 -/

/-- Pointwise evaluation `𝒯_x(α, β) = m⁻¹ ∫_{U^m_x M} α(v) β(v) f(x, v) dσ^m_x(v)` of the
energy-momentum tensor for mass `m > 0` (Section 3.3, eq. on line 828). -/
@[expose] def energyMomentumEval [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (α β : TangentSpace I x →ₗ[ℝ] ℝ) : ℝ :=
  m⁻¹ * ∫ v : MassShellFiber τ_or m x, α v.1 * β v.1 * f ⟨x, v.1⟩
    ∂(massShellHyperbolicMeasure hg τ_or hm x)

/-- Symmetry `𝒯_x(α, β) = 𝒯_x(β, α)` of the energy-momentum tensor (line 828). -/
theorem energyMomentumEval_symm [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) (α β : TangentSpace I x →ₗ[ℝ] ℝ) :
    energyMomentumEval (hg := hg) (τ_or := τ_or) hm f x α β =
      energyMomentumEval (hg := hg) (τ_or := τ_or) hm f x β α := by
  simp only [energyMomentumEval]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Bilinear energy-momentum form `(α, β) ↦ 𝒯_x(α, β)` on `T*_x M` at `x ∈ M`. -/
@[expose] def energyMomentumBilinAt [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g} {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) {x : M}
    (hf_int : ∀ (α β : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * β v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x)) :
    (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun α :=
    { toFun β := energyMomentumEval (hg := hg) (τ_or := τ_or) hm f x α β
      map_add' β₁ β₂ := by
        have hfun : (fun v : MassShellFiber τ_or m x ↦ α v.1 * (β₁ + β₂) v.1 * f ⟨x, v.1⟩) =
            fun v ↦ α v.1 * β₁ v.1 * f ⟨x, v.1⟩ + α v.1 * β₂ v.1 * f ⟨x, v.1⟩ := by
          ext v; simp [mul_add, add_mul]
        simp only [energyMomentumEval, hfun]
        rw [integral_add (hf_int α β₁) (hf_int α β₂), mul_add]
      map_smul' r β := by
        have hfun : (fun v : MassShellFiber τ_or m x ↦ α v.1 * (r • β) v.1 * f ⟨x, v.1⟩) =
            fun v ↦ r * (α v.1 * β v.1 * f ⟨x, v.1⟩) := by
          ext v; simp only [LinearMap.smul_apply, smul_eq_mul]; ring
        simp only [energyMomentumEval, hfun, integral_const_mul, RingHom.id_apply]; ring }
  map_add' α₁ α₂ := by
    ext β
    have hfun : (fun v : MassShellFiber τ_or m x ↦ (α₁ + α₂) v.1 * β v.1 * f ⟨x, v.1⟩) =
        fun v ↦ α₁ v.1 * β v.1 * f ⟨x, v.1⟩ + α₂ v.1 * β v.1 * f ⟨x, v.1⟩ := by
      ext v; simp [add_mul]
    rw [LinearMap.add_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, energyMomentumEval, hfun]
    rw [integral_add (hf_int α₁ β) (hf_int α₂ β), mul_add]
  map_smul' r α := by
    ext β
    have hfun : (fun v : MassShellFiber τ_or m x ↦ (r • α) v.1 * β v.1 * f ⟨x, v.1⟩) =
        fun v ↦ r * (α v.1 * β v.1 * f ⟨x, v.1⟩) := by
      ext v; simp only [LinearMap.smul_apply, smul_eq_mul]; ring
    rw [LinearMap.smul_apply, smul_eq_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, energyMomentumEval, hfun,
      integral_const_mul]; ring

/-- The energy-momentum tensor `𝒯_x : T_x^* M →ₗ[ℝ] T_x^* M →ₗ[ℝ] ℝ` as a symmetric bilinear
form on covectors. -/
@[expose] def energyMomentumBilin [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α β : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * β v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (x : M) : (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  energyMomentumBilinAt (hg := hg) (τ_or := τ_or) hm f (hf_int x)

/-- The contracted vector field `(𝒯(·, β))♯_x ∈ T_x M` associated with `𝒯` and a covector field
`β`. -/
@[expose] def energyMomentumContractionVec [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α β : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * β v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (β : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricSharp (g.nondegenerate x)
    (((energyMomentumBilin (hg := hg) (τ_or := τ_or) hm f hf_int x).flip (β x)).comp
      (g x).toBilinForm)

/-- Metric-lowered `(0, 2)` energy-momentum tensor field
`𝒯^♭_x(u₁, u₂) = m⁻¹ ∫_{U^m_x M} g_x(u₁, v) g_x(u₂, v) f(x, v) dσ^m_x(v)`
as a field of continuous bilinear forms on `TM`. -/
@[expose] def energyMomentumCovTensor [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let b := canonicalOrthochronousFrame hg τ_or x
  ∑ K : Fin (1 + n), ∑ L : Fin (1 + n),
    energyMomentumEval (hg := hg) (τ_or := τ_or) hm f x
        (g x (b (Pi.single K 1))).toLinearMap (g x (b (Pi.single L 1))).toLinearMap •
      ((minkowskiSign n K • g x (b (Pi.single K 1))).smulRight
        (minkowskiSign n L • g x (b (Pi.single L 1))))

theorem energyMomentumCovTensor_apply [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) {x : M}
    (hf_int : ∀ (α β : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * β v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (u₁ u₂ : TangentSpace I x) :
    energyMomentumCovTensor g (hg := hg) (τ_or := τ_or) hm f x u₁ u₂ =
      m⁻¹ * ∫ v : MassShellFiber τ_or m x, g x u₁ v.1 * g x u₂ v.1 * f ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure hg τ_or hm x) := by
  let b := canonicalOrthochronousFrame hg τ_or x
  have hb : IsOrthochronousFrame τ_or n x b := isOrthochronousFrame_canonical hg τ_or x
  let T_x := energyMomentumBilinAt (hg := hg) (τ_or := τ_or) hm f hf_int
  have hu₁ : u₁ = ∑ K : Fin (1 + n),
      (minkowskiSign n K * g x u₁ (b (Pi.single K 1))) • b (Pi.single K 1) :=
    orthochronous_frame_expand hb u₁
  have hu₂ : u₂ = ∑ L : Fin (1 + n),
      (minkowskiSign n L * g x u₂ (b (Pi.single L 1))) • b (Pi.single L 1) :=
    orthochronous_frame_expand hb u₂
  change energyMomentumCovTensor g (hg := hg) (τ_or := τ_or) hm f x u₁ u₂ =
    T_x (g x u₁).toLinearMap (g x u₂).toLinearMap
  conv_rhs => rw [hu₁, hu₂]
  have hlin1 : (g x (∑ K : Fin (1 + n),
      (minkowskiSign n K * g x u₁ (b (Pi.single K 1))) • b (Pi.single K 1))).toLinearMap =
      ∑ K : Fin (1 + n),
        (minkowskiSign n K * g x (b (Pi.single K 1)) u₁) •
          (g x (b (Pi.single K 1))).toLinearMap := by
    ext w
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [g.apply_comm x u₁]
  have hlin2 : (g x (∑ L : Fin (1 + n),
      (minkowskiSign n L * g x u₂ (b (Pi.single L 1))) • b (Pi.single L 1))).toLinearMap =
      ∑ L : Fin (1 + n),
        (minkowskiSign n L * g x (b (Pi.single L 1)) u₂) •
          (g x (b (Pi.single L 1))).toLinearMap := by
    ext w
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun L _ ↦ by rw [g.apply_comm x u₂]
  have hrhs_expand :
      T_x (∑ K : Fin (1 + n),
          (minkowskiSign n K * g x (b (Pi.single K 1)) u₁) •
            (g x (b (Pi.single K 1))).toLinearMap)
        (∑ L : Fin (1 + n),
          (minkowskiSign n L * g x (b (Pi.single L 1)) u₂) •
            (g x (b (Pi.single L 1))).toLinearMap) =
      ∑ K : Fin (1 + n), ∑ L : Fin (1 + n),
        T_x ((g x (b (Pi.single K 1))).toLinearMap) ((g x (b (Pi.single L 1))).toLinearMap) *
          ((minkowskiSign n K * g x (b (Pi.single K 1)) u₁) *
            (minkowskiSign n L * g x (b (Pi.single L 1)) u₂)) := by
    rw [map_sum T_x, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [map_smul T_x, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [hlin1, hlin2, hrhs_expand]
  simp only [energyMomentumCovTensor, b, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
  simp only [T_x, energyMomentumBilinAt, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- Intrinsic Levi-Civita divergence `(div_g 𝒯^♭)_x ∈ T_x^* M` of the energy-momentum tensor,
defined via `g.divBilin g.leviCivitaConnection` (`z ↦ tr_g((u, v) ↦ (∇_u 𝒯^♭)(v, z))`). -/
@[expose] def energyMomentumDivCovector [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  g.divBilin g.leviCivitaConnection (energyMomentumCovTensor g (hg := hg) (τ_or := τ_or) hm f) x

/-- Intrinsic Levi-Civita divergence vector field `(div_g 𝒯)_x = g♯((div_g 𝒯^♭)_x) ∈ T_x M`
(in index notation, `∇_μ T^{μν}`). -/
@[expose] def energyMomentumDivVec [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricSharp (g.nondegenerate x)
    (energyMomentumDivCovector g (hg := hg) (τ_or := τ_or) hm f x)

/-- **Hyperbolic eigenfunction identity (`Δ^{ℍ_x} F^β = n F^β` for unit mass, line 848)**:
For any continuous linear functional `β : TangentSpace I u.1 →L[ℝ] ℝ`, the linear fiber function
`F^β(w) = β(w)` satisfies `(Δ^{\mathrm{ver}} F^β)(u) = n · β(u(e_0))`. -/
theorem verticalLaplacian_linearCovector
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    (β : TangentSpace I u.1 →L[ℝ] ℝ) :
    verticalLaplacianAtFrame
      (fun w : TotalSpace E (TangentSpace I (M := M)) ↦
        β ((trivializationAt E (TangentSpace I) u.1).symmL ℝ u.1 (tangentToModel w.2))) u =
      (n : ℝ) * β (frameBasisVec u 0) := by
  let β_E : E →L[ℝ] ℝ := β.comp ((trivializationAt E (TangentSpace I) u.1).symmL ℝ u.1)
  rw [← massShellVerticalLaplacian_one_eq]
  change massShellVerticalLaplacian 1 (fun w ↦ β_E w.2) u = _
  have heig := massShellVerticalLaplacian_linearCovector 1 u β_E
  simp only [one_pow, div_one, one_smul] at heig
  rw [heig]
  congr 1
  change β ((trivializationAt E (TangentSpace I) u.1).symmL ℝ u.1
    (tangentToModel (frameBasisVec u 0))) = _
  rw [symmL_trivializationAt_self u.1 (tangentToModel (frameBasisVec u 0))]
  rfl

/-- **Sharp Theorem 13 (`div_g 𝒯 = (σ² n / (2 m²)) 𝒥`, Section 3.3, lines 837–849, with exact
mass scaling)**:
For any solution `f` of `SatisfiesMassShellFokkerPlanck g m σ f` (`m > 0`), combining the genuine
`(0, 2)`-tensor Ehlers divergence identity (`divBilin_fiberSecondMomentTensor`), unweighted
self-adjointness of `Δ^{\mathrm{ver}}_m` on `(U^m_{x₀} M, σ^m_{x₀})`
(`integral_massShellVerticalLaplacian_selfAdjoint`, with NO `m²` factor), and the eigenfunction
identity `Δ^{\mathrm{ver}}_m F^β = (n / m²) F^β` (`massShellVerticalLaplacian_linearCovector`)
gives:
1. `(div_g 𝒯^♭)_{x₀}(g♯ β) = ((σ² n) / (2 m²)) 𝒥_{x₀}^♭(β)` for every `β ∈ T^*_{x₀} M`, and
2. `(div_g 𝒯)_{x₀} = ((σ² n) / (2 m²)) 𝒥_{x₀}` as tangent vectors in `T_{x₀} M`,
proved with ZERO `hehlers_T` and ZERO `hself_adj` binders. -/
theorem div_energyMomentum_eq [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) {x₀ : M}
    (hne : Nonempty (RestrictedFrameFiber hg τ_or o x₀))
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x₀} (hb : IsOrthochronousFrame τ_or n x₀ b)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int1 : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hf_int2 : ∀ᶠ y in 𝓝 x₀, ∀ (α β : TangentSpace I y →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m y ↦ α v.1 * β v.1 * f ⟨y, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm y))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ f)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ f)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1)))
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩))
    (hG_int : ∀ (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (massShellGreenFlux m
        (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg hb hm w').1)) i) volume)
    (hdG_int : ∀ (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellGreenFlux m
        (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb hm w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg hb hm w').1)) i) w
        (Pi.single i 1)) volume)
    (hΔ_int : ∀ (u₀ : RestrictedFrameFiber hg τ_or o x₀) (β_E : E →L[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x₀ ↦
        massShellVerticalLaplacian m f (boostToMassShellFrame hm u₀ v) *
          β_E (tangentToModel v.1))
        (massShellHyperbolicMeasure hg τ_or hm x₀)) :
    (∀ β : TangentSpace I x₀ →L[ℝ] ℝ,
      energyMomentumDivCovector g (hg := hg) (τ_or := τ_or) hm f x₀
          ((g x₀).toBilinForm.metricSharp (g.nondegenerate x₀) β.toLinearMap) =
        ((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) *
          particleCurrentEval (hg := hg) (τ_or := τ_or) hm f x₀ β.toLinearMap) ∧
    energyMomentumDivVec g (hg := hg) (τ_or := τ_or) hm f x₀ =
      ((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) •
        particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int1 x₀ := by
  obtain ⟨u₀⟩ := hne
  let u_of : MassShellFiber τ_or m x₀ → RestrictedFrameBundle hg τ_or o :=
    boostToMassShellFrame hm u₀
  have hB_eval : ∀ᶠ y in 𝓝 x₀, ∀ u₁ u₂ : TangentSpace I y,
      energyMomentumCovTensor g (hg := hg) (τ_or := τ_or) hm f y u₁ u₂ =
        m⁻¹ * ∫ v : MassShellFiber τ_or m y,
          g y u₁ v.1 * g y u₂ v.1 * f ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y) := by
    filter_upwards [hf_int2] with y hy u₁ u₂
    exact energyMomentumCovTensor_apply g (hg := hg) (τ_or := τ_or) hm f hy u₁ u₂
  have hf_int2_x0 := mem_of_mem_nhds hf_int2
  have hehlers2 := divBilin_fiberSecondMomentTensor (hg := hg) (τ_or := τ_or) hm hB_eval
    (fun u₁ u₂ ↦ hf_int2_x0 (g x₀ u₁).toLinearMap (g x₀ u₂).toLinearMap)
    hU_dom_nhds hc_exp hΦ_c1 hΦ_dom
  have hz_eval : ∀ z₀_vec : TangentSpace I x₀,
      energyMomentumDivCovector g (hg := hg) (τ_or := τ_or) hm f x₀ z₀_vec =
        ((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) *
          particleCurrentEval (hg := hg) (τ_or := τ_or) hm f x₀ (g x₀ z₀_vec).toLinearMap := by
    intro z₀_vec
    let β_E : E →L[ℝ] ℝ :=
      (g x₀ z₀_vec).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀)
    let ψ_β : TotalSpace E (TangentSpace I (M := M)) → ℝ := fun p ↦ β_E (tangentToModel p.2)
    have hψ_val : ∀ z : TangentSpace I x₀, ψ_β ⟨x₀, z⟩ = g x₀ z₀_vec z := fun z ↦ by
      dsimp only [ψ_β, β_E, ContinuousLinearMap.comp_apply]
      rw [symmL_trivializationAt_self x₀ (tangentToModel z)]
      rfl
    have hψ_c2 : ContDiff ℝ 2 (fun z : E ↦ ψ_β ⟨x₀, z⟩) := β_E.contDiff
    have heig_v : ∀ v : MassShellFiber τ_or m x₀,
        massShellVerticalLaplacian m ψ_β (u_of v) =
          ((n : ℝ) / m ^ 2) * g x₀ z₀_vec v.1 := by
      intro v
      have h1 := massShellVerticalLaplacian_linearCovector m (u_of v) β_E
      change massShellVerticalLaplacian m (fun w ↦ β_E w.2) (u_of v) = _
      rw [h1]
      congr 1
      dsimp only [u_of]
      rw [boostToMassShellFrame_vel hm u₀ v]
      exact hψ_val v.1
    have hint_rhs : Integrable (fun v : MassShellFiber τ_or m x₀ ↦
        f ⟨x₀, v.1⟩ * massShellVerticalLaplacian m ψ_β (u_of v))
        (massShellHyperbolicMeasure hg τ_or hm x₀) := by
      refine ((hf_int1 x₀ (g x₀ z₀_vec).toLinearMap).const_mul ((n : ℝ) / m ^ 2)).congr
        (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [ContinuousLinearMap.coe_coe]
      rw [heig_v v]
      ring
    have hint_lhs : Integrable (fun v : MassShellFiber τ_or m x₀ ↦
        massShellVerticalLaplacian m f (u_of v) * ψ_β ⟨x₀, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x₀) := hΔ_int u₀ β_E
    have hsa := integral_massShellVerticalLaplacian_selfAdjoint hm hb u_of
      (fun v ↦ boostToMassShellFrame_fst hm u₀ v)
      (fun v ↦ boostToMassShellFrame_vel hm u₀ v)
      f ψ_β hf_c2 hψ_c2 (hG_int β_E) (hdG_int β_E) hint_lhs hint_rhs
    have hfp_rew :
        (fun v : MassShellFiber τ_or m x₀ ↦
          massShellGeodesicSprayDeriv g f ⟨x₀, v.1⟩ * g x₀ z₀_vec v.1) =
        fun v ↦ (σ ^ 2 / 2) * (massShellVerticalLaplacian m f (u_of v) * ψ_β ⟨x₀, v.1⟩) := by
      ext v
      have hpt_u : (⟨(u_of v).1, m • frameBasisVec (u_of v) 0⟩ :
          TotalSpace E (TangentSpace I (M := M))) = ⟨x₀, v.1⟩ := by
        dsimp only [u_of]; rw [boostToMassShellFrame_vel hm u₀ v]; rfl
      have hfp_v : massShellGeodesicSprayDeriv g f ⟨x₀, v.1⟩ =
          (σ ^ 2 / 2) * massShellVerticalLaplacian m f (u_of v) := by
        rw [← hpt_u]; exact hfp (u_of v)
      rw [hfp_v, hψ_val v.1]
      ring
    have hrhs_rew :
        (fun v : MassShellFiber τ_or m x₀ ↦
          f ⟨x₀, v.1⟩ * massShellVerticalLaplacian m ψ_β (u_of v)) =
        fun v ↦ ((n : ℝ) / m ^ 2) * ((g x₀ z₀_vec).toLinearMap v.1 * f ⟨x₀, v.1⟩) := by
      ext v
      rw [heig_v v]
      dsimp only [ContinuousLinearMap.coe_coe]
      ring
    rw [energyMomentumDivCovector, hehlers2.2 z₀_vec, hfp_rew, integral_const_mul, hsa,
      hrhs_rew, integral_const_mul, particleCurrentEval]
    ring
  refine ⟨fun β ↦ ?_, ?_⟩
  · let z_β := (g x₀).toBilinForm.metricSharp (g.nondegenerate x₀) β.toLinearMap
    rw [hz_eval z_β]
    have hlin_eq : (g x₀ z_β).toLinearMap = β.toLinearMap := by
      ext w
      exact LinearMap.BilinForm.apply_metricSharp_apply
        (g x₀).toBilinForm (g.nondegenerate x₀) β.toLinearMap w
    rw [hlin_eq]
  · rw [energyMomentumDivVec, particleCurrentVec, ← map_smul]
    congr 1
    ext z₀_vec
    rw [hz_eval z₀_vec]
    simp [particleCurrentCovector, LinearMap.smul_apply, smul_eq_mul]

/-- **Unit-mass specialization of Theorem 13 (`m = 1`, matching `main.tex:838` verbatim)**:
At `m = 1`, `(div_g 𝒯^♭)_{x₀}(g♯ β) = (σ² / 2) n 𝒥_{x₀}^♭(β)` and
`(div_g 𝒯)_{x₀} = ((σ² / 2) n) 𝒥_{x₀}`. -/
theorem div_energyMomentum_one_eq [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {σ : ℝ} {x₀ : M}
    (hne : Nonempty (RestrictedFrameFiber hg τ_or o x₀))
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x₀} (hb : IsOrthochronousFrame τ_or n x₀ b)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int1 : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or 1 x ↦ α v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or zero_lt_one x))
    (hf_int2 : ∀ᶠ y in 𝓝 x₀, ∀ (α β : TangentSpace I y →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or 1 y ↦ α v.1 * β v.1 * f ⟨y, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or zero_lt_one y))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g 1 σ f)
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom c_exp : ℝ} {k_deg : ℕ} (hc_exp : 0 < c_exp)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or 1 y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ f)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or 1 y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ f)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ k_deg * Real.exp (-c_exp * (-g y (τ_or y) v.1)))
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x₀, z⟩))
    (hG_int : ∀ (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (massShellGreenFlux 1
        (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb zero_lt_one w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg hb zero_lt_one w').1)) i)
        volume)
    (hdG_int : ∀ (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellGreenFlux 1
        (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg hb zero_lt_one w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg hb zero_lt_one w').1)) i) w
        (Pi.single i 1)) volume)
    (hΔ_int : ∀ (u₀ : RestrictedFrameFiber hg τ_or o x₀) (β_E : E →L[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or 1 x₀ ↦
        massShellVerticalLaplacian 1 f (boostToMassShellFrame zero_lt_one u₀ v) *
          β_E (tangentToModel v.1))
        (massShellHyperbolicMeasure hg τ_or zero_lt_one x₀)) :
    (∀ β : TangentSpace I x₀ →L[ℝ] ℝ,
      energyMomentumDivCovector g (hg := hg) (τ_or := τ_or) zero_lt_one f x₀
          ((g x₀).toBilinForm.metricSharp (g.nondegenerate x₀) β.toLinearMap) =
        ((σ ^ 2 / 2) * (n : ℝ)) *
          particleCurrentEval (hg := hg) (τ_or := τ_or) zero_lt_one f x₀ β.toLinearMap) ∧
    energyMomentumDivVec g (hg := hg) (τ_or := τ_or) zero_lt_one f x₀ =
      ((σ ^ 2 / 2) * (n : ℝ)) •
        particleCurrentVec g (hg := hg) (τ_or := τ_or) zero_lt_one f hf_int1 x₀ := by
  have h := div_energyMomentum_eq zero_lt_one hne hb f hf_int1 hf_int2 hfp hU_dom_nhds hc_exp
    hΦ_c1 hΦ_dom hf_c2 hG_int hdG_int hΔ_int
  have hscale : (σ ^ 2 * (n : ℝ)) / (2 * (1 : ℝ) ^ 2) = (σ ^ 2 / 2) * (n : ℝ) := by ring
  rw [hscale] at h
  exact h

/-- **Sharp Corollary 14 (`div_g(div_g 𝒯) = 0`, Section 3.3, lines 851–854)**:
Combining `div_energyMomentum_eq` (`div_g 𝒯 = (σ² n / (2 m²)) 𝒥` near `x₀`) with
`div_particleCurrent_eq_zero` (`MDiffAt (T% 𝒥) x₀` and `div_g 𝒥(x₀) = 0`) and
`spacetimeDivergence_smul_const` yields
`spacetimeDivergence g (energyMomentumDivVec g hm f) x₀ = 0` with ZERO oracle binders. -/
theorem div_div_energyMomentum_eq_zero [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m σ : ℝ} (hm : 0 < m) {x₀ : M}
    {V_nhds : Set M} (hV_open : IsOpen V_nhds) (hx₀_V : x₀ ∈ V_nhds)
    (hne : ∀ y ∈ V_nhds, Nonempty (RestrictedFrameFiber hg τ_or o y))
    {b_of : (y : M) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y}
    (hb_of : ∀ y ∈ V_nhds, IsOrthochronousFrame τ_or n y (b_of y))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int1 : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hf_int2 : ∀ (x : M) (α β : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m x ↦ α v.1 * β v.1 * f ⟨x, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (hfp : SatisfiesMassShellFokkerPlanck (hg := hg) (τ_or := τ_or) (o := o) g m σ f)
    {C_dom : M → ℝ} {c_exp : M → ℝ} {k_deg : M → ℕ} {U_dom : M → Set M}
    (hU_dom : ∀ y ∈ V_nhds, U_dom y ∈ 𝓝 y) (hc_exp : ∀ y ∈ V_nhds, 0 < c_exp y)
    (hΦ_c1 : ∀ y ∈ V_nhds, ∀ z ∈ U_dom y, ∀ v : MassShellFiber τ_or m z,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) y f)
        (extChartAt I y z, (trivializationAt E (TangentSpace I) y ⟨z, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ V_nhds, ∀ z ∈ U_dom y, ∀ v : MassShellFiber τ_or m z,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) y f)
          (extChartAt I y z, (trivializationAt E (TangentSpace I) y ⟨z, v.1⟩).2)‖ ≤
        C_dom y * (-g z (τ_or z) v.1) ^ (k_deg y) *
          Real.exp (-(c_exp y) * (-g z (τ_or z) v.1)))
    (hf_c2 : ∀ y ∈ V_nhds, ContDiff ℝ 2 (fun z : E ↦ f ⟨y, z⟩))
    (hW_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg (hb_of x₀ hx₀_V) hm w').1⟩) i) volume)
    (hdW_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x₀, (massShellCoordHomeomorph hg (hb_of x₀ hx₀_V) hm w').1⟩) i) w
      (Pi.single i 1)) volume)
    (hG_int : ∀ (y : M) (hy : y ∈ V_nhds) (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (massShellGreenFlux m
        (fun w' ↦ f ⟨y, (massShellCoordHomeomorph hg (hb_of y hy) hm w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg (hb_of y hy) hm w').1)) i)
        volume)
    (hdG_int : ∀ (y : M) (hy : y ∈ V_nhds) (β_E : E →L[ℝ] ℝ) (i : Fin n),
      Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellGreenFlux m
        (fun w' ↦ f ⟨y, (massShellCoordHomeomorph hg (hb_of y hy) hm w').1⟩)
        (fun w' ↦ β_E (tangentToModel (massShellCoordHomeomorph hg (hb_of y hy) hm w').1)) i) w
        (Pi.single i 1)) volume)
    (hΔ_int : ∀ y ∈ V_nhds, ∀ (u₀ : RestrictedFrameFiber hg τ_or o y) (β_E : E →L[ℝ] ℝ),
      Integrable (fun v : MassShellFiber τ_or m y ↦
        massShellVerticalLaplacian m f (boostToMassShellFrame hm u₀ v) *
          β_E (tangentToModel v.1))
        (massShellHyperbolicMeasure hg τ_or hm y)) :
    spacetimeDivergence g (energyMomentumDivVec g (hg := hg) (τ_or := τ_or) hm f) x₀ = 0 := by
  have hJ := div_particleCurrent_eq_zero hm (hne x₀ hx₀_V) (hb_of x₀ hx₀_V) f hf_int1 hfp
    (hU_dom x₀ hx₀_V) (hc_exp x₀ hx₀_V) (hΦ_c1 x₀ hx₀_V) (hΦ_dom x₀ hx₀_V)
    (hf_c2 x₀ hx₀_V) hW_int hdW_int
  let c_m : ℝ := (σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)
  have hdiv_ev :
      energyMomentumDivVec g (hg := hg) (τ_or := τ_or) hm f =ᶠ[𝓝 x₀]
        fun y ↦ c_m • particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int1 y := by
    filter_upwards [hV_open.mem_nhds hx₀_V] with y hy
    exact (div_energyMomentum_eq hm (hne y hy) (hb_of y hy)
      f hf_int1 (Filter.Eventually.of_forall fun z ↦ hf_int2 z) hfp
      (hU_dom y hy) (hc_exp y hy) (hΦ_c1 y hy) (hΦ_dom y hy) (hf_c2 y hy)
      (hG_int y hy) (hdG_int y hy) (hΔ_int y hy)).2
  have hsm_mdiff : MDiffAt
      (T% (fun y ↦ c_m • particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int1 y)) x₀ :=
    (mdifferentiableAt_const (c := c_m)).smul_section hJ.1
  have hdivT_mdiff : MDiffAt
      (T% (energyMomentumDivVec g (hg := hg) (τ_or := τ_or) hm f)) x₀ :=
    hsm_mdiff.congr_of_eventuallyEq
      (hdiv_ev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)
  have hconn_eq :
      g.leviCivitaConnection (energyMomentumDivVec g (hg := hg) (τ_or := τ_or) hm f) x₀ =
        g.leviCivitaConnection
          (fun y ↦ c_m • particleCurrentVec g (hg := hg) (τ_or := τ_or) hm f hf_int1 y) x₀ :=
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hdivT_mdiff hsm_mdiff univ_mem hdiv_ev
  rw [spacetimeDivergence_def, hconn_eq, ← spacetimeDivergence_def,
    spacetimeDivergence_smul_const g c_m _ x₀ hJ.1, hJ.2, mul_zero]

end RelativisticCurrents

end Papers.arxiv_2403_12270
