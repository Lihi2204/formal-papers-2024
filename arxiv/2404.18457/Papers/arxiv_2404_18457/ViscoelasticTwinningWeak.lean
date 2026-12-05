module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2404_18457.PeriodicOscillation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kelvin–Voigt Weak Solutions and Rankine–Hugoniot Jump Engine

Formalization of the Section 3.1 weak-solution engine of `arXiv:2404.18457` (Tzavaras):
- algebraic Hadamard jump condition across a hyperplane and Kelvin–Voigt Rankine–Hugoniot jump
  conditions (`rh1`–`rh3`, `kinemjump`, `steadysh`),
- orthogonal-splitting integration-by-parts helpers across a hyperplane `x · ν = 0`,
- genuine distributional weak solutions of the Kelvin–Voigt system (`vekv-coord`) on
  `(1, 2) × ℝ^d` and the master two-state weak-solution theorem (`isKelvinVoigtWeakSol_twoState`).
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

/-! ### 1. Hadamard Jump Condition and Rankine–Hugoniot System -/

/-- **Algebraic Hadamard Jump Lemma**: if `F_plus - F_minus` annihilates every vector orthogonal
to a unit normal `ν`, then `F_plus - F_minus = a ⊗ ν` with `a = (F_plus - F_minus) *ᵥ ν`. -/
theorem hadamard_jump_of_orthogonal {d : ℕ}
    {F_minus F_plus : Matrix (Fin d) (Fin d) ℝ} {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1)
    (hker : ∀ τ : EuclideanSpace ℝ (Fin d),
      inner ℝ τ ν = 0 → (F_plus - F_minus).mulVec τ.ofLp = 0) :
    F_plus - F_minus =
      Matrix.vecMulVec ((F_plus - F_minus).mulVec ν.ofLp) ν.ofLp := by
  have hmul : ∀ x : Fin d → ℝ,
      (F_plus - F_minus).mulVec x =
        (Matrix.vecMulVec ((F_plus - F_minus).mulVec ν.ofLp) ν.ofLp).mulVec x := fun x ↦ by
    set xe : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    set τ : EuclideanSpace ℝ (Fin d) := xe - (inner ℝ xe ν) • ν
    have hτ : inner ℝ τ ν = 0 := by simp [τ, inner_sub_left, inner_smul_left, hν]
    have hx : x = (inner ℝ xe ν) • ν.ofLp + τ.ofLp := by ext j; simp [xe, τ]
    conv_lhs => rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, hker τ hτ, add_zero]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, xe, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  ext i j
  simpa [Matrix.mulVec_single, mul_one] using congr_fun (hmul (Pi.single j 1)) i

/-- Matrix multiplication `x ↦ M *ᵥ x` on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_mulVec_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ M.mulVec x.ofLp) :=
  continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (EuclideanSpace.proj j).continuous

/-- Piecewise-linear deformation across the hyperplane `inner ℝ x ν = 0` is globally continuous
if and only if `F_plus - F_minus` has the Hadamard rank-one jump form `a ⊗ ν`. -/
theorem continuous_piecewise_linear_iff_hadamard {d : ℕ}
    (F_minus F_plus : Matrix (Fin d) (Fin d) ℝ) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      if inner ℝ x ν < 0 then F_minus.mulVec x.ofLp else F_plus.mulVec x.ofLp) ↔
      ∃ a : Fin d → ℝ, F_plus - F_minus = Matrix.vecMulVec a ν.ofLp := by
  have hcont_m := continuous_mulVec_ofLp F_minus
  constructor
  · intro hcont
    refine ⟨(F_plus - F_minus).mulVec ν.ofLp, hadamard_jump_of_orthogonal hν fun τ hτ ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦ τ - (((n : ℝ) + 1)⁻¹) • ν) atTop (𝓝 τ) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • ν) atTop (𝓝 ((0 : ℝ) • ν)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul tendsto_const_nhds
      simpa using tendsto_const_nhds.sub h0
    have hlim1 : Tendsto (fun n : ℕ ↦ F_minus.mulVec (τ - (((n : ℝ) + 1)⁻¹) • ν).ofLp)
        atTop (𝓝 (F_plus.mulVec τ.ofLp)) := by
      have h := (hcont.continuousAt (x := τ)).tendsto.comp htend
      simp only [Function.comp_def, hτ, lt_irrefl, ↓reduceIte] at h
      refine h.congr fun n ↦ ?_
      have hneg : inner ℝ (τ - (((n : ℝ) + 1)⁻¹) • ν) ν < 0 := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hτ, real_inner_self_eq_norm_sq,
          hν, one_pow, mul_one, zero_sub]
        exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
      simp [hneg]
    rw [Matrix.sub_mulVec,
      tendsto_nhds_unique hlim1 ((hcont_m.continuousAt (x := τ)).tendsto.comp htend), sub_self]
  · rintro ⟨a, ha⟩
    have hEq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        if inner ℝ x ν < 0 then F_minus.mulVec x.ofLp else F_plus.mulVec x.ofLp) =
        fun x i ↦ F_minus.mulVec x.ofLp i + max (inner ℝ x ν) 0 * a i := by
      ext x i
      have hF : F_plus = F_minus + Matrix.vecMulVec a ν.ofLp := by rw [← ha]; abel
      split_ifs with hx
      · simp [max_eq_right (le_of_lt hx)]
      · rw [hF, Matrix.add_mulVec, Pi.add_apply, max_eq_left (not_lt.mp hx)]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hEq]
    exact continuous_pi fun i ↦ ((continuous_apply i).comp hcont_m).add
      (((continuous_id.inner continuous_const).max continuous_const).mul continuous_const)

/-- The Kelvin–Voigt Rankine–Hugoniot jump system (`rh1`–`rh3`) across a hypersurface with unit
spatial normal `ν` and interfacial speed `s`. -/
def KelvinVoigtRH {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (F_minus F_plus G_minus G_plus : Matrix (Fin d) (Fin d) ℝ)
    (v_minus v_plus : Fin d → ℝ) : Prop :=
  (∀ i α, -s * (F_plus i α - F_minus i α) = ν.ofLp α * (v_plus i - v_minus i)) ∧
  (∀ i, -s * (v_plus i - v_minus i) =
    ∑ α, ν.ofLp α * ((DW F_plus i α + G_plus i α) - (DW F_minus i α + G_minus i α))) ∧
  (∀ i α β, ν.ofLp β * (F_plus i α - F_minus i α) -
    ν.ofLp α * (F_plus i β - F_minus i β) = 0)

@[simp] theorem kelvinVoigtRH_iff {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (ν : EuclideanSpace ℝ (Fin d))
    (F_minus F_plus G_minus G_plus : Matrix (Fin d) (Fin d) ℝ)
    (v_minus v_plus : Fin d → ℝ) :
    KelvinVoigtRH DW s ν F_minus F_plus G_minus G_plus v_minus v_plus ↔
      (∀ i α, -s * (F_plus i α - F_minus i α) = ν.ofLp α * (v_plus i - v_minus i)) ∧
      (∀ i, -s * (v_plus i - v_minus i) =
        ∑ α, ν.ofLp α * ((DW F_plus i α + G_plus i α) - (DW F_minus i α + G_minus i α))) ∧
      (∀ i α β, ν.ofLp β * (F_plus i α - F_minus i α) -
        ν.ofLp α * (F_plus i β - F_minus i β) = 0) := by rfl

/-- **Kinematic Jump Relations (`kinemjump`)**: the Rankine–Hugoniot conditions (`rh1`) and
(`rh3`) with `‖ν‖ = 1` imply `[F] = a ⊗ ν` and `[v] = -s a` with `a = [F] ν`. -/
theorem kelvinVoigtRH_kinematic_jump {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s : ℝ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {F_minus F_plus G_minus G_plus : Matrix (Fin d) (Fin d) ℝ}
    {v_minus v_plus : Fin d → ℝ}
    (hRH : KelvinVoigtRH DW s ν F_minus F_plus G_minus G_plus v_minus v_plus) :
    F_plus - F_minus = Matrix.vecMulVec ((F_plus - F_minus).mulVec ν.ofLp) ν.ofLp ∧
      v_plus - v_minus = (-s) • ((F_plus - F_minus).mulVec ν.ofLp) := by
  obtain ⟨h1, _, h3⟩ := (kelvinVoigtRH_iff ..).mp hRH
  have hν_sq : ∑ β : Fin d, ν.ofLp β * ν.ofLp β = 1 := by
    have h := real_inner_self_eq_norm_sq ν
    rw [hν, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, star_trivial] using h
  refine ⟨?_, ?_⟩
  · ext i α
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    calc F_plus i α - F_minus i α
        = (∑ β, ν.ofLp β * ν.ofLp β) * (F_plus i α - F_minus i α) := by rw [hν_sq, one_mul]
      _ = ∑ β, ν.ofLp β * (ν.ofLp β * (F_plus i α - F_minus i α)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ β, ν.ofLp β * (ν.ofLp α * (F_plus i β - F_minus i β)) :=
          Finset.sum_congr rfl fun β _ ↦ by rw [sub_eq_zero.mp (h3 i α β)]
      _ = (∑ β, (F_plus i β - F_minus i β) * ν.ofLp β) * ν.ofLp α := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  · ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.sub_apply]
    calc v_plus i - v_minus i
        = (∑ α, ν.ofLp α * ν.ofLp α) * (v_plus i - v_minus i) := by rw [hν_sq, one_mul]
      _ = ∑ α, ν.ofLp α * (ν.ofLp α * (v_plus i - v_minus i)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      _ = ∑ α, ν.ofLp α * (-s * (F_plus i α - F_minus i α)) :=
          Finset.sum_congr rfl fun α _ ↦ by rw [← h1 i α]
      _ = -s * ∑ α, (F_plus i α - F_minus i α) * ν.ofLp α := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- **Standing-Shock Equilibrium (`steadysh`)**: for a stationary interface (`s = 0`) with unit
normal `ν`, the Rankine–Hugoniot system holds if and only if `[v] = 0`, `[F] = a ⊗ ν`, and the
total-stress normal jump `[(DW(F) + G) ν] = 0`. -/
theorem kelvinVoigtRH_steady_iff {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {F_minus F_plus G_minus G_plus : Matrix (Fin d) (Fin d) ℝ}
    {v_minus v_plus : Fin d → ℝ} :
    KelvinVoigtRH DW 0 ν F_minus F_plus G_minus G_plus v_minus v_plus ↔
      v_plus = v_minus ∧
      (∃ a : Fin d → ℝ, F_plus - F_minus = Matrix.vecMulVec a ν.ofLp) ∧
      ((DW F_plus + G_plus) - (DW F_minus + G_minus)).mulVec ν.ofLp = 0 := by
  constructor
  · intro hRH
    obtain ⟨hF, hv⟩ := kelvinVoigtRH_kinematic_jump hν hRH
    obtain ⟨_, h2, _⟩ := (kelvinVoigtRH_iff ..).mp hRH
    rw [neg_zero, zero_smul] at hv
    refine ⟨sub_eq_zero.mp hv, ⟨(F_plus - F_minus).mulVec ν.ofLp, hF⟩, ?_⟩
    ext i
    have h2i := h2 i; simp only [neg_zero, zero_mul] at h2i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun α _ ↦ mul_comm _ _).trans h2i.symm
  · rintro ⟨hv, ⟨a, hF⟩, hT⟩
    rw [kelvinVoigtRH_iff]
    refine ⟨fun i α ↦ by simp [hv], fun i ↦ ?_, fun i α β ↦ ?_⟩
    · have hTi := congr_fun hT i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.add_apply,
        Pi.zero_apply] at hTi
      simp only [neg_zero, zero_mul]
      exact hTi.symm.trans (Finset.sum_congr rfl fun α _ ↦ mul_comm _ _)
    · have h1 := congr_fun (congr_fun hF i) α
      have h2 := congr_fun (congr_fun hF i) β
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h1 h2
      rw [h1, h2]; ring

/-! ### 2. Orthogonal-Splitting Integration-by-Parts Helpers -/

private noncomputable def orthoSplit {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun p := p.ofLp.1 • u + p.ofLp.2.1
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]; abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
      Submodule.coe_smul, RingHom.id_apply, smul_add]
  invFun x := WithLp.toLp 2 (inner ℝ x u, ⟨x - (inner ℝ x u) • u, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]⟩)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    have horth : inner ℝ (p.ofLp.2 : EuclideanSpace ℝ (Fin d)) u = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp p.ofLp.2.2
    ext1
    · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, horth, add_zero]
    · ext1
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, horth, add_zero, add_sub_cancel_left]
  right_inv x := by simp only [add_sub_cancel]
  norm_map' p := by
    have horth : inner ℝ (p.ofLp.1 • u) (p.ofLp.2 : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp p.ofLp.2.2, mul_zero]
    have hnorm_p : ‖p‖ ^ 2 = p.ofLp.1 ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq p, WithLp.prod_inner_apply]; simp [sq]
    have hsq : ‖p.ofLp.1 • u + (p.ofLp.2 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs,
        sq_abs, hnorm_p]; rfl
    change ‖p.ofLp.1 • u + (p.ofLp.2 : EuclideanSpace ℝ (Fin d))‖ = ‖p‖
    nlinarith [norm_nonneg (p.ofLp.1 • u + (p.ofLp.2 : EuclideanSpace ℝ (Fin d))), norm_nonneg p]

private noncomputable def orthoSplitME {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    (ℝ × (ℝ ∙ u)ᗮ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ u)ᗮ)).trans (orthoSplit u hu).toMeasurableEquiv

private lemma measurePreserving_orthoSplitME {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) : MeasurePreserving (orthoSplitME u hu) (volume.prod volume) volume :=
  (orthoSplit u hu).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ((ℝ ∙ u)ᗮ))

private lemma hasCompactSupport_fderiv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} (hsupp : HasCompactSupport ψ) (v : E) :
    HasCompactSupport (fun x ↦ fderiv ℝ ψ x v) :=
  (hsupp.fderiv ℝ).mono fun _ hx h0 ↦ hx (by simp [h0])

private lemma integrable_bdd_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hg.norm.const_mul C).mono' (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  change ‖f x * g x‖ ≤ C * ‖g x‖
  rw [norm_mul, Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma hasCompactSupport_slice_line {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : HasCompactSupport ψ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ) :
    HasCompactSupport (fun s : ℝ ↦ ψ (s • u + y.1)) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun s hs ↦ ?_
  have hmem : ‖s • u + y.1‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport ψ hs)
  have horth : inner ℝ (s • u) (y.1 : EuclideanSpace ℝ (Fin d)) = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp y.2, mul_zero]
  have hs_le : |s| ≤ ‖s • u + y.1‖ := by
    have hsq : |s| ^ 2 ≤ ‖s • u + y.1‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs]
      nlinarith [sq_nonneg ‖y.1‖]
    nlinarith [abs_nonneg s, norm_nonneg (s • u + y.1)]
  exact abs_le.mp (le_trans hs_le hmem)

private lemma contDiff_slice_line {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (u : EuclideanSpace ℝ (Fin d)) (y : (ℝ ∙ u)ᗮ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ ψ (s • u + y.1)) :=
  hψ.comp ((ContDiff.smul contDiff_id contDiff_const).add contDiff_const)

private lemma deriv_slice_line {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (u : EuclideanSpace ℝ (Fin d)) (y : (ℝ ∙ u)ᗮ) (s : ℝ) :
    deriv (fun r : ℝ ↦ ψ (r • u + y.1)) s = fderiv ℝ ψ (s • u + y.1) u :=
  ((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    (by simpa using ((hasDerivAt_id s).smul_const u).add_const y.1)).deriv

private lemma integrable_bdd_mul_fderiv {d : ℕ} {ν w : EuclideanSpace ℝ (Fin d)}
    {h : ℝ → ℝ} (hh_meas : Measurable h) (h_bdd : ∃ C, ∀ s, |h s| ≤ C)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ h (inner ℝ x ν) * fderiv ℝ ψ x w) volume := by
  obtain ⟨C, hC⟩ := h_bdd
  exact integrable_bdd_mul_integrable
    (hh_meas.comp (continuous_id.inner continuous_const).measurable).aestronglyMeasurable
    C (.of_forall fun x ↦ hC _)
    (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp w))

/-- Along any vector `w` orthogonal to `ν`, `∫ h(x · ν) ∂_w ψ(x) dx = 0`. -/
private lemma integral_mul_fderiv_eq_zero_of_ortho {d : ℕ}
    {ν w : EuclideanSpace ℝ (Fin d)} (hwν : inner ℝ w ν = 0)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (h_bdd : ∃ C, ∀ s, |h s| ≤ C)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    ∫ x : EuclideanSpace ℝ (Fin d), h (inner ℝ x ν) * fderiv ℝ ψ x w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have huν : inner ℝ u ν = 0 := by rw [inner_smul_left, RCLike.conj_to_real, hwν, mul_zero]
    have hpull : (fun x : EuclideanSpace ℝ (Fin d) ↦ h (inner ℝ x ν) * fderiv ℝ ψ x w) =
        fun x ↦ ‖w‖ * (h (inner ℝ x ν) * fderiv ℝ ψ x u) := by
      ext x
      have hw_eq : w = ‖w‖ • u := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      conv_lhs => rw [hw_eq]
      rw [map_smul, smul_eq_mul]; ring
    rw [hpull, integral_const_mul]
    have hmp := measurePreserving_orthoSplitME u hu
    have hint_P : Integrable (fun p : ℝ × (ℝ ∙ u)ᗮ ↦
        h (inner ℝ (orthoSplitME u hu p) ν) * fderiv ℝ ψ (orthoSplitME u hu p) u)
        (volume.prod volume) := by
      simpa [Function.comp_def] using hmp.integrable_comp_of_integrable
        (integrable_bdd_mul_fderiv (ν := ν) (w := u) hh_meas h_bdd hψ hsupp)
    rw [← hmp.integral_comp' (g := fun x ↦ h (inner ℝ x ν) * fderiv ℝ ψ x u),
      integral_prod_symm _ hint_P]
    suffices h0 : ∫ y : (ℝ ∙ u)ᗮ, ∫ s : ℝ,
        h (inner ℝ (orthoSplitME u hu (s, y)) ν) * fderiv ℝ ψ (orthoSplitME u hu (s, y)) u = 0 by
      rw [h0, mul_zero]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_); dsimp only [Pi.zero_apply]
    have hinner : ∀ s : ℝ, inner ℝ (orthoSplitME u hu (s, y)) ν = inner ℝ y.1 ν := fun s ↦ by
      change inner ℝ (s • u + y.1) ν = inner ℝ y.1 ν
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, huν, mul_zero, zero_add]
    have hderiv : ∀ s : ℝ, fderiv ℝ ψ (orthoSplitME u hu (s, y)) u =
        deriv (fun r : ℝ ↦ ψ (r • u + y.1)) s := fun s ↦ (deriv_slice_line hψ u y s).symm
    simp_rw [hinner, hderiv, integral_const_mul]
    rw [integral_deriv_eq_zero_of_hasCompactSupport (contDiff_slice_line hψ u y)
      (hasCompactSupport_slice_line hsupp hu y), mul_zero]

/-- Normal-direction IBP on `ℝ^d` reducing to 1D IBP along `ν`. -/
private lemma integral_mul_partial_of_1d_ibp {d : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {P g_step : ℝ → ℝ} (hP_cont : Continuous P) (hg_meas : Measurable g_step)
    (hg_bdd : ∃ C, ∀ s, |g_step s| ≤ C)
    (hibp : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ s : ℝ, P s * deriv φ s = -∫ s : ℝ, g_step s * φ s)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (α : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        P (inner ℝ x ν) * fderiv ℝ ψ x (EuclideanSpace.single α 1) =
      -∫ x : EuclideanSpace ℝ (Fin d), (g_step (inner ℝ x ν) * ν.ofLp α) * ψ x := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single α 1
  set w : EuclideanSpace ℝ (Fin d) := e - (ν.ofLp α) • ν
  have hν2 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hwν : inner ℝ w ν = 0 := by
    simp [w, e, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left, hν]
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set Pcut : ℝ → ℝ := fun s ↦ if |s| ≤ R then P s else 0
  have hPcut_bdd : ∃ C, ∀ s, |Pcut s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hP_cont.continuousOn
    refine ⟨max C 0, fun s ↦ ?_⟩; dsimp only [Pcut]; split_ifs with hs
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC s (abs_le.mp hs)) (le_max_left _ _)
    · simp
  have hw_zero : ∫ x : EuclideanSpace ℝ (Fin d), P (inner ℝ x ν) * fderiv ℝ ψ x w = 0 := by
    have heq : ∀ x, P (inner ℝ x ν) * fderiv ℝ ψ x w = Pcut (inner ℝ x ν) * fderiv ℝ ψ x w := by
      intro x; by_cases hx : x ∈ tsupport ψ
      · have hle : |inner ℝ x ν| ≤ R := calc
          |inner ℝ x ν| ≤ ‖x‖ * ‖ν‖ := abs_real_inner_le_norm x ν
          _ = ‖x‖ := by rw [hν, mul_one]
          _ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        simp [Pcut, hle]
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
    simp_rw [heq]
    exact integral_mul_fderiv_eq_zero_of_ortho hwν
      (Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable)
        hP_cont.measurable measurable_const) hPcut_bdd hψ hsupp
  have hint_P : ∀ v : EuclideanSpace ℝ (Fin d), Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ P (inner ℝ x ν) * fderiv ℝ ψ x v) volume := fun v ↦
    ((hP_cont.comp (continuous_id.inner continuous_const)).mul
      ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp v).mul_left
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin d), P (inner ℝ x ν) * fderiv ℝ ψ x e =
      (ν.ofLp α) * ∫ x : EuclideanSpace ℝ (Fin d), P (inner ℝ x ν) * fderiv ℝ ψ x ν := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ P (inner ℝ x ν) * fderiv ℝ ψ x e) =
        fun x ↦ (ν.ofLp α) * (P (inner ℝ x ν) * fderiv ℝ ψ x ν) +
          P (inner ℝ x ν) * fderiv ℝ ψ x w := by
      ext x; have he : e = (ν.ofLp α) • ν + w := by simp [w]
      conv_lhs => rw [he]
      rw [map_add, map_smul, smul_eq_mul]; ring
    rw [hfn, integral_add ((hint_P ν).const_mul _) (hint_P w), hw_zero, add_zero,
      integral_const_mul]
  rw [hsplit]
  have hmp := measurePreserving_orthoSplitME ν hν
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g_step (inner ℝ x ν) * ψ x)
      volume :=
    integrable_bdd_mul_integrable
      (hg_meas.comp (continuous_id.inner continuous_const).measurable).aestronglyMeasurable
      Cg (.of_forall fun x ↦ hCg _) (hψ.continuous.integrable_of_hasCompactSupport hsupp)
  have hint_P' : Integrable (fun p : ℝ × (ℝ ∙ ν)ᗮ ↦
      P (inner ℝ (orthoSplitME ν hν p) ν) * fderiv ℝ ψ (orthoSplitME ν hν p) ν)
      (volume.prod volume) := by
    simpa [Function.comp_def] using hmp.integrable_comp_of_integrable (hint_P ν)
  have hint_g' : Integrable (fun p : ℝ × (ℝ ∙ ν)ᗮ ↦
      g_step (inner ℝ (orthoSplitME ν hν p) ν) * ψ (orthoSplitME ν hν p))
      (volume.prod volume) := by
    simpa [Function.comp_def] using hmp.integrable_comp_of_integrable hint_g
  have hL : ∫ x : EuclideanSpace ℝ (Fin d), P (inner ℝ x ν) * fderiv ℝ ψ x ν =
      -∫ x : EuclideanSpace ℝ (Fin d), g_step (inner ℝ x ν) * ψ x := by
    rw [← hmp.integral_comp' (g := fun x ↦ P (inner ℝ x ν) * fderiv ℝ ψ x ν),
      ← hmp.integral_comp' (g := fun x ↦ g_step (inner ℝ x ν) * ψ x),
      integral_prod_symm _ hint_P', integral_prod_symm _ hint_g', ← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hinner : ∀ s : ℝ, inner ℝ (orthoSplitME ν hν (s, y)) ν = s := fun s ↦ by
      change inner ℝ (s • ν + y.1) ν = s
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hν2, mul_one,
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp y.2, add_zero]
    have hderiv : ∀ s : ℝ, fderiv ℝ ψ (orthoSplitME ν hν (s, y)) ν =
        deriv (fun r : ℝ ↦ ψ (r • ν + y.1)) s := fun s ↦ (deriv_slice_line hψ ν y s).symm
    have hψeq : ∀ s : ℝ, ψ (orthoSplitME ν hν (s, y)) = ψ (s • ν + y.1) := fun _ ↦ rfl
    simp_rw [hinner, hderiv, hψeq]
    exact hibp (contDiff_slice_line hψ ν y) (hasCompactSupport_slice_line hsupp hν y)
  rw [hL]
  have hR' : (fun x : EuclideanSpace ℝ (Fin d) ↦ (g_step (inner ℝ x ν) * ν.ofLp α) * ψ x) =
      fun x ↦ ν.ofLp α * (g_step (inner ℝ x ν) * ψ x) := by ext x; ring
  rw [hR', integral_const_mul]; ring

private lemma ibp_1d_id {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ s : ℝ, s * deriv φ s = -∫ s : ℝ, φ s := by
  have h := integral_periodicPrimitive_mul_deriv (θ := 1 / 2) (by norm_num) (by norm_num)
    one_pos 1 1 hφ hsupp
  have hp : ∀ y : ℝ, periodicPrimitive (1 / 2) 1 1 y = y := fun y ↦ by
    rw [periodicPrimitive_apply]
    have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    split_ifs <;> [ (conv_rhs => rw [hy]); (conv_rhs => rw [hy]) ] <;> ring
  have hs : ∀ y : ℝ, periodicStep (1 / 2) 1 1 y = 1 := fun y ↦ by simp [periodicStep_apply]
  simpa only [one_mul, inv_one, hp, hs] using h

/-- 1-D integration by parts for the positive-part ramp `s ↦ max s 0` against `C¹_c` tests. -/
theorem ibp_1d_posPart {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ s : ℝ, (if s < 0 then (0 : ℝ) else s) * deriv φ s =
      -∫ s : ℝ, (if s < 0 then (0 : ℝ) else 1) * φ s := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1
  have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hM : R < M := lt_of_le_of_lt (le_max_left R 0) (by dsimp [M]; linarith)
  have hφ0 : ∀ x : ℝ, R < |x| → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have : |x| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR (subset_tsupport φ hne)
    linarith
  have hdφ0 : ∀ x : ℝ, M < x → deriv φ x = 0 := fun x hx ↦ by
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hφ0 y (by rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]; linarith [mem_Ioi.mp hy])
    simpa using hev.deriv_eq
  have hL : ∫ s : ℝ, (if s < 0 then (0 : ℝ) else s) * deriv φ s =
      ∫ s in (0 : ℝ)..M, s * deriv φ s := by
    rw [intervalIntegral.integral_of_le (le_of_lt hM0), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 M
    · simp [hs, not_lt.mpr (le_of_lt hs.1)]
    · simp only [Set.indicator_of_notMem hs]
      rcases lt_or_ge s 0 with hneg | hnn
      · simp [hneg]
      · rcases eq_or_lt_of_le hnn with rfl | hpos
        · simp
        · simp [hdφ0 s (by by_contra hle; exact hs ⟨hpos, not_lt.mp hle⟩)]
  have hR' : ∫ s : ℝ, (if s < 0 then (0 : ℝ) else 1) * φ s = ∫ s in (0 : ℝ)..M, φ s := by
    rw [intervalIntegral.integral_of_le (le_of_lt hM0), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ (0 : ℝ) by simp [ae_iff]] with s hs0
    by_cases hs : s ∈ Ioc 0 M
    · simp [hs, not_lt.mpr (le_of_lt hs.1)]
    · simp only [Set.indicator_of_notMem hs]
      rcases lt_or_ge s 0 with hneg | hnn
      · simp [hneg]
      · have hgt : M < s := by by_contra hle; exact hs ⟨lt_of_le_of_ne hnn hs0.symm, not_lt.mp hle⟩
        simp [hφ0 s (by rw [abs_of_pos (by linarith)]; linarith)]
  rw [hL, hR']
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := M)
    (u := id) (u' := fun _ ↦ 1) (v := φ) (v' := deriv φ)
    continuousOn_id hφ.continuous.continuousOn
    (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ (hφ.differentiable one_ne_zero s).hasDerivAt)
    intervalIntegrable_const ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [id_eq, hφ0 M (by rw [abs_of_pos hM0]; exact hM), mul_zero, zero_mul, sub_self,
    one_mul] at hibp
  linarith

private lemma integral_partial_eq_zero {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (α : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ ψ x (EuclideanSpace.single α 1) = 0 := by
  have he : ‖(EuclideanSpace.single α (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simpa using integral_mul_partial_of_1d_ibp he (P := fun _ ↦ (1 : ℝ)) (g_step := fun _ ↦ (0 : ℝ))
    continuous_const measurable_const ⟨0, fun _ ↦ by norm_num⟩
    (fun h1 h2 ↦ by simpa using integral_deriv_eq_zero_of_hasCompactSupport h1 h2) hψ hsupp α

private lemma integral_linear_mul_partial {d : ℕ} (F_0 : Matrix (Fin d) (Fin d) ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (i α : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        F_0.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1) =
      -∫ x : EuclideanSpace ℝ (Fin d), F_0 i α * ψ x := by
  have hexp : ∀ x : EuclideanSpace ℝ (Fin d),
      F_0.mulVec x.ofLp i =
        ∑ β : Fin d, F_0 i β * inner ℝ x (EuclideanSpace.single β (1 : ℝ)) := fun x ↦ by
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_single_right]
  have hterm : ∀ β : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d),
          (F_0 i β * inner ℝ x (EuclideanSpace.single β (1 : ℝ))) *
            fderiv ℝ ψ x (EuclideanSpace.single α 1) =
        -∫ x : EuclideanSpace ℝ (Fin d),
          (F_0 i β * (EuclideanSpace.single β (1 : ℝ)).ofLp α) * ψ x := fun β ↦ by
    set eβ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single β 1
    have hibp := integral_mul_partial_of_1d_ibp (ν := eβ) (by simp [eβ])
      (P := id) (g_step := fun _ ↦ (1 : ℝ)) continuous_id measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ (fun h1 h2 ↦ by simpa using ibp_1d_id h1 h2) hψ hsupp α
    rw [show (fun x ↦ (F_0 i β * inner ℝ x eβ) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) =
        fun x ↦ F_0 i β * (id (inner ℝ x eβ) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) from
        funext fun x ↦ by simp [mul_assoc],
      show (fun x ↦ (F_0 i β * eβ.ofLp α) * ψ x) = fun x ↦ F_0 i β * ((1 * eβ.ofLp α) * ψ x) from
        funext fun x ↦ by ring,
      integral_const_mul, integral_const_mul, hibp]; ring
  have hint_β : ∀ β : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (F_0 i β * inner ℝ x (EuclideanSpace.single β (1 : ℝ))) *
        fderiv ℝ ψ x (EuclideanSpace.single α 1)) volume := fun β ↦
    ((continuous_const.mul (continuous_id.inner continuous_const)).mul
      ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp _).mul_left
  calc ∫ x : EuclideanSpace ℝ (Fin d),
          F_0.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1)
      = ∫ x : EuclideanSpace ℝ (Fin d),
          ∑ β : Fin d, (F_0 i β * inner ℝ x (EuclideanSpace.single β (1 : ℝ))) *
            fderiv ℝ ψ x (EuclideanSpace.single α 1) :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hexp x, Finset.sum_mul])
    _ = ∑ β : Fin d, -∫ x : EuclideanSpace ℝ (Fin d),
          (F_0 i β * (EuclideanSpace.single β (1 : ℝ)).ofLp α) * ψ x := by
          rw [integral_finsetSum Finset.univ fun β _ ↦ hint_β β]
          exact Finset.sum_congr rfl fun β _ ↦ hterm β
    _ = -∫ x : EuclideanSpace ℝ (Fin d), F_0 i α * ψ x := by
          rw [Finset.sum_neg_distrib]; congr 1
          have hsingle : ∀ β : Fin d,
              (∫ x : EuclideanSpace ℝ (Fin d),
                (F_0 i β * (EuclideanSpace.single β (1 : ℝ)).ofLp α) * ψ x) =
              if β = α then (∫ x : EuclideanSpace ℝ (Fin d), F_0 i α * ψ x) else 0 := fun β ↦ by
            by_cases h : β = α
            · subst h; simp [EuclideanSpace.single]
            · simp [EuclideanSpace.single, h, Ne.symm h]
          simp_rw [hsingle]; rw [Finset.sum_ite_eq' Finset.univ α]; simp

private lemma kv_prod_ord {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume) :
    ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), f p =
      ∫ t in Ioo (1 : ℝ) 2, ∫ x : EuclideanSpace ℝ (Fin d), f (t, x) := by
  have hf' : IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Set.univ) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using hf
  rw [Measure.volume_eq_prod, setIntegral_prod _ hf']; simp_rw [setIntegral_univ]

private lemma kv_prod_swap {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume) :
    ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), f p =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ t in Ioo (1 : ℝ) 2, f (t, x) := by
  have hf' : Integrable f ((volume.restrict (Ioo (1 : ℝ) 2)).prod volume) := by
    have h1 : Integrable f ((volume.restrict (Ioo (1 : ℝ) 2)).prod (volume.restrict Set.univ)) := by
      rw [Measure.prod_restrict]; simpa [IntegrableOn, Measure.volume_eq_prod] using hf
    simpa [Measure.restrict_univ] using h1
  rw [kv_prod_ord hf]; exact integral_integral_swap hf'

private lemma test_time_integral_eq {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Set.univ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioo (1 : ℝ) 2, f t * φ (t, x) = ∫ t : ℝ, f t * φ (t, x) := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (1 : ℝ) 2
  · simp [ht]
  · simp [ht, show φ (t, x) = 0 by by_contra hne; exact ht (hsub (subset_tsupport φ hne)).1]

private lemma test_time_deriv_integral_eq {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hsub : tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Set.univ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioo (1 : ℝ) 2, f t * deriv (fun s ↦ φ (s, x)) t =
      ∫ t : ℝ, f t * deriv (fun s ↦ φ (s, x)) t := by
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (1 : ℝ) 2
  · simp [ht]
  · have h0 : deriv (fun s ↦ φ (s, x)) t = 0 := by
      have hnhds : {s : ℝ | (s, x) ∈ (tsupport φ)ᶜ} ∈ 𝓝 t :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ ht (hsub h).1)
      have hev : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hnhds] with s hs; exact image_eq_zero_of_notMem_tsupport hs
      simpa using hev.deriv_eq
    simp [ht, h0]

private lemma partial_t_eq_fderiv {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) :=
  funext fun p ↦ ((hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma partial_x_eq_fderiv {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (α : Fin d) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) =
      fun p ↦ fderiv ℝ φ p (0, EuclideanSpace.single α 1) := by
  ext p
  have hcomp : HasFDerivAt (fun x ↦ φ (p.1, x))
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) p.2 :=
    (hφ.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [hcomp.fderiv]; rfl

private lemma integral_twoState_div_eq_zero {d : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} {M_minus M_plus : Matrix (Fin d) (Fin d) ℝ}
    (hjump : (M_plus - M_minus).mulVec ν.ofLp = 0)
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ s, |h s| ≤ C)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ α : Fin d, (M_minus i α + (M_plus i α - M_minus i α) * h (inner ℝ x ν)) *
        fderiv ℝ ψ x (EuclideanSpace.single α 1) = 0 := by
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun α ↦ M_plus i α - M_minus i α)
  have hwν : inner ℝ w ν = 0 := by
    have hi := congr_fun hjump i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.zero_apply] at hi
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial, w]
    exact (Finset.sum_congr rfl fun α _ ↦ mul_comm _ _).trans hi
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ α : Fin d, (M_minus i α + (M_plus i α - M_minus i α) * h (inner ℝ x ν)) *
        fderiv ℝ ψ x (EuclideanSpace.single α 1) =
      (∑ α : Fin d, M_minus i α * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
        h (inner ℝ x ν) * fderiv ℝ ψ x w := fun x ↦ by
    have hw_sum : w = ∑ α : Fin d, (M_plus i α - M_minus i α) • EuclideanSpace.single α 1 := by
      ext α; simp [w, EuclideanSpace.single, Pi.single_apply]
    have hlin : fderiv ℝ ψ x w =
        ∑ α : Fin d, (M_plus i α - M_minus i α) * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by
      conv_lhs => rw [hw_sum]; simp only [map_sum, map_smul, smul_eq_mul]
    rw [hlin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hint_m : ∀ α : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      M_minus i α * fderiv ℝ ψ x (EuclideanSpace.single α 1)) volume := fun α ↦
    (continuous_const.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp _).mul_left
  simp_rw [hrew]
  rw [integral_add (integrable_finsetSum Finset.univ fun α _ ↦ hint_m α)
      (integrable_bdd_mul_fderiv hh_meas hh_bdd hψ hsupp),
    integral_mul_fderiv_eq_zero_of_ortho hwν hh_meas hh_bdd hψ hsupp, add_zero,
    integral_finsetSum Finset.univ fun α _ ↦ hint_m α]
  exact Finset.sum_eq_zero fun α _ ↦ by
    rw [integral_const_mul, integral_partial_eq_zero hψ hsupp α, mul_zero]

private lemma integral_twoState_curl_eq_zero {d : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} {F_minus : Matrix (Fin d) (Fin d) ℝ} {a : Fin d → ℝ}
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ s, |h s| ≤ C)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (i α β : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      ((F_minus i α + a i * ν.ofLp α * h (inner ℝ x ν)) *
          fderiv ℝ ψ x (EuclideanSpace.single β 1) -
        (F_minus i β + a i * ν.ofLp β * h (inner ℝ x ν)) *
          fderiv ℝ ψ x (EuclideanSpace.single α 1)) = 0 := by
  set w : EuclideanSpace ℝ (Fin d) :=
    (ν.ofLp α) • EuclideanSpace.single β 1 - (ν.ofLp β) • EuclideanSpace.single α 1
  have hwν : inner ℝ w ν = 0 := by
    simp [w, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      (F_minus i α + a i * ν.ofLp α * h (inner ℝ x ν)) *
          fderiv ℝ ψ x (EuclideanSpace.single β 1) -
        (F_minus i β + a i * ν.ofLp β * h (inner ℝ x ν)) *
          fderiv ℝ ψ x (EuclideanSpace.single α 1) =
      (F_minus i α * fderiv ℝ ψ x (EuclideanSpace.single β 1) -
        F_minus i β * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
        a i * (h (inner ℝ x ν) * fderiv ℝ ψ x w) := fun x ↦ by
    have : fderiv ℝ ψ x w = ν.ofLp α * fderiv ℝ ψ x (EuclideanSpace.single β 1) -
        ν.ofLp β * fderiv ℝ ψ x (EuclideanSpace.single α 1) := by simp [w]
    rw [this]; ring
  have hint_c : ∀ c : ℝ, ∀ γ : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      c * fderiv ℝ ψ x (EuclideanSpace.single γ 1)) volume := fun c γ ↦
    (continuous_const.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp _).mul_left
  have hi_sub : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      F_minus i α * fderiv ℝ ψ x (EuclideanSpace.single β 1) -
        F_minus i β * fderiv ℝ ψ x (EuclideanSpace.single α 1)) volume :=
    (hint_c (F_minus i α) β).sub (hint_c (F_minus i β) α)
  simp_rw [hrew]
  rw [integral_add hi_sub ((integrable_bdd_mul_fderiv hh_meas hh_bdd hψ hsupp).const_mul (a i)),
    integral_sub (hint_c _ _) (hint_c _ _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_partial_eq_zero hψ hsupp β, integral_partial_eq_zero hψ hsupp α,
    integral_mul_fderiv_eq_zero_of_ortho hwν hh_meas hh_bdd hψ hsupp]
  ring

/-! ### 3. Weak Solutions of Kelvin–Voigt Viscoelasticity and Master Two-State Engine -/

/-- Genuine distributional weak solution predicate for the Kelvin–Voigt viscoelasticity system
(`vekv-coord`) on `(1, 2) × ℝ^d`, including the weak gradient relation `G = ∇v`. -/
def IsKelvinVoigtWeakSol {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (G : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Set.univ →
    (∀ i α, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (F p i α * deriv (fun t ↦ φ (t, p.2)) p.1 -
        v p i * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
    (∀ i, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (v p i * deriv (fun t ↦ φ (t, p.2)) p.1 -
        ∑ α, (DW (F p) i α + G p i α) *
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
    (∀ i α β, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (F p i α * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single β 1) -
        F p i β * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
    (∀ i α, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (v p i * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1) +
        G p i α * φ p) = 0)

@[simp] theorem isKelvinVoigtWeakSol_iff {d : ℕ}
    (DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (G : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsKelvinVoigtWeakSol DW F v G ↔
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (1 : ℝ) 2 ×ˢ Set.univ →
        (∀ i α, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (F p i α * deriv (fun t ↦ φ (t, p.2)) p.1 -
            v p i * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
        (∀ i, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (v p i * deriv (fun t ↦ φ (t, p.2)) p.1 -
            ∑ α, (DW (F p) i α + G p i α) *
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
        (∀ i α β, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (F p i α * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single β 1) -
            F p i β * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) = 0) ∧
        (∀ i α, ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (v p i * fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1) +
            G p i α * φ p) = 0) := by rfl

/-- Unified two-state weak-solution engine subsuming uniform shear, steady twinning, dynamic
single-interface twinning, and interlaced periodic twinning. -/
theorem isKelvinVoigtWeakSol_twoState {d : ℕ}
    {DW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (G_minus H_minus : Matrix (Fin d) (Fin d) ℝ) (aG aH : Fin d → ℝ)
    (ν : EuclideanSpace ℝ (Fin d)) {P h : ℝ → ℝ}
    (hP_cont : Continuous P) (hh_meas : Measurable h) (hh_01 : ∀ s, h s = 0 ∨ h s = 1)
    (hP_ibp : aG = 0 ∨ (‖ν‖ = 1 ∧ ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ s : ℝ, P s * deriv φ s = -∫ s : ℝ, h s * φ s))
    (hjump : ∀ t ∈ Icc (1 : ℝ) 2,
      ((DW (t • (G_minus + Matrix.vecMulVec aG ν.ofLp) +
          (H_minus + Matrix.vecMulVec aH ν.ofLp)) + (G_minus + Matrix.vecMulVec aG ν.ofLp)) -
        (DW (t • G_minus + H_minus) + G_minus)).mulVec ν.ofLp = 0)
    (hDW_m : ContinuousOn (fun t : ℝ ↦ DW (t • G_minus + H_minus)) (Icc 1 2))
    (hDW_p : ContinuousOn (fun t : ℝ ↦
      DW (t • (G_minus + Matrix.vecMulVec aG ν.ofLp) + (H_minus + Matrix.vecMulVec aH ν.ofLp)))
      (Icc 1 2)) :
    IsKelvinVoigtWeakSol DW
      (fun p ↦ p.1 • (G_minus + h (inner ℝ p.2 ν) • Matrix.vecMulVec aG ν.ofLp) +
        (H_minus + h (inner ℝ p.2 ν) • Matrix.vecMulVec aH ν.ofLp))
      (fun p i ↦ G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i)
      (fun p ↦ G_minus + h (inner ℝ p.2 ν) • Matrix.vecMulVec aG ν.ofLp) := by
  set DG : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec aG ν.ofLp
  set DH : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec aH ν.ofLp
  have hh_le1 : ∀ s, |h s| ≤ 1 := fun s ↦ by rcases hh_01 s with hs | hs <;> simp [hs]
  have hh_bdd : ∃ C, ∀ s, |h s| ≤ C := ⟨1, hh_le1⟩
  rw [isKelvinVoigtWeakSol_iff]
  intro φ hφ hsupp hsub
  have hts : ∀ x, ContDiff ℝ 1 (fun t : ℝ ↦ φ (t, x)) := fun x ↦
    (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hxs : ∀ t, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (t, x)) := fun t ↦
    (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have htsp : ∀ x, HasCompactSupport (fun t : ℝ ↦ φ (t, x)) := fun x ↦
    HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst)
      fun t ht ↦ ⟨(t, x), subset_tsupport φ ht, rfl⟩
  have hxsp : ∀ t, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (t, x)) := fun t ↦
    HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd)
      fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩
  have hcont_pt : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun t ↦ φ (t, p.2)) p.1) := by
    rw [partial_t_eq_fderiv hφ]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp_pt : HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun t ↦ φ (t, p.2)) p.1) := by
    rw [partial_t_eq_fderiv hφ]; exact hasCompactSupport_fderiv_apply hsupp (1, 0)
  have hcont_px : ∀ α, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) := fun α ↦ by
    rw [partial_x_eq_fderiv hφ α]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp_px : ∀ α, HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1)) := fun α ↦ by
    rw [partial_x_eq_fderiv hφ α]
    exact hasCompactSupport_fderiv_apply hsupp (0, EuclideanSpace.single α 1)
  have hcont_v : ∀ i, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) := fun i ↦
    (((continuous_apply i).comp (continuous_mulVec_ofLp G_minus)).comp continuous_snd).add
      ((hP_cont.comp ((continuous_id.inner continuous_const).comp continuous_snd)).mul
        continuous_const)
  have hint_c : ∀ {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g → HasCompactSupport g →
      IntegrableOn g (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume :=
    fun hg hgs ↦ (hg.integrable_of_hasCompactSupport hgs).integrableOn
  have hint_aff : ∀ (c₁ c₂ : ℝ) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → HasCompactSupport g →
      IntegrableOn (fun p ↦ (c₁ + h (inner ℝ p.2 ν) * c₂) * g p)
        (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume := fun c₁ c₂ g hg hgs ↦
    integrable_bdd_mul_integrable
      (measurable_const.add ((hh_meas.comp
        ((continuous_id.inner continuous_const).comp continuous_snd).measurable).mul
        measurable_const)).aestronglyMeasurable
      (|c₁| + |c₂|)
      (.of_forall fun p ↦ by
        have htri := abs_add_le c₁ (h (inner ℝ p.2 ν) * c₂)
        rw [abs_mul] at htri; nlinarith [hh_le1 (inner ℝ p.2 ν), abs_nonneg c₂])
      (hint_c hg hgs)
  have hint_Fmul : ∀ (i α : Fin d) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → HasCompactSupport g →
      IntegrableOn (fun p ↦
        (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i α * g p)
        (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume := fun i α g hg hgs ↦ by
    have h1 := hint_aff (G_minus i α) (DG i α) (continuous_fst.mul hg) hgs.mul_left
    have h2 := hint_aff (H_minus i α) (DH i α) hg hgs
    have hrew : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i α * g p) =
        (fun p ↦ (G_minus i α + h (inner ℝ p.2 ν) * DG i α) * (p.1 * g p)) +
        (fun p ↦ (H_minus i α + h (inner ℝ p.2 ν) * DH i α) * g p) := by
      ext p; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [hrew]; exact h1.add h2
  have hi_v : ∀ i α, IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) *
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1))
      (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume := fun i α ↦
    hint_c ((hcont_v i).mul (hcont_px α)) (hsupp_px α).mul_left
  have hi_G : ∀ i α, IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (G_minus + h (inner ℝ p.2 ν) • DG) i α * φ p) (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume :=
    fun i α ↦ by
      simpa [Matrix.add_apply, Matrix.smul_apply] using
        hint_aff (G_minus i α) (DG i α) hφ.continuous hsupp
  have hgrad : ∀ i α,
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ((G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) *
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1) +
          (G_minus + h (inner ℝ p.2 ν) • DG) i α * φ p) = 0 := fun i α ↦ by
    have hi_add : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) *
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1) +
          (G_minus + h (inner ℝ p.2 ν) • DG) i α * φ p)
        (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume := (hi_v i α).add (hi_G i α)
    rw [kv_prod_ord hi_add]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_; dsimp only
    set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ (t, x)
    have hψ := hxs t; have hψs := hxsp t
    have hi_a : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        G_minus.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1)) volume :=
      (((continuous_apply i).comp (continuous_mulVec_ofLp G_minus)).mul
        ((hψ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hψs _).mul_left
    have hi_c : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ G_minus i α * ψ x) volume :=
      (continuous_const.mul hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
    rcases hP_ibp with rfl | ⟨hν, hibp⟩
    · have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (G_minus.mulVec x.ofLp i + P (inner ℝ x ν) * (0 : Fin d → ℝ) i) *
            fderiv ℝ ψ x (EuclideanSpace.single α 1) +
          (G_minus + h (inner ℝ x ν) • Matrix.vecMulVec (0 : Fin d → ℝ) ν.ofLp) i α * ψ x) =
          fun x ↦ G_minus.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1) +
            G_minus i α * ψ x := by ext x; simp
      rw [hrew, integral_add hi_a hi_c, integral_linear_mul_partial G_minus hψ hψs i α,
        neg_add_cancel]
    · have hi_b : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          aG i * (P (inner ℝ x ν) * fderiv ℝ ψ x (EuclideanSpace.single α 1))) volume :=
        (continuous_const.mul ((hP_cont.comp (continuous_id.inner continuous_const)).mul
          ((hψ.continuous_fderiv one_ne_zero).clm_apply
            continuous_const))).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hψs _).mul_left.mul_left
      have hi_d : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          aG i * ((h (inner ℝ x ν) * ν.ofLp α) * ψ x)) volume :=
        (integrable_bdd_mul_integrable
          ((hh_meas.comp (continuous_id.inner continuous_const).measurable).mul
            measurable_const).aestronglyMeasurable |ν.ofLp α|
          (.of_forall fun x ↦ by
            change |h (inner ℝ x ν) * ν.ofLp α| ≤ |ν.ofLp α|
            rw [abs_mul]; nlinarith [hh_le1 (inner ℝ x ν), abs_nonneg (ν.ofLp α)])
          (hψ.continuous.integrable_of_hasCompactSupport hψs)).const_mul _
      have hi_ac : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          G_minus.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1) +
            G_minus i α * ψ x) volume := hi_a.add hi_c
      have hi_bd : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          aG i * (P (inner ℝ x ν) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
            aG i * ((h (inner ℝ x ν) * ν.ofLp α) * ψ x)) volume := hi_b.add hi_d
      have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (G_minus.mulVec x.ofLp i + P (inner ℝ x ν) * aG i) *
            fderiv ℝ ψ x (EuclideanSpace.single α 1) +
          (G_minus + h (inner ℝ x ν) • DG) i α * ψ x) =
          fun x ↦ (G_minus.mulVec x.ofLp i * fderiv ℝ ψ x (EuclideanSpace.single α 1) +
              G_minus i α * ψ x) +
            (aG i * (P (inner ℝ x ν) * fderiv ℝ ψ x (EuclideanSpace.single α 1)) +
              aG i * ((h (inner ℝ x ν) * ν.ofLp α) * ψ x)) := by
        ext x; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, DG,
          Matrix.vecMulVec_apply]; ring
      rw [hrew, integral_add hi_ac hi_bd, integral_add hi_a hi_c, integral_add hi_b hi_d,
        integral_linear_mul_partial G_minus hψ hψs i α, neg_add_cancel, zero_add,
        integral_const_mul, integral_const_mul,
        integral_mul_partial_of_1d_ibp hν hP_cont hh_meas hh_bdd (fun h1 h2 ↦ hibp h1 h2) hψ hψs α]
      ring
  refine ⟨?_, ?_, ?_, hgrad⟩
  · intro i α
    have hi_F := hint_Fmul i α hcont_pt hsupp_pt
    have htime : ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i α *
            deriv (fun t ↦ φ (t, p.2)) p.1 =
        -∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          (G_minus + h (inner ℝ p.2 ν) • DG) i α * φ p := by
      rw [kv_prod_swap hi_F, kv_prod_swap (hi_G i α), ← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      set gval : ℝ := (G_minus + h (inner ℝ x ν) • DG) i α
      set hval : ℝ := (H_minus + h (inner ℝ x ν) • DH) i α
      have hrew : (fun t : ℝ ↦ (t • (G_minus + h (inner ℝ x ν) • DG) +
          (H_minus + h (inner ℝ x ν) • DH)) i α * deriv (fun s ↦ φ (s, x)) t) =
          fun t ↦ (t * gval + hval) * deriv (fun s ↦ φ (s, x)) t := by
        ext t; simp only [gval, hval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hrew, test_time_deriv_integral_eq hsub (fun t ↦ t * gval + hval) x,
        test_time_integral_eq hsub (fun _ ↦ gval) x]
      have hsplit : (fun t : ℝ ↦ (t * gval + hval) * deriv (fun s ↦ φ (s, x)) t) =
          fun t ↦ gval * (t * deriv (fun s ↦ φ (s, x)) t) + hval * deriv (fun s ↦ φ (s, x)) t :=
        funext fun _ ↦ by ring
      have ha : Integrable (fun t : ℝ ↦ gval * (t * deriv (fun s ↦ φ (s, x)) t)) volume :=
        (continuous_const.mul (continuous_id.mul
          ((hts x).continuous_deriv le_rfl))).integrable_of_hasCompactSupport
          (htsp x).deriv.mul_left.mul_left
      have hb : Integrable (fun t : ℝ ↦ hval * deriv (fun s ↦ φ (s, x)) t) volume :=
        (continuous_const.mul ((hts x).continuous_deriv le_rfl)).integrable_of_hasCompactSupport
          (htsp x).deriv.mul_left
      rw [hsplit, integral_add ha hb, integral_const_mul, integral_const_mul,
        ibp_1d_id (hts x) (htsp x), integral_deriv_eq_zero_of_hasCompactSupport (hts x) (htsp x),
        mul_zero, add_zero, integral_const_mul]
      ring
    rw [integral_sub hi_F (hi_v i α), htime]
    have hgr := hgrad i α; rw [integral_add (hi_v i α) (hi_G i α)] at hgr; linarith
  · intro i
    have hi_vt : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) *
          deriv (fun t ↦ φ (t, p.2)) p.1) (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume :=
      hint_c ((hcont_v i).mul hcont_pt) hsupp_pt.mul_left
    have hvt_zero : ∫ p in Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        (G_minus.mulVec p.2.ofLp i + P (inner ℝ p.2 ν) * aG i) *
          deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
      rw [kv_prod_swap hi_vt]
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_); dsimp only [Pi.zero_apply]
      rw [test_time_deriv_integral_eq hsub
        (fun _ ↦ G_minus.mulVec x.ofLp i + P (inner ℝ x ν) * aG i) x,
        integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport (hts x) (htsp x), mul_zero]
    set Tm : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ DW (t • G_minus + H_minus) + G_minus
    set Tp : ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun t ↦ DW (t • (G_minus + DG) + (H_minus + DH)) + (G_minus + DG)
    have hT_repr : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
        DW (t • (G_minus + h (inner ℝ x ν) • DG) + (H_minus + h (inner ℝ x ν) • DH)) i α +
          (G_minus + h (inner ℝ x ν) • DG) i α =
        Tm t i α + (Tp t i α - Tm t i α) * h (inner ℝ x ν) := fun t x α ↦ by
      rcases hh_01 (inner ℝ x ν) with hs | hs <;> simp [Tm, Tp, hs]
    have hi_T : ∀ α : Fin d, IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (DW (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i α +
          (G_minus + h (inner ℝ p.2 ν) • DG) i α) *
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1))
        (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume := fun α ↦ by
      simp_rw [hT_repr]
      have hTm_c : ContinuousOn (fun t : ℝ ↦ Tm t i α) (Icc 1 2) :=
        (((continuous_apply α).comp (continuous_apply i)).comp_continuousOn hDW_m).add
          continuousOn_const
      have hTp_c : ContinuousOn (fun t : ℝ ↦ Tp t i α) (Icc 1 2) :=
        (((continuous_apply α).comp (continuous_apply i)).comp_continuousOn hDW_p).add
          continuousOn_const
      obtain ⟨Cm, hCm⟩ := isCompact_Icc.exists_bound_of_continuousOn hTm_c
      obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hTp_c
      have hms : MeasurableSet (Ioo (1 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
        measurableSet_Ioo.prod MeasurableSet.univ
      have hae_Tm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Tm p.1 i α)
          (volume.restrict (Ioo (1 : ℝ) 2 ×ˢ Set.univ)) :=
        (hTm_c.comp (s := Ioo (1 : ℝ) 2 ×ˢ Set.univ) continuous_fst.continuousOn
          fun _ hp ↦ Ioo_subset_Icc_self hp.1).aestronglyMeasurable hms
      have hae_Tp : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Tp p.1 i α)
          (volume.restrict (Ioo (1 : ℝ) 2 ×ˢ Set.univ)) :=
        (hTp_c.comp (s := Ioo (1 : ℝ) 2 ×ˢ Set.univ) continuous_fst.continuousOn
          fun _ hp ↦ Ioo_subset_Icc_self hp.1).aestronglyMeasurable hms
      have hae_T : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          Tm p.1 i α + (Tp p.1 i α - Tm p.1 i α) * h (inner ℝ p.2 ν))
          (volume.restrict (Ioo (1 : ℝ) 2 ×ˢ Set.univ)) :=
        hae_Tm.add ((hae_Tp.sub hae_Tm).mul
          (hh_meas.comp ((continuous_id.inner continuous_const).comp
            continuous_snd).measurable).aestronglyMeasurable)
      refine integrable_bdd_mul_integrable hae_T (2 * max Cm 0 + max Cp 0)
        (ae_restrict_of_forall_mem hms fun p hp ↦ by
          have hm_le : |Tm p.1 i α| ≤ max Cm 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hCm p.1 (Ioo_subset_Icc_self hp.1))
              (le_max_left _ _)
          have hp_le : |Tp p.1 i α| ≤ max Cp 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hCp p.1 (Ioo_subset_Icc_self hp.1))
              (le_max_left _ _)
          have htri := abs_add_le (Tm p.1 i α) ((Tp p.1 i α - Tm p.1 i α) * h (inner ℝ p.2 ν))
          have hsub' := abs_sub (Tp p.1 i α) (Tm p.1 i α)
          rw [abs_mul] at htri
          nlinarith [hh_le1 (inner ℝ p.2 ν), abs_nonneg (Tp p.1 i α - Tm p.1 i α)])
        (hint_c (hcont_px α) (hsupp_px α))
    have hi_sum := integrable_finsetSum Finset.univ fun α _ ↦ hi_T α
    rw [integral_sub hi_vt hi_sum, hvt_zero, zero_sub, neg_eq_zero, kv_prod_ord hi_sum]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    dsimp only; simp_rw [hT_repr]
    exact integral_twoState_div_eq_zero (hjump t (Ioo_subset_Icc_self ht)) hh_meas hh_bdd
      (hxs t) (hxsp t) i
  · intro i α β
    have hi_sub : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i α *
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single β 1) -
          (p.1 • (G_minus + h (inner ℝ p.2 ν) • DG) + (H_minus + h (inner ℝ p.2 ν) • DH)) i β *
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (EuclideanSpace.single α 1))
        (Ioo (1 : ℝ) 2 ×ˢ Set.univ) volume :=
      (hint_Fmul i α (hcont_px β) (hsupp_px β)).sub (hint_Fmul i β (hcont_px α) (hsupp_px α))
    rw [kv_prod_ord hi_sub]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_; dsimp only
    have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (t • (G_minus + h (inner ℝ x ν) • DG) + (H_minus + h (inner ℝ x ν) • DH)) i α *
            fderiv ℝ (fun x ↦ φ (t, x)) x (EuclideanSpace.single β 1) -
          (t • (G_minus + h (inner ℝ x ν) • DG) + (H_minus + h (inner ℝ x ν) • DH)) i β *
            fderiv ℝ (fun x ↦ φ (t, x)) x (EuclideanSpace.single α 1)) =
        fun x ↦ ((t • G_minus + H_minus) i α +
            (t • aG + aH) i * ν.ofLp α * h (inner ℝ x ν)) *
              fderiv ℝ (fun x ↦ φ (t, x)) x (EuclideanSpace.single β 1) -
          ((t • G_minus + H_minus) i β +
            (t • aG + aH) i * ν.ofLp β * h (inner ℝ x ν)) *
              fderiv ℝ (fun x ↦ φ (t, x)) x (EuclideanSpace.single α 1) := by
      ext x; simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, DG, DH, Matrix.vecMulVec_apply]; ring
    rw [hrew]; exact integral_twoState_curl_eq_zero hh_meas hh_bdd (hxs t) (hxsp t) i α β


end Papers.arxiv_2404_18457

end
