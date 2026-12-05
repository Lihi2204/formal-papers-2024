module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.ContinuumPNResolvent
public import Papers.arxiv_2404_10159.ContinuumBDF
public import Papers.arxiv_2404_10159.PeriodicDGMesh

import Papers.arxiv_2404_10159.BrokenPolySpace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuum $P_N$ Spaces $\mathbf{V}$, $\mathbf{W}$ and Well-Posedness

Formalizes the continuum $P_N$ weak transport spaces and well-posedness theory on the unit
3-torus $\mathbb{T}^3 = [0,1)^3$ (`arXiv:2404.10159v1`, Section 2.4, `\eqref{eq:rte_scale_Pn}`
and `th:Pn_wellposed`, `prelim.tex:316-338`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Moments, Reaction Multiplier $\mathbf{Q}$, and Cube--Torus Bridge**: $P_N$ angular source
   moments `pnMomentFLp` with zeroth-moment identity and Bessel bound, diagonal reaction
   coefficients `qDiagCoeff` and bounded $L^2$ multiplier `pnQOp`, spectral contraction bounds
   for $\mu \mathbf{I} - \mathbf{Q}$, and the isometric equivalence `cubeToTorusLp` between
   $L^2((0,1)^3)$ and $L^2(\mathbb{T}^3)$.
2. **Graph Space $\mathbf{W}$, Energy Estimate, and Classical Agreement**: `PeriodicFluxSpace`
   ($\mathbf{W}$) with unique weak flux divergence `fluxDiv` and graph norm `wNorm`,
   `IsContinuumPNSolution`, skew-symmetry `inner ℝ (fluxDiv u) u.1 = 0`, a priori $L^2$
   energy estimate, and agreement with strong $C^1$ $P_N$ solutions and `IsSteadyRTESolution`.
3. **Well-Posedness and Non-Vacuity**: unique solvability
   `existsUnique_continuumPN_solution_of_bounds` and `existsUnique_continuumPN_solution` via
   `ContractingWith` on the shifted Fourier resolvent, together with a nondegenerate nonzero
   $P_1$ solution witness `exists_nondegenerate_continuumPN_witness`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Matrix NNReal Real

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: $P_N$ Source Moments, Reaction Operator $\mathbf{Q}$, and Cube--Torus Bridge -/

private lemma isFiniteMeasure_sphereMeas_local : IsFiniteMeasure sphereMeas :=
  isFiniteMeasure_sphereMeas

private lemma memLp_two_pnMoment_aux {N : ℕ} {f : T3 → S2 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) (a : Fin (pnDim N)) :
    MemLp (fun x : T3 ↦ ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas) 2 volume := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas_local
  have hint_sq : Integrable (fun p : T3 × S2 ↦ (Function.uncurry f p) ^ 2)
      (volume.prod sphereMeas) := by simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hae_sq := hint_sq.prod_right_ae
  have hae_int := (hf.integrable (by norm_num)).prod_right_ae
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set S2)).exists_bound_of_continuousOn
    (pnBasis N a).continuous.continuousOn
  have hprod_int : Integrable (fun p : T3 × S2 ↦ pnBasis N a p.2 * Function.uncurry f p)
      (volume.prod sphereMeas) := by
    refine Integrable.mono' ((hf.integrable (by norm_num)).norm.const_mul C)
      (((pnBasis N a).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC p.2 (Set.mem_univ _)) (abs_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun x : T3 ↦ ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas) volume :=
    hprod_int.aestronglyMeasurable.integral_prod_right'
  have hbound_sq : ∀ᵐ x : T3 ∂volume,
      ‖∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas‖ ^ 2 ≤
        ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas := by
    filter_upwards [hae_sq, hae_int] with x hsq hint_x
    have hsq' : Integrable (fun ω : S2 ↦ (f x ω) ^ 2) sphereMeas := hsq
    have hint_x' : Integrable (f x) sphereMeas := hint_x
    have hint_m : Integrable (fun ω : S2 ↦ pnBasis N a ω * f x ω) sphereMeas :=
      Integrable.mono' (hint_x'.norm.const_mul C)
        ((pnBasis N a).continuous.aestronglyMeasurable.mul hint_x'.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hC ω (Set.mem_univ _)) (abs_nonneg _))
    have hint_m2 : Integrable (fun ω : S2 ↦ pnBasis N a ω ^ 2) sphereMeas :=
      integrable_of_continuous_sphereMeas ((pnBasis N a).continuous.pow 2)
    let t : ℝ := ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas
    have hnonneg : 0 ≤ ∫ ω : S2, (f x ω - t * pnBasis N a ω) ^ 2 ∂sphereMeas :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω : S2 ↦ (f x ω - t * pnBasis N a ω) ^ 2) =
        fun ω ↦ (f x ω) ^ 2 - (2 * t) * (pnBasis N a ω * f x ω) + t ^ 2 * pnBasis N a ω ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω : S2 ↦ f x ω ^ 2 - (2 * t) * (pnBasis N a ω * f x ω))
        sphereMeas := hsq'.sub (hint_m.const_mul (2 * t))
    have hint2 : Integrable (fun ω : S2 ↦ t ^ 2 * pnBasis N a ω ^ 2) sphereMeas :=
      hint_m2.const_mul (t ^ 2)
    rw [hexp, integral_add hint1 hint2, integral_sub hsq' (hint_m.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    have hnorm1 : ∫ ω : S2, pnBasis N a ω ^ 2 ∂sphereMeas = 1 := by
      simpa [sq] using integral_pnBasis_mul N a a
    rw [hnorm1] at hnonneg
    change ‖t‖ ^ 2 ≤ ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine Integrable.mono' hint_sq.integral_prod_left
    ((continuous_pow 2).comp_aestronglyMeasurable hmeas) ?_
  filter_upwards [hbound_sq] with x hx
  simpa [Real.norm_eq_abs, abs_sq] using hx

/-- $P_N$ angular moment vector $\mathbf{f} \in [L^2(\mathbb{T}^3)]^L$ of a source
$f \in L^2(\mathbb{T}^3 \times \mathbb{S}^2)$. -/
def pnMomentFLp (N : ℕ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) : PNL2 N :=
  WithLp.toLp 2 fun a : Fin (pnDim N) ↦
    (memLp_two_pnMoment_aux hf a).toLp (fun x : T3 ↦ ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas)

/-- Almost-everywhere component formula for `pnMomentFLp`. -/
theorem coeFn_pnMomentFLp (N : ℕ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) (a : Fin (pnDim N)) :
    (pnMomentFLp N f hf a : T3 → ℝ) =ᵐ[volume]
      fun x : T3 ↦ ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas :=
  MemLp.coeFn_toLp (memLp_two_pnMoment_aux hf a)

/-- Zeroth component of `pnMomentFLp` equals $\sqrt{4\pi} \langle f \rangle$ almost
everywhere. -/
theorem pnMomentFLp_zero (N : ℕ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    (pnMomentFLp N f hf 0 : T3 → ℝ) =ᵐ[volume]
      fun x : T3 ↦ Real.sqrt (4 * Real.pi) * angularAvg (f x) := by
  filter_upwards [coeFn_pnMomentFLp N f hf 0] with x hx
  rw [hx, angularAvg_def]
  have h0 : ∀ ω : S2, pnBasis N 0 ω = 1 / Real.sqrt (4 * Real.pi) := fun ω ↦ by
    rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
  simp_rw [h0, integral_const_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← mul_assoc]; congr 1
  calc 1 / Real.sqrt (4 * Real.pi)
      = Real.sqrt (4 * Real.pi) * (Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ := by
          field_simp [hne]
    _ = Real.sqrt (4 * Real.pi) * (4 * Real.pi)⁻¹ := by rw [hsq]

/-- Squared Bessel bound
$\|\mathbf{f}\|_{[L^2]^L}^2 \le \|f\|_{L^2(\mathbb{T}^3 \times \mathbb{S}^2)}^2$. -/
theorem norm_sq_pnMomentFLp_le (N : ℕ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ‖pnMomentFLp N f hf‖ ^ 2 ≤
      ∫ p : T3 × S2, (Function.uncurry f p) ^ 2 ∂(volume.prod sphereMeas) := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas_local
  have hint_sq : Integrable (fun p : T3 × S2 ↦ (Function.uncurry f p) ^ 2)
      (volume.prod sphereMeas) := by simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hae_sq := hint_sq.prod_right_ae
  have hae_int := (hf.integrable (by norm_num)).prod_right_ae
  have hsum_ae : ∀ᵐ x : T3 ∂volume,
      (∑ a : Fin (pnDim N), (pnMomentFLp N f hf a x) ^ 2) ≤
        ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas := by
    have hae_comp : ∀ᵐ x : T3 ∂volume, ∀ a : Fin (pnDim N),
        pnMomentFLp N f hf a x = ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas :=
      ae_all_iff.mpr fun a ↦ coeFn_pnMomentFLp N f hf a
    filter_upwards [hae_comp, hae_sq, hae_int] with x hcomp hsq hint_x
    have hsq' : Integrable (fun ω : S2 ↦ (f x ω) ^ 2) sphereMeas := hsq
    have hint_x' : Integrable (f x) sphereMeas := hint_x
    let c : Fin (pnDim N) → ℝ := fun a ↦ ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas
    have hint_m (a : Fin (pnDim N)) :
        Integrable (fun ω : S2 ↦ pnBasis N a ω * f x ω) sphereMeas := by
      obtain ⟨C, hC⟩ :=
        (isCompact_univ : IsCompact (Set.univ : Set S2)).exists_bound_of_continuousOn
          (pnBasis N a).continuous.continuousOn
      exact Integrable.mono' (hint_x'.norm.const_mul C)
        ((pnBasis N a).continuous.aestronglyMeasurable.mul hint_x'.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hC ω (Set.mem_univ _)) (abs_nonneg _))
    have hnonneg :
        0 ≤ ∫ ω : S2, (f x ω - ∑ a : Fin (pnDim N), c a * pnBasis N a ω) ^ 2 ∂sphereMeas :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω : S2 ↦ (f x ω - ∑ a : Fin (pnDim N), c a * pnBasis N a ω) ^ 2) =
        fun ω ↦ (f x ω ^ 2 - ∑ a : Fin (pnDim N), (2 * c a) * (pnBasis N a ω * f x ω)) +
          ∑ a : Fin (pnDim N), ∑ b : Fin (pnDim N),
            (c a * c b) * (pnBasis N a ω * pnBasis N b ω) := by
      ext ω
      rw [sub_sq]
      have h1 : 2 * f x ω * ∑ a : Fin (pnDim N), c a * pnBasis N a ω =
          ∑ a : Fin (pnDim N), (2 * c a) * (pnBasis N a ω * f x ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      have h2 : (∑ a : Fin (pnDim N), c a * pnBasis N a ω) ^ 2 =
          ∑ a : Fin (pnDim N), ∑ b : Fin (pnDim N),
            (c a * c b) * (pnBasis N a ω * pnBasis N b ω) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [h1, h2]
    have hint_mid : Integrable
        (fun ω : S2 ↦ ∑ a : Fin (pnDim N), (2 * c a) * (pnBasis N a ω * f x ω)) sphereMeas :=
      integrable_finsetSum _ fun a _ ↦ (hint_m a).const_mul _
    have hint_sub : Integrable
        (fun ω : S2 ↦ f x ω ^ 2 - ∑ a : Fin (pnDim N), (2 * c a) * (pnBasis N a ω * f x ω))
        sphereMeas := hsq'.sub hint_mid
    have hint_bb (a b : Fin (pnDim N)) : Integrable
        (fun ω : S2 ↦ (c a * c b) * (pnBasis N a ω * pnBasis N b ω)) sphereMeas :=
      integrable_of_continuous_sphereMeas (continuous_const.mul
        ((pnBasis N a).continuous.mul (pnBasis N b).continuous))
    have hint_end : Integrable
        (fun ω : S2 ↦ ∑ a : Fin (pnDim N), ∑ b : Fin (pnDim N),
          (c a * c b) * (pnBasis N a ω * pnBasis N b ω)) sphereMeas :=
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_bb a b
    rw [hexp, integral_add hint_sub hint_end, integral_sub hsq' hint_mid,
      integral_finsetSum _ fun a _ ↦ (hint_m a).const_mul _,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_bb a b] at hnonneg
    have hmid : (∑ a : Fin (pnDim N), ∫ ω : S2, (2 * c a) * (pnBasis N a ω * f x ω) ∂sphereMeas) =
        2 * ∑ a : Fin (pnDim N), c a ^ 2 := by
      simp_rw [integral_const_mul,
        show ∀ a, ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas = c a from fun _ ↦ rfl,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hend : (∑ a : Fin (pnDim N), ∫ ω : S2, ∑ b : Fin (pnDim N),
          (c a * c b) * (pnBasis N a ω * pnBasis N b ω) ∂sphereMeas) =
        ∑ a : Fin (pnDim N), c a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hint_bb a b]
      simp only [integral_const_mul, integral_pnBasis_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    rw [hmid, hend] at hnonneg
    have hsum_eq : (∑ a : Fin (pnDim N), (pnMomentFLp N f hf a x) ^ 2) =
        ∑ a : Fin (pnDim N), c a ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [hcomp a]
    linarith
  have hcomp_sq (a : Fin (pnDim N)) :
      ‖pnMomentFLp N f hf a‖ ^ 2 = ∫ x : T3, (pnMomentFLp N f hf a x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  have hint_comp (a : Fin (pnDim N)) :
      Integrable (fun x : T3 ↦ (pnMomentFLp N f hf a x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (pnMomentFLp N f hf a)).integrable_sq
  rw [PNL2.norm_sq_eq]
  simp_rw [hcomp_sq]
  rw [← integral_finsetSum _ fun a _ ↦ hint_comp a]
  calc ∫ x : T3, ∑ a : Fin (pnDim N), (pnMomentFLp N f hf a x) ^ 2
      ≤ ∫ x : T3, ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas :=
        integral_mono_ae (integrable_finsetSum _ fun a _ ↦ hint_comp a)
          hint_sq.integral_prod_left hsum_ae
    _ = ∫ p : T3 × S2, (Function.uncurry f p) ^ 2 ∂(volume.prod sphereMeas) :=
        (integral_prod (fun p : T3 × S2 ↦ (Function.uncurry f p) ^ 2) hint_sq).symm

/-- Bessel $L^2$ bound
$\|\mathbf{f}\|_{[L^2]^L} \le \|f\|_{L^2(\mathbb{T}^3 \times \mathbb{S}^2)}$. -/
theorem norm_pnMomentFLp_le (N : ℕ) (f : T3 → S2 → ℝ)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ‖pnMomentFLp N f hf‖ ≤ ‖hf.toLp (Function.uncurry f)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hrhs : ‖hf.toLp (Function.uncurry f)‖ ^ 2 =
      ∫ p : T3 × S2, (Function.uncurry f p) ^ 2 ∂(volume.prod sphereMeas) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hf] with p hp
    simp [hp, sq]
  rw [hrhs]
  exact norm_sq_pnMomentFLp_le N f hf

/-- Diagonal entry of the continuum reaction operator $\mathbf{Q}(x)$:
$\varepsilon \sigma_{\mathrm{a}}(x)$ for $a = 0$ and $\sigma_{\mathrm{t}}(x)/\varepsilon$ for
$a \neq 0$. -/
def qDiagCoeff {N : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ) (a : Fin (pnDim N)) (x : T3) : ℝ :=
  if a.1 = 0 then ε * σ_a x else σ_t x / ε

lemma qDiagCoeff_def {N : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ) (a : Fin (pnDim N)) :
    qDiagCoeff ε σ_t σ_a a = fun x ↦ if a.1 = 0 then ε * σ_a x else σ_t x / ε := by rfl

@[simp]
theorem qDiagCoeff_apply {N : ℕ} (ε : ℝ) (σ_t σ_a : T3 → ℝ) (a : Fin (pnDim N)) (x : T3) :
    qDiagCoeff ε σ_t σ_a a x = if a.1 = 0 then ε * σ_a x else σ_t x / ε := by rfl

private lemma memLp_top_qDiagCoeff {N : ℕ} (ε : ℝ) {σ_t σ_a : T3 → ℝ}
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume) (a : Fin (pnDim N)) :
    MemLp (qDiagCoeff ε σ_t σ_a a) ⊤ volume := by
  by_cases ha0 : a.1 = 0
  · simpa only [qDiagCoeff_def, ha0, ↓reduceIte] using hσ_a.const_mul ε
  · simpa only [qDiagCoeff_def, ha0, ↓reduceIte, div_eq_mul_inv, mul_comm] using
      hσ_t.const_mul ε⁻¹

private lemma ae_norm_le_eLpNorm_top_toReal {g : T3 → ℝ} (hg : MemLp g ⊤ volume) :
    ∀ᵐ x ∂(volume : Measure T3), ‖g x‖ ≤ (eLpNorm g ⊤ volume).toReal := by
  have htop : eLpNormEssSup g volume ≠ ∞ := by
    simpa only [eLpNorm_exponent_top hg.aestronglyMeasurable] using hg.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := (volume : Measure T3))] with x hx
  rw [← toReal_eNorm, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hx

private def mulLpTop (q : T3 → ℝ) (hq : MemLp q ⊤ volume) :
    Lp ℝ 2 (volume : Measure T3) →L[ℝ] Lp ℝ 2 (volume : Measure T3) :=
  let C : ℝ := (eLpNorm q ⊤ volume).toReal
  have hC_ae : ∀ᵐ x ∂(volume : Measure T3), ‖q x‖ ≤ C := ae_norm_le_eLpNorm_top_toReal hq
  have hmul : ∀ u : Lp ℝ 2 (volume : Measure T3), MemLp (fun x ↦ q x * u x) 2 volume := fun u ↦
    (Lp.memLp u).of_le_mul (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (by filter_upwards [hC_ae] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg (u x)))
  let mulFun : Lp ℝ 2 (volume : Measure T3) → Lp ℝ 2 (volume : Measure T3) :=
    fun u ↦ (hmul u).toLp (fun x ↦ q x * u x)
  LinearMap.mkContinuous
    { toFun := mulFun
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(hmul (u + v)).coeFn_toLp, (hmul u).coeFn_toLp,
          (hmul v).coeFn_toLp, Lp.coeFn_add u v, Lp.coeFn_add (mulFun u) (mulFun v)]
          with x h0 hu hv huv hsum
        dsimp only [mulFun] at hsum ⊢
        rw [h0, hsum, Pi.add_apply, hu, hv, huv, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext1
        filter_upwards [(hmul (c • u)).coeFn_toLp, (hmul u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (mulFun u)] with x h0 hu hcu hsm
        dsimp only [mulFun] at hsm ⊢
        rw [RingHom.id_apply, h0, hsm, Pi.smul_apply, smul_eq_mul, hu, hcu, Pi.smul_apply,
          smul_eq_mul]
        ring }
    C
    (fun u ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(hmul u).coeFn_toLp, hC_ae] with x hx hqC
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mulFun]
      rw [hx, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hqC (norm_nonneg (u x)))

private lemma coeFn_mulLpTop (q : T3 → ℝ) (hq : MemLp q ⊤ volume)
    (u : Lp ℝ 2 (volume : Measure T3)) :
    (mulLpTop q hq u : T3 → ℝ) =ᵐ[volume] fun x ↦ q x * u x := by
  dsimp [mulLpTop]
  exact MemLp.coeFn_toLp _

/-- Continuum reaction operator $\mathbf{Q} : \mathbf{P}_N L^2 \toL[\mathbb{R}] \mathbf{P}_N L^2$
acting diagonally by pointwise multiplication with `qDiagCoeff ε σ_t σ_a a`. -/
def pnQOp (N : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume) : PNL2 N →L[ℝ] PNL2 N :=
  let ops : Fin (pnDim N) → (Lp ℝ 2 (volume : Measure T3) →L[ℝ] Lp ℝ 2 (volume : Measure T3)) :=
    fun a ↦ mulLpTop (qDiagCoeff ε σ_t σ_a a) (memLp_top_qDiagCoeff ε hσ_t hσ_a a)
  let C : ℝ := ∑ a : Fin (pnDim N), ‖ops a‖
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun a ↦ ops a (u a)
      map_add' := fun u v ↦ by
        apply PiLp.ext; intro a; simp [map_add]
      map_smul' := fun c u ↦ by
        apply PiLp.ext; intro a; simp [map_smul] }
    C
    (fun u ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun a _ ↦ norm_nonneg _)
        (norm_nonneg _))).mp ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PNL2.norm_sq_eq, mul_pow]
      have hterm (a : Fin (pnDim N)) : ‖ops a (u a)‖ ^ 2 ≤ ‖ops a‖ ^ 2 * ‖u‖ ^ 2 := by
        have h1 : ‖ops a (u a)‖ ≤ ‖ops a‖ * ‖u a‖ := (ops a).le_opNorm (u a)
        have h2 : ‖u a‖ ≤ ‖u‖ := PiLp.norm_apply_le u a
        have h3 : ‖ops a (u a)‖ ≤ ‖ops a‖ * ‖u‖ :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      have hsum_sq : (∑ a : Fin (pnDim N), ‖ops a‖ ^ 2) ≤ C ^ 2 := by
        have hterm_le (a : Fin (pnDim N)) : ‖ops a‖ ^ 2 ≤ ‖ops a‖ * C := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun b _ ↦ norm_nonneg (ops b)) (Finset.mem_univ a))
            (norm_nonneg _)
        calc (∑ a : Fin (pnDim N), ‖ops a‖ ^ 2)
            ≤ ∑ a : Fin (pnDim N), ‖ops a‖ * C := Finset.sum_le_sum fun a _ ↦ hterm_le a
          _ = C ^ 2 := by rw [← Finset.sum_mul, sq]
      calc (∑ a : Fin (pnDim N), ‖(WithLp.toLp 2 (fun b ↦ ops b (u b))) a‖ ^ 2)
          = ∑ a : Fin (pnDim N), ‖ops a (u a)‖ ^ 2 := by simp
        _ ≤ ∑ a : Fin (pnDim N), ‖ops a‖ ^ 2 * ‖u‖ ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (∑ a : Fin (pnDim N), ‖ops a‖ ^ 2) * ‖u‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ C ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _))

/-- Almost-everywhere component formula for `pnQOp`. -/
theorem coeFn_pnQOp (N : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (u : PNL2 N) (a : Fin (pnDim N)) :
    (pnQOp N ε σ_t σ_a hσ_t hσ_a u a : T3 → ℝ) =ᵐ[volume]
      fun x ↦ qDiagCoeff ε σ_t σ_a a x * u a x := by
  dsimp [pnQOp]
  exact coeFn_mulLpTop (qDiagCoeff ε σ_t σ_a a) (memLp_top_qDiagCoeff ε hσ_t hσ_a a) (u a)

/-- Lower coercivity of `pnQOp` from a uniform a.e. lower bound on `qDiagCoeff`. -/
theorem inner_pnQOp_self_ge {N : ℕ} {ε c : ℝ} {σ_t σ_a : T3 → ℝ}
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (hc : ∀ a : Fin (pnDim N), ∀ᵐ x ∂volume, c ≤ qDiagCoeff ε σ_t σ_a a x) (u : PNL2 N) :
    c * ‖u‖ ^ 2 ≤ inner ℝ (pnQOp N ε σ_t σ_a hσ_t hσ_a u) u := by
  rw [PNL2.inner_eq, PNL2.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hsq : ‖u a‖ ^ 2 = ∫ x : T3, (u a x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  rw [hsq, ← integral_const_mul]
  have hintL : Integrable (fun x : T3 ↦ c * (u a x) ^ 2) volume :=
    Integrable.const_mul
      (by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (u a)).integrable_sq) c
  have hintR : Integrable (fun x : T3 ↦ pnQOp N ε σ_t σ_a hσ_t hσ_a u a x * u a x) volume :=
    (MeasureTheory.L2.integrable_inner (pnQOp N ε σ_t σ_a hσ_t hσ_a u a) (u a)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  refine integral_mono_ae hintL hintR ?_
  filter_upwards [coeFn_pnQOp N ε σ_t σ_a hσ_t hσ_a u a, hc a] with x hq hx
  rw [hq]
  simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hx (sq_nonneg (u a x))

private lemma ae_le_eLpNorm_top_toReal {g : T3 → ℝ} (hg : MemLp g ⊤ volume) :
    ∀ᵐ x ∂(volume : Measure T3), g x ≤ (eLpNorm g ⊤ volume).toReal := by
  filter_upwards [ae_norm_le_eLpNorm_top_toReal hg] with x hx
  exact (le_abs_self (g x)).trans hx

private lemma ae_neBot_torus : (ae (volume : Measure T3)).NeBot :=
  ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)

/-- Contraction bound for $\mu \mathbf{I} - \mathbf{Q}$ on `PNL2 N` under general positive
bounds $\varepsilon > 0$, $\sigma_{\mathrm{t}} \ge \sigma_{\mathrm{t}}^{\min} > 0$,
$\sigma_{\mathrm{a}} \ge \sigma_{\mathrm{a}}^{\min} > 0$. -/
theorem norm_shift_sub_pnQOp_le_of_bounds (N : ℕ) {ε σt_min σa_min : ℝ}
    (hε : 0 < ε) (ht_pos : 0 < σt_min) (ha_pos : 0 < σa_min)
    {σ_t σ_a : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (ht_ae : ∀ᵐ x ∂volume, σt_min ≤ σ_t x) (ha_ae : ∀ᵐ x ∂volume, σa_min ≤ σ_a x) :
    let c_Q : ℝ := min (ε * σa_min) (σt_min / ε)
    let M_Q : ℝ := max (ε * (eLpNorm σ_a ⊤ volume).toReal + 1)
      ((eLpNorm σ_t ⊤ volume).toReal / ε + 1)
    let μ : ℝ := (c_Q + M_Q) / 2
    0 < c_Q ∧ c_Q < M_Q ∧ 0 < μ ∧
      ∀ u : PNL2 N,
        ‖(μ • ContinuousLinearMap.id ℝ (PNL2 N) - pnQOp N ε σ_t σ_a hσ_t hσ_a) u‖ ≤
          ((M_Q - c_Q) / 2) * ‖u‖ := by
  intro c_Q M_Q μ
  have _ := ae_neBot_torus
  have hc_pos : 0 < c_Q := lt_min (mul_pos hε ha_pos) (div_pos ht_pos hε)
  have hσa_bd : σa_min ≤ (eLpNorm σ_a ⊤ volume).toReal := by
    obtain ⟨x, hx1, hx2⟩ := (ha_ae.and (ae_le_eLpNorm_top_toReal hσ_a)).exists
    exact hx1.trans hx2
  have hc_lt : c_Q < M_Q := by
    have h1 : ε * σa_min < ε * (eLpNorm σ_a ⊤ volume).toReal + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hσa_bd hε.le]
    exact (min_le_left _ _).trans_lt (h1.trans_le (le_max_left _ _))
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  refine ⟨hc_pos, hc_lt, hμ_pos, fun u ↦ ?_⟩
  let K : ℝ := (M_Q - c_Q) / 2
  have hK_nn : 0 ≤ K := by dsimp [K]; linarith
  have hbound_a (a : Fin (pnDim N)) :
      ‖((μ • ContinuousLinearMap.id ℝ (PNL2 N) - pnQOp N ε σ_t σ_a hσ_t hσ_a) u) a‖ ≤
        K * ‖u a‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_pnQOp N ε σ_t σ_a hσ_t hσ_a u a, ht_ae, ha_ae,
      ae_le_eLpNorm_top_toReal hσ_t, ae_le_eLpNorm_top_toReal hσ_a,
      Lp.coeFn_sub ((μ • u) a) (pnQOp N ε σ_t σ_a hσ_t hσ_a u a),
      Lp.coeFn_smul μ (u a)] with x hqx htx hax htx_top hax_top hsub hsm
    have hc_le : c_Q ≤ qDiagCoeff ε σ_t σ_a a x := by
      rw [qDiagCoeff_apply]; split_ifs
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hax hε.le)
      · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right htx hε.le)
    have hle_M : qDiagCoeff ε σ_t σ_a a x ≤ M_Q := by
      rw [qDiagCoeff_apply]; split_ifs
      · exact (by linarith [mul_le_mul_of_nonneg_left hax_top hε.le] :
          ε * σ_a x ≤ ε * (eLpNorm σ_a ⊤ volume).toReal + 1).trans (le_max_left _ _)
      · exact (by linarith [div_le_div_of_nonneg_right htx_top hε.le] :
          σ_t x / ε ≤ (eLpNorm σ_t ⊤ volume).toReal / ε + 1).trans (le_max_right _ _)
    have hdiff : |μ - qDiagCoeff ε σ_t σ_a a x| ≤ K := by
      rw [abs_le]; constructor <;> dsimp [K, μ] <;> linarith
    have heq : ((μ • ContinuousLinearMap.id ℝ (PNL2 N) -
          pnQOp N ε σ_t σ_a hσ_t hσ_a) u a) x =
        (μ - qDiagCoeff ε σ_t σ_a a x) * u a x := by
      change (μ • u - pnQOp N ε σ_t σ_a hσ_t hσ_a u) a x = _
      rw [PiLp.sub_apply, hsub, Pi.sub_apply, PiLp.smul_apply, hsm, Pi.smul_apply, smul_eq_mul,
        hqx]
      ring
    rw [heq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nn (norm_nonneg u))).mp ?_
  rw [PNL2.norm_sq_eq, mul_pow, PNL2.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  calc ‖((μ • ContinuousLinearMap.id ℝ (PNL2 N) - pnQOp N ε σ_t σ_a hσ_t hσ_a) u) a‖ ^ 2
      ≤ (K * ‖u a‖) ^ 2 := by gcongr; exact hbound_a a
    _ = K ^ 2 * ‖u a‖ ^ 2 := by ring

/-- Specialization of `norm_shift_sub_pnQOp_le_of_bounds` to `RTEStandingAssumptions`. -/
theorem norm_shift_sub_pnQOp_le (N : ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) {σs_min σa_min : ℝ}
    (hs_pos : 0 < σs_min) (hs_ae : ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x)
    (ha_pos : 0 < σa_min) (ha_ae : ∀ᵐ x ∂volume, σa_min ≤ σ_a x) :
    let c_Q : ℝ := min (ε * σa_min) ((σs_min + ε ^ 2 * σa_min) / ε)
    let M_Q : ℝ := max (ε * (eLpNorm σ_a ⊤ volume).toReal + 1)
      ((eLpNorm σ_t ⊤ volume).toReal / ε + 1)
    let μ : ℝ := (c_Q + M_Q) / 2
    0 < c_Q ∧ c_Q < M_Q ∧ 0 < μ ∧
      ∀ u : PNL2 N,
        ‖(μ • ContinuousLinearMap.id ℝ (PNL2 N) -
            pnQOp N ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top) u‖ ≤
          ((M_Q - c_Q) / 2) * ‖u‖ := by
  have ht_pos : 0 < σs_min + ε ^ 2 * σa_min := by
    have hε := h.eps_pos; positivity
  have ht_ae : ∀ᵐ x ∂volume, σs_min + ε ^ 2 * σa_min ≤ σ_t x := by
    filter_upwards [hs_ae, ha_ae] with x hs ha
    simp only [sigmaScattEps_apply] at hs
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith [mul_le_mul_of_nonneg_left ha hε2]
  exact norm_shift_sub_pnQOp_le_of_bounds N h.eps_pos ht_pos ha_pos
    h.sigmaT_memLp_top h.sigmaA_memLp_top ht_ae ha_ae

private def torusToCube (y : T3) : E3 :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) y).1

private lemma measurable_torusToCube : Measurable torusToCube :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).measurable)

private lemma toUnitAddTorus_torusToCube (y : T3) : toUnitAddTorus (torusToCube y) = y := by
  ext i
  simp [torusToCube, toUnitAddTorus_apply, UnitAddTorus.coe_measurableEquivPiIoc_apply,
    AddCircle.coe_equivIoc]

private lemma torusToCube_toUnitAddTorus {x : E3} (hx : x ∈ unitCubeOpen) :
    torusToCube (toUnitAddTorus x) = x := by
  ext i
  have hmem : x i ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
    ⟨(mem_unitCubeOpen_iff.mp hx i).1, (mem_unitCubeOpen_iff.mp hx i).2.le.trans (by norm_num)⟩
  simp [torusToCube, toUnitAddTorus_apply, UnitAddTorus.coe_measurableEquivPiIoc_apply,
    AddCircle.equivIoc_coe_of_mem hmem]

private lemma measurePreserving_torusToCube :
    MeasurePreserving torusToCube (volume : Measure T3)
      ((volume : Measure E3).restrict unitCubeOpen) := by
  refine ⟨measurable_torusToCube, ?_⟩
  have hae : torusToCube ∘ toUnitAddTorus =ᵐ[(volume : Measure E3).restrict unitCubeOpen] id := by
    filter_upwards [ae_restrict_mem isOpen_unitCubeOpen.measurableSet] with x hx
    exact torusToCube_toUnitAddTorus hx
  calc Measure.map torusToCube (volume : Measure T3)
      = Measure.map torusToCube
          (Measure.map toUnitAddTorus ((volume : Measure E3).restrict unitCubeOpen)) := by
          rw [measurePreserving_toUnitAddTorus_unitCubeOpen.map_eq]
    _ = Measure.map (torusToCube ∘ toUnitAddTorus)
          ((volume : Measure E3).restrict unitCubeOpen) :=
          Measure.map_map measurable_torusToCube continuous_toUnitAddTorus.measurable
    _ = Measure.map id ((volume : Measure E3).restrict unitCubeOpen) := Measure.map_congr hae
    _ = (volume : Measure E3).restrict unitCubeOpen := Measure.map_id

/-- Isometric equivalence $L^2((0,1)^3) \simeq_{\mathrm{li}} L^2(\mathbb{T}^3)$ induced by
the torus quotient map `toUnitAddTorus`. -/
def cubeToTorusLp :
    Lp ℝ 2 ((volume : Measure E3).restrict unitCubeOpen) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure T3) :=
  let fwd := Lp.compMeasurePreservingₗᵢ ℝ torusToCube measurePreserving_torusToCube
  let bwd := Lp.compMeasurePreservingₗᵢ ℝ (toUnitAddTorus (d := 3))
    measurePreserving_toUnitAddTorus_unitCubeOpen
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun g ↦ by
      ext1
      have h1 : (bwd (fwd g) : E3 → ℝ) =ᵐ[volume.restrict unitCubeOpen]
          (fwd g) ∘ toUnitAddTorus :=
        Lp.coeFn_compMeasurePreserving (fwd g) measurePreserving_toUnitAddTorus_unitCubeOpen
      have h2 : (fwd g : T3 → ℝ) =ᵐ[volume] g ∘ torusToCube :=
        Lp.coeFn_compMeasurePreserving g measurePreserving_torusToCube
      have h2' : ((fwd g) ∘ toUnitAddTorus) =ᵐ[volume.restrict unitCubeOpen]
          (g ∘ torusToCube) ∘ toUnitAddTorus :=
        measurePreserving_toUnitAddTorus_unitCubeOpen.quasiMeasurePreserving.ae_eq_comp h2
      filter_upwards [h1, h2', ae_restrict_mem isOpen_unitCubeOpen.measurableSet]
        with x hx1 hx2 hx
      change (bwd (fwd g) : E3 → ℝ) x = g x
      rw [hx1, hx2, Function.comp_apply, Function.comp_apply, torusToCube_toUnitAddTorus hx]
    right_inv := fun f ↦ by
      ext1
      have h1 : (fwd (bwd f) : T3 → ℝ) =ᵐ[volume] (bwd f) ∘ torusToCube :=
        Lp.coeFn_compMeasurePreserving (bwd f) measurePreserving_torusToCube
      have h2 : (bwd f : E3 → ℝ) =ᵐ[volume.restrict unitCubeOpen] f ∘ toUnitAddTorus :=
        Lp.coeFn_compMeasurePreserving f measurePreserving_toUnitAddTorus_unitCubeOpen
      have h2' : ((bwd f) ∘ torusToCube) =ᵐ[volume] (f ∘ toUnitAddTorus) ∘ torusToCube :=
        measurePreserving_torusToCube.quasiMeasurePreserving.ae_eq_comp h2
      filter_upwards [h1, h2'] with y hy1 hy2
      change (fwd (bwd f) : T3 → ℝ) y = f y
      rw [hy1, hy2, Function.comp_apply, Function.comp_apply, toUnitAddTorus_torusToCube y]
    norm_map' := fwd.norm_map }

/-- Almost-everywhere pullback formula for `cubeToTorusLp.symm` along `toUnitAddTorus`. -/
theorem coeFn_cubeToTorusLp_symm (f : Lp ℝ 2 (volume : Measure T3)) :
    (cubeToTorusLp.symm f : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict unitCubeOpen]
      fun x ↦ f (toUnitAddTorus x) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_toUnitAddTorus_unitCubeOpen

/-- Almost-everywhere pushforward identity `cubeToTorusLp g (toUnitAddTorus x) = g x` on
`unitCubeOpen`. -/
theorem coeFn_cubeToTorusLp_comp (g : Lp ℝ 2 ((volume : Measure E3).restrict unitCubeOpen)) :
    (fun x : E3 ↦ cubeToTorusLp g (toUnitAddTorus x)) =ᵐ[
      (volume : Measure E3).restrict unitCubeOpen] g := by
  have h1 : (cubeToTorusLp g : T3 → ℝ) =ᵐ[volume] g ∘ torusToCube :=
    Lp.coeFn_compMeasurePreserving g measurePreserving_torusToCube
  have h2 := measurePreserving_toUnitAddTorus_unitCubeOpen.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h2, ae_restrict_mem isOpen_unitCubeOpen.measurableSet] with x hx hmem
  dsimp only [Function.comp_apply] at hx
  rw [hx, torusToCube_toUnitAddTorus hmem]

/-! ### Section 2: Space $\mathbf{W}$, Skew-Symmetry, Energy Estimate, and Classical Agreement -/

theorem isWeakPeriodicFluxDiv_zero (N : ℕ) :
    IsWeakPeriodicFluxDiv (0 : PNL2 N) (0 : PNL2 N) := by
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff]
  intro k; ext a
  have h0 : UnitAddTorus.mFourierCoeff (0 : Lp ℂ 2 (volume : Measure T3)) k = 0 := by
    rw [← map_zero ofRealLp, ← mFourierCoeff_real_apply]
    simpa using mFourierCoeff_real_smul 0 (0 : Lp ℝ 2 (volume : Measure T3)) k
  simp only [PiLp.zero_apply, map_zero, h0, Matrix.mulVec, dotProduct, mul_zero,
    Finset.sum_const_zero]

theorem isWeakPeriodicFluxDiv_add {N : ℕ} {u₁ u₂ g₁ g₂ : PNL2 N}
    (h₁ : IsWeakPeriodicFluxDiv u₁ g₁) (h₂ : IsWeakPeriodicFluxDiv u₂ g₂) :
    IsWeakPeriodicFluxDiv (u₁ + u₂) (g₁ + g₂) := by
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff] at h₁ h₂ ⊢
  intro k; ext a
  have h1a := congrFun (h₁ k) a
  have h2a := congrFun (h₂ k) a
  simp only [← mFourierCoeff_real_apply, PiLp.add_apply, mFourierCoeff_real_add,
    Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib] at h1a h2a ⊢
  rw [h1a, h2a]

theorem isWeakPeriodicFluxDiv_neg {N : ℕ} {u g : PNL2 N}
    (h : IsWeakPeriodicFluxDiv u g) :
    IsWeakPeriodicFluxDiv (-u) (-g) := by
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff] at h ⊢
  intro k; ext a
  have ha := congrFun (h k) a
  have hneg (w : Lp ℝ 2 (volume : Measure T3)) :
      mFourierCoeff_real (-w) k = -mFourierCoeff_real w k := by
    simpa [neg_one_smul] using mFourierCoeff_real_smul (-1 : ℝ) w k
  simp only [← mFourierCoeff_real_apply, PiLp.neg_apply, hneg, Matrix.mulVec, dotProduct,
    mul_neg, Finset.sum_neg_distrib] at ha ⊢
  rw [ha]

theorem isWeakPeriodicFluxDiv_smul {N : ℕ} (c : ℝ) {u g : PNL2 N}
    (h : IsWeakPeriodicFluxDiv u g) :
    IsWeakPeriodicFluxDiv (c • u) (c • g) := by
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff] at h ⊢
  intro k; ext a
  have ha := congrFun (h k) a
  simp only [← mFourierCoeff_real_apply, PiLp.smul_apply, mFourierCoeff_real_smul,
    Matrix.mulVec, dotProduct] at ha ⊢
  rw [ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Periodic weak flux-divergence graph space
$\mathbf{W} = \{ \mathbf{u} \in [L^2(\mathbb{T}^3)]^L : \mathbf{A} \cdot \nabla \mathbf{u} \in
[L^2(\mathbb{T}^3)]^L \}$. -/
def PeriodicFluxSpace (N : ℕ) : Submodule ℝ (PNL2 N) where
  carrier := { u : PNL2 N | ∃ g : PNL2 N, IsWeakPeriodicFluxDiv u g }
  zero_mem' := ⟨0, isWeakPeriodicFluxDiv_zero N⟩
  add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, isWeakPeriodicFluxDiv_add h₁ h₂⟩
  smul_mem' := fun c _ ⟨g, hg⟩ ↦ ⟨c • g, isWeakPeriodicFluxDiv_smul c hg⟩

@[simp]
theorem mem_periodicFluxSpace_iff {N : ℕ} {u : PNL2 N} :
    u ∈ PeriodicFluxSpace N ↔ ∃ g : PNL2 N, IsWeakPeriodicFluxDiv u g :=
  Iff.rfl

/-- Weak periodic flux divergence $\mathbf{A} \cdot \nabla \mathbf{u} \in
[L^2(\mathbb{T}^3)]^L$ of an element `u : PeriodicFluxSpace N`. -/
def fluxDiv {N : ℕ} (u : PeriodicFluxSpace N) : PNL2 N :=
  Classical.choose (mem_periodicFluxSpace_iff.mp u.2)

lemma fluxDiv_def {N : ℕ} (u : PeriodicFluxSpace N) :
    fluxDiv u = Classical.choose (mem_periodicFluxSpace_iff.mp u.2) := by rfl

theorem isWeakPeriodicFluxDiv_fluxDiv {N : ℕ} (u : PeriodicFluxSpace N) :
    IsWeakPeriodicFluxDiv u.1 (fluxDiv u) :=
  Classical.choose_spec (mem_periodicFluxSpace_iff.mp u.2)

theorem fluxDiv_eq_of_isWeakPeriodicFluxDiv {N : ℕ} {u : PeriodicFluxSpace N} {g : PNL2 N}
    (hg : IsWeakPeriodicFluxDiv u.1 g) : fluxDiv u = g :=
  isWeakPeriodicFluxDiv_unique (isWeakPeriodicFluxDiv_fluxDiv u) hg

@[simp]
theorem fluxDiv_zero (N : ℕ) : fluxDiv (0 : PeriodicFluxSpace N) = 0 :=
  fluxDiv_eq_of_isWeakPeriodicFluxDiv (isWeakPeriodicFluxDiv_zero N)

@[simp]
theorem fluxDiv_add {N : ℕ} (u v : PeriodicFluxSpace N) :
    fluxDiv (u + v) = fluxDiv u + fluxDiv v :=
  fluxDiv_eq_of_isWeakPeriodicFluxDiv
    (isWeakPeriodicFluxDiv_add (isWeakPeriodicFluxDiv_fluxDiv u)
      (isWeakPeriodicFluxDiv_fluxDiv v))

@[simp]
theorem fluxDiv_neg {N : ℕ} (u : PeriodicFluxSpace N) :
    fluxDiv (-u) = -fluxDiv u :=
  fluxDiv_eq_of_isWeakPeriodicFluxDiv
    (isWeakPeriodicFluxDiv_neg (isWeakPeriodicFluxDiv_fluxDiv u))

@[simp]
theorem fluxDiv_smul {N : ℕ} (c : ℝ) (u : PeriodicFluxSpace N) :
    fluxDiv (c • u) = c • fluxDiv u :=
  fluxDiv_eq_of_isWeakPeriodicFluxDiv
    (isWeakPeriodicFluxDiv_smul c (isWeakPeriodicFluxDiv_fluxDiv u))

/-- Graph norm $\|\mathbf{u}\|_{\mathbf{V}} = \|\mathbf{u}\| +
\|\mathbf{A} \cdot \nabla \mathbf{u}\|$ on `PeriodicFluxSpace N`. -/
def wNorm {N : ℕ} (u : PeriodicFluxSpace N) : ℝ :=
  ‖u.1‖ + ‖fluxDiv u‖

lemma wNorm_def {N : ℕ} (u : PeriodicFluxSpace N) :
    wNorm u = ‖u.1‖ + ‖fluxDiv u‖ := by rfl

theorem wNorm_nonneg {N : ℕ} (u : PeriodicFluxSpace N) : 0 ≤ wNorm u :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem wNorm_zero (N : ℕ) : wNorm (0 : PeriodicFluxSpace N) = 0 := by
  simp [wNorm_def]

theorem wNorm_smul {N : ℕ} (c : ℝ) (u : PeriodicFluxSpace N) :
    wNorm (c • u) = |c| * wNorm u := by
  simp only [wNorm_def, Submodule.coe_smul, fluxDiv_smul, norm_smul, Real.norm_eq_abs]
  ring

theorem wNorm_add_le {N : ℕ} (u v : PeriodicFluxSpace N) :
    wNorm (u + v) ≤ wNorm u + wNorm v := by
  simp only [wNorm_def, Submodule.coe_add, fluxDiv_add]
  linarith [norm_add_le u.1 v.1, norm_add_le (fluxDiv u) (fluxDiv v)]

theorem wNorm_eq_zero_iff {N : ℕ} (u : PeriodicFluxSpace N) : wNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [wNorm_def] at h
    have hu0 : ‖u.1‖ = 0 := le_antisymm (by linarith [norm_nonneg (fluxDiv u)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp hu0)
  · rintro rfl; simp

/-- Weak solution predicate in `PeriodicFluxSpace N` for the scaled continuum $P_N$ system
$\mathbf{A} \cdot \nabla \mathbf{u} + \mathbf{Q}\mathbf{u} = \varepsilon \mathbf{f}$. -/
def IsContinuumPNSolution (N : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (f : T3 → S2 → ℝ) (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (u : PeriodicFluxSpace N) : Prop :=
  fluxDiv u + pnQOp N ε σ_t σ_a hσ_t hσ_a u.1 = ε • pnMomentFLp N f hf

lemma isContinuumPNSolution_def (N : ℕ) (ε : ℝ) (σ_t σ_a : T3 → ℝ)
    (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (f : T3 → S2 → ℝ) (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (u : PeriodicFluxSpace N) :
    IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf u =
      (fluxDiv u + pnQOp N ε σ_t σ_a hσ_t hσ_a u.1 = ε • pnMomentFLp N f hf) := by rfl

lemma isContinuumPNSolution_iff {N : ℕ} {ε : ℝ} {σ_t σ_a : T3 → ℝ}
    {hσ_t : MemLp σ_t ⊤ volume} {hσ_a : MemLp σ_a ⊤ volume}
    {f : T3 → S2 → ℝ} {hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)}
    {u : PeriodicFluxSpace N} :
    IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf u ↔
      fluxDiv u + pnQOp N ε σ_t σ_a hσ_t hσ_a u.1 = ε • pnMomentFLp N f hf := by rfl

private def lpCastVolWellPosed {μ₁ μ₂ : Measure T3} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private lemma mFourierCoeff_lpCastVolWellPosed {μ₁ μ₂ : Measure T3} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastVolWellPosed h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private def mFourierReprVolWellPosed :
    Lp ℂ 2 (volume : Measure T3) ≃ₗᵢ[ℂ] lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2 :=
  (lpCastVolWellPosed (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 3))).trans
    UnitAddTorus.mFourierBasis.repr

private lemma mFourierReprVolWellPosed_apply (f : Lp ℂ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierReprVolWellPosed f k = UnitAddTorus.mFourierCoeff f k :=
  (UnitAddTorus.mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVolWellPosed _ f k)

private lemma hasSum_prod_mFourierCoeff_wellPosed (f g : Lp ℂ 2 (volume : Measure T3)) :
    HasSum (fun k : Fin 3 → ℤ ↦
        conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k)
      (∫ x : T3, conj (f x) * g x) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (mFourierReprVolWellPosed f) (mFourierReprVolWellPosed g)
  have hint : (∫ x : T3, inner ℂ (f x) (g x)) = ∫ x : T3, conj (f x) * g x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm])
  rw [mFourierReprVolWellPosed.inner_map_map f g, MeasureTheory.L2.inner_def, hint] at h
  exact h.congr_fun fun k ↦ by
    simp [mFourierReprVolWellPosed_apply, RCLike.inner_apply, mul_comm]

private lemma hasSum_inner_mFourierCoeff_real (f g : Lp ℝ 2 (volume : Measure T3)) :
    HasSum (fun k : Fin 3 → ℤ ↦
        conj (mFourierCoeff_real f k) * mFourierCoeff_real g k)
      ((inner ℝ f g : ℝ) : ℂ) := by
  have h := hasSum_prod_mFourierCoeff_wellPosed (ofRealLp f) (ofRealLp g)
  have hint : (∫ x : T3, conj ((ofRealLp f) x) * (ofRealLp g) x) = ((inner ℝ f g : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f g)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ofRealLp f, coeFn_ofRealLp g] with x hf hg
    simp [hf, hg, mul_comm]
  rw [hint] at h
  exact h.congr_fun fun k ↦ by simp [mFourierCoeff_real_apply]

/-- Skew-symmetry `⟪fluxDiv u, u.1⟫ = 0` on `PeriodicFluxSpace N`. -/
theorem inner_fluxDiv_self {N : ℕ} (u : PeriodicFluxSpace N) :
    inner ℝ (fluxDiv u) u.1 = 0 := by
  have hsum_a : ∀ a : Fin (pnDim N), HasSum (fun k : Fin 3 → ℤ ↦
      conj (mFourierCoeff_real (u.1 a) k) * mFourierCoeff_real (fluxDiv u a) k)
      ((inner ℝ (u.1 a) (fluxDiv u a) : ℝ) : ℂ) := fun a ↦
    hasSum_inner_mFourierCoeff_real (u.1 a) (fluxDiv u a)
  have hsum_tot : HasSum (fun k : Fin 3 → ℤ ↦ ∑ a : Fin (pnDim N),
      conj (mFourierCoeff_real (u.1 a) k) * mFourierCoeff_real (fluxDiv u a) k)
      ((inner ℝ u.1 (fluxDiv u) : ℝ) : ℂ) := by
    have h1 := hasSum_sum (s := (Finset.univ : Finset (Fin (pnDim N)))) fun a _ ↦ hsum_a a
    have hlim_r : (∑ a : Fin (pnDim N), inner ℝ (u.1 a) (fluxDiv u a)) =
        inner ℝ u.1 (fluxDiv u) := by
      rw [PiLp.inner_apply]
    have hlim : (∑ a : Fin (pnDim N), ((inner ℝ (u.1 a) (fluxDiv u a) : ℝ) : ℂ)) =
        ((inner ℝ u.1 (fluxDiv u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, hlim_r]
    rwa [hlim] at h1
  have hk := (isWeakPeriodicFluxDiv_iff_mFourierCoeff u.1 (fluxDiv u)).mp
    (isWeakPeriodicFluxDiv_fluxDiv u)
  have hterm_re (k : Fin 3 → ℤ) :
      (∑ a : Fin (pnDim N),
        conj (mFourierCoeff_real (u.1 a) k) * mFourierCoeff_real (fluxDiv u a) k).re = 0 := by
    let v : Fin (pnDim N) → ℂ := fun a ↦ mFourierCoeff_real (u.1 a) k
    have hmul (a : Fin (pnDim N)) :
        mFourierCoeff_real (fluxDiv u a) k =
          Complex.I * ((fluxSymbolMat N k).mulVec v a) := by
      have ha := congrFun (hk k) a
      simp only [← mFourierCoeff_real_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        smul_eq_mul] at ha ⊢
      rw [ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [v]; ring
    have heq : (∑ a : Fin (pnDim N),
          conj (mFourierCoeff_real (u.1 a) k) * mFourierCoeff_real (fluxDiv u a) k) =
        Complex.I * (star v ⬝ᵥ (fluxSymbolMat N k).mulVec v) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hmul a]
      change conj (v a) * (Complex.I * (fluxSymbolMat N k).mulVec v a) =
        Complex.I * (star v a * (fluxSymbolMat N k).mulVec v a)
      rw [Pi.star_apply, starRingEnd_apply]; ring
    have him : (star v ⬝ᵥ (fluxSymbolMat N k).mulVec v).im = 0 :=
      (isHermitian_fluxSymbolMat N k).im_star_dotProduct_mulVec_self v
    rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_zero]
  have hre : HasSum (fun _ : Fin 3 → ℤ ↦ (0 : ℝ)) (inner ℝ u.1 (fluxDiv u)) := by
    have hmap := ContinuousLinearMap.hasSum Complex.reCLM hsum_tot
    refine hmap.congr_fun fun k ↦ ?_
    exact (hterm_re k).symm
  rw [real_inner_comm]
  exact hre.unique hasSum_zero

/-- A priori $L^2$ energy estimate for `IsContinuumPNSolution` under general positive bounds
$\varepsilon > 0$, $\sigma_{\mathrm{t}} \ge \sigma_{\mathrm{t}}^{\min} > 0$,
$\sigma_{\mathrm{a}} \ge \sigma_{\mathrm{a}}^{\min} > 0$. -/
theorem norm_le_of_isContinuumPNSolution_of_bounds {N : ℕ} {ε σt_min σa_min : ℝ}
    (hε : 0 < ε) (ht_pos : 0 < σt_min) (ha_pos : 0 < σa_min)
    {σ_t σ_a : T3 → ℝ} {hσ_t : MemLp σ_t ⊤ volume} {hσ_a : MemLp σ_a ⊤ volume}
    (ht_ae : ∀ᵐ x ∂volume, σt_min ≤ σ_t x) (ha_ae : ∀ᵐ x ∂volume, σa_min ≤ σ_a x)
    {f : T3 → S2 → ℝ} {hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)}
    {u : PeriodicFluxSpace N} (hu : IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf u) :
    ‖u.1‖ ≤ (ε / min (ε * σa_min) (σt_min / ε)) * ‖pnMomentFLp N f hf‖ := by
  let c_Q : ℝ := min (ε * σa_min) (σt_min / ε)
  have hc_pos : 0 < c_Q := lt_min (mul_pos hε ha_pos) (div_pos ht_pos hε)
  by_cases hu0 : u.1 = 0
  · rw [hu0, norm_zero]
    exact mul_nonneg (div_nonneg hε.le hc_pos.le) (norm_nonneg _)
  · have hq_ae (a : Fin (pnDim N)) : ∀ᵐ x ∂volume, c_Q ≤ qDiagCoeff ε σ_t σ_a a x := by
      filter_upwards [ht_ae, ha_ae] with x htx hax
      rw [qDiagCoeff_apply]; split_ifs
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hax hε.le)
      · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right htx hε.le)
    have hinner := congrArg (fun z : PNL2 N ↦ inner ℝ z u.1) hu
    rw [inner_add_left, inner_fluxDiv_self u, zero_add, inner_smul_left,
      RCLike.conj_to_real] at hinner
    have hlow : c_Q * ‖u.1‖ ^ 2 ≤ ε * inner ℝ (pnMomentFLp N f hf) u.1 := by
      rw [← hinner]
      exact inner_pnQOp_self_ge hσ_t hσ_a hq_ae u.1
    have hupp : ε * inner ℝ (pnMomentFLp N f hf) u.1 ≤ ε * (‖pnMomentFLp N f hf‖ * ‖u.1‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hε.le
    have hmul : c_Q * ‖u.1‖ ^ 2 ≤ ε * ‖pnMomentFLp N f hf‖ * ‖u.1‖ := by linarith
    have hunorm : 0 < ‖u.1‖ := norm_pos_iff.mpr hu0
    have hstep : c_Q * ‖u.1‖ ≤ ε * ‖pnMomentFLp N f hf‖ :=
      le_of_mul_le_mul_right (by linarith [show c_Q * ‖u.1‖ * ‖u.1‖ = c_Q * ‖u.1‖ ^ 2 by ring])
        hunorm
    calc ‖u.1‖ = (c_Q * ‖u.1‖) / c_Q := by field_simp [hc_pos.ne']
      _ ≤ (ε * ‖pnMomentFLp N f hf‖) / c_Q := div_le_div_of_nonneg_right hstep hc_pos.le
      _ = (ε / c_Q) * ‖pnMomentFLp N f hf‖ := by ring

/-- A priori $L^2$ energy estimate for `IsContinuumPNSolution` under `RTEStandingAssumptions`. -/
theorem norm_le_of_isContinuumPNSolution {N : ℕ} {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) {σs_min σa_min : ℝ}
    (hs_pos : 0 < σs_min) (hs_ae : ∀ᵐ x ∂volume, σs_min ≤ sigmaScattEps σ_t σ_a ε x)
    (ha_pos : 0 < σa_min) (ha_ae : ∀ᵐ x ∂volume, σa_min ≤ σ_a x)
    {u : PeriodicFluxSpace N}
    (hu : IsContinuumPNSolution N ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
      f h.source_memLp_two u) :
    ‖u.1‖ ≤ (ε / min (ε * σa_min) ((σs_min + ε ^ 2 * σa_min) / ε)) *
      ‖h.source_memLp_two.toLp (Function.uncurry f)‖ := by
  have ht_pos : 0 < σs_min + ε ^ 2 * σa_min := by
    have hε := h.eps_pos; positivity
  have ht_ae : ∀ᵐ x ∂volume, σs_min + ε ^ 2 * σa_min ≤ σ_t x := by
    filter_upwards [hs_ae, ha_ae] with x hs ha
    simp only [sigmaScattEps_apply] at hs
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith [mul_le_mul_of_nonneg_left ha hε2]
  have h1 := norm_le_of_isContinuumPNSolution_of_bounds h.eps_pos ht_pos ha_pos ht_ae ha_ae hu
  have hc_pos : 0 < min (ε * σa_min) ((σs_min + ε ^ 2 * σa_min) / ε) :=
    lt_min (mul_pos h.eps_pos ha_pos) (div_pos ht_pos h.eps_pos)
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_pnMomentFLp_le N f h.source_memLp_two)
    (div_nonneg h.eps_pos.le hc_pos.le))

/-- Every periodic $C^1$ moment vector `uVec` lies in `PeriodicFluxSpace N`, and its weak flux
divergence coincides with the classical pointwise $\mathbf{A} \cdot \nabla \mathbf{u}$. -/
theorem isWeakPeriodicFluxDiv_of_isPeriodicC1 {N : ℕ} (uVec : Fin (pnDim N) → T3 → ℝ)
    (hu : ∀ a : Fin (pnDim N), IsPeriodicC1 (uVec a)) :
    let uLp : PNL2 N := WithLp.toLp 2 fun a ↦
      ContinuousMap.toLp 2 volume ℝ ⟨uVec a, (isPeriodicC1_iff.mp (hu a)).1⟩
    let gVec : Fin (pnDim N) → T3 → ℝ := fun b x ↦
      ∑ i : Fin 3, ∑ a : Fin (pnDim N),
        fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1)
    let hg : ∀ b, Continuous (gVec b) := fun _ ↦
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun a _ ↦
        continuous_const.mul ((isPeriodicC1_iff.mp (hu a)).2.2 i)
    let gLp : PNL2 N := WithLp.toLp 2 fun b ↦
      ContinuousMap.toLp 2 volume ℝ ⟨gVec b, hg b⟩
    IsWeakPeriodicFluxDiv uLp gLp := by
  intro uLp gVec hg gLp
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff]
  intro k; ext b
  have hm_u (a : Fin (pnDim N)) :
      UnitAddTorus.mFourierCoeff (ofRealLp (uLp a)) k =
        UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (uVec a x : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
    refine integral_congr_ae ?_
    have hcont : (uLp a : T3 → ℝ) =ᵐ[volume] uVec a :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3)
        ⟨uVec a, (isPeriodicC1_iff.mp (hu a)).1⟩
    filter_upwards [coeFn_ofRealLp (uLp a), hcont] with x hx1 hx2
    rw [hx1, hx2]
  have hm_g :
      UnitAddTorus.mFourierCoeff (ofRealLp (gLp b)) k =
        UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (gVec b x : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
    refine integral_congr_ae ?_
    have hcont : (gLp b : T3 → ℝ) =ᵐ[volume] gVec b :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3) ⟨gVec b, hg b⟩
    filter_upwards [coeFn_ofRealLp (gLp b), hcont] with x hx1 hx2
    rw [hx1, hx2]
  rw [hm_g]
  simp_rw [hm_u]
  have hint (i : Fin 3) (a : Fin (pnDim N)) :
      Integrable (fun x : T3 ↦ UnitAddTorus.mFourier (-k) x *
        ((fluxMat N i b a : ℂ) * (torusFDeriv (uVec a) x (EuclideanSpace.single i 1) : ℂ)))
        volume := by
    have hc : Continuous (fun x : T3 ↦ UnitAddTorus.mFourier (-k) x *
        ((fluxMat N i b a : ℂ) * (torusFDeriv (uVec a) x (EuclideanSpace.single i 1) : ℂ))) :=
      (UnitAddTorus.mFourier (-k)).continuous.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp ((isPeriodicC1_iff.mp (hu a)).2.2 i)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_int :
      UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (gVec b x : ℂ)) k =
        ∑ i : Fin 3, ∑ a : Fin (pnDim N), (fluxMat N i b a : ℂ) *
          UnitAddTorus.mFourierCoeff
            (fun x : T3 ↦ (torusFDeriv (uVec a) x (EuclideanSpace.single i 1) : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul, gVec]
    have hfun : (fun x : T3 ↦ UnitAddTorus.mFourier (-k) x *
          ((∑ i : Fin 3, ∑ a : Fin (pnDim N),
            fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1) : ℝ) : ℂ)) =
        fun x : T3 ↦ ∑ i : Fin 3, ∑ a : Fin (pnDim N), UnitAddTorus.mFourier (-k) x *
          ((fluxMat N i b a : ℂ) *
            (torusFDeriv (uVec a) x (EuclideanSpace.single i 1) : ℂ)) := by
      ext x; push_cast; simp only [Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint i a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦ hint i a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hsum_int]
  simp_rw [fun i a ↦ mFourierCoeff_ofReal_torusFDeriv (hu a) i k]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, fluxSymbolMat_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- Exact $\mathbb{P}_N$-Galerkin projection of the steady RTE operator on a periodic $C^1$
$P_N$ expansion $u_{\mathrm{PN}}(x, \omega) = \sum_a u_a(x) m_a(\omega)$. -/
theorem galerkin_pnExpansion_eq {N : ℕ} {ε : ℝ} (σ_t σ_a : T3 → ℝ)
    (uVec : Fin (pnDim N) → T3 → ℝ) (hu : ∀ a : Fin (pnDim N), IsPeriodicC1 (uVec a))
    (b : Fin (pnDim N)) (x : T3) :
    ∫ ω : S2, pnBasis N b ω *
        (torusFDeriv (fun y ↦ pnExpansion N (fun a ↦ uVec a y) ω) x (ω : E3) +
          (σ_t x / ε) * pnExpansion N (fun a ↦ uVec a x) ω -
          (σ_t x / ε - ε * σ_a x) * angularAvg (pnExpansion N (fun a ↦ uVec a x))) ∂sphereMeas =
      (∑ i : Fin 3, ∑ a : Fin (pnDim N),
        fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) +
        qDiagCoeff ε σ_t σ_a b x * uVec b x := by
  have hω_vec (ω : S2) :
      (ω : E3) = ∑ i : Fin 3, ((ω : E3) i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  have hderiv (ω : S2) :
      torusFDeriv (fun y ↦ pnExpansion N (fun a ↦ uVec a y) ω) x (ω : E3) =
        ∑ i : Fin 3, ∑ a : Fin (pnDim N),
          ((ω : E3) i * pnBasis N a ω) * torusFDeriv (uVec a) x (EuclideanSpace.single i 1) := by
    have hfd : HasFDerivAt
        (fun h : E3 ↦ pnExpansion N (fun a ↦ uVec a (x + toUnitAddTorus h)) ω)
        (∑ a : Fin (pnDim N), (pnBasis N a ω) • torusFDeriv (uVec a) x) 0 := by
      have hfun : (fun h : E3 ↦ pnExpansion N (fun a ↦ uVec a (x + toUnitAddTorus h)) ω) =
          ∑ a : Fin (pnDim N), fun h : E3 ↦ pnBasis N a ω * uVec a (x + toUnitAddTorus h) := by
        ext h; simp [pnExpansion_apply, mul_comm]
      rw [hfun]
      have hterm (a : Fin (pnDim N)) : HasFDerivAt
          (fun h : E3 ↦ pnBasis N a ω * uVec a (x + toUnitAddTorus h))
          ((pnBasis N a ω) • torusFDeriv (uVec a) x) 0 := by
        rw [torusFDeriv_def]
        exact ((isPeriodicC1_iff.mp (hu a)).2.1 x).hasFDerivAt.const_mul (pnBasis N a ω)
      exact HasFDerivAt.sum fun a _ ↦ hterm a
    rw [torusFDeriv_def, hfd.fderiv]
    conv_lhs => rw [hω_vec ω]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have h0_const (ω : S2) : angularAvg (pnExpansion N (fun a ↦ uVec a x)) =
      uVec 0 x * pnBasis N 0 ω := by
    rw [angularAvg_pnExpansion, pnBasis_apply, modeDeg_zero, modeOrder_zero,
      realHarmonic_zero_zero, div_eq_mul_inv, one_div]
  have hint_stream (i : Fin 3) (a : Fin (pnDim N)) : Integrable (fun ω : S2 ↦
      ((ω : E3) i * pnBasis N b ω * pnBasis N a ω) *
        torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) sphereMeas :=
    integrable_of_continuous_sphereMeas ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      continuous_subtype_val).mul (pnBasis N b).continuous).mul
        (pnBasis N a).continuous |>.mul continuous_const)
  have hint_react (a : Fin (pnDim N)) : Integrable (fun ω : S2 ↦
      ((σ_t x / ε) * uVec a x) * (pnBasis N b ω * pnBasis N a ω)) sphereMeas :=
    integrable_of_continuous_sphereMeas (continuous_const.mul
      ((pnBasis N b).continuous.mul (pnBasis N a).continuous))
  have hint_scatt : Integrable (fun ω : S2 ↦
      ((σ_t x / ε - ε * σ_a x) * uVec 0 x) * (pnBasis N b ω * pnBasis N 0 ω)) sphereMeas :=
    integrable_of_continuous_sphereMeas (continuous_const.mul
      ((pnBasis N b).continuous.mul (pnBasis N 0).continuous))
  have hint_S : Integrable (fun ω : S2 ↦ ∑ i : Fin 3, ∑ a : Fin (pnDim N),
      ((ω : E3) i * pnBasis N b ω * pnBasis N a ω) *
        torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) sphereMeas :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint_stream i a
  have hint_R : Integrable (fun ω : S2 ↦
      (∑ a : Fin (pnDim N), ((σ_t x / ε) * uVec a x) * (pnBasis N b ω * pnBasis N a ω)) -
        ((σ_t x / ε - ε * σ_a x) * uVec 0 x) * (pnBasis N b ω * pnBasis N 0 ω)) sphereMeas :=
    (integrable_finsetSum _ fun a _ ↦ hint_react a).sub hint_scatt
  have hrew : (fun ω : S2 ↦ pnBasis N b ω *
        (torusFDeriv (fun y ↦ pnExpansion N (fun a ↦ uVec a y) ω) x (ω : E3) +
          (σ_t x / ε) * pnExpansion N (fun a ↦ uVec a x) ω -
          (σ_t x / ε - ε * σ_a x) * angularAvg (pnExpansion N (fun a ↦ uVec a x)))) =
      fun ω : S2 ↦ (∑ i : Fin 3, ∑ a : Fin (pnDim N),
          ((ω : E3) i * pnBasis N b ω * pnBasis N a ω) *
            torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) +
        ((∑ a : Fin (pnDim N), ((σ_t x / ε) * uVec a x) * (pnBasis N b ω * pnBasis N a ω)) -
          ((σ_t x / ε - ε * σ_a x) * uVec 0 x) * (pnBasis N b ω * pnBasis N 0 ω)) := by
    ext ω
    rw [hderiv ω, pnExpansion_apply, h0_const ω, mul_sub, mul_add]
    have hT1 : pnBasis N b ω *
        (∑ i : Fin 3, ∑ a : Fin (pnDim N),
          ((ω : E3) i * pnBasis N a ω) * torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) =
        ∑ i : Fin 3, ∑ a : Fin (pnDim N),
          ((ω : E3) i * pnBasis N b ω * pnBasis N a ω) *
            torusFDeriv (uVec a) x (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hT2 : pnBasis N b ω * ((σ_t x / ε) * ∑ a : Fin (pnDim N), uVec a x * pnBasis N a ω) =
        ∑ a : Fin (pnDim N), ((σ_t x / ε) * uVec a x) * (pnBasis N b ω * pnBasis N a ω) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hT1, hT2]; ring
  rw [hrew, integral_add hint_S hint_R,
    integral_sub (integrable_finsetSum _ fun a _ ↦ hint_react a) hint_scatt]
  have hS : (∫ ω : S2, ∑ i : Fin 3, ∑ a : Fin (pnDim N),
        ((ω : E3) i * pnBasis N b ω * pnBasis N a ω) *
          torusFDeriv (uVec a) x (EuclideanSpace.single i 1) ∂sphereMeas) =
      ∑ i : Fin 3, ∑ a : Fin (pnDim N),
        fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint_stream i a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦ hint_stream i a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_mul_const, fluxMat_apply]
  have hR1 : (∫ ω : S2, ∑ a : Fin (pnDim N),
        ((σ_t x / ε) * uVec a x) * (pnBasis N b ω * pnBasis N a ω) ∂sphereMeas) =
      (σ_t x / ε) * uVec b x := by
    rw [integral_finsetSum _ fun a _ ↦ hint_react a]
    simp_rw [integral_const_mul, integral_pnBasis_mul, mul_ite, mul_one, mul_zero]
    simp
  have hR2 : (∫ ω : S2, ((σ_t x / ε - ε * σ_a x) * uVec 0 x) *
        (pnBasis N b ω * pnBasis N 0 ω) ∂sphereMeas) =
      (if b.1 = 0 then (σ_t x / ε - ε * σ_a x) * uVec 0 x else 0) := by
    rw [integral_const_mul, integral_pnBasis_mul]
    by_cases hb : b = 0
    · subst hb; simp
    · have hb1 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb, hb1]
  rw [hS, hR1, hR2, qDiagCoeff_apply]
  by_cases hb0 : b.1 = 0
  · have hb : b = 0 := Fin.ext hb0; subst hb; simp; ring
  · simp [hb0]

/-- A periodic $C^1$ moment vector solves `IsContinuumPNSolution` if and only if it satisfies
the strong $P_N$ system almost everywhere. -/
theorem isContinuumPNSolution_iff_strongPN_of_isPeriodicC1 {N : ℕ} {ε : ℝ}
    {σ_t σ_a : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    {f : T3 → S2 → ℝ} (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (uVec : Fin (pnDim N) → T3 → ℝ) (hu : ∀ a : Fin (pnDim N), IsPeriodicC1 (uVec a)) :
    let uLp : PNL2 N := WithLp.toLp 2 fun a ↦
      ContinuousMap.toLp 2 volume ℝ ⟨uVec a, (isPeriodicC1_iff.mp (hu a)).1⟩
    let uW : PeriodicFluxSpace N :=
      ⟨uLp, mem_periodicFluxSpace_iff.mpr ⟨_, isWeakPeriodicFluxDiv_of_isPeriodicC1 uVec hu⟩⟩
    IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf uW ↔
      ∀ b : Fin (pnDim N), ∀ᵐ x ∂volume,
        (∑ i : Fin 3, ∑ a : Fin (pnDim N),
          fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1)) +
          qDiagCoeff ε σ_t σ_a b x * uVec b x =
        ε * ∫ ω : S2, pnBasis N b ω * f x ω ∂sphereMeas := by
  intro uLp uW
  let gVec : Fin (pnDim N) → T3 → ℝ := fun b x ↦
    ∑ i : Fin 3, ∑ a : Fin (pnDim N),
      fluxMat N i b a * torusFDeriv (uVec a) x (EuclideanSpace.single i 1)
  have hg_cont (b : Fin (pnDim N)) : Continuous (gVec b) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun a _ ↦
      continuous_const.mul ((isPeriodicC1_iff.mp (hu a)).2.2 i)
  let gLp : PNL2 N := WithLp.toLp 2 fun b ↦
    ContinuousMap.toLp 2 volume ℝ ⟨gVec b, hg_cont b⟩
  have hflux : fluxDiv uW = gLp :=
    fluxDiv_eq_of_isWeakPeriodicFluxDiv (isWeakPeriodicFluxDiv_of_isPeriodicC1 uVec hu)
  rw [isContinuumPNSolution_iff, hflux]
  constructor
  · intro hsol b
    have hcomp := congrArg (fun z : PNL2 N ↦ z b) hsol
    have hq := coeFn_pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b
    have hf_ae := coeFn_pnMomentFLp N f hf b
    have hg_ae : (gLp b : T3 → ℝ) =ᵐ[volume] gVec b :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3) ⟨gVec b, hg_cont b⟩
    have hu_ae : (uLp b : T3 → ℝ) =ᵐ[volume] uVec b :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3)
        ⟨uVec b, (isPeriodicC1_iff.mp (hu b)).1⟩
    filter_upwards [hq, hf_ae, hg_ae, hu_ae,
      Lp.coeFn_add (gLp b) (pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b),
      Lp.coeFn_smul ε (pnMomentFLp N f hf b)] with x hqx hfx hgx hux hadd hsm
    have hx := congrArg (fun w : Lp ℝ 2 (volume : Measure T3) ↦ w x) hcomp
    change (gLp b + pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b) x = (ε • pnMomentFLp N f hf b) x at hx
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hgx, hqx, hux, hfx] at hx
    exact hx
  · intro hpde
    apply PiLp.ext; intro b; ext1
    have hq := coeFn_pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b
    have hf_ae := coeFn_pnMomentFLp N f hf b
    have hg_ae : (gLp b : T3 → ℝ) =ᵐ[volume] gVec b :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3) ⟨gVec b, hg_cont b⟩
    have hu_ae : (uLp b : T3 → ℝ) =ᵐ[volume] uVec b :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure T3)
        ⟨uVec b, (isPeriodicC1_iff.mp (hu b)).1⟩
    filter_upwards [hpde b, hq, hf_ae, hg_ae, hu_ae,
      Lp.coeFn_add (gLp b) (pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b),
      Lp.coeFn_smul ε (pnMomentFLp N f hf b)] with x hx hqx hfx hgx hux hadd hsm
    change (gLp b + pnQOp N ε σ_t σ_a hσ_t hσ_a uLp b) x = (ε • pnMomentFLp N f hf b) x
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hgx, hqx, hux, hfx]
    exact hx

/-- Whenever a classical periodic $C^1$ $P_N$ expansion solves `IsSteadyRTESolution`
pointwise, its moment vector belongs to `PeriodicFluxSpace N` and solves
`IsContinuumPNSolution`. -/
theorem isContinuumPNSolution_of_isSteadyRTESolution_pnExpansion {N : ℕ} {ε : ℝ}
    {σ_t σ_a : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    {f : T3 → S2 → ℝ} (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (uVec : Fin (pnDim N) → T3 → ℝ) (hu : ∀ a : Fin (pnDim N), IsPeriodicC1 (uVec a))
    (hrte : IsSteadyRTESolution ε σ_t σ_a f (fun x ω ↦ pnExpansion N (fun a ↦ uVec a x) ω)) :
    let uLp : PNL2 N := WithLp.toLp 2 fun a ↦
      ContinuousMap.toLp 2 volume ℝ ⟨uVec a, (isPeriodicC1_iff.mp (hu a)).1⟩
    let uW : PeriodicFluxSpace N :=
      ⟨uLp, mem_periodicFluxSpace_iff.mpr ⟨_, isWeakPeriodicFluxDiv_of_isPeriodicC1 uVec hu⟩⟩
    IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf uW := by
  refine (isContinuumPNSolution_iff_strongPN_of_isPeriodicC1 hσ_t hσ_a hf uVec hu).mpr
    fun b ↦ ?_
  filter_upwards with x
  rw [← galerkin_pnExpansion_eq σ_t σ_a uVec hu b x]
  have hpt (ω : S2) :
      pnBasis N b ω *
        (torusFDeriv (fun y ↦ pnExpansion N (fun a ↦ uVec a y) ω) x (ω : E3) +
          (σ_t x / ε) * pnExpansion N (fun a ↦ uVec a x) ω -
          (σ_t x / ε - ε * σ_a x) * angularAvg (pnExpansion N (fun a ↦ uVec a x))) =
      ε * (pnBasis N b ω * f x ω) := by
    have hω := (isSteadyRTESolution_iff.mp hrte).2.2 x ω
    have hsub :
        torusFDeriv (fun y ↦ pnExpansion N (fun a ↦ uVec a y) ω) x (ω : E3) +
          (σ_t x / ε) * pnExpansion N (fun a ↦ uVec a x) ω -
          (σ_t x / ε - ε * σ_a x) * angularAvg (pnExpansion N (fun a ↦ uVec a x)) =
        ε * f x ω := by
      linear_combination hω
    rw [hsub]; ring
  simp_rw [hpt, integral_const_mul]

/-! ### Section 3: Continuum $P_N$ Well-Posedness and Non-Vacuity -/

private theorem existsUnique_fixedPoint_of_contractingWith {α : Type*} [MetricSpace α]
    [Nonempty α] [CompleteSpace α] {K : ℝ≥0} {T : α → α} (hT : ContractingWith K T) :
    ∃! v : α, T v = v :=
  ⟨hT.fixedPoint T, hT.fixedPoint_isFixedPt, fun _ hv ↦ hT.fixedPoint_unique hv⟩

/-- General well-posedness of the continuum $P_N$ system in `PeriodicFluxSpace N` via the
shifted Fourier resolvent `fluxResolvent` and Banach's contraction mapping theorem, for any
$\varepsilon > 0$ and uniformly positive $L^\infty$ cross-sections. -/
theorem existsUnique_continuumPN_solution_of_bounds (N : ℕ) {ε σt_min σa_min : ℝ}
    (hε : 0 < ε) (ht_pos : 0 < σt_min) (ha_pos : 0 < σa_min)
    {σ_t σ_a : T3 → ℝ} (hσ_t : MemLp σ_t ⊤ volume) (hσ_a : MemLp σ_a ⊤ volume)
    (ht_ae : ∀ᵐ x ∂volume, σt_min ≤ σ_t x) (ha_ae : ∀ᵐ x ∂volume, σa_min ≤ σ_a x)
    {f : T3 → S2 → ℝ} (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ∃! u : PeriodicFluxSpace N, IsContinuumPNSolution N ε σ_t σ_a hσ_t hσ_a f hf u := by
  let c_Q : ℝ := min (ε * σa_min) (σt_min / ε)
  let M_Q : ℝ := max (ε * (eLpNorm σ_a ⊤ volume).toReal + 1)
    ((eLpNorm σ_t ⊤ volume).toReal / ε + 1)
  let μ : ℝ := (c_Q + M_Q) / 2
  obtain ⟨hc_pos, hc_lt, hμ_pos, hQ_bd⟩ :=
    norm_shift_sub_pnQOp_le_of_bounds N hε ht_pos ha_pos hσ_t hσ_a ht_ae ha_ae
  let shiftOp : PNL2 N →L[ℝ] PNL2 N :=
    μ • ContinuousLinearMap.id ℝ (PNL2 N) - pnQOp N ε σ_t σ_a hσ_t hσ_a
  let rhs : PNL2 N → PNL2 N := fun v ↦ ε • pnMomentFLp N f hf + shiftOp v
  let T_fp : PNL2 N → PNL2 N := fun v ↦ fluxResolvent N hμ_pos (rhs v)
  have hK_nn : 0 ≤ (M_Q - c_Q) / (M_Q + c_Q) := div_nonneg (by linarith) (by linarith)
  let K : ℝ≥0 := ⟨(M_Q - c_Q) / (M_Q + c_Q), hK_nn⟩
  have hK_lt : K < 1 := by
    change (M_Q - c_Q) / (M_Q + c_Q) < 1
    rw [div_lt_one (by linarith)]
    linarith
  have hLip : LipschitzWith K T_fp := LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T_fp v₁ - T_fp v₂ = fluxResolvent N hμ_pos (shiftOp (v₁ - v₂)) := by
      dsimp [T_fp, rhs]
      rw [← map_sub, add_sub_add_left_eq_sub, ← map_sub]
    rw [hdiff]
    have hres := (norm_fluxResolvent_le N hμ_pos (shiftOp (v₁ - v₂))).trans
      (mul_le_mul_of_nonneg_left (hQ_bd (v₁ - v₂)) (inv_nonneg.mpr hμ_pos.le))
    have hconst : μ⁻¹ * ((M_Q - c_Q) / 2) = (K : ℝ) := by
      have hden1 : c_Q + M_Q ≠ 0 := by linarith
      have hden2 : M_Q + c_Q ≠ 0 := by linarith
      have hK_coe : (K : ℝ) = (M_Q - c_Q) / (M_Q + c_Q) := rfl
      have hμ_coe : μ = (c_Q + M_Q) / 2 := rfl
      rw [hK_coe, hμ_coe]
      field_simp [hden1, hden2]
      ring
    calc ‖fluxResolvent N hμ_pos (shiftOp (v₁ - v₂))‖
        ≤ μ⁻¹ * (((M_Q - c_Q) / 2) * ‖v₁ - v₂‖) := hres
      _ = (K : ℝ) * ‖v₁ - v₂‖ := by rw [← mul_assoc, hconst]
  have hContr : ContractingWith K T_fp := ⟨hK_lt, hLip⟩
  obtain ⟨v₀, hv₀_fp, hv₀_uniq⟩ := existsUnique_fixedPoint_of_contractingWith hContr
  have hv₀_div : IsWeakPeriodicFluxDiv v₀ (fluxResolventDiv N hμ_pos (rhs v₀)) := by
    have h := isWeakPeriodicFluxDiv_fluxResolvent N hμ_pos (rhs v₀)
    change IsWeakPeriodicFluxDiv (T_fp v₀) _ at h
    rwa [hv₀_fp] at h
  have hv₀_mem : v₀ ∈ PeriodicFluxSpace N :=
    mem_periodicFluxSpace_iff.mpr ⟨fluxResolventDiv N hμ_pos (rhs v₀), hv₀_div⟩
  let u₀ : PeriodicFluxSpace N := ⟨v₀, hv₀_mem⟩
  refine ⟨u₀, ?_, ?_⟩
  · have hdiv_eq : fluxDiv u₀ = fluxResolventDiv N hμ_pos (rhs v₀) :=
      fluxDiv_eq_of_isWeakPeriodicFluxDiv hv₀_div
    have hres_id := fluxResolventDiv_add_smul_fluxResolvent N hμ_pos (rhs v₀)
    change fluxResolventDiv N hμ_pos (rhs v₀) + μ • T_fp v₀ = rhs v₀ at hres_id
    rw [← hdiv_eq, hv₀_fp] at hres_id
    dsimp only
    rw [isContinuumPNSolution_iff]
    dsimp only [rhs, shiftOp] at hres_id
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hres_id
    have hv : u₀.1 = v₀ := rfl
    calc fluxDiv u₀ + pnQOp N ε σ_t σ_a hσ_t hσ_a u₀.1
        = (fluxDiv u₀ + μ • v₀) - (μ • v₀ - pnQOp N ε σ_t σ_a hσ_t hσ_a v₀) := by
            rw [hv]; abel
      _ = ε • pnMomentFLp N f hf := by rw [hres_id]; abel
  · intro u hu
    rw [isContinuumPNSolution_iff] at hu
    have heq : fluxDiv u + μ • u.1 = rhs u.1 := by
      dsimp [rhs, shiftOp]
      calc fluxDiv u + μ • u.1
          = (fluxDiv u + pnQOp N ε σ_t σ_a hσ_t hσ_a u.1) +
              (μ • u.1 - pnQOp N ε σ_t σ_a hσ_t hσ_a u.1) := by abel
        _ = ε • pnMomentFLp N f hf + (μ • u.1 - pnQOp N ε σ_t σ_a hσ_t hσ_a u.1) := by rw [hu]
    have hfp : T_fp u.1 = u.1 :=
      (fluxResolvent_unique hμ_pos (isWeakPeriodicFluxDiv_fluxDiv u) heq).symm
    exact Subtype.ext (hv₀_uniq u.1 hfp)

/-- **Theorem 2.1 (`th:Pn_wellposed`, `prelim.tex:336-338`)**: under `RTEStandingAssumptions`,
the continuum $P_N$ system admits a unique solution in `PeriodicFluxSpace N`. -/
theorem existsUnique_continuumPN_solution (N : ℕ) {ε : ℝ} {σ_t σ_a : T3 → ℝ} {f : T3 → S2 → ℝ}
    (h : RTEStandingAssumptions ε σ_t σ_a f) :
    ∃! u : PeriodicFluxSpace N,
      IsContinuumPNSolution N ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
        f h.source_memLp_two u := by
  obtain ⟨σt_min, ht_pos, ht_ae⟩ := h.sigmaT_pos_bound
  obtain ⟨σa_min, ha_pos, ha_ae⟩ := h.sigmaA_pos_bound
  exact existsUnique_continuumPN_solution_of_bounds N h.eps_pos ht_pos ha_pos
    h.sigmaT_memLp_top h.sigmaA_memLp_top ht_ae ha_ae h.source_memLp_two

/-- Concrete non-vacuity and non-degeneracy witness for the continuum $P_1$ system (`ε = 1/2`,
non-constant $\sigma_{\mathrm{t}}, \sigma_{\mathrm{a}}, f$): the unique solution
`u : PeriodicFluxSpace 1` satisfies `u.1 ≠ 0` and `u.1 0 ≠ 0`. -/
theorem exists_nondegenerate_continuumPN_witness :
    ∃ (ε : ℝ) (σ_t σ_a : T3 → ℝ) (f : T3 → S2 → ℝ)
      (h : RTEStandingAssumptions ε σ_t σ_a f) (u : PeriodicFluxSpace 1),
      (¬ ∃ c : ℝ, ∀ x, σ_t x = c) ∧
      (¬ ∃ c : ℝ, ∀ x, σ_a x = c) ∧
      (¬ ∃ c : ℝ, ∀ x ω, f x ω = c) ∧
      IsContinuumPNSolution 1 ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
        f h.source_memLp_two u ∧
      (∀ u' : PeriodicFluxSpace 1,
        IsContinuumPNSolution 1 ε σ_t σ_a h.sigmaT_memLp_top h.sigmaA_memLp_top
          f h.source_memLp_two u' → u' = u) ∧
      u.1 ≠ 0 ∧ u.1 0 ≠ 0 := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas_local
  let k0 : Fin 3 → ℤ := Pi.single 0 1
  let φ : T3 → ℝ := fun x ↦ (UnitAddTorus.mFourier k0 x).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (UnitAddTorus.mFourier k0).continuous
  have hφ_abs : ∀ x : T3, |φ x| ≤ 1 := fun x ↦ by
    have h1 := (Complex.abs_re_le_norm (UnitAddTorus.mFourier k0 x)).trans
      ((UnitAddTorus.mFourier k0).norm_coe_le_norm x)
    rwa [UnitAddTorus.mFourier_norm] at h1
  let x₀ : T3 := 0
  let x₁ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
  have hφ_x₀ : φ x₀ = 1 := by simp [φ, x₀, k0, UnitAddTorus.mFourier_single]
  have hφ_x₁ : φ x₁ = -1 := by
    dsimp [φ, k0]
    rw [UnitAddTorus.mFourier_single,
      show x₁ 0 = ((1 / 2 : ℝ) : UnitAddCircle) from by
        simp [x₁, MeasureTheory.toUnitAddTorus_apply], fourier_coe_apply,
      show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ)) =
        Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
    simp
  let ε : ℝ := 1 / 2
  let σ_t : T3 → ℝ := fun x ↦ 2 + φ x
  let σ_a : T3 → ℝ := fun x ↦ 1 + φ x / 2
  let f : T3 → S2 → ℝ := fun x ω ↦ 1 + φ x + (ω : E3) 0
  have hσ_bds : ∀ x : T3, (1 ≤ σ_t x ∧ σ_t x ≤ 3) ∧ (1 / 2 ≤ σ_a x ∧ σ_a x ≤ 3 / 2) := fun x ↦ by
    have hx := abs_le.mp (hφ_abs x); dsimp [σ_t, σ_a]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hf_cont : Continuous (Function.uncurry f) :=
    ((continuous_const.add hφ_cont).comp continuous_fst).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  have hf_bound : ∀ p : T3 × S2, ‖Function.uncurry f p‖ ≤ 3 := fun p ↦ by
    have hcoord : |(p.2 : E3) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.2.2] using
        PiLp.norm_apply_le (p.2 : E3) 0
    have hp := abs_le.mp (hφ_abs p.1); have hqc := abs_le.mp hcoord
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hmemTop : ∀ {g : T3 → ℝ} (C : ℝ), Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ C) →
      MemLp g ⊤ volume := fun C hg hbd ↦
    MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hbd x).1, (hbd x).2], (hbd x).2⟩)
  have hstand : RTEStandingAssumptions ε σ_t σ_a f :=
    { eps_pos := by norm_num
      eps_lt_one := by norm_num
      sigmaT_memLp_top := hmemTop 3 (continuous_const.add hφ_cont) fun x ↦
        ⟨by linarith [(hσ_bds x).1.1], (hσ_bds x).1.2⟩
      sigmaA_memLp_top := hmemTop (3 / 2) (continuous_const.add (hφ_cont.div_const 2)) fun x ↦
        ⟨by linarith [(hσ_bds x).2.1], (hσ_bds x).2.2⟩
      sigmaS_pos_bound := ⟨5 / 8, by norm_num, Filter.Eventually.of_forall fun x ↦ by
        simp only [sigmaScattEps_apply, ε]; linarith [(hσ_bds x).1.1, (hσ_bds x).2.2]⟩
      sigmaA_pos_bound := ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun x ↦ (hσ_bds x).2.1⟩
      source_memLp_two := MemLp.of_bound hf_cont.aestronglyMeasurable 3
        (Filter.Eventually.of_forall hf_bound) }
  obtain ⟨u, hu_sol, hu_uniq⟩ := existsUnique_continuumPN_solution 1 hstand
  have hu0_ne : u.1 0 ≠ 0 := by
    intro hu0
    let φTest : Fin (pnDim 1) → T3 → ℝ := fun a _ ↦ if a = 0 then (1 : ℝ) else 0
    have hφTest : ∀ a, IsPeriodicC1 (φTest a) := fun a ↦ by
      rw [isPeriodicC1_iff]
      refine ⟨continuous_const, fun _ ↦ differentiableAt_const _, fun i ↦ ?_⟩
      simp_rw [show ∀ x : T3,
          torusFDeriv (φTest a) x (EuclideanSpace.single i 1) = 0 from fun x ↦ by
        simp [torusFDeriv_def, φTest]]
      exact continuous_const
    have hdiv_zero :=
      (isWeakPeriodicFluxDiv_iff.mp (isWeakPeriodicFluxDiv_fluxDiv u)) φTest hφTest
    have hLHS : (∑ a : Fin (pnDim 1), ∫ x : T3, fluxDiv u a x * φTest a x) =
        ∫ x : T3, fluxDiv u 0 x := by
      rw [Finset.sum_eq_single 0 (fun a _ ha ↦ by simp [φTest, ha])
        (fun hm ↦ absurd (Finset.mem_univ 0) hm)]
      simp [φTest]
    have hRHS : (∑ a : Fin (pnDim 1), ∫ x : T3, u.1 a x * ∑ i : Fin 3, ∑ b : Fin (pnDim 1),
          fluxMat 1 i a b * torusFDeriv (φTest b) x (EuclideanSpace.single i 1)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [torusFDeriv_def, φTest]
    rw [hLHS, hRHS, neg_zero] at hdiv_zero
    have hpde0 := congrArg (fun z : PNL2 1 ↦ z 0) ((isContinuumPNSolution_iff.mp hu_sol))
    have hq0 : pnQOp 1 ε σ_t σ_a hstand.sigmaT_memLp_top hstand.sigmaA_memLp_top u.1 0 = 0 := by
      ext1
      filter_upwards [coeFn_pnQOp 1 ε σ_t σ_a hstand.sigmaT_memLp_top
        hstand.sigmaA_memLp_top u.1 0] with x hqx
      simp [hqx, hu0]
    have hflux0 : fluxDiv u 0 = ε • pnMomentFLp 1 f hstand.source_memLp_two 0 := by
      simpa [hq0] using hpde0
    have hint_eq : ∫ x : T3, fluxDiv u 0 x =
        ε * Real.sqrt (4 * Real.pi) * ∫ x : T3, (1 + φ x) := by
      rw [hflux0, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ε (pnMomentFLp 1 f hstand.source_memLp_two 0),
        pnMomentFLp_zero 1 f hstand.source_memLp_two] with x hsm hz
      rw [hsm, Pi.smul_apply, smul_eq_mul, hz]
      have havg : angularAvg (f x) = 1 + φ x := by
        rw [angularAvg_def]
        have h0 : ∫ _ω : S2, (1 + φ x : ℝ) ∂sphereMeas = (4 * Real.pi) * (1 + φ x) := by
          rw [integral_const, smul_eq_mul, sphereMeas_univ_real]
        have hcoord : ∫ ω : S2, (ω : E3) 0 ∂sphereMeas = 0 := by
          have h0_val (ω : S2) : pnBasis 1 0 ω = 1 / Real.sqrt (4 * Real.pi) := by
            rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
          have hp0 : permMatP 0 0 = 0 := by norm_num [permMatP_def]
          have hp1 : permMatP 0 1 = 0 := by norm_num [permMatP_def]
          have hp2 : permMatP 0 2 = 1 := by norm_num [permMatP_def]
          have h1 (ω : S2) : (ω : E3) 0 =
              Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3) *
                (pnBasis 1 0 ω * pnBasis 1 (l1Idx 1 le_rfl 2) ω) := by
            rw [coord_eq_sqrt_mul_sum_permMatP le_rfl 0 ω, Fin.sum_univ_three, hp0, hp1, hp2,
              zero_mul, zero_mul, one_mul, zero_add, zero_add, h0_val ω]
            have hne : Real.sqrt (4 * Real.pi) ≠ 0 :=
              (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hne]
          simp_rw [h1, integral_const_mul, integral_pnBasis_mul]
          simp [(l1Idx_ne_zero le_rfl 2).symm]
        have hadd : (fun ω : S2 ↦ f x ω) = fun ω : S2 ↦ (1 + φ x) + (ω : E3) 0 := by
          ext ω; simp [f]
        have hint_c : Integrable (fun _ω : S2 ↦ (1 + φ x : ℝ)) sphereMeas :=
          integrable_of_continuous_sphereMeas continuous_const
        have hint_coord : Integrable (fun ω : S2 ↦ (ω : E3) 0) sphereMeas :=
          integrable_of_continuous_sphereMeas
            ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)
        rw [hadd, integral_add hint_c hint_coord, h0, hcoord, add_zero]
        have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]
      rw [havg]; ring
    have hphi_int : ∫ x : T3, φ x = 0 := by
      have hk0_ne : k0 ≠ 0 := by
        intro h
        have := congrFun h 0
        simp [k0] at this
      have h0 : ∫ x : T3, UnitAddTorus.mFourier (-k0) x = 0 :=
        MeasureTheory.integral_mFourier_neg_eq_zero hk0_ne
      have hint_mF : Integrable (fun x : T3 ↦ UnitAddTorus.mFourier (-k0) x) volume :=
        (UnitAddTorus.mFourier (-k0)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hre := congrArg Complex.re h0
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_mF] at hre
      have heq : (fun x : T3 ↦ Complex.reCLM (UnitAddTorus.mFourier (-k0) x)) = φ := by
        ext x; simp [φ, UnitAddTorus.mFourier_neg, Complex.reCLM_apply]
      change (∫ x : T3, Complex.reCLM (UnitAddTorus.mFourier (-k0) x)) = 0 at hre
      rwa [heq] at hre
    have hone_int : ∫ x : T3, (1 + φ x) = 1 := by
      have hint1 : Integrable (fun _x : T3 ↦ (1 : ℝ)) volume :=
        continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintφ : Integrable φ volume :=
        hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint1 hintφ, integral_const, smul_eq_mul, hphi_int, add_zero]
      simp [Measure.real_def]
    rw [hint_eq, hone_int, mul_one] at hdiv_zero
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < ε * Real.sqrt (4 * Real.pi) := by positivity
    linarith
  have hu_ne : u.1 ≠ 0 := fun h0 ↦ hu0_ne (by simp [h0])
  refine ⟨ε, σ_t, σ_a, f, hstand, u, ?_, ?_, ?_, hu_sol, hu_uniq, hu_ne, hu0_ne⟩
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_t] at h0 h1; linarith
  · rintro ⟨c, hc⟩; have h0 := hc x₀; have h1 := hc x₁; dsimp [σ_a] at h0 h1; linarith
  · rintro ⟨c, hc⟩
    let ω₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    have h0 := hc x₀ ω₀; have h1 := hc x₁ ω₀; dsimp [f] at h0 h1; linarith

end Papers.arxiv_2404_10159
