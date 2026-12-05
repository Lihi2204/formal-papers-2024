module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Decoupling
   technology for systems of evolutionary equations", arXiv:2408.13553v1,
   https://arxiv.org/abs/2408.13553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AdditiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorDifference
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Problem Statement and Operator-Difference Stability Foundations

Formalization of Section 2 and Lemmas 1--3 of Petr N. Vabishchevich, *"Decoupling technology for
systems of evolutionary equations"* (`arXiv:2408.13553v1`):
1. Equivalence between componentwise first-order linear evolutionary systems on finite `L²`
   direct sums `PiLp 2 H` and the vector Cauchy problem `du/dt + A u = 0`, `u(0) = u₀`.
2. Block self-adjointness (`A α β = (A β α).adjoint`) and block positive-definiteness criteria
   for `blockMatrixOp A` on `PiLp 2 H`.
3. Explicit exponential solution `NormedSpace.exp (-t • A) u₀` and continuous energy-norm
   stability `‖u t‖_D ≤ ‖u 0‖_D` for `D ∈ {A⁻¹, I, A}` (and general commuting `D > 0`).
4. Weighted two-level operator-difference scheme `IsWeightedScheme` (`B = I`), unconditional
   stability in `D ∈ {A⁻¹, I, A}` for `σ ≥ 1 / 2`, and the coupled componentwise linear system
   at each time step.
5. Auxiliary stability lemmas `lemma_1`, `lemma_2`, and `lemma_3` for two-level, three-level,
   and weighted two-level operator-difference schemes.

## Main declarations

- `Papers.arxiv_2408_13553.IsComponentwiseCauchy`,
  `Papers.arxiv_2408_13553.IsVectorCauchy`,
  `Papers.arxiv_2408_13553.isComponentwiseCauchy_iff_isVectorCauchy`
- `Papers.arxiv_2408_13553.blockMatrixOp_isSelfAdjoint_iff`,
  `Papers.arxiv_2408_13553.blockMatrixOp_isPosDefOp_iff`
- `Papers.arxiv_2408_13553.cauchySolution_hasDerivAt`,
  `Papers.arxiv_2408_13553.cauchySolution_zero`,
  `Papers.arxiv_2408_13553.continuousCauchy_norm_le`,
  `Papers.arxiv_2408_13553.continuousCauchy_deformedNorm_le`,
  `Papers.arxiv_2408_13553.continuousCauchy_stability_one`,
  `Papers.arxiv_2408_13553.continuousCauchy_stability_A`,
  `Papers.arxiv_2408_13553.continuousCauchy_stability_inv`
- `Papers.arxiv_2408_13553.IsWeightedScheme`,
  `Papers.arxiv_2408_13553.weightedScheme_stability_one`,
  `Papers.arxiv_2408_13553.weightedScheme_stability_A`,
  `Papers.arxiv_2408_13553.weightedScheme_stability_inv`,
  `Papers.arxiv_2408_13553.weightedSchemeStep_blockMatrixOp_iff`
- `Papers.arxiv_2408_13553.lemma_1`, `Papers.arxiv_2408_13553.lemma_2`,
  `Papers.arxiv_2408_13553.lemma_3`

## Source correspondence

- `DC-sys.tex` (Section 2, Lemmas 1--3):
  - Equations `(2.1)`--`(2.4)`: `IsComponentwiseCauchy`, `IsVectorCauchy`,
    `isComponentwiseCauchy_iff_isVectorCauchy`.
  - Equation `(2.5)`: `blockMatrixOp_isSelfAdjoint_iff`, `blockMatrixOp_isPosDefOp_iff`.
  - Equation `(2.6)`: `cauchySolution_hasDerivAt`, `cauchySolution_zero`,
    `continuousCauchy_norm_le`, `continuousCauchy_deformedNorm_le`,
    `continuousCauchy_stability_one`, `continuousCauchy_stability_A`,
    `continuousCauchy_stability_inv`.
  - Equations `(2.7)`--`(2.9)` and coupled step system: `IsWeightedScheme`,
    `weightedScheme_stability_one`, `weightedScheme_stability_A`,
    `weightedScheme_stability_inv`, `weightedSchemeStep_iff_linearEq`,
    `existsUnique_weightedSchemeStep`, `weightedSchemeStep_blockMatrixOp_iff`.
  - Lemma 1: `lemma_1`.
  - Lemma 2: `lemma_2`.
  - Lemma 3: `lemma_3`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap NumericalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2408_13553

/-! ### Componentwise vs. Vector Evolutionary Cauchy Problem -/

section EvolutionarySystem

/-- Componentwise homogeneous first-order evolutionary Cauchy problem on `PiLp 2 H` over `(0, T]`:
continuity of each component on `[0, T]`, `d(u α)/dt + ∑ β, A α β (u β) = 0` on `(0, T]`,
and `u 0 α = u₀ α` for all `α`. -/
def IsComponentwiseCauchy {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    (A : ∀ α β, H β →L[ℝ] H α) (T : ℝ) (u : ℝ → PiLp 2 H) (u₀ : PiLp 2 H) : Prop :=
  (∀ α : ι, ContinuousOn (fun s ↦ u s α) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ α : ι, HasDerivAt (fun s ↦ u s α) (-∑ β : ι, A α β (u t β)) t) ∧
    (∀ α : ι, u 0 α = u₀ α)

@[simp, grind =]
theorem isComponentwiseCauchy_iff {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    (A : ∀ α β, H β →L[ℝ] H α) (T : ℝ) (u : ℝ → PiLp 2 H) (u₀ : PiLp 2 H) :
    IsComponentwiseCauchy A T u u₀ ↔
      (∀ α : ι, ContinuousOn (fun s ↦ u s α) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ α : ι, HasDerivAt (fun s ↦ u s α) (-∑ β : ι, A α β (u t β)) t) ∧
        (∀ α : ι, u 0 α = u₀ α) :=
  Iff.rfl

/-- Vector homogeneous first-order evolutionary Cauchy problem `du/dt + A u = 0` on `(0, T]`,
continuous on `[0, T]`, with `u(0) = u₀`. -/
def IsVectorCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (T : ℝ) (u : ℝ → E) (u₀ : E) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioc 0 T, HasDerivAt u (-A (u t)) t) ∧ u 0 = u₀

@[simp, grind =]
theorem isVectorCauchy_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (T : ℝ) (u : ℝ → E) (u₀ : E) :
    IsVectorCauchy A T u u₀ ↔
      ContinuousOn u (Set.Icc 0 T) ∧ (∀ t ∈ Set.Ioc 0 T, HasDerivAt u (-A (u t)) t) ∧
        u 0 = u₀ :=
  Iff.rfl

private lemma clm_comp_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ L (f s)) (L f') t := by
  have h := L.hasFDerivAt.comp t hf
  have heq : L.comp (ContinuousLinearMap.toSpanSingleton ℝ f') =
      ContinuousLinearMap.toSpanSingleton ℝ (L f') := by
    ext
    simp
  rwa [heq] at h

/-- Equivalence between the componentwise evolutionary system `(2.1)`--`(2.2)` and the vector
Cauchy problem `(2.3)`--`(2.4)` for `blockMatrixOp A` on `PiLp 2 H` over `(0, T]`. -/
theorem isComponentwiseCauchy_iff_isVectorCauchy {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    (A : ∀ α β, H β →L[ℝ] H α) (T : ℝ) (u : ℝ → PiLp 2 H) (u₀ : PiLp 2 H) :
    IsComponentwiseCauchy A T u u₀ ↔ IsVectorCauchy (blockMatrixOp A) T u u₀ := by
  let e : PiLp 2 H ≃L[ℝ] (∀ α : ι, H α) := PiLp.continuousLinearEquiv 2 ℝ H
  have hcont :
      (∀ α : ι, ContinuousOn (fun s ↦ u s α) (Set.Icc 0 T)) ↔
        ContinuousOn u (Set.Icc 0 T) := by
    rw [← continuousOn_pi]
    refine ⟨fun h ↦ ?_, fun h ↦ e.continuous.comp_continuousOn h⟩
    have h' : ContinuousOn (fun s ↦ e.symm (e (u s))) (Set.Icc 0 T) :=
      e.symm.continuous.comp_continuousOn h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h'
  have hderiv :
      ∀ t : ℝ, (∀ α : ι, HasDerivAt (fun s ↦ u s α) (-∑ β : ι, A α β (u t β)) t) ↔
        HasDerivAt u (-(blockMatrixOp A) (u t)) t := by
    intro t
    have he :
        HasDerivAt u (-(blockMatrixOp A) (u t)) t ↔
          HasDerivAt (fun s ↦ e (u s)) (e (-(blockMatrixOp A) (u t))) t :=
      ⟨fun h ↦ clm_comp_hasDerivAt e.toContinuousLinearMap h, fun h ↦ by
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          clm_comp_hasDerivAt e.symm.toContinuousLinearMap h⟩
    rw [he]
    have hpi :
        ContinuousLinearMap.toSpanSingleton ℝ (e (-(blockMatrixOp A) (u t))) =
          ContinuousLinearMap.pi
            (fun α : ι ↦ ContinuousLinearMap.toSpanSingleton ℝ (-∑ β : ι, A α β (u t β))) := by
      ext
      simp [e, blockMatrixOp_apply]
    change (∀ α : ι, HasFDerivAt (fun s ↦ e (u s) α)
        (ContinuousLinearMap.toSpanSingleton ℝ (-∑ β : ι, A α β (u t β))) t) ↔
      HasFDerivAt (fun s x ↦ e (u s) x)
        (ContinuousLinearMap.toSpanSingleton ℝ (e (-(blockMatrixOp A) (u t)))) t
    rw [hpi, hasFDerivAt_pi]
  have hinit : (∀ α : ι, u 0 α = u₀ α) ↔ u 0 = u₀ := PiLp.ext_iff.symm
  rw [isComponentwiseCauchy_iff, isVectorCauchy_iff]
  exact and_congr hcont
    (and_congr (forall_congr' fun t ↦ imp_congr_right fun _ ↦ hderiv t) hinit)

end EvolutionarySystem

/-! ### Block Self-Adjointness and Positive Definiteness -/

section BlockPosDef

/-- A block operator `blockMatrixOp A` on `PiLp 2 H` is self-adjoint if and only if
`A α β = (A β α).adjoint` for all block indices `α, β`. -/
theorem blockMatrixOp_isSelfAdjoint_iff {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    [∀ α, FiniteDimensional ℝ (H α)] (A : ∀ α β, H β →L[ℝ] H α) :
    IsSelfAdjoint (blockMatrixOp A) ↔ ∀ α β : ι, A α β = (A β α).adjoint :=
  isSelfAdjoint_blockMatrixOp_iff A

/-- A block operator `blockMatrixOp A` on `PiLp 2 H` is self-adjoint and positive definite
(`IsPosDefOp`) if and only if `A α β = (A β α).adjoint` for all `α, β` and its block quadratic
form is strictly positive on every nonzero `u : PiLp 2 H`. -/
theorem blockMatrixOp_isPosDefOp_iff {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    [∀ α, FiniteDimensional ℝ (H α)] (A : ∀ α β, H β →L[ℝ] H α) :
    IsPosDefOp (blockMatrixOp A) ↔
      (∀ α β : ι, A α β = (A β α).adjoint) ∧
        ∀ u : PiLp 2 H, u ≠ 0 → 0 < ∑ α : ι, ∑ β : ι, ⟪A α β (u β), u α⟫_ℝ := by
  have : ∀ α, CompleteSpace (H α) := fun α ↦ FiniteDimensional.completeSpace ℝ (H α)
  rw [isPosDefOp_iff, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    blockMatrixOp_isSelfAdjoint_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  simp only [inner_apply_eq_sum_blockEntry, blockEntry_blockMatrixOp]

/-- Each diagonal block `A α α` of a positive-definite block operator `blockMatrixOp A` is
positive definite on `H α`. -/
theorem IsPosDefOp.blockMatrixOp_diag {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    [∀ α, FiniteDimensional ℝ (H α)] {A : ∀ α β, H β →L[ℝ] H α}
    (hA : IsPosDefOp (blockMatrixOp A)) (α : ι) :
    IsPosDefOp (A α α) := by
  have hdiag : IsPosDefOp (diagBlockOp (blockMatrixOp A)) := hA.diagBlockOp
  have : ∀ β, CompleteSpace (H β) := fun β ↦ FiniteDimensional.completeSpace ℝ (H β)
  rw [isPosDefOp_iff, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hsa : ∀ β γ : ι, A β γ = (A γ β).adjoint := (blockMatrixOp_isSelfAdjoint_iff A).mp
    hA.isSelfAdjoint
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr (hsa α α).symm, fun v hv ↦ ?_⟩
  classical
  let x : PiLp 2 H := PiLp.single 2 α v
  have hx : x ≠ 0 := fun hzero ↦
    hv (by simpa [x] using congrArg (fun z : PiLp 2 H ↦ z α) hzero)
  have hpos := hdiag.inner_pos hx
  have hinner : ⟪diagBlockOp (blockMatrixOp A) x, x⟫_ℝ = ⟪A α α v, v⟫_ℝ := by
    rw [inner_diagBlockOp_apply, Finset.sum_eq_single α]
    · simp [x]
    · intro β _ hβα
      simp [x, hβα]
    · intro hmem
      exact absurd (Finset.mem_univ α) hmem
  rwa [hinner] at hpos

end BlockPosDef

/-! ### Continuous Cauchy Problem: Exponential Solution and Energy Stability -/

section ContinuousCauchy

/-- The exponential semigroup trajectory `t ↦ NormedSpace.exp (-t • A) u₀` satisfies
`du/dt = - A (u t)` for all `t : ℝ`. -/
theorem cauchySolution_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (u₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A) u₀)
      (- A (NormedSpace.exp (-t • A) u₀)) t := by
  have hev := clm_comp_hasDerivAt (ContinuousLinearMap.apply ℝ E u₀)
    (hasDerivAt_exp_smul_const' (-A) t)
  have hfun :
      (fun s : ℝ ↦ (ContinuousLinearMap.apply ℝ E u₀) (NormedSpace.exp (s • (-A)))) =
        (fun s : ℝ ↦ NormedSpace.exp (-s • A) u₀) := by
    ext s; rw [ContinuousLinearMap.apply_apply, smul_neg, neg_smul]
  have hval :
      (ContinuousLinearMap.apply ℝ E u₀) ((-A) * NormedSpace.exp (t • (-A))) =
        - A (NormedSpace.exp (-t • A) u₀) := by
    rw [ContinuousLinearMap.apply_apply, smul_neg, neg_smul, mul_apply_eq_comp]; rfl
  rwa [hfun, hval] at hev

/-- At `t = 0`, the exponential trajectory `NormedSpace.exp (-0 • A) u₀` equals `u₀`. -/
theorem cauchySolution_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (u₀ : E) :
    NormedSpace.exp (-(0 : ℝ) • A) u₀ = u₀ := by
  simp

/-- The exponential trajectory `t ↦ NormedSpace.exp (-t • A) u₀` solves the vector Cauchy
problem `IsVectorCauchy A T _ u₀` for every horizon `T : ℝ`. -/
theorem cauchySolution_isVectorCauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (T : ℝ) (u₀ : E) :
    IsVectorCauchy A T (fun t : ℝ ↦ NormedSpace.exp (-t • A) u₀) u₀ :=
  ⟨fun s _ ↦ (cauchySolution_hasDerivAt A u₀ s).continuousAt.continuousWithinAt,
    fun t _ ↦ cauchySolution_hasDerivAt A u₀ t, cauchySolution_zero A u₀⟩

private lemma le_zero_of_continuousOn_of_hasDerivAt_nonpos {φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn φ (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ioc 0 t, ∃ d ≤ 0, HasDerivAt φ d s) :
    φ t ≤ φ 0 := by
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by subst h; exact hlt.false
  let ε : ℝ := (φ t - φ 0) / (2 * t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hεt : φ 0 < φ t - ε * t := by
    have hmul : ε * t = (φ t - φ 0) / 2 := by dsimp [ε]; field_simp
    linarith
  let ψ : ℝ → ℝ := fun s ↦ φ s + s * (-ε)
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩
    (hcont.add (continuousOn_id.mul continuousOn_const))
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have hle := hc_max ⟨ht, le_rfl⟩
    change φ t + t * (-ε) ≤ φ 0 + 0 * (-ε) at hle
    linarith
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (Ne.symm hc_ne)
  obtain ⟨d, hd0, hd⟩ := hderiv c ⟨hc_pos, hc_mem.2⟩
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.toSpanSingleton ℝ (d - ε)) c := by
    have hadd := hd.hasFDerivAt.add (ContinuousLinearMap.toSpanSingleton ℝ (-ε)).hasFDerivAt
    have hmap : ContinuousLinearMap.toSpanSingleton ℝ d +
        ContinuousLinearMap.toSpanSingleton ℝ (-ε) =
        ContinuousLinearMap.toSpanSingleton ℝ (d - ε) := by
      ext; simp [smul_eq_mul, sub_eq_add_neg]
    rwa [hmap] at hadd
  have hneg : 0 < (ε - d) / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hasFDerivAt_iff_tendsto.mp hψd) ((ε - d) / 2) hneg)
  let η : ℝ := min (c / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let s : ℝ := c - η
  have hs_lt_c : s < c := sub_lt_self c hη_pos
  have hs_pos : 0 < s := by have := min_le_left (c / 2) (δ / 2); dsimp [s]; linarith
  have hs_dist : dist s c < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_c), neg_sub]
    have := min_le_right (c / 2) (δ / 2); dsimp [s]; linarith
  have hbound := hδ hs_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hs_lt_c), neg_sub, Real.norm_eq_abs,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hbound
  have hneg_abs := neg_le.mp (neg_le_abs (ψ s - ψ c - (s - c) * (d - ε)))
  have hdiff : - (η * ((ε - d) / 2)) ≤ ψ s - ψ c - (s - c) * (d - ε) := by
    have hmul : η * (η⁻¹ * |ψ s - ψ c - (s - c) * (d - ε)|) < η * ((ε - d) / 2) :=
      mul_lt_mul_of_pos_left (by simpa [s] using hbound) hη_pos
    rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul
    linarith
  have hψ_lt : ψ c < ψ s := by
    have hsc : (s - c) * (d - ε) = η * (ε - d) := by dsimp [s]; ring
    have hpos : 0 < η * ((ε - d) / 2) := mul_pos hη_pos hneg
    ring_nf at hdiff hsc hpos; linarith
  exact absurd (hc_max ⟨hs_pos.le, hs_lt_c.le.trans hc_mem.2⟩) (not_le.mpr hψ_lt)

private lemma inner_self_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {v : E} {s : ℝ} (hu : HasDerivAt u v s) :
    HasDerivAt (fun r ↦ ⟪u r, u r⟫_ℝ) (2 * ⟪u s, v⟫_ℝ) s := by
  change HasFDerivAt (fun r ↦ ⟪u r, u r⟫_ℝ)
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * ⟪u s, v⟫_ℝ)) s
  rw [hasFDerivAt_iff_tendsto]
  have h0 : Filter.Tendsto (fun r : ℝ ↦ ‖r - s‖⁻¹ * ‖u r - u s - (r - s) • v‖)
      (nhds s) (nhds 0) := hasFDerivAt_iff_tendsto.mp hu
  have hcont : ContinuousAt (fun r : ℝ ↦ u r - u s - (r - s) • v) s :=
    (hu.continuousAt.sub continuousAt_const).sub
      (((continuousAt_id (x := s)).sub (continuousAt_const (y := s))).smul continuousAt_const)
  have h1 : Filter.Tendsto (fun r : ℝ ↦ ‖u r - u s - (r - s) • v‖) (nhds s) (nhds 0) := by
    simpa using hcont.norm.tendsto
  have h2 : Filter.Tendsto (fun r : ℝ ↦ ‖r - s‖) (nhds s) (nhds 0) := by
    simpa using ((continuousAt_id (x := s)).sub (continuousAt_const (y := s))).norm.tendsto
  have hg : Filter.Tendsto
      (fun r : ℝ ↦ 2 * ‖u s‖ * (‖r - s‖⁻¹ * ‖u r - u s - (r - s) • v‖) +
        2 * (‖r - s‖⁻¹ * ‖u r - u s - (r - s) • v‖) * ‖u r - u s - (r - s) • v‖ +
        2 * ‖v‖ ^ 2 * ‖r - s‖) (nhds s) (nhds 0) := by
    simpa using ((tendsto_const_nhds.mul h0).add
      ((tendsto_const_nhds.mul h0).mul h1)).add (tendsto_const_nhds.mul h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun r ↦ by positivity) (fun r ↦ ?_)
  set w : E := u r - u s - (r - s) • v
  have hur : u r = u s + (r - s) • v + w := by dsimp [w]; abel
  have hdiff :
      ⟪u r, u r⟫_ℝ - ⟪u s, u s⟫_ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * ⟪u s, v⟫_ℝ)) (r - s) =
        2 * ⟪w, u s⟫_ℝ + ‖w + (r - s) • v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hur]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm v (u s), real_inner_comm w v, real_inner_comm (u s) w]
    ring
  have hnorm_le :
      ‖⟪u r, u r⟫_ℝ - ⟪u s, u s⟫_ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * ⟪u s, v⟫_ℝ)) (r - s)‖ ≤
        2 * ‖u s‖ * ‖w‖ + 2 * ‖w‖ * ‖w‖ + 2 * ‖v‖ ^ 2 * ‖r - s‖ ^ 2 := by
    rw [hdiff]
    have h1' : ‖2 * ⟪w, u s⟫_ℝ‖ ≤ 2 * ‖u s‖ * ‖w‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
      nlinarith [abs_real_inner_le_norm w (u s)]
    have h2' : ‖‖w + (r - s) • v‖ ^ 2‖ ≤ 2 * ‖w‖ * ‖w‖ + 2 * ‖v‖ ^ 2 * ‖r - s‖ ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖w + (r - s) • v‖ ≤ ‖w‖ + ‖r - s‖ * ‖v‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using norm_add_le w ((r - s) • v)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖w‖ - ‖r - s‖ * ‖v‖)]
    exact (norm_add_le _ _).trans (by linarith)
  have hmul : (‖r - s‖⁻¹ * ‖r - s‖) * ‖r - s‖ ≤ ‖r - s‖ := by
    by_cases h : ‖r - s‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h, one_mul]
  calc ‖r - s‖⁻¹ *
        ‖⟪u r, u r⟫_ℝ - ⟪u s, u s⟫_ℝ -
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * ⟪u s, v⟫_ℝ)) (r - s)‖
      ≤ ‖r - s‖⁻¹ * (2 * ‖u s‖ * ‖w‖ + 2 * ‖w‖ * ‖w‖ + 2 * ‖v‖ ^ 2 * ‖r - s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (norm_nonneg _))
    _ = 2 * ‖u s‖ * (‖r - s‖⁻¹ * ‖w‖) + 2 * (‖r - s‖⁻¹ * ‖w‖) * ‖w‖ +
          2 * ‖v‖ ^ 2 * ((‖r - s‖⁻¹ * ‖r - s‖) * ‖r - s‖) := by ring
    _ ≤ 2 * ‖u s‖ * (‖r - s‖⁻¹ * ‖w‖) + 2 * (‖r - s‖⁻¹ * ‖w‖) * ‖w‖ +
          2 * ‖v‖ ^ 2 * ‖r - s‖ := by gcongr

/-- Ambient Hilbert-norm dissipation `‖u t‖ ≤ ‖u 0‖` for `t ∈ [0, T]` when `u` is continuous on
`[0, T]` and `du/dt + A u = 0` on `(0, T]` with `0 ≤ A`. -/
theorem continuousCauchy_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} (hA : 0 ≤ A) {T : ℝ} {u : ℝ → E}
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioc 0 T, HasDerivAt u (-A (u s)) s) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ ‖u 0‖ := by
  intro t ht
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  let φ : ℝ → ℝ := fun s ↦ ⟪u s, u s⟫_ℝ
  have hcont_t : ContinuousOn u (Set.Icc 0 t) := hcont.mono (Set.Icc_subset_Icc_right ht.2)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := hcont_t.inner hcont_t
  have hφ_deriv : ∀ s ∈ Set.Ioc 0 t, ∃ d ≤ 0, HasDerivAt φ d s := by
    intro s hs
    have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    refine ⟨2 * ⟪u s, -A (u s)⟫_ℝ, ?_, inner_self_hasDerivAt (hderiv s hsT)⟩
    have hnn : 0 ≤ ⟪A (u s), u s⟫_ℝ := hApos.inner_nonneg_left (u s)
    rw [inner_neg_right]
    linarith [real_inner_comm (u s) (A (u s))]
  have hle := le_zero_of_continuousOn_of_hasDerivAt_nonpos ht.1 hφ_cont hφ_deriv
  simp only [φ, real_inner_self_eq_norm_sq] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Energy-norm dissipation `D.deformedNorm (u t) ≤ D.deformedNorm (u 0)` for `t ∈ [0, T]` and any
positive-definite operator `D` commuting with `A ≥ 0`. -/
theorem continuousCauchy_deformedNorm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {D A : E →L[ℝ] E} (hD : IsPosDefOp D)
    (hA : 0 ≤ A) (hcomm : D ∘L A = A ∘L D) {T : ℝ} {u : ℝ → E}
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioc 0 T, HasDerivAt u (-A (u s)) s) :
    ∀ t ∈ Set.Icc 0 T, D.deformedNorm (u t) ≤ D.deformedNorm (u 0) := by
  have hAsa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  let C : StarSubalgebra ℝ (E →L[ℝ] E) :=
    { toSubalgebra := Subalgebra.centralizer ℝ ({A} : Set (E →L[ℝ] E))
      star_mem' := fun {T} hT x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        subst x
        have hTA : T * A = A * T := (hT A (Set.mem_singleton A)).symm
        calc A * star T = star A * star T := by rw [hAsa.star_eq]
          _ = star (T * A) := (star_mul T A).symm
          _ = star (A * T) := by rw [hTA]
          _ = star T * star A := star_mul A T
          _ = star T * A := by rw [hAsa.star_eq] }
  have hC_closed : IsClosed (C : Set (E →L[ℝ] E)) := by
    have hset : (C : Set (E →L[ℝ] E)) = { T : E →L[ℝ] E | A * T = T * A } := by
      ext T
      change (∀ x ∈ ({A} : Set (E →L[ℝ] E)), x * T = T * x) ↔ A * T = T * A
      simp
    rw [hset]
    exact isClosed_eq (continuous_const_mul A) (continuous_mul_const A)
  have hDC : D ∈ C := fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx; subst x; exact hcomm.symm
  have hS_comm : CFC.sqrt D ∘L A = A ∘L CFC.sqrt D := by
    have hcfc : CFC.sqrt D = cfc Real.sqrt D := by
      rw [CFC.sqrt_eq_real_sqrt D hD.nonneg, cfcₙ_eq_cfc]
    rw [hcfc]
    exact (cfc_mem Real.sqrt hDC A (Set.mem_singleton A)).symm
  have hv_cont : ContinuousOn (fun r ↦ CFC.sqrt D (u r)) (Set.Icc 0 T) :=
    (CFC.sqrt D).continuous.comp_continuousOn hcont
  have hv : ∀ s ∈ Set.Ioc 0 T,
      HasDerivAt (fun r ↦ CFC.sqrt D (u r)) (-A (CFC.sqrt D (u s))) s := by
    intro s hs
    have hd := clm_comp_hasDerivAt (CFC.sqrt D) (hderiv s hs)
    have heq : CFC.sqrt D (-A (u s)) = -A (CFC.sqrt D (u s)) := by
      rw [map_neg, ← comp_apply, hS_comm, comp_apply]
    rwa [heq] at hd
  have hnorm := continuousCauchy_norm_le hA hv_cont hv
  have hdeform : ∀ x : E, D.deformedNorm x = ‖CFC.sqrt D x‖ := fun x ↦
    (sq_eq_sq₀ (deformedNorm_nonneg D x) (norm_nonneg (CFC.sqrt D x))).mp <| by
      rw [deformedNorm_sq_eq_inner hD.nonneg x, real_inner_comm,
        inner_apply_eq_inner_cfcSqrt hD.nonneg x x, real_inner_self_eq_norm_sq]
  intro t ht
  rw [hdeform (u t), hdeform (u 0)]
  exact hnorm t ht

/-- Continuous Cauchy problem stability in `H_I`: `‖u t‖ ≤ ‖u₀‖` for `t ∈ [0, T]` when
`IsVectorCauchy A T u u₀` and `IsPosDefOp A`. -/
theorem continuousCauchy_stability_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E →L[ℝ] E} (hA : IsPosDefOp A) {T : ℝ} {u : ℝ → E} {u₀ : E}
    (hu : IsVectorCauchy A T u u₀) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ ‖u₀‖ := by
  intro t ht
  rw [← hu.2.2]
  exact continuousCauchy_norm_le hA.nonneg hu.1 hu.2.1 t ht

/-- Continuous Cauchy problem stability in `H_A`:
`A.deformedNorm (u t) ≤ A.deformedNorm u₀` for `t ∈ [0, T]` when `IsVectorCauchy A T u u₀` and
`IsPosDefOp A`. -/
theorem continuousCauchy_stability_A {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {T : ℝ} {u : ℝ → E} {u₀ : E} (hu : IsVectorCauchy A T u u₀) :
    ∀ t ∈ Set.Icc 0 T, A.deformedNorm (u t) ≤ A.deformedNorm u₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro t ht
  rw [← hu.2.2]
  exact continuousCauchy_deformedNorm_le hA hA.nonneg rfl hu.1 hu.2.1 t ht

/-- Continuous Cauchy problem stability in `H_{A⁻¹}`:
`hA.inv.deformedNorm (u t) ≤ hA.inv.deformedNorm u₀` for `t ∈ [0, T]` when `IsVectorCauchy A T u u₀`
and `IsPosDefOp A`. -/
theorem continuousCauchy_stability_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : IsPosDefOp A)
    {T : ℝ} {u : ℝ → E} {u₀ : E} (hu : IsVectorCauchy A T u u₀) :
    ∀ t ∈ Set.Icc 0 T, hA.inv.deformedNorm (u t) ≤ hA.inv.deformedNorm u₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro t ht
  rw [← hu.2.2]
  exact continuousCauchy_deformedNorm_le hA.inv_isPosDefOp hA.nonneg
    (hA.inv_comp.trans hA.comp_inv.symm) hu.1 hu.2.1 t ht

end ContinuousCauchy

/-! ### Weighted Two-Level Scheme and Stability in `A⁻¹`, `I`, and `A` -/

section WeightedScheme

/-- Weighted two-level operator-difference scheme with `B = I`:
`τ⁻¹ • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = 0`. -/
def IsWeightedScheme {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (τ σ : ℝ) (y : ℕ → E) : Prop :=
  IsWeightedTwoLevelScheme 1 A τ σ y

theorem isWeightedScheme_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (τ σ : ℝ) (y : ℕ → E) :
    IsWeightedScheme A τ σ y ↔ IsWeightedTwoLevelScheme 1 A τ σ y :=
  Iff.rfl

@[simp, grind =]
theorem isWeightedScheme_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (τ σ : ℝ) (y : ℕ → E) :
    IsWeightedScheme A τ σ y ↔
      ∀ n : ℕ, τ⁻¹ • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = 0 := by
  rw [isWeightedScheme_def, isWeightedTwoLevelScheme_def]
  simp only [isWeightedTwoLevelStep_iff, one_apply_eq_self]

/-- Unconditional stability of the weighted scheme in `H_I` when `0 < τ`, `0 ≤ A`, and
`1 / 2 ≤ σ`. -/
theorem weightedScheme_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {τ σ : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → E} (hy : IsWeightedScheme A τ σ y) (n : ℕ) :
    ‖y n‖ ≤ ‖y 0‖ := by
  simpa only [deformedNorm_one] using
    weightedTwoLevelScheme_stability hτ isPosDefOp_one hA hσ
      ((isWeightedScheme_def A τ σ y).mp hy) n

/-- Unconditional stability of the weighted scheme in `H_I` when `0 < τ`, `IsPosDefOp A`, and
`1 / 2 ≤ σ`. -/
theorem weightedScheme_stability_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {τ σ : ℝ} (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → E} (hy : IsWeightedScheme A τ σ y) (n : ℕ) :
    ‖y n‖ ≤ ‖y 0‖ :=
  weightedScheme_norm_le hτ hA.nonneg hσ hy n

/-- Unconditional stability of the weighted scheme in `H_A` when `0 < τ`, `IsPosDefOp A`, and
`1 / 2 ≤ σ`. -/
theorem weightedScheme_stability_A {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {τ σ : ℝ} (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → E} (hy : IsWeightedScheme A τ σ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  have hAA : 0 ≤ A ∘L A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨fun x y ↦ (hA.isSymmetric (A x) y).trans (hA.isSymmetric x (A y)), fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, comp_apply, RCLike.re_to_real]
    have hsym : ⟪A (A x), x⟫_ℝ = ⟪A x, A x⟫_ℝ := hA.isSymmetric (A x) x
    rw [hsym]; exact real_inner_self_nonneg
  have hy' : IsWeightedTwoLevelScheme A (A ∘L A) τ σ y := by
    rw [isWeightedScheme_iff] at hy; rw [isWeightedTwoLevelScheme_def]
    intro k
    rw [isWeightedTwoLevelStep_iff, comp_apply]
    have hk := congrArg A (hy k)
    rwa [map_add, map_smul, map_zero] at hk
  exact weightedTwoLevelScheme_stability hτ hA hAA hσ hy' n

/-- Unconditional stability of the weighted scheme in `H_{A⁻¹}` when `0 < τ`, `IsPosDefOp A`, and
`1 / 2 ≤ σ`. -/
theorem weightedScheme_stability_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ) {y : ℕ → E}
    (hy : IsWeightedScheme A τ σ y) (n : ℕ) :
    hA.inv.deformedNorm (y n) ≤ hA.inv.deformedNorm (y 0) := by
  have hy' : IsWeightedTwoLevelScheme hA.inv 1 τ σ y := by
    rw [isWeightedScheme_iff] at hy; rw [isWeightedTwoLevelScheme_def]
    intro k
    rw [isWeightedTwoLevelStep_iff, one_apply_eq_self]
    have hk := congrArg hA.inv (hy k)
    rwa [map_add, map_smul, hA.inv_apply, map_zero] at hk
  exact weightedTwoLevelScheme_stability hτ hA.inv_isPosDefOp zero_le_one hσ hy' n

/-- Linear operator equation `(I + σ τ A) yNext = yPrev - (1 - σ) τ A yPrev` for a single step
of the weighted two-level scheme when `τ ≠ 0`. -/
theorem weightedSchemeStep_iff_linearEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (yPrev yNext : E) :
    IsWeightedTwoLevelStep 1 A τ σ yPrev yNext ↔
      (1 + (σ * τ) • A) yNext = yPrev - ((1 - σ) * τ) • A yPrev := by
  rw [isWeightedTwoLevelStep_iff, one_apply_eq_self]
  have hcomb :
      (1 + (σ * τ) • A) yNext - (yPrev - ((1 - σ) * τ) • A yPrev) =
        τ • (τ⁻¹ • (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_add,
      smul_sub, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    module
  constructor
  · intro h; rw [← sub_eq_zero, hcomb, h, smul_zero]
  · intro h
    rw [← sub_eq_zero] at h; rw [h] at hcomb; exact (smul_eq_zero_iff_right hτ).mp hcomb.symm

/-- Unique solvability of each step of the weighted two-level scheme on a finite-dimensional real
Hilbert space when `0 < τ`, `0 ≤ A`, and `0 ≤ σ`. -/
theorem existsUnique_weightedSchemeStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (yPrev : E) :
    ∃! yNext : E, IsWeightedTwoLevelStep 1 A τ σ yPrev yNext :=
  existsUnique_weightedTwoLevelStep hτ isPosDefOp_one hA hσ yPrev

/-- Coupled componentwise linear system at each step of the weighted two-level scheme for a block
operator `blockMatrixOp A`:
`yNext α + ∑ β, (σ * τ) • A α β (yNext β) = yPrev α - ((1 - σ) * τ) • ∑ β, A α β (yPrev β)`. -/
theorem weightedSchemeStep_blockMatrixOp_iff {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    (A : ∀ α β, H β →L[ℝ] H α) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 (blockMatrixOp A) τ σ yPrev yNext ↔
      ∀ α : ι, yNext α + ∑ β : ι, (σ * τ) • A α β (yNext β) =
        yPrev α - ((1 - σ) * τ) • ∑ β : ι, A α β (yPrev β) := by
  rw [weightedSchemeStep_iff_linearEq (blockMatrixOp A) hτ σ yPrev yNext, PiLp.ext_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, blockMatrixOp_apply, Finset.smul_sum]

/-- Coupled componentwise linear system across all time levels for the weighted two-level scheme on
a block operator `blockMatrixOp A`. -/
theorem isWeightedScheme_blockMatrixOp_iff {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℝ (H α)]
    (A : ∀ α β, H β →L[ℝ] H α) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (y : ℕ → PiLp 2 H) :
    IsWeightedScheme (blockMatrixOp A) τ σ y ↔
      ∀ n : ℕ, ∀ α : ι, y (n + 1) α + ∑ β : ι, (σ * τ) • A α β (y (n + 1) β) =
        y n α - ((1 - σ) * τ) • ∑ β : ι, A α β (y n β) := by
  rw [isWeightedScheme_def, isWeightedTwoLevelScheme_def]
  exact forall_congr' fun n ↦ weightedSchemeStep_blockMatrixOp_iff A hτ σ (y n) (y (n + 1))

end WeightedScheme

/-! ### Auxiliary Stability Lemmas -/

section AuxiliaryLemmas

/-- **Samarskii's stability criterion for canonical two-level operator-difference schemes**:
for `τ⁻¹ • B (y (n + 1) - y n) + A (y n) = 0` with `0 < τ`, `IsPosDefOp A`, and
`FormLe ((τ / 2) • A) B`, any solution `y` satisfies
`A.deformedNorm (y n) ≤ A.deformedNorm (y 0)` for all `n : ℕ`. -/
theorem lemma_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B A : E →L[ℝ] E} {τ : ℝ} (hτ : 0 < τ) (hA : IsPosDefOp A)
    (hBA : FormLe ((τ / 2) • A) B) {y : ℕ → E} (hy : IsTwoLevelScheme B A τ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) :=
  twoLevelScheme_stability hτ hA hBA hy n

/-- **Samarskii's stability criterion for canonical three-level operator-difference schemes**:
for `(2 * τ)⁻¹ • B (y (n + 2) - y n) + R (y (n + 2) - 2 • y (n + 1) + y n) + A (y (n + 1)) = 0`
with `0 < τ`, `FormLe 0 B`, `IsPosDefOp A`, `R.IsSymmetric`, and `FormLt ((1 / 4 : ℝ) • A) R`,
the three-level energy is nonnegative and satisfies
`threeLevelEnergy R A (y n) (y (n + 1)) ≤ threeLevelEnergy R A (y 0) (y 1)` for all `n : ℕ`. -/
theorem lemma_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B R A : E →L[ℝ] E} {τ : ℝ} (hτ : 0 < τ) (hB : FormLe 0 B) (hA : IsPosDefOp A)
    (hRsym : R.IsSymmetric) (hRA : FormLt ((1 / 4 : ℝ) • A) R)
    {y : ℕ → E} (hy : IsThreeLevelScheme B R A τ y) (n : ℕ) :
    0 ≤ threeLevelEnergy R A (y n) (y (n + 1)) ∧
      threeLevelEnergy R A (y n) (y (n + 1)) ≤ threeLevelEnergy R A (y 0) (y 1) :=
  threeLevelScheme_stability hτ hB hA hRsym hRA hy n

/-- **Stability of weighted two-level operator-difference schemes**:
for `τ⁻¹ • B (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = 0` with `0 < τ`,
`IsPosDefOp B`, `0 ≤ A`, and `1 / 2 ≤ σ`, any solution `y` satisfies
`B.deformedNorm (y n) ≤ B.deformedNorm (y 0)` for all `n : ℕ`. -/
theorem lemma_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B A : E →L[ℝ] E} {τ σ : ℝ} (hτ : 0 < τ) (hB : IsPosDefOp B) (hA : 0 ≤ A)
    (hσ : 1 / 2 ≤ σ) {y : ℕ → E} (hy : IsWeightedTwoLevelScheme B A τ σ y) (n : ℕ) :
    B.deformedNorm (y n) ≤ B.deformedNorm (y 0) :=
  weightedTwoLevelScheme_stability hτ hB hA hσ hy n

end AuxiliaryLemmas

end Papers.arxiv_2408_13553
