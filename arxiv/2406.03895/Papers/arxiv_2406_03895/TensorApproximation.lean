module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Arnau, Jose M. Calabuig, Ezgi
   Erdoğan, Enrique A. Sánchez Pérez, "Lattice Lipschitz superposition operators on Banach
   function spaces", arXiv:2406.03895, https://arxiv.org/abs/2406.03895. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03895.StrongSuperposition

/-!
# Tensor Product Representations, Lebesgue Corollaries, and Endpoint Counterexamples

Formalization of the tensor-product and Lebesgue characterization results in Section 5 of
R. Arnau, J. M. Calabuig, E. Erdoğan, and E. A. Sánchez Pérez,
*Lattice Lipschitz superposition operators on Banach function spaces*
(`main.tex`, `lines 1319–1400`):

1. **Algebraic and completed tensor superposition action** (`lines 1326–1350`): `tensorToSLL`,
   `deltaTensorToSLL`, and `completedDeltaTensorToSLL`.
2. **Completed tensor isometries and disjoint-indicator approximation** (`lines 1353–1362`):
   isometries under simple-function density and approximation by disjoint-indicator tensors.
3. **Finite-measure Lebesgue characterizations and complete-measure endpoint disproof**
   (`lines 1377–1387`): Bochner `L^r` characterization for `1 ≤ q ≤ p < ∞`, completed `Δ_r`
   isometry for `1 ≤ q < p < ∞`, and disproof at `q = p = 2` (`r = ∞`) on `completedIccVolume`.
4. **Complete-measure expectation counterexample and sharp repairs** (`lines 1395–1400`):
   `integralConstOp` on `completedIccVolume` (`Measure.IsComplete`) and both repaired equivalences.

## Main declarations

- `tensorToSLL`, `coeFn_toAEEqFun_tensorToSLL_tmul`,
  `tensorToSLL_injective`, `deltaTensorToSLL`,
  `completedDeltaTensorToSLL`.
- `completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple`,
  `completedDeltaTensorEquivSLLOfDenseSimple`,
  `exists_disjoint_indicator_tensor_tendsto_of_dense_simple`.
- `isStronglyLatticeLipschitz_lp_iff_exists_bochnerLp`,
  `completedDeltaTensorLpToSLL`, `completedDeltaTensorLpEquivSLL`,
  `completedDeltaTensorMultiplierLpEquivSLL`,
  `completedIccVolume_univ_eq_one`,
  `not_surjective_completedDeltaTensor_to_sll_lp_two_completedIcc`.
- `integralConstOp`, `integralConstOp_counterexample_corollary_5_3`,
  `isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx`,
  `isStronglyLatticeLipschitz_lp_iff_isLatticeLipschitz_and_simpleFunc_approx`.

## Source correspondence

- `lines 1326–1350`: `tensorToSLL`, `coeFn_toAEEqFun_tensorToSLL_tmul`, `tensorToSLL_injective`,
  `deltaTensorToSLL`, `completedDeltaTensorToSLL`.
- `lines 1353–1362`: `completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple`,
  `completedDeltaTensorEquivSLLOfDenseSimple`,
  `exists_disjoint_indicator_tensor_tendsto_of_dense_simple`.
- `lines 1377–1387`: `isStronglyLatticeLipschitz_lp_iff_exists_bochnerLp`,
  `completedDeltaTensorLpToSLL`, `completedDeltaTensorLpEquivSLL`,
  `completedDeltaTensorMultiplierLpEquivSLL`,
  `not_surjective_completedDeltaTensor_to_sll_lp_two_completedIcc`.
- `lines 1395–1400`: `integralConstOp`, `integralConstOp_counterexample_corollary_5_3`,
  `isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx`,
  `isStronglyLatticeLipschitz_lp_iff_isLatticeLipschitz_and_simpleFunc_approx`.
-/

public noncomputable section

open Filter MeasureTheory OptimalTransport Set
open scoped ENNReal NNReal TensorProduct Topology

namespace Papers.arxiv_2406_03895

/-- Two functions in `OptimalTransport.LipZero ℝ 0` agreeing on all rationals are equal. -/
theorem lipZero_eq_of_forall_rat {φ ψ : LipZero ℝ 0} (h : ∀ q : ℚ, φ (q : ℝ) = ψ (q : ℝ)) :
    φ = ψ :=
  DFunLike.ext' <| (LipZero.lipschitzWith_lipschitzConst φ).continuous.ext_on
    (Rat.denseRange_cast (𝕜 := ℝ)) (LipZero.lipschitzWith_lipschitzConst ψ).continuous
    (by rintro _ ⟨q, rfl⟩; exact h q)

private lemma exists_of_ae_imp_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hμ : μ S ≠ 0) {P : Ω → Prop} (hae : ∀ᵐ ω ∂μ, ω ∈ S → P ω) :
    ∃ ω ∈ S, P ω := by
  by_contra hno; push Not at hno
  have hsub : S ⊆ {ω | ¬ (ω ∈ S → P ω)} := fun ω hω h ↦ hno ω hω (h hω)
  exact hμ (measure_mono_null hsub (ae_iff.mp hae))

/-- Coercion of `KoetheFunctionSpace.const μ (Lp ℝ p μ) c` agrees `μ`-a.e. with `fun _ ↦ c`. -/
theorem ae_const_lp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [IsBanachFunctionSpace μ (Lp ℝ p μ)] (c : ℝ) :
    (KoetheFunctionSpace.const μ (Lp ℝ p μ) c : Ω → ℝ) =ᵐ[μ] fun _ ↦ c := by
  change (KoetheFunctionSpace.toAEEqFun (μ := μ)
    (KoetheFunctionSpace.const μ (Lp ℝ p μ) c) : Ω → ℝ) =ᵐ[μ] fun _ ↦ c
  rw [KoetheFunctionSpace.toAEEqFun_const]; exact AEEqFun.coeFn_const Ω c

/-! ### 1. Algebraic and Completed Tensor Superposition Action -/

section TensorAction
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [KoetheFunctionSpace μ Y]

/-- Canonical `ℝ`-linear map sending an algebraic tensor in `LipZero ℝ 0 ⊗[ℝ] MultiplierSpace μ X Y`
to the strongly lattice Lipschitz operator induced by `KoetheBochner.tensorToKoetheBochner`. -/
@[expose] def tensorToSLL :
    (LipZero ℝ 0 ⊗[ℝ] MultiplierSpace μ X Y) →ₗ[ℝ] StronglyLatticeLipschitz μ X Y :=
  (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
    (Y := Y)).toLinearIsometry.toLinearMap ∘ₗ KoetheBochner.tensorToKoetheBochner (μ := μ)

/-- Defining equation for `MeasureTheory.tensorToSLL`. -/
theorem tensorToSLL_def :
    (tensorToSLL (μ := μ) (X := X) (Y := Y)) =
      (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
        (Y := Y)).toLinearIsometry.toLinearMap ∘ₗ KoetheBochner.tensorToKoetheBochner (μ := μ) :=
  rfl

/-- Application formula for `MeasureTheory.tensorToSLL`. -/
theorem tensorToSLL_apply (u : LipZero ℝ 0 ⊗[ℝ] MultiplierSpace μ X Y) :
    tensorToSLL (μ := μ) (X := X) (Y := Y) u =
      StronglyLatticeLipschitz.koetheBochnerEquiv
        (KoetheBochner.tensorToKoetheBochner (μ := μ) u) := rfl

@[simp, grind =] theorem rep_tensorToSLL (u : LipZero ℝ 0 ⊗[ℝ] MultiplierSpace μ X Y) :
    (tensorToSLL (μ := μ) (X := X) (Y := Y) u).rep =
      KoetheBochner.tensorToKoetheBochner (μ := μ) u := by
  rw [tensorToSLL_apply, ← StronglyLatticeLipschitz.koetheBochnerEquiv_symm_apply,
    StronglyLatticeLipschitz.koetheBochnerEquiv.symm_apply_apply]

@[simp, grind =] theorem norm_tensorToSLL_tmul (φ : LipZero ℝ 0) (h : MultiplierSpace μ X Y) :
    ‖tensorToSLL (μ := μ) (X := X) (Y := Y) (φ ⊗ₜ[ℝ] h)‖ = ‖φ‖ * ‖h‖ := by
  rw [StronglyLatticeLipschitz.norm_def, rep_tensorToSLL,
    KoetheBochner.norm_tensorToKoetheBochner_tmul]

/-- Pointwise `μ`-almost-everywhere superposition action of a pure tensor `φ ⊗ₜ h`. -/
theorem coeFn_toAEEqFun_tensorToSLL_tmul (φ : LipZero ℝ 0) (h : MultiplierSpace μ X Y) (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (tensorToSLL (φ ⊗ₜ[ℝ] h) f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ φ (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) * h.val ω := by
  rw [tensorToSLL_apply, StronglyLatticeLipschitz.koetheBochnerEquiv_apply]
  filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition
      (KoetheBochner.tensorToKoetheBochner (μ := μ) (φ ⊗ₜ[ℝ] h)) f,
    KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (μ := μ) φ h] with ω hsup htm
  rw [hsup, htm, LipZero.smul_apply, MultiplierSpace.toAEEqFun_eq_val, mul_comm]

/-- Injectivity of the algebraic tensor superposition map `tensorToSLL`. -/
theorem tensorToSLL_injective : Function.Injective (tensorToSLL (μ := μ) (X := X) (Y := Y)) :=
  StronglyLatticeLipschitz.koetheBochnerEquiv.injective.comp
    KoetheBochner.tensorToKoetheBochner_injective

/-- Canonical linear isometric embedding of the `Δ`-normed algebraic tensor product into
`StronglyLatticeLipschitz μ X Y`. -/
@[expose] def deltaTensorToSLL :
    DeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y) →ₗᵢ[ℝ] StronglyLatticeLipschitz μ X Y :=
  (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
    (Y := Y)).toLinearIsometry.comp DeltaTensor.toKoetheBochnerLI

/-- Defining equation for `MeasureTheory.deltaTensorToSLL`. -/
theorem deltaTensorToSLL_def :
    (deltaTensorToSLL (μ := μ) (X := X) (Y := Y)) =
      (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
        (Y := Y)).toLinearIsometry.comp DeltaTensor.toKoetheBochnerLI := rfl

@[simp, grind =] theorem deltaTensorToSLL_apply
    (u : DeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) :
    deltaTensorToSLL (μ := μ) (X := X) (Y := Y) u = tensorToSLL u.toTensor := by
  rw [deltaTensorToSLL_def]
  change StronglyLatticeLipschitz.koetheBochnerEquiv (DeltaTensor.toKoetheBochnerLI u) = _
  rw [DeltaTensor.toKoetheBochnerLI_apply, tensorToSLL_apply]

/-- Compatibility of `deltaTensorToSLL` with `DeltaTensor.equiv`. -/
theorem deltaTensorToSLL_equiv (u : LipZero ℝ 0 ⊗[ℝ] MultiplierSpace μ X Y) :
    deltaTensorToSLL (μ := μ) (X := X) (Y := Y) (DeltaTensor.equiv μ _ _ u) = tensorToSLL u := by
  rw [deltaTensorToSLL_apply, DeltaTensor.equiv_apply]

/-- Canonical linear isometric embedding of the completed `Δ`-tensor product into
`StronglyLatticeLipschitz μ X Y`. -/
@[expose] def completedDeltaTensorToSLL :
    CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y) →ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ X Y :=
  (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
    (Y := Y)).toLinearIsometry.comp CompletedDeltaTensor.toKoetheBochnerLI

/-- Defining equation for `MeasureTheory.completedDeltaTensorToSLL`. -/
theorem completedDeltaTensorToSLL_def :
    (completedDeltaTensorToSLL (μ := μ) (X := X) (Y := Y)) =
      (StronglyLatticeLipschitz.koetheBochnerEquiv (μ := μ) (X := X)
        (Y := Y)).toLinearIsometry.comp CompletedDeltaTensor.toKoetheBochnerLI := rfl

@[simp, grind =] theorem completedDeltaTensorToSLL_coe
    (u : DeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) :
    completedDeltaTensorToSLL (μ := μ) (X := X) (Y := Y)
        (u : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) =
      deltaTensorToSLL u := by
  rw [completedDeltaTensorToSLL_def]
  change StronglyLatticeLipschitz.koetheBochnerEquiv (CompletedDeltaTensor.toKoetheBochnerLI
    (u : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y))) = _
  rw [CompletedDeltaTensor.toKoetheBochnerLI_coe, deltaTensorToSLL_apply,
    DeltaTensor.toKoetheBochnerLI_apply, tensorToSLL_apply]

/-- The Köthe–Bochner representative of `completedDeltaTensorToSLL w` is
`CompletedDeltaTensor.toKoetheBochnerLI w`. -/
theorem rep_completedDeltaTensorToSLL
    (w : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) :
    (completedDeltaTensorToSLL (μ := μ) (X := X) (Y := Y) w).rep =
      CompletedDeltaTensor.toKoetheBochnerLI w := by
  rw [completedDeltaTensorToSLL_def]
  change (StronglyLatticeLipschitz.koetheBochnerEquiv
    (CompletedDeltaTensor.toKoetheBochnerLI w)).rep = _
  rw [← StronglyLatticeLipschitz.koetheBochnerEquiv_symm_apply,
    StronglyLatticeLipschitz.koetheBochnerEquiv.symm_apply_apply]

/-! ### 2. Completed Tensor Isometries and Disjoint-Indicator Simple-Tensor Approximation -/

/-- Surjective linear isometry identifying `CompletedDeltaTensor` with the multiplier Köthe–Bochner
space under simple-function density. -/
@[expose] def completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple
    (hdense : Dense {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable}) :
    CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y) ≃ₗᵢ[ℝ]
      KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) :=
  CompletedDeltaTensor.equivKoetheBochnerOfDense
    (CompletedDeltaTensor.denseRange_tensorToKoetheBochner_of_dense_simpleFunc hdense)

@[simp, grind =]
theorem completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple_apply
    (hdense : Dense {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable})
    (w : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) :
    completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple hdense w =
      CompletedDeltaTensor.toKoetheBochnerLI w :=
  CompletedDeltaTensor.equivKoetheBochnerOfDense_apply _ w

/-- Surjective linear isometry identifying
`CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)` with
`StronglyLatticeLipschitz μ X Y` under simple-function density. -/
@[expose] def completedDeltaTensorEquivSLLOfDenseSimple
    (hdense : Dense {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable}) :
    CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y) ≃ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ X Y :=
  (completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple hdense).trans
    StronglyLatticeLipschitz.koetheBochnerEquiv

@[simp, grind =]
theorem completedDeltaTensorEquivSLLOfDenseSimple_apply
    (hdense : Dense {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable})
    (w : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ X Y)) :
    completedDeltaTensorEquivSLLOfDenseSimple hdense w = completedDeltaTensorToSLL w := by
  rw [completedDeltaTensorEquivSLLOfDenseSimple, LinearIsometryEquiv.trans_apply,
    completedDeltaTensorEquivMultiplierKoetheBochnerOfDenseSimple_apply,
    completedDeltaTensorToSLL_def]
  rfl

/-- **Disjoint-indicator simple-tensor approximation**: when simple functions are norm-dense in
`KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0)`, every `T : StronglyLatticeLipschitz μ X Y`
is the norm limit of finite sums of elementary tensors `φ n i ⊗ₜ g n i` supported on pairwise
disjoint measurable sets `A n i`. -/
theorem exists_disjoint_indicator_tensor_tendsto_of_dense_simple
    (hdense : Dense {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable})
    (T : StronglyLatticeLipschitz μ X Y) :
    ∃ (k : ℕ → ℕ) (φ : ∀ n, Fin (k n) → LipZero ℝ 0)
      (A : ∀ n, Fin (k n) → Set Ω) (hA : ∀ n i, MeasurableSet (A n i))
      (g : ∀ n, Fin (k n) → MultiplierSpace μ X Y),
      (∀ n, Pairwise (Function.onFun Disjoint (A n))) ∧
      (∀ n i, (g n i).val =
        AEEqFun.mk ((A n i).indicator 1) (aestronglyMeasurable_const.indicator (hA n i))) ∧
      Tendsto (fun n ↦ ‖T - tensorToSLL (∑ i : Fin (k n), φ n i ⊗ₜ[ℝ] g n i)‖)
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ ‖T.rep - KoetheBochner.tensorToKoetheBochner (μ := μ)
        (∑ i : Fin (k n), φ n i ⊗ₜ[ℝ] g n i)‖) atTop (nhds 0) := by
  have hstep (n : ℕ) : ∃ (k : ℕ) (φ : Fin k → LipZero ℝ 0) (A : Fin k → Set Ω)
      (hA : ∀ i, MeasurableSet (A i)) (g : Fin k → MultiplierSpace μ X Y),
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ i, (g i).val =
        AEEqFun.mk ((A i).indicator 1) (aestronglyMeasurable_const.indicator (hA i))) ∧
      ‖T.rep - KoetheBochner.tensorToKoetheBochner (μ := μ) (∑ i : Fin k, φ i ⊗ₜ[ℝ] g i)‖ <
        1 / ((n : ℝ) + 1) := by
    obtain ⟨Φn, hdist, sn, hsn⟩ := Metric.dense_iff.mp hdense T.rep (1 / ((n : ℝ) + 1))
      (by positivity)
    obtain ⟨k, φ, A, hA, g, hdisj, hg, hten⟩ :=
      KoetheBochner.exists_fin_disjoint_indicator_tmul_sum_of_simpleFunc Φn sn hsn.symm
    refine ⟨k, φ, A, hA, g, hdisj, fun i ↦ ?_, ?_⟩
    · simpa only [MultiplierSpace.toAEEqFun_eq_val, Pi.one_def] using hg i
    · rw [hten, norm_sub_rev, ← dist_eq_norm]; exact hdist
  choose k φ A hA g hdisj hg hlt using hstep
  have htend_kb : Tendsto (fun n ↦ ‖T.rep - KoetheBochner.tensorToKoetheBochner (μ := μ)
      (∑ i : Fin (k n), φ n i ⊗ₜ[ℝ] g n i)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hlt n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨k, φ, A, hA, g, hdisj, hg, ?_, htend_kb⟩
  simpa only [StronglyLatticeLipschitz.norm_def, StronglyLatticeLipschitz.rep_sub,
    rep_tensorToSLL] using htend_kb

end TensorAction

/-! ### 3. Finite-Measure Lebesgue Characterizations and the `q = p` Counterexample -/

section LebesgueHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z₁ Z₂ E : Type*}
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
  [Lattice Z₁] [IsOrderedAddMonoid Z₁] [PosSMulMono ℝ Z₁] [HasSolidNorm Z₁]
  [KoetheFunctionSpace μ Z₁]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [CompleteSpace Z₂]
  [Lattice Z₂] [IsOrderedAddMonoid Z₂] [PosSMulMono ℝ Z₂] [HasSolidNorm Z₂]
  [KoetheFunctionSpace μ Z₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def koetheBochnerCongr (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z) :
    KoetheBochner μ Z₁ E ≃ₗᵢ[ℝ] KoetheBochner μ Z₂ E where
  toFun Φ := ⟨Φ.val, ⟨e Φ.normElement, by rw [he, Φ.toAEEqFun_normElement]⟩⟩
  invFun Ψ := ⟨Ψ.val, ⟨e.symm Ψ.normElement, by
    rw [← he (e.symm Ψ.normElement), e.apply_symm_apply, Ψ.toAEEqFun_normElement]⟩⟩
  left_inv _ := KoetheBochner.ext rfl
  right_inv _ := KoetheBochner.ext rfl
  map_add' _ _ := KoetheBochner.ext rfl
  map_smul' _ _ := KoetheBochner.ext rfl
  norm_map' Φ := by
    let Ψ : KoetheBochner μ Z₂ E := ⟨Φ.val, ⟨e Φ.normElement, by rw [he, Φ.toAEEqFun_normElement]⟩⟩
    have hnormEl : Ψ.normElement = e Φ.normElement := KoetheFunctionSpace.ext (μ := μ) <| by
      rw [Ψ.toAEEqFun_normElement, he, Φ.toAEEqFun_normElement]
    change ‖Ψ‖ = ‖Φ‖; rw [KoetheBochner.norm_def, KoetheBochner.norm_def, hnormEl, e.norm_map]

private lemma koetheBochnerCongr_tensorToKoetheBochner (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z)
    (u : E ⊗[ℝ] Z₁) :
    koetheBochnerCongr e he (KoetheBochner.tensorToKoetheBochner (μ := μ) u) =
      KoetheBochner.tensorToKoetheBochner (μ := μ)
        (TensorProduct.map LinearMap.id e.toLinearIsometry.toLinearMap u) := by
  induction u with
  | tmul x z =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    apply KoetheBochner.ext_ae
    change (KoetheBochner.tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] z)).val =ᵐ[μ] _
    filter_upwards [KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (μ := μ) x z,
      KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (μ := μ) x (e z)] with ω h1 h2
    rw [h1, h2, he z]
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

private lemma denseRange_tensorToKoetheBochner_of_equiv (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z)
    (hd : DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z₁) (E := E))) :
    DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z₂) (E := E)) := by
  let c := koetheBochnerCongr (μ := μ) (E := E) e he
  rw [Metric.denseRange_iff] at hd ⊢; intro Ψ r hr
  obtain ⟨u, hu⟩ := hd (c.symm Ψ) r hr
  refine ⟨TensorProduct.map LinearMap.id e.toLinearIsometry.toLinearMap u, ?_⟩
  rwa [← koetheBochnerCongr_tensorToKoetheBochner e he u, ← c.apply_symm_apply Ψ,
    c.isometry.dist_eq]

private lemma dense_simpleFunc_of_equiv (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z)
    (hd : Dense {Ψ : KoetheBochner μ Z₂ E |
      ∃ s : SimpleFunc Ω E, Ψ.val = AEEqFun.mk s s.aestronglyMeasurable}) :
    Dense {Φ : KoetheBochner μ Z₁ E |
      ∃ s : SimpleFunc Ω E, Φ.val = AEEqFun.mk s s.aestronglyMeasurable} := by
  let c := koetheBochnerCongr (μ := μ) (E := E) e he
  rw [Metric.dense_iff]; intro Φ ε hε
  obtain ⟨Ψ, hdist, s, hs⟩ := Metric.dense_iff.mp hd (c Φ) ε hε
  refine ⟨c.symm Ψ, ?_, s, hs⟩
  rw [Metric.mem_ball] at hdist ⊢; rwa [← c.symm_apply_apply Φ, c.symm.isometry.dist_eq]

end LebesgueHelpers

section LebesgueCorollaries
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Pointwise Bochner `L^r` characterization of `IsStronglyLatticeLipschitz`** for finite
measures and all `1 ≤ q ≤ p < ∞` (including `q = p, r = ∞`). -/
theorem isStronglyLatticeLipschitz_lp_iff_exists_bochnerLp
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) {T : Lp ℝ p μ → Lp ℝ q μ} :
    IsStronglyLatticeLipschitz μ T ↔
      ∃ Φ : Lp (LipZero ℝ 0) r μ, ∀ f : Lp ℝ p μ, (T f : Ω → ℝ) =ᵐ[μ] fun ω ↦ (Φ ω) (f ω) := by
  refine ⟨fun hT ↦ ?_, fun ⟨Φ, hrep⟩ ↦ ?_⟩
  · let T_sll : StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) := ⟨T, hT⟩
    let Φ := StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr T_sll
    refine ⟨Φ, fun f ↦ ?_⟩
    have hback : (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm Φ = T_sll :=
      (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm_apply_apply T_sll
    have happ := StronglyLatticeLipschitz.coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply
      hp hq_le_p hqr Φ f
    rwa [hback] at happ
  · let T_sll := (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm Φ
    have hT_eq : T = T_sll := funext fun f ↦ Lp.ext <| by
      filter_upwards [hrep f, StronglyLatticeLipschitz.coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply
        hp hq_le_p hqr Φ f] with ω h1 h2
      exact h1.trans h2.symm
    rw [hT_eq]; exact T_sll.isStronglyLatticeLipschitz

/-- Canonical linear isometric embedding of `CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ)`
into `StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` for all `1 ≤ q ≤ p < ∞` with
`q⁻¹ = p⁻¹ + r⁻¹`. -/
@[expose] def completedDeltaTensorLpToSLL (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ) →ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) :=
  (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm.toLinearIsometry.comp
    ((KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r)
      (E := LipZero ℝ 0)).toLinearIsometry.comp CompletedDeltaTensor.toKoetheBochnerLI)

/-- Defining equation for `MeasureTheory.completedDeltaTensorLpToSLL`. -/
theorem completedDeltaTensorLpToSLL_def (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    completedDeltaTensorLpToSLL (μ := μ) hp hq_le_p hqr =
      (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm.toLinearIsometry.comp
        ((KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r)
          (E := LipZero ℝ 0)).toLinearIsometry.comp CompletedDeltaTensor.toKoetheBochnerLI) := rfl

@[simp, grind =] theorem completedDeltaTensorLpToSLL_apply (hp : p ≠ ∞) (hq_le_p : q ≤ p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) (w : CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ)) :
    completedDeltaTensorLpToSLL (μ := μ) hp hq_le_p hqr w =
      (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm
        (KoetheBochner.lpEquivBochnerLp (CompletedDeltaTensor.toKoetheBochnerLI w)) := rfl

private lemma ne_top_of_lt_of_inv_add_inv {p q r : ℝ≥0∞} (hq_lt_p : q < p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) : r ≠ ∞ := by
  intro hr_top; subst hr_top; rw [ENNReal.inv_top, add_zero] at hqr
  exact hq_lt_p.ne (inv_inj.mp hqr)

/-- **Repaired Lebesgue completed-tensor isometry**: for a finite measure `μ` and `1 ≤ q < p < ∞`
with `q⁻¹ = p⁻¹ + r⁻¹`, `CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ)` is linearly isometric
onto `StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)`. -/
def completedDeltaTensorLpEquivSLL (hp : p ≠ ∞) (hq_lt_p : q < p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ) ≃ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) :=
  (CompletedDeltaTensor.lpEquivBochnerLp (μ := μ) (E := LipZero ℝ 0) (r := r)
    (ne_top_of_lt_of_inv_add_inv hq_lt_p hqr)).trans
    (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_lt_p.le hqr).symm

@[simp, grind =] theorem completedDeltaTensorLpEquivSLL_apply (hp : p ≠ ∞) (hq_lt_p : q < p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) (w : CompletedDeltaTensor μ (LipZero ℝ 0) (Lp ℝ r μ)) :
    completedDeltaTensorLpEquivSLL (μ := μ) hp hq_lt_p hqr w =
      completedDeltaTensorLpToSLL hp hq_lt_p.le hqr w := by
  change (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_lt_p.le hqr).symm
      (CompletedDeltaTensor.lpEquivBochnerLp (ne_top_of_lt_of_inv_add_inv hq_lt_p hqr) w) = _
  rw [CompletedDeltaTensor.lpEquivBochnerLp_apply, completedDeltaTensorLpToSLL_apply]

/-- Norm density of simple `LipZero ℝ 0`-valued functions in the multiplier Köthe–Bochner space for
`1 ≤ q < p < ∞`. -/
theorem dense_simpleFunc_multiplier_koetheBochner_lp (hp : p ≠ ∞) (hq_lt_p : q < p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    Dense {Φ : KoetheBochner μ (MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) (LipZero ℝ 0) |
      ∃ s : SimpleFunc Ω (LipZero ℝ 0), Φ.val = AEEqFun.mk s s.aestronglyMeasurable} :=
  dense_simpleFunc_of_equiv (E := LipZero ℝ 0) (MultiplierSpace.lpEquivLp hp hq_lt_p.le hqr)
    (fun h ↦ by rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_lpEquivLp,
      MultiplierSpace.toAEEqFun_eq_val])
    (CompletedDeltaTensor.dense_simpleFunc_koetheBochner_lp
      (ne_top_of_lt_of_inv_add_inv hq_lt_p hqr))

/-- Surjective linear isometry identifying `CompletedDeltaTensor` over `MultiplierSpace` with
`StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` for `1 ≤ q < p < ∞`. -/
def completedDeltaTensorMultiplierLpEquivSLL (hp : p ≠ ∞) (hq_lt_p : q < p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) ≃ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) :=
  completedDeltaTensorEquivSLLOfDenseSimple
    (dense_simpleFunc_multiplier_koetheBochner_lp hp hq_lt_p hqr)

@[simp, grind =] theorem completedDeltaTensorMultiplierLpEquivSLL_apply (hp : p ≠ ∞)
    (hq_lt_p : q < p) (hqr : q⁻¹ = p⁻¹ + r⁻¹)
    (w : CompletedDeltaTensor μ (LipZero ℝ 0) (MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ))) :
    completedDeltaTensorMultiplierLpEquivSLL (μ := μ) hp hq_lt_p hqr w =
      completedDeltaTensorToSLL w :=
  completedDeltaTensorEquivSLLOfDenseSimple_apply _ w

end LebesgueCorollaries

section CompletedIccDisproofs

private abbrev CompletedIcc : Type :=
  NullMeasurableSpace (Set.Icc (0 : ℝ) 1) (Measure.comap Subtype.val (volume : Measure ℝ))
private abbrev iccVal (x : CompletedIcc) : ℝ := (x : Set.Icc (0 : ℝ) 1).1

private lemma measurableSet_preimage_completedIcc {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (iccVal ⁻¹' S) :=
  (measurable_subtype_coe hS).nullMeasurableSet

private lemma completedIccVolume_preimage {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) :
    completedIccVolume (iccVal ⁻¹' S) = volume S := by
  rw [completedIccVolume_def]
  change (Measure.comap Subtype.val (volume : Measure ℝ)) (Subtype.val ⁻¹' S) = volume S
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ MeasurableSet.subtype_image measurableSet_Icc ht) volume
      (measurable_subtype_coe hS),
    Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hsub]

/-- Total mass of `completedIccVolume` on `[0, 1]` is `1`. -/
@[simp, grind =] theorem completedIccVolume_univ_eq_one : completedIccVolume Set.univ = 1 := by
  have huniv : (Set.univ : Set CompletedIcc) = iccVal ⁻¹' Set.Icc (0 : ℝ) 1 :=
    Set.ext fun x ↦ ⟨fun _ ↦ (x : Set.Icc (0 : ℝ) 1).2, fun _ ↦ trivial⟩
  rw [huniv, completedIccVolume_preimage measurableSet_Icc Subset.rfl, Real.volume_Icc]
  norm_num

private lemma completedIccVolume_ne_zero : completedIccVolume ≠ 0 := fun h0 ↦
  one_ne_zero (by rw [← completedIccVolume_univ_eq_one, h0, FunLike.coe_zero, Pi.zero_apply])
private def dyadicCompletedIcc (k : ℕ) : Set CompletedIcc :=
  iccVal ⁻¹' Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)
private abbrev dyadicLipVec (k : ℕ) : LipZero ℝ 0 :=
  lipZeroSepFamily (1 / 2) (by norm_num) {k + 1}
private def dyadicStepCompletedIcc (ω : CompletedIcc) : LipZero ℝ 0 :=
  ∑' k : ℕ, (dyadicCompletedIcc k).indicator (fun _ ↦ dyadicLipVec k) ω

private lemma pairwise_disjoint_dyadicCompletedIcc :
    Pairwise (Function.onFun Disjoint dyadicCompletedIcc) := by
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (dyadicCompletedIcc j) (dyadicCompletedIcc k) :=
    fun {j k} hjk ↦ Set.disjoint_left.mpr fun ω hωj hωk ↦ by
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
      linarith [(Set.mem_Ioc.mp hωj).1, (Set.mem_Ioc.mp hωk).2]
  intro j k hne; exact (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm

private lemma completedIccVolume_dyadicCompletedIcc_pos (k : ℕ) :
    0 < completedIccVolume (dyadicCompletedIcc k) := by
  have hsub : Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ⟨h1, h2⟩ ↦ ⟨(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)).le.trans h1.le,
      h2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  rw [dyadicCompletedIcc, completedIccVolume_preimage measurableSet_Ioc hsub, Real.volume_Ioc,
    ENNReal.ofReal_pos, sub_pos, pow_succ]
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]

private lemma norm_dyadicLipVec_sub {j k : ℕ} (hjk : j ≠ k) :
    ‖dyadicLipVec j - dyadicLipVec k‖ = 1 :=
  norm_lipZeroSepFamily_sub (by norm_num) (by norm_num) (by norm_num) fun heq ↦ by
    have hmem : j + 1 ∈ ({j + 1} : Set ℕ) \ {0} := ⟨rfl, Nat.succ_ne_zero j⟩
    rw [heq] at hmem; exact hjk (Nat.succ.inj hmem.1)

private lemma dyadicStepCompletedIcc_apply_of_mem {k : ℕ} {ω : CompletedIcc}
    (hω : ω ∈ dyadicCompletedIcc k) : dyadicStepCompletedIcc ω = dyadicLipVec k := by
  change (∑' n : ℕ, (dyadicCompletedIcc n).indicator (fun _ ↦ dyadicLipVec n) ω) = dyadicLipVec k
  rw [tsum_eq_single k (fun n hnk ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (pairwise_disjoint_dyadicCompletedIcc hnk.symm) hω) _)]
  exact Set.indicator_of_mem hω _

private lemma memLp_top_dyadicStepCompletedIcc :
    MemLp dyadicStepCompletedIcc ∞ completedIccVolume := by
  have hmeas (k : ℕ) : MeasurableSet (dyadicCompletedIcc k) :=
    measurableSet_preimage_completedIcc measurableSet_Ioc
  have h0_of_not {ω : CompletedIcc} (hno : ∀ k, ω ∉ dyadicCompletedIcc k) :
      dyadicStepCompletedIcc ω = 0 := by
    change (∑' k : ℕ, (dyadicCompletedIcc k).indicator (fun _ ↦ dyadicLipVec k) ω) = 0; simp [hno]
  have haesm : AEStronglyMeasurable dyadicStepCompletedIcc completedIccVolume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N ω ↦
        ∑ k ∈ Finset.range N, (dyadicCompletedIcc k).indicator (fun _ ↦ dyadicLipVec k) ω)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        aestronglyMeasurable_const.indicator (hmeas k)) (Eventually.of_forall fun ω ↦ ?_)
    by_cases hex : ∃ k : ℕ, ω ∈ dyadicCompletedIcc k
    · obtain ⟨k₀, hk₀⟩ := hex
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
      rw [dyadicStepCompletedIcc_apply_of_mem hk₀, Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀ _
      · exact fun k _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_dyadicCompletedIcc hne.symm) hk₀) _
      · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hN)).elim
    · push Not at hex
      rw [h0_of_not hex]; exact tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ by simp [hex]
  refine memLp_top_of_bound haesm 1 (Eventually.of_forall fun ω ↦ ?_)
  by_cases hex : ∃ k : ℕ, ω ∈ dyadicCompletedIcc k
  · obtain ⟨k, hk⟩ := hex
    rw [dyadicStepCompletedIcc_apply_of_mem hk, norm_lipZeroSepFamily (by norm_num) (by norm_num)]
  · push Not at hex; rw [h0_of_not hex, norm_zero]; exact zero_le_one

private lemma ae_norm_lp_top_le {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] (f : Lp F ∞ μ) : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖f‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with ω hω
  have htop : eLpNorm f ∞ μ = eLpNormEssSup f μ := eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  simpa only [toReal_eNorm, Lp.norm_def, htop] using
    ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top f) hω

private lemma not_denseRange_tensorToKoetheBochner_lp_top_lipZero_completedIcc :
    ¬ DenseRange (KoetheBochner.tensorToKoetheBochner (μ := completedIccVolume)
      (Z := Lp ℝ ∞ completedIccVolume) (E := LipZero ℝ 0)) := by
  let μ_c := completedIccVolume
  intro hdense
  let Φ₀ : KoetheBochner μ_c (Lp ℝ ∞ μ_c) (LipZero ℝ 0) :=
    KoetheBochner.ofLpTop (μ := μ_c) (Z := Lp ℝ ∞ μ_c)
      (memLp_top_dyadicStepCompletedIcc.toLp dyadicStepCompletedIcc)
  obtain ⟨u, hdist⟩ := Metric.denseRange_iff.mp hdense Φ₀ (1 / 4) (by norm_num)
  rw [dist_comm, dist_eq_norm] at hdist
  obtain ⟨m, v, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq u
  let V : Submodule ℝ (LipZero ℝ 0) := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let ψ : CompletedIcc → LipZero ℝ 0 :=
    fun ω ↦ ∑ i : Fin m, ((g i : CompletedIcc →ₘ[μ_c] ℝ) ω) • v i
  have hψ_mem (ω : CompletedIcc) : ψ ω ∈ V :=
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  have hΨ_coe : ((KoetheBochner.tensorToKoetheBochner (μ := μ_c)
      (∑ i : Fin m, v i ⊗ₜ[ℝ] g i)).val : CompletedIcc → LipZero ℝ 0) =ᵐ[μ_c] ψ := by
    rw [map_sum, KoetheBochner.val_sum]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ((KoetheBochner.tensorToKoetheBochner (μ := μ_c) (v i ⊗ₜ[ℝ] g i)).val :
          CompletedIcc → LipZero ℝ 0) =ᵐ[μ_c] fun ω ↦ ((g i : CompletedIcc →ₘ[μ_c] ℝ) ω) • v i :=
      fun i _ ↦ KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (v i) (g i)
    filter_upwards [AEEqFun.coeFn_fun_finsetSum Finset.univ
        (fun i ↦ (KoetheBochner.tensorToKoetheBochner (μ := μ_c) (v i ⊗ₜ[ℝ] g i)).val),
      Finset.univ.eventually_all.mpr hterm] with ω hsum hterms
    exact hsum.trans (Finset.sum_congr rfl fun i hi ↦ hterms i hi)
  let Δ : KoetheBochner μ_c (Lp ℝ ∞ μ_c) (LipZero ℝ 0) :=
    KoetheBochner.tensorToKoetheBochner (μ := μ_c) (∑ i : Fin m, v i ⊗ₜ[ℝ] g i) - Φ₀
  have hΔ_ae : ∀ᵐ ω ∂μ_c, ‖ψ ω - dyadicStepCompletedIcc ω‖ < 1 / 4 := by
    filter_upwards [ae_norm_lp_top_le Δ.normElement, Δ.coeFn_toAEEqFun_normElement,
      AEEqFun.coeFn_sub
        (KoetheBochner.tensorToKoetheBochner (μ := μ_c) (∑ i : Fin m, v i ⊗ₜ[ℝ] g i)).val Φ₀.val,
      hΨ_coe, memLp_top_dyadicStepCompletedIcc.coeFn_toLp] with ω hbd hnp hsub hψω hφω
    have hlt : ‖Δ.normElement ω‖ < 1 / 4 := hbd.trans_lt hdist
    rw [KoetheFunctionSpace.toAEEqFun_lp] at hnp
    rw [Real.norm_eq_abs, hnp, abs_of_nonneg (norm_nonneg _)] at hlt
    rwa [KoetheBochner.val_sub, hsub, Pi.sub_apply, hψω, KoetheBochner.val_ofLpTop, hφω] at hlt
  have hex_pt (k : ℕ) : ∃ ω ∈ dyadicCompletedIcc k, ‖ψ ω - dyadicLipVec k‖ < 1 / 4 := by
    obtain ⟨ω, hω, hlt⟩ := exists_of_ae_imp_mem (completedIccVolume_dyadicCompletedIcc_pos k).ne'
      (hΔ_ae.mono fun _ h _ ↦ h)
    exact ⟨ω, hω, by simpa only [dyadicStepCompletedIcc_apply_of_mem hω] using hlt⟩
  choose ω_seq hω_mem hω_e using hex_pt
  let y : ℕ → V := fun k ↦ ⟨ψ (ω_seq k), hψ_mem (ω_seq k)⟩
  have hy_ball (k : ℕ) : y k ∈ Metric.closedBall (0 : V) (5 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖ψ (ω_seq k)‖ ≤ 5 / 4
    have hn : ‖dyadicLipVec k‖ = 1 := norm_lipZeroSepFamily (by norm_num) (by norm_num) {k + 1}
    linarith [norm_sub_norm_le (ψ (ω_seq k)) (dyadicLipVec k), (hω_e k).le, hn]
  have hy_sep : ∀ {j k : ℕ}, j ≠ k → (1 / 2 : ℝ) < dist (y j) (y k) := fun {j k} hjk ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    have heq : dyadicLipVec j - dyadicLipVec k =
        (dyadicLipVec j - ψ (ω_seq j)) + (ψ (ω_seq j) - ψ (ω_seq k)) +
          (ψ (ω_seq k) - dyadicLipVec k) := by abel
    have htri : ‖dyadicLipVec j - dyadicLipVec k‖ ≤
        ‖dyadicLipVec j - ψ (ω_seq j)‖ + ‖ψ (ω_seq j) - ψ (ω_seq k)‖ +
          ‖ψ (ω_seq k) - dyadicLipVec k‖ := heq ▸ norm_add₃_le
    rw [norm_dyadicLipVec_sub hjk, norm_sub_rev (dyadicLipVec j)] at htri
    linarith [hω_e j, hω_e k]
  obtain ⟨_, -, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall (0 : V) (5 / 4)).tendsto_subseq hy_ball
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hσ_lim.cauchySeq (1 / 2) (by norm_num)
  have hclose : dist (y (σ N)) (y (σ (N + 1))) < 1 / 2 := hN N le_rfl (N + 1) (Nat.le_succ N)
  linarith [hclose, hy_sep (hσ_mono (Nat.lt_succ_self N)).ne]

/-- **Endpoint non-surjectivity disproof at `q = p` (`r = ∞`) over a complete finite measure**: on
`μ_c = completedIccVolume` (`IsFiniteMeasure μ_c`, `μ_c.IsComplete`, `μ_c Set.univ ≠ 0`) with
`p = q = 2` and `r = ∞`, all hypotheses of the source's second corollary (`lines 1377–1387`) hold,
yet the canonical isometric embeddings from both
`CompletedDeltaTensor μ_c (LipZero ℝ 0) (Lp ℝ ∞ μ_c)` and
`CompletedDeltaTensor μ_c (LipZero ℝ 0) (MultiplierSpace μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c))` into
`StronglyLatticeLipschitz μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c)` fail surjectivity. -/
theorem not_surjective_completedDeltaTensor_to_sll_lp_two_completedIcc :
    let μ_c := completedIccVolume
    IsFiniteMeasure μ_c ∧ μ_c.IsComplete ∧ μ_c Set.univ ≠ 0 ∧
      (1 : ℝ≥0∞) ≤ 2 ∧ (2 : ℝ≥0∞) ≤ 2 ∧ (2 : ℝ≥0∞) ≠ ∞ ∧
      (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (∞ : ℝ≥0∞)⁻¹ ∧
      ¬ Function.Surjective (completedDeltaTensorLpToSLL (μ := μ_c) (p := 2) (q := 2) (r := ∞)
        (by norm_num) le_rfl (by simp)) ∧
      ¬ Function.Surjective (completedDeltaTensorToSLL (μ := μ_c)
        (X := Lp ℝ 2 μ_c) (Y := Lp ℝ 2 μ_c)) := by
  let μ_c := completedIccVolume
  refine ⟨inferInstance, inferInstance, by rw [completedIccVolume_univ_eq_one]; exact one_ne_zero,
    by norm_num, le_rfl, by norm_num, by simp, ?_, ?_⟩
  · intro hsurj
    apply not_denseRange_tensorToKoetheBochner_lp_top_lipZero_completedIcc
    rw [← CompletedDeltaTensor.surjective_toKoetheBochnerLI_iff]; intro Φ
    obtain ⟨w, hw⟩ := hsurj
      ((StronglyLatticeLipschitz.lpEquivBochnerLp (μ := μ_c) (p := 2) (q := 2) (r := ∞)
        (by norm_num) le_rfl (by simp)).symm (KoetheBochner.lpEquivBochnerLp Φ))
    refine ⟨w, KoetheBochner.lpEquivBochnerLp.injective <|
      (StronglyLatticeLipschitz.lpEquivBochnerLp (μ := μ_c) (p := 2) (q := 2) (r := ∞)
        (by norm_num) le_rfl (by simp)).symm.injective ?_⟩
    simpa only [completedDeltaTensorLpToSLL_apply] using hw
  · intro hsurj
    have hdense_mul : DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ_c)
        (Z := MultiplierSpace μ_c (Lp ℝ 2 μ_c) (Lp ℝ 2 μ_c)) (E := LipZero ℝ 0)) := by
      rw [← CompletedDeltaTensor.surjective_toKoetheBochnerLI_iff]; intro Φ
      obtain ⟨w, hw⟩ := hsurj (StronglyLatticeLipschitz.koetheBochnerEquiv Φ)
      exact ⟨w, StronglyLatticeLipschitz.koetheBochnerEquiv.injective hw⟩
    exact not_denseRange_tensorToKoetheBochner_lp_top_lipZero_completedIcc <|
      denseRange_tensorToKoetheBochner_of_equiv (μ := μ_c) (E := LipZero ℝ 0)
        (MultiplierSpace.equivLpTop μ_c (Lp ℝ 2 μ_c)) (fun h ↦ by
          rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_equivLpTop,
            MultiplierSpace.toAEEqFun_eq_val]) hdense_mul

/-! ### 4. Complete-Measure Averaging Counterexample and Sharp Simple-Function Repairs -/

/-- Constant-output expectation operator `f ↦ (∫ ω, f ω ∂completedIccVolume) • 1` from
`L²(completedIccVolume)` into `L¹(completedIccVolume)`, agreeing with `x ↦ x` on constant
functions over a complete finite measure while failing the lattice Lipschitz inequality. -/
def integralConstOp : Lp ℝ 2 completedIccVolume →L[ℝ] Lp ℝ 1 completedIccVolume :=
  let μ_c := completedIccVolume
  LinearMap.mkContinuous
    { toFun := fun f ↦ (∫ ω, f ω ∂μ_c) • KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c)
      map_add' := fun f g ↦ by
        rw [← add_smul, ← integral_add ((Lp.memLp f).integrable (by norm_num))
          ((Lp.memLp g).integrable (by norm_num))]
        exact congrArg (· • _) (integral_congr_ae (Lp.coeFn_add f g))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_smul, ← smul_eq_mul, ← integral_smul]
        exact congrArg (· • _) (integral_congr_ae (Lp.coeFn_smul c f)) }
    1 (fun f ↦ by
      have hc1 : ‖KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c)‖ = 1 := by
        rw [Lp.norm_def, ← KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_constOne,
          eLpNorm_congr_ae (AEEqFun.coeFn_const CompletedIcc (1 : ℝ))]
        change (eLpNorm (fun _ : CompletedIcc ↦ (1 : ℝ)) 1 μ_c).toReal = 1
        rw [eLpNorm_const (1 : ℝ) one_ne_zero completedIccVolume_ne_zero,
          completedIccVolume_univ_eq_one]
        simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, mul_one, eNorm_one]
      have hle_eLp : eLpNorm (f : CompletedIcc → ℝ) 1 μ_c ≤
          eLpNorm (f : CompletedIcc → ℝ) 2 μ_c := by
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Lp.aestronglyMeasurable f)
        rwa [completedIccVolume_univ_eq_one, ENNReal.one_rpow, mul_one] at h
      change ‖(∫ ω, f ω ∂μ_c) • KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c)‖ ≤ 1 * ‖f‖
      rw [norm_smul, hc1, mul_one, one_mul, Lp.norm_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle_eLp)

@[simp, grind =] theorem integralConstOp_apply (f : Lp ℝ 2 completedIccVolume) :
    integralConstOp f = (∫ ω, f ω ∂completedIccVolume) •
      KoetheFunctionSpace.constOne completedIccVolume (Lp ℝ 1 completedIccVolume) := by rfl

/-- **Averaging counterexample to constant-only simple-function boundedness over a complete finite
measure**: on `μ_c = completedIccVolume` (`IsFiniteMeasure μ_c`, `μ_c.IsComplete`,
`μ_c Set.univ ≠ 0`) with `p = 2, q = 1, r = 2`, `integralConstOp : L²(μ_c) → L¹(μ_c)` matches the
identity kernel `Φ_id ω = linearEmbed 1` on all constant functions, and the constant simple
sequence `Φ_seq n := SimpleFunc.const _ (linearEmbed 1)` over the complete measurable space lies in
`L²(μ_c)` with bounded real `L²`-norms (all equal to `1`) and converges everywhere to `Φ_id`, yet
`integralConstOp` is neither lattice Lipschitz nor strongly lattice Lipschitz. -/
theorem integralConstOp_counterexample_corollary_5_3 :
    let Ω₀ := NullMeasurableSpace (Set.Icc (0 : ℝ) 1)
      (Measure.comap Subtype.val (volume : Measure ℝ))
    let μ_c : Measure Ω₀ := completedIccVolume
    let Φ_id : Ω₀ → LipZero ℝ 0 := fun _ ↦ LipZero.linearEmbed 1
    let Φ_seq : ℕ → SimpleFunc Ω₀ (LipZero ℝ 0) :=
      fun _ ↦ SimpleFunc.const Ω₀ (LipZero.linearEmbed 1)
    IsFiniteMeasure μ_c ∧ μ_c.IsComplete ∧ μ_c Set.univ ≠ 0 ∧
      (1 : ℝ≥0∞) ≤ 1 ∧ (1 : ℝ≥0∞) < 2 ∧ (2 : ℝ≥0∞) ≠ ∞ ∧
      (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ∧
      (∀ c : ℝ, (integralConstOp (KoetheFunctionSpace.const μ_c (Lp ℝ 2 μ_c) c) : Ω₀ → ℝ) =ᵐ[μ_c]
        fun ω ↦ Φ_id ω c) ∧
      (∀ n : ℕ, MemLp (Φ_seq n) 2 μ_c) ∧
      (∀ ω : Ω₀, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ_id ω))) ∧
      BddAbove (Set.range fun n ↦ (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) 2 μ_c).toReal) ∧
      (∀ n : ℕ, (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) 2 μ_c).toReal = 1) ∧
      ¬ IsLatticeLipschitz μ_c integralConstOp ∧
      ¬ IsStronglyLatticeLipschitz μ_c integralConstOp := by
  let μ_c : Measure CompletedIcc := completedIccVolume
  let Φ_id : CompletedIcc → LipZero ℝ 0 := fun _ ↦ LipZero.linearEmbed 1
  let Φ_seq : ℕ → SimpleFunc CompletedIcc (LipZero ℝ 0) :=
    fun _ ↦ SimpleFunc.const CompletedIcc (LipZero.linearEmbed 1)
  have hqr : (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1).symm
  have heLp_seq (n : ℕ) : (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) 2 μ_c).toReal = 1 := by
    have hfun : (fun ω ↦ ‖Φ_seq n ω‖) = fun _ : CompletedIcc ↦ (1 : ℝ) :=
      funext fun _ ↦ by simp [Φ_seq]
    rw [hfun, eLpNorm_const (1 : ℝ) (by norm_num) completedIccVolume_ne_zero,
      completedIccVolume_univ_eq_one]; simp
  have hnot_lat : ¬ IsLatticeLipschitz μ_c (integralConstOp : Lp ℝ 2 μ_c → Lp ℝ 1 μ_c) := by
    intro hlat
    let A : Set CompletedIcc := iccVal ⁻¹' Set.Icc 0 (1 / 2)
    have hA : MeasurableSet A := measurableSet_preimage_completedIcc measurableSet_Icc
    let f : Lp ℝ 2 μ_c := KoetheFunctionSpace.indicatorConst μ_c (Lp ℝ 2 μ_c) hA 1
    have hind := hlat.apply_indicator (map_zero integralConstOp) hA
      (KoetheFunctionSpace.constOne μ_c (Lp ℝ 2 μ_c))
    have hf_eq : f = (KoetheFunctionSpace.indicator (μ := μ_c) hA)
        (KoetheFunctionSpace.constOne μ_c (Lp ℝ 2 μ_c)) := by
      dsimp only [f]; rw [KoetheFunctionSpace.indicatorConst_def, KoetheFunctionSpace.const_one]
    rw [← hf_eq] at hind
    have hint_f : ∫ ω, f ω ∂μ_c = 1 / 2 := by
      have hae_f : (f : CompletedIcc → ℝ) =ᵐ[μ_c] A.indicator (fun _ ↦ (1 : ℝ)) := by
        simpa only [KoetheFunctionSpace.toAEEqFun_lp] using
          KoetheFunctionSpace.coeFn_toAEEqFun_indicatorConst (μ := μ_c) (X := Lp ℝ 2 μ_c) hA 1
      rw [integral_congr_ae hae_f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def,
        completedIccVolume_preimage measurableSet_Icc (Set.Icc_subset_Icc_right (by norm_num)),
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    have hL_ae : (integralConstOp f : CompletedIcc → ℝ) =ᵐ[μ_c] fun _ ↦ (1 / 2 : ℝ) := by
      rw [integralConstOp_apply, hint_f]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c)),
        (KoetheFunctionSpace.toAEEqFun_constOne (μ := μ_c) (X := Lp ℝ 1 μ_c)) ▸
          AEEqFun.coeFn_const CompletedIcc (1 : ℝ)] with ω hsm hc
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      simpa only [KoetheFunctionSpace.toAEEqFun_lp, Function.const_apply, mul_one] using
        congrArg ((1 / 2 : ℝ) * ·) hc
    have hR_ae : (integralConstOp f : CompletedIcc → ℝ) =ᵐ[μ_c]
        A.indicator ((integralConstOp (KoetheFunctionSpace.constOne μ_c (Lp ℝ 2 μ_c)) :
          Lp ℝ 1 μ_c) : CompletedIcc → ℝ) := by
      rw [hind]
      simpa only [KoetheFunctionSpace.toAEEqFun_lp] using
        KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ_c) hA
          (integralConstOp (KoetheFunctionSpace.constOne μ_c (Lp ℝ 2 μ_c)))
    let B : Set CompletedIcc := iccVal ⁻¹' Set.Ioc (1 / 2 : ℝ) 1
    have hae_eq : ∀ᵐ ω ∂μ_c, ω ∈ B → (1 / 2 : ℝ) = 0 := by
      filter_upwards [hL_ae, hR_ae] with ω hL hR hω
      have hnotA : ω ∉ A := fun hmem ↦ (not_le.mpr (Set.mem_Ioc.mp hω).1) (Set.mem_Icc.mp hmem).2
      rw [← hL, hR, Set.indicator_of_notMem hnotA]
    have hμ_B : μ_c B ≠ 0 := by
      have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
      rw [completedIccVolume_preimage measurableSet_Ioc hsub, Real.volume_Ioc]; norm_num
    obtain ⟨_, _, hbad⟩ := exists_of_ae_imp_mem hμ_B hae_eq
    norm_num at hbad
  refine ⟨inferInstance, inferInstance, by rw [completedIccVolume_univ_eq_one]; exact one_ne_zero,
    le_rfl, by norm_num, by norm_num, hqr, fun c ↦ ?_, fun _ ↦ memLp_const _,
    fun _ ↦ tendsto_const_nhds, ⟨1, Set.forall_mem_range.mpr fun n ↦ (heLp_seq n).le⟩,
    heLp_seq, hnot_lat, fun hs ↦ hnot_lat hs.isLatticeLipschitz⟩
  have hint_c : ∫ ω, (KoetheFunctionSpace.const μ_c (Lp ℝ 2 μ_c) c) ω ∂μ_c = c := by
    rw [integral_congr_ae (ae_const_lp μ_c c), integral_const, measureReal_def,
      completedIccVolume_univ_eq_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [integralConstOp_apply, hint_c]
  filter_upwards [Lp.coeFn_smul c (KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c)),
    (KoetheFunctionSpace.toAEEqFun_constOne (μ := μ_c) (X := Lp ℝ 1 μ_c)) ▸
      AEEqFun.coeFn_const CompletedIcc (1 : ℝ)] with ω hsm hc
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  have hc' : (KoetheFunctionSpace.constOne μ_c (Lp ℝ 1 μ_c) : CompletedIcc → ℝ) ω = 1 := hc
  rw [hc', mul_one]; simp

end CompletedIccDisproofs

section SharpRepairs

private lemma simpleFunc_memLp_top_lipZero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : SimpleFunc Ω (LipZero ℝ 0)) : MemLp s ∞ μ :=
  memLp_top_of_bound s.aestronglyMeasurable (∑ φ ∈ s.range, ‖φ‖)
    (Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun φ _ ↦ norm_nonneg φ) (s.mem_range_self ω))

private lemma exists_radialTruncate_simpleFunc_approx {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → LipZero ℝ 0} (hΦ : StronglyMeasurable Φ) :
    ∃ Φ_seq : ℕ → SimpleFunc Ω (LipZero ℝ 0),
      (∀ n ω, ‖Φ_seq n ω‖ ≤ ‖Φ ω‖) ∧ ∀ ω, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω)) := by
  let hΦ_norm : Measurable fun ω ↦ ENNReal.ofReal ‖Φ ω‖ := hΦ.norm.measurable.ennreal_ofReal
  let r_seq : ℕ → SimpleFunc Ω ℝ := fun n ↦
    (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal ‖Φ ω‖) n).map ENNReal.toReal
  let s_seq : ℕ → SimpleFunc Ω (LipZero ℝ 0) := hΦ.approx
  let Φ_seq : ℕ → SimpleFunc Ω (LipZero ℝ 0) := fun n ↦
    ((r_seq n).pair (s_seq n)).map (Function.uncurry LipZero.radialTruncate)
  have hΦseq_apply (n : ℕ) (ω : Ω) :
      Φ_seq n ω = LipZero.radialTruncate (r_seq n ω) (s_seq n ω) := by
    dsimp only [Φ_seq]
    rw [SimpleFunc.map_apply, SimpleFunc.pair_apply, Function.uncurry_apply_pair]
  have hr_nn (n : ℕ) (ω : Ω) : 0 ≤ r_seq n ω := ENNReal.toReal_nonneg
  have hr_le (n : ℕ) (ω : Ω) : r_seq n ω ≤ ‖Φ ω‖ := by
    have hle : SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal ‖Φ ω‖) n ω ≤ ENNReal.ofReal ‖Φ ω‖ := by
      rw [← SimpleFunc.iSup_eapprox_apply hΦ_norm ω]
      exact le_iSup (fun k ↦ (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal ‖Φ ω‖) k) ω) n
    simpa only [r_seq, SimpleFunc.coe_map, Function.comp_apply,
      ENNReal.toReal_ofReal (norm_nonneg (Φ ω))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  refine ⟨Φ_seq, fun n ω ↦ (hΦseq_apply n ω).symm ▸
      (LipZero.norm_radialTruncate_le (hr_nn n ω) (s_seq n ω)).trans (hr_le n ω), fun ω ↦ ?_⟩
  have hr_tend : Tendsto (fun n ↦ r_seq n ω) atTop (nhds ‖Φ ω‖) := by
    simp_rw [r_seq, SimpleFunc.map_apply]; rw [← ENNReal.toReal_ofReal (norm_nonneg (Φ ω))]
    exact (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      (SimpleFunc.tendsto_eapprox hΦ_norm ω)
  have hs_tend : Tendsto (fun n ↦ s_seq n ω) atTop (nhds (Φ ω)) := hΦ.tendsto_approx ω
  by_cases hΦ0 : ‖Φ ω‖ = 0
  · rw [norm_eq_zero.mp hΦ0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hΦ0 ▸ hr_tend)
    rw [sub_zero, hΦseq_apply]; exact LipZero.norm_radialTruncate_le (hr_nn n ω) (s_seq n ω)
  · have hΦ_pos : 0 < ‖Φ ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hΦ0)
    have hcoeff : Tendsto (fun n ↦ min (1 : ℝ) (r_seq n ω / ‖s_seq n ω‖)) atTop (nhds 1) := by
      have hdiv : Tendsto (fun n ↦ r_seq n ω / ‖s_seq n ω‖) atTop (nhds 1) := by
        have h := hr_tend.div hs_tend.norm hΦ0; rw [div_self hΦ0] at h; exact h
      simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
    have hsmul : Tendsto (fun n ↦ min (1 : ℝ) (r_seq n ω / ‖s_seq n ω‖) • s_seq n ω)
        atTop (nhds (Φ ω)) := by simpa only [one_smul] using hcoeff.smul hs_tend
    refine hsmul.congr' ?_
    filter_upwards [hr_tend.eventually (Ioi_mem_nhds hΦ_pos),
      hs_tend.norm.eventually (Ioi_mem_nhds hΦ_pos)] with n hrn hsn
    rw [hΦseq_apply, LipZero.radialTruncate_def]; congr 1; split_ifs with hle
    · exact min_eq_left ((one_le_div hsn).mpr hle)
    · rw [max_eq_left hrn.le, min_eq_right ((div_lt_one hsn).mpr (not_le.mp hle)).le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Repaired simple-function boundedness characterization (explicit kernel form)**: over a finite
measure `μ`, for all `1 ≤ q ≤ p < ∞` with `q⁻¹ = p⁻¹ + r⁻¹`, an operator `T : Lp ℝ p μ → Lp ℝ q μ`
is strongly lattice Lipschitz if and only if `T` is represented `μ`-a.e. by a `LipZero ℝ 0` family
`Φ` approximated `μ`-a.e. by simple functions `Φ_seq n` with bounded `L^r` norms. -/
theorem isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) {T : Lp ℝ p μ → Lp ℝ q μ} :
    IsStronglyLatticeLipschitz μ T ↔
      ∃ (Φ : Ω → LipZero ℝ 0) (Φ_seq : ℕ → SimpleFunc Ω (LipZero ℝ 0)),
        (∀ f : Lp ℝ p μ, (T f : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω (f ω)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω))) ∧
        BddAbove (Set.range fun n ↦ (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) r μ).toReal) := by
  refine ⟨fun hT ↦ ?_, fun ⟨Φ, Φ_seq, hT_rep, hlim, hbdd⟩ ↦ ?_⟩
  · let T_sll : StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) := ⟨T, hT⟩
    let Φ_lp := StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr T_sll
    let hsm : AEStronglyMeasurable Φ_lp μ := Lp.aestronglyMeasurable Φ_lp
    let Φ : Ω → LipZero ℝ 0 := hsm.mk Φ_lp
    have hΦ_ae : (Φ_lp : Ω → LipZero ℝ 0) =ᵐ[μ] Φ := hsm.ae_eq_mk
    obtain ⟨Φ_seq, hnorm_le, htend⟩ :=
      exists_radialTruncate_simpleFunc_approx hsm.stronglyMeasurable_mk
    have hrep (f : Lp ℝ p μ) : (T f : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω (f ω) := by
      have hback : (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm Φ_lp = T_sll :=
        (StronglyLatticeLipschitz.lpEquivBochnerLp hp hq_le_p hqr).symm_apply_apply T_sll
      have h1 := StronglyLatticeLipschitz.coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply
        hp hq_le_p hqr Φ_lp f
      rw [hback] at h1
      filter_upwards [h1, hΦ_ae] with ω hω hΦω
      exact hω.trans (congrArg (fun φ : LipZero ℝ 0 ↦ φ (f ω)) hΦω)
    refine ⟨Φ, Φ_seq, hrep, Eventually.of_forall htend,
      ⟨‖Φ_lp‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩⟩
    have heLp_le : eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) r μ ≤ eLpNorm (Φ_lp : Ω → LipZero ℝ 0) r μ :=
      (eLpNorm_mono (Φ_seq n).aestronglyMeasurable.norm fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hnorm_le n ω).trans
        (eLpNorm_congr_ae hΦ_ae.symm).le
    exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top Φ_lp) heLp_le).trans_eq (Lp.norm_def Φ_lp).symm
  · have hbfs : IsBanachFunctionSpace μ (MultiplierSpace μ (Lp ℝ p μ) (Lp ℝ q μ)) :=
      ⟨⟨(MultiplierSpace.lpEquivLp hp hq_le_p hqr).symm
          (KoetheFunctionSpace.constOne μ (Lp ℝ r μ)), by
        rw [MultiplierSpace.toAEEqFun_eq_val, MultiplierSpace.val_lpEquivLp_symm,
          ← KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_constOne]⟩⟩
    have hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Lp ℝ p μ)) ⊆
        Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Lp ℝ q μ)) :=
      (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ)
        (X := Lp ℝ p μ) (Y := Lp ℝ q μ)).mp hbfs
    have hΦ_ae_meas : AEStronglyMeasurable Φ μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (Φ_seq n).aestronglyMeasurable) hlim
    let Φ' : Ω → LipZero ℝ 0 := hΦ_ae_meas.mk Φ
    have hΦ'_ae : Φ =ᵐ[μ] Φ' := hΦ_ae_meas.ae_eq_mk
    let Ψ_lp : ℕ → Lp (LipZero ℝ 0) ∞ μ := fun n ↦
      (simpleFunc_memLp_top_lipZero μ (Φ_seq n)).toLp (Φ_seq n)
    have hΨ_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ψ_lp n ω) atTop (nhds (Φ' ω)) := by
      filter_upwards [hlim, hΦ'_ae,
        ae_all_iff.mpr fun n ↦ (simpleFunc_memLp_top_lipZero μ (Φ_seq n)).coeFn_toLp]
        with ω hω hΦ'ω hcoe
      exact (hΦ'ω ▸ hω).congr fun n ↦ (hcoe n).symm
    have hT_rep' (f : Lp ℝ p μ) :
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ Φ' ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by
      filter_upwards [hT_rep f, hΦ'_ae] with ω hω hΦ'ω
      rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, hω, hΦ'ω]
    obtain ⟨M, hM⟩ := hbdd
    have hkb_bdd : BddAbove (Set.range fun n ↦ ‖lpTopToMultiplierKoetheBochner hXY (Ψ_lp n)‖) := by
      refine ⟨M, Set.forall_mem_range.mpr fun n ↦ ?_⟩
      let K := lpTopToMultiplierKoetheBochner hXY (Ψ_lp n)
      have hK_norm : ‖K‖ = (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) r μ).toReal := by
        rw [KoetheBochner.norm_def,
          ← (MultiplierSpace.lpEquivLp (μ := μ) hp hq_le_p hqr).norm_map K.normElement,
          Lp.norm_def]
        congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [K.coeFn_toAEEqFun_normElement,
          (simpleFunc_memLp_top_lipZero μ (Φ_seq n)).coeFn_toLp] with ω hnp hcoe
        rw [MultiplierSpace.toAEEqFun_eq_val,
          ← MultiplierSpace.coe_lpEquivLp hp hq_le_p hqr K.normElement] at hnp
        rw [hnp, val_lpTopToMultiplierKoetheBochner, hcoe]
      rw [hK_norm]; exact hM (Set.mem_range_self n)
    exact (isStronglyLatticeLipschitz_iff_exists_lpTop_approx hXY).mpr
      ⟨Φ', Ψ_lp, hΦ_ae_meas.stronglyMeasurable_mk, hT_rep', hkb_bdd, hΨ_lim⟩

/-- **Repaired simple-function boundedness characterization (lattice Lipschitz and vanishing-at-zero
form)**: over a finite measure `μ`, for all `1 ≤ q ≤ p < ∞` with `q⁻¹ = p⁻¹ + r⁻¹`,
`T : Lp ℝ p μ → Lp ℝ q μ` is strongly lattice Lipschitz if and only if `T` is lattice Lipschitz with
`T 0 = 0` and its kernel `Φ` representing `T` on constants `const μ (Lp ℝ p μ) c` is
approximated `μ`-a.e. by simple functions `Φ_seq n` with bounded `L^r` norms. -/
theorem isStronglyLatticeLipschitz_lp_iff_isLatticeLipschitz_and_simpleFunc_approx
    (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) {T : Lp ℝ p μ → Lp ℝ q μ} :
    IsStronglyLatticeLipschitz μ T ↔
      IsLatticeLipschitz μ T ∧ T 0 = 0 ∧
      ∃ (Φ : Ω → LipZero ℝ 0) (Φ_seq : ℕ → SimpleFunc Ω (LipZero ℝ 0)),
        (∀ c : ℝ, (T (KoetheFunctionSpace.const μ (Lp ℝ p μ) c) : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω c) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω))) ∧
        BddAbove (Set.range fun n ↦ (eLpNorm (fun ω ↦ ‖Φ_seq n ω‖) r μ).toReal) := by
  refine ⟨fun hT ↦ ?_, fun ⟨hlat, hT0, Φ, Φ_seq, hconst, hlim, hbdd⟩ ↦ ?_⟩
  · obtain ⟨Φ, Φ_seq, hrep, hlim, hbdd⟩ :=
      (isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx hp hq_le_p hqr).mp hT
    refine ⟨hT.isLatticeLipschitz, hT.map_zero, Φ, Φ_seq, fun c ↦ ?_, hlim, hbdd⟩
    filter_upwards [hrep (KoetheFunctionSpace.const μ (Lp ℝ p μ) c),
      ae_const_lp μ (p := p) c] with ω hω hcω
    rw [hω, hcω]
  · have hT0' : (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) 0 = 0 := by
      simp only [Function.comp_apply, hT0, map_zero]
    obtain ⟨Ψ, hΨ_rep, _⟩ := isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero.mp
      ⟨(isLatticeLipschitz_iff_comp_toAEEqFun μ).mp hlat, hT0'⟩
    have hq_ae (q₀ : ℚ) : ∀ᵐ ω ∂μ, Φ ω (q₀ : ℝ) = Ψ ω (q₀ : ℝ) := by
      filter_upwards [hconst (q₀ : ℝ), hΨ_rep (KoetheFunctionSpace.const μ (Lp ℝ p μ) (q₀ : ℝ)),
        ae_const_lp μ (p := p) (q₀ : ℝ)] with ω h1 h2 hcω
      simpa only [Function.comp_apply, KoetheFunctionSpace.toAEEqFun_lp, hcω] using h1.symm.trans h2
    have hΦΨ : Φ =ᵐ[μ] Ψ := (ae_all_iff.mpr hq_ae).mono fun _ hω ↦ lipZero_eq_of_forall_rat hω
    have hT_rep (f : Lp ℝ p μ) : (T f : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω (f ω) := by
      filter_upwards [hΨ_rep f, hΦΨ] with ω h1 h2
      simpa only [Function.comp_apply, KoetheFunctionSpace.toAEEqFun_lp, h2] using h1
    exact (isStronglyLatticeLipschitz_lp_iff_exists_rep_and_simpleFunc_approx
      hp hq_le_p hqr).mpr ⟨Φ, Φ_seq, hT_rep, hlim, hbdd⟩

end SharpRepairs

end Papers.arxiv_2406_03895
