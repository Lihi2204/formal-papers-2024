module

public import Papers.arxiv_2410_01749.MatrixBounds
public import Papers.arxiv_2410_01749.DifferenceEquations

/-!
# Shared LQ Variational Calculus, Matrix-Inverse Adaptedness, and Summation by Parts

Shared $L^2$ random-matrix action, transpose/inverse adaptedness, quadratic-form calculus,
coercivity, and discrete stochastic summation by parts for Section 4 (Problems (FLQ) and (BLQ))
of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `integrable_inner_euclMul_of_memLp`, `isAdaptedEssBounded_transpose`,
  `isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef`, `sliceL2_mulVec_of_essBounded`,
  `sliceL2_mulVec_adapted`, `sliceL2_inv_mulVec`: random-matrix action and inverse adaptedness.
* `quadFormIntegral`, `quadFormIntegral_nonneg`, `le_quadFormIntegral_of_sub_smul_one_posSemidef`,
  `quadFormIntegral_sub`, `half_quadFormIntegral_sub`: quadratic-form calculus and coercivity.
* `adaptedPathL2_summation_by_parts`, `adaptedPathL2_summation_by_parts_right`,
  `inner_sliceZero_left`, `integral_inner_constSliceL2_zero_left`: summation by parts & bridges.

## Source correspondence & errata

Section 4, Problems (FLQ) and (BLQ). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

/-! ### 1. Random-Matrix Action, Transpose/Inverse Adaptedness, and `SliceL2` Multiplication -/

section RandomMatrixAction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

private lemma ae_norm_euclMul_le {P : Measure Ω} {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : MemLp A ∞ P) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖euclMul (A ω) x‖ ≤ Real.sqrt (m * n) * (eLpNorm A ∞ P).toReal * ‖x‖ := by
  have htop : eLpNorm A ∞ P ≠ ⊤ := hA.eLpNorm_ne_top
  rw [eLpNorm_exponent_top hA.aestronglyMeasurable] at htop
  filter_upwards [ENNReal.ae_le_essSup (fun ω ↦ ‖A ω‖ₑ)] with ω hω x
  have hle := ENNReal.toReal_mono htop hω
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ← eLpNorm_exponent_top hA.aestronglyMeasurable] at hle
  calc ‖euclMul (A ω) x‖ ≤ matrixFrobeniusNorm (A ω) * ‖x‖ := norm_euclMul_le (A ω) x
    _ ≤ Real.sqrt (m * n) * ‖A ω‖ * ‖x‖ := by gcongr; exact matrixFrobeniusNorm_le_sqrt_mul_norm _
    _ ≤ Real.sqrt (m * n) * (eLpNorm A ∞ P).toReal * ‖x‖ := by gcongr

private lemma memLp_two_euclMul_of_memLp {P : Measure Ω} {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : MemLp A ∞ P)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : MemLp (fun ω ↦ euclMul (A ω) (u ω)) 2 P :=
  ((Lp.memLp u).norm.const_smul (Real.sqrt (m * n) * (eLpNorm A ∞ P).toReal)).mono'
    (continuous_euclMul.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u)))
    ((ae_norm_euclMul_le hA).mono fun _ hω ↦ hω _)

private lemma norm_lp_le_mul_of_ae {P : Measure Ω} {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Lp E 2 P} {u : Lp F 2 P} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C * ‖u ω‖) : ‖f‖ ≤ C * ‖u‖ := by
  have heLp : eLpNorm f 2 P ≤ eLpNorm (fun ω ↦ C • (u : Ω → F) ω) 2 P :=
    eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable f) <|
      hle.mono fun _ hω ↦ by rwa [norm_smul, Real.norm_of_nonneg hC]
  have hsmul : eLpNorm (fun ω ↦ C • (u : Ω → F) ω) 2 P = ENNReal.ofReal C * eLpNorm u 2 P := by
    change eLpNorm (C • (u : Ω → F)) 2 P = ENNReal.ofReal C * eLpNorm u 2 P
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) (heLp.trans_eq hsmul)
  change (eLpNorm f 2 P).toReal ≤ (ENNReal.ofReal C * eLpNorm u 2 P).toReal at hto
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def, ← Lp.norm_def] at hto

/-- Integrability of `ω ↦ inner ℝ (euclMul (A ω) (u ω)) (v ω)` for `MemLp A ∞ P` and `L²` vecs. -/
theorem integrable_inner_euclMul_lp_of_memLp {P : Measure Ω} {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : MemLp A ∞ P)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) (v : Lp (EuclideanSpace ℝ (Fin m)) 2 P) :
    Integrable (fun ω ↦ inner ℝ (euclMul (A ω) (u ω)) (v ω)) P :=
  (L2.integrable_inner (𝕜 := ℝ) ((memLp_two_euclMul_of_memLp hA u).toLp _) v).congr
    ((memLp_two_euclMul_of_memLp hA u).coeFn_toLp.mono fun _ hω ↦ by dsimp only; rw [hω])

/-- Integrability of `ω ↦ inner ℝ (euclMul (A ω) (u ω)) (v ω)` for `MemLp A ∞ P` on `SliceL2`. -/
theorem integrable_inner_euclMul_of_memLp {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {i j : Fin (N + 1)} {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : MemLp A ∞ P)
    (u : SliceL2 ℱ P i (EuclideanSpace ℝ (Fin n)))
    (v : SliceL2 ℱ P j (EuclideanSpace ℝ (Fin m))) :
    Integrable (fun ω ↦ inner ℝ (euclMul (A ω) ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω))
      ((v : Lp (EuclideanSpace ℝ (Fin m)) 2 P) ω)) P :=
  integrable_inner_euclMul_lp_of_memLp hA _ _

/-- Sub-$\sigma$-algebra a.e. strong measurability is preserved under matrix transposition. -/
theorem aestronglyMeasurable_matrix_transpose {mΩ : MeasurableSpace Ω} (m₀ : MeasurableSpace Ω)
    {P : @Measure Ω mΩ} {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : AEStronglyMeasurable[m₀] A P) : AEStronglyMeasurable[m₀] (fun ω ↦ (A ω)ᵀ) P :=
  continuous_id.matrix_transpose.comp_aestronglyMeasurable hA

/-- Essential boundedness `MemLp · ∞ P` is preserved under matrix transposition. -/
theorem memLp_top_matrix_transpose {P : Measure Ω} {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : MemLp A ∞ P) : MemLp (fun ω ↦ (A ω)ᵀ) ∞ P :=
  hA.mono (aestronglyMeasurable_matrix_transpose mΩ hA.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by simp only [Matrix.norm_transpose, le_rfl])

/-- Terminal essential boundedness is preserved under matrix transposition. -/
theorem isTerminalEssBounded_transpose {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} {m n : ℕ}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hG : IsTerminalEssBounded ℱ P G) :
    IsTerminalEssBounded ℱ P (fun ω ↦ (G ω)ᵀ) :=
  (isTerminalEssBounded_iff ℱ P _).mpr
    ⟨aestronglyMeasurable_matrix_transpose (shiftedFiltration ℱ (Fin.last N))
      ((isTerminalEssBounded_iff ℱ P G).mp hG).1,
     memLp_top_matrix_transpose ((isTerminalEssBounded_iff ℱ P G).mp hG).2⟩

/-- Adapted essential boundedness is preserved under matrix transposition. -/
theorem isAdaptedEssBounded_transpose {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} {m n : ℕ}
    {A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hA : IsAdaptedEssBounded ℱ P A) :
    IsAdaptedEssBounded ℱ P (fun k ω ↦ (A k ω)ᵀ) :=
  (isAdaptedEssBounded_iff ℱ P _).mpr fun k ↦
    ⟨aestronglyMeasurable_matrix_transpose (shiftedFiltration ℱ k.castSucc)
      ((isAdaptedEssBounded_iff ℱ P A).mp hA k).1,
     memLp_top_matrix_transpose ((isAdaptedEssBounded_iff ℱ P A).mp hA k).2⟩

private lemma aestronglyMeasurable_inv_of {mΩ : MeasurableSpace Ω} (m₀ : MeasurableSpace Ω)
    {P : @Measure Ω mΩ} {m : ℕ} {R : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hR : AEStronglyMeasurable[m₀] R P) : AEStronglyMeasurable[m₀] (fun ω ↦ (R ω)⁻¹) P := by
  let R' := hR.mk R
  have hm : Measurable[m₀] (fun ω ↦ (R' ω)⁻¹) := measurable_matrix_inv.comp <|
    Measurable.of_eval_matrix R' fun i j ↦
      (Continuous.comp_stronglyMeasurable (continuous_id.matrix_elem i j)
        hR.stronglyMeasurable_mk).measurable
  have hsm : StronglyMeasurable[m₀]
      (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (R' ω)⁻¹ i j • Matrix.single i j (1 : ℝ)) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (hm.eval_matrix (i := i) (j := j)).stronglyMeasurable.smul_const _
  refine hsm.aestronglyMeasurable.congr (hR.ae_eq_mk.mono fun ω hω ↦ ?_)
  dsimp only; rw [hω]; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]; rfl

/-- Adapted essential boundedness of `k ω ↦ (R k ω)⁻¹` when `R` is uniformly coercive. -/
theorem isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef {ℱ : Filtration (Fin N) mΩ}
    {P : Measure Ω} {m : ℕ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef) :
    IsAdaptedEssBounded ℱ P (fun k ω ↦ (R k ω)⁻¹) := by
  rw [isAdaptedEssBounded_iff] at hR ⊢
  refine fun k ↦ let hm := aestronglyMeasurable_inv_of (shiftedFiltration ℱ k.castSucc) (hR k).1
    ⟨hm, memLp_top_of_bound (hm.mono ((shiftedFiltration ℱ).le k.castSucc)) δ⁻¹ ?_⟩
  filter_upwards [hR_pos k] with ω hω
  rw [Matrix.norm_le_iff (inv_nonneg.mpr hδ.le)]
  intro i j; let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have hinv := norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hω ej
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hent : (euclMul (R k ω)⁻¹ ej) i = (R k ω)⁻¹ i j := by
    simp [ej, euclMul_def, Matrix.toLpLin_apply, EuclideanSpace.single]
  rw [hej, mul_one] at hinv
  exact (by rw [← hent]; exact PiLp.norm_apply_le _ i : ‖(R k ω)⁻¹ i j‖ ≤ _).trans hinv

section EssBoundedMulVec

variable (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) {k : Fin (N + 1)} {m n : ℕ}
  {A : Ω → Matrix (Fin m) (Fin n) ℝ}
  (hA_meas : AEStronglyMeasurable[shiftedFiltration ℱ k] A P) (hA_Lp : MemLp A ∞ P)

/-- Continuous linear action of an adapted essentially bounded random matrix on `SliceL2`. -/
noncomputable def sliceL2_mulVec_of_essBounded :
    SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n)) →L[ℝ] SliceL2 ℱ P k (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨(memLp_two_euclMul_of_memLp hA_Lp (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P)).toLp _,
          mem_lpMeas_iff_aestronglyMeasurable.mpr
            ((continuous_euclMul.comp_aestronglyMeasurable
              (hA_meas.prodMk (lpMeas.aestronglyMeasurable u))).congr
              (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp.symm)⟩
      map_add' := fun u v ↦ Subtype.ext <| Lp.ext <|
        (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp.trans <| EventuallyEq.trans
          (by filter_upwards [Lp.coeFn_add (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P)
                (v : Lp (EuclideanSpace ℝ (Fin n)) 2 P),
              (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp,
              (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp] with ω huv hu hv
              simp only [Submodule.coe_add, Pi.add_apply] at huv hu hv ⊢
              rw [huv, euclMul_add_right, hu, hv])
          (Lp.coeFn_add _ _).symm
      map_smul' := fun c u ↦ Subtype.ext <| Lp.ext <|
        (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp.trans <| EventuallyEq.trans
          (by filter_upwards [Lp.coeFn_smul c (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P),
              (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp] with ω hcu hu
              simp only [Submodule.coe_smul, Pi.smul_apply] at hcu hu ⊢
              rw [hcu, euclMul_smul_right, hu])
          (Lp.coeFn_smul c _).symm }
    (Real.sqrt (m * n) * (eLpNorm A ∞ P).toReal) fun u ↦
      norm_lp_le_mul_of_ae (by positivity) <| by
        filter_upwards [(memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp,
          ae_norm_euclMul_le hA_Lp] with ω htoLp hbd
        change ‖((memLp_two_euclMul_of_memLp hA_Lp _).toLp _) ω‖ ≤ _; rw [htoLp]; exact hbd _

/-- Almost-everywhere evaluation of `sliceL2_mulVec_of_essBounded`. -/
theorem coeFn_sliceL2_mulVec_of_essBounded (u : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n))) :
    ((sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp u :
      Lp (EuclideanSpace ℝ (Fin m)) 2 P) : Ω → EuclideanSpace ℝ (Fin m)) =ᵐ[P]
      fun ω ↦ euclMul (A ω) ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) :=
  (memLp_two_euclMul_of_memLp hA_Lp _).coeFn_toLp

/-- Essential-supremum norm bound `‖sliceL2_mulVec_of_essBounded ... u‖ ≤ C * ‖u‖`. -/
theorem norm_sliceL2_mulVec_of_essBounded_le (u : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n))) :
    ‖sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp u‖ ≤
      Real.sqrt (m * n) * (eLpNorm A ∞ P).toReal * ‖u‖ :=
  ((sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg u))

/-- Bochner-integral representation of `inner ℝ (sliceL2_mulVec_of_essBounded ... u) v`. -/
theorem inner_sliceL2_mulVec_eq_integral (u : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n)))
    (v : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin m))) :
    inner ℝ (sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp u) v =
      ∫ ω, inner ℝ (euclMul (A ω) ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω))
        ((v : Lp (EuclideanSpace ℝ (Fin m)) 2 P) ω) ∂P :=
  (inner_sliceL2_eq_integral _ v).trans <| integral_congr_ae <|
    (coeFn_sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp u).mono fun _ hω ↦ by
      dsimp only; rw [hω]

/-- Adjoint identity moving a random matrix across a `SliceL2` inner product to its transpose. -/
theorem inner_sliceL2_mulVec_left (u : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n)))
    (v : SliceL2 ℱ P k (EuclideanSpace ℝ (Fin m))) :
    inner ℝ (sliceL2_mulVec_of_essBounded ℱ P hA_meas hA_Lp u) v =
      inner ℝ u (sliceL2_mulVec_of_essBounded ℱ P
        (aestronglyMeasurable_matrix_transpose (shiftedFiltration ℱ k) hA_meas)
        (memLp_top_matrix_transpose hA_Lp) v) := by
  rw [inner_sliceL2_mulVec_eq_integral]
  conv_rhs => rw [real_inner_comm, inner_sliceL2_mulVec_eq_integral]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [inner_euclMul_left (A ω), real_inner_comm])

end EssBoundedMulVec

section AdaptedMulVec

variable (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) {m n : ℕ}
  {A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hA : IsAdaptedEssBounded ℱ P A)

/-- Adapted step specialization of `sliceL2_mulVec_of_essBounded` for `A : Fin N → Ω → Matrix`. -/
noncomputable def sliceL2_mulVec_adapted (k : Fin N) :
    SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m)) :=
  sliceL2_mulVec_of_essBounded ℱ P ((isAdaptedEssBounded_iff ℱ P A).mp hA k).1
    ((isAdaptedEssBounded_iff ℱ P A).mp hA k).2

/-- Definitional unfolding lemma for `sliceL2_mulVec_adapted`. -/
theorem sliceL2_mulVec_adapted_def (k : Fin N) : sliceL2_mulVec_adapted ℱ P hA k =
    sliceL2_mulVec_of_essBounded ℱ P ((isAdaptedEssBounded_iff ℱ P A).mp hA k).1
      ((isAdaptedEssBounded_iff ℱ P A).mp hA k).2 := by rfl

/-- Pointwise evaluation unfolding lemma for `sliceL2_mulVec_adapted`. -/
@[simp, grind =] theorem sliceL2_mulVec_adapted_apply (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) : sliceL2_mulVec_adapted ℱ P hA k u =
    sliceL2_mulVec_of_essBounded ℱ P ((isAdaptedEssBounded_iff ℱ P A).mp hA k).1
      ((isAdaptedEssBounded_iff ℱ P A).mp hA k).2 u := by rfl

/-- Almost-everywhere evaluation of `sliceL2_mulVec_adapted`. -/
theorem coeFn_sliceL2_mulVec_adapted (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ((sliceL2_mulVec_adapted ℱ P hA k u : Lp (EuclideanSpace ℝ (Fin m)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ euclMul (A k ω) ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) :=
  coeFn_sliceL2_mulVec_of_essBounded ℱ P _ _ u

/-- Adjoint identity for `sliceL2_mulVec_adapted` and `isAdaptedEssBounded_transpose`. -/
theorem inner_sliceL2_mulVec_adapted_left (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n)))
    (v : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    inner ℝ (sliceL2_mulVec_adapted ℱ P hA k u) v =
      inner ℝ u (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hA) k v) :=
  inner_sliceL2_mulVec_left ℱ P _ _ u v

end AdaptedMulVec

section InvMulVec

variable (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) {m : ℕ}
  {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
  (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)

include hR hδ hR_pos

/-- Adapted inverse operator `u ↦ (R k)⁻¹ u` on `SliceL2` under `R k - δ • 1 ⪰ 0`. -/
noncomputable def sliceL2_inv_mulVec (k : Fin N) :
    SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m)) :=
  sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef hR hδ hR_pos) k

/-- Definitional unfolding lemma for `sliceL2_inv_mulVec`. -/
theorem sliceL2_inv_mulVec_def (k : Fin N) :
    sliceL2_inv_mulVec ℱ P hR hδ hR_pos k = sliceL2_mulVec_adapted ℱ P
      (isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef hR hδ hR_pos) k := by rfl

/-- Pointwise evaluation unfolding lemma for `sliceL2_inv_mulVec`. -/
@[simp, grind =] theorem sliceL2_inv_mulVec_apply (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u = sliceL2_mulVec_adapted ℱ P
      (isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef hR hδ hR_pos) k u := by rfl

/-- Almost-everywhere evaluation of `sliceL2_inv_mulVec`. -/
theorem coeFn_sliceL2_inv_mulVec (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    ((sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u : Lp (EuclideanSpace ℝ (Fin m)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ euclMul (R k ω)⁻¹ ((u : Lp (EuclideanSpace ℝ (Fin m)) 2 P) ω) :=
  coeFn_sliceL2_mulVec_adapted ℱ P _ k u

/-- Sharp `δ⁻¹` operator-norm bound for `sliceL2_inv_mulVec`. -/
theorem norm_sliceL2_inv_mulVec_le (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    ‖sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u‖ ≤ δ⁻¹ * ‖u‖ :=
  norm_lp_le_mul_of_ae (inv_nonneg.mpr hδ.le) <| by
    filter_upwards [coeFn_sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u, hR_pos k] with ω hinv hω
    change ‖((sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u :
      Lp (EuclideanSpace ℝ (Fin m)) 2 P) ω)‖ ≤ _
    rw [hinv]; exact norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hω _

/-- Left inverse cancellation `R_k⁻¹ (R_k u) = u` on `SliceL2`. -/
theorem sliceL2_mulVec_inv_cancel_left (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    sliceL2_inv_mulVec ℱ P hR hδ hR_pos k (sliceL2_mulVec_adapted ℱ P hR k u) = u := by
  ext1; apply Lp.ext
  filter_upwards [coeFn_sliceL2_inv_mulVec ℱ P hR hδ hR_pos k _,
    coeFn_sliceL2_mulVec_adapted ℱ P hR k u, hR_pos k] with ω hinv hmul hω
  rw [hinv, hmul, euclMul_inv_cancel_left (posDef_of_sub_smul_one_posSemidef hδ hω)]

/-- Right inverse cancellation `R_k (R_k⁻¹ u) = u` on `SliceL2`. -/
theorem sliceL2_mulVec_inv_cancel_right (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin m))) :
    sliceL2_mulVec_adapted ℱ P hR k (sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u) = u := by
  ext1; apply Lp.ext
  filter_upwards [coeFn_sliceL2_mulVec_adapted ℱ P hR k _,
    coeFn_sliceL2_inv_mulVec ℱ P hR hδ hR_pos k u, hR_pos k] with ω hmul hinv hω
  rw [hmul, hinv, euclMul_inv_cancel_right (posDef_of_sub_smul_one_posSemidef hδ hω)]

end InvMulVec

end RandomMatrixAction

/-! ### 2. Quadratic Form Cost Building Blocks -/

section QuadForm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ} {P : Measure Ω} {n : ℕ}

/-- Expectation of a random quadratic form `∫ ω, ⟪euclMul (Q ω) (u ω), u ω⟫ ∂P` for `u ∈ L²`. -/
noncomputable def quadFormIntegral (P : Measure Ω) (Q : Ω → Matrix (Fin n) (Fin n) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : ℝ :=
  ∫ ω, inner ℝ (euclMul (Q ω) (u ω)) (u ω) ∂P

/-- Definitional unfolding lemma for `quadFormIntegral`. -/
theorem quadFormIntegral_def (P : Measure Ω) (Q : Ω → Matrix (Fin n) (Fin n) ℝ)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    quadFormIntegral P Q u = ∫ ω, inner ℝ (euclMul (Q ω) (u ω)) (u ω) ∂P := by rfl

/-- Zero matrix gives zero quadratic form integral. -/
@[simp, grind =] theorem quadFormIntegral_zero_left (P : Measure Ω)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    quadFormIntegral P (0 : Ω → Matrix (Fin n) (Fin n) ℝ) u = 0 := by simp [quadFormIntegral_def]

/-- Zero $L^2$ element gives zero quadratic form integral. -/
@[simp, grind =] theorem quadFormIntegral_zero_right (P : Measure Ω)
    (Q : Ω → Matrix (Fin n) (Fin n) ℝ) :
    quadFormIntegral P Q (0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) = 0 := by
  rw [quadFormIntegral_def, integral_congr_ae <| (Lp.coeFn_zero _ 2 P).mono
    fun _ hω ↦ by simp only [Pi.zero_apply] at hω ⊢; rw [hω, euclMul_zero_right, inner_zero_left]]
  simp

/-- Negation invariance of `quadFormIntegral`. -/
@[simp, grind =] theorem quadFormIntegral_neg_right (P : Measure Ω)
    (Q : Ω → Matrix (Fin n) (Fin n) ℝ) (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    quadFormIntegral P Q (-u) = quadFormIntegral P Q u :=
  (quadFormIntegral_def P Q _).trans <| (integral_congr_ae <| (Lp.coeFn_neg u).mono fun _ hω ↦ by
    simp only [Pi.neg_apply] at hω
    rw [hω, euclMul_neg_right, inner_neg_left, inner_neg_right, neg_neg]).trans
    (quadFormIntegral_def P Q u).symm

/-- Nonnegativity of `quadFormIntegral P Q u` when `Q ω` is a.e. positive semidefinite. -/
theorem quadFormIntegral_nonneg {Q : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hQ_pos : ∀ᵐ ω ∂P, (Q ω).PosSemidef) (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    0 ≤ quadFormIntegral P Q u :=
  integral_nonneg_of_ae (hQ_pos.mono fun _ hω ↦ inner_euclMul_nonneg_of_posSemidef hω _)

private lemma norm_lp_sq_eq_integral {H : Type*} [NormedAddCommGroup H]
    (u : Lp H 2 P) : ‖u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂P := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [Lp.norm_def, ← ENNReal.toReal_pow, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u), eLpNorm', ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div,
    show (2 : ℝ≥0∞).toReal = 2 by simp, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one, integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hf.1]
  congr 1; exact lintegral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← ofReal_norm, ← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      zero_le_two])

/-- Coercive lower bound `δ * ‖u‖ ^ 2 ≤ quadFormIntegral P Q u` when `Q - δ • 1 ⪰ 0` a.e. -/
theorem le_quadFormIntegral_of_sub_smul_one_posSemidef {Q : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hQ : MemLp Q ∞ P) {δ : ℝ} (hQ_pos : ∀ᵐ ω ∂P, (Q ω - δ • 1).PosSemidef)
    (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : δ * ‖u‖ ^ 2 ≤ quadFormIntegral P Q u := by
  rw [norm_lp_sq_eq_integral, ← integral_const_mul, quadFormIntegral_def]
  exact integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul δ)
    (integrable_inner_euclMul_lp_of_memLp hQ u u)
    (hQ_pos.mono fun _ hω ↦ le_inner_euclMul_of_sub_smul_one_posSemidef hω _)

/-- Nonpositive coercive quadratic form vanishes (`u = 0`). -/
theorem eq_zero_of_quadFormIntegral_le_zero {Q : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hQ : MemLp Q ∞ P) {δ : ℝ} (hδ : 0 < δ) (hQ_pos : ∀ᵐ ω ∂P, (Q ω - δ • 1).PosSemidef)
    {u : Lp (EuclideanSpace ℝ (Fin n)) 2 P} (hu : quadFormIntegral P Q u ≤ 0) : u = 0 :=
  norm_eq_zero.mp <| by
    nlinarith [sq_nonneg ‖u‖, nonpos_of_mul_nonpos_right
      ((le_quadFormIntegral_of_sub_smul_one_posSemidef hQ hQ_pos u).trans hu) hδ]

/-- Nonpositive sum of uniformly coercive quadratic forms forces every component to vanish. -/
theorem eq_zero_of_sum_quadFormIntegral_le_zero {m : ℕ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hR : ∀ k : Fin N, MemLp (R k) ∞ P)
    {δ : ℝ} (hδ : 0 < δ) (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    {u : Fin N → Lp (EuclideanSpace ℝ (Fin m)) 2 P}
    (hu : ∑ k : Fin N, quadFormIntegral P (R k) (u k) ≤ 0) : ∀ k : Fin N, u k = 0 := by
  have hnn : ∀ k : Fin N, 0 ≤ quadFormIntegral P (R k) (u k) := fun k ↦ quadFormIntegral_nonneg
    ((hR_pos k).mono fun _ hω ↦ (posDef_of_sub_smul_one_posSemidef hδ hω).posSemidef) (u k)
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp
    (le_antisymm hu (Finset.sum_nonneg fun k _ ↦ hnn k))
  exact fun k ↦ eq_zero_of_quadFormIntegral_le_zero (hR k) hδ (hR_pos k) (hsum0 k (by simp)).le

/-- Deterministic matrix quadratic form on `SliceL2 ℱ P 0` via `sliceZeroIso`. -/
theorem quadFormIntegral_const_sliceZero (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Matrix (Fin n) (Fin n) ℝ)
    (u : SliceL2 ℱ P 0 (EuclideanSpace ℝ (Fin n))) :
    quadFormIntegral P (fun _ ↦ M) (u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) =
      inner ℝ (euclMul M (sliceZeroIso ℱ P u)) (sliceZeroIso ℱ P u) := by
  have hae : (fun ω ↦ inner ℝ (euclMul M ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω))
      ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)) =ᵐ[P]
      fun _ ↦ inner ℝ (euclMul M (sliceZeroIso ℱ P u)) (sliceZeroIso ℱ P u) :=
    (coeFn_eq_sliceZeroIso ℱ P u).mono fun _ hω ↦ by dsimp only; rw [hω]
  rw [quadFormIntegral_def, integral_congr_ae hae, integral_const]; simp

/-- Uniform coercivity of `quadFormIntegral P (fun _ ↦ M)` for a deterministic `M.PosDef`. -/
theorem le_quadFormIntegral_const_of_posDef (P : Measure Ω) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : ∃ c > 0, ∀ u : Lp (EuclideanSpace ℝ (Fin n)) 2 P,
      c * ‖u‖ ^ 2 ≤ quadFormIntegral P (fun _ ↦ M) u := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_inner_euclMul_of_posDef hM
  refine ⟨c, hc, fun u ↦ ?_⟩
  rw [norm_lp_sq_eq_integral, ← integral_const_mul, quadFormIntegral_def]
  exact integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul c)
    (integrable_inner_euclMul_lp_of_memLp (memLp_top_const M) u u) (ae_of_all P fun _ ↦ hle _)

/-- Nonpositive deterministic positive definite quadratic form vanishes (`u = 0`). -/
theorem eq_zero_of_quadFormIntegral_const_le_zero_of_posDef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {u : Lp (EuclideanSpace ℝ (Fin n)) 2 P}
    (hu : quadFormIntegral P (fun _ ↦ M) u ≤ 0) : u = 0 := by
  obtain ⟨c, hc, hcoer⟩ := le_quadFormIntegral_const_of_posDef P hM
  exact norm_eq_zero.mp <|
    by nlinarith [sq_nonneg ‖u‖, nonpos_of_mul_nonpos_right ((hcoer u).trans hu) hc]

/-- Quadratic difference identity for `quadFormIntegral P Q` under a.e. symmetry of `Q`. -/
theorem quadFormIntegral_sub {Q : Ω → Matrix (Fin n) (Fin n) ℝ} (hQ : MemLp Q ∞ P)
    (hQ_symm : ∀ᵐ ω ∂P, (Q ω).IsSymm) (u u_bar : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    quadFormIntegral P Q u - quadFormIntegral P Q u_bar =
      quadFormIntegral P Q (u - u_bar) +
        2 * ∫ ω, inner ℝ (euclMul (Q ω) (u_bar ω)) (u ω - u_bar ω) ∂P := by
  have hi := fun a b ↦ integrable_inner_euclMul_lp_of_memLp hQ a b
  have hsub := Lp.coeFn_sub u u_bar
  have hquad : (fun ω ↦ inner ℝ (euclMul (Q ω) ((u - u_bar) ω)) ((u - u_bar) ω)) =ᵐ[P]
      fun ω ↦ inner ℝ (euclMul (Q ω) (u ω - u_bar ω)) (u ω - u_bar ω) :=
    hsub.mono fun _ hω ↦ by simp only [Pi.sub_apply] at hω; dsimp only; rw [hω]
  have hcross : Integrable (fun ω ↦ inner ℝ (euclMul (Q ω) (u_bar ω)) (u ω - u_bar ω)) P :=
    (hi u_bar (u - u_bar)).congr <|
      hsub.mono fun _ hω ↦ by simp only [Pi.sub_apply] at hω; dsimp only; rw [hω]
  rw [quadFormIntegral_def, quadFormIntegral_def, ← integral_sub (hi u u) (hi u_bar u_bar),
    quadFormIntegral_def, integral_congr_ae hquad, ← integral_const_mul,
    ← integral_add ((hi (u - u_bar) (u - u_bar)).congr hquad) (hcross.const_mul 2)]
  exact integral_congr_ae (hQ_symm.mono fun _ hω ↦ inner_euclMul_sub_self hω _ _)

/-- Half-quadratic difference identity `(1 / 2) * Q(u) - (1 / 2) * Q(u_bar)` for symmetric `Q`. -/
theorem half_quadFormIntegral_sub {Q : Ω → Matrix (Fin n) (Fin n) ℝ} (hQ : MemLp Q ∞ P)
    (hQ_symm : ∀ᵐ ω ∂P, (Q ω).IsSymm) (u u_bar : Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
    (1 / 2 : ℝ) * quadFormIntegral P Q u - (1 / 2 : ℝ) * quadFormIntegral P Q u_bar =
      (1 / 2 : ℝ) * quadFormIntegral P Q (u - u_bar) +
        ∫ ω, inner ℝ (euclMul (Q ω) (u_bar ω)) ((u - u_bar) ω) ∂P := by
  have h := congrArg ((1 / 2 : ℝ) * ·) (quadFormIntegral_sub hQ hQ_symm u u_bar)
  rw [integral_congr_ae (f := fun ω ↦ inner ℝ (euclMul (Q ω) (u_bar ω)) (u ω - u_bar ω))
    (g := fun ω ↦ inner ℝ (euclMul (Q ω) (u_bar ω)) ((u - u_bar) ω))
    ((Lp.coeFn_sub u u_bar).mono fun _ hω ↦ by
      simp only [Pi.sub_apply] at hω; dsimp only; rw [← hω])] at h
  linarith [h]

end QuadForm

/-! ### 3. Discrete Stochastic Summation by Parts and Slice-Zero Bridges -/

section SummationByParts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) [IsProbabilityMeasure P]

/-- Discrete stochastic summation-by-parts identity for adapted `x` paired with `y`. -/
theorem adaptedPathL2_summation_by_parts {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (x y : AdaptedPathL2 ℱ P H) (d s : ∀ k : Fin N, SliceL2 ℱ P k.castSucc H)
    (hx : ∀ k : Fin N,
      x k.succ = castSliceL2 ℱ P k.castSucc_le_succ (d k) + mdsDiffusiveStepL2 ℱ P hw k (s k)) :
    inner ℝ (x (Fin.last N)) (y (Fin.last N)) - inner ℝ (x 0) (y 0) =
      ∑ k : Fin N, (inner ℝ (d k) (bsdeCondExp ℱ P y k) + inner ℝ (s k) (bsdeCondCov ℱ P hw y k) -
        inner ℝ (x k.castSucc) (y k.castSucc)) := by
  rw [inner_adaptedPathL2_last_sub_zero x y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hx k, inner_add_left, inner_castSliceL2_left, inner_mdsDiffusiveStepL2_left,
    bsdeCondExp_apply, bsdeCondCov_apply]

/-- Symmetric discrete stochastic summation-by-parts identity with `x` in the right slot. -/
theorem adaptedPathL2_summation_by_parts_right {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) (x y : AdaptedPathL2 ℱ P H)
    (d s : ∀ k : Fin N, SliceL2 ℱ P k.castSucc H)
    (hx : ∀ k : Fin N,
      x k.succ = castSliceL2 ℱ P k.castSucc_le_succ (d k) + mdsDiffusiveStepL2 ℱ P hw k (s k)) :
    inner ℝ (y (Fin.last N)) (x (Fin.last N)) - inner ℝ (y 0) (x 0) =
      ∑ k : Fin N, (inner ℝ (bsdeCondExp ℱ P y k) (d k) + inner ℝ (bsdeCondCov ℱ P hw y k) (s k) -
        inner ℝ (y k.castSucc) (x k.castSucc)) := by
  rw [real_inner_comm (x (Fin.last N)) (y (Fin.last N)), real_inner_comm (x 0) (y 0),
    adaptedPathL2_summation_by_parts ℱ P hw x y d s hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (bsdeCondExp ℱ P y k) (d k),
    real_inner_comm (bsdeCondCov ℱ P hw y k) (s k), real_inner_comm (y k.castSucc) (x k.castSucc)]

/-- Inner product with `constSliceL2 ℱ P 0 c` on the left evaluates via `sliceZeroIso`. -/
theorem inner_sliceZero_left (c : H) (u : SliceL2 ℱ P 0 H) :
    inner ℝ (constSliceL2 ℱ P 0 c) u = inner ℝ c (sliceZeroIso ℱ P u) := by
  rw [← (sliceZeroIso ℱ P).inner_map_map (constSliceL2 ℱ P 0 c) u, ← sliceZeroIso_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Bochner-integral pairing of a deterministic vector `c` with `u : SliceL2 ℱ P 0 H`. -/
theorem integral_inner_constSliceL2_zero_left (c : H) (u : SliceL2 ℱ P 0 H) :
    ∫ ω, inner ℝ c ((u : Lp H 2 P) ω) ∂P = inner ℝ c (sliceZeroIso ℱ P u) := by
  rw [← inner_sliceZero_left ℱ P c u, inner_sliceL2_eq_integral]
  exact integral_congr_ae <| (coeFn_constSliceL2 ℱ P 0 c).mono fun _ hω ↦ by
    dsimp only at hω ⊢; conv_lhs => rw [← hω]

end SummationByParts

end Papers.arxiv_2410_01749
