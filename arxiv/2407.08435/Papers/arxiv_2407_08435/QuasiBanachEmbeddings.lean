module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.TopSpacesInvariance
public import Papers.arxiv_2407_08435.BargmannIsometry
public import PaperLib.Analysis.NormedSpace.QuasiBanach

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Translation and Modulation Invariant Quasi-Banach Embeddings (`arXiv:2407.08435`, Section 3)

Formalization of **Proposition 3.3** (`\label{Prop:TransModInvQBanachSp}`,
`main.tex:1568–1665`), **Remark 3.4**
(`\eqref{Eq:AnalFuncSupEst}`, `main.tex:1669–1676`), and the $\mathcal{H}_\flat'(\mathbf{R}^d)$
branch of **Theorem 3.1** (`\label{Thm:InvHilbertSpaces3}`, `main.tex:1410–1420`, `1680–1698`)
from P. K. Ratnakumar, J. Toft, and J. Vindas, *Non-isometric translation and modulation
invariant Hilbert spaces* (`arXiv:2407.08435v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* Heisenberg cocycle identities `tfShiftPilipovicDual_comp` and `tfShiftPilipovicDual_add_eq` on
  $\mathcal{H}_\flat'(\mathbf{R}^d)$.
* Submultiplicative operator weight `quasiNormOpWeight` (`\eqref{Eq:ModerFunc}`) and direct proof
  of `\eqref{Eq:Submult}` from $v \in L^\infty_{\mathrm{loc}}(\mathbf{R}^{2d})$
  (`quasiNormOpWeight_exp_bound`).
* Bargmann point-evaluation supremum bound (`\eqref{Eq:AnalFuncSupEst}`, Remark 3.4,
  `bargmannTransform_sup_est`).
* **Proposition 3.3**: `transModInvQuasiNormed_embeddings`
  and `transModInvQuasiBanach_embeddings`.
* **Theorem 3.1** (`\label{Thm:InvHilbertSpaces3}`, $\mathcal{H}_\flat'(\mathbf{R}^d)$ branch):
  `nonIsometric_tfShift_hilbert_iso_lpTwo_of_pilipovicDual`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2407_08435

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace SchwartzMap

section HeisenbergCocyclePilipovicDual

private lemma weylMap_eval_eq {d : ℕ} (w : Fin d → ℂ) (F : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    weylMap d w F z =
      Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) +
        ∑ j : Fin d, z j * starRingEnd ℂ (w j)) * F (z - w) :=
  rfl

private lemma tfShiftU_eq {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    tfShiftU x ξ =
      fun j ↦ starRingEnd ℂ ((x j : ℂ) + Complex.I * (ξ j : ℂ)) / Real.sqrt 2 := by
  ext k
  let T₀ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume
      (SchwartzMap.hermitePiSchwartz d 0)
  let u₀ : PilipovicFlatDual d := temperedToPilipovicDualLM d T₀
  have hu₀_eval : ∀ z : Fin d → ℂ, bargmannTransformPilipovicDual d u₀ z = 1 := by
    intro z
    rw [bargmannTransformPilipovicDual_eq_tsum]
    have hsingle : (∑' α : Fin d → ℕ,
        u₀.coeff α * (∏ j : Fin d, (z j) ^ (α j)) / Real.sqrt (multiFactorial α)) =
        u₀.coeff 0 * (∏ j : Fin d, (z j) ^ ((0 : Fin d → ℕ) j)) /
          Real.sqrt (multiFactorial (0 : Fin d → ℕ)) := by
      refine tsum_eq_single 0 fun α hα ↦ ?_
      have hc0 : u₀.coeff α = 0 := by
        dsimp only [u₀, T₀]
        rw [temperedToPilipovicDualLM_coeff]
        change (∫ y : EuclideanSpace ℝ (Fin d),
          SchwartzMap.hermitePiSchwartz d α y • SchwartzMap.hermitePiSchwartz d 0 y) = 0
        simp only [smul_eq_mul]
        have hint : (∫ y : EuclideanSpace ℝ (Fin d),
            SchwartzMap.hermitePiSchwartz d α y * SchwartzMap.hermitePiSchwartz d 0 y) =
            SchwartzMap.hermiteCoeffCLM d α (SchwartzMap.hermitePiSchwartz d 0) := by
          rw [SchwartzMap.hermiteCoeffCLM_apply]
        rw [hint, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz,
          ite_eq_right_iff.2 fun h ↦ absurd h hα]
      simp [hc0]
    have hc0_one : u₀.coeff 0 = 1 := by
      dsimp only [u₀, T₀]
      rw [temperedToPilipovicDualLM_coeff]
      change (∫ y : EuclideanSpace ℝ (Fin d),
        SchwartzMap.hermitePiSchwartz d 0 y • SchwartzMap.hermitePiSchwartz d 0 y) = 1
      simp only [smul_eq_mul]
      have hint : (∫ y : EuclideanSpace ℝ (Fin d),
          SchwartzMap.hermitePiSchwartz d 0 y * SchwartzMap.hermitePiSchwartz d 0 y) =
          SchwartzMap.hermiteCoeffCLM d 0 (SchwartzMap.hermitePiSchwartz d 0) := by
        rw [SchwartzMap.hermiteCoeffCLM_apply]
      rw [hint, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz,
        ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    rw [hsingle, hc0_one]
    simp
  let w₁ : Fin d → ℂ := tfShiftU x ξ
  let w₂ : Fin d → ℂ :=
    fun j ↦ starRingEnd ℂ ((x j : ℂ) + Complex.I * (ξ j : ℂ)) / Real.sqrt 2
  have hweyl_eq : ∀ z : Fin d → ℂ, weylMap d w₁ (fun _ ↦ 1) z = weylMap d w₂ (fun _ ↦ 1) z := by
    intro z
    have h1 := bargmannTransform_tfShiftPilipovicDualCLE d x ξ u₀ z
    have h2 : bargmannTransformPilipovicDual d (tfShiftPilipovicDualCLE d x ξ u₀) z =
        bargmannTransformTempered d (tfShiftTempered x ξ T₀) z := by
      simp only [u₀, tfShiftPilipovicDualCLE_temperedToPilipovicDualLM,
        bargmannTransformTempered_def]
    have h3 := bargmannTransformTempered_tfShiftTempered d x ξ T₀ z
    rw [h2, h3] at h1
    have hu₀_fun : bargmannTransformPilipovicDual d u₀ = fun _ ↦ 1 := funext hu₀_eval
    have hu₀_t : bargmannTransformTempered d T₀ = fun _ ↦ 1 :=
      funext fun ζ ↦ (bargmannTransformTempered_def d T₀ ζ).trans (hu₀_eval ζ)
    rw [hu₀_fun, hu₀_t] at h1
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1.symm
  let c₁ : ℂ := Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ((‖w₁ j‖ ^ 2 : ℝ) : ℂ))
  let c₂ : ℂ := Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ((‖w₂ j‖ ^ 2 : ℝ) : ℂ))
  have hc_eq : c₁ = c₂ := by
    have h0 := hweyl_eq 0
    simpa [c₁, c₂, weylMap_eval_eq] using h0
  let g : (Fin d → ℂ) → ℂ → ℂ := fun w t ↦
    Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
      Complex.exp (t * starRingEnd ℂ (w k))
  have hg_deriv : ∀ w : Fin d → ℂ,
      HasDerivAt (g w)
        (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ((‖w j‖ ^ 2 : ℝ) : ℂ)) *
          starRingEnd ℂ (w k)) 0 := fun w ↦ by
    have hd1 : HasDerivAt (fun t : ℂ ↦ t * starRingEnd ℂ (w k)) (1 * starRingEnd ℂ (w k)) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul_const _
    rw [one_mul] at hd1
    have hd2 := hd1.cexp
    rw [zero_mul, Complex.exp_zero, one_mul] at hd2
    exact hd2.const_mul _
  have hg_fun_eq : g w₁ = g w₂ := by
    ext t
    have ht := hweyl_eq (t • Pi.single k 1)
    have hsum : ∀ w : Fin d → ℂ,
        (∑ j : Fin d, (t • Pi.single k (1 : ℂ)) j * starRingEnd ℂ (w j)) =
          t * starRingEnd ℂ (w k) := fun w ↦ by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    dsimp only [g]
    simpa only [weylMap_eval_eq, hsum, Complex.exp_add, mul_assoc, mul_one] using ht
  have hd_eq : c₁ * starRingEnd ℂ (w₁ k) = c₂ * starRingEnd ℂ (w₂ k) := by
    have hd1 := hg_deriv w₁
    rw [hg_fun_eq] at hd1
    exact hd1.unique (hg_deriv w₂)
  rw [hc_eq] at hd_eq
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (Complex.exp_ne_zero _) hd_eq)

private lemma tfShiftU_add {d : ℕ} (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    tfShiftU (x₁ + x₂) (ξ₁ + ξ₂) = tfShiftU x₁ ξ₁ + tfShiftU x₂ ξ₂ := by
  ext j
  simp only [tfShiftU_eq, PiLp.add_apply, Pi.add_apply, Complex.ofReal_add, map_add, map_mul]
  ring

private lemma norm_sq_tfShiftU_coord {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ((‖tfShiftU x ξ j‖ ^ 2 : ℝ) : ℂ) = (((x j : ℝ) : ℂ) ^ 2 + ((ξ j : ℝ) : ℂ) ^ 2) / 2 := by
  have h1 : ‖tfShiftU x ξ j‖ ^ 2 = ((x j) ^ 2 + (ξ j) ^ 2) / 2 := by
    simp only [tfShiftU_eq, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Complex.sq_norm, Complex.normSq_conj, mul_comm Complex.I, Complex.normSq_add_mul_I]
  rw [h1]
  push_cast
  ring

/-- Heisenberg cocycle law for `tfShiftPilipovicDualCLE` on `PilipovicFlatDual d`. -/
theorem tfShiftPilipovicDual_comp (d : ℕ) (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d))
    (u : PilipovicFlatDual d) :
    tfShiftPilipovicDualCLE d x₁ ξ₁ (tfShiftPilipovicDualCLE d x₂ ξ₂ u) =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫) •
        tfShiftPilipovicDualCLE d (x₁ + x₂) (ξ₁ + ξ₂) u := by
  refine injective_bargmannTransformPilipovicDual d (funext fun z ↦ ?_)
  rw [bargmannTransform_tfShiftPilipovicDualCLE, bargmannTransformPilipovicDual_smul,
    bargmannTransform_tfShiftPilipovicDualCLE]
  have hinner : bargmannTransformPilipovicDual d (tfShiftPilipovicDualCLE d x₂ ξ₂ u) =
      fun ζ ↦ Complex.exp (Complex.I / 2 * (⟪x₂, ξ₂⟫ : ℂ)) *
        weylMap d (tfShiftU x₂ ξ₂) (bargmannTransformPilipovicDual d u) ζ :=
    funext fun ζ ↦ bargmannTransform_tfShiftPilipovicDualCLE d x₂ ξ₂ u ζ
  rw [hinner]
  have hweyl_c : weylMap d (tfShiftU x₁ ξ₁)
      (fun ζ ↦ Complex.exp (Complex.I / 2 * (⟪x₂, ξ₂⟫ : ℂ)) *
        weylMap d (tfShiftU x₂ ξ₂) (bargmannTransformPilipovicDual d u) ζ) z =
      Complex.exp (Complex.I / 2 * (⟪x₂, ξ₂⟫ : ℂ)) *
        weylMap d (tfShiftU x₁ ξ₁)
          (weylMap d (tfShiftU x₂ ξ₂) (bargmannTransformPilipovicDual d u)) z := by
    simp only [weylMap_eval_eq]
    ring
  rw [hweyl_c, weylMap_eval_eq, weylMap_eval_eq, weylMap_eval_eq]
  have hsub : z - tfShiftU x₁ ξ₁ - tfShiftU x₂ ξ₂ = z - tfShiftU (x₁ + x₂) (ξ₁ + ξ₂) := by
    rw [tfShiftU_add]
    abel
  rw [hsub]
  simp only [← mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  have hinner_eq : ∀ a b : EuclideanSpace ℝ (Fin d),
      (⟪a, b⟫ : ℂ) = ∑ j : Fin d, ((a j : ℝ) : ℂ) * (b j : ℝ) := fun a b ↦ by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
    ring
  rw [hinner_eq x₁ ξ₁, hinner_eq x₂ ξ₂, hinner_eq x₁ ξ₂, hinner_eq (x₁ + x₂) (ξ₁ + ξ₂)]
  simp_rw [norm_sq_tfShiftU_coord]
  have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [PiLp.add_apply, Complex.ofReal_add, Pi.sub_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tfShiftU_eq, PiLp.add_apply, Complex.ofReal_add, map_div₀, map_add, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, neg_neg]
  field_simp [hsqrt2_ne]
  ring_nf
  rw [hsqrt2_sq, show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-- Inverted Heisenberg cocycle law on `PilipovicFlatDual d`. -/
theorem tfShiftPilipovicDual_add_eq (d : ℕ) (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d))
    (u : PilipovicFlatDual d) :
    tfShiftPilipovicDualCLE d (x₁ + x₂) (ξ₁ + ξ₂) u =
      Complex.exp (Complex.I * ⟪x₁, ξ₂⟫) •
        tfShiftPilipovicDualCLE d x₁ ξ₁ (tfShiftPilipovicDualCLE d x₂ ξ₂ u) := by
  rw [tfShiftPilipovicDual_comp, smul_smul, ← Complex.exp_add]
  have hz : Complex.I * (⟪x₁, ξ₂⟫ : ℂ) + -Complex.I * (⟪x₁, ξ₂⟫ : ℂ) = 0 := by ring
  rw [hz, Complex.exp_zero, one_smul]

end HeisenbergCocyclePilipovicDual

section QuasiNormOpWeight

variable {d : ℕ}

/-- Operator quasi-norm weight `v₀(x, ξ) = sup_{f ≠ 0} ‖T x ξ f‖ / ‖f‖` (`\eqref{Eq:ModerFunc}`). -/
@[expose] def quasiNormOpWeight {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun f : B ↦ ‖T x ξ f‖ / ‖f‖) '' {f : B | f ≠ 0})

theorem quasiNormOpWeight_def {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    quasiNormOpWeight T x ξ = sSup ((fun f : B ↦ ‖T x ξ f‖ / ‖f‖) '' {f : B | f ≠ 0}) :=
  rfl

theorem quasiNormOpWeight_nonneg {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quasiNormOpWeight T x ξ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨f, _, rfl⟩
  exact div_nonneg (hB.norm_nonneg _) (hB.norm_nonneg _)

private lemma bddAbove_quasiNormOpWeight_set {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun f : B ↦ ‖T x ξ f‖ / ‖f‖) '' {f : B | f ≠ 0}) := by
  refine ⟨C * v x ξ, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_ne (hB.norm_nonneg f) (Ne.symm (mt (hB.norm_eq_zero f).mp hf))
  exact (div_le_iff₀ hf_pos).2 (hbound x ξ f)

theorem norm_tfShift_le_quasiNormOpWeight {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) (f : B) :
    ‖T x ξ f‖ ≤ quasiNormOpWeight T x ξ * ‖f‖ := by
  by_cases hf : f = 0
  · subst hf
    simp [hB.norm_zero]
  · have hf_pos : 0 < ‖f‖ :=
      lt_of_le_of_ne (hB.norm_nonneg f) (Ne.symm (mt (hB.norm_eq_zero f).mp hf))
    have hbdd := bddAbove_quasiNormOpWeight_set hB T hbound x ξ
    exact (div_le_iff₀ hf_pos).1 (le_csSup hbdd ⟨f, hf, rfl⟩)

theorem quasiNormOpWeight_le {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    quasiNormOpWeight T x ξ ≤ C * v x ξ := by
  refine Real.sSup_le (fun _ ⟨f, hf, heq⟩ ↦ ?_) (mul_nonneg hC.le (hv_nonneg x ξ))
  subst heq
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_ne (hB.norm_nonneg f) (Ne.symm (mt (hB.norm_eq_zero f).mp hf))
  exact (div_le_iff₀ hf_pos).2 (hbound x ξ f)

/-- Submultiplicativity `\eqref{Eq:ModerFunc}` of `quasiNormOpWeight`. -/
theorem quasiNormOpWeight_add_le {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖)
    (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    quasiNormOpWeight T (x₁ + x₂) (ξ₁ + ξ₂) ≤
      quasiNormOpWeight T x₁ ξ₁ * quasiNormOpWeight T x₂ ξ₂ := by
  have hw₁ : 0 ≤ quasiNormOpWeight T x₁ ξ₁ := quasiNormOpWeight_nonneg hB T x₁ ξ₁
  have hw₂ : 0 ≤ quasiNormOpWeight T x₂ ξ₂ := quasiNormOpWeight_nonneg hB T x₂ ξ₂
  refine Real.sSup_le (fun _ ⟨f, hf, heq⟩ ↦ ?_) (mul_nonneg hw₁ hw₂)
  subst heq
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_ne (hB.norm_nonneg f) (Ne.symm (mt (hB.norm_eq_zero f).mp hf))
  rw [div_le_iff₀ hf_pos]
  have hT_eq : T (x₁ + x₂) (ξ₁ + ξ₂) f =
      Complex.exp (Complex.I * ⟪x₁, ξ₂⟫) • T x₁ ξ₁ (T x₂ ξ₂ f) := by
    apply hinj
    rw [hcompat, map_smul, hcompat, hcompat, tfShiftPilipovicDual_add_eq]
  have hexp_norm : ‖Complex.exp (Complex.I * (⟪x₁, ξ₂⟫ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, mul_comm, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  rw [hT_eq, hB.norm_smul, hexp_norm, one_mul]
  calc ‖T x₁ ξ₁ (T x₂ ξ₂ f)‖
      ≤ quasiNormOpWeight T x₁ ξ₁ * ‖T x₂ ξ₂ f‖ :=
        norm_tfShift_le_quasiNormOpWeight hB T hbound x₁ ξ₁ (T x₂ ξ₂ f)
    _ ≤ quasiNormOpWeight T x₁ ξ₁ * (quasiNormOpWeight T x₂ ξ₂ * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (norm_tfShift_le_quasiNormOpWeight hB T hbound x₂ ξ₂ f) hw₁
    _ = quasiNormOpWeight T x₁ ξ₁ * quasiNormOpWeight T x₂ ξ₂ * ‖f‖ := (mul_assoc _ _ _).symm

end QuasiNormOpWeight

section SubmultiplicativeExpBound

variable {d : ℕ}

private lemma volume_closedBall_half_pos (d : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) r := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      dist_zero_right, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at ha hb
    exact max_le ha.le hb.le
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 r) :=
    Metric.measure_ball_pos volume 0 hr
  have hprod_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hball_pos.ne' hball_pos.ne'
  exact hprod_pos.trans_le (measure_mono hsub)

/-- Direct proof of the exponential bound `\eqref{Eq:Submult}` for submultiplicative
`quasiNormOpWeight` from `v ∈ L^\infty_{loc}` (`\cite{Gc2}`). -/
theorem quasiNormOpWeight_exp_bound {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hv_loc : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ → MemLp (fun p ↦ v p.1 p.2) ⊤ (volume.restrict K₀))
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖) :
    ∃ (C' r : ℝ), 0 < C' ∧ 0 < r ∧ ∀ (x ξ : EuclideanSpace ℝ (Fin d)),
      quasiNormOpWeight T x ξ ≤ C' * Real.exp (r * (‖x‖ + ‖ξ‖)) := by
  let E₂ := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let K₁ : Set E₂ := Metric.closedBall 0 (1 / 2)
  let K₂ : Set E₂ := Metric.closedBall 0 1
  have hK₂_compact : IsCompact K₂ := ProperSpace.isCompact_closedBall 0 1
  have hv_K₂ : MemLp (fun p : E₂ ↦ v p.1 p.2) ⊤ (volume.restrict K₂) := hv_loc K₂ hK₂_compact
  have hEss_lt : eLpNormEssSup (fun p : E₂ ↦ v p.1 p.2) (volume.restrict K₂) < ⊤ :=
    lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top hv_K₂.eLpNorm_lt_top
  obtain ⟨M₀, hM₀⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hEss_lt
  let M : ℝ := (M₀ : ℝ)
  have hM_nn : 0 ≤ M := M₀.coe_nonneg
  have hM_ae : ∀ᵐ p ∂(volume.restrict K₂), v p.1 p.2 ≤ M := by
    rw [Filter.eventually_iff] at hM₀ ⊢
    filter_upwards [hM₀] with p hp
    exact (le_abs_self _).trans (NNReal.coe_le_coe.2 hp)
  have hM_vol : ∀ᵐ p ∂(volume : Measure E₂), p ∈ K₂ → v p.1 p.2 ≤ M :=
    (ae_restrict_iff' measurableSet_closedBall).mp hM_ae
  have hK₁_pos : 0 < (volume : Measure E₂) K₁ := volume_closedBall_half_pos d
  have hK₁_ne_bot : (ae ((volume : Measure E₂).restrict K₁)).NeBot :=
    ae_neBot.2 (mt Measure.restrict_eq_zero.1 hK₁_pos.ne')
  have hz_ball : ∀ z ∈ K₁, quasiNormOpWeight T z.1 z.2 ≤ (C * M) ^ 2 := fun z hz ↦ by
    have hmp_sub : MeasurePreserving (fun y : E₂ ↦ z - y) volume volume := by
      have h1 : MeasurePreserving (fun y₁ ↦ z.1 - y₁)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
        Measure.measurePreserving_sub_left volume z.1
      have h2 : MeasurePreserving (fun y₂ ↦ z.2 - y₂)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
        Measure.measurePreserving_sub_left volume z.2
      change MeasurePreserving (Prod.map (fun y₁ ↦ z.1 - y₁) (fun y₂ ↦ z.2 - y₂)) volume volume
      rw [Measure.volume_eq_prod]
      exact h1.prod h2
    have hM_sub : ∀ᵐ y ∂(volume : Measure E₂), (z - y) ∈ K₂ → v (z - y).1 (z - y).2 ≤ M :=
      hmp_sub.quasiMeasurePreserving.ae hM_vol
    have hmem_K₁ : ∀ᵐ y ∂((volume : Measure E₂).restrict K₁), y ∈ K₁ :=
      ae_restrict_mem measurableSet_closedBall
    have h1_ae : ∀ᵐ y ∂((volume : Measure E₂).restrict K₁), v y.1 y.2 ≤ M := by
      filter_upwards [ae_restrict_of_ae hM_vol, hmem_K₁] with y hy hy1
      exact hy (Metric.closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1) hy1)
    have h2_ae : ∀ᵐ y ∂((volume : Measure E₂).restrict K₁), v (z - y).1 (z - y).2 ≤ M := by
      filter_upwards [ae_restrict_of_ae hM_sub, hmem_K₁] with y hy hy1
      refine hy ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hz hy1 ⊢
      calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hz hy1
        _ = 1 := by norm_num
    have : (ae ((volume : Measure E₂).restrict K₁)).NeBot := hK₁_ne_bot
    obtain ⟨y, hy1, hy2⟩ := (h1_ae.and h2_ae).exists
    have hsubm := quasiNormOpWeight_add_le hB ι hinj T hcompat hbound
      (z.1 - y.1) (z.2 - y.2) y.1 y.2
    rw [show (z.1 - y.1) + y.1 = z.1 by abel, show (z.2 - y.2) + y.2 = z.2 by abel] at hsubm
    have hb1 : quasiNormOpWeight T (z.1 - y.1) (z.2 - y.2) ≤ C * M :=
      (quasiNormOpWeight_le hB T hC hv_nonneg hbound _ _).trans
        (mul_le_mul_of_nonneg_left hy2 hC.le)
    have hb2 : quasiNormOpWeight T y.1 y.2 ≤ C * M :=
      (quasiNormOpWeight_le hB T hC hv_nonneg hbound _ _).trans
        (mul_le_mul_of_nonneg_left hy1 hC.le)
    calc quasiNormOpWeight T z.1 z.2
        ≤ quasiNormOpWeight T (z.1 - y.1) (z.2 - y.2) * quasiNormOpWeight T y.1 y.2 := hsubm
      _ ≤ (C * M) * (C * M) :=
          mul_le_mul hb1 hb2 (quasiNormOpWeight_nonneg hB T y.1 y.2) (mul_nonneg hC.le hM_nn)
      _ = (C * M) ^ 2 := (sq _).symm
  let B₀ : ℝ := (C * M) ^ 2 + 2
  have hB₀_ge2 : 2 ≤ B₀ := by dsimp only [B₀]; nlinarith [sq_nonneg (C * M)]
  have hB₀_pos : 0 < B₀ := by linarith
  have hlogB₀ : 0 < Real.log B₀ := Real.log_pos (by linarith)
  have hz_pow : ∀ (m : ℕ) (z : E₂), z ∈ K₁ →
      quasiNormOpWeight T ((m + 1) • z.1) ((m + 1) • z.2) ≤ B₀ ^ (m + 1) := by
    intro m z hz
    induction m with
    | zero =>
      simpa only [zero_add, one_smul, pow_one] using
        (hz_ball z hz).trans (by dsimp [B₀]; linarith)
    | succ m ih =>
      have hadd1 : ((m + 1 + 1) • z.1) = (m + 1) • z.1 + z.1 := by
        rw [add_nsmul, one_smul]
      have hadd2 : ((m + 1 + 1) • z.2) = (m + 1) • z.2 + z.2 := by
        rw [add_nsmul, one_smul]
      rw [hadd1, hadd2]
      refine (quasiNormOpWeight_add_le hB ι hinj T hcompat hbound _ _ _ _).trans ?_
      rw [pow_succ]
      exact mul_le_mul ih ((hz_ball z hz).trans (by dsimp [B₀]; linarith))
        (quasiNormOpWeight_nonneg hB T z.1 z.2) (pow_nonneg hB₀_pos.le _)
  refine ⟨Real.exp (2 * Real.log B₀), 2 * Real.log B₀, Real.exp_pos _, mul_pos two_pos hlogB₀,
    fun x ξ ↦ ?_⟩
  let p : E₂ := (x, ξ)
  let m : ℕ := Nat.ceil (2 * ‖p‖)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  let z : E₂ := (n : ℝ)⁻¹ • p
  have hz_mem : z ∈ K₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(n : ℝ)⁻¹ • p‖ ≤ 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn_pos), inv_mul_eq_div,
      div_le_iff₀ hn_pos]
    have hceil : 2 * ‖p‖ ≤ (m : ℝ) := Nat.le_ceil (2 * ‖p‖)
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
    linarith
  have hsmul_eq : (m + 1) • z = p := by
    change n • ((n : ℝ)⁻¹ • p) = p
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hx_eq : (m + 1) • z.1 = x := congrArg Prod.fst hsmul_eq
  have hξ_eq : (m + 1) • z.2 = ξ := congrArg Prod.snd hsmul_eq
  have hpow_le : quasiNormOpWeight T x ξ ≤ B₀ ^ (m + 1) := by
    rw [← hx_eq, ← hξ_eq]
    exact hz_pow m z hz_mem
  have hm_lt : (m : ℝ) < 2 * ‖p‖ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp_le : ‖p‖ ≤ ‖x‖ + ‖ξ‖ := by
    change max ‖x‖ ‖ξ‖ ≤ ‖x‖ + ‖ξ‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg ξ)) (le_add_of_nonneg_left (norm_nonneg x))
  have hn_le : (n : ℝ) ≤ 2 * (‖x‖ + ‖ξ‖) + 2 := by
    dsimp [n]
    push_cast
    linarith
  calc quasiNormOpWeight T x ξ
      ≤ B₀ ^ (m + 1) := hpow_le
    _ = (Real.exp (Real.log B₀)) ^ n := by rw [Real.exp_log hB₀_pos]
    _ = Real.exp ((n : ℝ) * Real.log B₀) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (2 * Real.log B₀ + (2 * Real.log B₀) * (‖x‖ + ‖ξ‖)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [hlogB₀]
    _ = Real.exp (2 * Real.log B₀) * Real.exp ((2 * Real.log B₀) * (‖x‖ + ‖ξ‖)) :=
        Real.exp_add _ _

end SubmultiplicativeExpBound

section BargmannSupEstimate

variable {d : ℕ}

/-- Real spatial shift `x_z = -√2 Re(z)` for evaluating `(𝔙_d u)(z)` via `tfShiftU` at `0`. -/
@[expose] def bargmannShiftX {d : ℕ} (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ -(Real.sqrt 2 * (z j).re)

theorem bargmannShiftX_def (d : ℕ) :
    (bargmannShiftX : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d)) =
      fun z ↦ WithLp.toLp 2 fun j ↦ -(Real.sqrt 2 * (z j).re) :=
  rfl

@[simp]
theorem bargmannShiftX_apply {d : ℕ} (z : Fin d → ℂ) (j : Fin d) :
    bargmannShiftX z j = -(Real.sqrt 2 * (z j).re) :=
  rfl

/-- Real frequency shift `ξ_z = √2 Im(z)` for evaluating `(𝔙_d u)(z)` via `tfShiftU` at `0`. -/
@[expose] def bargmannShiftXi {d : ℕ} (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ Real.sqrt 2 * (z j).im

theorem bargmannShiftXi_def (d : ℕ) :
    (bargmannShiftXi : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d)) =
      fun z ↦ WithLp.toLp 2 fun j ↦ Real.sqrt 2 * (z j).im :=
  rfl

@[simp]
theorem bargmannShiftXi_apply {d : ℕ} (z : Fin d → ℂ) (j : Fin d) :
    bargmannShiftXi z j = Real.sqrt 2 * (z j).im :=
  rfl

theorem tfShiftU_bargmannShift {d : ℕ} (z : Fin d → ℂ) :
    tfShiftU (bargmannShiftX z) (bargmannShiftXi z) = -z := by
  ext j
  simp only [tfShiftU_eq, bargmannShiftX_apply, bargmannShiftXi_apply, Complex.ofReal_neg,
    Complex.ofReal_mul, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Pi.neg_apply]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hz : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
  conv_rhs => rw [hz]
  field_simp [hs2]
  ring

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
    have ha_i : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hih := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    nlinarith

theorem norm_bargmannShift_add_le {d : ℕ} (z : Fin d → ℂ) :
    ‖bargmannShiftX z‖ + ‖bargmannShiftXi z‖ ≤ 2 * ∑ j : Fin d, ‖z j‖ := by
  have hx_sq : ‖bargmannShiftX z‖ ^ 2 = 2 * ∑ j : Fin d, (z j).re ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [bargmannShiftX_apply, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
  have hxi_sq : ‖bargmannShiftXi z‖ ^ 2 = 2 * ∑ j : Fin d, (z j).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [bargmannShiftXi_apply, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
  have hsum_sq : ‖bargmannShiftX z‖ ^ 2 + ‖bargmannShiftXi z‖ ^ 2 =
      2 * ∑ j : Fin d, ‖z j‖ ^ 2 := by
    rw [hx_sq, hxi_sq, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hle_sum : ∑ j : Fin d, ‖z j‖ ^ 2 ≤ (∑ j : Fin d, ‖z j‖) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ norm_nonneg (z j)
  have hsq : (‖bargmannShiftX z‖ + ‖bargmannShiftXi z‖) ^ 2 ≤
      (2 * ∑ j : Fin d, ‖z j‖) ^ 2 := by
    nlinarith [sq_nonneg (‖bargmannShiftX z‖ - ‖bargmannShiftXi z‖)]
  nlinarith [norm_nonneg (bargmannShiftX z), norm_nonneg (bargmannShiftXi z),
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (z j)]

theorem norm_bargmannTransform_eq_exp_mul_zero {d : ℕ} {B : Type*}
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    (ι : B →L[ℂ] PilipovicFlatDual d)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    (f : B) (z : Fin d → ℂ) :
    ‖bargmannTransformPilipovicDual d (ι f) z‖ =
      Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
        ‖bargmannTransformPilipovicDual d
          (ι (T (bargmannShiftX z) (bargmannShiftXi z) f)) 0‖ := by
  rw [hcompat, bargmannTransform_tfShiftPilipovicDualCLE, norm_mul]
  have hexp_c : ‖Complex.exp (Complex.I / 2 *
      (⟪bargmannShiftX z, bargmannShiftXi z⟫ : ℂ))‖ = 1 := by
    rw [show Complex.I / 2 * (⟪bargmannShiftX z, bargmannShiftXi z⟫ : ℂ) =
      Complex.I * ((⟪bargmannShiftX z, bargmannShiftXi z⟫ / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_exp, mul_comm, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  rw [hexp_c, one_mul, tfShiftU_bargmannShift, weylMap_eval_eq]
  simp only [Pi.zero_apply, Pi.neg_apply, norm_neg, zero_mul, Finset.sum_const_zero, add_zero,
    zero_sub, neg_neg, norm_mul, Complex.norm_exp]
  have hre : (-(1 / 2 : ℂ) * ∑ j : Fin d, ((‖z j‖ ^ 2 : ℝ) : ℂ)).re =
      -(1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, neg_mul, Real.exp_neg, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- **Remark 3.4** (`\eqref{Eq:AnalFuncSupEst}`, `main.tex:1669–1676`):
pointwise Bargmann growth estimate controlled by `quasiNormOpWeight`. -/
theorem bargmannTransform_sup_est {B : Type*} [AddCommGroup B] [Module ℂ B] [Norm B]
    [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖) :
    ∃ C_ev > 0, ∀ (f : B) (z : Fin d → ℂ),
      ‖bargmannTransformPilipovicDual d (ι f) z‖ ≤
        C_ev * quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ := by
  let ev₀ : PilipovicFlatDual d →L[ℂ] ℂ :=
    pilipovicDualPairingCLMLeft d (bargmannKernelPilipovicFlat d 0)
  obtain ⟨C_ev, hC_ev, hC_ev_op⟩ :=
    hB.exists_pos_hasQuasiOpBound (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℂ ℂ) (ev₀.comp ι)
  obtain ⟨-, hC_ev_bound⟩ := (NormedSpace.hasQuasiOpBound_iff (ev₀.comp ι) C_ev).1 hC_ev_op
  refine ⟨C_ev, hC_ev, fun f z ↦ ?_⟩
  rw [norm_bargmannTransform_eq_exp_mul_zero ι T hcompat f z]
  have hev : ‖bargmannTransformPilipovicDual d
      (ι (T (bargmannShiftX z) (bargmannShiftXi z) f)) 0‖ ≤
      C_ev * ‖T (bargmannShiftX z) (bargmannShiftXi z) f‖ :=
    hC_ev_bound (T (bargmannShiftX z) (bargmannShiftXi z) f)
  have hT : ‖T (bargmannShiftX z) (bargmannShiftXi z) f‖ ≤
      quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) * ‖f‖ :=
    norm_tfShift_le_quasiNormOpWeight hB T hbound (bargmannShiftX z) (bargmannShiftXi z) f
  calc Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
        ‖bargmannTransformPilipovicDual d
          (ι (T (bargmannShiftX z) (bargmannShiftXi z) f)) 0‖
      ≤ Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
          (C_ev * (quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (hev.trans (mul_le_mul_of_nonneg_left hT hC_ev.le))
          (Real.exp_nonneg _)
    _ = C_ev * quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ := by ring

end BargmannSupEstimate

section Proposition33AndTheorem31

variable {d : ℕ}

private lemma continuous_linear_of_quasiNorm_bound {B Y : Type*} [AddCommGroup B] [Module ℂ B]
    [Norm B] [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : B →ₗ[ℂ] Y) {M : ℝ} (hM : 0 < M)
    (hL : ∀ f : B, ‖L f‖ ≤ M * ‖f‖) : Continuous L := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, (hB.nhds_hasBasis f₀).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨ε / M, div_pos hε hM, fun f hf ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  calc ‖L (f - f₀)‖ ≤ M * ‖f - f₀‖ := hL (f - f₀)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hf hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma sqrt_coord_succ_le_sqrt_multiAbs_succ {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (multiAbs α) + 1 := by
  have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt ((multiAbs α : ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    rw [multiAbs_def, Nat.cast_sum]
    linarith [Finset.single_le_sum (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i))
      (Finset.mem_univ j)]
  have h2 : Real.sqrt ((multiAbs α : ℝ) + 1) ≤ Real.sqrt (multiAbs α) + 1 := by
    suffices hsq : (Real.sqrt ((multiAbs α : ℝ) + 1)) ^ 2 ≤
        (Real.sqrt (multiAbs α) + 1) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((multiAbs α : ℝ) + 1), Real.sqrt_nonneg (multiAbs α)]
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [Real.sqrt_nonneg (multiAbs α)]
  exact h1.trans h2

private lemma prod_sqrt_succ_exp_le {d : ℕ} (Cd : ℝ)
    (hCd : ∀ n : ℕ, (1 + (n : ℝ)) ^ d ≤ Cd * Real.exp (1 * Real.sqrt (n : ℝ)))
    (α : Fin d → ℕ) :
    (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) ≤ Cd * Real.exp (Real.sqrt (multiAbs α)) := by
  calc ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)
      ≤ ∏ _j : Fin d, (1 + Real.sqrt (multiAbs α)) :=
        prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ by
          linarith [sqrt_coord_succ_le_sqrt_multiAbs_succ α j]
    _ = (1 + Real.sqrt (multiAbs α)) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (1 + (multiAbs α : ℝ)) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have hsk : Real.sqrt (multiAbs α) ≤ (multiAbs α : ℝ) := by
          rcases Nat.eq_zero_or_pos (multiAbs α) with h0 | hk1
          · simp [h0]
          · have hk1' : (1 : ℝ) ≤ multiAbs α := Nat.one_le_cast.2 hk1
            calc Real.sqrt (multiAbs α) ≤ Real.sqrt ((multiAbs α : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = (multiAbs α : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
        linarith
    _ ≤ Cd * Real.exp (1 * Real.sqrt (multiAbs α)) := hCd (multiAbs α)
    _ = Cd * Real.exp (Real.sqrt (multiAbs α)) := by rw [one_mul]

private lemma bargmann_exp_growth_to_sigmaOneDual_coeff {d : ℕ} {r : ℝ} (hr : 0 < r) :
    let r₀ : ℝ := r * d + 1
    ∃ K₂ > 0, ∀ (w : PilipovicFlatDual d) (A : ℝ), 0 ≤ A →
      (∀ z : Fin d → ℂ, ‖bargmannTransformPilipovicDual d w z‖ ≤
        A * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r * ∑ j : Fin d, ‖z j‖)) →
      ∀ α : Fin d → ℕ, ‖w.coeff α‖ * Real.exp (-r₀ * Real.sqrt (multiAbs α)) ≤ K₂ * A := by
  let r₀ : ℝ := r * d + 1
  obtain ⟨Cd, hCd_pos, hCd⟩ := exists_one_add_pow_le_exp_sqrt d 1 zero_lt_one
  let K₂ : ℝ := Real.exp ((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) * Cd
  refine ⟨K₂, by positivity, fun w A hA hw α ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have hw_coeff : w.coeff α =
      polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d w) α *
        Real.sqrt (multiFactorial α) := by
    have h1 := polydiscTaylorCoeff_bargmannTransformPilipovicDual d w zero_lt_one α
    exact (div_eq_iff (Complex.ofReal_ne_zero.2 hsqrt_pos.ne')).1 h1.symm
  rw [hw_coeff]
  have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) →
      ‖bargmannTransformPilipovicDual d w ζ‖ ≤
        A * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) := by
    intro ζ hζ
    have hsq_sum : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (multiAbs α : ℝ) + (d : ℝ) := by
      have hd_sum : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
      rw [multiAbs_def, Nat.cast_sum, hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ j) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hlin_sum : ∑ j : Fin d, ‖ζ j‖ ≤ (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
      calc ∑ j : Fin d, ‖ζ j‖
          ≤ ∑ _j : Fin d, (Real.sqrt (multiAbs α) + 1) :=
            Finset.sum_le_sum fun j _ ↦
              (hζ j).trans (sqrt_coord_succ_le_sqrt_multiAbs_succ α j)
        _ = (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hre_le : (1 / 2 : ℝ) * ∑ j : Fin d, ‖ζ j‖ ^ 2 + r * ∑ j : Fin d, ‖ζ j‖ ≤
        (1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1) := by
      have hr1 := mul_le_mul_of_nonneg_left hlin_sum hr.le
      linarith
    exact (hw ζ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre_le) hA)
  have hcb := cauchy_radius_sqrt_coeff_bound
    (differentiable_bargmannTransformPilipovicDual d w) α (by positivity) hFM
  have hprod_sqrt := prod_sqrt_succ_exp_le Cd hCd α
  have hK₂_cancel : K₂ * Real.exp (-((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ))) = Cd := by
    dsimp only [K₂]
    rw [mul_comm _ Cd, mul_assoc, ← Real.exp_add]
    have h0 : (1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ) + -((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) = 0 := by
      ring
    rw [h0, Real.exp_zero, mul_one]
  calc ‖polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d w) α *
          Real.sqrt (multiFactorial α)‖ *
        Real.exp (-r₀ * Real.sqrt (multiAbs α))
      ≤ (A * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
          r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
          (Cd * Real.exp (Real.sqrt (multiAbs α)))) *
          Real.exp (-r₀ * Real.sqrt (multiAbs α)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact hcb.trans (mul_le_mul_of_nonneg_left hprod_sqrt (by positivity))
    _ = (K₂ * Real.exp (-((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)))) * A *
          (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
            r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
            Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
            Real.exp (Real.sqrt (multiAbs α)) *
            Real.exp (-r₀ * Real.sqrt (multiAbs α))) := by
        rw [hK₂_cancel]; ring
    _ = K₂ * A *
          (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
            r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) *
            Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
            Real.exp (Real.sqrt (multiAbs α)) *
            Real.exp (-r₀ * Real.sqrt (multiAbs α)) *
            Real.exp (-((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)))) := by
        ring
    _ = K₂ * A := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        have hzero : ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ)) +
            r * (d : ℝ) * (Real.sqrt (multiAbs α) + 1)) +
            -(1 / 2 : ℝ) * (multiAbs α : ℝ) + Real.sqrt (multiAbs α) +
            -r₀ * Real.sqrt (multiAbs α) + -((1 / 2 : ℝ) * (d : ℝ) + r * (d : ℝ)) = 0 := by
          dsimp only [r₀]; ring
        rw [hzero, Real.exp_zero, mul_one]

private lemma bargmann_poly_growth_to_tempered_coeff {d : ℕ} (k : ℕ) :
    ∃ K₂ > 0, ∀ (w : PilipovicFlatDual d) (A : ℝ), 0 ≤ A →
      (∀ z : Fin d → ℂ, ‖bargmannTransformPilipovicDual d w z‖ ≤
        A * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
          (1 + ∑ j : Fin d, ‖z j‖) ^ k) →
      ∀ α : Fin d → ℕ, ‖w.coeff α‖ ≤ K₂ * A * (1 + (multiAbs α : ℝ)) ^ (k + d) := by
  let K₂ : ℝ := Real.exp ((1 / 2 : ℝ) * (d : ℝ)) * ((d : ℝ) + 1) ^ k
  refine ⟨K₂, by positivity, fun w A hA hw α ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (multiFactorial α) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (multiFactorial_pos α))
  have hw_coeff : w.coeff α =
      polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d w) α *
        Real.sqrt (multiFactorial α) := by
    have h1 := polydiscTaylorCoeff_bargmannTransformPilipovicDual d w zero_lt_one α
    exact (div_eq_iff (Complex.ofReal_ne_zero.2 hsqrt_pos.ne')).1 h1.symm
  rw [hw_coeff]
  have hFM : ∀ ζ : Fin d → ℂ, (∀ j, ‖ζ j‖ ≤ Real.sqrt ((α j : ℝ) + 1)) →
      ‖bargmannTransformPilipovicDual d w ζ‖ ≤
        A * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
          (((d : ℝ) + 1) * (1 + (multiAbs α : ℝ))) ^ k := by
    intro ζ hζ
    have hsq_sum : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ (multiAbs α : ℝ) + (d : ℝ) := by
      have hd_sum : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
      rw [multiAbs_def, Nat.cast_sum, hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ j) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hlin_sum : 1 + ∑ j : Fin d, ‖ζ j‖ ≤ ((d : ℝ) + 1) * (1 + (multiAbs α : ℝ)) := by
      have hsum_le : ∑ j : Fin d, ‖ζ j‖ ≤ (d : ℝ) * (1 + (multiAbs α : ℝ)) := by
        calc ∑ j : Fin d, ‖ζ j‖
            ≤ ∑ _j : Fin d, (1 + (multiAbs α : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ (α j : ℝ) + 1 := by
                have ha1 : (1 : ℝ) ≤ (α j : ℝ) + 1 := by
                  linarith [Nat.cast_nonneg (α := ℝ) (α j)]
                calc Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (((α j : ℝ) + 1) ^ 2) :=
                      Real.sqrt_le_sqrt (by nlinarith)
                  _ = (α j : ℝ) + 1 := Real.sqrt_sq (by positivity)
              have h2 : (α j : ℝ) + 1 ≤ 1 + (multiAbs α : ℝ) := by
                rw [multiAbs_def, Nat.cast_sum]
                linarith [Finset.single_le_sum
                  (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i)) (Finset.mem_univ j)]
              exact (hζ j).trans (h1.trans h2)
          _ = (d : ℝ) * (1 + (multiAbs α : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) (multiAbs α)]
    exact (hw ζ).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA)
      (pow_le_pow_left₀ (by positivity) hlin_sum k) (by positivity) (by positivity))
  have hcb := cauchy_radius_sqrt_coeff_bound
    (differentiable_bargmannTransformPilipovicDual d w) α (by positivity) hFM
  have hprod_sqrt : (∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)) ≤
      (1 + (multiAbs α : ℝ)) ^ d := by
    calc ∏ j : Fin d, Real.sqrt ((α j : ℝ) + 1)
        ≤ ∏ _j : Fin d, (1 + (multiAbs α : ℝ)) := by
          refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ ?_
          have h1 : Real.sqrt ((α j : ℝ) + 1) ≤ (α j : ℝ) + 1 := by
            have ha1 : (1 : ℝ) ≤ (α j : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) (α j)]
            calc Real.sqrt ((α j : ℝ) + 1) ≤ Real.sqrt (((α j : ℝ) + 1) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = (α j : ℝ) + 1 := Real.sqrt_sq (by positivity)
          have h2 : (α j : ℝ) + 1 ≤ 1 + (multiAbs α : ℝ) := by
            rw [multiAbs_def, Nat.cast_sum]
            linarith [Finset.single_le_sum
              (fun i _ ↦ (Nat.cast_nonneg (α i) : (0 : ℝ) ≤ α i)) (Finset.mem_univ j)]
          exact h1.trans h2
      _ = (1 + (multiAbs α : ℝ)) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp_cancel : Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
      Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) = Real.exp ((1 / 2 : ℝ) * (d : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖polydiscTaylorCoeff d 1 (bargmannTransformPilipovicDual d w) α *
          Real.sqrt (multiFactorial α)‖
      ≤ (A * Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
          (((d : ℝ) + 1) * (1 + (multiAbs α : ℝ))) ^ k) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ)) *
          (1 + (multiAbs α : ℝ)) ^ d :=
        hcb.trans (mul_le_mul_of_nonneg_left hprod_sqrt (by positivity))
    _ = A * (Real.exp ((1 / 2 : ℝ) * ((multiAbs α : ℝ) + (d : ℝ))) *
          Real.exp (-(1 / 2 : ℝ) * (multiAbs α : ℝ))) *
          ((d : ℝ) + 1) ^ k *
          ((1 + (multiAbs α : ℝ)) ^ k * (1 + (multiAbs α : ℝ)) ^ d) := by
        rw [mul_pow]; ring
    _ = K₂ * A * (1 + (multiAbs α : ℝ)) ^ (k + d) := by
        rw [hexp_cancel, ← pow_add]; dsimp only [K₂]; ring

private lemma sigmaOneDual_embedding_of_quasiNormed {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Norm B] [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hv_loc : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ → MemLp (fun p ↦ v p.1 p.2) ⊤ (volume.restrict K₀))
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖) :
    ∃ ι₁ : B →L[ℂ] GelfandShilovSigmaOneDual d,
      Function.Injective ι₁ ∧ ∀ f : B, sigmaOneDualToPilipovicDual d (ι₁ f) = ι f := by
  obtain ⟨C', r, hC', hr, hw_exp⟩ :=
    quasiNormOpWeight_exp_bound hB ι hinj T hcompat hC hv_nonneg hv_loc hbound
  obtain ⟨C_ev, hC_ev, hsup⟩ := bargmannTransform_sup_est hB ι T hcompat hbound
  let r_barg : ℝ := 2 * r
  have hr_barg : 0 < r_barg := by positivity
  obtain ⟨K₂, hK₂, hcoeff⟩ := bargmann_exp_growth_to_sigmaOneDual_coeff (d := d) hr_barg
  let r₀ : {t : ℝ // 0 < t} := ⟨r_barg * d + 1, by positivity⟩
  let M₀ : ℝ := K₂ * (C_ev * C')
  have hM₀ : 0 < M₀ := by positivity
  have hbound_coeff : ∀ (f : B) (α : Fin d → ℕ),
      ‖(ι f).coeff α‖ * Real.exp (-r₀.1 * Real.sqrt (multiAbs α)) ≤ M₀ * ‖f‖ := by
    intro f α
    have hAf : 0 ≤ C_ev * C' * ‖f‖ := mul_nonneg (by positivity) (hB.norm_nonneg f)
    have hF_f : ∀ z : Fin d → ℂ, ‖bargmannTransformPilipovicDual d (ι f) z‖ ≤
        (C_ev * C' * ‖f‖) *
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r_barg * ∑ j : Fin d, ‖z j‖) := by
      intro z
      have hw_z : quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) ≤
          C' * Real.exp (r_barg * ∑ j : Fin d, ‖z j‖) := by
        refine (hw_exp (bargmannShiftX z) (bargmannShiftXi z)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'.le
        have hshift := norm_bargmannShift_add_le z
        have hr_le : r * (‖bargmannShiftX z‖ + ‖bargmannShiftXi z‖) ≤
            r * (2 * ∑ j : Fin d, ‖z j‖) := mul_le_mul_of_nonneg_left hshift hr.le
        dsimp only [r_barg]
        linarith
      calc ‖bargmannTransformPilipovicDual d (ι f) z‖
          ≤ C_ev * quasiNormOpWeight T (bargmannShiftX z) (bargmannShiftXi z) *
              Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ := hsup f z
        _ ≤ C_ev * (C' * Real.exp (r_barg * ∑ j : Fin d, ‖z j‖)) *
              Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_z hC_ev.le) (Real.exp_nonneg _))
              (hB.norm_nonneg f)
        _ = (C_ev * C' * ‖f‖) *
              Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2 + r_barg * ∑ j : Fin d, ‖z j‖) := by
            rw [Real.exp_add]; ring
    calc ‖(ι f).coeff α‖ * Real.exp (-r₀.1 * Real.sqrt (multiAbs α))
        ≤ K₂ * (C_ev * C' * ‖f‖) := hcoeff (ι f) (C_ev * C' * ‖f‖) hAf hF_f α
      _ = M₀ * ‖f‖ := by dsimp only [M₀]; ring
  have hmem : ∀ f : B, BddAbove (Set.range fun α : Fin d → ℕ ↦
      ‖(ι f).coeff α‖ * Real.exp (-r₀.1 * Real.sqrt (multiAbs α))) := fun f ↦
    ⟨M₀ * ‖f‖, by rintro _ ⟨α, rfl⟩; exact hbound_coeff f α⟩
  let toStep : B →ₗ[ℂ] GelfandShilovSigmaOneDualStep d r₀ :=
    { toFun := fun f ↦
        ⟨{ coeff := fun α ↦ (ι f).coeff α, bdd' := ⟨r₀.1, r₀.2, hmem f⟩ }, hmem f⟩
      map_add' := fun f g ↦ Subtype.ext (GelfandShilovSigmaOneDual.ext (funext fun α ↦ by
        change (ι (f + g)).coeff α = (ι f).coeff α + (ι g).coeff α
        rw [map_add, pilipovicFlatDual_add_coeff]))
      map_smul' := fun c f ↦ Subtype.ext (GelfandShilovSigmaOneDual.ext (funext fun α ↦ by
        change (ι (c • f)).coeff α = c * (ι f).coeff α
        rw [map_smul, pilipovicFlatDual_smul_coeff])) }
  have hcont_step : Continuous toStep :=
    continuous_linear_of_quasiNorm_bound hB toStep hM₀ fun f ↦
      ciSup_le fun α ↦ hbound_coeff f α
  let ι₁ : B →L[ℂ] GelfandShilovSigmaOneDual d :=
    { toLinearMap := (sigmaOneDualStepIncl d r₀).comp toStep
      cont := (continuous_inductiveLimit_step (sigmaOneDualStepIncl d) rfl r₀).comp hcont_step }
  have hcompat₁ : ∀ f : B, sigmaOneDualToPilipovicDual d (ι₁ f) = ι f := fun f ↦ by
    ext α
    rfl
  have hinj₁ : Function.Injective ι₁ := fun f g hfg ↦
    hinj ((hcompat₁ f).symm.trans ((congrArg (sigmaOneDualToPilipovicDual d) hfg).trans
      (hcompat₁ g)))
  exact ⟨ι₁, hinj₁, hcompat₁⟩

private lemma tempered_embedding_of_quasiNormed {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Norm B] [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖)
    {C₀ N : ℝ} (hC₀ : 0 < C₀)
    (hv_poly : ∀ x ξ, v x ξ ≤ C₀ * (1 + ‖x‖ + ‖ξ‖) ^ N) :
    ∃ ι₂ : B →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      Function.Injective ι₂ ∧ ∀ f : B, temperedToPilipovicDualLM d (ι₂ f) = ι f := by
  obtain ⟨C_ev, hC_ev, hsup⟩ := bargmannTransform_sup_est hB ι T hcompat hbound
  let k_N : ℕ := Nat.ceil N
  have hN_le_kN : N ≤ (k_N : ℝ) := Nat.le_ceil N
  obtain ⟨K₂, hK₂, hcoeff⟩ := bargmann_poly_growth_to_tempered_coeff (d := d) k_N
  let A_const : ℝ := C_ev * C * C₀ * (2 : ℝ) ^ k_N
  have hA_const : 0 < A_const := by positivity
  let M₁ : ℝ := K₂ * A_const
  have hM₁ : 0 < M₁ := by positivity
  have hbound_coeff : ∀ (f : B) (α : Fin d → ℕ),
      ‖(ι f).coeff α‖ ≤ M₁ * ‖f‖ * (1 + (multiAbs α : ℝ)) ^ (k_N + d) := by
    intro f α
    have hAf : 0 ≤ A_const * ‖f‖ := mul_nonneg hA_const.le (hB.norm_nonneg f)
    have hF_f : ∀ z : Fin d → ℂ, ‖bargmannTransformPilipovicDual d (ι f) z‖ ≤
        (A_const * ‖f‖) * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
          (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := by
      intro z
      let x_z := bargmannShiftX z
      let ξ_z := bargmannShiftXi z
      have h1sum_ge1 : (1 : ℝ) ≤ 1 + ∑ j : Fin d, ‖z j‖ := by
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (z j)]
      have hbase_le : 1 + ‖x_z‖ + ‖ξ_z‖ ≤ 2 * (1 + ∑ j : Fin d, ‖z j‖) := by
        linarith [norm_bargmannShift_add_le z]
      have hpow_N : (1 + ‖x_z‖ + ‖ξ_z‖) ^ N ≤ (2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := by
        calc (1 + ‖x_z‖ + ‖ξ_z‖) ^ N
            ≤ (1 + ‖x_z‖ + ‖ξ_z‖) ^ (k_N : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x_z, norm_nonneg ξ_z])
                hN_le_kN
          _ = (1 + ‖x_z‖ + ‖ξ_z‖) ^ k_N := Real.rpow_natCast _ k_N
          _ ≤ (2 * (1 + ∑ j : Fin d, ‖z j‖)) ^ k_N :=
              pow_le_pow_left₀ (by positivity) hbase_le k_N
          _ = (2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := mul_pow _ _ _
      have hw_z : quasiNormOpWeight T x_z ξ_z ≤
          C * C₀ * (2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := by
        calc quasiNormOpWeight T x_z ξ_z
            ≤ C * v x_z ξ_z := quasiNormOpWeight_le hB T hC hv_nonneg hbound x_z ξ_z
          _ ≤ C * (C₀ * (1 + ‖x_z‖ + ‖ξ_z‖) ^ N) :=
              mul_le_mul_of_nonneg_left (hv_poly x_z ξ_z) hC.le
          _ ≤ C * (C₀ * ((2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N)) := by
              gcongr
          _ = C * C₀ * (2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := by ring
      calc ‖bargmannTransformPilipovicDual d (ι f) z‖
          ≤ C_ev * quasiNormOpWeight T x_z ξ_z *
              Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ := hsup f z
        _ ≤ C_ev * (C * C₀ * (2 : ℝ) ^ k_N * (1 + ∑ j : Fin d, ‖z j‖) ^ k_N) *
              Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) * ‖f‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_z hC_ev.le) (Real.exp_nonneg _))
              (hB.norm_nonneg f)
        _ = (A_const * ‖f‖) * Real.exp ((1 / 2 : ℝ) * ∑ j : Fin d, ‖z j‖ ^ 2) *
              (1 + ∑ j : Fin d, ‖z j‖) ^ k_N := by
            dsimp only [A_const]; ring
    calc ‖(ι f).coeff α‖
        ≤ K₂ * (A_const * ‖f‖) * (1 + (multiAbs α : ℝ)) ^ (k_N + d) :=
          hcoeff (ι f) (A_const * ‖f‖) hAf hF_f α
      _ = M₁ * ‖f‖ * (1 + (multiAbs α : ℝ)) ^ (k_N + d) := by dsimp only [M₁]; ring
  obtain ⟨sₛ, Cₛ, hCₛ, hsem⟩ :=
    SchwartzMap.exists_pow_mul_norm_hermiteCoeffCLM_le d (k_N + d + 2 * d)
  let S₀ : ℝ := ∑' α : Fin d → ℕ, ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
  let sem_s : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → ℝ :=
    fun φ ↦ (sₛ.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)) φ
  have hterm_bound : ∀ (f : B) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d → ℕ),
      ‖(ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖ ≤
        (M₁ * ‖f‖ * Cₛ * sem_s φ) * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
    intro f φ α
    rw [norm_mul]
    have h1add_pos : (0 : ℝ) < 1 + (multiAbs α : ℝ) := by positivity
    have hc_phi : ‖SchwartzMap.hermiteCoeffCLM d α φ‖ ≤
        Cₛ * sem_s φ / (1 + (multiAbs α : ℝ)) ^ (k_N + d + 2 * d) := by
      rw [le_div_iff₀ (pow_pos h1add_pos _), mul_comm]
      simpa [sem_s, multiAbs_def] using hsem φ α
    calc ‖(ι f).coeff α‖ * ‖SchwartzMap.hermiteCoeffCLM d α φ‖
        ≤ (M₁ * ‖f‖ * (1 + (multiAbs α : ℝ)) ^ (k_N + d)) *
            (Cₛ * sem_s φ / (1 + (multiAbs α : ℝ)) ^ (k_N + d + 2 * d)) :=
          mul_le_mul (hbound_coeff f α) hc_phi (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM₁.le (hB.norm_nonneg f)) (by positivity))
      _ = (M₁ * ‖f‖ * Cₛ * sem_s φ) * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ := by
          have hpow_sp : (1 + (multiAbs α : ℝ)) ^ (k_N + d + 2 * d) =
              (1 + (multiAbs α : ℝ)) ^ (k_N + d) * (1 + (multiAbs α : ℝ)) ^ (2 * d) := by ring
          rw [hpow_sp]; field_simp [h1add_pos.ne']
  have hsum_term : ∀ (f : B) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      Summable fun α : Fin d → ℕ ↦ (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ := by
    intro f φ
    refine ((summable_inv_one_add_multiAbs_pow_two_mul d).mul_left
      (M₁ * ‖f‖ * Cₛ * sem_s φ)).of_norm_bounded fun α ↦ ?_
    exact hterm_bound f φ α
  let T_lm : B → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] ℂ := fun f ↦
    { toFun := fun φ ↦ ∑' α : Fin d → ℕ, (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [map_add, mul_add]
        exact ((hsum_term f φ₁).hasSum.add (hsum_term f φ₂).hasSum).tsum_eq
      map_smul' := fun c φ ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        have hmul : ∀ α : Fin d → ℕ,
            (ι f).coeff α * (c * SchwartzMap.hermiteCoeffCLM d α φ) =
              c * ((ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ) := fun _ ↦ by ring
        simp_rw [hmul]
        exact ((hsum_term f φ).hasSum.mul_left c).tsum_eq }
  have hT_eval_bound : ∀ (f : B) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      ‖T_lm f φ‖ ≤ (M₁ * Cₛ * S₀ * sem_s φ) * ‖f‖ := fun f φ ↦ by
    calc ‖∑' α : Fin d → ℕ, (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖
        ≤ ∑' α : Fin d → ℕ, ‖(ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ‖ :=
          norm_tsum_le_tsum_norm (hsum_term f φ).norm
      _ ≤ ∑' α : Fin d → ℕ,
            (M₁ * ‖f‖ * Cₛ * sem_s φ) * ((1 + (multiAbs α : ℝ)) ^ (2 * d))⁻¹ :=
          (hsum_term f φ).norm.tsum_le_tsum (hterm_bound f φ)
            ((summable_inv_one_add_multiAbs_pow_two_mul d).mul_left _)
      _ = (M₁ * ‖f‖ * Cₛ * sem_s φ) * S₀ := tsum_mul_left
      _ = (M₁ * Cₛ * S₀ * sem_s φ) * ‖f‖ := by ring
  have hcont_T : ∀ f : B, Continuous (T_lm f) := fun f ↦ by
    refine WithSeminorms.continuous_of_isBounded
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
      (norm_withSeminorms ℂ ℂ) (T_lm f) (Seminorm.IsBounded.of_real fun _ ↦ ?_)
    refine ⟨sₛ, M₁ * ‖f‖ * Cₛ * S₀, fun φ ↦ ?_⟩
    simp only [coe_normSeminorm]
    exact (hT_eval_bound f φ).trans_eq (by ring)
  let ι₂_fun : B → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := fun f ↦
    UniformConvergenceCLM.ofFun (RingHom.id ℂ) ℂ
      {s : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | Finite s} ⟨T_lm f, hcont_T f⟩
  have hι₂_add : ∀ f g : B, ι₂_fun (f + g) = ι₂_fun f + ι₂_fun g := fun f g ↦ by
    ext φ
    change (∑' α : Fin d → ℕ, (ι (f + g)).coeff α * SchwartzMap.hermiteCoeffCLM d α φ) =
      (∑' α : Fin d → ℕ, (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ) +
        (∑' α : Fin d → ℕ, (ι g).coeff α * SchwartzMap.hermiteCoeffCLM d α φ)
    have hcoeff_add : ∀ α : Fin d → ℕ,
        (ι (f + g)).coeff α * SchwartzMap.hermiteCoeffCLM d α φ =
          (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ +
            (ι g).coeff α * SchwartzMap.hermiteCoeffCLM d α φ := fun α ↦ by
      simp [map_add, pilipovicFlatDual_add_coeff, add_mul]
    simp_rw [hcoeff_add]
    exact ((hsum_term f φ).hasSum.add (hsum_term g φ).hasSum).tsum_eq
  have hι₂_smul : ∀ (c : ℂ) (f : B), ι₂_fun (c • f) = c • ι₂_fun f := fun c f ↦ by
    ext φ
    change (∑' α : Fin d → ℕ, (ι (c • f)).coeff α * SchwartzMap.hermiteCoeffCLM d α φ) =
      c * (∑' α : Fin d → ℕ, (ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ)
    have hcoeff_smul : ∀ α : Fin d → ℕ,
        (ι (c • f)).coeff α * SchwartzMap.hermiteCoeffCLM d α φ =
          c * ((ι f).coeff α * SchwartzMap.hermiteCoeffCLM d α φ) := fun α ↦ by
      simp [map_smul, pilipovicFlatDual_smul_coeff, mul_assoc]
    simp_rw [hcoeff_smul]
    exact ((hsum_term f φ).hasSum.mul_left c).tsum_eq
  have hcont_ι₂ : Continuous ι₂_fun := by
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ ?_
    let ev_φ : B →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ ι₂_fun f φ
        map_add' := fun f g ↦ by rw [hι₂_add, add_apply]
        map_smul' := fun c f ↦ by rw [hι₂_smul, smul_apply, RingHom.id_apply] }
    have hsem_nn : 0 ≤ sem_s φ := apply_nonneg _ φ
    let M_φ : ℝ := M₁ * Cₛ * S₀ * sem_s φ + 1
    have hM_φ : 0 < M_φ := by positivity
    refine continuous_linear_of_quasiNorm_bound hB ev_φ hM_φ fun f ↦ ?_
    calc ‖ev_φ f‖ = ‖T_lm f φ‖ := rfl
      _ ≤ (M₁ * Cₛ * S₀ * sem_s φ) * ‖f‖ := hT_eval_bound f φ
      _ ≤ M_φ * ‖f‖ := by
          dsimp only [M_φ]; nlinarith [hB.norm_nonneg f]
  let ι₂ : B →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
    { toLinearMap :=
        { toFun := ι₂_fun
          map_add' := hι₂_add
          map_smul' := hι₂_smul }
      cont := hcont_ι₂ }
  have hcompat₂ : ∀ f : B, temperedToPilipovicDualLM d (ι₂ f) = ι f := fun f ↦ by
    ext α
    rw [temperedToPilipovicDualLM_coeff]
    change ∑' β : Fin d → ℕ, (ι f).coeff β *
      SchwartzMap.hermiteCoeffCLM d β (SchwartzMap.hermitePiSchwartz d α) = (ι f).coeff α
    simp only [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz, mul_ite, mul_one, mul_zero]
    exact (tsum_eq_single α fun β hβ ↦ ite_eq_right_iff.2 fun h ↦ absurd h hβ).trans
      (ite_eq_left_iff.2 fun h ↦ absurd rfl h)
  have hinj₂ : Function.Injective ι₂ := fun f g hfg ↦
    hinj ((hcompat₂ f).symm.trans ((congrArg (temperedToPilipovicDualLM d) hfg).trans
      (hcompat₂ g)))
  exact ⟨ι₂, hinj₂, hcompat₂⟩

/-- **Proposition 3.3** (`\label{Prop:TransModInvQBanachSp}`, `main.tex:1568–1665`), general
`K`-quasi-normed version: if `B` is a complex `K`-quasi-normed space continuously and injectively
embedded in $\mathcal{H}_\flat'(\mathbf{R}^d)$ and time-frequency shifts satisfy
`‖T x ξ f‖ ≤ C * v x ξ * ‖f‖` with $v \in L^\infty_{\mathrm{loc}}(\mathbf{R}^{2d}; \mathbf{R}_+)$,
then:
1. `B` embeds continuously and injectively into $\Sigma_1'(\mathbf{R}^d)$;
2. if additionally $v(x, \xi) \le C_0(1 + |x| + |\xi|)^N$ for some $C_0 > 0, N > 0$, then `B`
   embeds continuously and injectively into $\mathcal{S}'(\mathbf{R}^d)$. -/
theorem transModInvQuasiNormed_embeddings {d : ℕ} {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Norm B] [UniformSpace B] [Bornology B] {K : ℝ} (hB : NormedSpace.IsQuasiNormedSpace ℂ B K)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hv_loc : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ → MemLp (fun p ↦ v p.1 p.2) ⊤ (volume.restrict K₀))
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖) :
    (∃ ι₁ : B →L[ℂ] GelfandShilovSigmaOneDual d,
      Function.Injective ι₁ ∧ ∀ f : B, sigmaOneDualToPilipovicDual d (ι₁ f) = ι f) ∧
    (∀ {C₀ N : ℝ}, 0 < C₀ → 0 < N →
      (∀ x ξ, v x ξ ≤ C₀ * (1 + ‖x‖ + ‖ξ‖) ^ N) →
      ∃ ι₂ : B →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        Function.Injective ι₂ ∧ ∀ f : B, temperedToPilipovicDualLM d (ι₂ f) = ι f) :=
  ⟨sigmaOneDual_embedding_of_quasiNormed hB ι hinj T hcompat hC hv_nonneg hv_loc hbound,
    fun hC₀ _ hv_poly ↦
      tempered_embedding_of_quasiNormed hB ι hinj T hcompat hC hv_nonneg hbound hC₀ hv_poly⟩

/-- **Proposition 3.3** (`\label{Prop:TransModInvQBanachSp}`, `main.tex:1513–1665`), complete
`p`-subadditive quasi-Banach space specialization: if `B` is a complete complex quasi-Banach space
of order `p ∈ (0, 1]` (`NormedSpace.IsPSubadditiveNorm B p`) continuously and injectively
embedded in $\mathcal{H}_\flat'(\mathbf{R}^d)$ with `‖T x ξ f‖ ≤ C * v x ξ * ‖f‖` for
$v \in L^\infty_{\mathrm{loc}}(\mathbf{R}^{2d}; \mathbf{R}_+)$, then `B` embeds continuously and
injectively into $\Sigma_1'(\mathbf{R}^d)$ (and into $\mathcal{S}'(\mathbf{R}^d)$ when $v$ has
polynomial growth) and is sequentially quasi-complete. -/
theorem transModInvQuasiBanach_embeddings {d : ℕ} {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Norm B] [UniformSpace B] [Bornology B] [CompleteSpace B] {K p : ℝ}
    (hB : NormedSpace.IsQuasiNormedSpace ℂ B K) (hp : NormedSpace.IsPSubadditiveNorm B p)
    (ι : B →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → B →ₗ[ℂ] B)
    (hcompat : ∀ x ξ f, ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    {C : ℝ} (hC : 0 < C) {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_nonneg : ∀ x ξ, 0 ≤ v x ξ)
    (hv_loc : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ → MemLp (fun p ↦ v p.1 p.2) ⊤ (volume.restrict K₀))
    (hbound : ∀ x ξ f, ‖T x ξ f‖ ≤ C * v x ξ * ‖f‖) :
    (∃ ι₁ : B →L[ℂ] GelfandShilovSigmaOneDual d,
      Function.Injective ι₁ ∧ ∀ f : B, sigmaOneDualToPilipovicDual d (ι₁ f) = ι f) ∧
    (∀ {C₀ N : ℝ}, 0 < C₀ → 0 < N →
      (∀ x ξ, v x ξ ≤ C₀ * (1 + ‖x‖ + ‖ξ‖) ^ N) →
      ∃ ι₂ : B →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        Function.Injective ι₂ ∧ ∀ f : B, temperedToPilipovicDualLM d (ι₂ f) = ι f) ∧
    NormedSpace.IsQuasiComplete B := by
  obtain ⟨hp0, hp1, -, -⟩ := (NormedSpace.isPSubadditiveNorm_iff B p).mp hp
  have hK_p : 1 ≤ (2 : ℝ) ^ (1 / p - 1) := by
    have hexp_nn : 0 ≤ 1 / p - 1 := by
      have h1 : 1 ≤ 1 / p := (one_le_div hp0).2 hp1
      linarith
    exact Real.one_le_rpow one_le_two hexp_nn
  have hBp : NormedSpace.IsQuasiNormedSpace ℂ B ((2 : ℝ) ^ (1 / p - 1)) :=
    (NormedSpace.isQuasiNormedSpace_iff ℂ B _).mpr
      ⟨hK_p, hB.norm_nonneg, hB.norm_eq_zero, hB.norm_smul, hp.norm_add_le_two_rpow,
        hB.uniformity_hasBasis, fun s ↦ hB.isBounded_iff (s := s)⟩
  obtain ⟨h1, h2⟩ :=
    transModInvQuasiNormed_embeddings hBp ι hinj T hcompat hC hv_nonneg hv_loc hbound
  exact ⟨h1, h2, hBp.isQuasiComplete_of_completeSpace⟩

/-- **Theorem 3.1** (`\label{Thm:InvHilbertSpaces3}`, $\mathcal{H}_\flat'(\mathbf{R}^d)$
branch, `main.tex:1410–1420`, `1680–1698`): any nontrivial complex Hilbert space $\mathcal{H}$
continuously and injectively embedded in $\mathcal{H}_\flat'(\mathbf{R}^d)$ and uniformly bounded
under translations and modulations (`‖T x ξ f‖ ≤ C₀ * ‖f‖` with `C₀ ≥ 1`) is linearly isomorphic
to $L^2(\mathbf{R}^d)$ with two-sided norm equivalence
$C_0^{-1} C \|f\|_{L^2(\mathbf{R}^d)} \le \|f\|_{\mathcal{H}} \le C_0 C \|f\|_{L^2(\mathbf{R}^d)}$
(`\eqref{Eq:NormEquiv2}`). -/
theorem nonIsometric_tfShift_hilbert_iso_lpTwo_of_pilipovicDual {d : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ι : H →L[ℂ] PilipovicFlatDual d) (hinj : Function.Injective ι)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H)
    (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H),
      ι (T x ξ f) = tfShiftPilipovicDualCLE d x ξ (ι f))
    (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) :
    ∃ (Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ] H) (C : ℝ),
      0 < C ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        temperedToPilipovicDualLM d
            (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
              (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 f) =
          ι (Φ f)) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        C₀⁻¹ * C * ‖f‖ ≤ ‖Φ f‖ ∧ ‖Φ f‖ ≤ C₀ * C * ‖f‖) := by
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hH := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℂ H
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  have hv_loc : ∀ K₀ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsCompact K₀ → MemLp (fun p ↦ v p.1 p.2) ⊤ (volume.restrict K₀) := fun K₀ hK₀ ↦ by
    have : IsFiniteMeasure (volume.restrict K₀) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK₀.measure_lt_top⟩
    exact memLp_const (1 : ℝ)
  have hv_poly : ∀ x ξ : EuclideanSpace ℝ (Fin d), v x ξ ≤ 1 * (1 + ‖x‖ + ‖ξ‖) ^ (1 : ℝ) :=
    fun x ξ ↦ by
      dsimp only [v]
      rw [Real.rpow_one, one_mul]
      linarith [norm_nonneg x, norm_nonneg ξ]
  obtain ⟨-, h2⟩ := transModInvQuasiNormed_embeddings hH ι hinj T hcompat hC₀_pos
    (fun _ _ ↦ zero_le_one) hv_loc (fun x ξ f ↦ by simpa [v] using hbound x ξ f)
  obtain ⟨ι₂, hinj₂, hcompat₂⟩ := h2 zero_lt_one zero_lt_one hv_poly
  have hcompat_temp : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H),
      ι₂ (T x ξ f) = tfShiftTempered x ξ (ι₂ f) := fun x ξ f ↦ by
    apply injective_temperedToPilipovicDualLM d
    rw [hcompat₂, hcompat, ← hcompat₂ f, tfShiftPilipovicDualCLE_temperedToPilipovicDualLM]
  obtain ⟨Φ, C, hC, hΦ_emb, hΦ_norm⟩ :=
    nonIsometric_tfShift_hilbert_iso_lpTwo ι₂ hinj₂ C₀ hC₀ T hcompat_temp hbound
  refine ⟨Φ, C, hC, fun f ↦ ?_, hΦ_norm⟩
  rw [← hΦ_emb f, hcompat₂ (Φ f)]

end Proposition33AndTheorem31

end Papers.arxiv_2407_08435
