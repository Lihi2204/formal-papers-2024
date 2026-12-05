module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Papers.arxiv_2406_06514.CompoundKernels

/-!
# Componentwise-to-Compound RKHS Bridges for Control-Affine Lie Derivatives

Formalization of the componentwise-to-compound RKHS bridges supporting Proposition 2
(, `root.tex:856`) of `arXiv:2406.06514v1`
(*Random Features Approximation for Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024)
in Lean with standard axioms.

## Main declarations

* `lieDerivComponents`, `lieDerivComponents_def`, `lieDerivComponents_castSucc`,
  `lieDerivComponents_last`, `sum_augControl_mul_lieDerivComponents_eq`.
* `adpCompoundFeature`, `adpCompoundFeature_def`, `adpCompoundFeature_apply`,
  `adpCompound_lieDeriv_realization`, `exists_rkhs_mem_adpKernel_of_components`.
* `inner_adKernel_zero_state_eq`, `erratum_prop2_ad_componentwise_rkhs_counterexample`,
  `exists_rkhs_mem_adKernel_of_centered`, `adCompound_rkhs_iff`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_06514

/-! ### Componentwise-to-Compound RKHS Bridges (`root.tex:856`) -/

section CompoundRKHSBridges

/-- The `m + 1` state-dependent component functions of `lieDeriv C dyn`. -/
noncomputable def lieDerivComponents {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
  Fin.lastCases (fun x ↦ ⟪gradient C x, dyn.drift x⟫_ℝ)
    (fun j x ↦ ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) j)

/-- Unfolding equation for `lieDerivComponents`. -/
lemma lieDerivComponents_def {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) :
    lieDerivComponents C dyn = Fin.lastCases (fun x ↦ ⟪gradient C x, dyn.drift x⟫_ℝ)
      (fun j x ↦ ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) j) := rfl

/-- Evaluation of `lieDerivComponents` on actuation coordinate `Fin.castSucc j`. -/
@[simp, grind =]
lemma lieDerivComponents_castSucc {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) (j : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivComponents C dyn (Fin.castSucc j) x =
      ((dyn.actuation x)ᵀ *ᵥ (gradient C x).ofLp) j := by
  rw [lieDerivComponents_def]; dsimp only; rw [Fin.lastCases_castSucc]

/-- Evaluation of `lieDerivComponents` on drift coordinate `Fin.last m`. -/
@[simp, grind =]
lemma lieDerivComponents_last {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) → ℝ)
    (dyn : ControlAffineDynamics n m) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivComponents C dyn (Fin.last m) x = ⟪gradient C x, dyn.drift x⟫_ℝ := by
  rw [lieDerivComponents_def]; dsimp only; rw [Fin.lastCases_last]

/-- Exact reconstruction of `lieDeriv C dyn x u` from `augControl u` and `lieDerivComponents`. -/
@[simp]
theorem sum_augControl_mul_lieDerivComponents_eq {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (dyn : ControlAffineDynamics n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin (m + 1), (augControl u).ofLp i * lieDerivComponents C dyn i x =
      lieDeriv C dyn x u := by
  rw [Fin.sum_univ_castSucc, lieDeriv_eq_inner_add]
  simp only [augControl_castSucc, augControl_last, lieDerivComponents_castSucc,
    lieDerivComponents_last, one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Hilbert-space ADP compound feature map on `PiLp 2 H`. -/
def adpCompoundFeature {X : Type*} {m : ℕ} (H : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (φ : ∀ i, X → H i) (s : X × EuclideanSpace ℝ (Fin m)) : PiLp 2 H :=
  WithLp.toLp 2 (fun i ↦ (augControl s.2).ofLp i • φ i s.1)

/-- Unfolding equation for `adpCompoundFeature`. -/
lemma adpCompoundFeature_def {X : Type*} {m : ℕ} (H : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (φ : ∀ i, X → H i) (s : X × EuclideanSpace ℝ (Fin m)) :
    adpCompoundFeature H φ s = WithLp.toLp 2 (fun i ↦ (augControl s.2).ofLp i • φ i s.1) := rfl

/-- Coordinatewise evaluation of `adpCompoundFeature`. -/
@[simp, grind =]
lemma adpCompoundFeature_apply {X : Type*} {m : ℕ} (H : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (φ : ∀ i, X → H i) (s : X × EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)) :
    (adpCompoundFeature H φ s).ofLp i = (augControl s.2).ofLp i • φ i s.1 := rfl

/-- Componentwise-to-compound ADP Hilbert realization of `lieDeriv C dyn`. -/
theorem adpCompound_lieDeriv_realization {n m : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    (φ : ∀ i, EuclideanSpace ℝ (Fin n) → H i)
    (k : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk : ∀ i a b, ⟪φ i a, φ i b⟫_ℝ = k i a b)
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (dyn : ControlAffineDynamics n m)
    (w : ∀ i, H i) (B : Fin (m + 1) → ℝ) (hw : ∀ i, ‖w i‖ ≤ B i)
    (hrep : ∀ i x, ⟪w i, φ i x⟫_ℝ = lieDerivComponents C dyn i x) :
    (∀ s s', ⟪adpCompoundFeature H φ s, adpCompoundFeature H φ s'⟫_ℝ = adpKernel k s s') ∧
      ‖(WithLp.toLp 2 w : PiLp 2 H)‖ ≤ Real.sqrt (∑ i : Fin (m + 1), B i ^ 2) ∧
      (∀ x u, ⟪(WithLp.toLp 2 w : PiLp 2 H), adpCompoundFeature H φ (x, u)⟫_ℝ =
        lieDeriv C dyn x u) := by
  refine ⟨fun s s' ↦ ?_, ?_, fun x u ↦ ?_⟩
  · rw [PiLp.inner_apply, adpKernel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [adpCompoundFeature_apply, real_inner_smul_left, real_inner_smul_right, hk i]; ring
  · rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  · rw [PiLp.inner_apply, ← sum_augControl_mul_lieDerivComponents_eq C dyn x u]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [adpCompoundFeature_apply, real_inner_smul_right, hrep i x]

private lemma posSemidef_smul_kernel_sub_outerKernel_of_feature {S H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H S ℝ] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : S → E) (hΦ : ∀ s s', ⟪Φ s, Φ s'⟫_ℝ = RKHS.kernel H s s' 1)
    (w : E) (g : S → ℝ) (hg : ∀ s, ⟪w, Φ s⟫_ℝ = g s) {c : ℝ} (_hc : 0 ≤ c) (hw : ‖w‖ ≤ c) :
    ((c : ℝ) ^ 2 • RKHS.kernel H - RKHS.outerKernel ℝ g).PosSemidef := by
  refine ((RKHS.posSemidef_tfae (𝕜 := ℝ)
    (K := (c : ℝ) ^ 2 • RKHS.kernel H - RKHS.outerKernel ℝ g)).out 1 2).mpr ?_
  have hclm_eval : ∀ (T : ℝ →L[ℝ] ℝ) (r : ℝ), T r = r * T 1 := fun T r ↦ by
    rw [show T r = T (r • (1 : ℝ)) by simp, map_smul, smul_eq_mul]
  have hout_one : ∀ a b, RKHS.outerKernel ℝ g a b 1 = g a * g b := fun a b ↦ by
    simp [RCLike.inner_apply, mul_comm]
  refine ⟨?_, fun f ↦ ?_⟩
  · ext s s'
    have hstar_one : ∀ T : ℝ →L[ℝ] ℝ, (star T) 1 = T 1 := fun T ↦ by
      simpa [RCLike.inner_apply, ContinuousLinearMap.star_eq_adjoint] using
        ContinuousLinearMap.adjoint_inner_left T (1 : ℝ) (1 : ℝ)
    rw [Matrix.conjTranspose_apply, hstar_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, sub_apply, smul_apply, smul_eq_mul]
    have hker_symm : RKHS.kernel H s' s 1 = RKHS.kernel H s s' 1 := by
      rw [← hΦ s' s, ← hΦ s s', real_inner_comm]
    rw [hker_symm, hout_one, hout_one]; ring
  · simp only [RCLike.re_to_real, starRingEnd_apply, star_trivial]
    let v : E := f.sum fun xv z ↦ (z * xv.2) • Φ xv.1
    have hv_norm : c ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2 = f.sum fun xv z ↦ f.sum fun xv' z' ↦
        z * z' * ⟪((c ^ 2 • RKHS.kernel H - RKHS.outerKernel ℝ g) xv'.1 xv.1) xv.2, xv'.2⟫_ℝ := by
      have hvv : ‖v‖ ^ 2 = f.sum fun xv z ↦ f.sum fun xv' z' ↦
          z * z' * (xv.2 * xv'.2 * RKHS.kernel H xv'.1 xv.1 1) := by
        rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
        refine Finsupp.sum_congr fun xv z ↦ ?_; rw [Finsupp.inner_sum]
        exact Finsupp.sum_congr fun xv' z' ↦ by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hΦ xv'.1 xv.1]; ring
      have hwv : ⟪w, v⟫_ℝ ^ 2 =
          f.sum fun xv z ↦ f.sum fun xv' z' ↦ z * z' * (xv.2 * xv'.2 * (g xv.1 * g xv'.1)) := by
        have h1 : ⟪w, v⟫_ℝ = f.sum fun xv z ↦ z * xv.2 * g xv.1 := by
          simp only [v, Finsupp.inner_sum, real_inner_smul_right, hg]
        rw [h1, sq, Finsupp.sum_mul]; refine Finsupp.sum_congr fun xv z ↦ ?_; rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun _ _ ↦ by ring
      rw [hvv, hwv]
      simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xv _ ↦ Finset.sum_congr rfl fun xv' _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, sub_apply, smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      rw [hclm_eval (RKHS.kernel H xv'.1 xv.1) xv.2,
        hclm_eval (RKHS.outerKernel ℝ g xv'.1 xv.1) xv.2, hout_one]
      ring
    rw [← hv_norm]
    have hcs : ⟪w, v⟫_ℝ ^ 2 ≤ (‖w‖ * ‖v‖) ^ 2 := by
      rw [← sq_abs ⟪w, v⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w v) 2
    have hwc : (‖w‖ * ‖v‖) ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2)
        (sq_nonneg _)
    linarith

/-- Componentwise RKHS membership implies ADP compound RKHS membership with norm bound
`‖g‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2`. -/
theorem exists_rkhs_mem_adpKernel_of_components {X : Type*} {m : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) X ℝ]
    (k : Fin (m + 1) → X → X → ℝ) (hk : ∀ i x x', RKHS.kernel (H i) x x' 1 = k i x x')
    {Hadp : Type*} [NormedAddCommGroup Hadp] [InnerProductSpace ℝ Hadp] [CompleteSpace Hadp]
    [RKHS ℝ Hadp (X × EuclideanSpace ℝ (Fin m)) ℝ]
    (hHadp : ∀ s s', RKHS.kernel Hadp s s' 1 = adpKernel k s s') (f : ∀ i, H i) :
    ∃ g : Hadp, (∀ x u, g (x, u) = ∑ i : Fin (m + 1), (augControl u).ofLp i * f i x) ∧
      ‖g‖ ^ 2 ≤ ∑ i : Fin (m + 1), ‖f i‖ ^ 2 := by
  let gFun : X × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s ↦ ∑ i : Fin (m + 1), (augControl s.2).ofLp i * f i s.1
  let Φ : X × EuclideanSpace ℝ (Fin m) → PiLp 2 H :=
    adpCompoundFeature H (fun i x ↦ RKHS.kerFun (H i) x 1)
  let w : PiLp 2 H := WithLp.toLp 2 f
  let c : ℝ := Real.sqrt (∑ i : Fin (m + 1), ‖f i‖ ^ 2)
  have hΦ : ∀ s s', ⟪Φ s, Φ s'⟫_ℝ = RKHS.kernel Hadp s s' 1 := fun s s' ↦ by
    rw [hHadp s s', PiLp.inner_apply, adpKernel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Φ, adpCompoundFeature_apply, real_inner_smul_left, real_inner_smul_right,
      (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hk i)).2 s.1 s'.1]; ring
  have hwf : ∀ s, ⟪w, Φ s⟫_ℝ = gFun s := fun s ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, Φ, adpCompoundFeature_apply, real_inner_smul_right,
      RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
  have hw_norm : ‖w‖ ≤ c := by
    rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      PiLp.norm_sq_eq_of_L2]
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef (Real.sqrt_nonneg _)).mpr
    (posSemidef_smul_kernel_sub_outerKernel_of_feature Φ hΦ w gFun hwf (Real.sqrt_nonneg _) hw_norm)
  refine ⟨g, fun x u ↦ hg_eq (x, u), ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hg_norm 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Zero-state factorization of any Hilbert-space feature realization of `adKernel κ` with
`κ i 0 = 1`. -/
theorem inner_adKernel_zero_state_eq {V H : Type*} [AddCommGroup V] {m : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (κ : Fin (m + 1) → V → ℝ) (h0 : ∀ i, κ i 0 = 1)
    (Φ : V × EuclideanSpace ℝ (Fin m) → H)
    (hΦ : ∀ s s', ⟪Φ s, Φ s'⟫_ℝ = adKernel κ s s') (w : H) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪w, Φ (0, u)⟫_ℝ = (∑ i : Fin (m + 1), (augControl u).ofLp i) * ⟪w, Φ (0, 0)⟫_ℝ := by
  let α : ℝ := ∑ i : Fin (m + 1), (augControl u).ofLp i
  have had_zero : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin m), adKernel κ (0, u₁) (0, u₂) =
      (∑ i : Fin (m + 1), (augControl u₁).ofLp i) * (∑ j : Fin (m +
        1), (augControl u₂).ofLp j) := by
    intro u₁ u₂; rw [adKernel_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : adKernelMatrix κ 0 0 i j = 1 := by
      by_cases hij : i = j
      · subst hij; rw [adKernelMatrix_apply_diag, sub_zero, h0 i]
      · rw [adKernelMatrix_apply_offDiag κ 0 0 hij, h0 i, h0 j, mul_one]
    rw [hm]; ring
  have hsum0 : (∑ i : Fin (m + 1), (augControl (0 : EuclideanSpace ℝ (Fin m))).ofLp i) = 1 := by
    rw [Fin.sum_univ_castSucc]; simp
  have hnorm_zero : ‖Φ (0, u) - α • Φ (0, 0)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, ← real_inner_self_eq_norm_sq, hΦ, hΦ, hΦ,
      had_zero u u, had_zero u 0, had_zero 0 0, hsum0]
    simp only [α, sq_abs]; ring
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)), real_inner_smul_right]

/-- Counterexample refuting the componentwise-to-AD RKHS bridge in `root.tex:856`. -/
theorem erratum_prop2_ad_componentwise_rkhs_counterexample :
    ∃ (κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (H₀ H₁ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℝ H₀)
      (_ : CompleteSpace H₀) (_ : RKHS ℝ H₀ (EuclideanSpace ℝ (Fin 1)) ℝ)
      (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℝ H₁)
      (_ : CompleteSpace H₁) (_ : RKHS ℝ H₁ (EuclideanSpace ℝ (Fin 1)) ℝ) (f₀ : H₀) (f₁ : H₁),
      (∀ i, Matrix.PosSemidef (fun a b ↦ κ i (a - b))) ∧ (∀ i, κ i 0 = 1) ∧
      (∀ x x', RKHS.kernel H₀ x x' 1 = κ 0 (x - x')) ∧
      (∀ x x', RKHS.kernel H₁ x x' 1 = κ 1 (x - x')) ∧
      (∀ x, f₀ x = κ 0 x) ∧ (∀ x, f₁ x = 0) ∧
      (∀ (Had : Type) [NormedAddCommGroup Had] [InnerProductSpace ℝ Had] [CompleteSpace Had]
        [RKHS ℝ Had (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ]
        (_hHad : ∀ s s', RKHS.kernel Had s s' 1 = adKernel κ s s') (h : Had),
        (∀ u, h (0, u) = (∑ i : Fin 2, (augControl u).ofLp i) * h (0, 0)) ∧
        ¬ (∀ x u, h (x, u) = (augControl u).ofLp 0 * f₀ x + (augControl u).ofLp 1 * f₁ x)) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (Φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → E)
        (_hΦ : ∀ s s', ⟪Φ s, Φ s'⟫_ℝ = adKernel κ s s') (w : E),
        ∃ u, ⟪w, Φ (0, u)⟫_ℝ ≠ (augControl u).ofLp 0 * f₀ 0 + (augControl u).ofLp 1 * f₁ 0) := by
  let κ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ Real.cos (v.ofLp 0)
  let ω₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have hκ_psd : ∀ i, Matrix.PosSemidef (fun a b : EuclideanSpace ℝ (Fin 1) ↦ κ i (a - b)) :=
    fun _ ↦ by
    have heq : (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0)) =
        fun a b : EuclideanSpace ℝ (Fin 1) ↦
          ⟪ProbabilityTheory.randomFourierFeature ω₀ a,
            ProbabilityTheory.randomFourierFeature ω₀ b⟫_ℝ := by
      ext a b; rw [ProbabilityTheory.inner_randomFourierFeature_self_eq]; simp [ω₀,
        PiLp.inner_apply]
    change Matrix.PosSemidef (fun a b : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((a - b).ofLp 0))
    rw [heq]; exact ProbabilityTheory.posSemidef_inner_randomFourierFeature ω₀
  have h0 : ∀ i, κ i 0 = 1 := fun _ ↦ by simp [κ]
  obtain ⟨H₀, _, _, _, _, hH₀⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (fun a b ↦ κ 0 (a - b))).out 1 4).mp (hκ_psd 0)
  obtain ⟨H₁, _, _, _, _, hH₁⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (fun a b ↦ κ 1 (a - b))).out 1 4).mp (hκ_psd 1)
  let f₀ : H₀ := RKHS.kerFun H₀ 0 1
  let f₁ : H₁ := 0
  have hf₀0 : f₀ 0 = 1 := by simp [f₀, RKHS.kerFun_apply, hH₀ 0 0, κ]
  have hf₁0 : f₁ 0 = 0 := by simp [f₁]
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have haug0 : (augControl (0 : EuclideanSpace ℝ (Fin 1))).ofLp 0 = 0 := by
    simpa using augControl_castSucc (0 : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)
  have haug1 : (augControl u₁).ofLp 0 = 1 := by
    simpa [u₁] using augControl_castSucc u₁ (0 : Fin 1)
  have haug1_last : (augControl u₁).ofLp 1 = 1 :=
    augControl_last u₁
  refine ⟨κ, H₀, H₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, f₀, f₁,
    hκ_psd, h0, hH₀, hH₁, fun x ↦ by simp [f₀, RKHS.kerFun_apply, hH₀ x 0, κ],
    fun _ ↦ by simp [f₁], ?_, ?_⟩
  · intro Had _ _ _ _ hHad h
    have hfac : ∀ u, h (0, u) = (∑ i : Fin 2, (augControl u).ofLp i) * h (0, 0) := fun u ↦ by
      have hΦ := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hHad).2
      simpa only [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul] using
        inner_adKernel_zero_state_eq κ h0 (fun s ↦ RKHS.kerFun Had s 1) hΦ h u
    refine ⟨hfac, fun heq ↦ ?_⟩
    have h00 := heq 0 0; have h01 := heq 0 u₁; have hfac1 := hfac u₁
    have hsum1 : (∑ i : Fin 2, (augControl u₁).ofLp i) = 2 := by
      rw [Fin.sum_univ_two, haug1, haug1_last]; norm_num
    rw [h00, h01, hsum1, hf₀0, hf₁0, haug0, haug1] at hfac1; norm_num at hfac1
  · intro E _ _ Φ hΦ w
    by_cases h0eq : ⟪w, Φ (0, 0)⟫_ℝ = 0
    · refine ⟨u₁, ?_⟩
      rw [inner_adKernel_zero_state_eq κ h0 Φ hΦ w u₁, h0eq, mul_zero, hf₀0, hf₁0, haug1]
      norm_num
    · exact ⟨0, by rw [hf₀0, hf₁0, haug0]; simpa using h0eq⟩

/-- Centered sufficient condition for AD compound RKHS membership with sharp norm bound
`‖g‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2`. -/
theorem exists_rkhs_mem_adKernel_of_centered {V : Type*} [AddCommGroup V] {m : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) V ℝ]
    (κ : Fin (m + 1) → V → ℝ) (hshift : ∀ i x x', RKHS.kernel (H i) x x' 1 = κ i (x - x'))
    (h0 : ∀ i, κ i 0 = 1) {Had : Type*} [NormedAddCommGroup Had] [InnerProductSpace ℝ Had]
    [CompleteSpace Had] [RKHS ℝ Had (V × EuclideanSpace ℝ (Fin m)) ℝ]
    (hHad : ∀ s s', RKHS.kernel Had s s' 1 = adKernel κ s s')
    (f : ∀ i, H i) (c : ℝ) (hc : ∀ i, f i 0 = c) :
    ∃ g : Had, (∀ x u, g (x, u) = ∑ i : Fin (m + 1), (augControl u).ofLp i * f i x) ∧
      ‖g‖ ^ 2 ≤ (∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2 := by
  let E := WithLp 2 (PiLp 2 H × ℝ)
  let k0 : ∀ i, H i := fun i ↦ RKHS.kerFun (H i) 0 1
  let fCent : ∀ i, H i := fun i ↦ f i - c • k0 i
  let w : E := WithLp.toLp 2 (WithLp.toLp 2 fCent, c)
  let Φ : V × EuclideanSpace ℝ (Fin m) → E := fun s ↦ WithLp.toLp 2
    (adpCompoundFeature H (fun i v ↦ RKHS.kerFun (H i) v 1 - κ i v • k0 i) s,
      ∑ i : Fin (m + 1), (augControl s.2).ofLp i * κ i s.1)
  have hk0_inner : ∀ i x, ⟪RKHS.kerFun (H i) x 1, k0 i⟫_ℝ = κ i x := fun i x ↦ by
    simpa only [k0, sub_zero] using (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hshift i)).2 x 0
  have hk0_self : ∀ i, ⟪k0 i, k0 i⟫_ℝ = 1 := fun i ↦ by
    simpa only [zero_sub] using (hk0_inner i 0).trans (h0 i)
  have hf_k0 : ∀ i, ⟪f i, k0 i⟫_ℝ = c := fun i ↦ by
    simpa only [k0, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul] using hc i
  have hΦ_inner : ∀ s s', ⟪Φ s, Φ s'⟫_ℝ = RKHS.kernel Had s s' 1 := fun s s' ↦ by
    rw [hHad s s', adKernel_apply, WithLp.prod_inner_apply]
    simp only [Φ, PiLp.inner_apply, adpCompoundFeature_apply, RCLike.inner_apply, conj_trivial]
    have hcent : ∀ i, ⟪RKHS.kerFun (H i) s.1 1 - κ i s.1 • k0 i,
        RKHS.kerFun (H i) s'.1 1 - κ i s'.1 • k0 i⟫_ℝ = κ i (s.1 - s'.1) - κ i s.1 * κ i s'.1 := by
      intro i; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hk0_inner, hk0_self]
      rw [(TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hshift i)).2 s.1 s'.1,
        real_inner_comm, hk0_inner]; ring
    have hsum1 : (∑ i : Fin (m + 1),
        ⟪(augControl s.2).ofLp i • (RKHS.kerFun (H i) s.1 1 - κ i s.1 • k0 i),
          (augControl s'.2).ofLp i • (RKHS.kerFun (H i) s'.1 1 - κ i s'.1 • k0 i)⟫_ℝ) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (augControl s.2).ofLp i *
          (if i = j then κ i (s.1 - s'.1) - κ i s.1 * κ i s'.1 else 0) *
          (augControl s'.2).ofLp j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [real_inner_smul_left, real_inner_smul_right, hcent i, mul_ite, ite_mul,
        mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    have hsum2 : (∑ i : Fin (m + 1), (augControl s'.2).ofLp i * κ i s'.1) *
          (∑ i : Fin (m + 1), (augControl s.2).ofLp i * κ i s.1) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (augControl s.2).ofLp i * (κ i s.1 * κ j s'.1) * (augControl s'.2).ofLp j := by
      rw [mul_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [adKernelMatrix_apply_eq_centered_add]; ring
  let gFun : V × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s ↦ ∑ i : Fin (m + 1), (augControl s.2).ofLp i * f i s.1
  have hw_eval : ∀ s, ⟪w, Φ s⟫_ℝ = gFun s := fun s ↦ by
    rw [WithLp.prod_inner_apply]
    simp only [w, Φ, gFun, PiLp.inner_apply, adpCompoundFeature_apply,
      RCLike.inner_apply, conj_trivial]
    have h1 : (∑ i : Fin (m + 1),
        ⟪fCent i, (augControl s.2).ofLp i • (RKHS.kerFun (H i) s.1 1 - κ i s.1 • k0 i)⟫_ℝ) =
        ∑ i : Fin (m + 1), (augControl s.2).ofLp i * (f i s.1 - c * κ i s.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_right]
      simp only [fCent, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hk0_self, hf_k0]
      have hfs : ⟪f i, RKHS.kerFun (H i) s.1 1⟫_ℝ = f i s.1 := by simp [RKHS.inner_kerFun]
      have hk0s : ⟪k0 i, RKHS.kerFun (H i) s.1 1⟫_ℝ = κ i s.1 := by
        rw [real_inner_comm, hk0_inner]
      rw [hfs, hk0s]; ring
    rw [h1, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_sq : ‖w‖ ^ 2 = (∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2 := by
    dsimp only [w]
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin (m + 1), ‖fCent i‖ ^ 2 = ‖f i‖ ^ 2 - c ^ 2 := fun i ↦ by
      dsimp only [fCent]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← real_inner_self_eq_norm_sq (k0 i), hk0_self, real_inner_smul_right, hf_k0]; ring
    simp only [hterm, Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  let r : ℝ := Real.sqrt ((∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2)
  have hr_nn : 0 ≤ (∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2 := by
    rw [← hw_sq]; exact sq_nonneg _
  have hw_le : ‖w‖ ≤ r := by rw [Real.le_sqrt (norm_nonneg _) hr_nn, hw_sq]
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef (Real.sqrt_nonneg _)).mpr
    (posSemidef_smul_kernel_sub_outerKernel_of_feature Φ hΦ_inner w gFun hw_eval
      (Real.sqrt_nonneg _) hw_le)
  refine ⟨g, fun x u ↦ hg_eq (x, u), ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) hg_norm 2).trans_eq (Real.sq_sqrt hr_nn)

/-- Sharp if-and-only-if characterization of AD compound RKHS membership:
`g (x, u) = ∑ i, (augControl u).ofLp i * f i x` belongs to `Had` iff `∃ c, ∀ i, f i 0 = c`. -/
theorem adCompound_rkhs_iff {V : Type*} [AddCommGroup V] {m : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) V ℝ]
    (κ : Fin (m + 1) → V → ℝ) (hshift : ∀ i x x', RKHS.kernel (H i) x x' 1 = κ i (x - x'))
    (h0 : ∀ i, κ i 0 = 1) {Had : Type*} [NormedAddCommGroup Had] [InnerProductSpace ℝ Had]
    [CompleteSpace Had] [RKHS ℝ Had (V × EuclideanSpace ℝ (Fin m)) ℝ]
    (hHad : ∀ s s', RKHS.kernel Had s s' 1 = adKernel κ s s') (f : ∀ i, H i) :
    (∃ g : Had, ∀ x u, g (x, u) = ∑ i : Fin (m + 1), (augControl u).ofLp i * f i x) ↔
      ∃ c : ℝ, ∀ i : Fin (m + 1), f i 0 = c := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨f (Fin.last m) 0, fun i ↦ ?_⟩
    have hΦ := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hHad).2
    have hfac : ∀ u, g (0, u) = (∑ j : Fin (m + 1), (augControl u).ofLp j) * g (0, 0) := fun u ↦ by
      simpa only [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul] using
        inner_adKernel_zero_state_eq κ h0 (fun s ↦ RKHS.kerFun Had s 1) hΦ g u
    have hg0 : g (0, 0) = f (Fin.last m) 0 := by rw [hg 0 0, Fin.sum_univ_castSucc]; simp
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hfe := hfac e; rw [hg 0 e, hg0] at hfe
      have hlhs : (∑ l : Fin (m + 1), (augControl e).ofLp l * f l 0) =
          f (Fin.castSucc j) 0 + f (Fin.last m) 0 := by
        rw [Fin.sum_univ_castSucc]; simp [e]
      have hsum_e : ∑ l : Fin (m + 1), (augControl e).ofLp l = 2 := by
        rw [Fin.sum_univ_castSucc]; simp [e]; norm_num
      have hrhs : (∑ l : Fin (m + 1), (augControl e).ofLp l) * f (Fin.last m) 0 =
          2 * f (Fin.last m) 0 := by rw [hsum_e]
      rw [hlhs, hrhs] at hfe; linarith
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg, _⟩ := exists_rkhs_mem_adKernel_of_centered H κ hshift h0 hHad f c hc
    exact ⟨g, hg⟩

end CompoundRKHSBridges

end Papers.arxiv_2406_06514
