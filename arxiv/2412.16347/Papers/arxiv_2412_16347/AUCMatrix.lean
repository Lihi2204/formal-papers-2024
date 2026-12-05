module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.AUC

/-!
# Matrix-Valued Absolutely Upper Semicontinuous Functions

This module formalizes the matrix-valued theory in Section 2.3 of Riccardo Morandin and
Dorothea Hinsen, *Dissipative energy functionals of passive linear time-varying systems*
(`arXiv:2412.16347`), using only standard Lean axioms:

* Theorem 2.4 (`matrixAUC_tfae`): five-way equivalence characterizing matrix-valued absolutely
  upper semicontinuous functions `Q ∈ AUC([t₀, t₁], H_n)`,
* Inclusion chains `W^{1,1} ⊆ AUC ⊆ BV ⊆ L^∞` and local analogues (`W11_imp_matrixAUC`,
  `matrixAUC_imp_BV`, `matrixAUC_imp_memLp_top`, `W11Loc_imp_matrixAUCLoc`,
  `matrixAUCLoc_imp_locallyBV`, `matrixAUCLoc_imp_memLpLoc_top`),
* Matrix Cantor and reverse Cantor examples from Example 2.6 (`cantorMatrix_BV_not_AUC`,
  `reverseCantorMatrix_AUC_not_W11`),
* Lemma 2.7 (`auc_exists_leftLim_rightLim`, `auc_jumps`, `auc_leftLim_posSemidef`,
  `auc_rightLim_posSemidef`): existence and decreasing-jump ordering of one-sided limits,
* Lemma 2.8 (`auc_congruence`, `auc_congruence_posSemidef`, `aucLoc_congruence`): closure under
  congruence by absolutely continuous matrix functions,
* Theorem 2.9 (`weaklyDecreasing_iff_auc_and_deriv_nonpos`): characterization of weakly
  monotonically decreasing Hermitian matrix functions.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Hermitian spectral bounds, Loewner order, and polarization helpers -/

/-- Continuous `ℝ`-linear map evaluating the real quadratic form
`A ↦ (1/2) Re(xᴴ A x)` at a fixed vector `x : Fin n → ℂ`. -/
def quadFormCLM {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (1 / 2 : ℝ) * (star x ⬝ᵥ A *ᵥ x).re
      map_add' := fun A B => by
        simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
        ring
      map_smul' := fun r A => by
        have hsmul : ((r : ℝ) • A) *ᵥ x = (r : ℂ) • (A *ᵥ x) := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
        simp only [RingHom.id_apply, hsmul, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        ring }

@[simp]
theorem quadFormCLM_apply {n : ℕ} (x : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    quadFormCLM x A = (1 / 2 : ℝ) * (star x ⬝ᵥ A *ᵥ x).re := by rfl

/-- For Hermitian `A`, the imaginary part of `xᴴ A x` vanishes. -/
private theorem isHermitian_dotProduct_im_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) : (star x ⬝ᵥ A *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hji : star (A i j) = A j i := by
      have h1 := congrFun (congrFun hA.eq j) i
      simpa [Matrix.conjTranspose_apply] using h1
    rw [hji]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For a Hermitian matrix `A`, `A.PosSemidef` iff `0 ≤ Re(xᴴ A x)` for all `x`. -/
private theorem isHermitian_posSemidef_iff_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  constructor
  · intro hP x
    exact hP.re_dotProduct_nonneg x
  · intro hre
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA, fun x => ?_⟩
    rw [RCLike.nonneg_iff]
    exact ⟨hre x, isHermitian_dotProduct_im_eq_zero hA x⟩

/-- For Hermitian matrices `A, B`, Loewner order `A ≤ B` holds iff
`Re(xᴴ A x) ≤ Re(xᴴ B x)` for all `x`. -/
theorem isHermitian_le_iff_re_dotProduct {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : Fin n → ℂ, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.le_iff, isHermitian_posSemidef_iff_re (hB.sub hA)]
  refine forall_congr' fun x => ?_
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]

/-- For Hermitian matrices `A, B`, `A ≤ B` iff `quadFormCLM x A ≤ quadFormCLM x B` for all `x`. -/
theorem isHermitian_le_iff_quadForm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : Fin n → ℂ, quadFormCLM x A ≤ quadFormCLM x B := by
  rw [isHermitian_le_iff_re_dotProduct hA hB]
  refine forall_congr' fun x => ?_
  simp only [quadFormCLM_apply]
  constructor <;> intro hx <;> linarith

/-- Quadratic form bound `|xᴴ A x| ≤ ‖A‖ * ‖x‖₂²` using the spectral norm. -/
private theorem norm_dotProduct_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    ‖star x ⬝ᵥ A *ᵥ x‖ ≤ ‖A‖ * ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm x
  let w : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ x)
  have hinner : star x ⬝ᵥ A *ᵥ x = inner ℂ v w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, w, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hinner]
  have hcs : ‖inner ℂ v w‖ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
  have hop : ‖w‖ ≤ ‖A‖ * ‖v‖ := by
    simpa [v, w] using Matrix.l2_opNorm_mulVec A v
  calc
    ‖inner ℂ v w‖ ≤ ‖v‖ * ‖w‖ := hcs
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

/-- For any `x : Fin n → ℂ`, `star x ⬝ᵥ x = (‖v‖₂² : ℂ)`. -/
private theorem star_dotProduct_self_eq_norm_sq {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ x = ((‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ ^ 2 : ℝ) : ℂ) := by
  let v : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm x
  have hinner : star x ⬝ᵥ x = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hinner, inner_self_eq_norm_sq_to_K]
  simp [v]

/-- Every Hermitian matrix `H` satisfies `H ≤ ‖H‖ • 1` in the Loewner order. -/
theorem isHermitian_le_l2_opNorm_smul_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    H ≤ ((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hone : (((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  rw [isHermitian_le_iff_re_dotProduct hH hone]
  intro x
  have h1 : (star x ⬝ᵥ H *ᵥ x).re ≤ ‖star x ⬝ᵥ H *ᵥ x‖ := Complex.re_le_norm _
  have h2 := norm_dotProduct_mulVec_le H x
  have h3 : (star x ⬝ᵥ (((‖H‖ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x).re =
      ‖H‖ * ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
  linarith

/-- If `H` is Hermitian and `‖H‖ < ε`, then `ε • 1 - H` is positive definite. -/
theorem posDef_smul_one_sub_of_l2_opNorm_lt {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {ε : ℝ} (hε : ‖H‖ < ε) :
    (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).PosDef := by
  have hHerm : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).IsHermitian := by
    have hone : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    exact hone.sub hH
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  let v : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm x
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx
    have := congrArg (EuclideanSpace.equiv (Fin n) ℂ) hv0
    simpa [v] using this
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hre : 0 < (star x ⬝ᵥ ((((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H) *ᵥ x)).re := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
    have h1 : (star x ⬝ᵥ H *ᵥ x).re ≤ ‖H‖ * ‖v‖ ^ 2 :=
      (Complex.re_le_norm _).trans (norm_dotProduct_mulVec_le H x)
    nlinarith
  rw [RCLike.pos_iff]
  exact ⟨hre, isHermitian_dotProduct_im_eq_zero hHerm x⟩

/-- Hermitian polarization identity for `quadStorage`: recovers `(Q t i j).re` and `(Q t i j).im`
as real linear combinations of `quadStorage Q t x` at four vectors. -/
private theorem hermitian_entry_polarization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i j : Fin n) :
    let ei : Fin n → ℂ := Pi.single i (1 : ℂ)
    let ej : Fin n → ℂ := Pi.single j (1 : ℂ)
    (A i j).re = (1 / 2 : ℝ) * (quadFormCLM (ei + ej) A - quadFormCLM (ei - ej) A) ∧
      (A i j).im =
        (1 / 2 : ℝ) *
          (quadFormCLM (ei - Complex.I • ej) A - quadFormCLM (ei + Complex.I • ej) A) := by
  intro ei ej
  have hstar_e : ∀ a : Fin n, star (Pi.single a (1 : ℂ) : Fin n → ℂ) = Pi.single a (1 : ℂ) := by
    intro a; ext k; by_cases hk : k = a <;> simp [hk]
  have hdot_single : ∀ a b : Fin n,
      (Pi.single a (1 : ℂ) : Fin n → ℂ) ⬝ᵥ A *ᵥ Pi.single b (1 : ℂ) = A a b := by
    intro a b
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq']
  have hsym : A j i = star (A i j) := by
    have h1 := congrFun (congrFun hA.eq j) i
    simpa [Matrix.conjTranspose_apply] using h1.symm
  constructor
  · have hplus : star (ei + ej) ⬝ᵥ A *ᵥ (ei + ej) = A i i + A i j + A j i + A j j := by
      simp only [star_add, hstar_e, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
        ei, ej, hdot_single]
      ring
    have hminus : star (ei - ej) ⬝ᵥ A *ᵥ (ei - ej) = A i i - A i j - A j i + A j j := by
      simp only [star_sub, hstar_e, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        ei, ej, hdot_single]
      ring
    simp only [quadFormCLM_apply, hplus, hminus, hsym, Complex.star_def,
      Complex.add_re, Complex.sub_re, Complex.conj_re]
    ring
  · have hminus : star (ei - Complex.I • ej) ⬝ᵥ A *ᵥ (ei - Complex.I • ej) =
        A i i - Complex.I * A i j + Complex.I * A j i + A j j := by
      have hstar : star (ei - Complex.I • ej) = ei + Complex.I • ej := by
        ext k
        simp only [Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
          star_sub, star_mul', Complex.star_def, Complex.conj_I]
        have hi : (starRingEnd ℂ) (ei k) = ei k := congrFun (hstar_e i) k
        have hj : (starRingEnd ℂ) (ej k) = ej k := congrFun (hstar_e j) k
        rw [hi, hj]
        ring
      rw [hstar]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, ei, ej, hdot_single]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(A j j) * hI
    have hplus : star (ei + Complex.I • ej) ⬝ᵥ A *ᵥ (ei + Complex.I • ej) =
        A i i + Complex.I * A i j - Complex.I * A j i + A j j := by
      have hstar : star (ei + Complex.I • ej) = ei - Complex.I • ej := by
        ext k
        simp only [Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          star_add, star_mul', Complex.star_def, Complex.conj_I]
        have hi : (starRingEnd ℂ) (ei k) = ei k := congrFun (hstar_e i) k
        have hj : (starRingEnd ℂ) (ej k) = ej k := congrFun (hstar_e j) k
        rw [hi, hj]
        ring
      rw [hstar]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, ei, ej, hdot_single]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(A j j) * hI
    simp only [quadFormCLM_apply, hminus, hplus, hsym, Complex.star_def,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring

/-- Real-valued BV helper: `BoundedVariationOn` is closed under subtraction and scalar mult. -/
private theorem bv_const_mul_sub {f g : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => c * (f t - g t)) s := by
  have hsub : BoundedVariationOn (fun t => f t - g t) s := by
    change eVariationOn (fun t => f t - g t) s ≠ ⊤
    have hle : eVariationOn (fun t => f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
      refine iSup_le fun ⟨N, u, hu, hus⟩ => ?_
      have hterm : ∀ k ∈ Finset.range N,
          edist (f (u (k + 1)) - g (u (k + 1))) (f (u k) - g (u k)) ≤
            edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k)) := by
        intro k _
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.dist_eq]
        have h1 : f (u (k + 1)) - g (u (k + 1)) - (f (u k) - g (u k)) =
            (f (u (k + 1)) - f (u k)) - (g (u (k + 1)) - g (u k)) := by ring
        rw [h1]
        exact abs_sub _ _
      calc
        ∑ k ∈ Finset.range N, edist (f (u (k + 1)) - g (u (k + 1))) (f (u k) - g (u k))
          ≤ ∑ k ∈ Finset.range N,
              (edist (f (u (k + 1))) (f (u k)) + edist (g (u (k + 1))) (g (u k))) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range N, edist (f (u (k + 1))) (f (u k))) +
              ∑ k ∈ Finset.range N, edist (g (u (k + 1))) (g (u k)) := Finset.sum_add_distrib
        _ ≤ eVariationOn f s + eVariationOn g s :=
            add_le_add (eVariationOn.sum_le (f := f) hu hus)
              (eVariationOn.sum_le (f := g) hu hus)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) hle
  have hlip : LipschitzWith ⟨|c|, abs_nonneg c⟩ (fun x : ℝ => c * x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq, ← mul_sub, abs_mul]
      exact le_rfl
  exact hlip.comp_boundedVariationOn hsub

/-- Helper: transitivity for ordered non-overlapping intervals `r k < s k ≤ r (k + 1)`. -/
private theorem ordered_interval_le' {K : ℕ} {r s : Fin K → ℝ}
    (hlt : ∀ k, r k < s k) (hord : ∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩)
    {a b : Fin K} (hab : a < b) : s a ≤ r b := by
  have hab' : a.1 < b.1 := hab
  have hstep : ∀ d : ℕ, (hd : a.1 + 1 + d < K) → s a ≤ r ⟨a.1 + 1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact hord a hd
    | succ d ih =>
      intro hd
      have hd0 : a.1 + 1 + d < K := by omega
      have h3 : s ⟨a.1 + 1 + d, hd0⟩ ≤ r ⟨a.1 + 1 + (d + 1), hd⟩ :=
        hord ⟨a.1 + 1 + d, hd0⟩ hd
      linarith [ih hd0, hlt ⟨a.1 + 1 + d, hd0⟩, h3]
  have hdiff : b = ⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hdiff]
  exact hstep (b.1 - a.1 - 1) (by omega)

/-! ### Theorem 2.4: Matrix-valued AUC equivalence (`matrixAUC_tfae`) -/

/-- Theorem 2.4 (`thm:AUC_matrix`): Five-way equivalence characterizing Hermitian matrix-valued
absolutely upper semicontinuous functions on `[t₀, t₁]`. -/
theorem matrixAUC_tfae {n : ℕ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian) :
    List.TFAE [
      ∀ x : Fin n → ℂ, IsRealAUC t₀ t₁ (fun t => quadStorage Q t x),
      ∀ ε > 0, ∃ δ > 0, ∀ (K : ℕ) (r s : Fin K → ℝ),
        (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) →
        (∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩) →
        (∑ k, (s k - r k)) < δ →
        (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ k, (Q (s k) - Q (r k))).PosDef,
      IsMatrixAUC t₀ t₁ Q,
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
        IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
        ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, deriv Q t,
      BoundedVariationOn Q (Icc t₀ t₁) ∧
        IsWeaklyDecreasing (Icc t₀ t₁) (fun t => Q t - ∫ s in t₀..t, deriv Q s)
    ] := by
  tfae_have 5 → 4 := by
    rintro ⟨hQ_bv, hQs_dec⟩
    obtain ⟨_, _, _, hdiff, hint, _, _, _, _⟩ := bv_lebesgue_splitting_hermitian h hH hQ_bv
    have hint_iv : IntervalIntegrable (deriv Q) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
    rw [isWeaklyDecreasing_iff] at hQs_dec
    refine ⟨hdiff, hint, fun r hr s hs hrs => ?_⟩
    have hanti : Q s - ∫ u in t₀..s, deriv Q u ≤ Q r - ∫ u in t₀..r, deriv Q u :=
      hQs_dec.2 hr hs hrs
    have hsplit : (∫ u in t₀..r, deriv Q u) + (∫ u in r..s, deriv Q u) =
        ∫ u in t₀..s, deriv Q u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_iv.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le h]; exact Icc_subset_Icc_right hr.2))
        (hint_iv.mono_set (by rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2))
    rw [Matrix.le_iff] at hanti ⊢
    have heq : (∫ u in r..s, deriv Q u) - (Q s - Q r) =
        (Q r - ∫ u in t₀..r, deriv Q u) - (Q s - ∫ u in t₀..s, deriv Q u) := by
      rw [← hsplit]; abel
    rwa [heq]
  tfae_have 4 → 3 := by
    rintro ⟨hdiff, hint, hle⟩
    rw [isMatrixAUC_iff]
    refine ⟨hH, ?_⟩
    -- Take the Hermitian part of `deriv Q` so it is pointwise Hermitian everywhere
    let G : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (1 / 2 : ℂ) • (deriv Q t + (deriv Q t)ᴴ)
    have hG_H : ∀ t ∈ Icc t₀ t₁, (G t).IsHermitian := by
      intro t _
      change ((1 / 2 : ℂ) • (deriv Q t + (deriv Q t)ᴴ))ᴴ =
        (1 / 2 : ℂ) • (deriv Q t + (deriv Q t)ᴴ)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
      congr 1
      simp
    have hIoo : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioo t₀ t₁ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hnull : volume ({t₀, t₁} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      have hae : ∀ᵐ t ∂volume, t ∉ ({t₀, t₁} : Set ℝ) := by
        rw [ae_iff, show {a : ℝ | ¬ a ∉ ({t₀, t₁} : Set ℝ)} = ({t₀, t₁} : Set ℝ) by
          ext x; exact not_not]
        exact hnull
      filter_upwards [hae] with t ht hmem
      exact ⟨lt_of_le_of_ne hmem.1 fun h1 => ht (Or.inl h1.symm),
        lt_of_le_of_ne hmem.2 fun h1 => ht (Or.inr (Set.mem_singleton_iff.mpr h1))⟩
    have hG_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), G t = deriv Q t := by
      filter_upwards [hdiff, hIoo] with t hd ht
      have hdtH : (deriv Q t).IsHermitian := isHermitian_deriv_of_mem_Ioo hH ht hd
      dsimp only [G]
      rw [hdtH.eq, ← two_smul ℂ (deriv Q t), smul_smul]
      norm_num
    refine ⟨G, hG_H, hint.congr_fun_ae (hG_ae.mono fun _ ht => ht.symm), fun r hr s hs hrs => ?_⟩
    have hint_eq : ∫ t in r..s, G t = ∫ t in r..s, deriv Q t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hG_ae
      filter_upwards [hG_ae] with t ht hmem
      rw [uIoc_of_le hrs] at hmem
      exact ht ⟨hr.1.trans hmem.1.le, hmem.2.trans hs.2⟩
    rw [hint_eq]
    exact hle r hr s hs hrs
  tfae_have 3 → 2 := by
    intro hauc ε hε
    rw [isMatrixAUC_iff] at hauc
    obtain ⟨_, G, hG_H, hG_int, hle⟩ := hauc
    have hG_iv : IntervalIntegrable G volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hG_int
    let Gint : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => ∫ u in t₀..t, G u
    have hGint_ac : AbsolutelyContinuousOnInterval Gint t₀ t₁ :=
      hG_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    obtain ⟨δ, hδ, hGint_ed⟩ := (absolutelyContinuousOnInterval_iff Gint t₀ t₁).mp hGint_ac ε hε
    refine ⟨δ, hδ, fun K r s hrs hord hlen => ?_⟩
    let E : ℕ × (ℕ → ℝ × ℝ) :=
      (K, fun i => if hi : i < K then (r ⟨i, hi⟩, s ⟨i, hi⟩) else (t₀, t₀))
    have hE_disj : E ∈ AbsolutelyContinuousOnInterval.disjWithin t₀ t₁ := by
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < K := Finset.mem_range.mp hi
        simp only [E, hi', ↓reduceDIte, uIcc_of_le h]
        exact ⟨(hrs ⟨i, hi'⟩).1, (hrs ⟨i, hi'⟩).2.1⟩
      · intro i hi j hj hij
        have hi' : i < K := Finset.mem_range.mp hi
        have hj' : j < K := Finset.mem_range.mp hj
        change Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2)
        simp only [E, hi', hj', ↓reduceDIte]
        rw [uIoc_of_le (hrs ⟨i, hi'⟩).2.2.le, uIoc_of_le (hrs ⟨j, hj'⟩).2.2.le, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h1 := ordered_interval_le' (fun k => (hrs k).2.2) hord
            (a := ⟨i, hi'⟩) (b := ⟨j, hj'⟩) (Fin.mk_lt_mk.mpr hlt)
          linarith [hxi.2, hxj.1, h1]
        · have h1 := ordered_interval_le' (fun k => (hrs k).2.2) hord
            (a := ⟨j, hj'⟩) (b := ⟨i, hi'⟩) (Fin.mk_lt_mk.mpr hgt)
          linarith [hxj.2, hxi.1, h1]
    have hE_len : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 = ∑ k : Fin K, (s k - r k) := by
      rw [show E.1 = K from rfl, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [E, k.2, ↓reduceDIte, Real.dist_eq, Fin.eta]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hrs k).2.2.le)]
    have hGint_lt := hGint_ed E hE_disj (hE_len.symm ▸ hlen)
    let H : Matrix (Fin n) (Fin n) ℂ := ∑ k : Fin K, (Gint (s k) - Gint (r k))
    have hGint_diff : ∀ k : Fin K, Gint (s k) - Gint (r k) = ∫ u in r k..s k, G u := fun k => by
      have hsplit : (∫ u in t₀..r k, G u) + (∫ u in r k..s k, G u) = ∫ u in t₀..s k, G u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hG_iv.mono_set (by
            rw [uIcc_of_le (hrs k).1.1, uIcc_of_le h]; exact Icc_subset_Icc_right (hrs k).1.2))
          (hG_iv.mono_set (by
            rw [uIcc_of_le (hrs k).2.2.le, uIcc_of_le h]
            exact Icc_subset_Icc (hrs k).1.1 (hrs k).2.1.2))
      dsimp only [Gint]
      rw [← hsplit, add_sub_cancel_left]
    have hH_Herm : H.IsHermitian := by
      refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ => M.IsHermitian)
        (fun _ _ ha hb => ha.add hb) Matrix.isHermitian_zero fun k _ => ?_
      rw [hGint_diff k]
      refine isHermitian_intervalIntegral
        (hG_iv.mono_set (by
          rw [uIcc_of_le (hrs k).2.2.le, uIcc_of_le h]
          exact Icc_subset_Icc (hrs k).1.1 (hrs k).2.1.2))
        (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le (hrs k).2.2.le] at ht
      exact hG_H t ⟨(hrs k).1.1.trans ht.1.le, ht.2.trans (hrs k).2.1.2⟩
    have hH_norm : ‖H‖ < ε := by
      have htri : ‖H‖ ≤ ∑ k : Fin K, ‖Gint (s k) - Gint (r k)‖ := norm_sum_le _ _
      have hsum_eq : ∑ k : Fin K, ‖Gint (s k) - Gint (r k)‖ =
          ∑ i ∈ Finset.range E.1, dist (Gint (E.2 i).1) (Gint (E.2 i).2) := by
        rw [show E.1 = K from rfl, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [E, k.2, ↓reduceDIte, dist_eq_norm, Fin.eta]
        rw [norm_sub_rev]
      linarith
    have hpos_H : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).PosDef :=
      posDef_smul_one_sub_of_l2_opNorm_lt hH_Herm hH_norm
    have hpsd_diff : (H - ∑ k : Fin K, (Q (s k) - Q (r k))).PosSemidef := by
      have heq : H - ∑ k : Fin K, (Q (s k) - Q (r k)) =
          ∑ k : Fin K, ((∫ u in r k..s k, G u) - (Q (s k) - Q (r k))) := by
        dsimp only [H]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hGint_diff k]
      rw [heq]
      refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun k _ => ?_
      exact (Matrix.le_iff.mp (hle (r k) (hrs k).1 (s k) (hrs k).2.1 (hrs k).2.2.le))
    have hdecomp : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        ∑ k : Fin K, (Q (s k) - Q (r k))) =
        (((ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H) +
          (H - ∑ k : Fin K, (Q (s k) - Q (r k))) := by abel
    rw [hdecomp]
    exact hpos_H.add_posSemidef hpsd_diff
  tfae_have 2 → 1 := by
    intro h2 x
    refine ((realAUC_tfae h (fun t => quadStorage Q t x)).out 1 2).mp fun ε hε => ?_
    by_cases hx : x = 0
    · refine ⟨1, zero_lt_one, fun K r s _ _ _ => ?_⟩
      simp [hx, hε]
    · let v : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm x
      have hv_ne : v ≠ 0 := fun hv0 => hx (by
        have := congrArg (EuclideanSpace.equiv (Fin n) ℂ) hv0
        simpa [v] using this)
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      obtain ⟨δ, hδ, hM⟩ := h2 (2 * ε / ‖v‖ ^ 2) (by positivity)
      refine ⟨δ, hδ, fun K r s hrs hord hlen => ?_⟩
      have hpd := hM K r s hrs hord hlen
      have hpos_c : 0 < star x ⬝ᵥ
          ((((2 * ε / ‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            ∑ k : Fin K, (Q (s k) - Q (r k))) *ᵥ x) :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hx
      have hpos_re : 0 < (star x ⬝ᵥ
          ((((2 * ε / ‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            ∑ k : Fin K, (Q (s k) - Q (r k))) *ᵥ x)).re :=
        (RCLike.pos_iff.mp hpos_c).1
      have hsum_quad :
          (star x ⬝ᵥ ((∑ k : Fin K, (Q (s k) - Q (r k))) *ᵥ x)).re =
            2 * ∑ k : Fin K, (quadStorage Q (s k) x - quadStorage Q (r k) x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [quadStorage_apply, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        ring
      have hone_re : (star x ⬝ᵥ
          ((((2 * ε / ‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x)).re = 2 * ε := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          star_dotProduct_self_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
        have hvne : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hv_pos
        change 2 * ε / ‖v‖ ^ 2 * ‖v‖ ^ 2 = 2 * ε
        field_simp [hvne]
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hone_re, hsum_quad] at hpos_re
      linarith
  tfae_have 1 → 5 := by
    intro h1
    have hbv : BoundedVariationOn Q (Icc t₀ t₁) := by
      rw [boundedVariationOn_matrix_iff_entries]
      intro i j
      rw [boundedVariationOn_complex_iff]
      let ei : Fin n → ℂ := Pi.single i (1 : ℂ)
      let ej : Fin n → ℂ := Pi.single j (1 : ℂ)
      have hbv_re : BoundedVariationOn
          (fun t => (1 / 2 : ℝ) * (quadStorage Q t (ei + ej) - quadStorage Q t (ei - ej)))
          (Icc t₀ t₁) :=
        bv_const_mul_sub (1 / 2 : ℝ) ((h1 (ei + ej)).boundedVariationOn h)
          ((h1 (ei - ej)).boundedVariationOn h)
      have hbv_im : BoundedVariationOn
          (fun t => (1 / 2 : ℝ) *
            (quadStorage Q t (ei - Complex.I • ej) - quadStorage Q t (ei + Complex.I • ej)))
          (Icc t₀ t₁) :=
        bv_const_mul_sub (1 / 2 : ℝ) ((h1 (ei - Complex.I • ej)).boundedVariationOn h)
          ((h1 (ei + Complex.I • ej)).boundedVariationOn h)
      constructor
      · have hcongr : Set.EqOn (fun t => (Q t i j).re)
            (fun t => (1 / 2 : ℝ) * (quadStorage Q t (ei + ej) - quadStorage Q t (ei - ej)))
            (Icc t₀ t₁) := fun t ht => by
          simpa only [quadStorage_apply, quadFormCLM_apply] using
            (hermitian_entry_polarization (hH t ht) i j).1
        change eVariationOn (fun t => (Q t i j).re) (Icc t₀ t₁) ≠ ⊤
        rw [eVariationOn.congr hcongr]
        exact hbv_re
      · have hcongr : Set.EqOn (fun t => (Q t i j).im)
            (fun t => (1 / 2 : ℝ) *
              (quadStorage Q t (ei - Complex.I • ej) - quadStorage Q t (ei + Complex.I • ej)))
            (Icc t₀ t₁) := fun t ht => by
          simpa only [quadStorage_apply, quadFormCLM_apply] using
            (hermitian_entry_polarization (hH t ht) i j).2
        change eVariationOn (fun t => (Q t i j).im) (Icc t₀ t₁) ≠ ⊤
        rw [eVariationOn.congr hcongr]
        exact hbv_im
    refine ⟨hbv, ?_⟩
    obtain ⟨_, _, _, hdiff, hint, _, _, hQs_H, _⟩ := bv_lebesgue_splitting_hermitian h hH hbv
    have hint_iv : IntervalIntegrable (deriv Q) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
    rw [isWeaklyDecreasing_iff]
    refine ⟨hQs_H, fun r hr s hs hrs => ?_⟩
    rw [isHermitian_le_iff_quadForm (hQs_H s hs) (hQs_H r hr)]
    intro x
    have hderiv_quad : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        deriv (fun u => quadStorage Q u x) t = quadFormCLM x (deriv Q t) := by
      have hfun_eq : (fun u => quadStorage Q u x) = fun u => quadFormCLM x (Q u) := by
        ext u; rw [quadStorage_apply, quadFormCLM_apply]
      rw [hfun_eq]
      filter_upwards [hdiff] with t hdt
      exact ((quadFormCLM x).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt).deriv
    have hquad_eq : ∀ t ∈ Icc t₀ t₁,
        quadFormCLM x (Q t - ∫ u in t₀..t, deriv Q u) =
          quadStorage Q t x - ∫ u in t₀..t, deriv (fun v => quadStorage Q v x) u := by
      intro t ht
      rw [map_sub, quadFormCLM_apply]
      have hcomm : quadFormCLM x (∫ u in t₀..t, deriv Q u) =
          ∫ u in t₀..t, quadFormCLM x (deriv Q u) :=
        ((quadFormCLM x).intervalIntegral_comp_comm
          (hint_iv.mono_set (by
            rw [uIcc_of_le ht.1, uIcc_of_le h]; exact Icc_subset_Icc_right ht.2))).symm
      have hcongr : ∫ u in t₀..t, quadFormCLM x (deriv Q u) =
          ∫ u in t₀..t, deriv (fun v => quadStorage Q v x) u := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hderiv_quad
        filter_upwards [hderiv_quad] with u hu hmem
        rw [uIoc_of_le ht.1] at hmem
        exact (hu ⟨hmem.1.le, hmem.2.trans ht.2⟩).symm
      rw [hcomm, hcongr, quadStorage_apply]
    rw [hquad_eq s hs, hquad_eq r hr]
    exact (h1 x).antitoneOn_singularPart h hr hs hrs
  tfae_finish

/-! ### Convenience projections from `IsMatrixAUC` via `matrixAUC_tfae` -/

theorem IsMatrixAUC.isHermitian {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ : IsMatrixAUC t₀ t₁ Q) : ∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian :=
  (isMatrixAUC_iff.mp hQ).1

theorem IsMatrixAUC.boundedVariationOn {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) : BoundedVariationOn Q (Icc t₀ t₁) := by
  have h5 : BoundedVariationOn Q (Icc t₀ t₁) ∧
      IsWeaklyDecreasing (Icc t₀ t₁) (fun t => Q t - ∫ s in t₀..t, deriv Q s) :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 5).mp hQ
  exact h5.1

theorem IsMatrixAUC.weaklyDecreasing_singularPart {n : ℕ} {t₀ t₁ : ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) :
    IsWeaklyDecreasing (Icc t₀ t₁) (fun t => Q t - ∫ s in t₀..t, deriv Q s) := by
  have h5 : BoundedVariationOn Q (Icc t₀ t₁) ∧
      IsWeaklyDecreasing (Icc t₀ t₁) (fun t => Q t - ∫ s in t₀..t, deriv Q s) :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 5).mp hQ
  exact h5.2

theorem IsMatrixAUC.ae_differentiableAt {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t := by
  have h4 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
      IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, deriv Q t :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 4).mp hQ
  exact h4.1

theorem IsMatrixAUC.integrableOn_deriv {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) :
    IntegrableOn (deriv Q) (Icc t₀ t₁) volume := by
  have h4 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
      IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, deriv Q t :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 4).mp hQ
  exact h4.2.1

theorem IsMatrixAUC.sub_le_integral_deriv {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) {r s : ℝ} (hr : r ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁)
    (hrs : r ≤ s) : Q s - Q r ≤ ∫ t in r..s, deriv Q t := by
  have h4 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
      IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, deriv Q t :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 4).mp hQ
  exact h4.2.2 r hr s hs hrs

theorem IsMatrixAUC.quadStorage_isRealAUC {n : ℕ} {t₀ t₁ : ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h : t₀ ≤ t₁) (hQ : IsMatrixAUC t₀ t₁ Q) (x : Fin n → ℂ) :
    IsRealAUC t₀ t₁ (fun t => quadStorage Q t x) := by
  have h1 : ∀ x : Fin n → ℂ, IsRealAUC t₀ t₁ (fun t => quadStorage Q t x) :=
    ((matrixAUC_tfae h hQ.isHermitian).out 3 1).mp hQ
  exact h1 x

/-! ### Inclusion chains (§2.3, L456–462) -/

/-- Inclusion `W^{1,1}([t₀, t₁], H_n) ⊆ AUC([t₀, t₁], H_n)`. -/
theorem W11_imp_matrixAUC {n : ℕ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian)
    (hQ : AbsolutelyContinuousOnInterval Q t₀ t₁) : IsMatrixAUC t₀ t₁ Q := by
  have hbv : BoundedVariationOn Q (Icc t₀ t₁) := W11_subset_BV h hQ
  have h4 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
      IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → Q s - Q r ≤ ∫ t in r..s, deriv Q t := by
    refine ⟨bv_ae_differentiableAt_Icc h hbv, bv_integrableOn_deriv_matrix h hbv,
      fun r hr s hs hrs => ?_⟩
    have hsub : ∫ t in r..s, deriv Q t = Q s - Q r := by
      have hmono : uIcc r s ⊆ uIcc t₀ t₁ := by
        rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2
      exact (hQ.mono hmono).integral_deriv_eq_sub_of_finiteDimensional
    rw [hsub]
  exact ((matrixAUC_tfae h hH).out 4 3).mp h4

/-- Inclusion `AUC([t₀, t₁], H_n) ⊆ BV([t₀, t₁], H_n)`. -/
theorem matrixAUC_imp_BV {n : ℕ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUC t₀ t₁ Q) :
    BoundedVariationOn Q (Icc t₀ t₁) :=
  hQ.boundedVariationOn h

/-- Inclusion `AUC([t₀, t₁], H_n) ⊆ L^∞([t₀, t₁], H_n)`. -/
theorem matrixAUC_imp_memLp_top {n : ℕ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUC t₀ t₁ Q) :
    MemLp Q ⊤ (volume.restrict (Icc t₀ t₁)) :=
  BV_subset_Linfty h (hQ.boundedVariationOn h)

/-- Local inclusion `W^{1,1}_loc(T, H_n) ⊆ AUC_loc(T, H_n)`. -/
theorem W11Loc_imp_matrixAUCLoc {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ t ∈ T, (Q t).IsHermitian)
    (hQ : LocallyAbsolutelyContinuousOn Q T) : IsMatrixAUCLoc T Q := by
  rw [isMatrixAUCLoc_iff]
  refine ⟨hH, fun t₀ ht₀ t₁ ht₁ h => ?_⟩
  have hsub : Icc t₀ t₁ ⊆ T := hT.Icc_subset ht₀ ht₁
  exact W11_imp_matrixAUC h (fun t ht => hH t (hsub ht))
    ((locallyAbsolutelyContinuousOn_iff.mp hQ) h hsub)

/-- Local inclusion `AUC_loc(T, H_n) ⊆ BV_loc(T, H_n)`. -/
theorem matrixAUCLoc_imp_locallyBV {n : ℕ} {T : Set ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUCLoc T Q) :
    LocallyBoundedVariationOn Q T := by
  intro a b ha hb
  by_cases hab : a ≤ b
  · have hauc : IsMatrixAUC a b Q := (isMatrixAUCLoc_iff.mp hQ).2 a ha b hb hab
    exact (hauc.boundedVariationOn hab).mono inter_subset_right
  · have hemp : T ∩ Icc a b = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro _ hx; linarith
    rw [hemp]
    exact BoundedVariationOn.of_subsingleton subsingleton_empty

/-- Local inclusion `AUC_loc(T, H_n) ⊆ L^∞_loc(T, H_n)`. -/
theorem matrixAUCLoc_imp_memLpLoc_top {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUCLoc T Q) :
    TauCeti.MemLpLocReal ⊤ T Q := by
  rw [TauCeti.memLpLocReal_iff]
  intro K hKT hK
  obtain ⟨a, b, ha, hb, hab, hKab⟩ := hT.exists_Icc_superset_compact hK hKT
  have hauc : IsMatrixAUC a b Q := (isMatrixAUCLoc_iff.mp hQ).2 a ha b hb hab
  exact (matrixAUC_imp_memLp_top hab hauc).mono_measure (Measure.restrict_mono hKab le_rfl)

/-! ### Example 2.6 (matrix): Cantor and reverse Cantor matrix functions -/

/-- Example 2.6 (matrix, part 1): For `n ≥ 1`, `c(t) I_n` is positive semidefinite and BV on
`[0, 1]`, but not AUC on `[0, 1]`. -/
theorem cantorMatrix_BV_not_AUC {n : ℕ} (hn : 0 < n) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ :=
      fun t => ((TauCeti.cantorFunction t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    (∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosSemidef) ∧
      BoundedVariationOn Q (Icc (0 : ℝ) 1) ∧
      ¬ IsMatrixAUC 0 1 Q := by
  intro Q
  refine ⟨fun t _ => ?_, ?_, fun hauc => ?_⟩
  · have hnn : 0 ≤ TauCeti.cantorFunction t := TauCeti.cantorFunction_nonneg t
    have hH : (Q t).IsHermitian := by
      dsimp only [Q]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    rw [isHermitian_posSemidef_iff_re hH]
    intro x
    simp only [Q, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hnn (sq_nonneg _)
  · have hlip : LipschitzWith 1 (fun r : ℝ =>
        ((r : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_smul, ← Complex.ofReal_sub,
          norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) Matrix.l2_opNorm_one_le
    exact hlip.comp_boundedVariationOn cantor_mem_BV_not_AUC.1
  · let e0 : Fin n → ℂ := Pi.single ⟨0, hn⟩ (1 : ℂ)
    have hq := hauc.quadStorage_isRealAUC (by norm_num) e0
    have hq_eq : (fun t => quadStorage Q t e0) =
        fun t => (1 / 2 : ℝ) * TauCeti.cantorFunction t := by
      ext t
      simp only [quadStorage_apply, Q, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, e0]
      have hdot : star (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ)) ⬝ᵥ
          Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot, mul_one, Complex.ofReal_re]
    rw [hq_eq, isRealAUC_iff] at hq
    obtain ⟨g, hg_int, hgle⟩ := hq
    have hc_auc : IsRealAUC 0 1 TauCeti.cantorFunction := by
      rw [isRealAUC_iff]
      refine ⟨fun t => 2 * g t, hg_int.const_mul 2, fun r hr s hs hrs => ?_⟩
      rw [intervalIntegral.integral_const_mul]
      linarith [hgle r hr s hs hrs]
    exact cantor_mem_BV_not_AUC.2 hc_auc

/-- Example 2.6 (matrix, part 2): For `n ≥ 1`, `c(1 - t) I_n` is positive semidefinite and AUC on
`[0, 1]`, but not in `W^{1,1}([0, 1])`. -/
theorem reverseCantorMatrix_AUC_not_W11 {n : ℕ} (hn : 0 < n) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ :=
      fun t => ((reverseCantor t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    (∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosSemidef) ∧
      IsMatrixAUC 0 1 Q ∧
      ¬ AbsolutelyContinuousOnInterval Q 0 1 := by
  intro Q
  have hH : ∀ t, (Q t).IsHermitian := fun t => by
    dsimp only [Q]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  refine ⟨fun t _ => ?_, ?_, fun hac => ?_⟩
  · rw [isHermitian_posSemidef_iff_re (hH t)]
    intro x
    simp only [Q, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re,
      reverseCantor_apply]
    exact mul_nonneg (TauCeti.cantorFunction_nonneg _) (sq_nonneg _)
  · rw [isMatrixAUC_iff]
    refine ⟨fun t _ => hH t, fun _ => 0, fun _ _ => Matrix.isHermitian_zero, integrableOn_zero,
      fun r _ s _ hrs => ?_⟩
    rw [intervalIntegral.integral_zero, Matrix.le_iff, zero_sub, neg_sub]
    rw [isHermitian_posSemidef_iff_re ((hH r).sub (hH s))]
    intro x
    have hanti : reverseCantor s ≤ reverseCantor r := by
      rw [reverseCantor_apply, reverseCantor_apply]
      exact TauCeti.monotone_cantorFunction (by linarith)
    simp only [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖]
  · have hlip : LipschitzWith 1 (fun A : Matrix (Fin n) (Fin n) ℂ => (A ⟨0, hn⟩ ⟨0, hn⟩).re) :=
      LipschitzWith.of_dist_le_mul fun A B => by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
        calc
          |(A ⟨0, hn⟩ ⟨0, hn⟩).re - (B ⟨0, hn⟩ ⟨0, hn⟩).re|
            = |((A - B) ⟨0, hn⟩ ⟨0, hn⟩).re| := rfl
          _ ≤ ‖(A - B) ⟨0, hn⟩ ⟨0, hn⟩‖ := Complex.abs_re_le_norm _
          _ ≤ ‖A - B‖ := Matrix.norm_apply_le_l2_opNorm (A - B) ⟨0, hn⟩ ⟨0, hn⟩
    have hrc_ac : AbsolutelyContinuousOnInterval reverseCantor 0 1 := by
      have hcomp := hlip.comp_absolutelyContinuousOnInterval hac
      refine hcomp.congr fun t _ => ?_
      simp [Q]
    exact reverseCantor_mem_AUC_not_W11.2 hrc_ac

/-! ### Lemma 2.7: One-sided limits and jump inequalities (`lem:AUC_jumps`) -/

/-- Lemma 2.7 (existence): Every `Q ∈ AUC_loc(T, H_n)` admits finite left and right limits at
every point `t₀ ∈ T`. -/
theorem auc_exists_leftLim_rightLim {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUCLoc T Q) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ,
      Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus) ∧ Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus) := by
  obtain ⟨a, b, hat, htb, habT⟩ := hT.exists_Icc_mem_nhds ht₀
  have hauc : IsMatrixAUC a b Q :=
    (isMatrixAUCLoc_iff.mp hQ).2 a (habT ⟨le_rfl, (hat.trans htb).le⟩) b
      (habT ⟨(hat.trans htb).le, le_rfl⟩) (hat.trans htb).le
  have hbv : BoundedVariationOn Q (Icc a b) := hauc.boundedVariationOn (hat.trans htb).le
  obtain ⟨Q_minus, hminus⟩ := hbv.exists_tendsto_left t₀
  obtain ⟨Q_plus, hplus⟩ := hbv.exists_tendsto_right t₀
  have hIcc_nhds : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds hat htb
  have hnhds_left : 𝓝[Icc a b ∩ Iio t₀] t₀ = 𝓝[<] t₀ := by
    rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hIcc_nhds)]
  have hnhds_right : 𝓝[Icc a b ∩ Ioi t₀] t₀ = 𝓝[>] t₀ := by
    rw [nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hIcc_nhds)]
  rw [hnhds_left] at hminus
  rw [hnhds_right] at hplus
  exact ⟨Q_minus, Q_plus, hminus, hplus⟩

/-- Lemma 2.7 (`lem:AUC_jumps`): For `Q ∈ AUC_loc(T, H_n)`, the left and right limits at every
`t₀ ∈ T` are Hermitian and satisfy `Q(t₀⁺) ≤ Q(t₀) ≤ Q(t₀⁻)`. -/
theorem auc_jumps {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUCLoc T Q) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus))
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    Q_minus.IsHermitian ∧ Q_plus.IsHermitian ∧ Q_plus ≤ Q t₀ ∧ Q t₀ ≤ Q_minus := by
  obtain ⟨a, b, hat, htb, habT⟩ := hT.exists_Icc_mem_nhds ht₀
  have hab : a ≤ b := (hat.trans htb).le
  have hauc : IsMatrixAUC a b Q :=
    (isMatrixAUCLoc_iff.mp hQ).2 a (habT ⟨le_rfl, hab⟩) b (habT ⟨hab, le_rfl⟩) hab
  have hH_T := (isMatrixAUCLoc_iff.mp hQ).1
  have hQ_minus_H : Q_minus.IsHermitian := by
    have hconj : Tendsto (fun t => (Q t)ᴴ) (𝓝[<] t₀) (𝓝 Q_minusᴴ) := by
      simpa [Function.comp_def, conjTransposeCLM_apply] using
        ((conjTransposeCLM n).continuous.tendsto Q_minus).comp hminus
    have hev : (fun t => (Q t)ᴴ) =ᶠ[𝓝[<] t₀] Q := by
      filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht₀)] with t ht
      exact hH_T t ht
    exact tendsto_nhds_unique hconj (hminus.congr' hev.symm)
  have hQ_plus_H : Q_plus.IsHermitian := by
    have hconj : Tendsto (fun t => (Q t)ᴴ) (𝓝[>] t₀) (𝓝 Q_plusᴴ) := by
      simpa [Function.comp_def, conjTransposeCLM_apply] using
        ((conjTransposeCLM n).continuous.tendsto Q_plus).comp hplus
    have hev : (fun t => (Q t)ᴴ) =ᶠ[𝓝[>] t₀] Q := by
      filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht₀)] with t ht
      exact hH_T t ht
    exact tendsto_nhds_unique hconj (hplus.congr' hev.symm)
  let Q_a : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => ∫ s in a..t, deriv Q s
  let Q_s : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Q t - Q_a t
  have hQa_ac : AbsolutelyContinuousOnInterval Q_a a b :=
    (bv_lebesgue_splitting_hermitian hab hauc.isHermitian (hauc.boundedVariationOn hab)).1
  have hQa_cont : ContinuousAt Q_a t₀ :=
    (hQa_ac.continuousOn.mono (by rw [uIcc_of_le hab])).continuousAt (Icc_mem_nhds hat htb)
  have hQs_dec : AntitoneOn Q_s (Icc a b) :=
    (isWeaklyDecreasing_iff.mp (hauc.weaklyDecreasing_singularPart hab)).2
  have hleft_le : Q t₀ ≤ Q_minus := by
    rw [Matrix.le_iff]
    have htend : Tendsto (fun t => Q_s t - Q_s t₀) (𝓝[<] t₀) (𝓝 (Q_minus - Q t₀)) := by
      have h1 : Tendsto (fun t => Q t - Q t₀) (𝓝[<] t₀) (𝓝 (Q_minus - Q t₀)) :=
        hminus.sub tendsto_const_nhds
      have h2 : Tendsto (fun t => Q_a t - Q_a t₀) (𝓝[<] t₀) (𝓝 0) := by
        simpa [sub_self] using (hQa_cont.tendsto.mono_left nhdsWithin_le_nhds).sub
          (tendsto_const_nhds (x := Q_a t₀))
      have h3 := h1.sub h2
      simp only [sub_zero] at h3
      refine h3.congr fun t => ?_
      dsimp only [Q_s]; abel
    have hmem : ∀ᶠ t in 𝓝[<] t₀, (Q_s t - Q_s t₀).PosSemidef := by
      have hIco : Ico a t₀ ∈ 𝓝[<] t₀ := Ico_mem_nhdsLT hat
      filter_upwards [hIco] with t ht
      exact Matrix.le_iff.mp (hQs_dec ⟨ht.1, ht.2.le.trans htb.le⟩ ⟨hat.le, htb.le⟩ ht.2.le)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hmem
  have hright_le : Q_plus ≤ Q t₀ := by
    rw [Matrix.le_iff]
    have htend : Tendsto (fun t => Q_s t₀ - Q_s t) (𝓝[>] t₀) (𝓝 (Q t₀ - Q_plus)) := by
      have h1 : Tendsto (fun t => Q t₀ - Q t) (𝓝[>] t₀) (𝓝 (Q t₀ - Q_plus)) :=
        tendsto_const_nhds.sub hplus
      have h2 : Tendsto (fun t => Q_a t₀ - Q_a t) (𝓝[>] t₀) (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := Q_a t₀)).sub
          (hQa_cont.tendsto.mono_left nhdsWithin_le_nhds)
      have h3 := h1.sub h2
      simp only [sub_zero] at h3
      refine h3.congr fun t => ?_
      dsimp only [Q_s]; abel
    have hmem : ∀ᶠ t in 𝓝[>] t₀, (Q_s t₀ - Q_s t).PosSemidef := by
      have hIoc : Ioc t₀ b ∈ 𝓝[>] t₀ := Ioc_mem_nhdsGT htb
      filter_upwards [hIoc] with t ht
      exact Matrix.le_iff.mp (hQs_dec ⟨hat.le, htb.le⟩ ⟨hat.le.trans ht.1.le, ht.2⟩ ht.1.le)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hmem
  exact ⟨hQ_minus_H, hQ_plus_H, hright_le, hleft_le⟩

/-- Left limits of a positive semidefinite matrix function on an open interval `T` are
positive semidefinite. -/
theorem auc_leftLim_posSemidef {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hpsd : ∀ t ∈ T, (Q t).PosSemidef)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {Q_minus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus)) : Q_minus.PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hminus ?_
  filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht₀)] with t ht
  exact hpsd t ht

/-- Right limits of a positive semidefinite matrix function on an open interval `T` are
positive semidefinite. -/
theorem auc_rightLim_posSemidef {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hpsd : ∀ t ∈ T, (Q t).PosSemidef)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) : Q_plus.PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hplus ?_
  filter_upwards [nhdsWithin_le_nhds (hT.mem_nhds ht₀)] with t ht
  exact hpsd t ht

/-! ### Lemma 2.8: Congruence invariance (`lem:AUC_congruence`) -/

/-- Lemma 2.8 (`lem:AUC_congruence`): If `Q ∈ AUC([t₀, t₁], H_n)` and
`V ∈ W^{1,1}([t₀, t₁], ℂ^{n×m})`, then `Vᴴ Q V ∈ AUC([t₀, t₁], H_m)`. -/
theorem auc_congruence {n m : ℕ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUC t₀ t₁ Q)
    {V : ℝ → Matrix (Fin n) (Fin m) ℂ} (hV : AbsolutelyContinuousOnInterval V t₀ t₁) :
    IsMatrixAUC t₀ t₁ (fun t => (V t)ᴴ * Q t * V t) := by
  have hQt_H : ∀ t ∈ Icc t₀ t₁, ((V t)ᴴ * Q t * V t).IsHermitian := fun t ht => by
    change ((V t)ᴴ * Q t * V t)ᴴ = (V t)ᴴ * Q t * V t
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hQ.isHermitian t ht).eq, Matrix.mul_assoc]
  obtain ⟨CQ, hCQ_nn, hCQ⟩ := bv_exists_norm_le_on_Icc h (hQ.boundedVariationOn h)
  obtain ⟨CV, hCV_nn, hCV⟩ := bv_exists_norm_le_on_Icc h (W11_subset_BV h hV)
  have hdQ_int : IntegrableOn (deriv Q) (Icc t₀ t₁) volume := hQ.integrableOn_deriv h
  have hdV_int : IntegrableOn (deriv V) (Icc t₀ t₁) volume :=
    bv_integrableOn_deriv_matrix h (W11_subset_BV h hV)
  have hdQ_iv : IntervalIntegrable (deriv Q) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hdQ_int
  have hdV_iv : IntervalIntegrable (deriv V) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hdV_int
  let g : ℝ → ℝ := fun t => CV * (2 * CQ * ‖deriv V t‖ + CV * ‖deriv Q t‖)
  let G : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun t => ((g t : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hg_int : IntegrableOn g (Icc t₀ t₁) volume :=
    ((hdV_int.norm.const_mul (2 * CQ)).add (hdQ_int.norm.const_mul CV)).const_mul CV
  have hG_H : ∀ t ∈ Icc t₀ t₁, (G t).IsHermitian := fun t _ => by
    dsimp only [G]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hG_int : IntegrableOn G (Icc t₀ t₁) volume :=
    (Complex.ofRealCLM.integrable_comp hg_int).smul_const (1 : Matrix (Fin m) (Fin m) ℂ)
  rw [isMatrixAUC_iff]
  refine ⟨hQt_H, G, hG_H, hG_int, fun r hr s hs hrs => ?_⟩
  have hmono : uIcc r s ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2
  have hQ_step : (V s)ᴴ * Q s * V s - (V s)ᴴ * Q r * V s ≤
      (V s)ᴴ * (∫ t in r..s, deriv Q t) * V s := by
    have h1 := Matrix.le_iff.mp (hQ.sub_le_integral_deriv h hr hs hrs)
    have h2 := h1.conjTranspose_mul_mul_same (V s)
    rw [Matrix.le_iff]
    convert h2 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hIntQ_H : (∫ t in r..s, deriv Q t).IsHermitian := by
    have hspl := bv_lebesgue_splitting_hermitian h hQ.isHermitian (hQ.boundedVariationOn h)
    have hdQ_H := hspl.2.2.2.2.2.1
    refine isHermitian_intervalIntegral (hdQ_iv.mono_set hmono) ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hdQ_H
    filter_upwards [hdQ_H] with t ht hmem
    rw [uIoc_of_le hrs] at hmem
    exact ht ⟨hr.1.trans hmem.1.le, hmem.2.trans hs.2⟩
  have hterm1_H : ((V s)ᴴ * (∫ t in r..s, deriv Q t) * V s).IsHermitian := by
    change ((V s)ᴴ * (∫ t in r..s, deriv Q t) * V s)ᴴ =
      (V s)ᴴ * (∫ t in r..s, deriv Q t) * V s
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hIntQ_H.eq, Matrix.mul_assoc]
  have hVsQrVs_H : ((V s)ᴴ * Q r * V s).IsHermitian := by
    change ((V s)ᴴ * Q r * V s)ᴴ = (V s)ᴴ * Q r * V s
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hQ.isHermitian r hr).eq, Matrix.mul_assoc]
  have hterm2_H : ((V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r).IsHermitian :=
    hVsQrVs_H.sub (hQt_H r hr)
  have hnorm1 : ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖ ≤
      CV * (CV * ∫ t in r..s, ‖deriv Q t‖) := by
    have hmul1 := Matrix.l2_opNorm_mul ((V s)ᴴ * ∫ t in r..s, deriv Q t) (V s)
    have hmul2 := Matrix.l2_opNorm_mul (V s)ᴴ (∫ t in r..s, deriv Q t)
    rw [Matrix.l2_opNorm_conjTranspose] at hmul2
    have hint_n : ‖∫ t in r..s, deriv Q t‖ ≤ ∫ t in r..s, ‖deriv Q t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hrs
    have hVs : ‖V s‖ ≤ CV := hCV s hs
    have h1 : ‖(V s)ᴴ * (∫ t in r..s, deriv Q t)‖ ≤ CV * ∫ t in r..s, ‖deriv Q t‖ :=
      hmul2.trans (mul_le_mul hVs hint_n (norm_nonneg _) hCV_nn)
    have h2 : ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖ ≤
        (CV * ∫ t in r..s, ‖deriv Q t‖) * CV :=
      hmul1.trans (mul_le_mul h1 hVs (norm_nonneg _)
        (mul_nonneg hCV_nn (intervalIntegral.integral_nonneg hrs fun _ _ => norm_nonneg _)))
    linarith
  have hnorm2 : ‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ ≤
      CV * (2 * CQ * ∫ t in r..s, ‖deriv V t‖) := by
    have hdecomp : (V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r =
        (V s - V r)ᴴ * Q r * V s + (V r)ᴴ * Q r * (V s - V r) := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hV_sub : V s - V r = ∫ t in r..s, deriv V t :=
      ((hV.mono hmono).integral_deriv_eq_sub_of_finiteDimensional).symm
    have hV_norm : ‖V s - V r‖ ≤ ∫ t in r..s, ‖deriv V t‖ := by
      rw [hV_sub]; exact intervalIntegral.norm_integral_le_integral_norm hrs
    have hA1 : ‖(V s - V r)ᴴ * Q r * V s‖ ≤ (∫ t in r..s, ‖deriv V t‖) * CQ * CV := by
      have h1 := Matrix.l2_opNorm_mul ((V s - V r)ᴴ * Q r) (V s)
      have h2 := Matrix.l2_opNorm_mul (V s - V r)ᴴ (Q r)
      rw [Matrix.l2_opNorm_conjTranspose] at h2
      have h3 : ‖(V s - V r)ᴴ * Q r‖ ≤ (∫ t in r..s, ‖deriv V t‖) * CQ :=
        h2.trans (mul_le_mul hV_norm (hCQ r hr) (norm_nonneg _)
          (intervalIntegral.integral_nonneg hrs fun _ _ => norm_nonneg _))
      exact h1.trans (mul_le_mul h3 (hCV s hs) (norm_nonneg _)
        (mul_nonneg (intervalIntegral.integral_nonneg hrs fun _ _ => norm_nonneg _) hCQ_nn))
    have hA2 : ‖(V r)ᴴ * Q r * (V s - V r)‖ ≤ CV * CQ * (∫ t in r..s, ‖deriv V t‖) := by
      have h1 := Matrix.l2_opNorm_mul ((V r)ᴴ * Q r) (V s - V r)
      have h2 := Matrix.l2_opNorm_mul (V r)ᴴ (Q r)
      rw [Matrix.l2_opNorm_conjTranspose] at h2
      have h3 : ‖(V r)ᴴ * Q r‖ ≤ CV * CQ :=
        h2.trans (mul_le_mul (hCV r hr) (hCQ r hr) (norm_nonneg _) hCV_nn)
      exact h1.trans (mul_le_mul h3 hV_norm (norm_nonneg _) (mul_nonneg hCV_nn hCQ_nn))
    rw [hdecomp]
    have htri := norm_add_le ((V s - V r)ᴴ * Q r * V s) ((V r)ᴴ * Q r * (V s - V r))
    linarith
  have hint_G : ∫ t in r..s, G t =
      (((∫ t in r..s, g t : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have h1 : ∫ t in r..s, G t =
        (∫ t in r..s, ((g t : ℝ) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) :=
      intervalIntegral.integral_smul_const (f := fun t => ((g t : ℝ) : ℂ))
        (1 : Matrix (Fin m) (Fin m) ℂ)
    rw [h1]
    congr 1
    exact Complex.ofRealCLM.intervalIntegral_comp_comm
      (((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hg_int).mono_set hmono)
  have hint_g : ∫ t in r..s, g t =
      CV * (2 * CQ * ∫ t in r..s, ‖deriv V t‖) + CV * (CV * ∫ t in r..s, ‖deriv Q t‖) := by
    have h1 : IntervalIntegrable (fun t => ‖deriv V t‖) volume r s :=
      (hdV_iv.mono_set hmono).norm
    have h2 : IntervalIntegrable (fun t => ‖deriv Q t‖) volume r s :=
      (hdQ_iv.mono_set hmono).norm
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h1.const_mul (2 * CQ)) (h2.const_mul CV),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hsum_le : ((V s)ᴴ * Q s * V s - (V r)ᴴ * Q r * V r) ≤
      (((‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ +
        ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖ : ℝ) : ℂ) •
          (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hsplit : (V s)ᴴ * Q s * V s - (V r)ᴴ * Q r * V r =
        ((V s)ᴴ * Q s * V s - (V s)ᴴ * Q r * V s) +
          ((V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r) := by abel
    have hle1 : (V s)ᴴ * Q s * V s - (V s)ᴴ * Q r * V s ≤
        ((‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖ : ℝ) : ℂ) •
          (1 : Matrix (Fin m) (Fin m) ℂ) :=
      hQ_step.trans (isHermitian_le_l2_opNorm_smul_one hterm1_H)
    have hle2 : (V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r ≤
        ((‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ : ℝ) : ℂ) •
          (1 : Matrix (Fin m) (Fin m) ℂ) :=
      isHermitian_le_l2_opNorm_smul_one hterm2_H
    rw [hsplit, Complex.ofReal_add, add_smul]
    simpa [add_comm] using add_le_add hle1 hle2
  have hscal_le :
      (((‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ +
        ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖ : ℝ) : ℂ) •
          (1 : Matrix (Fin m) (Fin m) ℂ)) ≤
        (((∫ t in r..s, g t : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hdiff_nn : 0 ≤ (∫ t in r..s, g t) -
        (‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ +
          ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖) := by linarith
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    have hH_s' : ((((∫ t in r..s, g t) - (‖(V s)ᴴ * Q r * V s - (V r)ᴴ * Q r * V r‖ +
        ‖(V s)ᴴ * (∫ t in r..s, deriv Q t) * V s‖) : ℝ) : ℂ) •
        (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    rw [isHermitian_posSemidef_iff_re hH_s']
    intro x
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hdiff_nn (sq_nonneg _)
  rw [hint_G]
  exact hsum_le.trans hscal_le

/-- Lemma 2.8 (positive semidefiniteness): Congruence preserves positive semidefiniteness. -/
theorem auc_congruence_posSemidef {n m : ℕ} {t₀ t₁ : ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hpsd : ∀ t ∈ Icc t₀ t₁, (Q t).PosSemidef)
    (V : ℝ → Matrix (Fin n) (Fin m) ℂ) :
    ∀ t ∈ Icc t₀ t₁, ((V t)ᴴ * Q t * V t).PosSemidef := fun t ht =>
  (hpsd t ht).conjTranspose_mul_mul_same (V t)

/-- Local version of Lemma 2.8: `AUC_loc` is closed under congruence by `W^{1,1}_loc`. -/
theorem aucLoc_congruence {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hQ : IsMatrixAUCLoc T Q)
    {V : ℝ → Matrix (Fin n) (Fin m) ℂ} (hV : LocallyAbsolutelyContinuousOn V T) :
    IsMatrixAUCLoc T (fun t => (V t)ᴴ * Q t * V t) := by
  rw [isMatrixAUCLoc_iff]
  refine ⟨fun t ht => ?_, fun t₀ ht₀ t₁ ht₁ h => ?_⟩
  · change ((V t)ᴴ * Q t * V t)ᴴ = (V t)ᴴ * Q t * V t
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ((isMatrixAUCLoc_iff.mp hQ).1 t ht).eq, Matrix.mul_assoc]
  · exact auc_congruence h ((isMatrixAUCLoc_iff.mp hQ).2 t₀ ht₀ t₁ ht₁ h)
      ((locallyAbsolutelyContinuousOn_iff.mp hV) h (hT.Icc_subset ht₀ ht₁))

/-! ### Theorem 2.9: Characterization of weakly decreasing matrix functions (`lem:BV_decreasing`) -/

/-- Theorem 2.9 (`lem:BV_decreasing`): A pointwise Hermitian matrix function `Q` on an open
interval `T` is weakly monotonically decreasing iff `Q ∈ AUC_loc(T, H_n)` and
`deriv Q(t) ≤ 0` for a.e. `t ∈ T`. -/
theorem weaklyDecreasing_iff_auc_and_deriv_nonpos {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ t ∈ T, (Q t).IsHermitian) :
    IsWeaklyDecreasing T Q ↔
      IsMatrixAUCLoc T Q ∧ ∀ᵐ t ∂volume.restrict T, deriv Q t ≤ 0 := by
  constructor
  · intro hdec
    rw [isWeaklyDecreasing_iff] at hdec
    have hauc : IsMatrixAUCLoc T Q := by
      rw [isMatrixAUCLoc_iff]
      refine ⟨hH, fun t₀ ht₀ t₁ ht₁ h => ?_⟩
      rw [isMatrixAUC_iff]
      refine ⟨fun t ht => hH t (hT.Icc_subset ht₀ ht₁ ht), fun _ => 0,
        fun _ _ => Matrix.isHermitian_zero, integrableOn_zero, fun r hr s hs hrs => ?_⟩
      rw [intervalIntegral.integral_zero, Matrix.le_iff, zero_sub, neg_sub]
      exact Matrix.le_iff.mp (hdec.2 (hT.Icc_subset ht₀ ht₁ hr) (hT.Icc_subset ht₀ ht₁ hs) hrs)
    refine ⟨hauc, ?_⟩
    let pairs : Set (ℚ × ℚ) := {p | (p.1 : ℝ) ≤ p.2 ∧ Icc (p.1 : ℝ) p.2 ⊆ T}
    have hcover : T = ⋃ p ∈ pairs, Icc (p.1 : ℝ) (p.2 : ℝ) := by
      ext t
      simp only [mem_iUnion, mem_Icc, exists_prop, pairs, mem_ofPred_eq]
      constructor
      · intro ht
        obtain ⟨a, b, hat, htb, habT⟩ := hT.exists_Icc_mem_nhds ht
        obtain ⟨p, hap, hpt⟩ := exists_rat_btwn hat
        obtain ⟨q, htq, hqb⟩ := exists_rat_btwn htb
        exact ⟨(p, q), ⟨(hpt.trans htq).le,
          (Icc_subset_Icc hap.le hqb.le).trans habT⟩, hpt.le, htq.le⟩
      · rintro ⟨p, ⟨_, hsub⟩, ht⟩
        exact hsub ht
    have hdiff_T : ∀ᵐ t ∂volume.restrict T, DifferentiableAt ℝ Q t := by
      rw [ae_restrict_iff' hT.isOpen.measurableSet, hcover]
      have hpair : ∀ p ∈ pairs, ∀ᵐ t ∂volume, t ∈ Icc (p.1 : ℝ) p.2 → DifferentiableAt ℝ Q t := by
        intro p hp
        have hauc_p : IsMatrixAUC p.1 p.2 Q :=
          (isMatrixAUCLoc_iff.mp hauc).2 p.1 (hp.2 ⟨le_rfl, hp.1⟩) p.2 (hp.2 ⟨hp.1, le_rfl⟩) hp.1
        have hdp := hauc_p.ae_differentiableAt hp.1
        rwa [ae_restrict_iff' measurableSet_Icc] at hdp
      have hall : ∀ᵐ t ∂volume, ∀ p ∈ pairs, t ∈ Icc (p.1 : ℝ) p.2 → DifferentiableAt ℝ Q t :=
        (ae_ball_iff (Set.to_countable pairs)).mpr hpair
      filter_upwards [hall] with t ht hmem
      rcases mem_iUnion₂.mp hmem with ⟨p, hp, htp⟩
      exact ht p hp htp
    filter_upwards [hdiff_T, ae_restrict_mem hT.isOpen.measurableSet] with t hdt htT
    rw [Matrix.le_iff, zero_sub]
    have hslope :
        Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (Q (t + h) - Q t)) (𝓝[>] 0) (𝓝 (deriv Q t)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hdt.hasDerivAt
      exact h1.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    have hneg :
        Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (Q t - Q (t + h))) (𝓝[>] 0) (𝓝 (-deriv Q t)) := by
      simpa [← smul_neg, neg_sub] using hslope.neg
    have hpsd_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, ((h⁻¹ : ℝ) • (Q t - Q (t + h))).PosSemidef := by
      obtain ⟨a, b, hat, htb, habT⟩ := hT.exists_Icc_mem_nhds htT
      have hIoc : Ioc (0 : ℝ) (b - t) ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT (sub_pos.mpr htb)
      filter_upwards [hIoc] with h hh
      have hthT : t + h ∈ T := habT ⟨by linarith [hat, hh.1], by linarith [hh.2]⟩
      have hdiff_psd : (Q t - Q (t + h)).PosSemidef :=
        Matrix.le_iff.mp (hdec.2 htT hthT (by linarith [hh.1]))
      have hinv_nn : 0 ≤ (h⁻¹ : ℝ) := inv_nonneg.mpr hh.1.le
      have hH_s : ((h⁻¹ : ℝ) • (Q t - Q (t + h))).IsHermitian := by
        have hsubH : (Q t - Q (t + h)).IsHermitian := (hH t htT).sub (hH (t + h) hthT)
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsubH.eq, star_trivial]
      rw [isHermitian_posSemidef_iff_re hH_s]
      intro x
      have hre : (star x ⬝ᵥ ((h⁻¹ : ℝ) • (Q t - Q (t + h))) *ᵥ x).re =
          h⁻¹ * (star x ⬝ᵥ (Q t - Q (t + h)) *ᵥ x).re := by
        have hsmul : ((h⁻¹ : ℝ) • (Q t - Q (t + h))) *ᵥ x =
            ((h⁻¹ : ℝ) : ℂ) • ((Q t - Q (t + h)) *ᵥ x) := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc]
        rw [hsmul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hre]
      exact mul_nonneg hinv_nn (hdiff_psd.re_dotProduct_nonneg x)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto hneg hpsd_ev
  · rintro ⟨hauc, hnonpos⟩
    rw [isWeaklyDecreasing_iff]
    refine ⟨hH, fun r hr s hs hrs => ?_⟩
    have hauc_rs : IsMatrixAUC r s Q := (isMatrixAUCLoc_iff.mp hauc).2 r hr s hs hrs
    have hle := hauc_rs.sub_le_integral_deriv hrs ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
    have hsub : Icc r s ⊆ T := hT.Icc_subset hr hs
    have hnonpos_rs : ∀ᵐ t ∂volume.restrict (Icc r s), deriv Q t ≤ 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hnonpos
    have hint_le_zero : ∫ t in r..s, deriv Q t ≤ 0 := by
      have hint_iv : IntervalIntegrable (deriv Q) volume r s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr (hauc_rs.integrableOn_deriv hrs)
      have hint_H : (∫ t in r..s, deriv Q t).IsHermitian := by
        have hdH :=
          (bv_lebesgue_splitting_hermitian hrs hauc_rs.isHermitian
            (hauc_rs.boundedVariationOn hrs)).2.2.2.2.2.1
        refine isHermitian_intervalIntegral hint_iv ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hdH
        filter_upwards [hdH] with t ht hmem
        rw [uIoc_of_le hrs] at hmem
        exact ht ⟨hmem.1.le, hmem.2⟩
      rw [isHermitian_le_iff_quadForm hint_H Matrix.isHermitian_zero]
      intro x
      rw [map_zero, ← (quadFormCLM x).intervalIntegral_comp_comm hint_iv]
      have hneg_nn : 0 ≤ ∫ t in r..s, -(quadFormCLM x (deriv Q t)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict hrs ?_
        filter_upwards [hnonpos_rs] with t ht
        have hpsd : (-deriv Q t).PosSemidef := by
          have h1 := Matrix.le_iff.mp ht
          rwa [zero_sub] at h1
        have hre := hpsd.re_dotProduct_nonneg x
        simp only [quadFormCLM_apply, Matrix.neg_mulVec, dotProduct_neg, RCLike.re_to_complex,
          Complex.neg_re, Pi.zero_apply] at hre ⊢
        linarith
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    have hqs : Q s - Q r ≤ 0 := hle.trans hint_le_zero
    rw [Matrix.le_iff] at hqs ⊢
    simpa [zero_sub, neg_sub] using hqs

end Papers.arxiv_2412_16347
