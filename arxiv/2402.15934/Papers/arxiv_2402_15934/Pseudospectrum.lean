module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Papers.arxiv_2402_15934.EssentialCliffordSpectrum
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Singular Values in Infinite Dimensions, Clifford Pseudospectrum, and Quadratic Pseudospectrum

This module formalizes Section 4 (*Singular values in infinite dimensions*, lines 438–764) and
Section 5 (*Other forms of multivariable pseudospectrum*, lines 765–922) of `arXiv:2402.15934`
(`multvariable_PS.tex`). All results in this module are proved
under standard Lean axioms:

1. **Smallest singular value $s_{\min}(T)$ on complex inner product and Hilbert spaces**:
   `minSingularValue`, homogeneity, isometric invariance, invertible formula
   $s_{\min}(T) = \|T^{-1}\|^{-1}$, normal spectral minimum
   $s_{\min}(T) = \min_{\lambda \in \sigma(T)} |\lambda|$, $1$-Lipschitz continuity,
   supermultiplicativity $s_{\min}(ST) \ge s_{\min}(S)s_{\min}(T)$, unilateral shift phenomena on
   $\ell^2(\mathbb{N})$, and modulus formulas $s_{\min}(T) = s_{\min}(|T|) = \sqrt{s_{\min}(T^*T)}$.
2. **$C^*$-algebraic smallest singular value and Clifford pseudospectrum**:
   `cstarMinSingularValue`, `cliffordPseudospectrum`, Gelfand–Naimark and Hilbert-space
   compatibility, $1$-Lipschitz continuity in $\boldsymbol{\lambda}$, asymptotic bound
   $|\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}) - \|\boldsymbol{\lambda}\|| \le
   \|L_{\boldsymbol{0}}(\mathbb{A})\|$, and compactness of $\Lambda(\mathbb{A})$.
3. **Quadratic localizer, quadratic pseudospectrum, commutator bound, and $O(d)$ symmetry**:
   `quadraticLocalizer`, `quadraticPseudospectrum`, `quadraticSpectrum`, Hilbert-space unit-sphere
   vector-norm characterization, commutator estimate, and $O(d)$ action / unitary symmetry for
   $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}$ and $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}$.

## Main declarations

- `minSingularValue`, `minSingularValue_eq_sInf_div`, `minSingularValue_coe_equiv`,
  `norm_ringInverse_pos_of_isUnit`, `minSingularValue_eq_of_isUnit`,
  `isLeast_image_norm_spectrum_minSingularValue`, `minSingularValue_eq_sInf_spectrum`,
  `abs_minSingularValue_sub_le`, `lipschitzWith_one_minSingularValue`,
  `minSingularValue_ne_zero_iff_isUnit_of_isStarNormal`,
  `minSingularValue_ne_zero_iff_isUnit_of_isSelfAdjoint`,
  `exists_minSingularValue_ne_zero_and_not_isUnit`, `minSingularValue_mul_le_comp`,
  `unilateralShift`, `minSingularValue_modulus`, `minSingularValue_eq_sqrt_adjoint_comp`.
- `cstarMinSingularValue`, `cliffordPseudospectrum`, `cstarMinSingularValue_eq_minSingularValue`,
  `cliffordPseudospectrum_eq_minSingularValue_operatorLocalizer`,
  `cliffordPseudospectrum_eq_zero_iff_mem_cliffordSpectrum`,
  `cliffordPseudospectrum_eq_minSingularValue_unitalGelfandNaimarkRep`,
  `abs_cliffordPseudospectrum_sub_le`, `lipschitzWith_one_cliffordPseudospectrum`,
  `abs_cliffordPseudospectrum_sub_norm_le`, `isCompact_cliffordSpectrum`.
- `quadraticLocalizer`, `quadraticPseudospectrum`, `quadraticSpectrum`,
  `quadraticPseudospectrum_eq_sInf`, `isGLB_quadraticPseudospectrum_sphere`,
  `abs_sq_cliffordPseudospectrum_sub_sq_quadraticPseudospectrum_le`,
  `quadraticLocalizer_orthogonalAct`, `quadraticPseudospectrum_orthogonalAct`,
  `isSelfAdjoint_orthogonalAct_and_quadraticPseudospectrum_eq`,
  `cliffordPseudospectrum_and_quadraticPseudospectrum_toEuclideanLin_eq`.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 4
  (lines 438–764):
  - `\label{lem:s_min_for_invertible}`: `opNorm_symm_pos`, `minSingularValue_coe_equiv`,
    `minSingularValue_coe_unit`, `norm_ringInverse_pos_of_isUnit`,
    `minSingularValue_eq_of_isUnit`.
  - `\label{lem:s_min_for_normal}`: `isLeast_image_norm_spectrum_minSingularValue`,
    `minSingularValue_eq_sInf_spectrum`.
  - Definition 4.3 & `\label{lem:s_min_is_Lipschitz}`: `cstarMinSingularValue`,
    `cliffordPseudospectrum`, `abs_minSingularValue_sub_le`, `lipschitzWith_one_minSingularValue`.
  - Remark 4.5, Lemma 4.6, shift remark, Lemma 4.7:
    `minSingularValue_ne_zero_iff_isUnit_of_isStarNormal`,
    `minSingularValue_ne_zero_iff_isUnit_of_isSelfAdjoint`,
    `exists_minSingularValue_ne_zero_and_not_isUnit`, `minSingularValue_mul_le_comp`,
    `unilateralShift`, `minSingularValue_offDiag_unilateralShift`,
    `minSingularValue_modulus_star_unilateralShift_ne`, `minSingularValue_modulus`,
    `minSingularValue_eq_sqrt_adjoint_comp`.
  - `\label{thm:CliffPS_Lipschitz_near_abs(lambda)}`, `\label{eqn:Lipschitz_in_Lambda}`,
    `\label{eqn:CliffPS_close_to_abs(lambda)}`, Corollary 4.8:
    `abs_cliffordPseudospectrum_sub_le`, `abs_cliffordPseudospectrum_sub_norm_le`,
    `isCompact_cliffordSpectrum`.
- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 5
  (lines 765–922):
  - Eqs. (5.2)–(5.4) & `\label{eqn:closeness_of_PS}`: `quadraticLocalizer`,
    `quadraticPseudospectrum`, `quadraticPseudospectrum_eq_sInf`,
    `abs_sq_cliffordPseudospectrum_sub_sq_quadraticPseudospectrum_le`.
  - `\label{lem:Unitary_action_on_quadratic}` & `\label{thm:symmetry_in_PS}`:
    `quadraticLocalizer_orthogonalAct`, `quadraticPseudospectrum_orthogonalAct`,
    `isSelfAdjoint_orthogonalAct_and_quadraticPseudospectrum_eq`,
    `cliffordPseudospectrum_and_quadraticPseudospectrum_toEuclideanLin_eq`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

/-! ### Smallest Singular Value $s_{\min}(T)$ on Complex Hilbert Spaces -/

section MinSingularValueBasic

open ContinuousLinearMap

private lemma unit_sphere_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨(‖x‖⁻¹ : ℂ) • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma bddBelow_image_norm_sphere {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) :
    BddBelow ((fun v : E ↦ ‖T v‖) '' Metric.sphere 0 1) :=
  ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩

/-- For a continuous linear equivalence $e : E \simeq_L F$ on a nontrivial space $E$, the inverse
operator $e^{-1}$ has strictly positive operator norm. -/
theorem opNorm_symm_pos {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Nontrivial E] (e : E ≃L[ℂ] F) :
    0 < ‖(e.symm : F →L[ℂ] E)‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact norm_pos_iff.mpr fun h0 ↦ hv (by simpa using congr($h0 (e v)))

/-- On a nontrivial space $E$, the ring inverse of an invertible operator $T \in \mathcal{B}(E)$
has strictly positive operator norm. -/
theorem norm_ringInverse_pos_of_isUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] {T : E →L[ℂ] E} (hT : IsUnit T) : 0 < ‖Ring.inverse T‖ := by
  obtain ⟨u, rfl⟩ := hT; rw [Ring.inverse_unit]; exact Units.norm_pos u⁻¹

/-- The smallest singular value $s_{\min}(T) = \inf_{\|v\| = 1} \|T v\|$ of a bounded
$\mathbb{C}$-linear operator $T : H_1 \to H_2$. -/
def minSingularValue {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (T : H₁ →L[ℂ] H₂) : ℝ :=
  sInf ((fun v : H₁ ↦ ‖T v‖) '' Metric.sphere 0 1)

section Basic

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

theorem minSingularValue_def (T : H₁ →L[ℂ] H₂) :
    minSingularValue T = sInf ((fun v : H₁ ↦ ‖T v‖) '' Metric.sphere 0 1) := by rfl

/-- The smallest singular value $s_{\min}(T)$ is always nonnegative. -/
theorem minSingularValue_nonneg (T : H₁ →L[ℂ] H₂) : 0 ≤ minSingularValue T :=
  Real.sInf_nonneg fun _ ⟨v, _, h⟩ ↦ h ▸ norm_nonneg (T v)

@[simp] theorem minSingularValue_zero : minSingularValue (0 : H₁ →L[ℂ] H₂) = 0 := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · have hemp : Metric.sphere (0 : H₁) 1 = ∅ := by ext v; simp [Subsingleton.elim v 0]
    simp [minSingularValue_def, hemp]
  · obtain ⟨v, hv⟩ := unit_sphere_nonempty (E := H₁)
    exact le_antisymm ((csInf_le (bddBelow_image_norm_sphere 0) ⟨v, hv, rfl⟩).trans (by simp))
      (minSingularValue_nonneg _)

@[simp] theorem minSingularValue_neg (T : H₁ →L[ℂ] H₂) :
    minSingularValue (-T) = minSingularValue T := by
  simp only [minSingularValue_def, neg_apply, norm_neg]

/-- For every unit vector $v \in H_1$, $s_{\min}(T) \le \|T v\|$. -/
theorem minSingularValue_le_of_norm_eq_one (T : H₁ →L[ℂ] H₂) {v : H₁} (hv : ‖v‖ = 1) :
    minSingularValue T ≤ ‖T v‖ :=
  csInf_le (bddBelow_image_norm_sphere T) ⟨v, by simp [hv], rfl⟩

/-- Pointwise lower bound $s_{\min}(T) \|v\| \le \|T v\|$ for every $v \in H_1$. -/
theorem minSingularValue_mul_norm_le (T : H₁ →L[ℂ] H₂) (v : H₁) :
    minSingularValue T * ‖v‖ ≤ ‖T v‖ := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : H₁ := (‖v‖⁻¹ : ℂ) • v
  have hle := minSingularValue_le_of_norm_eq_one T
    (show ‖u‖ = 1 by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne'])
  rw [show ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ by simp [u, map_smul, norm_smul]] at hle
  exact (le_inv_mul_iff₀' hpos).mp hle

/-- On a nontrivial space $H_1$, $c \le s_{\min}(T)$ iff $c \|v\| \le \|T v\|$ for all
$v \in H_1$. -/
theorem le_minSingularValue_iff [Nontrivial H₁] {T : H₁ →L[ℂ] H₂} {c : ℝ} :
    c ≤ minSingularValue T ↔ ∀ v : H₁, c * ‖v‖ ≤ ‖T v‖ := by
  refine ⟨fun hc v ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg v)).trans
    (minSingularValue_mul_norm_le T v), fun h ↦ le_csInf (unit_sphere_nonempty.image _) ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := by simpa using hv
  simpa [hv1] using h v

/-- The smallest singular value is bounded above by the operator norm: $s_{\min}(T) \le \|T\|$. -/
theorem minSingularValue_le_opNorm (T : H₁ →L[ℂ] H₂) : minSingularValue T ≤ ‖T‖ := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · have hT0 : T = 0 := ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, zero_apply]
    simp [hT0]
  · obtain ⟨v, hv⟩ := unit_sphere_nonempty (E := H₁); have hv1 : ‖v‖ = 1 := by simpa using hv
    exact (minSingularValue_le_of_norm_eq_one T hv1).trans (by simpa [hv1] using T.le_opNorm v)

@[simp] theorem minSingularValue_one [Nontrivial H₁] : minSingularValue (1 : H₁ →L[ℂ] H₁) = 1 :=
  le_antisymm (by simpa using minSingularValue_le_opNorm (1 : H₁ →L[ℂ] H₁))
    (le_minSingularValue_iff.mpr fun v ↦ by simp)

/-- Homogeneity characterization $s_{\min}(T) = \inf_{v \ne 0} \frac{\|T v\|}{\|v\|}$ on a
nontrivial space $H_1$. -/
theorem minSingularValue_eq_sInf_div [Nontrivial H₁] (T : H₁ →L[ℂ] H₂) :
    minSingularValue T = sInf ((fun v : H₁ ↦ ‖T v‖ / ‖v‖) '' {v : H₁ | v ≠ 0}) := by
  have hne : ((fun v : H₁ ↦ ‖T v‖ / ‖v‖) '' {v : H₁ | v ≠ 0}).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H₁); exact ⟨‖T v‖ / ‖v‖, v, hv, rfl⟩
  have hbdd : BddBelow ((fun v : H₁ ↦ ‖T v‖ / ‖v‖) '' {v : H₁ | v ≠ 0}) :=
    ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩
  refine le_antisymm (le_csInf hne fun _ ⟨v, hv, h⟩ ↦ h ▸
    (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr (minSingularValue_mul_norm_le T v))
    (le_minSingularValue_iff.mpr fun v ↦ ?_)
  rcases eq_or_ne v 0 with rfl | hv; · simp
  exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mp (csInf_le hbdd ⟨v, hv, rfl⟩)

@[simp] theorem minSingularValue_linearIsometry_comp (f : H₂ →ₗᵢ[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    minSingularValue (f.toContinuousLinearMap ∘L T) = minSingularValue T := by
  simp only [minSingularValue_def, comp_apply, f.coe_toContinuousLinearMap, f.norm_map]

@[simp] theorem minSingularValue_linearIsometryEquiv_comp (e : H₂ ≃ₗᵢ[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    minSingularValue ((e : H₂ →L[ℂ] H₃) ∘L T) = minSingularValue T :=
  minSingularValue_linearIsometry_comp e.toLinearIsometry T

@[simp] theorem minSingularValue_comp_linearIsometryEquiv (T : H₁ →L[ℂ] H₂) (e : H₀ ≃ₗᵢ[ℂ] H₁) :
    minSingularValue (T ∘L (e : H₀ →L[ℂ] H₁)) = minSingularValue T := by
  rw [minSingularValue_def, minSingularValue_def]; congr 1; ext r
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, comp_apply]
  exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨e v, by rw [e.norm_map, hv], hr⟩,
    fun ⟨w, hw, hr⟩ ↦ ⟨e.symm w, by rw [e.symm.norm_map, hw], by simpa using hr⟩⟩

/-- Conjugating an operator by linear isometric equivalences preserves $s_{\min}$. -/
theorem minSingularValue_conj_linearIsometryEquiv (e₁ : H₂ ≃ₗᵢ[ℂ] H₃) (e₂ : H₀ ≃ₗᵢ[ℂ] H₁)
    (T : H₁ →L[ℂ] H₂) :
    minSingularValue ((e₁ : H₂ →L[ℂ] H₃) ∘L T ∘L (e₂ : H₀ →L[ℂ] H₁)) = minSingularValue T := by
  rw [← comp_assoc, minSingularValue_comp_linearIsometryEquiv,
    minSingularValue_linearIsometryEquiv_comp]

/-- For an invertible bounded operator $e : H_1 \simeq_L H_2$, $s_{\min}(e) = \|e^{-1}\|^{-1}$. -/
theorem minSingularValue_coe_equiv (e : H₁ ≃L[ℂ] H₂) :
    minSingularValue (e : H₁ →L[ℂ] H₂) = ‖(e.symm : H₂ →L[ℂ] H₁)‖⁻¹ := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · have : Subsingleton H₂ := e.symm.injective.subsingleton
    rw [Subsingleton.elim (e : H₁ →L[ℂ] H₂) 0, Subsingleton.elim (e.symm : H₂ →L[ℂ] H₁) 0,
      minSingularValue_zero, norm_zero, inv_zero]
  · have hpos : 0 < ‖(e.symm : H₂ →L[ℂ] H₁)‖ := opNorm_symm_pos e
    have hlow : ‖(e.symm : H₂ →L[ℂ] H₁)‖⁻¹ ≤ minSingularValue (e : H₁ →L[ℂ] H₂) :=
      le_minSingularValue_iff.mpr fun v ↦ (inv_mul_le_iff₀ hpos).mpr
        (by simpa using (e.symm : H₂ →L[ℂ] H₁).le_opNorm (e v))
    refine le_antisymm ?_ hlow
    have hm_pos : 0 < minSingularValue (e : H₁ →L[ℂ] H₂) := (inv_pos.mpr hpos).trans_le hlow
    refine (le_inv_comm₀ hpos hm_pos).mp
      ((e.symm : H₂ →L[ℂ] H₁).opNorm_le_bound (inv_nonneg.mpr hm_pos.le) fun w ↦ ?_)
    exact (le_inv_mul_iff₀ hm_pos).mpr
      (by simpa using minSingularValue_mul_norm_le (e : H₁ →L[ℂ] H₂) (e.symm w))

/-- Unit form of $s_{\min}(u) = \|u^{-1}\|^{-1}$ for $u \in \mathcal{B}(H_1)^{\times}$. -/
theorem minSingularValue_coe_unit (u : (H₁ →L[ℂ] H₁)ˣ) :
    minSingularValue (↑u : H₁ →L[ℂ] H₁) = ‖(↑u⁻¹ : H₁ →L[ℂ] H₁)‖⁻¹ :=
  minSingularValue_coe_equiv <| ContinuousLinearEquiv.equivOfInverse (↑u : H₁ →L[ℂ] H₁)
    (↑u⁻¹ : H₁ →L[ℂ] H₁) (fun x ↦ congr($(u.inv_mul) x)) (fun x ↦ congr($(u.mul_inv) x))

/-- If $T \in \mathcal{B}(H_1)$ is invertible, then $s_{\min}(T) = \|T^{-1}\|^{-1}$. -/
theorem minSingularValue_eq_of_isUnit {T : H₁ →L[ℂ] H₁} (hT : IsUnit T) :
    minSingularValue T = ‖Ring.inverse T‖⁻¹ := by
  obtain ⟨u, rfl⟩ := hT; rw [Ring.inverse_unit, minSingularValue_coe_unit]

/-- Lipschitz estimate $|s_{\min}(S) - s_{\min}(T)| \le \|S - T\|$ for bounded linear operators. -/
theorem abs_minSingularValue_sub_le (S T : H₁ →L[ℂ] H₂) :
    |minSingularValue S - minSingularValue T| ≤ ‖S - T‖ := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · have hS : S = 0 := ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, zero_apply]
    have hT : T = 0 := ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, zero_apply]
    simp [hS, hT]
  · have hhalf (A B : H₁ →L[ℂ] H₂) : minSingularValue A - minSingularValue B ≤ ‖A - B‖ := by
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_csInf (unit_sphere_nonempty.image _) fun _ ⟨v, hv, h⟩ ↦ h ▸ ?_
      have hv1 : ‖v‖ = 1 := by simpa using hv
      have htri : ‖A v‖ ≤ ‖(A - B) v‖ + ‖B v‖ := by
        simpa [sub_apply] using norm_add_le ((A - B) v) (B v)
      linarith [minSingularValue_le_of_norm_eq_one A hv1,
        show ‖(A - B) v‖ ≤ ‖A - B‖ by simpa [hv1] using (A - B).le_opNorm v]
    exact abs_sub_le_iff.mpr ⟨hhalf S T, norm_sub_rev S T ▸ hhalf T S⟩

/-- The smallest singular value $T \mapsto s_{\min}(T)$ is $1$-Lipschitz in operator norm. -/
theorem lipschitzWith_one_minSingularValue :
    LipschitzWith 1 (minSingularValue : (H₁ →L[ℂ] H₂) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_minSingularValue_sub_le S T

private lemma isUnit_of_minSingularValue_pos_of_isStarNormal [CompleteSpace H₁]
    {N : H₁ →L[ℂ] H₁} [hN : IsStarNormal N] (hpos : 0 < minSingularValue N) : IsUnit N := by
  have hbound : ∀ x : H₁, ‖x‖ ≤ (minSingularValue N)⁻¹ * ‖N x‖ := fun x ↦
    (le_inv_mul_iff₀ hpos).mpr (minSingularValue_mul_norm_le N x)
  have hinj : Function.Injective (adjoint N) :=
    (injective_iff_map_eq_zero (adjoint N)).mpr fun x hx ↦ norm_le_zero_iff.mp
      (by simpa [(IsStarNormal.adjoint_apply_eq_zero_iff hN x).mp hx] using hbound x)
  exact (isUnit_and_norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hpos.le) hbound hinj).1

private lemma minSingularValue_le_norm_of_mem_spectrum [CompleteSpace H₁]
    (T : H₁ →L[ℂ] H₁) [IsStarNormal T] {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    minSingularValue T ≤ ‖z‖ := by
  let N : H₁ →L[ℂ] H₁ := T - z • 1
  have hN_norm : IsStarNormal N :=
    Commute.isStarNormal_sub (by simpa using (Commute.one_right T).smul_right (star z))
  have hN_not_unit : ¬ IsUnit N := fun hu ↦ by
    have hneg : -N = algebraMap ℂ (H₁ →L[ℂ] H₁) z - T := by
      rw [Algebra.algebraMap_eq_smul_one]; exact neg_sub T (z • 1)
    exact (spectrum.mem_iff.mp hz) (hneg ▸ hu.neg)
  have hN0 : minSingularValue N = 0 := le_antisymm
    (le_of_not_gt fun hp ↦ hN_not_unit (isUnit_of_minSingularValue_pos_of_isStarNormal hp))
    (minSingularValue_nonneg N)
  have hdiff := abs_minSingularValue_sub_le T N
  rw [hN0, sub_zero, abs_of_nonneg (minSingularValue_nonneg T)] at hdiff
  exact hdiff.trans (sub_sub_cancel T (z • 1) ▸
    (z • (1 : H₁ →L[ℂ] H₁)).opNorm_le_bound (norm_nonneg z) fun v ↦ by simp [norm_smul])

/-- For a normal bounded operator $T \in \mathcal{B}(H_1)$ on a nontrivial complex Hilbert space,
$s_{\min}(T)$ is the minimum of $\{|\lambda| : \lambda \in \sigma(T)\}$. -/
theorem isLeast_image_norm_spectrum_minSingularValue [CompleteSpace H₁] [Nontrivial H₁]
    (T : H₁ →L[ℂ] H₁) [IsStarNormal T] : IsLeast (norm '' spectrum ℂ T) (minSingularValue T) := by
  obtain ⟨a, ha⟩ := ((spectrum.isCompact T).image continuous_norm).exists_isLeast
    ((spectrum.nonempty T).image norm)
  obtain ⟨z₀, hz₀, rfl⟩ := ha.1
  refine (le_antisymm (minSingularValue_le_norm_of_mem_spectrum T hz₀) ?_) ▸ ha
  rcases eq_or_lt_of_le (norm_nonneg z₀) with h0 | ha_pos
  · exact h0 ▸ minSingularValue_nonneg T
  · obtain ⟨u, rfl⟩ := (spectrum.zero_notMem_iff ℂ).mp fun h0 ↦
      (not_lt_of_ge (ha.2 ⟨0, h0, norm_zero⟩)) ha_pos
    rw [minSingularValue_coe_unit]
    let r : ℝ≥0 := ⟨‖z₀‖⁻¹, inv_nonneg.mpr ha_pos.le⟩
    have hsr : spectralRadius ℂ (↑u⁻¹ : H₁ →L[ℂ] H₁) ≤ (r : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun w hw ↦ ?_
      rw [← spectrum.map_inv u, Set.mem_inv] at hw
      have hw_ge : ‖z₀‖ ≤ ‖w⁻¹‖ := ha.2 ⟨w⁻¹, hw, rfl⟩
      have hw_ne : w ≠ 0 := fun h ↦ by
        rw [h, inv_zero, norm_zero] at hw_ge; exact (not_lt_of_ge hw_ge) ha_pos
      rw [norm_inv] at hw_ge
      exact ENNReal.coe_le_coe.mpr (show ‖w‖₊ ≤ r from
        (le_inv_comm₀ ha_pos (norm_pos_iff.mpr hw_ne)).mp hw_ge)
    rw [IsStarNormal.spectralRadius_eq_nnNorm (↑u⁻¹ : H₁ →L[ℂ] H₁), ENNReal.coe_le_coe] at hsr
    simpa using inv_anti₀ (Units.norm_pos u⁻¹) (show ‖(↑u⁻¹ : H₁ →L[ℂ] H₁)‖ ≤ ‖z₀‖⁻¹ from hsr)

/-- For any normal bounded operator $T \in \mathcal{B}(H_1)$ on a complex Hilbert space,
$s_{\min}(T) = \inf \{|\lambda| : \lambda \in \sigma(T)\}$. -/
theorem minSingularValue_eq_sInf_spectrum [CompleteSpace H₁] (T : H₁ →L[ℂ] H₁) [IsStarNormal T] :
    minSingularValue T = sInf (norm '' spectrum ℂ T) := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · rw [spectrum.of_subsingleton (R := ℂ) T, Subsingleton.elim T 0, minSingularValue_zero,
      Set.image_empty, Real.sInf_empty]
  · exact (isLeast_image_norm_spectrum_minSingularValue T).csInf_eq.symm

/-- Supermultiplicativity $s_{\min}(S) s_{\min}(T) \le s_{\min}(S \circ T)$ of $s_{\min}$. -/
theorem minSingularValue_mul_le_comp (S : H₂ →L[ℂ] H₃) (T : H₁ →L[ℂ] H₂) :
    minSingularValue S * minSingularValue T ≤ minSingularValue (S.comp T) := by
  rcases subsingleton_or_nontrivial H₁ with hsub | hnt
  · have hT0 : T = 0 := ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, zero_apply]
    simp [hT0]
  · refine le_csInf (unit_sphere_nonempty.image _) fun _ ⟨v, hv, h⟩ ↦ h ▸ ?_
    have hv1 : ‖v‖ = 1 := by simpa using hv
    exact (mul_le_mul_of_nonneg_left (minSingularValue_le_of_norm_eq_one T hv1)
      (minSingularValue_nonneg S)).trans (minSingularValue_mul_norm_le S (T v))

end Basic

end MinSingularValueBasic

/-! ### $C^*$-Algebraic Smallest Singular Value -/

section CStarMinSingularValue

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ]

/-- Spectral smallest singular value $s_{\min}(x) = \inf \{|\lambda| : \lambda \in \sigma(x)\}$ of
an element $x$ in a unital $C^*$-algebra $\mathcal{A}$. -/
def cstarMinSingularValue (x : 𝒜) : ℝ := sInf (norm '' spectrum ℂ x)

theorem cstarMinSingularValue_def (x : 𝒜) :
    cstarMinSingularValue x = sInf (norm '' spectrum ℂ x) := by rfl

/-- Nonnegativity $0 \le s_{\min}(x)$ in any unital $C^*$-algebra. -/
theorem cstarMinSingularValue_nonneg (x : 𝒜) : 0 ≤ cstarMinSingularValue x :=
  Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z

/-- In a nontrivial unital $C^*$-algebra, $s_{\min}(x)$ is attained on $\sigma(x)$. -/
theorem isLeast_image_norm_spectrum_cstarMinSingularValue [Nontrivial 𝒜] (x : 𝒜) :
    IsLeast (norm '' spectrum ℂ x) (cstarMinSingularValue x) := by
  obtain ⟨a, ha⟩ := ((spectrum.isCompact x).image continuous_norm).exists_isLeast
    ((spectrum.nonempty x).image norm)
  rwa [cstarMinSingularValue_def, ha.csInf_eq]

/-- Upper bound $s_{\min}(x) \le \|x\|$ in any unital $C^*$-algebra. -/
theorem cstarMinSingularValue_le_norm (x : 𝒜) : cstarMinSingularValue x ≤ ‖x‖ := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · rw [cstarMinSingularValue_def, spectrum.of_subsingleton (R := ℂ) x, Subsingleton.elim x 0,
      Set.image_empty, Real.sInf_empty, norm_zero]
  · obtain ⟨z, hz⟩ := spectrum.nonempty x
    exact ((isLeast_image_norm_spectrum_cstarMinSingularValue x).2 ⟨z, hz, rfl⟩).trans
      (spectrum.norm_le_norm_of_mem hz)

@[simp] theorem cstarMinSingularValue_neg (x : 𝒜) :
    cstarMinSingularValue (-x) = cstarMinSingularValue x := by
  rw [cstarMinSingularValue_def, cstarMinSingularValue_def, ← spectrum.neg_eq]
  congr 1; ext t; simp only [Set.mem_image, Set.mem_neg]
  exact ⟨fun ⟨z, hz, ht⟩ ↦ ⟨-z, hz, by rw [norm_neg, ht]⟩,
    fun ⟨z, hz, ht⟩ ↦ ⟨-z, by simpa using hz, by rw [norm_neg, ht]⟩⟩

/-- Invariance of `cstarMinSingularValue` under any injective unital $*$-homomorphism. -/
theorem cstarMinSingularValue_map_of_injective {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    (x : 𝒜) : cstarMinSingularValue (φ x) = cstarMinSingularValue x := by
  rw [cstarMinSingularValue_def, cstarMinSingularValue_def, starAlgHom_spectrum_map hφ]

/-- Invariance of `cstarMinSingularValue` under any unital $*$-algebra equivalence. -/
theorem cstarMinSingularValue_map_equiv (e : 𝒜 ≃⋆ₐ[ℂ] ℬ) (x : 𝒜) :
    cstarMinSingularValue (e x) = cstarMinSingularValue x := by
  have hsp : spectrum ℂ (e x) = spectrum ℂ x := AlgEquiv.spectrum_eq e.toAlgEquiv x
  rw [cstarMinSingularValue_def, cstarMinSingularValue_def, hsp]

/-- In a nontrivial unital $C^*$-algebra, $s_{\min}(x) = 0$ if and only if $x$ is not invertible. -/
theorem cstarMinSingularValue_eq_zero_iff_not_isUnit [Nontrivial 𝒜] (x : 𝒜) :
    cstarMinSingularValue x = 0 ↔ ¬ IsUnit x := by
  rw [← spectrum.zero_notMem_iff ℂ, not_not]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ le_antisymm
    ((isLeast_image_norm_spectrum_cstarMinSingularValue x).2 ⟨0, h0, norm_zero⟩)
    (cstarMinSingularValue_nonneg x)⟩
  have hmem := (isLeast_image_norm_spectrum_cstarMinSingularValue x).1
  rw [h0] at hmem; rcases hmem with ⟨z, hz, hzn⟩; rwa [norm_eq_zero.mp hzn] at hz

/-- For a normal element $x$ in a unital $C^*$-algebra, $s_{\min}(x^2) = s_{\min}(x)^2$. -/
theorem cstarMinSingularValue_sq (x : 𝒜) [IsStarNormal x] :
    cstarMinSingularValue (x ^ 2) = cstarMinSingularValue x ^ 2 := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · rw [cstarMinSingularValue_def, cstarMinSingularValue_def,
      spectrum.of_subsingleton (R := ℂ) (x ^ 2), spectrum.of_subsingleton (R := ℂ) x,
      Set.image_empty, Real.sInf_empty, zero_pow two_ne_zero]
  · have hsp : spectrum ℂ (x ^ 2) = (fun z : ℂ ↦ z ^ 2) '' spectrum ℂ x := by
      have hid : x ^ 2 = cfc (fun z : ℂ ↦ z ^ 2) x := by
        rw [cfc_pow (R := ℂ) (fun z : ℂ ↦ z) 2 x, cfc_id' ℂ x]
      rw [hid, cfc_map_spectrum (R := ℂ) (fun z : ℂ ↦ z ^ 2) x]
    have himg : norm '' spectrum ℂ (x ^ 2) = (fun t : ℝ ↦ t ^ 2) '' (norm '' spectrum ℂ x) := by
      rw [hsp, Set.image_image, Set.image_image]; exact Set.image_congr fun z _ ↦ norm_pow z 2
    have hleast := isLeast_image_norm_spectrum_cstarMinSingularValue x
    refine (isLeast_image_norm_spectrum_cstarMinSingularValue (x ^ 2)).unique ?_
    rw [himg]; refine ⟨⟨cstarMinSingularValue x, hleast.1, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_⟩
    exact pow_le_pow_left₀ (cstarMinSingularValue_nonneg x) (hleast.2 ht) 2

end CStarMinSingularValue

/-! ### Modulus Identities and the Unilateral Shift on $\ell^2(\mathbb{N})$ -/

section ModulusAndShift

open ContinuousLinearMap

/-- Compatibility of `cstarMinSingularValue` and `minSingularValue` for normal operators on a
complex Hilbert space. -/
theorem cstarMinSingularValue_eq_minSingularValue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) [IsStarNormal T] :
    cstarMinSingularValue T = minSingularValue T :=
  (minSingularValue_eq_sInf_spectrum T).symm

/-- For a normal bounded operator $T \in \mathcal{B}(H)$ on a nontrivial Hilbert space $H$,
$s_{\min}(T) \ne 0$ if and only if $T$ is invertible. -/
theorem minSingularValue_ne_zero_iff_isUnit_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H} [IsStarNormal T] :
    minSingularValue T ≠ 0 ↔ IsUnit T := by
  rw [← cstarMinSingularValue_eq_minSingularValue, ne_eq,
    cstarMinSingularValue_eq_zero_iff_not_isUnit, not_not]

/-- For a self-adjoint bounded operator $T \in \mathcal{B}(H)$ on a nontrivial Hilbert space $H$,
$s_{\min}(T) \ne 0$ if and only if $T$ is invertible. -/
theorem minSingularValue_ne_zero_iff_isUnit_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : minSingularValue T ≠ 0 ↔ IsUnit T := by
  have : IsStarNormal T := hT.isStarNormal
  exact minSingularValue_ne_zero_iff_isUnit_of_isStarNormal

/-- The smallest singular value of the modulus $|T|$ equals $s_{\min}(T)$. -/
@[simp] theorem minSingularValue_modulus {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    minSingularValue T.modulus = minSingularValue T := by
  simp only [minSingularValue_def, norm_modulus_apply]

/-- For any bounded linear operator $T : H_1 \to H_2$ between complex Hilbert spaces,
$s_{\min}(T) = \sqrt{s_{\min}(T^* T)}$. -/
theorem minSingularValue_eq_sqrt_adjoint_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    minSingularValue T = Real.sqrt (minSingularValue (T.adjoint.comp T)) := by
  have : IsStarNormal T.modulus := T.isSelfAdjoint_modulus.isStarNormal
  have hsq_eq : T.adjoint.comp T = T.modulus ^ 2 := by rw [sq, mul_def, T.modulus_comp_modulus]
  rw [hsq_eq, ← cstarMinSingularValue_eq_minSingularValue (T.modulus ^ 2),
    cstarMinSingularValue_sq, cstarMinSingularValue_eq_minSingularValue,
    minSingularValue_modulus, Real.sqrt_sq (minSingularValue_nonneg T)]

/-- The forward unilateral shift as a linear isometry on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def unilateralShiftₗᵢ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ if n = 0 then 0 else x (n - 1), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ← summable_nat_add_iff 1]
    exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)⟩
  map_add' x y := by
    ext n; rcases n with _ | n
    · exact (add_zero (0 : ℂ)).symm
    · rfl
  map_smul' c x := by
    ext n; rcases n with _ | n
    · exact (smul_zero c).symm
    · rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne',
      lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    have hsum : Summable (fun n : ℕ ↦
        ‖(if n = 0 then (0 : ℂ) else x (n - 1))‖ ^ (2 : ℝ≥0∞).toReal) := by
      rw [← summable_nat_add_iff 1]; exact (memℓp_gen_iff hp).mp (lp.memℓp x)
    change (∑' n : ℕ, ‖(if n = 0 then (0 : ℂ) else x (n - 1))‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [hsum.tsum_eq_zero_add]; simp

/-- The forward unilateral shift $S \in \mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
def unilateralShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralShiftₗᵢ.toContinuousLinearMap

theorem unilateralShift_def : unilateralShift = unilateralShiftₗᵢ.toContinuousLinearMap := by rfl

@[simp, grind =] theorem unilateralShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralShift x 0 = 0 := by rfl

@[simp, grind =] theorem unilateralShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralShift x (n + 1) = x n := by rfl

@[simp] theorem norm_unilateralShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖unilateralShift x‖ = ‖x‖ := unilateralShiftₗᵢ.norm_map x

private lemma nontrivial_lp_nat : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), 0, fun h ↦ ?_⟩
  have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) h; simp at h0

/-- The forward unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ has $s_{\min}(S) = 1$. -/
@[simp] theorem minSingularValue_unilateralShift : minSingularValue unilateralShift = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := nontrivial_lp_nat
  have heq : unilateralShift =
      unilateralShiftₗᵢ.toContinuousLinearMap ∘L (1 : _ →L[ℂ] _) := (comp_id _).symm
  rw [heq, minSingularValue_linearIsometry_comp, minSingularValue_one]

/-- The forward unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is not invertible. -/
theorem not_isUnit_unilateralShift : ¬ IsUnit unilateralShift := by
  intro hu
  have heq := apply_ringInverse_apply hu (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
  have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) heq; simp at h0

/-- Infinite-dimensional counterexample witnessing $T \in \mathcal{B}(\ell^2(\mathbb{N}))$ with
$s_{\min}(T) \ne 0$ and $T$ not invertible. -/
theorem exists_minSingularValue_ne_zero_and_not_isUnit :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      minSingularValue T ≠ 0 ∧ ¬ IsUnit T :=
  ⟨unilateralShift, by rw [minSingularValue_unilateralShift]; exact one_ne_zero,
    not_isUnit_unilateralShift⟩

private lemma star_unilateralShift_single_zero :
    (star unilateralShift) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [star_eq_adjoint, adjoint_inner_left, lp.inner_single_left]; simp

/-- The backward unilateral shift $S^*$ on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies
$s_{\min}(S^*) = 0$. -/
@[simp] theorem minSingularValue_star_unilateralShift :
    minSingularValue (star unilateralShift) = 0 := by
  refine le_antisymm ?_ (minSingularValue_nonneg (star unilateralShift))
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hv : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact (minSingularValue_le_of_norm_eq_one (star unilateralShift) hv).trans
    (by rw [star_unilateralShift_single_zero, norm_zero])

/-- For the unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$, the self-adjoint block
dilation $\begin{bmatrix} 0 & S^* \\ S & 0 \end{bmatrix}$ has smallest singular value $0$. -/
theorem minSingularValue_offDiag_unilateralShift :
    minSingularValue (piLpStarAlgEquiv (H := lp (fun _ : ℕ ↦ ℂ) 2) (n := Fin 2)
      (CStarMatrix.ofMatrix (Matrix.of
        ![![0, star unilateralShift], ![unilateralShift, 0]]))) = 0 := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let M : CStarMatrix (Fin 2) (Fin 2) (H₀ →L[ℂ] H₀) :=
    CStarMatrix.ofMatrix (Matrix.of ![![0, star unilateralShift], ![unilateralShift, 0]])
  let e₀ : H₀ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let w : PiLp 2 (fun _ : Fin 2 ↦ H₀) := piLpSingle (Fin 2) 1 e₀
  have hw : ‖w‖ = 1 := by
    simp [w, e₀, PiLp.norm_single, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hMw : piLpStarAlgEquiv (H := H₀) (n := Fin 2) M w = 0 := by
    ext i : 1; rw [piLpStarAlgEquiv_apply, Fin.sum_univ_two, PiLp.zero_apply]
    fin_cases i
    · suffices (star unilateralShift) e₀ = 0 by simpa [M, w] using this
      exact star_unilateralShift_single_zero
    · simp [M, w, e₀]
  refine le_antisymm ?_
    (minSingularValue_nonneg (piLpStarAlgEquiv (H := H₀) (n := Fin 2) M))
  exact (minSingularValue_le_of_norm_eq_one (piLpStarAlgEquiv (H := H₀) (n := Fin 2) M)
    hw).trans (by rw [hMw, norm_zero])

/-- The modulus $|S| = \sqrt{S^* S}$ of the forward unilateral shift is the identity operator. -/
@[simp] theorem modulus_unilateralShift : unilateralShift.modulus = 1 := by
  symm; refine eq_modulus_iff.mpr ⟨isPositive_one, ?_⟩
  refine ContinuousLinearMap.ext fun x ↦ (ext_inner_left ℂ) fun y ↦ ?_
  rw [comp_apply, one_apply_eq_self, one_apply_eq_self, comp_apply, adjoint_inner_right]
  exact (unilateralShiftₗᵢ.inner_map_map y x).symm

/-- For the forward unilateral shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$s_{\min}(|S^*|) \ne s_{\min}(|S|)$. -/
theorem minSingularValue_modulus_star_unilateralShift_ne :
    minSingularValue (star unilateralShift).modulus ≠
      minSingularValue unilateralShift.modulus := by
  rw [minSingularValue_modulus, minSingularValue_modulus,
    minSingularValue_star_unilateralShift, minSingularValue_unilateralShift]
  exact zero_ne_one

end ModulusAndShift

/-! ### Clifford Pseudospectrum, Quadratic Pseudospectrum, and Symmetries -/

section CliffordPseudospectrum

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ] {d : ℕ}

/-- The *Clifford pseudospectrum* $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}) =
s_{\min}(L_{\boldsymbol{\lambda}}(\mathbb{A}))$ of $A : \mathrm{Fin}\,d \to \mathcal{A}$ at
$\boldsymbol{\lambda} \in \mathbb{R}^d$. -/
def cliffordPseudospectrum (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  cstarMinSingularValue (spectralLocalizer A lam)

theorem cliffordPseudospectrum_def [PartialOrder 𝒜] [StarOrderedRing 𝒜] (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam = cstarMinSingularValue (spectralLocalizer A lam) := by rfl

theorem cliffordPseudospectrum_eq_sInf (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam = sInf (norm '' spectrum ℂ (spectralLocalizer A lam)) := by rfl

/-- Nonnegativity $0 \le \mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A})$ of the Clifford
pseudospectrum. -/
theorem cliffordPseudospectrum_nonneg (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cliffordPseudospectrum A lam := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  exact cstarMinSingularValue_nonneg _

/-- Invariance of `cliffordPseudospectrum` under any injective unital $*$-homomorphism. -/
theorem cliffordPseudospectrum_comp_of_injective {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum (φ ∘ A) lam = cliffordPseudospectrum A lam := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let _ : PartialOrder ℬ := CStarAlgebra.spectralOrder ℬ
  let _ : StarOrderedRing ℬ := CStarAlgebra.spectralOrderedRing ℬ
  rw [cliffordPseudospectrum_def, cliffordPseudospectrum_def, ← mapStarAlgHom_spectralLocalizer,
    cstarMinSingularValue_map_of_injective (mapStarAlgHom_injective hφ)]

/-- Representation independence of the Clifford pseudospectrum across Clifford representations
$\Gamma : \mathrm{Fin}\,d \to M_r(\mathbb{C})$ of size $r \ge 1$. -/
theorem cstarMinSingularValue_spectralLocalizerWith_eq [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    {r : ℕ} [NeZero r] {Γ : Fin d → Matrix (Fin r) (Fin r) ℂ} (hΓ : IsCliffordRep Γ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    cstarMinSingularValue (spectralLocalizerWith Γ A lam) = cliffordPseudospectrum A lam := by
  rw [cliffordPseudospectrum_eq_sInf, cstarMinSingularValue_def, spectralLocalizer_def,
    image_norm_spectrum_spectralLocalizerWith_eq hΓ (isCliffordRep_stdGamma d) A lam]

private def scalarTensorStarAlgHom (r : ℕ) : 𝒜 →⋆ₐ[ℂ] CStarMatrix (Fin r) (Fin r) 𝒜 where
  toFun a := cstarTensorMatrix a 1
  map_one' := cstarTensorMatrix_one_one
  map_mul' a b := by rw [cstarTensorMatrix_mul, Matrix.mul_one]
  map_zero' := cstarTensorMatrix_zero_left 1
  map_add' a b := cstarTensorMatrix_add_left a b 1
  commutes' z := by
    ext p q
    rw [cstarTensorMatrix_apply, CStarMatrix.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Matrix.one_apply_ne hpq]
  map_star' a := by rw [star_cstarTensorMatrix, star_one]

private lemma scalarTensorStarAlgHom_injective {r : ℕ} [NeZero r] :
    Function.Injective (scalarTensorStarAlgHom (𝒜 := 𝒜) r) := fun _ _ hab ↦ by
  simpa [scalarTensorStarAlgHom] using congr_fun (congr_fun hab 0) 0

/-- In a nontrivial unital $C^*$-algebra $\mathcal{A}$, the Clifford pseudospectrum vanishes at
$\boldsymbol{\lambda}$ if and only if $\boldsymbol{\lambda} \in \Lambda(\mathbb{A})$. -/
theorem cliffordPseudospectrum_eq_zero_iff_mem_cliffordSpectrum [Nontrivial 𝒜]
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam = 0 ↔ lam ∈ cliffordSpectrum A := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  rw [cliffordPseudospectrum_def, cstarMinSingularValue_eq_zero_iff_not_isUnit,
    mem_cliffordSpectrum_iff]

end CliffordPseudospectrum

/-- On a complex Hilbert space $H$, the Clifford pseudospectrum of self-adjoint operators
$A_1, \dots, A_d \in \mathcal{B}(H)$ equals `minSingularValue (operatorLocalizer A lam)`. -/
theorem cliffordPseudospectrum_eq_minSingularValue_operatorLocalizer {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ}
    {A : Fin d → H →L[ℂ] H} (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam = minSingularValue (operatorLocalizer A lam) := by
  have hL_sa : IsSelfAdjoint (operatorLocalizer A lam) := by
    rw [operatorLocalizer_def, IsSelfAdjoint, ← map_star,
      (isSelfAdjoint_spectralLocalizer hA lam).star_eq]
  have : IsStarNormal (operatorLocalizer A lam) := hL_sa.isStarNormal
  rw [← cstarMinSingularValue_eq_minSingularValue, operatorLocalizer_def,
    cstarMinSingularValue_map_equiv, cliffordPseudospectrum_def]

section GelfandNaimarkAndQuadratic

open CStarAlgebra

/-- Isometric transfer of `cliffordPseudospectrum` to the Hilbert-space `operatorLocalizer` via
the unital universal Gelfand–Naimark representation `unitalGelfandNaimarkRep`. -/
theorem cliffordPseudospectrum_eq_minSingularValue_unitalGelfandNaimarkRep
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] {d : ℕ}
    {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam =
      minSingularValue (operatorLocalizer (unitalGelfandNaimarkRep 𝒜 ∘ A) lam) := by
  have hA' : ∀ j, IsSelfAdjoint ((unitalGelfandNaimarkRep 𝒜 ∘ A) j) := fun j ↦
    (hA j).map (unitalGelfandNaimarkRep 𝒜)
  rw [← cliffordPseudospectrum_comp_of_injective (injective_unitalGelfandNaimarkRep 𝒜) A lam,
    cliffordPseudospectrum_eq_minSingularValue_operatorLocalizer hA' lam]

/-- Lipschitz estimate $|s_{\min}(x) - s_{\min}(y)| \le \|x - y\|$ between normal elements $x, y$
in any unital $C^*$-algebra $\mathcal{A}$. -/
theorem abs_cstarMinSingularValue_sub_le {𝒜 : Type*} [CStarAlgebra 𝒜] (x y : 𝒜)
    [IsStarNormal x] [IsStarNormal y] :
    |cstarMinSingularValue x - cstarMinSingularValue y| ≤ ‖x - y‖ := by
  obtain ⟨H, _, _, _, π, hπ⟩ := exists_unital_isometric_starAlgHom 𝒜
  have hx : IsStarNormal (π x) :=
    ⟨by rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, star_comm_self' x]⟩
  have hy : IsStarNormal (π y) :=
    ⟨by rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, star_comm_self' y]⟩
  rw [← cstarMinSingularValue_map_of_injective hπ.injective x,
    ← cstarMinSingularValue_map_of_injective hπ.injective y,
    cstarMinSingularValue_eq_minSingularValue (π x),
    cstarMinSingularValue_eq_minSingularValue (π y),
    ← hπ.norm_map_of_map_zero (map_zero π) (x - y), map_sub]
  exact abs_minSingularValue_sub_le (π x) (π y)

section PseudospectrumAndQuadratic

variable {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ] {d : ℕ}

private lemma isSelfAdjoint_algebraMap_real (r : ℝ) : IsSelfAdjoint (algebraMap ℝ 𝒜 r) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, Complex.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, Complex.star_def,
    Complex.conj_ofReal, star_one]

private lemma spectralLocalizer_scalar_sq (mu : EuclideanSpace ℝ (Fin d)) :
    spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (mu.ofLp j)) 0 ^ 2 =
      algebraMap ℂ (CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜) ((‖mu‖ : ℂ) ^ 2) := by
  rw [spectralLocalizer_sq]
  have hcomm_zero :
      (∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·),
        cstarTensorMatrix
          (algebraMap ℝ 𝒜 (mu.ofLp j) * algebraMap ℝ 𝒜 (mu.ofLp k) -
            algebraMap ℝ 𝒜 (mu.ofLp k) * algebraMap ℝ 𝒜 (mu.ofLp j))
          (stdGamma d j * stdGamma d k)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [Algebra.commutes (mu.ofLp j) (algebraMap ℝ 𝒜 (mu.ofLp k)), sub_self,
        cstarTensorMatrix_zero_left]
  rw [hcomm_zero, add_zero]
  have hsum : (∑ j : Fin d, (algebraMap ℝ 𝒜 (mu.ofLp j) -
      algebraMap ℝ 𝒜 ((0 : EuclideanSpace ℝ (Fin d)).ofLp j)) ^ 2) =
        algebraMap ℝ 𝒜 (‖mu‖ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (0 : EuclideanSpace ℝ (Fin d)).ofLp j = 0 := rfl
    rw [h0, map_zero, sub_zero, map_pow]
  rw [hsum]; change scalarTensorStarAlgHom (𝒜 := 𝒜) (2 ^ (d / 2)) (algebraMap ℝ 𝒜 (‖mu‖ ^ 2)) = _
  rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, AlgHomClass.commutes, Complex.coe_algebraMap,
    Complex.ofReal_pow]

private lemma norm_spectralLocalizer_scalar_le [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (mu : EuclideanSpace ℝ (Fin d)) :
    ‖spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (mu.ofLp j)) 0‖ ≤ ‖mu‖ := by
  let L : CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜 :=
    spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (mu.ofLp j)) 0
  have hL : IsSelfAdjoint L :=
    isSelfAdjoint_spectralLocalizer (fun j ↦ isSelfAdjoint_algebraMap_real (mu.ofLp j)) 0
  have h1_le : ‖(1 : CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
    · rw [Subsingleton.elim (1 : CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜) 0,
        norm_zero]; exact zero_le_one
    · exact le_of_eq CStarRing.norm_one
  refine (sq_le_sq₀ (norm_nonneg L) (norm_nonneg mu)).mp ?_
  rw [sq, ← CStarRing.norm_star_mul_self, hL.star_eq, ← sq, spectralLocalizer_scalar_sq mu,
    Algebra.algebraMap_eq_smul_one]
  refine (norm_smul_le _ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg mu)]
  exact (mul_le_mul_of_nonneg_left h1_le (sq_nonneg _)).trans_eq (mul_one _)

private lemma cstarMinSingularValue_spectralLocalizer_scalar [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [Nontrivial 𝒜] (mu : EuclideanSpace ℝ (Fin d)) :
    cstarMinSingularValue (spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (mu.ofLp j)) 0) = ‖mu‖ := by
  let L : CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜 :=
    spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (mu.ofLp j)) 0
  have : IsStarNormal L :=
    (isSelfAdjoint_spectralLocalizer (fun j ↦ isSelfAdjoint_algebraMap_real (mu.ofLp j))
      0).isStarNormal
  refine (sq_eq_sq₀ (cstarMinSingularValue_nonneg L) (norm_nonneg mu)).mp ?_
  rw [← cstarMinSingularValue_sq L, spectralLocalizer_scalar_sq mu, cstarMinSingularValue_def,
    spectrum.scalar_eq, Set.image_singleton, csInf_singleton, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg mu)]

/-- Lipschitz bound $|\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}) -
\mu_{\boldsymbol{\nu}}^{\mathrm{C}}(\mathbb{A})| \le \|\boldsymbol{\lambda} - \boldsymbol{\nu}\|$
with respect to the Euclidean norm on $\mathbb{R}^d$. -/
theorem abs_cliffordPseudospectrum_sub_le {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (lam nu : EuclideanSpace ℝ (Fin d)) :
    |cliffordPseudospectrum A lam - cliffordPseudospectrum A nu| ≤ ‖lam - nu‖ := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  have : IsStarNormal (spectralLocalizer A lam) :=
    (isSelfAdjoint_spectralLocalizer hA lam).isStarNormal
  have : IsStarNormal (spectralLocalizer A nu) :=
    (isSelfAdjoint_spectralLocalizer hA nu).isStarNormal
  have hdiff : spectralLocalizer A lam - spectralLocalizer A nu =
      spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 ((nu - lam).ofLp j)) 0 := by
    simp only [spectralLocalizer_def, spectralLocalizerWith_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← cstarTensorMatrix_sub_left]; congr 1
    have h0 : (0 : EuclideanSpace ℝ (Fin d)).ofLp j = 0 := rfl
    have hsub : (nu - lam).ofLp j = nu.ofLp j - lam.ofLp j := rfl
    rw [h0, map_zero, sub_zero, hsub, map_sub]; abel
  rw [cliffordPseudospectrum_def, cliffordPseudospectrum_def]
  exact (abs_cstarMinSingularValue_sub_le _ _).trans
    (hdiff ▸ (norm_spectralLocalizer_scalar_le (nu - lam)).trans_eq (norm_sub_rev nu lam))

/-- The Clifford pseudospectrum $\boldsymbol{\lambda} \mapsto
\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A})$ is $1$-Lipschitz on $\mathbb{R}^d$. -/
theorem lipschitzWith_one_cliffordPseudospectrum {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j)) :
    LipschitzWith 1 (cliffordPseudospectrum A) :=
  LipschitzWith.of_dist_le_mul fun lam nu ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_cliffordPseudospectrum_sub_le hA lam nu

/-- Asymptotic distance bound $|\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}) -
\|\boldsymbol{\lambda}\|| \le \|L_{\boldsymbol{0}}(\mathbb{A})\|$ for Hermitian elements in a
nontrivial unital $C^*$-algebra $\mathcal{A}$. -/
theorem abs_cliffordPseudospectrum_sub_norm_le [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [Nontrivial 𝒜] {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (lam : EuclideanSpace ℝ (Fin d)) :
    |cliffordPseudospectrum A lam - ‖lam‖| ≤ ‖spectralLocalizer A 0‖ := by
  let X := -spectralLocalizer A lam
  let Y := spectralLocalizer (fun j ↦ algebraMap ℝ 𝒜 (lam.ofLp j)) 0
  have : IsStarNormal X := (isSelfAdjoint_spectralLocalizer hA lam).neg.isStarNormal
  have : IsStarNormal Y :=
    (isSelfAdjoint_spectralLocalizer (fun j ↦ isSelfAdjoint_algebraMap_real (lam.ofLp j))
      0).isStarNormal
  have hsum : spectralLocalizer A lam + Y = spectralLocalizer A 0 := by
    simp only [Y, spectralLocalizer_def, spectralLocalizerWith_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← cstarTensorMatrix_add_left]; congr 1
    have h0 : (0 : EuclideanSpace ℝ (Fin d)).ofLp j = 0 := rfl
    rw [h0, map_zero, sub_zero, sub_add_cancel, sub_zero]
  have hXY : ‖X - Y‖ = ‖spectralLocalizer A 0‖ := by
    rw [show X - Y = -(spectralLocalizer A lam + Y) by simp [X]; abel, hsum, norm_neg]
  rw [cliffordPseudospectrum_def, ← cstarMinSingularValue_neg,
    ← cstarMinSingularValue_spectralLocalizer_scalar (𝒜 := 𝒜) lam, ← hXY]
  exact abs_cstarMinSingularValue_sub_le X Y

/-- The Clifford spectrum $\Lambda(\mathbb{A})$ of any $d$-tuple of Hermitian elements in a unital
$C^*$-algebra $\mathcal{A}$ is compact in $\mathbb{R}^d$. -/
theorem isCompact_cliffordSpectrum {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j)) :
    IsCompact (cliffordSpectrum A) := by
  rcases subsingleton_or_nontrivial 𝒜 with hsub | hnt
  · have hemp : cliffordSpectrum A = ∅ := by
      ext lam; rw [mem_cliffordSpectrum_iff]
      simp only [Set.mem_empty_iff_false, iff_false, not_not]
      exact Subsingleton.elim (spectralLocalizer A lam) 1 ▸ isUnit_one
    rw [hemp]; exact isCompact_empty
  · let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
    let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
    have hclosed : IsClosed (cliffordSpectrum A) := by
      have heq : cliffordSpectrum A = cliffordPseudospectrum A ⁻¹' {0} := by
        ext lam; simp [cliffordPseudospectrum_eq_zero_iff_mem_cliffordSpectrum]
      exact heq ▸
        isClosed_singleton.preimage (lipschitzWith_one_cliffordPseudospectrum hA).continuous
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      ‖spectralLocalizer A 0‖).of_isClosed_subset hclosed fun lam hlam ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := (cliffordPseudospectrum_eq_zero_iff_mem_cliffordSpectrum A lam).mpr hlam
    have hbound := abs_cliffordPseudospectrum_sub_norm_le hA lam
    rwa [h0, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg lam)] at hbound

/-! ### Quadratic Pseudospectrum, Commutator Bound, and Symmetries -/

/-- The *quadratic localizer* $Q_{\boldsymbol{\lambda}}(\mathbb{A}) = \sum_{j=1}^d
(A_j - \lambda_j I)^2 \in \mathcal{A}$ associated with $A : \mathrm{Fin}\,d \to \mathcal{A}$ and
$\boldsymbol{\lambda} \in \mathbb{R}^d$. -/
def quadraticLocalizer (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) : 𝒜 :=
  ∑ j, (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) ^ 2

theorem quadraticLocalizer_def (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticLocalizer A lam = ∑ j, (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) ^ 2 := by rfl

/-- When each $A_j$ is self-adjoint, `quadraticLocalizer A lam` is self-adjoint. -/
theorem isSelfAdjoint_quadraticLocalizer {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (lam : EuclideanSpace ℝ (Fin d)) : IsSelfAdjoint (quadraticLocalizer A lam) := by
  rw [quadraticLocalizer_def, IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (((hA j).sub (isSelfAdjoint_algebraMap_real _)).pow 2).star_eq

/-- When each $A_j$ is self-adjoint, `quadraticLocalizer A lam` is nonnegative in the spectral
order $0 \le Q_{\boldsymbol{\lambda}}(\mathbb{A})$. -/
theorem quadraticLocalizer_nonneg [PartialOrder 𝒜] [StarOrderedRing 𝒜] {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticLocalizer A lam := by
  rw [quadraticLocalizer_def]; refine Finset.sum_nonneg fun j _ ↦ ?_
  have hB : IsSelfAdjoint (A j - algebraMap ℝ 𝒜 (lam.ofLp j)) :=
    (hA j).sub (isSelfAdjoint_algebraMap_real _)
  rw [sq]; nth_rw 1 [← hB.star_eq]
  exact star_mul_self_nonneg (A j - algebraMap ℝ 𝒜 (lam.ofLp j))

@[simp] theorem map_quadraticLocalizer (φ : 𝒜 →⋆ₐ[ℂ] ℬ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    φ (quadraticLocalizer A lam) = quadraticLocalizer (φ ∘ A) lam := by
  have halg (t : ℝ) : φ (algebraMap ℝ 𝒜 t) = algebraMap ℝ ℬ t := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, AlgHomClass.commutes,
      ← IsScalarTower.algebraMap_apply ℝ ℂ ℬ]
  simp only [quadraticLocalizer_def, map_sum, map_pow, map_sub, halg, Function.comp_apply]

/-- The *quadratic pseudospectrum* $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A}) =
\sqrt{s_{\min}(Q_{\boldsymbol{\lambda}}(\mathbb{A}))}$ of $A : \mathrm{Fin}\,d \to \mathcal{A}$ at
$\boldsymbol{\lambda} \in \mathbb{R}^d$. -/
def quadraticPseudospectrum (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (cstarMinSingularValue (quadraticLocalizer A lam))

theorem quadraticPseudospectrum_def (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum A lam =
      Real.sqrt (cstarMinSingularValue (quadraticLocalizer A lam)) := by rfl

/-- Nonnegativity $0 \le \mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A})$ of the quadratic
pseudospectrum. -/
theorem quadraticPseudospectrum_nonneg (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticPseudospectrum A lam := Real.sqrt_nonneg _

@[simp] theorem sq_quadraticPseudospectrum (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum A lam ^ 2 = cstarMinSingularValue (quadraticLocalizer A lam) :=
  Real.sq_sqrt (cstarMinSingularValue_nonneg _)

/-- Invariance of `quadraticPseudospectrum` under any injective unital $*$-homomorphism. -/
theorem quadraticPseudospectrum_comp_of_injective {φ : 𝒜 →⋆ₐ[ℂ] ℬ} (hφ : Function.Injective φ)
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum (φ ∘ A) lam = quadraticPseudospectrum A lam := by
  rw [quadraticPseudospectrum_def, quadraticPseudospectrum_def, ← map_quadraticLocalizer,
    cstarMinSingularValue_map_of_injective hφ]

/-- The *quadratic spectrum* $\{\boldsymbol{\lambda} \in \mathbb{R}^d :
Q_{\boldsymbol{\lambda}}(\mathbb{A}) \text{ is not invertible}\}$ of $A : \mathrm{Fin}\,d \to
\mathcal{A}$. -/
def quadraticSpectrum (A : Fin d → 𝒜) : Set (EuclideanSpace ℝ (Fin d)) :=
  {lam | ¬ IsUnit (quadraticLocalizer A lam)}

theorem quadraticSpectrum_def (A : Fin d → 𝒜) :
    quadraticSpectrum A = {lam | ¬ IsUnit (quadraticLocalizer A lam)} := by rfl

@[simp, grind =] theorem mem_quadraticSpectrum_iff {A : Fin d → 𝒜}
    {lam : EuclideanSpace ℝ (Fin d)} :
    lam ∈ quadraticSpectrum A ↔ ¬ IsUnit (quadraticLocalizer A lam) := Iff.rfl

/-- In a nontrivial unital $C^*$-algebra $\mathcal{A}$, the quadratic pseudospectrum vanishes at
$\boldsymbol{\lambda}$ if and only if $\boldsymbol{\lambda}$ belongs to `quadraticSpectrum A`. -/
theorem quadraticPseudospectrum_eq_zero_iff_mem_quadraticSpectrum [Nontrivial 𝒜]
    (A : Fin d → 𝒜) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum A lam = 0 ↔ lam ∈ quadraticSpectrum A := by
  rw [quadraticPseudospectrum_def, Real.sqrt_eq_zero (cstarMinSingularValue_nonneg _),
    cstarMinSingularValue_eq_zero_iff_not_isUnit, mem_quadraticSpectrum_iff]

/-- Commutator bound between the squared Clifford and quadratic pseudospectra:
$|(\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}))^2 -
(\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A}))^2| \le \sum_{j < k} \|[A_j, A_k]\|$. -/
theorem abs_sq_cliffordPseudospectrum_sub_sq_quadraticPseudospectrum_le
    {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    |cliffordPseudospectrum A lam ^ 2 - quadraticPseudospectrum A lam ^ 2| ≤
      ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·), ‖A j * A k - A k * A j‖ := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let L := spectralLocalizer A lam
  let Q₁ : CStarMatrix (Fin (2 ^ (d / 2))) (Fin (2 ^ (d / 2))) 𝒜 :=
    scalarTensorStarAlgHom (2 ^ (d / 2)) (quadraticLocalizer A lam)
  have hL : IsSelfAdjoint L := isSelfAdjoint_spectralLocalizer hA lam
  have : IsStarNormal L := hL.isStarNormal
  have : IsStarNormal (L ^ 2) := (hL.pow 2).isStarNormal
  have : IsStarNormal Q₁ := ((isSelfAdjoint_quadraticLocalizer hA lam).map _).isStarNormal
  have hC : cliffordPseudospectrum A lam ^ 2 = cstarMinSingularValue (L ^ 2) := by
    rw [cliffordPseudospectrum_def]; exact (cstarMinSingularValue_sq L).symm
  have hQ : quadraticPseudospectrum A lam ^ 2 = cstarMinSingularValue Q₁ := by
    rw [sq_quadraticPseudospectrum, ← cstarMinSingularValue_map_of_injective
      (scalarTensorStarAlgHom_injective (𝒜 := 𝒜) (r := 2 ^ (d / 2)))]
  have hdiff : L ^ 2 - Q₁ =
      ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·),
        cstarTensorMatrix (A j * A k - A k * A j) (stdGamma d j * stdGamma d k) := by
    change spectralLocalizer A lam ^ 2 - cstarTensorMatrix (quadraticLocalizer A lam) 1 = _
    rw [spectralLocalizer_sq, quadraticLocalizer_def, add_sub_cancel_left]
  rw [hC, hQ]
  refine (abs_cstarMinSingularValue_sub_le (L ^ 2) Q₁).trans ?_
  rw [hdiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    norm_cstarTensorMatrix_of_mem_unitary (A j * A k - A k * A j)
      ((isCliffordRep_stdGamma d).mul_mem_unitary j k)

/-- For pairwise commuting Hermitian elements $A_1, \dots, A_d \in \mathcal{A}$, the Clifford and
quadratic pseudospectra coincide identically. -/
theorem cliffordPseudospectrum_eq_quadraticPseudospectrum_of_commute
    {A : Fin d → 𝒜} (hA : ∀ j, IsSelfAdjoint (A j))
    (hcomm : Pairwise fun j k ↦ Commute (A j) (A k)) (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A lam = quadraticPseudospectrum A lam := by
  have hle := abs_sq_cliffordPseudospectrum_sub_sq_quadraticPseudospectrum_le hA lam
  have hzero : (∑ j : Fin d, ∑ k ∈ Finset.univ.filter (j < ·), ‖A j * A k - A k * A j‖) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      rw [(hcomm (ne_of_lt (Finset.mem_filter.mp hk).2)).eq, sub_self, norm_zero]
  rw [hzero] at hle
  exact (sq_eq_sq₀ (cliffordPseudospectrum_nonneg A lam)
    (quadraticPseudospectrum_nonneg A lam)).mp (sub_eq_zero.mp (abs_nonpos_iff.mp hle))

private def unitaryConjHom (Q : unitary 𝒜) : 𝒜 →⋆ₐ[ℂ] 𝒜 where
  toFun a := Q.1 * a * star Q.1
  map_one' := by rw [mul_one, Q.2.2]
  map_mul' a b := by
    calc Q.1 * (a * b) * star Q.1
        = Q.1 * a * (star Q.1 * Q.1) * b * star Q.1 := by rw [Q.2.1, mul_one]; simp only [mul_assoc]
      _ = (Q.1 * a * star Q.1) * (Q.1 * b * star Q.1) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Q.2.2]
  map_star' a := by rw [star_mul, star_mul, star_star, mul_assoc]

private lemma unitaryConjHom_injective (Q : unitary 𝒜) :
    Function.Injective (unitaryConjHom Q) := fun a b hab ↦ by
  have h := congrArg (fun x ↦ star Q.1 * x * Q.1) hab
  calc a = (star Q.1 * Q.1) * a * (star Q.1 * Q.1) := by rw [Q.2.1, one_mul, mul_one]
    _ = star Q.1 * (Q.1 * a * star Q.1) * Q.1 := by simp only [mul_assoc]
    _ = star Q.1 * (Q.1 * b * star Q.1) * Q.1 := h
    _ = (star Q.1 * Q.1) * b * (star Q.1 * Q.1) := by simp only [mul_assoc]
    _ = b := by rw [Q.2.1, one_mul, mul_one]

/-- Unitary conjugation invariance of the Clifford pseudospectrum. -/
theorem cliffordPseudospectrum_conj_unitary (Q : unitary 𝒜) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum (fun j ↦ Q.1 * A j * star Q.1) lam = cliffordPseudospectrum A lam :=
  cliffordPseudospectrum_comp_of_injective (unitaryConjHom_injective Q) A lam

/-- Unbundled unitary conjugation invariance of the Clifford pseudospectrum. -/
theorem cliffordPseudospectrum_conj_of_mem_unitary {Q : 𝒜} (hQ : Q ∈ unitary 𝒜) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum (fun j ↦ Q * A j * star Q) lam = cliffordPseudospectrum A lam :=
  cliffordPseudospectrum_conj_unitary ⟨Q, hQ⟩ A lam

/-- Unitary conjugation compatibility of `quadraticLocalizer`. -/
theorem quadraticLocalizer_conj_of_mem_unitary {Q : 𝒜} (hQ : Q ∈ unitary 𝒜) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    Q * quadraticLocalizer A lam * star Q =
      quadraticLocalizer (fun j ↦ Q * A j * star Q) lam :=
  map_quadraticLocalizer (unitaryConjHom ⟨Q, hQ⟩) A lam

/-- Unitary conjugation invariance of the quadratic pseudospectrum. -/
theorem quadraticPseudospectrum_conj_unitary (Q : unitary 𝒜) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum (fun j ↦ Q.1 * A j * star Q.1) lam = quadraticPseudospectrum A lam :=
  quadraticPseudospectrum_comp_of_injective (unitaryConjHom_injective Q) A lam

/-- Unbundled unitary conjugation invariance of the quadratic pseudospectrum. -/
theorem quadraticPseudospectrum_conj_of_mem_unitary {Q : 𝒜} (hQ : Q ∈ unitary 𝒜) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum (fun j ↦ Q * A j * star Q) lam = quadraticPseudospectrum A lam :=
  quadraticPseudospectrum_conj_unitary ⟨Q, hQ⟩ A lam

/-- Exact invariance $Q_{U\boldsymbol{\lambda}}(\hat{\mathbb{A}}) =
Q_{\boldsymbol{\lambda}}(\mathbb{A})$ of the quadratic localizer under $U \in O(d)$. -/
theorem quadraticLocalizer_orthogonalAct {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticLocalizer (orthogonalAct U A) (Matrix.toEuclideanLin U lam) =
      quadraticLocalizer A lam := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (A := U)).mp hU
  let B : Fin d → 𝒜 := fun s ↦ A s - algebraMap ℝ 𝒜 (lam.ofLp s)
  have hshift (j : Fin d) :
      orthogonalAct U A j - algebraMap ℝ 𝒜 ((Matrix.toEuclideanLin U lam).ofLp j) =
        ∑ s, U j s • B s := by
    have htoEuc : (Matrix.toEuclideanLin U lam).ofLp j = ∑ s, U j s * lam.ofLp s := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [orthogonalAct_def, htoEuc, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, mul_smul, ← Algebra.algebraMap_eq_smul_one, ← smul_sub]
  simp only [quadraticLocalizer_def, hshift, sq]
  have hexp (j : Fin d) :
      (∑ r, U j r • B r) * (∑ s, U j s • B s) = ∑ r, ∑ s, (U j r * U j s) • (B r * B s) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ smul_mul_smul_comm _ _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (s : Fin d) :
      (∑ j, (U j r * U j s) • (B r * B s)) = if r = s then B r * B s else 0 := by
    rw [← Finset.sum_smul]
    have hentry : ∑ j, U j r * U j s = (Uᵀ * U) r s := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hentry, hUtU, Matrix.one_apply]; split_ifs <;> simp
  simp_rw [hinner]; simp [B]

/-- Invariance $\mu_{U\boldsymbol{\lambda}}^{\mathrm{Q}}(\hat{\mathbb{A}}) =
\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A})$ of the quadratic pseudospectrum under
$U \in O(d)$. -/
theorem quadraticPseudospectrum_orthogonalAct {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum (orthogonalAct U A) (Matrix.toEuclideanLin U lam) =
      quadraticPseudospectrum A lam := by
  rw [quadraticPseudospectrum_def, quadraticPseudospectrum_def,
    quadraticLocalizer_orthogonalAct hU A lam]

/-- Bundled $O(d)$ action on Hermitian $d$-tuples: for $U \in O(d)$ and Hermitian $A_1, \dots,
A_d \in \mathcal{A}$, every $\hat{A}_j = \sum_s U_{j s} A_s$ is Hermitian and
$\mu_{U\boldsymbol{\lambda}}^{\mathrm{Q}}(\hat{\mathbb{A}}) =
\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A})$. -/
theorem isSelfAdjoint_orthogonalAct_and_quadraticPseudospectrum_eq {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {A : Fin d → 𝒜}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    (∀ j, IsSelfAdjoint (orthogonalAct U A j)) ∧
      quadraticPseudospectrum (orthogonalAct U A) (Matrix.toEuclideanLin U lam) =
        quadraticPseudospectrum A lam :=
  ⟨isSelfAdjoint_orthogonalAct U hA, quadraticPseudospectrum_orthogonalAct hU A lam⟩

/-- Invariance $\mu_{U\boldsymbol{\lambda}}^{\mathrm{C}}(\hat{\mathbb{A}}) =
\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A})$ of the Clifford pseudospectrum under
$U \in O(d)$. -/
theorem cliffordPseudospectrum_orthogonalAct {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Fin d → 𝒜)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum (orthogonalAct U A) (Matrix.toEuclideanLin U lam) =
      cliffordPseudospectrum A lam := by
  rw [cliffordPseudospectrum_eq_sInf, cliffordPseudospectrum_eq_sInf,
    image_norm_spectrum_spectralLocalizer_orthogonalAct hU A lam]

/-- Symmetry of the Clifford pseudospectrum under $U \in O(d)$ when $\hat{\mathbb{A}}$ is unitarily
equivalent to $\mathbb{A}$. -/
theorem cliffordPseudospectrum_toEuclideanLin_eq {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {A : Fin d → 𝒜}
    (hQ : ∃ Q ∈ unitary 𝒜, ∀ j, Q * orthogonalAct U A j * star Q = A j)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A (Matrix.toEuclideanLin U lam) = cliffordPseudospectrum A lam := by
  rcases hQ with ⟨Q, hQu, hQ_conj⟩
  conv_lhs => rw [(funext hQ_conj).symm]
  rw [cliffordPseudospectrum_conj_of_mem_unitary hQu, cliffordPseudospectrum_orthogonalAct hU A]

/-- Symmetry of the quadratic pseudospectrum under $U \in O(d)$ when $\hat{\mathbb{A}}$ is
unitarily equivalent to $\mathbb{A}$. -/
theorem quadraticPseudospectrum_toEuclideanLin_eq {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) {A : Fin d → 𝒜}
    (hQ : ∃ Q ∈ unitary 𝒜, ∀ j, Q * orthogonalAct U A j * star Q = A j)
    (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum A (Matrix.toEuclideanLin U lam) = quadraticPseudospectrum A lam := by
  rcases hQ with ⟨Q, hQu, hQ_conj⟩
  conv_lhs => rw [(funext hQ_conj).symm]
  rw [quadraticPseudospectrum_conj_of_mem_unitary hQu, quadraticPseudospectrum_orthogonalAct hU]

/-- Joint $O(d)$ symmetry of the Clifford and quadratic pseudospectra: if $U \in O(d)$ and there
exists a unitary $Q \in \mathcal{A}$ such that $Q \hat{A}_j Q^* = A_j$ for all $j$, then
$\mu_{U\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A}) =
\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(\mathbb{A})$ and
$\mu_{U\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A}) =
\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A})$. -/
theorem cliffordPseudospectrum_and_quadraticPseudospectrum_toEuclideanLin_eq
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {A : Fin d → 𝒜} (hQ : ∃ Q ∈ unitary 𝒜, ∀ j, Q * orthogonalAct U A j * star Q = A j)
    (lam : EuclideanSpace ℝ (Fin d)) :
    cliffordPseudospectrum A (Matrix.toEuclideanLin U lam) = cliffordPseudospectrum A lam ∧
      quadraticPseudospectrum A (Matrix.toEuclideanLin U lam) = quadraticPseudospectrum A lam :=
  ⟨cliffordPseudospectrum_toEuclideanLin_eq hU hQ lam,
    quadraticPseudospectrum_toEuclideanLin_eq hU hQ lam⟩

end PseudospectrumAndQuadratic

end GelfandNaimarkAndQuadratic

section QuadraticVectorFormula

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ}

/-- Hilbert-space unit-sphere vector-norm characterization of the quadratic pseudospectrum for
self-adjoint bounded operators $A_1, \dots, A_d \in \mathcal{B}(H)$:
$\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(\mathbb{A}) = \inf_{\|v\| = 1}
\sqrt{\sum_j \|A_j v - \lambda_j v\|^2}$. -/
theorem quadraticPseudospectrum_eq_sInf {A : Fin d → H →L[ℂ] H}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    quadraticPseudospectrum A lam =
      sInf ((fun v : H ↦ Real.sqrt (∑ j, ‖A j v - (lam.ofLp j : ℂ) • v‖ ^ 2)) ''
        Metric.sphere 0 1) := by
  let Q : H →L[ℂ] H := quadraticLocalizer A lam
  have hQ_nn : 0 ≤ Q := quadraticLocalizer_nonneg hA lam
  have : IsStarNormal Q := (isSelfAdjoint_quadraticLocalizer hA lam).isStarNormal
  let R : H →L[ℂ] H := CFC.sqrt Q
  have hR_adj : R.adjoint = R := by
    rw [← star_eq_adjoint, (CFC.sqrt_nonneg Q).isSelfAdjoint.star_eq]
  have hR_sq : R.adjoint.comp R = Q := by
    rw [hR_adj, ← mul_def]; exact CFC.sqrt_mul_sqrt_self Q hQ_nn
  have hnorm_R (v : H) : ‖R v‖ = Real.sqrt (∑ j, ‖A j v - (lam.ofLp j : ℂ) • v‖ ^ 2) := by
    have h1 : ⟪v, Q v⟫_ℂ = ((‖R v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hR_sq, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪v, Q v⟫_ℂ = ((∑ j, ‖A j v - (lam.ofLp j : ℂ) • v‖ ^ 2 : ℝ) : ℂ) := by
      rw [show Q = ∑ j, (A j - algebraMap ℝ (H →L[ℂ] H) (lam.ofLp j)) ^ 2 from
        quadraticLocalizer_def A lam, sum_apply, inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set B : H →L[ℂ] H := A j - algebraMap ℝ (H →L[ℂ] H) (lam.ofLp j)
      have hB : B.adjoint = B := by
        rw [← star_eq_adjoint]; refine ((hA j).sub ?_).star_eq
        rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Complex.coe_algebraMap,
          Algebra.algebraMap_eq_smul_one, IsSelfAdjoint, star_smul, Complex.star_def,
          Complex.conj_ofReal, star_one]
      have hBv : B v = A j v - (lam.ofLp j : ℂ) • v := by
        simp [B, IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one]
      rw [sq, mul_apply_eq_comp]; nth_rw 1 [← hB]
      rw [adjoint_inner_right, hBv, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← Complex.ofReal_injective (h1.symm.trans h2), Real.sqrt_sq (norm_nonneg (R v))]
  rw [quadraticPseudospectrum_def, cstarMinSingularValue_eq_minSingularValue]
  change Real.sqrt (minSingularValue Q) = _
  rw [← hR_sq, ← minSingularValue_eq_sqrt_adjoint_comp R]
  simp only [minSingularValue_def, hnorm_R]

/-- On a nontrivial Hilbert space $H$, `quadraticPseudospectrum A lam` is the genuine greatest
lower bound of $v \mapsto \sqrt{\sum_j \|A_j v - \lambda_j v\|^2}$ over the unit sphere. -/
theorem isGLB_quadraticPseudospectrum_sphere [Nontrivial H] {A : Fin d → H →L[ℂ] H}
    (hA : ∀ j, IsSelfAdjoint (A j)) (lam : EuclideanSpace ℝ (Fin d)) :
    IsGLB ((fun v : H ↦ Real.sqrt (∑ j, ‖A j v - (lam.ofLp j : ℂ) • v‖ ^ 2)) ''
      Metric.sphere 0 1) (quadraticPseudospectrum A lam) := by
  rw [quadraticPseudospectrum_eq_sInf hA lam]
  refine isGLB_csInf (unit_sphere_nonempty.image _) ⟨0, ?_⟩
  rintro _ ⟨v, -, rfl⟩; exact Real.sqrt_nonneg _

end QuadraticVectorFormula

end Papers.arxiv_2402_15934
