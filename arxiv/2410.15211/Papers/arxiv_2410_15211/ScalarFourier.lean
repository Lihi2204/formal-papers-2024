module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v1), https://arxiv.org/abs/2410.15211v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15211.Basic
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Scalar Fourier Analysis on Compact Groups

Formalization under standard Lean axioms of the scalar Fourier transform on a compact
Hausdorff group $G$, its bridge to `vectorFourier` at $A = \mathbb{C}$, the direct-sum Banach
spaces $\ell^p\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$,
$\ell^\infty\text{-}\bigoplus B(H_\sigma)$, and $c_0\text{-}\bigoplus B(H_\sigma)$, the
Hilbert–Schmidt Plancherel space, boundedness on $L^1(G)$, the Riemann–Lebesgue lemma, and the
Plancherel theorem with abelian exactness and the $S_3$ counterexample.

## Main declarations

* Section 3 (lines 73–80): `Papers.arxiv_2410_15211.scalarFourierOp`, `scalarFourierOp_def`,
  `norm_scalarFourierOp_le`, `vectorFourier_complex_apply`, `norm_vectorFourier_complex_eq`,
  `sum_norm_sq_vectorFourier_complex_eq`.
* Section 3, items (1)–(3) (lines 83–92): `ScalarOperatorAmbient`, `MemScalarEllP`,
  `ScalarEllPDirectSum`, `scalarEllPDirectSumEquivLp`, `ScalarEllInftyDirectSum`,
  `scalarEllInftyDirectSumEquivLp`, `scalarC0Submodule`,
  `mem_scalarC0Submodule_iff_tendsto_cofinite`, `ScalarC0DirectSum`,
  `MemScalarHilbertSchmidt`, `ScalarHilbertSchmidtDirectSum`, `scalarHilbertSchmidtEquivLp`.
* Section 3, Theorems 3.1–3.3 (lines 97–110): `scalarFourierEllInftyCLM`,
  `scalarFourier_mem_c0`, `scalarFourierC0CLM`, `scalarPlancherelEquiv`, `scalarFourierEllTwo`,
  `norm_scalarFourierEllTwo_le`, `repDimNat_eq_one_of_commGroup`, `scalarPlancherelAbelianEquiv`,
  `exists_repDimNat_ge_two_perm3`, `not_isometry_scalarFourier_ell2_opNorm_perm3`.

## Formalization Notes

* **Section 3, Theorem 3.3 (`arXiv:2410.15211v1`, lines 105–109)**: Section 3 item (1)
  (lines 84–85) defines $\ell^p\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ with the
  operator norm $\|T_\sigma\|_{B(H_\sigma)}$, and Theorem 3.3 (lines 105–109) states that
  $f \mapsto \widehat{f}$ is an isometric isomorphism $L^2(G) \cong
  \ell^2\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ for every compact group $G$.
  For abelian $G$, every $\sigma \in \widehat{G}$ has $d_\sigma = 1$
  (`repDimNat_eq_one_of_commGroup`), so both norms coincide and the isometry holds
  (`scalarPlancherelAbelianEquiv`). In general, the map into `ScalarEllPDirectSum G 2` is only
  a contraction (`norm_scalarFourierEllTwo_le`), while the true Plancherel isometry uses the
  Hilbert–Schmidt norm (`ScalarHilbertSchmidtDirectSum` and `scalarPlancherelEquiv`). On $S_3$
  (`Equiv.Perm (Fin 3)` with discrete topology), some $\sigma \in \widehat{G}$ has
  $d_\sigma \ge 2$ (`exists_repDimNat_ge_two_perm3`), and the synthesized $L^2(G)$ function $f$
  with $\widehat{f}(\sigma) = \mathrm{id}_{H_\sigma}$ and $\widehat{f}(\tau) = 0$ for
  $\tau \neq \sigma$ has $\|\widehat{f}\|_{\ell^2\text{-}\bigoplus B(H_\tau)} =
  \sqrt{d_\sigma} < d_\sigma = \|f\|_{L^2(G)}$ (`not_isometry_scalarFourier_ell2_opNorm_perm3`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_15211

/-! ### Finite-dimensional Hilbert–Schmidt and trace helpers -/

section HilbertSchmidtHelpers

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The squared Hilbert–Schmidt norm of `T : repSpace σ →L[ℂ] repSpace σ` equals the sum of
squared norms of its matrix entries in `repBasis σ`. -/
theorem sq_hilbertSchmidtNorm_eq_sum_inner (σ : UnitaryDual G) (T : repSpace σ →L[ℂ] repSpace σ) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖⟪repBasis σ i, T (repBasis σ j)⟫_ℂ‖ ^ 2 := by
  let b := (repBasis σ).toHilbertBasis
  rw [T.sq_hilbertSchmidtNorm b, T.hilbertSchmidtEnergy_eq_tsum_tsum b b, tsum_fintype]
  simp_rw [tsum_fintype]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.2 fun _ _ ↦ by simp)]
  have hsum :
      (∑ j : Fin (repDimNat σ), (∑ i : Fin (repDimNat σ), ‖⟪b i, T (b j)⟫_ℂ‖ₑ ^ 2).toReal) =
        ∑ j : Fin (repDimNat σ), ∑ i : Fin (repDimNat σ),
          ‖⟪repBasis σ i, T (repBasis σ j)⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.toReal_sum (fun _ _ ↦ by simp)]; exact Finset.sum_congr rfl fun i _ ↦ by simp [b]
  rw [hsum, Finset.sum_comm]

/-- Trace of `A.adjoint ∘L B` on `repSpace σ` expressed in `repBasis σ` matrix entries. -/
theorem trace_adjoint_comp_eq_sum_inner_repBasis (σ : UnitaryDual G)
    (A B : repSpace σ →L[ℂ] repSpace σ) :
    LinearMap.trace ℂ (repSpace σ) (A.adjoint ∘L B).toLinearMap =
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        (starRingEnd ℂ) ⟪repBasis σ i, A (repBasis σ j)⟫_ℂ *
          ⟪repBasis σ i, B (repBasis σ j)⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ (repBasis σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ⟪repBasis σ j, A.adjoint (B (repBasis σ j))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  conv_lhs => rw [← (repBasis σ).sum_repr' (A (repBasis σ j)), sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left]

end HilbertSchmidtHelpers

/-! ### Scalar Fourier operator and bridge to Assiamoua's formula -/

section ScalarFourierOp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The operator-valued scalar Fourier transform $\widehat{f}(\sigma) =
\int_G f(x)\,\sigma(x)^*\,dx \in B(H_\sigma)$ of `f : G → ℂ` at `σ : UnitaryDual G`. -/
noncomputable def scalarFourierOp (f : G → ℂ) (σ : UnitaryDual G) : repSpace σ →L[ℂ] repSpace σ :=
  (TauCeti.IrrepClass.model σ).fourierOp f

/-- Unfolding identity for `scalarFourierOp` as a Bochner integral against `TauCeti.haarProb G`. -/
lemma scalarFourierOp_def (f : G → ℂ) (σ : UnitaryDual G) :
    scalarFourierOp f σ = ∫ x : G, f x • (repHom σ x).adjoint ∂TauCeti.haarProb G := by
  rw [scalarFourierOp, TauCeti.IrrepModel.fourierOp_def, repHom_def]; rfl

/-- Almost-everywhere congruence for `scalarFourierOp`. -/
theorem scalarFourierOp_congr_ae {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[TauCeti.haarProb G] f₂)
    (σ : UnitaryDual G) : scalarFourierOp f₁ σ = scalarFourierOp f₂ σ :=
  (TauCeti.IrrepClass.model σ).fourierOp_congr_ae h

/-- The scalar Fourier operator of `0` is `0`. -/
@[simp, grind =] lemma scalarFourierOp_zero (σ : UnitaryDual G) :
    scalarFourierOp (0 : G → ℂ) σ = 0 := (TauCeti.IrrepClass.model σ).fourierOp_zero

/-- Negation compatibility of `scalarFourierOp`. -/
@[simp] lemma scalarFourierOp_neg (f : G → ℂ) (σ : UnitaryDual G) :
    scalarFourierOp (-f) σ = -scalarFourierOp f σ := (TauCeti.IrrepClass.model σ).fourierOp_neg f

/-- Scalar homogeneity of `scalarFourierOp`. -/
@[simp] theorem scalarFourierOp_smul (c : ℂ) (f : G → ℂ) (σ : UnitaryDual G) :
    scalarFourierOp (c • f) σ = c • scalarFourierOp f σ :=
  (TauCeti.IrrepClass.model σ).fourierOp_smul c f

/-- Additivity of `scalarFourierOp` on `L¹(G)`. -/
theorem scalarFourierOp_add {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : Integrable f₂ (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    scalarFourierOp (f₁ + f₂) σ = scalarFourierOp f₁ σ + scalarFourierOp f₂ σ :=
  (TauCeti.IrrepClass.model σ).fourierOp_add hf₁ hf₂

/-- Subtraction compatibility of `scalarFourierOp` on `L¹(G)`. -/
theorem scalarFourierOp_sub {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ (TauCeti.haarProb G))
    (hf₂ : Integrable f₂ (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    scalarFourierOp (f₁ - f₂) σ = scalarFourierOp f₁ σ - scalarFourierOp f₂ σ :=
  (TauCeti.IrrepClass.model σ).fourierOp_sub hf₁ hf₂

/-- Uniform operator-norm bound `‖scalarFourierOp f σ‖ ≤ ∫ x, ‖f x‖ ∂TauCeti.haarProb G`. -/
theorem norm_scalarFourierOp_le {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    ‖scalarFourierOp f σ‖ ≤ ∫ x : G, ‖f x‖ ∂TauCeti.haarProb G := by
  rw [scalarFourierOp_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [norm_smul, (isUnitary_repHom σ).adjoint_eq_inv]
  exact mul_le_of_le_one_right (norm_nonneg _) ((isUnitary_repHom σ).norm_le_one x⁻¹)

/-- Bridge between Assiamoua's formula at `A = ℂ` and `scalarFourierOp`:
`vectorFourier f σ ξ η = ⟪η, scalarFourierOp f σ ξ⟫_ℂ`. -/
theorem vectorFourier_complex_apply {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    vectorFourier f σ ξ η = ⟪η, scalarFourierOp f σ ξ⟫_ℂ := by
  have hinner := (TauCeti.IrrepClass.model σ).inner_fourierOp_right hf η ξ
  change ⟪η, scalarFourierOp f σ ξ⟫_ℂ =
    ∫ x : G, f x * ⟪repHom σ x η, ξ⟫_ℂ ∂TauCeti.haarProb G at hinner
  rw [vectorFourier_apply hf σ ξ η, hinner]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm, ← ContinuousLinearMap.adjoint_inner_right]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma norm_sesqMap_eq_opNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : SesqMap H ℂ) (T : H →L[ℂ] H) (h : ∀ ξ η : H, ψ ξ η = ⟪η, T ξ⟫_ℂ) : ‖ψ‖ = ‖T‖ := by
  refine le_antisymm (sesqMap_opNorm_le_bound (norm_nonneg T) fun ξ η ↦ ?_)
    (T.opNorm_le_bound (norm_nonneg ψ) fun ξ ↦ ?_)
  · rw [h ξ η]
    calc ‖⟪η, T ξ⟫_ℂ‖ ≤ ‖η‖ * ‖T ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (‖T‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg η)
      _ = ‖T‖ * ‖ξ‖ * ‖η‖ := by ring
  · by_cases hTξ : T ξ = 0
    · simp only [hTξ, norm_zero]; exact mul_nonneg (norm_nonneg ψ) (norm_nonneg ξ)
    · have hsq : ‖T ξ‖ * ‖T ξ‖ ≤ (‖ψ‖ * ‖ξ‖) * ‖T ξ‖ := calc
        ‖T ξ‖ * ‖T ξ‖ = ‖(‖T ξ‖ : ℂ) ^ 2‖ := by simp [sq, Complex.norm_real]
        _ = ‖⟪T ξ, T ξ⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
        _ = ‖ψ ξ (T ξ)‖ := by rw [h ξ (T ξ)]
        _ ≤ ‖ψ‖ * ‖ξ‖ * ‖T ξ‖ := norm_sesqMap_apply_le ψ ξ (T ξ)
      exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hTξ)

/-- For `f ∈ L¹(G)`, `‖vectorFourier f σ‖ = ‖scalarFourierOp f σ‖`. -/
theorem norm_vectorFourier_complex_eq {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    ‖vectorFourier f σ‖ = ‖scalarFourierOp f σ‖ :=
  norm_sesqMap_eq_opNorm (vectorFourier f σ) (scalarFourierOp f σ)
    (vectorFourier_complex_apply hf σ)

/-- For `f ∈ L¹(G)`, the squared matrix-entry sum of `vectorFourier f σ` equals
`(scalarFourierOp f σ).hilbertSchmidtNorm ^ 2`. -/
theorem sum_norm_sq_vectorFourier_complex_eq {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    (∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier f σ (repBasis σ j) (repBasis σ i)‖ ^ 2) =
      (scalarFourierOp f σ).hilbertSchmidtNorm ^ 2 := by
  simp_rw [vectorFourier_complex_apply hf σ]
  exact (sq_hilbertSchmidtNorm_eq_sum_inner σ (scalarFourierOp f σ)).symm

end ScalarFourierOp

/-! ### Direct-sum operator spaces $\ell^p\text{-}\bigoplus$, $\ell^\infty\text{-}\bigoplus$,
and $c_0\text{-}\bigoplus$ -/

/-- Ambient product space $\prod_{\sigma \in \widehat{G}} B(H_\sigma)$ of bounded linear operator
families on `UnitaryDual G`. -/
abbrev ScalarOperatorAmbient (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  ∀ σ : UnitaryDual G, repSpace σ →L[ℂ] repSpace σ

/-- Membership predicate for $\ell^p\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$:
uniform operator-norm boundedness when `p = ∞`, and summability of
`σ ↦ d_σ * ‖T σ‖ ^ p.toReal` when `p ≠ ∞`. -/
def MemScalarEllP (G : Type*) [Group G] [TopologicalSpace G] (p : ℝ≥0∞)
    (T : ScalarOperatorAmbient G) : Prop :=
  if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖T σ‖)
  else Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal

section MemScalarEllPAPI

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Unfolding identity for `MemScalarEllP`. -/
lemma memScalarEllP_def (p : ℝ≥0∞) (T : ScalarOperatorAmbient G) :
    MemScalarEllP G p T =
      if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖T σ‖)
      else Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal := by
  rw [MemScalarEllP]

/-- Characterization of `MemScalarEllP G ∞`. -/
@[simp, grind =] lemma memScalarEllP_top_iff (T : ScalarOperatorAmbient G) :
    MemScalarEllP G ∞ T ↔ BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖T σ‖) := by
  simp [MemScalarEllP]

/-- Characterization of `MemScalarEllP G p` for `p ≠ ∞`. -/
theorem memScalarEllP_of_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ∞) (T : ScalarOperatorAmbient G) :
    MemScalarEllP G p T ↔
      Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal := by
  rw [memScalarEllP_def, ite_eq_right hp]

private noncomputable def toScalarLpRaw (p : ℝ≥0∞) (T : ScalarOperatorAmbient G) :
    ∀ σ : UnitaryDual G, repSpace σ →L[ℂ] repSpace σ :=
  fun σ ↦ ((repDimNat σ : ℝ) ^ (1 / p.toReal)) • T σ

private noncomputable def ofScalarLpRaw (p : ℝ≥0∞)
    (w : ∀ σ : UnitaryDual G, repSpace σ →L[ℂ] repSpace σ) : ScalarOperatorAmbient G :=
  fun σ ↦ ((repDimNat σ : ℝ) ^ (1 / p.toReal))⁻¹ • w σ

private lemma ofScalarLpRaw_toScalarLpRaw (p : ℝ≥0∞) (T : ScalarOperatorAmbient G) :
    ofScalarLpRaw p (toScalarLpRaw p T) = T := by
  funext σ; dsimp [ofScalarLpRaw, toScalarLpRaw]
  rw [smul_smul, inv_mul_cancel₀
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos σ)) _).ne', one_smul]

private lemma toScalarLpRaw_ofScalarLpRaw (p : ℝ≥0∞)
    (w : ∀ σ : UnitaryDual G, repSpace σ →L[ℂ] repSpace σ) :
    toScalarLpRaw p (ofScalarLpRaw p w) = w := by
  funext σ; dsimp [toScalarLpRaw, ofScalarLpRaw]
  rw [smul_smul, mul_inv_cancel₀
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos σ)) _).ne', one_smul]

private lemma norm_toScalarLpRaw_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarOperatorAmbient G) (σ : UnitaryDual G) :
    ‖toScalarLpRaw p T σ‖ ^ p.toReal = (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hd_pos : (0 : ℝ) < repDimNat σ := Nat.cast_pos.mpr (repDimNat_pos σ)
  have hr : 0 ≤ (repDimNat σ : ℝ) ^ (1 / p.toReal) := Real.rpow_nonneg hd_pos.le _
  dsimp [toScalarLpRaw]
  rw [norm_smul, Real.norm_of_nonneg hr, Real.mul_rpow hr (norm_nonneg _),
    ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma memScalarEllP_iff_memℓp_toScalarLpRaw {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarOperatorAmbient G) : MemScalarEllP G p T ↔ Memℓp (toScalarLpRaw p T) p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [memScalarEllP_of_ne_top_iff hp, memℓp_gen_iff hp_pos]
  exact summable_congr fun σ ↦ (norm_toScalarLpRaw_rpow hp T σ).symm

private lemma zero_memScalarEllP {p : ℝ≥0∞} [Fact (1 ≤ p)] : MemScalarEllP G p 0 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memScalarEllP_top_iff, ← memℓp_infty_iff]; exact zero_memℓp
  · rw [memScalarEllP_iff_memℓp_toScalarLpRaw hp,
      show toScalarLpRaw p (0 : ScalarOperatorAmbient G) = 0 by
        funext _; exact ContinuousLinearMap.ext fun _ ↦ by simp [toScalarLpRaw]]
    exact zero_memℓp

private lemma neg_memScalarEllP {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ScalarOperatorAmbient G}
    (hT : MemScalarEllP G p T) : MemScalarEllP G p (-T) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memScalarEllP_top_iff, ← memℓp_infty_iff] at hT ⊢; exact hT.neg
  · rw [memScalarEllP_iff_memℓp_toScalarLpRaw hp] at hT ⊢
    rw [show toScalarLpRaw p (-T) = -toScalarLpRaw p T by funext _; simp [toScalarLpRaw]]
    exact hT.neg

private lemma add_memScalarEllP {p : ℝ≥0∞} [Fact (1 ≤ p)] {T₁ T₂ : ScalarOperatorAmbient G}
    (h₁ : MemScalarEllP G p T₁) (h₂ : MemScalarEllP G p T₂) : MemScalarEllP G p (T₁ + T₂) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memScalarEllP_top_iff, ← memℓp_infty_iff] at h₁ h₂ ⊢; exact h₁.add h₂
  · rw [memScalarEllP_iff_memℓp_toScalarLpRaw hp] at h₁ h₂ ⊢
    rw [show toScalarLpRaw p (T₁ + T₂) = toScalarLpRaw p T₁ + toScalarLpRaw p T₂ by
      funext _; simp [toScalarLpRaw, smul_add]]; exact h₁.add h₂

private lemma smul_memScalarEllP {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {T : ScalarOperatorAmbient G}
    (hT : MemScalarEllP G p T) : MemScalarEllP G p (c • T) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memScalarEllP_top_iff, ← memℓp_infty_iff] at hT ⊢; exact hT.const_smul c
  · rw [memScalarEllP_iff_memℓp_toScalarLpRaw hp] at hT ⊢
    rw [show toScalarLpRaw p (c • T) = c • toScalarLpRaw p T by
      funext _; dsimp [toScalarLpRaw]; exact smul_comm _ c _]; exact hT.const_smul c

end MemScalarEllPAPI

/-- The direct-sum Banach space $\ell^p\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$
($1 \le p \le \infty$) of operator families on `UnitaryDual G` satisfying `MemScalarEllP G p`. -/
@[ext]
structure ScalarEllPDirectSum (G : Type*) [Group G] [TopologicalSpace G] (p : ℝ≥0∞) where
  /-- Underlying family of bounded linear operators on `UnitaryDual G`. -/
  toFun : ScalarOperatorAmbient G
  /-- Proof that `toFun` satisfies the weighted $\ell^p$ or $\ell^\infty$ condition. -/
  memScalarEllP : MemScalarEllP G p toFun

/-- The Banach space $\ell^\infty\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$. -/
abbrev ScalarEllInftyDirectSum (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  ScalarEllPDirectSum G ∞

section ScalarEllPDirectSumAPI

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℝ≥0∞}

instance instDFunLikeScalarEllPDirectSum :
    DFunLike (ScalarEllPDirectSum G p) (UnitaryDual G) (fun σ ↦ repSpace σ →L[ℂ] repSpace σ) where
  coe T := T.toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Pointwise evaluation of a constructed element of `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.coe_mk (T : ScalarOperatorAmbient G)
    (h : MemScalarEllP G p T) (σ : UnitaryDual G) :
    (⟨T, h⟩ : ScalarEllPDirectSum G p) σ = T σ := rfl

noncomputable instance instZeroScalarEllPDirectSum [Fact (1 ≤ p)] :
    Zero (ScalarEllPDirectSum G p) := ⟨⟨0, by exact zero_memScalarEllP⟩⟩
noncomputable instance instNegScalarEllPDirectSum [Fact (1 ≤ p)] :
    Neg (ScalarEllPDirectSum G p) :=
  ⟨fun T ↦ ⟨-T.toFun, by exact neg_memScalarEllP T.memScalarEllP⟩⟩
noncomputable instance instAddScalarEllPDirectSum [Fact (1 ≤ p)] :
    Add (ScalarEllPDirectSum G p) :=
  ⟨fun T₁ T₂ ↦ ⟨T₁.toFun + T₂.toFun, by
    exact add_memScalarEllP T₁.memScalarEllP T₂.memScalarEllP⟩⟩
noncomputable instance instSubScalarEllPDirectSum [Fact (1 ≤ p)] :
    Sub (ScalarEllPDirectSum G p) :=
  ⟨fun T₁ T₂ ↦ ⟨T₁.toFun - T₂.toFun, by
    rw [sub_eq_add_neg]
    exact add_memScalarEllP T₁.memScalarEllP (neg_memScalarEllP T₂.memScalarEllP)⟩⟩
noncomputable instance instSMulComplexScalarEllPDirectSum [Fact (1 ≤ p)] :
    SMul ℂ (ScalarEllPDirectSum G p) :=
  ⟨fun c T ↦ ⟨c • T.toFun, by exact smul_memScalarEllP c T.memScalarEllP⟩⟩

/-- Pointwise evaluation of `0` in `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.zero_apply [Fact (1 ≤ p)] (σ : UnitaryDual G) :
    (0 : ScalarEllPDirectSum G p) σ = 0 := rfl

/-- Pointwise evaluation of `-T` in `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.neg_apply [Fact (1 ≤ p)]
    (T : ScalarEllPDirectSum G p) (σ : UnitaryDual G) : (-T) σ = -T σ := rfl

/-- Pointwise evaluation of `T₁ + T₂` in `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.add_apply [Fact (1 ≤ p)]
    (T₁ T₂ : ScalarEllPDirectSum G p) (σ : UnitaryDual G) : (T₁ + T₂) σ = T₁ σ + T₂ σ := rfl

/-- Pointwise evaluation of `T₁ - T₂` in `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.sub_apply [Fact (1 ≤ p)]
    (T₁ T₂ : ScalarEllPDirectSum G p) (σ : UnitaryDual G) : (T₁ - T₂) σ = T₁ σ - T₂ σ := rfl

/-- Pointwise evaluation of `c • T` in `ScalarEllPDirectSum`. -/
@[simp, grind =] lemma ScalarEllPDirectSum.smul_apply [Fact (1 ≤ p)] (c : ℂ)
    (T : ScalarEllPDirectSum G p) (σ : UnitaryDual G) : (c • T) σ = c • T σ := rfl

noncomputable instance instAddCommGroupScalarEllPDirectSum [Fact (1 ≤ p)] :
    AddCommGroup (ScalarEllPDirectSum G p) where
  add_assoc T₁ T₂ T₃ := DFunLike.ext _ _ fun σ ↦ add_assoc (T₁ σ) (T₂ σ) (T₃ σ)
  zero_add T := DFunLike.ext _ _ fun σ ↦ zero_add (T σ)
  add_zero T := DFunLike.ext _ _ fun σ ↦ add_zero (T σ)
  add_comm T₁ T₂ := DFunLike.ext _ _ fun σ ↦ add_comm (T₁ σ) (T₂ σ)
  neg_add_cancel T := DFunLike.ext _ _ fun σ ↦ neg_add_cancel (T σ)
  sub_eq_add_neg T₁ T₂ := DFunLike.ext _ _ fun σ ↦ sub_eq_add_neg (T₁ σ) (T₂ σ)
  nsmul := nsmulRec; zsmul := zsmulRec

noncomputable instance instModuleComplexScalarEllPDirectSum [Fact (1 ≤ p)] :
    Module ℂ (ScalarEllPDirectSum G p) where
  one_smul T := DFunLike.ext _ _ fun σ ↦ one_smul ℂ (T σ)
  mul_smul a b T := DFunLike.ext _ _ fun σ ↦ mul_smul a b (T σ)
  smul_zero a := DFunLike.ext _ _ fun σ ↦ by
    rw [ScalarEllPDirectSum.smul_apply, ScalarEllPDirectSum.zero_apply]
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  smul_add a T₁ T₂ := DFunLike.ext _ _ fun σ ↦ smul_add a (T₁ σ) (T₂ σ)
  add_smul a b T := DFunLike.ext _ _ fun σ ↦ add_smul a b (T σ)
  zero_smul T := DFunLike.ext _ _ fun σ ↦ zero_smul ℂ (T σ)

private noncomputable def scalarEllPLinearEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ScalarEllPDirectSum G p ≃ₗ[ℂ]
      lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) p where
  toFun T := ⟨toScalarLpRaw p T.toFun, (memScalarEllP_iff_memℓp_toScalarLpRaw hp T.toFun).mp
    T.memScalarEllP⟩
  invFun w := ⟨ofScalarLpRaw p w, by
    rw [memScalarEllP_iff_memℓp_toScalarLpRaw hp, toScalarLpRaw_ofScalarLpRaw]; exact lp.memℓp w⟩
  map_add' T₁ T₂ := lp.ext (funext fun σ ↦ by
    have hadd : (T₁ + T₂).toFun σ = T₁.toFun σ + T₂.toFun σ := rfl
    dsimp [toScalarLpRaw]; rw [hadd, smul_add]; rfl)
  map_smul' c T := lp.ext (funext fun σ ↦ by
    have hsmul : (c • T).toFun σ = c • T.toFun σ := rfl
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    dsimp [toScalarLpRaw]; rw [hsmul]; exact smul_comm _ c _)
  left_inv T := DFunLike.ext _ _ fun σ ↦ congrFun (ofScalarLpRaw_toScalarLpRaw p T.toFun) σ
  right_inv w := lp.ext (funext fun σ ↦ congrFun (toScalarLpRaw_ofScalarLpRaw p w) σ)

private lemma norm_scalarEllPLinearEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarEllPDirectSum G p) :
    ‖scalarEllPLinearEquivLp hp T‖ =
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_eq_tsum_rpow hp_pos]
  exact congrArg (· ^ (1 / p.toReal)) (tsum_congr (norm_toScalarLpRaw_rpow hp T.toFun))

private noncomputable def scalarEllInftyLinearEquivLp :
    ScalarEllPDirectSum G ∞ ≃ₗ[ℂ] lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) ∞ where
  toFun T := ⟨T.toFun, memℓp_infty T.memScalarEllP⟩
  invFun w := ⟨w, (memScalarEllP_top_iff _).mpr (lp.memℓp w).bddAbove⟩
  map_add' _ _ := lp.ext rfl
  map_smul' c T := lp.ext (funext fun σ ↦ by
    have hsmul : (c • T).toFun σ = c • T.toFun σ := rfl
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; exact hsmul)
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := lp.ext rfl

private lemma norm_scalarEllInftyLinearEquivLp (T : ScalarEllPDirectSum G ∞) :
    ‖scalarEllInftyLinearEquivLp T‖ = ⨆ σ : UnitaryDual G, ‖T σ‖ := by rw [lp.norm_eq_ciSup]; rfl

noncomputable instance instNormedAddCommGroupScalarEllPDirectSum [Fact (1 ≤ p)] :
    NormedAddCommGroup (ScalarEllPDirectSum G p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun T :=
        if p = ∞ then ⨆ σ : UnitaryDual G, ‖T σ‖
        else (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal) ^ (1 / p.toReal)
      map_zero' := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ← norm_scalarEllInftyLinearEquivLp, map_zero, norm_zero]
        · rw [ite_eq_right hp, ← norm_scalarEllPLinearEquivLp hp, map_zero, norm_zero]
      neg' T := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ite_eq_left rfl, ← norm_scalarEllInftyLinearEquivLp,
            ← norm_scalarEllInftyLinearEquivLp, map_neg, norm_neg]
        · simp only [ite_eq_right hp, ← norm_scalarEllPLinearEquivLp hp, map_neg, norm_neg]
      add_le' T₁ T₂ := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
            ← norm_scalarEllInftyLinearEquivLp, ← norm_scalarEllInftyLinearEquivLp,
            ← norm_scalarEllInftyLinearEquivLp, map_add]; exact norm_add_le _ _
        · simp only [ite_eq_right hp, ← norm_scalarEllPLinearEquivLp hp, map_add]
          exact norm_add_le _ _
      eq_zero_of_map_eq_zero' T h0 := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ← norm_scalarEllInftyLinearEquivLp, norm_eq_zero] at h0
          exact scalarEllInftyLinearEquivLp.injective (h0.trans (map_zero _).symm)
        · rw [ite_eq_right hp, ← norm_scalarEllPLinearEquivLp hp, norm_eq_zero] at h0
          exact (scalarEllPLinearEquivLp hp).injective (h0.trans (map_zero _).symm) }

/-- Exact norm formula on `ScalarEllPDirectSum G ∞`. -/
@[simp, grind =] theorem norm_scalarEllPDirectSum_top (T : ScalarEllPDirectSum G ∞) :
    ‖T‖ = ⨆ σ : UnitaryDual G, ‖T σ‖ := rfl

/-- Exact norm formula on `ScalarEllPDirectSum G p` for `1 ≤ p < ∞`. -/
theorem norm_scalarEllPDirectSum_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarEllPDirectSum G p) :
    ‖T‖ = (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal) ^ (1 / p.toReal) :=
  ite_eq_right hp

private lemma norm_scalarEllPLinearEquivLp_eq_norm [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarEllPDirectSum G p) : ‖scalarEllPLinearEquivLp hp T‖ = ‖T‖ :=
  (norm_scalarEllPLinearEquivLp hp T).trans (norm_scalarEllPDirectSum_of_ne_top hp T).symm

private lemma norm_scalarEllInftyLinearEquivLp_eq_norm (T : ScalarEllPDirectSum G ∞) :
    ‖scalarEllInftyLinearEquivLp T‖ = ‖T‖ :=
  (norm_scalarEllInftyLinearEquivLp T).trans (norm_scalarEllPDirectSum_top T).symm

noncomputable instance instNormedSpaceComplexScalarEllPDirectSum [Fact (1 ≤ p)] :
    NormedSpace ℂ (ScalarEllPDirectSum G p) where
  norm_smul_le c T := by
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [← norm_scalarEllInftyLinearEquivLp_eq_norm,
        ← norm_scalarEllInftyLinearEquivLp_eq_norm, LinearEquiv.map_smul]
      exact lp.norm_const_smul_le ENNReal.top_ne_zero c (scalarEllInftyLinearEquivLp T)
    · rw [← norm_scalarEllPLinearEquivLp_eq_norm hp,
        ← norm_scalarEllPLinearEquivLp_eq_norm hp, LinearEquiv.map_smul]
      exact lp.norm_const_smul_le (zero_lt_one.trans_le Fact.out).ne' c
        (scalarEllPLinearEquivLp hp T)

/-- Linear isometric equivalence between `ScalarEllPDirectSum G p` ($1 \le p < \infty$) and
`lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) p`. -/
noncomputable def scalarEllPDirectSumEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ScalarEllPDirectSum G p ≃ₗᵢ[ℂ] lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) p :=
  { scalarEllPLinearEquivLp hp with norm_map' := norm_scalarEllPLinearEquivLp_eq_norm hp }

/-- Coordinate evaluation of `scalarEllPDirectSumEquivLp`. -/
@[simp, grind =] theorem scalarEllPDirectSumEquivLp_apply [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarEllPDirectSum G p) (σ : UnitaryDual G) :
    scalarEllPDirectSumEquivLp hp T σ = ((repDimNat σ : ℝ) ^ (1 / p.toReal)) • T σ := by
  rw [scalarEllPDirectSumEquivLp]; rfl

/-- Coordinate evaluation of `(scalarEllPDirectSumEquivLp hp).symm`. -/
@[simp, grind =] theorem scalarEllPDirectSumEquivLp_symm_apply [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) p) (σ : UnitaryDual G) :
    (scalarEllPDirectSumEquivLp hp).symm w σ = ((repDimNat σ : ℝ) ^ (1 / p.toReal))⁻¹ • w σ := by
  rw [scalarEllPDirectSumEquivLp]; rfl

/-- `p`-th power norm identity on `ScalarEllPDirectSum G p` for `1 ≤ p < ∞`. -/
theorem norm_scalarEllPDirectSum_rpow_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : ScalarEllPDirectSum G p) :
    ‖T‖ ^ p.toReal = ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * ‖T σ‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← (scalarEllPDirectSumEquivLp hp).norm_map, lp.norm_rpow_eq_tsum hp_pos]
  exact tsum_congr (norm_toScalarLpRaw_rpow hp T.toFun)

/-- Linear isometric equivalence between `ScalarEllInftyDirectSum G` and
`lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) ∞`. -/
noncomputable def scalarEllInftyDirectSumEquivLp :
    ScalarEllInftyDirectSum G ≃ₗᵢ[ℂ]
      lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) ∞ :=
  { scalarEllInftyLinearEquivLp with norm_map' := norm_scalarEllInftyLinearEquivLp_eq_norm }

/-- Pointwise evaluation of `scalarEllInftyDirectSumEquivLp`. -/
@[simp, grind =] theorem scalarEllInftyDirectSumEquivLp_apply (T : ScalarEllInftyDirectSum G)
    (σ : UnitaryDual G) : scalarEllInftyDirectSumEquivLp T σ = T σ := by
  dsimp [scalarEllInftyDirectSumEquivLp, scalarEllInftyLinearEquivLp]; rfl

/-- Pointwise evaluation of `scalarEllInftyDirectSumEquivLp.symm`. -/
@[simp, grind =] theorem scalarEllInftyDirectSumEquivLp_symm_apply
    (w : lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) ∞) (σ : UnitaryDual G) :
    scalarEllInftyDirectSumEquivLp.symm w σ = w σ := by
  dsimp [scalarEllInftyDirectSumEquivLp, scalarEllInftyLinearEquivLp]; rfl

/-- Pointwise norm bound `‖T σ‖ ≤ ‖T‖` for `T : ScalarEllInftyDirectSum G`. -/
theorem norm_scalarEllInfty_apply_le (T : ScalarEllInftyDirectSum G) (σ : UnitaryDual G) :
    ‖T σ‖ ≤ ‖T‖ := by
  rw [← scalarEllInftyDirectSumEquivLp.norm_map, ← scalarEllInftyDirectSumEquivLp_apply]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (scalarEllInftyDirectSumEquivLp T) σ

/-- Every direct-sum space `ScalarEllPDirectSum G p` ($1 \le p \le \infty$) is a Banach space. -/
instance instCompleteSpaceScalarEllPDirectSum [Fact (1 ≤ p)] :
    CompleteSpace (ScalarEllPDirectSum G p) := by
  have hcs : ∀ σ : UnitaryDual G, CompleteSpace (repSpace σ →L[ℂ] repSpace σ) :=
    fun _ ↦ inferInstance
  have hlp : CompleteSpace (lp (fun σ : UnitaryDual G ↦ repSpace σ →L[ℂ] repSpace σ) p) :=
    @lp.completeSpace _ _ p (fun _ ↦ inferInstance) _ hcs
  rcases eq_or_ne p ∞ with rfl | hp
  · exact (completeSpace_congr
      (e := (scalarEllInftyDirectSumEquivLp (G := G)).toLinearEquiv.toEquiv)
      (scalarEllInftyDirectSumEquivLp (G := G)).isometry.isUniformEmbedding).mpr hlp
  · exact (completeSpace_congr (e := (scalarEllPDirectSumEquivLp (G := G) hp).toLinearEquiv.toEquiv)
      (scalarEllPDirectSumEquivLp (G := G) hp).isometry.isUniformEmbedding).mpr hlp

end ScalarEllPDirectSumAPI

section ScalarC0DirectSumAPI

/-- The `ℂ`-linear subspace $c_0\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$ of
`ScalarEllInftyDirectSum G` consisting of operator families vanishing at infinity. -/
noncomputable def scalarC0Submodule (G : Type*) [Group G] [TopologicalSpace G] :
    Submodule ℂ (ScalarEllInftyDirectSum G) where
  carrier := {T | ∀ ε : ℝ, 0 < ε → {σ : UnitaryDual G | ε < ‖T σ‖}.Finite}
  zero_mem' ε hε := Set.Finite.subset Set.finite_empty fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq, ScalarEllPDirectSum.zero_apply, norm_zero] at hσ; linarith
  add_mem' {T₁ T₂} h₁ h₂ ε hε :=
    ((h₁ (ε / 2) (half_pos hε)).union (h₂ (ε / 2) (half_pos hε))).subset fun σ hσ ↦ by
      simp only [Set.mem_ofPred_eq, ScalarEllPDirectSum.add_apply] at hσ
      simp only [Set.mem_union, Set.mem_ofPred_eq]; by_contra! hle
      linarith [norm_add_le (T₁ σ) (T₂ σ), hle.1, hle.2]
  smul_mem' c {T} hT ε hε := by
    by_cases hc : c = 0
    · subst hc
      exact Set.Finite.subset Set.finite_empty fun σ hσ ↦ by
        simp only [Set.mem_ofPred_eq, zero_smul, ScalarEllPDirectSum.zero_apply, norm_zero] at hσ
        linarith
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine (hT (ε / ‖c‖) (div_pos hε hc_pos)).subset fun σ hσ ↦ ?_
      simp only [Set.mem_ofPred_eq, ScalarEllPDirectSum.smul_apply, norm_smul] at hσ ⊢
      exact (div_lt_iff₀' hc_pos).mpr hσ

/-- Membership characterization for `scalarC0Submodule`. -/
@[simp, grind =] lemma mem_scalarC0Submodule_iff {G : Type*} [Group G] [TopologicalSpace G]
    (T : ScalarEllInftyDirectSum G) :
    T ∈ scalarC0Submodule G ↔ ∀ ε : ℝ, 0 < ε → {σ : UnitaryDual G | ε < ‖T σ‖}.Finite :=
  Iff.rfl

/-- Equivalence between `T ∈ scalarC0Submodule G` and `Tendsto (fun σ ↦ ‖T σ‖) cofinite (𝓝 0)`. -/
theorem mem_scalarC0Submodule_iff_tendsto_cofinite {G : Type*} [Group G] [TopologicalSpace G]
    (T : ScalarEllInftyDirectSum G) :
    T ∈ scalarC0Submodule G ↔ Tendsto (fun σ : UnitaryDual G ↦ ‖T σ‖) cofinite (𝓝 0) := by
  rw [mem_scalarC0Submodule_iff, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rw [eventually_cofinite]
    refine (h (ε / 2) (half_pos hε)).subset fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hσ
    rw [Set.mem_ofPred_eq]; linarith
  · have hev := h ε hε; rw [eventually_cofinite] at hev
    refine hev.subset fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq] at hσ ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt]; exact hσ.le

/-- The subspace `scalarC0Submodule G` is closed in `ScalarEllInftyDirectSum G`. -/
theorem isClosed_scalarC0Submodule (G : Type*) [Group G] [TopologicalSpace G] :
    IsClosed (scalarC0Submodule G : Set (ScalarEllInftyDirectSum G)) := by
  rw [← closure_subset_iff_isClosed]; intro T hT ε hε
  obtain ⟨S, hS_mem, hdist⟩ := Metric.mem_closure_iff.mp hT (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hdist
  refine (hS_mem (ε / 2) (half_pos hε)).subset fun σ hσ ↦ ?_
  rw [Set.mem_ofPred_eq] at hσ ⊢; by_contra! hle
  have hdiff : ‖(T - S) σ‖ ≤ ‖T - S‖ := norm_scalarEllInfty_apply_le (T - S) σ
  have htri : ‖T σ‖ ≤ ‖(T - S) σ‖ + ‖S σ‖ := by
    simpa [ScalarEllPDirectSum.sub_apply] using norm_add_le ((T - S) σ) (S σ)
  linarith

/-- The Banach space $c_0\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$. -/
abbrev ScalarC0DirectSum (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  ↥(scalarC0Submodule G)

/-- `ScalarC0DirectSum G` is a complete normed space. -/
instance instCompleteSpaceScalarC0DirectSum (G : Type*) [Group G] [TopologicalSpace G] :
    CompleteSpace (ScalarC0DirectSum G) := (isClosed_scalarC0Submodule G).completeSpace_coe

end ScalarC0DirectSumAPI

/-! ### Hilbert–Schmidt direct sum $\ell^2_{\mathrm{HS}}\text{-}\bigoplus_{\sigma \in \widehat{G}}
B(H_\sigma)$ -/

/-- Membership predicate for `ScalarHilbertSchmidtDirectSum G`: summability of
`σ ↦ d_σ * ‖T σ‖_HS ^ 2`. -/
def MemScalarHilbertSchmidt (G : Type*) [Group G] [TopologicalSpace G]
    (T : ScalarOperatorAmbient G) : Prop :=
  Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2

section ScalarHilbertSchmidtAPI

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Unfolding identity for `MemScalarHilbertSchmidt`. -/
lemma memScalarHilbertSchmidt_def (T : ScalarOperatorAmbient G) :
    MemScalarHilbertSchmidt G T =
      Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2 := by
  rw [MemScalarHilbertSchmidt]

/-- Characterization of `MemScalarHilbertSchmidt`. -/
@[simp, grind =] lemma memScalarHilbertSchmidt_iff (T : ScalarOperatorAmbient G) :
    MemScalarHilbertSchmidt G T ↔
      Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2 := by
  rw [MemScalarHilbertSchmidt]

private noncomputable def toHSLpRaw (T : ScalarOperatorAmbient G) :
    ∀ σ : UnitaryDual G, EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ)) :=
  fun σ ↦ WithLp.toLp 2 fun jk : Fin (repDimNat σ) × Fin (repDimNat σ) ↦
    (Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ jk.1, T σ (repBasis σ jk.2)⟫_ℂ

private noncomputable def ofHSLpRaw
    (w : ∀ σ : UnitaryDual G, EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) :
    ScalarOperatorAmbient G :=
  fun σ ↦ LinearMap.toContinuousLinearMap
    { toFun ξ := ∑ i : Fin (repDimNat σ),
        (∑ j : Fin (repDimNat σ),
          ((Real.sqrt (repDimNat σ) : ℂ)⁻¹ * w σ (i, j)) * ⟪repBasis σ j, ξ⟫_ℂ) • repBasis σ i
      map_add' _ _ := by simp only [inner_add_right, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' c ξ := by
        simp only [inner_smul_right, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma inner_ofHSLpRaw_basis
    (w : ∀ σ : UnitaryDual G, EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ)))
    (σ : UnitaryDual G) (i j : Fin (repDimNat σ)) :
    ⟪repBasis σ i, ofHSLpRaw w σ (repBasis σ j)⟫_ℂ =
      (Real.sqrt (repDimNat σ) : ℂ)⁻¹ * w σ (i, j) := by
  have horth := orthonormal_iff_ite.mp (repBasis σ).orthonormal
  dsimp [ofHSLpRaw]; simp [inner_sum (𝕜 := ℂ), inner_smul_right, horth]

private lemma toHSLpRaw_ofHSLpRaw
    (w : ∀ σ : UnitaryDual G, EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) :
    toHSLpRaw (ofHSLpRaw w) = w := by
  funext σ; ext ⟨i, j⟩
  have hsqrt : (Real.sqrt (repDimNat σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (repDimNat_pos σ))).ne'
  dsimp [toHSLpRaw]; rw [inner_ofHSLpRaw_basis, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

private lemma ofHSLpRaw_toHSLpRaw (T : ScalarOperatorAmbient G) :
    ofHSLpRaw (toHSLpRaw T) = T := by
  funext σ; refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hsqrt : (Real.sqrt (repDimNat σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (repDimNat_pos σ))).ne'
  have hbasis : ∀ j : Fin (repDimNat σ),
      ofHSLpRaw (toHSLpRaw T) σ (repBasis σ j) = T σ (repBasis σ j) := fun j ↦ by
    conv_lhs => rw [← (repBasis σ).sum_repr' (ofHSLpRaw (toHSLpRaw T) σ (repBasis σ j))]
    conv_rhs => rw [← (repBasis σ).sum_repr' (T σ (repBasis σ j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_ofHSLpRaw_basis]
    change ((Real.sqrt (repDimNat σ) : ℂ)⁻¹ *
      ((Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ i, T σ (repBasis σ j)⟫_ℂ)) • repBasis σ i = _
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  conv_lhs => rw [← (repBasis σ).sum_repr' ξ, map_sum]
  conv_rhs => rw [← (repBasis σ).sum_repr' ξ, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_smul, hbasis j]

private lemma norm_sq_toHSLpRaw (T : ScalarOperatorAmbient G) (σ : UnitaryDual G) :
    ‖toHSLpRaw T σ‖ ^ 2 = (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_eq_sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖(Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ i, T σ (repBasis σ j)⟫_ℂ‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw (T : ScalarOperatorAmbient G) :
    MemScalarHilbertSchmidt G T ↔ Memℓp (toHSLpRaw T) 2 := by
  rw [memScalarHilbertSchmidt_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_congr fun σ ↦ (norm_sq_toHSLpRaw T σ).symm

private lemma inner_trace_eq_inner_toHSLpRaw (T₁ T₂ : ScalarOperatorAmbient G) (σ : UnitaryDual G) :
    (repDimNat σ : ℂ) * LinearMap.trace ℂ (repSpace σ) ((T₁ σ).adjoint ∘L T₂ σ).toLinearMap =
      ⟪toHSLpRaw T₁ σ, toHSLpRaw T₂ σ⟫_ℂ := by
  rw [trace_adjoint_comp_eq_sum_inner_repBasis, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (repDimNat σ : ℂ) * ((starRingEnd ℂ) ⟪repBasis σ i, T₁ σ (repBasis σ j)⟫_ℂ *
      ⟪repBasis σ i, T₂ σ (repBasis σ j)⟫_ℂ) =
    ((Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ i, T₂ σ (repBasis σ j)⟫_ℂ) *
      (starRingEnd ℂ) ((Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ i, T₁ σ (repBasis σ j)⟫_ℂ)
  have hd : (repDimNat σ : ℂ) = ((Real.sqrt (repDimNat σ) * Real.sqrt (repDimNat σ) : ℝ) : ℂ) := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [map_mul, Complex.conj_ofReal, hd]; push_cast; ring

private lemma zero_memScalarHilbertSchmidt : MemScalarHilbertSchmidt G 0 := by
  rw [memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw,
    show toHSLpRaw (0 : ScalarOperatorAmbient G) = 0 by funext _; ext ⟨_, _⟩; simp [toHSLpRaw]]
  exact zero_memℓp

private lemma neg_memScalarHilbertSchmidt {T : ScalarOperatorAmbient G}
    (hT : MemScalarHilbertSchmidt G T) : MemScalarHilbertSchmidt G (-T) := by
  rw [memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw] at hT ⊢
  rw [show toHSLpRaw (-T) = -toHSLpRaw T by funext _; ext ⟨_, _⟩; simp [toHSLpRaw]]; exact hT.neg

private lemma add_memScalarHilbertSchmidt {T₁ T₂ : ScalarOperatorAmbient G}
    (h₁ : MemScalarHilbertSchmidt G T₁) (h₂ : MemScalarHilbertSchmidt G T₂) :
    MemScalarHilbertSchmidt G (T₁ + T₂) := by
  rw [memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw] at h₁ h₂ ⊢
  rw [show toHSLpRaw (T₁ + T₂) = toHSLpRaw T₁ + toHSLpRaw T₂ by
    funext _; ext ⟨_, _⟩; simp [toHSLpRaw, inner_add_right, mul_add]]; exact h₁.add h₂

private lemma smul_memScalarHilbertSchmidt (c : ℂ) {T : ScalarOperatorAmbient G}
    (hT : MemScalarHilbertSchmidt G T) : MemScalarHilbertSchmidt G (c • T) := by
  rw [memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw] at hT ⊢
  rw [show toHSLpRaw (c • T) = c • toHSLpRaw T by
    funext _; ext ⟨_, _⟩; simp [toHSLpRaw, inner_smul_right]; ring]; exact hT.const_smul c

end ScalarHilbertSchmidtAPI

/-- The Hilbert–Schmidt Plancherel space $\ell^2_{\mathrm{HS}}\text{-}\bigoplus_{\sigma \in
\widehat{G}} B(H_\sigma)$ consisting of operator families `T : ScalarOperatorAmbient G` with
`Summable fun σ ↦ (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2`. -/
@[ext]
structure ScalarHilbertSchmidtDirectSum (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Underlying family of bounded linear operators on `UnitaryDual G`. -/
  toFun : ScalarOperatorAmbient G
  /-- Proof that `toFun` satisfies the weighted Hilbert–Schmidt `ℓ²`-summability condition. -/
  memScalarHilbertSchmidt : MemScalarHilbertSchmidt G toFun

section ScalarHilbertSchmidtDirectSumAPI

variable {G : Type*} [Group G] [TopologicalSpace G]

instance instDFunLikeScalarHilbertSchmidtDirectSum :
    DFunLike (ScalarHilbertSchmidtDirectSum G) (UnitaryDual G)
      (fun σ ↦ repSpace σ →L[ℂ] repSpace σ) where
  coe T := T.toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Pointwise evaluation of a constructed element of `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.coe_mk (T : ScalarOperatorAmbient G)
    (h : MemScalarHilbertSchmidt G T) (σ : UnitaryDual G) :
    (⟨T, h⟩ : ScalarHilbertSchmidtDirectSum G) σ = T σ := rfl

noncomputable instance instZeroScalarHilbertSchmidtDirectSum :
    Zero (ScalarHilbertSchmidtDirectSum G) := ⟨⟨0, by exact zero_memScalarHilbertSchmidt⟩⟩
noncomputable instance instNegScalarHilbertSchmidtDirectSum :
    Neg (ScalarHilbertSchmidtDirectSum G) :=
  ⟨fun T ↦ ⟨-T.toFun, by exact neg_memScalarHilbertSchmidt T.memScalarHilbertSchmidt⟩⟩
noncomputable instance instAddScalarHilbertSchmidtDirectSum :
    Add (ScalarHilbertSchmidtDirectSum G) :=
  ⟨fun T₁ T₂ ↦ ⟨T₁.toFun + T₂.toFun, by
    exact add_memScalarHilbertSchmidt T₁.memScalarHilbertSchmidt T₂.memScalarHilbertSchmidt⟩⟩
noncomputable instance instSubScalarHilbertSchmidtDirectSum :
    Sub (ScalarHilbertSchmidtDirectSum G) :=
  ⟨fun T₁ T₂ ↦ ⟨T₁.toFun - T₂.toFun, by
    rw [sub_eq_add_neg]; exact add_memScalarHilbertSchmidt T₁.memScalarHilbertSchmidt
      (neg_memScalarHilbertSchmidt T₂.memScalarHilbertSchmidt)⟩⟩
noncomputable instance instSMulComplexScalarHilbertSchmidtDirectSum :
    SMul ℂ (ScalarHilbertSchmidtDirectSum G) :=
  ⟨fun c T ↦ ⟨c • T.toFun, by exact smul_memScalarHilbertSchmidt c T.memScalarHilbertSchmidt⟩⟩

/-- Pointwise evaluation of `0` in `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.zero_apply (σ : UnitaryDual G) :
    (0 : ScalarHilbertSchmidtDirectSum G) σ = 0 := rfl

/-- Pointwise evaluation of `-T` in `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.neg_apply
    (T : ScalarHilbertSchmidtDirectSum G) (σ : UnitaryDual G) : (-T) σ = -T σ := rfl

/-- Pointwise evaluation of `T₁ + T₂` in `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.add_apply
    (T₁ T₂ : ScalarHilbertSchmidtDirectSum G) (σ : UnitaryDual G) :
    (T₁ + T₂) σ = T₁ σ + T₂ σ := rfl

/-- Pointwise evaluation of `T₁ - T₂` in `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.sub_apply
    (T₁ T₂ : ScalarHilbertSchmidtDirectSum G) (σ : UnitaryDual G) :
    (T₁ - T₂) σ = T₁ σ - T₂ σ := rfl

/-- Pointwise evaluation of `c • T` in `ScalarHilbertSchmidtDirectSum`. -/
@[simp, grind =] lemma ScalarHilbertSchmidtDirectSum.smul_apply (c : ℂ)
    (T : ScalarHilbertSchmidtDirectSum G) (σ : UnitaryDual G) : (c • T) σ = c • T σ := rfl

noncomputable instance instAddCommGroupScalarHilbertSchmidtDirectSum :
    AddCommGroup (ScalarHilbertSchmidtDirectSum G) where
  add_assoc T₁ T₂ T₃ := DFunLike.ext _ _ fun σ ↦ add_assoc (T₁ σ) (T₂ σ) (T₃ σ)
  zero_add T := DFunLike.ext _ _ fun σ ↦ zero_add (T σ)
  add_zero T := DFunLike.ext _ _ fun σ ↦ add_zero (T σ)
  add_comm T₁ T₂ := DFunLike.ext _ _ fun σ ↦ add_comm (T₁ σ) (T₂ σ)
  neg_add_cancel T := DFunLike.ext _ _ fun σ ↦ neg_add_cancel (T σ)
  sub_eq_add_neg T₁ T₂ := DFunLike.ext _ _ fun σ ↦ sub_eq_add_neg (T₁ σ) (T₂ σ)
  nsmul := nsmulRec; zsmul := zsmulRec

noncomputable instance instModuleComplexScalarHilbertSchmidtDirectSum :
    Module ℂ (ScalarHilbertSchmidtDirectSum G) where
  one_smul T := DFunLike.ext _ _ fun σ ↦ one_smul ℂ (T σ)
  mul_smul a b T := DFunLike.ext _ _ fun σ ↦ mul_smul a b (T σ)
  smul_zero a := DFunLike.ext _ _ fun σ ↦ by
    rw [ScalarHilbertSchmidtDirectSum.smul_apply, ScalarHilbertSchmidtDirectSum.zero_apply]
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  smul_add a T₁ T₂ := DFunLike.ext _ _ fun σ ↦ smul_add a (T₁ σ) (T₂ σ)
  add_smul a b T := DFunLike.ext _ _ fun σ ↦ add_smul a b (T σ)
  zero_smul T := DFunLike.ext _ _ fun σ ↦ zero_smul ℂ (T σ)

private noncomputable def scalarHSLinearEquivLp :
    ScalarHilbertSchmidtDirectSum G ≃ₗ[ℂ]
      lp (fun σ : UnitaryDual G ↦ EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) 2 where
  toFun T := ⟨toHSLpRaw T.toFun, (memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw T.toFun).mp
    T.memScalarHilbertSchmidt⟩
  invFun w := ⟨ofHSLpRaw w, by
    rw [memScalarHilbertSchmidt_iff_memℓp_toHSLpRaw, toHSLpRaw_ofHSLpRaw]; exact lp.memℓp w⟩
  map_add' T₁ T₂ := lp.ext (funext fun σ ↦ by
    ext ⟨i, j⟩; have hadd : (T₁ + T₂).toFun σ = T₁.toFun σ + T₂.toFun σ := rfl
    rw [lp.coeFn_add, Pi.add_apply, PiLp.add_apply]
    dsimp [toHSLpRaw]; rw [hadd, add_apply, inner_add_right, mul_add])
  map_smul' c T := lp.ext (funext fun σ ↦ by
    ext ⟨i, j⟩; have hsmul : (c • T).toFun σ = c • T.toFun σ := rfl
    rw [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    dsimp [toHSLpRaw]; rw [hsmul, smul_apply, inner_smul_right]; ring)
  left_inv T := DFunLike.ext _ _ fun σ ↦ congrFun (ofHSLpRaw_toHSLpRaw T.toFun) σ
  right_inv w := lp.ext (funext fun σ ↦ congrFun (toHSLpRaw_ofHSLpRaw w) σ)

private lemma norm_scalarHSLinearEquivLp (T : ScalarHilbertSchmidtDirectSum G) :
    ‖scalarHSLinearEquivLp T‖ =
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2) ^ (1 / 2 : ℝ) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr (norm_sq_toHSLpRaw T.toFun))

noncomputable instance instNormedAddCommGroupScalarHilbertSchmidtDirectSum :
    NormedAddCommGroup (ScalarHilbertSchmidtDirectSum G) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun T :=
        (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2) ^ (1 / 2 : ℝ)
      map_zero' := by rw [← norm_scalarHSLinearEquivLp, map_zero, norm_zero]
      neg' T := by
        rw [← norm_scalarHSLinearEquivLp, ← norm_scalarHSLinearEquivLp, map_neg, norm_neg]
      add_le' T₁ T₂ := by
        rw [← norm_scalarHSLinearEquivLp, ← norm_scalarHSLinearEquivLp,
          ← norm_scalarHSLinearEquivLp, map_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' T h0 := by
        rw [← norm_scalarHSLinearEquivLp, norm_eq_zero] at h0
        exact scalarHSLinearEquivLp.injective (h0.trans (map_zero _).symm) }

/-- Exact norm formula on `ScalarHilbertSchmidtDirectSum G`. -/
@[simp, grind =] theorem norm_scalarHilbertSchmidtDirectSum
    (T : ScalarHilbertSchmidtDirectSum G) :
    ‖T‖ =
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2) ^ (1 / 2 : ℝ) :=
  rfl

private lemma norm_scalarHSLinearEquivLp_eq_norm (T : ScalarHilbertSchmidtDirectSum G) :
    ‖scalarHSLinearEquivLp T‖ = ‖T‖ :=
  (norm_scalarHSLinearEquivLp T).trans (norm_scalarHilbertSchmidtDirectSum T).symm

/-- Squared norm formula on `ScalarHilbertSchmidtDirectSum G`. -/
theorem norm_sq_scalarHilbertSchmidtDirectSum (T : ScalarHilbertSchmidtDirectSum G) :
    ‖T‖ ^ 2 = ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2 := by
  have hσ : ∀ σ : UnitaryDual G, scalarHSLinearEquivLp T σ = toHSLpRaw T.toFun σ := fun _ ↦ rfl
  calc ‖T‖ ^ 2 = ‖scalarHSLinearEquivLp T‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [norm_scalarHSLinearEquivLp_eq_norm]; norm_cast
    _ = ∑' σ : UnitaryDual G, ‖scalarHSLinearEquivLp T σ‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by norm_num) _
    _ = ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (T σ).hilbertSchmidtNorm ^ 2 := by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, hσ]
        exact tsum_congr (norm_sq_toHSLpRaw T.toFun)

noncomputable instance instInnerComplexScalarHilbertSchmidtDirectSum :
    Inner ℂ (ScalarHilbertSchmidtDirectSum G) where
  inner T₁ T₂ := ∑' σ : UnitaryDual G,
    (repDimNat σ : ℂ) * LinearMap.trace ℂ (repSpace σ) ((T₁ σ).adjoint ∘L T₂ σ).toLinearMap

/-- Unfolding identity for the inner product on `ScalarHilbertSchmidtDirectSum`. -/
theorem scalarHilbertSchmidtDirectSum_inner_def (T₁ T₂ : ScalarHilbertSchmidtDirectSum G) :
    ⟪T₁, T₂⟫_ℂ = ∑' σ : UnitaryDual G,
      (repDimNat σ : ℂ) * LinearMap.trace ℂ (repSpace σ) ((T₁ σ).adjoint ∘L T₂ σ).toLinearMap :=
  rfl

private lemma scalarHilbertSchmidtDirectSum_inner_eq_lp (T₁ T₂ : ScalarHilbertSchmidtDirectSum G) :
    ⟪T₁, T₂⟫_ℂ = ⟪scalarHSLinearEquivLp T₁, scalarHSLinearEquivLp T₂⟫_ℂ := by
  rw [scalarHilbertSchmidtDirectSum_inner_def,
    lp.inner_eq_tsum (𝕜 := ℂ) (scalarHSLinearEquivLp T₁) (scalarHSLinearEquivLp T₂)]
  exact tsum_congr fun σ ↦ inner_trace_eq_inner_toHSLpRaw T₁.toFun T₂.toFun σ

noncomputable instance instInnerProductSpaceComplexScalarHilbertSchmidtDirectSum :
    InnerProductSpace ℂ (ScalarHilbertSchmidtDirectSum G) where
  norm_smul_le c T := by
    rw [← norm_scalarHSLinearEquivLp_eq_norm, ← norm_scalarHSLinearEquivLp_eq_norm,
      LinearEquiv.map_smul]; exact lp.norm_const_smul_le (by simp) c (scalarHSLinearEquivLp T)
  norm_sq_eq_re_inner T := by
    rw [← norm_scalarHSLinearEquivLp_eq_norm, scalarHilbertSchmidtDirectSum_inner_eq_lp,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  conj_inner_symm _ _ := by simp only [scalarHilbertSchmidtDirectSum_inner_eq_lp, inner_conj_symm]
  add_left _ _ _ := by
    simp only [scalarHilbertSchmidtDirectSum_inner_eq_lp, map_add, inner_add_left]
  smul_left _ _ _ := by
    simp only [scalarHilbertSchmidtDirectSum_inner_eq_lp, LinearEquiv.map_smul, inner_smul_left]

/-- Linear isometric equivalence between `ScalarHilbertSchmidtDirectSum G` and
`lp (fun σ : UnitaryDual G ↦ EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) 2`. -/
noncomputable def scalarHilbertSchmidtEquivLp :
    ScalarHilbertSchmidtDirectSum G ≃ₗᵢ[ℂ]
      lp (fun σ : UnitaryDual G ↦ EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) 2 :=
  { scalarHSLinearEquivLp with norm_map' := norm_scalarHSLinearEquivLp_eq_norm }

/-- Coordinate evaluation of `scalarHilbertSchmidtEquivLp`. -/
@[simp, grind =] theorem scalarHilbertSchmidtEquivLp_apply
    (T : ScalarHilbertSchmidtDirectSum G) (σ : UnitaryDual G) (j k : Fin (repDimNat σ)) :
    scalarHilbertSchmidtEquivLp T σ (j, k) =
      (Real.sqrt (repDimNat σ) : ℂ) * ⟪repBasis σ j, T σ (repBasis σ k)⟫_ℂ := by
  rw [scalarHilbertSchmidtEquivLp]; rfl

/-- Matrix-element evaluation of `scalarHilbertSchmidtEquivLp.symm`. -/
@[simp, grind =] theorem scalarHilbertSchmidtEquivLp_symm_apply_basis
    (w : lp (fun σ : UnitaryDual G ↦ EuclideanSpace ℂ (Fin (repDimNat σ) × Fin (repDimNat σ))) 2)
    (σ : UnitaryDual G) (j k : Fin (repDimNat σ)) :
    ⟪repBasis σ j, (scalarHilbertSchmidtEquivLp.symm w σ) (repBasis σ k)⟫_ℂ =
      (Real.sqrt (repDimNat σ) : ℂ)⁻¹ * w σ (j, k) := inner_ofHSLpRaw_basis w σ j k

/-- `ScalarHilbertSchmidtDirectSum G` is a complex Hilbert space (`CompleteSpace`). -/
instance instCompleteSpaceScalarHilbertSchmidtDirectSum :
    CompleteSpace (ScalarHilbertSchmidtDirectSum G) :=
  (completeSpace_congr (e := (scalarHilbertSchmidtEquivLp (G := G)).toLinearEquiv.toEquiv)
    (scalarHilbertSchmidtEquivLp (G := G)).isometry.isUniformEmbedding).mpr inferInstance

end ScalarHilbertSchmidtDirectSumAPI

/-! ### Boundedness, Riemann–Lebesgue, and Plancherel theorems -/

section Section3Theorems

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- For every integrable `f : G → ℂ`, `scalarFourierOp f` belongs to
`ScalarEllInftyDirectSum G`. -/
theorem scalarFourier_mem_ellInfty {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G)) :
    MemScalarEllP G ∞ (scalarFourierOp f) := by
  rw [memScalarEllP_top_iff]; refine ⟨∫ x : G, ‖f x‖ ∂TauCeti.haarProb G, ?_⟩
  rintro _ ⟨σ, rfl⟩; exact norm_scalarFourierOp_le hf σ

/-- The scalar Fourier transform as a continuous `ℂ`-linear contraction from `L¹(G)` into
$\ell^\infty\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$. -/
noncomputable def scalarFourierEllInftyCLM :
    Lp ℂ 1 (TauCeti.haarProb G) →L[ℂ] ScalarEllInftyDirectSum G :=
  LinearMap.mkContinuous
    { toFun f := ⟨scalarFourierOp f, scalarFourier_mem_ellInfty (L1.integrable_coeFn f)⟩
      map_add' f₁ f₂ := DFunLike.ext _ _ fun σ ↦ by
        rw [ScalarEllPDirectSum.coe_mk, ScalarEllPDirectSum.add_apply,
          ScalarEllPDirectSum.coe_mk, ScalarEllPDirectSum.coe_mk,
          scalarFourierOp_congr_ae (Lp.coeFn_add f₁ f₂),
          scalarFourierOp_add (L1.integrable_coeFn f₁) (L1.integrable_coeFn f₂)]
      map_smul' c f := DFunLike.ext _ _ fun σ ↦ by
        rw [RingHom.id_apply, ScalarEllPDirectSum.coe_mk, ScalarEllPDirectSum.smul_apply,
          ScalarEllPDirectSum.coe_mk, scalarFourierOp_congr_ae (Lp.coeFn_smul c f),
          scalarFourierOp_smul] }
    1 fun f ↦ by
      have _ := unitaryDual_nonempty G
      rw [one_mul, norm_scalarEllPDirectSum_top, L1.norm_eq_integral_norm f]
      exact ciSup_le fun σ ↦ norm_scalarFourierOp_le (L1.integrable_coeFn f) σ

/-- Pointwise evaluation of `scalarFourierEllInftyCLM`. -/
@[simp, grind =] lemma scalarFourierEllInftyCLM_apply (f : Lp ℂ 1 (TauCeti.haarProb G))
    (σ : UnitaryDual G) : scalarFourierEllInftyCLM f σ = scalarFourierOp f σ := by
  rw [scalarFourierEllInftyCLM]; rfl

/-- Operator-norm bound `‖scalarFourierEllInftyCLM‖ ≤ 1`. -/
theorem norm_scalarFourierEllInftyCLM_le : ‖scalarFourierEllInftyCLM (G := G)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contraction bound `‖scalarFourierEllInftyCLM f‖ ≤ ‖f‖`. -/
theorem norm_scalarFourierEllInftyCLM_apply_le (f : Lp ℂ 1 (TauCeti.haarProb G)) :
    ‖scalarFourierEllInftyCLM f‖ ≤ ‖f‖ :=
  (scalarFourierEllInftyCLM.le_opNorm f).trans
    (by simpa using mul_le_mul_of_nonneg_right norm_scalarFourierEllInftyCLM_le (norm_nonneg f))

/-- Riemann–Lebesgue lemma: for every `f : Lp ℂ 1 (TauCeti.haarProb G)`,
`scalarFourierEllInftyCLM f ∈ scalarC0Submodule G`. -/
theorem scalarFourier_mem_c0 (f : Lp ℂ 1 (TauCeti.haarProb G)) :
    scalarFourierEllInftyCLM f ∈ scalarC0Submodule G := by
  have hcont_mem : ∀ g : C(G, ℂ),
      scalarFourierEllInftyCLM (ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ g) ∈
        scalarC0Submodule G := fun g ε hε ↦ by
    let g₂ := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ g
    have hev := (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
      (TauCeti.isIrrepSkeleton_model ℂ G) g₂).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (sq_pos_of_pos hε))
    rw [eventually_cofinite] at hev; refine hev.subset fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, scalarFourierEllInftyCLM_apply] at hσ
    have hae : ((ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ g : G → ℂ)) =ᵐ[TauCeti.haarProb G]
        (g₂ : G → ℂ) := (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) (TauCeti.haarProb G) g).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) g).symm
    have hfin : (scalarFourierOp g₂ σ).hilbertSchmidtEnergy (repBasis σ).toHilbertBasis ≠ ∞ := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
      exact ENNReal.ofReal_ne_top
    have hdim : (1 : ℝ) ≤ (repDimNat σ : ℝ) := by exact_mod_cast repDimNat_pos σ
    have hsq_le : ε ^ 2 < (repDimNat σ : ℝ) * (scalarFourierOp g₂ σ).hilbertSchmidtNorm ^ 2 := by
      rw [scalarFourierOp_congr_ae hae σ] at hσ
      calc ε ^ 2 < ‖scalarFourierOp g₂ σ‖ ^ 2 := sq_lt_sq' (by linarith) hσ
        _ ≤ (scalarFourierOp g₂ σ).hilbertSchmidtNorm ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((scalarFourierOp g₂ σ).norm_le_hilbertSchmidtNorm (repBasis σ).toHilbertBasis hfin) 2
        _ ≤ (repDimNat σ : ℝ) * (scalarFourierOp g₂ σ).hilbertSchmidtNorm ^ 2 := by
            simpa using mul_le_mul_of_nonneg_right hdim (sq_nonneg _)
    rw [Set.mem_ofPred_eq, not_lt]
    change ε ^ 2 ≤ (repDimNat σ : ℝ) * (scalarFourierOp g₂ σ).hilbertSchmidtNorm ^ 2
    exact hsq_le.le
  have hdense := ContinuousMap.toLp_denseRange (E := ℂ) (p := 1) (TauCeti.haarProb G) ℂ (by simp)
  have himg := image_closure_subset_closure_image scalarFourierEllInftyCLM.continuous
    ⟨f, hdense f, rfl⟩
  refine (isClosed_scalarC0Submodule G).closure_subset_iff.mpr ?_ himg
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hcont_mem g

/-- The scalar Fourier transform on `L¹(G)` into
$c_0\text{-}\bigoplus_{\sigma \in \widehat{G}} B(H_\sigma)$. -/
noncomputable def scalarFourierC0CLM : Lp ℂ 1 (TauCeti.haarProb G) →L[ℂ] ScalarC0DirectSum G :=
  scalarFourierEllInftyCLM.codRestrict (scalarC0Submodule G) scalarFourier_mem_c0

/-- Coercion of `scalarFourierC0CLM f` to `ScalarEllInftyDirectSum G`. -/
@[simp, grind =] lemma scalarFourierC0CLM_coe_apply (f : Lp ℂ 1 (TauCeti.haarProb G)) :
    (scalarFourierC0CLM f : ScalarEllInftyDirectSum G) = scalarFourierEllInftyCLM f := by
  rw [scalarFourierC0CLM]; rfl

/-- Contraction bound `‖scalarFourierC0CLM f‖ ≤ ‖f‖`. -/
theorem norm_scalarFourierC0CLM_apply_le (f : Lp ℂ 1 (TauCeti.haarProb G)) :
    ‖scalarFourierC0CLM f‖ ≤ ‖f‖ := norm_scalarFourierEllInftyCLM_apply_le f

/-- Operator-norm bound `‖scalarFourierC0CLM‖ ≤ 1`. -/
theorem norm_scalarFourierC0CLM_le : ‖scalarFourierC0CLM (G := G)‖ ≤ 1 :=
  (scalarFourierC0CLM (G := G)).opNorm_le_bound zero_le_one fun f ↦
    (norm_scalarFourierC0CLM_apply_le f).trans_eq (one_mul _).symm

/-- For `f : Lp ℂ 2 (TauCeti.haarProb G)`, `scalarFourierOp f` satisfies
`MemScalarHilbertSchmidt`. -/
theorem scalarFourier_mem_hilbertSchmidt (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    MemScalarHilbertSchmidt G (scalarFourierOp f) :=
  TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp (TauCeti.isIrrepSkeleton_model ℂ G) f

/-- Operator-valued Hilbert–Schmidt Plancherel theorem: surjective `ℂ`-linear isometric equivalence
`Lp ℂ 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] ScalarHilbertSchmidtDirectSum G`. -/
noncomputable def scalarPlancherelEquiv :
    Lp ℂ 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] ScalarHilbertSchmidtDirectSum G :=
  ((TauCeti.invLpₗᵢ ℂ).trans
      (TauCeti.peterWeylTraceEquiv (TauCeti.isIrrepSkeleton_model ℂ G))).trans
    scalarHilbertSchmidtEquivLp.symm

/-- Pointwise evaluation of `scalarPlancherelEquiv`. -/
@[simp, grind =] theorem scalarPlancherelEquiv_apply (f : Lp ℂ 2 (TauCeti.haarProb G))
    (σ : UnitaryDual G) : scalarPlancherelEquiv f σ = scalarFourierOp f σ := by
  have heq : scalarPlancherelEquiv f =
      ⟨scalarFourierOp f, scalarFourier_mem_hilbertSchmidt f⟩ := by
    apply scalarHilbertSchmidtEquivLp.injective
    have happly : scalarHilbertSchmidtEquivLp (scalarPlancherelEquiv f) =
        TauCeti.peterWeylTraceEquiv (TauCeti.isIrrepSkeleton_model ℂ G)
          (TauCeti.invLpₗᵢ ℂ f) := by
      change scalarHilbertSchmidtEquivLp (scalarHilbertSchmidtEquivLp.symm _) = _
      exact scalarHilbertSchmidtEquivLp.apply_symm_apply _
    rw [happly]; refine lp.ext (funext fun σ' ↦ ?_); ext ⟨j, k⟩
    change (TauCeti.peterWeylTraceEquiv (TauCeti.isIrrepSkeleton_model ℂ G)
        (TauCeti.invLpₗᵢ ℂ f) σ') (j, k) = _
    rw [TauCeti.peterWeylTraceEquiv_invLp_apply_eq_fourierOp]
    exact (scalarHilbertSchmidtEquivLp_apply
      ⟨scalarFourierOp f, scalarFourier_mem_hilbertSchmidt f⟩ σ' j k).symm
  exact DFunLike.congr_fun heq σ

/-- Isometry identity `‖scalarPlancherelEquiv f‖ = ‖f‖`. -/
theorem norm_scalarPlancherelEquiv (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖scalarPlancherelEquiv f‖ = ‖f‖ := scalarPlancherelEquiv.norm_map f

/-- Parseval identity `⟪scalarPlancherelEquiv f₁, scalarPlancherelEquiv f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ`. -/
theorem inner_scalarPlancherelEquiv (f₁ f₂ : Lp ℂ 2 (TauCeti.haarProb G)) :
    ⟪scalarPlancherelEquiv f₁, scalarPlancherelEquiv f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  scalarPlancherelEquiv.inner_map_map f₁ f₂

/-- Operator-valued Plancherel norm-squared series identity for `scalarFourierOp`. -/
theorem tsum_hilbertSchmidtNorm_sq_scalarFourierOp (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) * (scalarFourierOp f σ).hilbertSchmidtNorm ^ 2) =
      ‖f‖ ^ 2 :=
  TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp (TauCeti.isIrrepSkeleton_model ℂ G) f

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Every family in `MemScalarHilbertSchmidt G` also belongs to `MemScalarEllP G 2`. -/
theorem memScalarEllP_two_of_memScalarHilbertSchmidt {T : ScalarOperatorAmbient G}
    (hT : MemScalarHilbertSchmidt G T) : MemScalarEllP G 2 T := by
  rw [memScalarEllP_of_ne_top_iff ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine hT.of_nonneg_of_le (fun σ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) fun σ ↦ ?_
  have hfin : (T σ).hilbertSchmidtEnergy (repBasis σ).toHilbertBasis ≠ ∞ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
    exact ENNReal.ofReal_ne_top
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((T σ).norm_le_hilbertSchmidtNorm (repBasis σ).toHilbertBasis hfin) 2) (Nat.cast_nonneg _)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Contractive embedding from `ScalarHilbertSchmidtDirectSum G` into `ScalarEllPDirectSum G 2`. -/
noncomputable def scalarHilbertSchmidtToEllTwoCLM :
    ScalarHilbertSchmidtDirectSum G →L[ℂ] ScalarEllPDirectSum G 2 :=
  LinearMap.mkContinuous
    { toFun T := ⟨T.toFun, memScalarEllP_two_of_memScalarHilbertSchmidt T.memScalarHilbertSchmidt⟩
      map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' c T := DFunLike.ext _ _ fun σ ↦ by
        rw [ScalarEllPDirectSum.coe_mk, ScalarEllPDirectSum.smul_apply, ScalarEllPDirectSum.coe_mk,
          RingHom.id_apply]
        exact ScalarHilbertSchmidtDirectSum.smul_apply c T σ }
    1 fun T ↦ by
      have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
      rw [one_mul, norm_scalarEllPDirectSum_of_ne_top ENNReal.ofNat_ne_top,
        norm_scalarHilbertSchmidtDirectSum]; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hsumm : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) * ‖T.toFun σ‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memScalarEllP_of_ne_top_iff ENNReal.ofNat_ne_top T.toFun).mp
            (memScalarEllP_two_of_memScalarHilbertSchmidt T.memScalarHilbertSchmidt)
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (hsumm.tsum_mono T.memScalarHilbertSchmidt fun σ ↦ ?_) (by norm_num)
      have hfin : (T σ).hilbertSchmidtEnergy (repBasis σ).toHilbertBasis ≠ ∞ := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
        exact ENNReal.ofReal_ne_top
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((T σ).norm_le_hilbertSchmidtNorm (repBasis σ).toHilbertBasis hfin) 2) (Nat.cast_nonneg _)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Operator-norm bound `‖scalarHilbertSchmidtToEllTwoCLM‖ ≤ 1`. -/
theorem norm_scalarHilbertSchmidtToEllTwoCLM_le : ‖scalarHilbertSchmidtToEllTwoCLM (G := G)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Contraction bound `‖scalarHilbertSchmidtToEllTwoCLM T‖ ≤ ‖T‖`. -/
theorem norm_scalarHilbertSchmidtToEllTwoCLM_apply_le (T : ScalarHilbertSchmidtDirectSum G) :
    ‖scalarHilbertSchmidtToEllTwoCLM T‖ ≤ ‖T‖ := by
  refine (scalarHilbertSchmidtToEllTwoCLM.le_opNorm T).trans ?_
  simpa using mul_le_mul_of_nonneg_right norm_scalarHilbertSchmidtToEllTwoCLM_le (norm_nonneg T)

/-- For `f : Lp ℂ 2 (TauCeti.haarProb G)`, `scalarFourierOp f` satisfies `MemScalarEllP G 2`. -/
theorem scalarFourier_mem_ellTwo (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    MemScalarEllP G 2 (scalarFourierOp f) :=
  memScalarEllP_two_of_memScalarHilbertSchmidt (scalarFourier_mem_hilbertSchmidt f)

/-- Operator-norm $\ell^2$ Fourier transform
`Lp ℂ 2 (TauCeti.haarProb G) → ScalarEllPDirectSum G 2`. -/
noncomputable def scalarFourierEllTwo (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    ScalarEllPDirectSum G 2 := ⟨scalarFourierOp f, scalarFourier_mem_ellTwo f⟩

/-- Pointwise evaluation of `scalarFourierEllTwo`. -/
@[simp, grind =] lemma scalarFourierEllTwo_apply (f : Lp ℂ 2 (TauCeti.haarProb G))
    (σ : UnitaryDual G) : scalarFourierEllTwo f σ = scalarFourierOp f σ := by
  rw [scalarFourierEllTwo]; rfl

/-- Contraction bound `‖scalarFourierEllTwo f‖ ≤ ‖f‖` for every compact group `G`. -/
theorem norm_scalarFourierEllTwo_le (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖scalarFourierEllTwo f‖ ≤ ‖f‖ := by
  have heq : scalarFourierEllTwo f = scalarHilbertSchmidtToEllTwoCLM (scalarPlancherelEquiv f) :=
    DFunLike.ext _ _ fun σ ↦ by
      dsimp [scalarFourierEllTwo, scalarHilbertSchmidtToEllTwoCLM]
      change scalarFourierOp f σ = (scalarPlancherelEquiv f) σ
      rw [scalarPlancherelEquiv_apply]
  rw [heq, ← norm_scalarPlancherelEquiv f]
  exact norm_scalarHilbertSchmidtToEllTwoCLM_apply_le (scalarPlancherelEquiv f)

end Section3Theorems

/-! ### Abelian exactness and the $S_3$ nonabelian counterexample -/

section AbelianAndPerm3

/-- Every irreducible unitary representation in `UnitaryDual G` of a commutative topological group
`G` is one-dimensional (`repDimNat σ = 1`). -/
theorem repDimNat_eq_one_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    (σ : UnitaryDual G) : repDimNat σ = 1 := by
  let π := repHom σ
  let v₀ : repSpace σ := repBasis σ ⟨0, repDimNat_pos σ⟩
  have hv₀_ne : v₀ ≠ 0 := (repBasis σ).orthonormal.ne_zero ⟨0, repDimNat_pos σ⟩
  let W : Subrepresentation π.toRepresentation :=
    { toSubmodule := Submodule.span ℂ {v₀}
      apply_mem_toSubmodule := fun g {w} hw ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
        let Φ : ContIntertwiningMap π π :=
          { toContinuousLinearMap := π g
            isIntertwining' x := ContinuousLinearMap.ext fun v ↦ by
              change π g (π x v) = π x (π g v)
              rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
                ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
                ← map_mul, ← map_mul, mul_comm] }
        obtain ⟨c, hc⟩ := π.exists_eq_smul_one_of_isIrreducible (isIrreducible_repHom σ) Φ
        have h1 : π g v₀ = c • v₀ := congrArg (fun (ψ : ContIntertwiningMap π π) ↦ ψ v₀) hc
        have happly : π g (a • v₀) = (a * c) • v₀ := by rw [map_smul, h1, smul_smul]
        change π g (a • v₀) ∈ Submodule.span ℂ {v₀}
        rw [happly]; exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩ }
  have _ := isIrreducible_repHom σ
  have htop : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun hbot ↦ hv₀_ne <| by
    have hv₀_mem : v₀ ∈ W.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
    rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv₀_mem
  have hle : repDimNat σ ≤ 1 := calc
    repDimNat σ = Module.finrank ℂ (repSpace σ) := finrank_euclideanSpace_fin.symm
    _ = Module.finrank ℂ (Submodule.span ℂ {v₀}) := by
        rw [show Submodule.span ℂ {v₀} = ⊤ from congrArg Subrepresentation.toSubmodule htop,
          finrank_top]
    _ ≤ 1 := (finrank_span_singleton hv₀_ne).le
  exact Nat.le_antisymm hle (repDimNat_pos σ)

/-- On a one-dimensional canonical representation space (`repDimNat σ = 1`), the Hilbert–Schmidt
norm equals the operator norm. -/
theorem hilbertSchmidtNorm_eq_opNorm_of_repDimNat_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    {σ : UnitaryDual G} (hdim : repDimNat σ = 1) (T : repSpace σ →L[ℂ] repSpace σ) :
    T.hilbertSchmidtNorm = ‖T‖ := by
  let i₀ : Fin (repDimNat σ) := ⟨0, repDimNat_pos σ⟩
  have huniq : ∀ i : Fin (repDimNat σ), i = i₀ := fun i ↦ Fin.ext (by omega)
  let e₀ : repSpace σ := repBasis σ i₀
  have he₀_norm : ‖e₀‖ = 1 := (repBasis σ).orthonormal.1 i₀
  have hsum1 : ∀ v : repSpace σ, v = ⟪e₀, v⟫_ℂ • e₀ := fun v ↦ by
    conv_lhs => rw [← (repBasis σ).sum_repr' v, Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (huniq j) hj) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
  have hTe₀_norm : ‖T e₀‖ = ‖⟪e₀, T e₀⟫_ℂ‖ := by
    conv_lhs => rw [hsum1 (T e₀), norm_smul, he₀_norm, mul_one]
  have hHS_sq : T.hilbertSchmidtNorm ^ 2 = ‖T e₀‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum_inner,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi),
      Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi), hTe₀_norm]
  have hHS_eq : T.hilbertSchmidtNorm = ‖T e₀‖ := by
    refine le_antisymm ?_ ?_ <;> nlinarith [T.hilbertSchmidtNorm_nonneg, norm_nonneg (T e₀), hHS_sq]
  have hop_eq : ‖T‖ = ‖T e₀‖ := by
    refine le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_)
      (by simpa [he₀_norm] using T.le_opNorm e₀)
    conv_lhs => rw [hsum1 v, map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [he₀_norm, one_mul]))
      (norm_nonneg _)
  exact hHS_eq.trans hop_eq.symm

/-- For an abelian topological group `G`, `MemScalarHilbertSchmidt G T` and `MemScalarEllP G 2 T`
coincide. -/
theorem memScalarHilbertSchmidt_iff_memScalarEllTwo_of_commGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] (T : ScalarOperatorAmbient G) :
    MemScalarHilbertSchmidt G T ↔ MemScalarEllP G 2 T := by
  rw [memScalarHilbertSchmidt_iff, memScalarEllP_of_ne_top_iff ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_congr fun σ ↦ by
    rw [hilbertSchmidtNorm_eq_opNorm_of_repDimNat_eq_one (repDimNat_eq_one_of_commGroup σ)]

/-- For an abelian topological group `G`, `ScalarHilbertSchmidtDirectSum G` and
`ScalarEllPDirectSum G 2` are isometrically isomorphic via the identity on operator families. -/
noncomputable def scalarHilbertSchmidtEquivEllTwoOfCommGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] :
    ScalarHilbertSchmidtDirectSum G ≃ₗᵢ[ℂ] ScalarEllPDirectSum G 2 where
  toFun T := ⟨T.toFun, (memScalarHilbertSchmidt_iff_memScalarEllTwo_of_commGroup T.toFun).mp
    T.memScalarHilbertSchmidt⟩
  invFun T := ⟨T.toFun, (memScalarHilbertSchmidt_iff_memScalarEllTwo_of_commGroup T.toFun).mpr
    T.memScalarEllP⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' c T := DFunLike.ext _ _ fun σ ↦ by
    rw [ScalarEllPDirectSum.coe_mk, ScalarEllPDirectSum.smul_apply, ScalarEllPDirectSum.coe_mk,
      RingHom.id_apply]
    exact ScalarHilbertSchmidtDirectSum.smul_apply c T σ
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' T := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    rw [norm_scalarEllPDirectSum_of_ne_top ENNReal.ofNat_ne_top, norm_scalarHilbertSchmidtDirectSum]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun σ ↦ by
      rw [hilbertSchmidtNorm_eq_opNorm_of_repDimNat_eq_one (repDimNat_eq_one_of_commGroup σ)]; rfl)

/-- Abelian Plancherel theorem: when `G` is a compact Hausdorff abelian group,
`f ↦ scalarFourierOp f` is a surjective `ℂ`-linear isometry from `Lp ℂ 2 (TauCeti.haarProb G)`
onto `ScalarEllPDirectSum G 2`. -/
noncomputable def scalarPlancherelAbelianEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Lp ℂ 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] ScalarEllPDirectSum G 2 :=
  scalarPlancherelEquiv.trans scalarHilbertSchmidtEquivEllTwoOfCommGroup

/-- Pointwise evaluation of `scalarPlancherelAbelianEquiv`. -/
@[simp, grind =] theorem scalarPlancherelAbelianEquiv_apply {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (f : Lp ℂ 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    scalarPlancherelAbelianEquiv f σ = scalarFourierOp f σ := by
  dsimp [scalarPlancherelAbelianEquiv, scalarHilbertSchmidtEquivEllTwoOfCommGroup]
  change (scalarPlancherelEquiv f) σ = scalarFourierOp f σ
  exact scalarPlancherelEquiv_apply f σ

/-- Isometry identity `‖scalarPlancherelAbelianEquiv f‖ = ‖f‖`. -/
theorem norm_scalarPlancherelAbelianEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    ‖scalarPlancherelAbelianEquiv f‖ = ‖f‖ := scalarPlancherelAbelianEquiv.norm_map f

/-- Scoped discrete topology on `Equiv.Perm (Fin 3)`. -/
scoped instance instTopologicalSpacePerm3 : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
scoped instance instDiscreteTopologyPerm3 : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
/-- Scoped Borel measurable space on `Equiv.Perm (Fin 3)`. -/
scoped instance instMeasurableSpacePerm3 : MeasurableSpace (Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3))
scoped instance instBorelSpacePerm3 : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- On the compact Hausdorff group $S_3$ (`Equiv.Perm (Fin 3)` with the discrete topology), there
exists an irreducible representation in `UnitaryDual` of dimension at least `2`. -/
theorem exists_repDimNat_ge_two_perm3 :
    ∃ σ : UnitaryDual (Equiv.Perm (Fin 3)), 2 ≤ repDimNat σ := by
  by_contra! hdim
  have h1 : ∀ σ : UnitaryDual (Equiv.Perm (Fin 3)), repDimNat σ = 1 :=
    fun σ ↦ Nat.le_antisymm (Nat.lt_succ_iff.mp (hdim σ)) (repDimNat_pos σ)
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hxy_ne : x * y ≠ y * x := by decide
  have h_op_comm : ∀ σ : UnitaryDual (Equiv.Perm (Fin 3)),
      ∀ A B : repSpace σ →L[ℂ] repSpace σ, A * B = B * A := fun σ A B ↦ by
    have hdim1 := h1 σ
    let i₀ : Fin (repDimNat σ) := ⟨0, repDimNat_pos σ⟩
    have huniq : ∀ i : Fin (repDimNat σ), i = i₀ := fun i ↦ Fin.ext (by omega)
    let e₀ : repSpace σ := repBasis σ i₀
    have hv : ∀ v : repSpace σ, v = ⟪e₀, v⟫_ℂ • e₀ := fun v ↦ by
      conv_lhs => rw [← (repBasis σ).sum_repr' v, Finset.sum_eq_single i₀
        (fun j _ hj ↦ absurd (huniq j) hj) (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    calc (A * B) v = A (B (⟪e₀, v⟫_ℂ • e₀)) := by
          conv_lhs => rw [hv v, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      _ = (⟪e₀, v⟫_ℂ * ⟪e₀, B e₀⟫_ℂ * ⟪e₀, A e₀⟫_ℂ) • e₀ := by
          rw [map_smul]; conv_lhs => rw [hv (B e₀)]
          rw [map_smul, map_smul]; conv_lhs => rw [hv (A e₀)]
          rw [smul_smul, smul_smul, mul_assoc]
      _ = (B * A) v := by
          conv_rhs => rw [hv v, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            map_smul]
          conv_rhs => rw [hv (A e₀)]
          rw [map_smul, map_smul]; conv_rhs => rw [hv (B e₀)]
          rw [smul_smul, smul_smul]; ring_nf
  have hcomm_inv : ∀ σ : UnitaryDual (Equiv.Perm (Fin 3)),
      repHom σ (x * y)⁻¹ = repHom σ (y * x)⁻¹ := fun σ ↦ by
    rw [mul_inv_rev, mul_inv_rev, map_mul, map_mul, h_op_comm]
  let δ₁ : C(Equiv.Perm (Fin 3), ℂ) :=
    ⟨fun g ↦ if g = x * y then 1 else 0, continuous_of_discreteTopology⟩
  let δ₂ : C(Equiv.Perm (Fin 3), ℂ) :=
    ⟨fun g ↦ if g = y * x then 1 else 0, continuous_of_discreteTopology⟩
  let f₁ := ContinuousMap.toLp 2 (TauCeti.haarProb (Equiv.Perm (Fin 3))) ℂ δ₁
  let f₂ := ContinuousMap.toLp 2 (TauCeti.haarProb (Equiv.Perm (Fin 3))) ℂ δ₂
  have hpre_eq : ∀ a b : Equiv.Perm (Fin 3),
      ((b * a⁻¹) * ·) ⁻¹' ({b} : Set (Equiv.Perm (Fin 3))) = {a} := fun a b ↦ by
    ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    calc (b * a⁻¹) * g = b ↔ (b * a⁻¹) * g = (b * a⁻¹) * a := by simp [mul_assoc]
      _ ↔ g = a := mul_left_cancel_iff
  have hmeas_eq : TauCeti.haarProb (Equiv.Perm (Fin 3)) {x * y} =
      TauCeti.haarProb (Equiv.Perm (Fin 3)) {y * x} := by
    rw [← hpre_eq (y * x) (x * y), measure_preimage_mul]
  have hfour_eq : ∀ σ : UnitaryDual (Equiv.Perm (Fin 3)),
      scalarFourierOp f₁ σ = scalarFourierOp f₂ σ := fun σ ↦ by
    rw [scalarFourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (TauCeti.haarProb (Equiv.Perm (Fin 3))) δ₁) σ, scalarFourierOp_congr_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb (Equiv.Perm (Fin 3))) δ₂) σ,
      scalarFourierOp_def, scalarFourierOp_def, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite, Finset.sum_eq_single (x * y)
        (fun g _ hg ↦ by simp [δ₁, hg]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (y * x) (fun g _ hg ↦ by simp [δ₂, hg])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [δ₁, δ₂, ContinuousMap.coe_mk, ↓reduceIte, one_smul, Measure.real, hmeas_eq,
      (isUnitary_repHom σ).adjoint_eq_inv, hcomm_inv σ]
  have hf_eq : f₁ = f₂ :=
    scalarPlancherelEquiv.injective (DFunLike.ext _ _ fun σ ↦ by simp [hfour_eq σ])
  have hae : (δ₁ : Equiv.Perm (Fin 3) → ℂ) =ᵐ[TauCeti.haarProb (Equiv.Perm (Fin 3))] δ₂ :=
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb (Equiv.Perm (Fin 3)))
      δ₁).symm.trans ((Lp.ext_iff.mp hf_eq).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb (Equiv.Perm (Fin 3))) δ₂))
  have hpos : 0 < TauCeti.haarProb (Equiv.Perm (Fin 3)) {x * y} := by
    by_contra! hzero
    have hall : ∀ g : Equiv.Perm (Fin 3), TauCeti.haarProb (Equiv.Perm (Fin 3)) {g} = 0 :=
      fun g ↦ by rw [← hpre_eq g (x * y), measure_preimage_mul, nonpos_iff_eq_zero.mp hzero]
    have huniv : TauCeti.haarProb (Equiv.Perm (Fin 3)) Set.univ = 0 := by
      rw [show (Set.univ : Set (Equiv.Perm (Fin 3))) =
          ⋃ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), {g} by ext; simp,
        measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _)]
      simp [hall]
    exact one_ne_zero ((measure_univ (μ := TauCeti.haarProb (Equiv.Perm (Fin 3)))).symm.trans huniv)
  have heq_pt : δ₁ (x * y) = δ₂ (x * y) := by
    by_contra hne; exact hpos.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) hae)
  simp [δ₁, δ₂, hxy_ne] at heq_pt

/-- On `Equiv.Perm (Fin 3)` equipped with the discrete topology, there exists an explicit
`f : Lp ℂ 2 (TauCeti.haarProb (Equiv.Perm (Fin 3)))` whose $\ell^2$ operator-norm direct-sum norm
in `ScalarEllPDirectSum (Equiv.Perm (Fin 3)) 2` is strictly smaller than `‖f‖`. -/
theorem not_isometry_scalarFourier_ell2_opNorm_perm3 :
    ∃ f : Lp ℂ 2 (TauCeti.haarProb (Equiv.Perm (Fin 3))), ‖scalarFourierEllTwo f‖ < ‖f‖ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_repDimNat_ge_two_perm3
  let F : ScalarOperatorAmbient (Equiv.Perm (Fin 3)) :=
    fun τ ↦ if τ = σ then ContinuousLinearMap.id ℂ (repSpace τ) else 0
  let g := TauCeti.fourierSynthesis TauCeti.IrrepClass.model {σ} F
  let f := ContinuousMap.toLp 2 (TauCeti.haarProb (Equiv.Perm (Fin 3))) ℂ g
  refine ⟨f, ?_⟩
  have hfour : ∀ τ : UnitaryDual (Equiv.Perm (Fin 3)),
      scalarFourierOp f τ = if τ = σ then ContinuousLinearMap.id ℂ (repSpace τ) else 0 := by
    intro τ
    rw [scalarFourierOp_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb (Equiv.Perm (Fin 3))) g) τ,
      scalarFourierOp]
    dsimp only [g]
    rw [TauCeti.fourierOp_fourierSynthesis
      (TauCeti.isIrrepSkeleton_model ℂ (Equiv.Perm (Fin 3))) {σ} F τ]
    by_cases h1 : τ = σ
    · simp only [Finset.mem_singleton, h1, ↓reduceIte, F]
    · simp only [Finset.mem_singleton, h1, ↓reduceIte, F]; rfl
  have h_id_hs :
      (ContinuousLinearMap.id ℂ (repSpace σ)).hilbertSchmidtNorm ^ 2 = (repDimNat σ : ℝ) := by
    rw [sq_hilbertSchmidtNorm_eq_sum_inner]
    have hrow : ∀ i : Fin (repDimNat σ),
        (∑ j : Fin (repDimNat σ), ‖⟪repBasis σ i, repBasis σ j⟫_ℂ‖ ^ 2) = 1 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [(repBasis σ).orthonormal.1 i]
      · intro j _ hj; simp [(repBasis σ).orthonormal.2 hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [ContinuousLinearMap.id_apply, hrow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hf_sq : ‖f‖ ^ 2 = (repDimNat σ : ℝ) ^ 2 := by
    rw [← tsum_hilbertSchmidtNorm_sq_scalarFourierOp f, tsum_eq_single σ]
    · simp [hfour σ, h_id_hs, sq]
    · intro τ hτ; simp [hfour τ, hτ]
  have h_id_op : ‖ContinuousLinearMap.id ℂ (repSpace σ)‖ = 1 := by
    have _ : Nontrivial (repSpace σ) := ⟨⟨repBasis σ ⟨0, repDimNat_pos σ⟩, 0,
      (repBasis σ).orthonormal.ne_zero ⟨0, repDimNat_pos σ⟩⟩⟩
    exact ContinuousLinearMap.norm_id
  have hell_sq : ‖scalarFourierEllTwo f‖ ^ 2 = (repDimNat σ : ℝ) := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    have hpow := norm_scalarEllPDirectSum_rpow_of_ne_top ENNReal.ofNat_ne_top
      (scalarFourierEllTwo f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, scalarFourierEllTwo_apply] at hpow
    rw [hpow, tsum_eq_single σ]
    · simp [hfour σ, h_id_op]
    · intro τ hτ; simp [hfour τ, hτ]
  have hsq_lt : ‖scalarFourierEllTwo f‖ ^ 2 < ‖f‖ ^ 2 := by
    rw [hell_sq, hf_sq, sq]
    exact lt_mul_of_one_lt_left (by positivity) (by exact_mod_cast (by omega : 1 < repDimNat σ))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

end AbelianAndPerm3
end Papers.arxiv_2410_15211
