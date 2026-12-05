module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.AnisotropicExamples
public import Papers.arxiv_2407_16416.Errata

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intended-Domain Non-Vacuity Witnesses for arXiv:2407.16416

Constructs genuine non-degenerate inhabitants satisfying the joint hypotheses of the main theorems
of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*
(`arXiv:2407.16416`):

* Infinite-dimensional separable Hilbert space `ErratumHilbert = ℓ²(ℕ; ℂ)`
  (`not_finiteDimensional_erratumHilbert`).
* Non-lattice relatively separated index set `irregIndexTwoD := ℤ² ∪ {(1/2, 0)} ⊆ ℝ²`
  (`irregIndexTwoD_isRelativelySeparated`, `irregIndexTwoD_not_add_closed`).
* Non-diagonal upper-triangular bounded operators `W ∈ S_ν^1`, `J_s`, `C_ν`, `B_{u,s}`, and
  anisotropic algebras satisfying all main Wiener-pair, symmetry, and spectral-invariance
  conclusions simultaneously.
-/

public section

noncomputable section

open StarAlgebra PaperLib
open scoped ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

section DomainWitnesses

private def lpBasisVec (n : ℕ) : ErratumHilbert := lp.single 2 n (1 : ℂ)

private lemma lpBasisVec_apply (n m : ℕ) :
    (lpBasisVec n : ℕ → ℂ) m = if m = n then (1 : ℂ) else 0 := by
  change (lp.single 2 n (1 : ℂ) : ℕ → ℂ) m = _
  rw [lp.coeFn_single, Pi.single_apply]

private lemma inner_lpBasisVec (m n : ℕ) :
    ⟪lpBasisVec m, lpBasisVec n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  rw [lp.inner_eq_tsum]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine (tsum_eq_single m fun k hk ↦ ?_).trans ?_
    · have h0 : (lpBasisVec m : ℕ → ℂ) k = 0 := by
        rw [lpBasisVec_apply m k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp [h0]
    · simp [lpBasisVec_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    change ∑' k : ℕ, ⟪(lpBasisVec m : ℕ → ℂ) k, (lpBasisVec n : ℕ → ℂ) k⟫_ℂ = 0
    have hzero : (fun k : ℕ ↦ ⟪(lpBasisVec m : ℕ → ℂ) k, (lpBasisVec n : ℕ → ℂ) k⟫_ℂ) =
        fun _ ↦ 0 := by
      funext k
      by_cases hkm : k = m
      · subst hkm
        have h0 : (lpBasisVec n : ℕ → ℂ) k = 0 := by
          rw [lpBasisVec_apply n k, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
        simp [h0]
      · have h0 : (lpBasisVec m : ℕ → ℂ) k = 0 := by
          rw [lpBasisVec_apply m k, ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
        simp [h0]
    rw [hzero, tsum_zero]

private lemma lpBasisVec_linearIndependent : LinearIndependent ℂ lpBasisVec := by
  rw [linearIndependent_iff]
  intro l hl
  ext n
  have hinner : ⟪lpBasisVec n, ∑ i ∈ l.support, l i • lpBasisVec i⟫_ℂ = 0 := by
    rw [Finsupp.linearCombination_apply] at hl
    change (l.sum fun i c ↦ c • lpBasisVec i) = 0 at hl
    have hsum : l.sum (fun i c ↦ c • lpBasisVec i) = ∑ i ∈ l.support, l i • lpBasisVec i := rfl
    rw [← hsum, hl, inner_zero_right]
  rw [inner_sum] at hinner
  have hterm : ∑ i ∈ l.support, ⟪lpBasisVec n, l i • lpBasisVec i⟫_ℂ = l n := by
    have hcongr : ∀ i ∈ l.support,
        ⟪lpBasisVec n, l i • lpBasisVec i⟫_ℂ = if i = n then l i else 0 := fun i _ ↦ by
      rw [inner_smul_right, inner_lpBasisVec]
      by_cases hin : i = n
      · subst hin; simp
      · simp [hin, Ne.symm hin]
    rw [Finset.sum_congr rfl hcongr]
    by_cases hn : n ∈ l.support
    · exact (Finset.sum_eq_single n (fun i _ hin ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hin)
        fun hn' ↦ absurd hn hn').trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · exact (Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hn).trans
        (Finsupp.notMem_support_iff.mp hn).symm
  rw [hterm] at hinner
  exact hinner

/-- `ErratumHilbert = ℓ²(ℕ; ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_erratumHilbert : ¬ FiniteDimensional ℂ ErratumHilbert := by
  intro hfin
  let N := Module.finrank ℂ ErratumHilbert
  let f : Fin (N + 1) → ErratumHilbert := fun i ↦ lpBasisVec i.1
  have hli : LinearIndependent ℂ f := lpBasisVec_linearIndependent.comp _ Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- A genuine non-group relatively separated subset `ℤ² ∪ {(1/2, 0)} ⊆ ℝ²`. -/
def irregIndexTwoD : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (DiscreteConvolution.intVec (d := 2)) ∪ {WithLp.toLp 2 ![1 / 2, 0]}

/-- `irregIndexTwoD` is relatively separated in `ℝ²`. -/
theorem irregIndexTwoD_isRelativelySeparated :
    WeightSpace.IsRelativelySeparated irregIndexTwoD :=
  (WeightSpace.isRelativelySeparated_range_intVec 2).union
    (WeightSpace.IsRelativelySeparated.of_finite (Set.finite_singleton _))

private lemma irregHalfX_mem : WithLp.toLp 2 ![1 / 2, 0] ∈ irregIndexTwoD :=
  Or.inr (Set.mem_singleton _)

private lemma irregOrigin_mem : DiscreteConvolution.intVec (d := 2) (fun _ ↦ 0) ∈ irregIndexTwoD :=
  Or.inl ⟨fun _ ↦ 0, rfl⟩

/-- Canonical origin `(0, 0) ∈ irregIndexTwoD`. -/
def irregOrigin : irregIndexTwoD :=
  ⟨DiscreteConvolution.intVec (d := 2) (fun _ ↦ 0), irregOrigin_mem⟩

private def irregUnitX : irregIndexTwoD :=
  ⟨DiscreteConvolution.intVec (d := 2) ![1, 0],
    Or.inl ⟨![1, 0], rfl⟩⟩

/-- Canonical non-lattice point `(1/2, 0) ∈ irregIndexTwoD`. -/
def irregHalfX : irregIndexTwoD :=
  ⟨WithLp.toLp 2 ![1 / 2, 0], irregHalfX_mem⟩

private lemma irregOrigin_ne_irregHalfX : irregOrigin ≠ irregHalfX := by
  intro h
  have hc := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val h)) 0
  have hl : (irregOrigin.1).ofLp 0 = (0 : ℝ) := by
    simp [irregOrigin, DiscreteConvolution.intVec_apply]
  have hr : (irregHalfX.1).ofLp 0 = (1 / 2 : ℝ) := by
    simp [irregHalfX]
  rw [hl, hr] at hc
  norm_num at hc

/-- `irregIndexTwoD` is not an additive subgroup of `ℝ²` (`(1/2, 0) + (1, 0) = (3/2, 0) ∉ X`). -/
theorem irregIndexTwoD_not_add_closed :
    ∃ x ∈ irregIndexTwoD, ∃ y ∈ irregIndexTwoD, x + y ∉ irregIndexTwoD := by
  refine ⟨irregHalfX.1, irregHalfX.2, irregUnitX.1, irregUnitX.2, ?_⟩
  rintro (⟨k, hk⟩ | hsing)
  · have h0 := congrFun (congrArg WithLp.ofLp hk) 0
    have hlhs : (DiscreteConvolution.intVec (d := 2) k).ofLp 0 = (k 0 : ℝ) := by
      simp [DiscreteConvolution.intVec_apply]
    have hrhs : (irregHalfX.1 + irregUnitX.1).ofLp 0 = (3 : ℝ) / 2 := by
      change (irregHalfX.1).ofLp 0 + (irregUnitX.1).ofLp 0 = 3 / 2
      simp only [irregHalfX, irregUnitX, DiscreteConvolution.intVec_apply, Matrix.cons_val_zero]
      norm_num
    rw [hlhs, hrhs] at h0
    have hmul : 2 * k 0 = 3 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  · have h0 := congrFun (congrArg WithLp.ofLp hsing) 0
    have hlhs : (irregHalfX.1 + irregUnitX.1).ofLp 0 = (3 : ℝ) / 2 := by
      change (irregHalfX.1).ofLp 0 + (irregUnitX.1).ofLp 0 = 3 / 2
      simp only [irregHalfX, irregUnitX, DiscreteConvolution.intVec_apply, Matrix.cons_val_zero]
      norm_num
    have hrhs : (WithLp.toLp 2 (![1 / 2, 0] : Fin 2 → ℝ)).ofLp 0 = (1 : ℝ) / 2 := by
      simp
    have heq : (3 : ℝ) / 2 = 1 / 2 := by
      calc (3 : ℝ) / 2 = (irregHalfX.1 + irregUnitX.1).ofLp 0 := hlhs.symm
        _ = (WithLp.toLp 2 (![1 / 2, 0] : Fin 2 → ℝ)).ofLp 0 := h0
        _ = 1 / 2 := hrhs
    norm_num at heq

/-- Rank-one operator on `ErratumHilbert = ℓ²(ℕ; ℂ)` mapping `f ↦ f 0 • e₀`. -/
def projZeroCLM : ErratumHilbert →L[ℂ] ErratumHilbert :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f 0 • lpBasisVec 0
      map_add' := fun f g ↦ by simp [add_smul]
      map_smul' := fun c f ↦ by simp [smul_smul] }
    1 fun f ↦ by
      change ‖f 0 • lpBasisVec 0‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_smul]
      have h1 : ‖lpBasisVec 0‖ = 1 := by
        simpa only [lpBasisVec, norm_one] using
          (lp.norm_single (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ ↦ ℂ) (by norm_num) 0 (1 : ℂ))
      rw [h1, mul_one]
      exact lp.norm_apply_le_norm (by norm_num) f 0

private lemma projZeroCLM_ne_zero : projZeroCLM ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : ErratumHilbert →L[ℂ] ErratumHilbert ↦ T (lpBasisVec 0) 0) h
  change (lpBasisVec 0 0 • lpBasisVec 0) 0 = (0 : ErratumHilbert) 0 at h1
  simp only [lpBasisVec_apply, ite_true, one_smul, lp.coeFn_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

private def witnessOffDiagOp (k l : irregIndexTwoD) :
    ErratumHilbert →L[ℂ] ErratumHilbert :=
  if k = irregOrigin ∧ l = irregHalfX then projZeroCLM else 0

private def witnessBaskakovOp (k l : Fin 2 → ℤ) :
    ErratumHilbert →L[ℂ] ErratumHilbert :=
  if k = 0 ∧ l = ![1, 0] then projZeroCLM else 0

/-- **Joint intended-domain non-vacuity witness for Schur, Brandenburg, Jaffard, and anisotropic
polynomial/Schur Wiener pairs**: on the infinite-dimensional Hilbert space `ℓ²(ℕ; ℂ)`, the
non-lattice relatively separated index set `irregIndexTwoD ⊆ ℝ²`, admissible polynomial weight
`ν = polyWeight 3` (`s = 3 > 2 = dim`), and anisotropic multi-index `α = ![1, 2]`, exhibits an
explicit non-diagonal bounded operator `T` whose inverse in `B(ℓ²(irregIndexTwoD; ℓ²(ℕ; ℂ)))` is
non-trivial and witnesses membership and spectral invariance across every algebra. -/
theorem witness_intended_domain_irregTwoD :
    let ν : EuclideanSpace ℝ (Fin 2) → ℝ := WeightSpace.polyWeight 3
    let hν : WeightSpace.IsAdmissibleWeight ν :=
      WeightSpace.isAdmissibleWeight_polyWeight (by norm_num)
    let _ : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
    let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
    let α : Fin 2 → ℕ := ![1, 2]
    ∃ (T : BoundedHilbertSeqOp irregIndexTwoD ErratumHilbert),
      InnerProductSpace.opMatrix T irregOrigin irregHalfX = projZeroCLM ∧
      T ∈ (SchurMatrix.solidMatrixAlgebra (ν := ν) (X := irregIndexTwoD)
        (H := ErratumHilbert)).toStarSubalgebra ∧
      T ∈ (jaffardSolidMatrixAlgebra (H := ErratumHilbert) irregIndexTwoD_isRelativelySeparated
        (by norm_num : ((2 : ℕ) : ℝ) < 3)).toStarSubalgebra ∧
      T ∈ (anisotropicPolyAlgebra (H := ErratumHilbert) irregIndexTwoD_isRelativelySeparated
        (by norm_num : ((2 : ℕ) : ℝ) < 3) α).toStarSubalgebra ∧
      T ∈ (anisotropicSchurAlgebra (X := irregIndexTwoD) (H := ErratumHilbert) ν
        α).toStarSubalgebra ∧
      IsUnit (1 + T) ∧
      ∃ A_schur : SchurMatrix ν 1 irregIndexTwoD ErratumHilbert,
        SchurMatrix.toOpStarAlgHom (d := 2) (ν := ν) (X := irregIndexTwoD)
          (H := ErratumHilbert) A_schur = 1 + T ∧ IsUnit A_schur := by
  intro ν hν _ _ _ α
  let 𝒜_schur := SchurMatrix.solidMatrixAlgebra (ν := ν) (X := irregIndexTwoD)
    (H := ErratumHilbert)
  let c0 : ℝ := ν (irregOrigin.1 - irregHalfX.1)
  have hc0_pos : 0 < c0 := hν.isPosWeight _
  let c1 : ℝ := (∏ j : Fin 2, (1 + |irregOrigin.1 j - irregHalfX.1 j|) ^ α j)
  have hc1_pos : 0 < c1 := Finset.prod_pos fun _ _ ↦ by positivity
  let M_norm_bd : ℝ := c0 * c1 * ‖projZeroCLM‖ + 1
  have hschur_lt (c : ℝ) (hc : 0 ≤ c) :
      schurENorm ν 1 irregIndexTwoD
        (fun k l ↦ if k = irregOrigin ∧ l = irregHalfX then (c : ℂ) • projZeroCLM else 0) < ∞ := by
    have hbd : ∀ k l : irregIndexTwoD,
        ENNReal.ofReal (ν (k.1 - l.1) *
          ‖if k = irregOrigin ∧ l = irregHalfX then (c : ℂ) • projZeroCLM else 0‖) ≤
          if k = irregOrigin ∧ l = irregHalfX then
            ENNReal.ofReal (c0 * c * ‖projZeroCLM‖)
          else 0 := fun k l ↦ by
      by_cases hkl : k = irregOrigin ∧ l = irregHalfX
      · rcases hkl with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hc]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [c0]; ring))
      · simp [hkl]
    have hrow (k : irregIndexTwoD) :
        (∑' l : irregIndexTwoD, ENNReal.ofReal (ν (k.1 - l.1) *
          ‖if k = irregOrigin ∧ l = irregHalfX then (c : ℂ) • projZeroCLM else 0‖)) ≤
          ENNReal.ofReal (c0 * c * ‖projZeroCLM‖) := by
      by_cases hk : k = irregOrigin
      · subst hk
        rw [tsum_eq_single irregHalfX fun l hl ↦ by simp [hl]]
        simpa using hbd irregOrigin irregHalfX
      · rw [tsum_eq_zero_iff.mpr fun l ↦ by simp [hk]]
        exact bot_le
    have hcol (l : irregIndexTwoD) :
        (∑' k : irregIndexTwoD, ENNReal.ofReal (ν (k.1 - l.1) *
          ‖if k = irregOrigin ∧ l = irregHalfX then (c : ℂ) • projZeroCLM else 0‖)) ≤
          ENNReal.ofReal (c0 * c * ‖projZeroCLM‖) := by
      by_cases hl : l = irregHalfX
      · subst hl
        rw [tsum_eq_single irregOrigin fun k hk ↦ by simp [hk]]
        simpa using hbd irregOrigin irregHalfX
      · rw [tsum_eq_zero_iff.mpr fun k ↦ by simp [hl]]
        exact bot_le
    rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_lt_iff]
    exact ⟨(iSup_le hrow).trans_lt ENNReal.ofReal_lt_top,
      (iSup_le hcol).trans_lt ENNReal.ofReal_lt_top⟩
  let A_schur : SchurMatrix ν 1 irregIndexTwoD ErratumHilbert :=
    SchurMatrix.ofMatrix witnessOffDiagOp (by
      have h1 : (fun k l : irregIndexTwoD ↦
          if k = irregOrigin ∧ l = irregHalfX then ((1 : ℝ) : ℂ) • projZeroCLM else 0) =
          witnessOffDiagOp := by
        funext k l
        simp only [witnessOffDiagOp, Complex.ofReal_one, one_smul]
      rw [← h1]
      exact hschur_lt 1 zero_le_one)
  let T : BoundedHilbertSeqOp irregIndexTwoD ErratumHilbert :=
    SchurMatrix.toOpStarAlgHom (d := 2) (ν := ν) (X := irregIndexTwoD)
      (H := ErratumHilbert) A_schur
  have hT_mat : InnerProductSpace.opMatrix T = witnessOffDiagOp := by
    funext k l
    dsimp only [T]
    rw [SchurMatrix.toOpStarAlgHom_apply, SchurMatrix.opMatrix_toOpCLM_apply]
    rfl
  have hT_entry : InnerProductSpace.opMatrix T irregOrigin irregHalfX = projZeroCLM := by
    rw [hT_mat]
    simp [witnessOffDiagOp]
  have hT_schur : T ∈ 𝒜_schur.toStarSubalgebra :=
    (SchurMatrix.solidMatrixAlgebra_mem_iff T).mpr (by
      rw [hT_mat]
      have h1 : (fun k l : irregIndexTwoD ↦
          if k = irregOrigin ∧ l = irregHalfX then ((1 : ℝ) : ℂ) • projZeroCLM else 0) =
          witnessOffDiagOp := by
        funext k l
        simp only [witnessOffDiagOp, Complex.ofReal_one, one_smul]
      rw [← h1]
      exact hschur_lt 1 zero_le_one)
  have hT_poly : ∃ C > 0, ∀ k l : irregIndexTwoD,
      ‖InnerProductSpace.opMatrix T k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-(3 : ℝ)) := by
    refine ⟨c0 * ‖projZeroCLM‖ + 1, by positivity, fun k l ↦ ?_⟩
    rw [hT_mat]
    by_cases hkl : k = irregOrigin ∧ l = irregHalfX
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [witnessOffDiagOp, and_self, ite_true]
      have hν_eq : c0 = (1 + ‖irregOrigin.1 - irregHalfX.1‖) ^ (3 : ℝ) := by
        simp [c0, ν, WeightSpace.polyWeight_apply]
      have hpos : 0 < (1 + ‖irregOrigin.1 - irregHalfX.1‖) ^ (3 : ℝ) := by positivity
      calc ‖projZeroCLM‖
          ≤ (c0 * ‖projZeroCLM‖ + 1) * (c0⁻¹) := by
            rw [le_mul_inv_iff₀ hc0_pos]; nlinarith
        _ = (c0 * ‖projZeroCLM‖ + 1) * (1 + ‖irregOrigin.1 - irregHalfX.1‖) ^ (-(3 : ℝ)) := by
            rw [hν_eq, Real.rpow_neg (by positivity)]
    · simp only [witnessOffDiagOp, hkl, ite_false, norm_zero]
      positivity
  have hT_jaffard : T ∈ (jaffardSolidMatrixAlgebra (H := ErratumHilbert)
      irregIndexTwoD_isRelativelySeparated (by norm_num : ((2 : ℕ) : ℝ) < 3)).toStarSubalgebra :=
    (jaffardSolidMatrixAlgebra_mem_iff irregIndexTwoD_isRelativelySeparated
      (by norm_num : ((2 : ℕ) : ℝ) < 3) T).mpr hT_poly
  have hT_anisoPoly : T ∈ (anisotropicPolyAlgebra (H := ErratumHilbert)
      irregIndexTwoD_isRelativelySeparated
      (by norm_num : ((2 : ℕ) : ℝ) < 3) α).toStarSubalgebra := by
    rw [(anisotropicpolynomial (H := ErratumHilbert) irregIndexTwoD_isRelativelySeparated
      (by norm_num : ((2 : ℕ) : ℝ) < 3) α).2.2.2 T]
    refine ⟨M_norm_bd, by positivity, fun k l ↦ ?_⟩
    rw [hT_mat]
    by_cases hkl : k = irregOrigin ∧ l = irregHalfX
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [witnessOffDiagOp, and_self, ite_true]
      have hν_eq : c0 = (1 + ‖irregOrigin.1 - irregHalfX.1‖) ^ (3 : ℝ) := by
        simp [c0, ν, WeightSpace.polyWeight_apply]
      have hprod_eq : (∏ j : Fin 2, (1 + |irregOrigin.1 j - irregHalfX.1 j|) ^ (-(α j : ℝ))) =
          c1⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [hprod_eq, Real.rpow_neg (by positivity), ← hν_eq, mul_assoc]
      have hpos : 0 < c0 * c1 := mul_pos hc0_pos hc1_pos
      calc ‖projZeroCLM‖
          ≤ M_norm_bd * (c0 * c1)⁻¹ := by
            rw [le_mul_inv_iff₀ hpos]
            dsimp only [M_norm_bd]; linarith
        _ = M_norm_bd * (c0⁻¹ * c1⁻¹) := by rw [mul_inv_rev, mul_comm c1⁻¹ c0⁻¹]
    · simp only [witnessOffDiagOp, hkl, ite_false, norm_zero]
      exact mul_nonneg (mul_nonneg (by dsimp only [M_norm_bd]; positivity)
        (Real.rpow_nonneg (by positivity) _)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hT_anisoSchur : T ∈ (anisotropicSchurAlgebra (X := irregIndexTwoD) (H := ErratumHilbert)
      ν α).toStarSubalgebra := by
    rw [(anisotropicschur (X := irregIndexTwoD) (H := ErratumHilbert)
      irregIndexTwoD_isRelativelySeparated hν
      ⟨1, ⟨by norm_num, le_rfl⟩, 1, by norm_num, fun x ↦ by
        rw [one_mul]
        simp only [WeightSpace.polyWeight_apply]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by norm_num)⟩
      α).2.2.2 T]
    have hcongr : (fun k l : irregIndexTwoD ↦
        (∏ j : Fin 2, (1 + |k.1 j - l.1 j|) ^ α j : ℝ) • InnerProductSpace.opMatrix T k l) =
        fun k l ↦ if k = irregOrigin ∧ l = irregHalfX then (c1 : ℂ) • projZeroCLM else 0 := by
      funext k l
      rw [hT_mat]
      by_cases hkl : k = irregOrigin ∧ l = irregHalfX
      · rcases hkl with ⟨rfl, rfl⟩
        simp only [witnessOffDiagOp, and_self, ite_true, c1]
        rfl
      · simp [witnessOffDiagOp, hkl]
    change schurENorm ν 1 irregIndexTwoD (fun k l ↦
      (∏ j : Fin 2, (1 + |k.1 j - l.1 j|) ^ α j : ℝ) • InnerProductSpace.opMatrix T k l) < ∞
    rw [hcongr]
    exact hschur_lt c1 hc1_pos.le
  have hT2 : T * T = 0 := by
    apply InnerProductSpace.eq_of_opMatrix_eq
    funext k l
    have hsum : HasSum (fun n : irregIndexTwoD ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l)
        (InnerProductSpace.opMatrix (T * T) k l) := by
      change HasSum (fun n : irregIndexTwoD ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l)
        (InnerProductSpace.opMatrix (T ∘L T) k l)
      refine opMatrix_comp_hasSum_norm T T k l ?_
      rw [hT_mat]
      refine summable_of_ne_finset_zero (s := {irregHalfX}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [witnessOffDiagOp, hn]
    have hzero : (fun n : irregIndexTwoD ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l) = fun _ ↦ 0 := by
      funext n
      rw [hT_mat]
      by_cases h1 : k = irregOrigin ∧ n = irregHalfX
      · rcases h1 with ⟨rfl, rfl⟩
        have hne : irregHalfX ≠ irregOrigin := irregOrigin_ne_irregHalfX.symm
        simp [witnessOffDiagOp, hne]
      · simp [witnessOffDiagOp, h1]
    rw [hzero] at hsum
    rw [InnerProductSpace.opMatrix_zero]
    exact (hasSum_zero.unique hsum).symm
  have hunit_op : IsUnit (1 + T) := by
    refine ⟨⟨1 + T, 1 - T, ?_, ?_⟩, rfl⟩
    · calc (1 + T) * (1 - T) = (1 + T) * 1 - (1 + T) * T := mul_sub _ _ _
        _ = (1 + T) - (T + T * T) := by rw [mul_one, add_mul, one_mul]
        _ = 1 := by rw [hT2, add_zero, add_sub_cancel_right]
    · calc (1 - T) * (1 + T) = (1 - T) * 1 + (1 - T) * T := mul_add _ _ _
        _ = (1 - T) + (T - T * T) := by rw [mul_one, sub_mul, one_mul]
        _ = 1 := by rw [hT2, sub_zero, sub_add_cancel]
  have hW_schur : IsWienerPair
      (SchurMatrix.toOpStarAlgHom (d := 2) (ν := ν) (X := irregIndexTwoD)
        (H := ErratumHilbert)).toAlgHom :=
    SchurMatrix.schur_isWienerPair irregIndexTwoD_isRelativelySeparated hν
      ⟨1, ⟨by norm_num, le_rfl⟩, 1, by norm_num, fun x ↦ by
        rw [one_mul]
        simp only [WeightSpace.polyWeight_apply]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by norm_num)⟩
  have h1T_eq : SchurMatrix.toOpStarAlgHom (d := 2) (ν := ν) (X := irregIndexTwoD)
      (H := ErratumHilbert) (1 + A_schur) = 1 + T := by
    rw [map_add, map_one]
  have hunit_schur : IsUnit (1 + A_schur) :=
    ((isWienerPair_iff _).mp hW_schur).2 (1 + A_schur) (h1T_eq ▸ hunit_op)
  exact ⟨T, hT_entry, hT_schur, hT_jaffard, hT_anisoPoly, hT_anisoSchur,
    hunit_op, 1 + A_schur, h1T_eq, hunit_schur⟩

/-- **Joint intended-domain non-vacuity witness for Baskakov–Gohberg–Sjöstrand and anisotropic
Baskakov Wiener pairs**: on `ℤ²` and infinite-dimensional `ℓ²(ℕ; ℂ)` with `ν = polyWeight 1` and
`α = ![1, 1]`, constructs a non-diagonal bounded operator `T` with `1 + T` invertible in both `C_ν`
and `C_{ν, α}`. -/
theorem witness_baskakov_non_diagonal :
    let ν : EuclideanSpace ℝ (Fin 2) → ℝ := WeightSpace.polyWeight 1
    let hν : WeightSpace.IsAdmissibleWeight ν :=
      WeightSpace.isAdmissibleWeight_polyWeight zero_le_one
    let _ : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
    let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
    let α : Fin 2 → ℕ := ![1, 1]
    ∃ T : BoundedHilbertSeqOp (Fin 2 → ℤ) ErratumHilbert,
      InnerProductSpace.opMatrix T 0 ![1, 0] = projZeroCLM ∧
      T ∈ (anisotropicBaskakovAlgebra (d := 2) (H := ErratumHilbert) ν α).toStarSubalgebra ∧
      IsUnit (1 + T) ∧
      ∃ B : BaskakovMatrix ν ErratumHilbert,
        BaskakovMatrix.toOpStarAlgHom (d := 2) (ν := ν) (H := ErratumHilbert) B = 1 + T ∧
        IsUnit B := by
  intro ν hν _ _ _ α
  let e1 : Fin 2 → ℤ := ![1, 0]
  have he1_ne : (0 : Fin 2 → ℤ) ≠ e1 := fun h ↦ by
    have := congrFun h 0
    simp [e1] at this
  have hdiag (l : Fin 2 → ℤ) :
      baskakovDiagENorm witnessBaskakovOp l =
        if l = -e1 then ENNReal.ofReal ‖projZeroCLM‖ else 0 := by
    rw [baskakovDiagENorm_def]
    by_cases hl : l = -e1
    · subst hl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · by_cases hk : k = 0
        · subst hk; simp [witnessBaskakovOp, e1]
        · simp [witnessBaskakovOp, hk]
      · refine le_trans ?_ (le_iSup (fun k : Fin 2 → ℤ ↦
          ENNReal.ofReal ‖witnessBaskakovOp k (k - -e1)‖) 0)
        simp [witnessBaskakovOp, e1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
      by_cases hk : k = 0
      · subst hk
        have hne : 0 - l ≠ e1 := fun h ↦ hl (by rw [zero_sub] at h; rw [← h, neg_neg])
        have hzero : witnessBaskakovOp 0 (0 - l) = 0 := by
          dsimp only [witnessBaskakovOp]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne
        rw [hzero, norm_zero, ENNReal.ofReal_zero]
      · simp [witnessBaskakovOp, hk]
  have hbask_lt : baskakovENorm ν witnessBaskakovOp < ∞ := by
    rw [baskakovENorm_def]
    have hts : (∑' l : Fin 2 → ℤ,
        baskakovDiagENorm witnessBaskakovOp l * ENNReal.ofReal (ν (DiscreteConvolution.intVec l))) =
        ENNReal.ofReal ‖projZeroCLM‖ * ENNReal.ofReal (ν (DiscreteConvolution.intVec (-e1))) := by
      rw [tsum_eq_single (-e1) fun l hl ↦ by simp [hdiag l, hl]]
      simp [hdiag (-e1)]
    rw [hts]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let A_bask : BaskakovMatrix ν ErratumHilbert :=
    BaskakovMatrix.ofMatrix witnessBaskakovOp hbask_lt
  let T : BoundedHilbertSeqOp (Fin 2 → ℤ) ErratumHilbert :=
    BaskakovMatrix.toOpStarAlgHom (d := 2) (ν := ν) (H := ErratumHilbert) A_bask
  have hT_mat : InnerProductSpace.opMatrix T = witnessBaskakovOp := by
    funext k l
    dsimp only [T]
    rw [BaskakovMatrix.toOpStarAlgHom_apply, BaskakovMatrix.opMatrix_toOp]
  have hT_entry : InnerProductSpace.opMatrix T 0 ![1, 0] = projZeroCLM := by
    rw [hT_mat]
    simp [witnessBaskakovOp]
  have hT_aniso :
      T ∈ (anisotropicBaskakovAlgebra (d := 2) (H := ErratumHilbert) ν α).toStarSubalgebra := by
    rw [(anisotropicCv (d := 2) (H := ErratumHilbert) hν.hasGRSCondition α).2.2.2 T]
    rw [hT_mat]
    have hts : (∑' l : Fin 2 → ℤ,
        ENNReal.ofReal (∏ j : Fin 2, (1 + |(l j : ℝ)|) ^ α j) *
          baskakovDiagENorm witnessBaskakovOp l *
          ENNReal.ofReal (ν (DiscreteConvolution.intVec l))) =
        ENNReal.ofReal (∏ j : Fin 2, (1 + |((-e1 j : ℤ) : ℝ)|) ^ α j) *
          ENNReal.ofReal ‖projZeroCLM‖ * ENNReal.ofReal (ν (DiscreteConvolution.intVec (-e1))) := by
      rw [tsum_eq_single (-e1) fun l hl ↦ by simp [hdiag l, hl]]
      simp [hdiag (-e1)]
    rw [hts]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hT2 : T * T = 0 := by
    apply InnerProductSpace.eq_of_opMatrix_eq
    funext k l
    have hsum : HasSum (fun n : Fin 2 → ℤ ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l)
        (InnerProductSpace.opMatrix (T * T) k l) := by
      change HasSum (fun n : Fin 2 → ℤ ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l)
        (InnerProductSpace.opMatrix (T ∘L T) k l)
      refine opMatrix_comp_hasSum_norm T T k l ?_
      rw [hT_mat]
      refine summable_of_ne_finset_zero (s := {e1}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [witnessBaskakovOp, e1, hn]
    have hzero : (fun n : Fin 2 → ℤ ↦
        InnerProductSpace.opMatrix T k n ∘L InnerProductSpace.opMatrix T n l) = fun _ ↦ 0 := by
      funext n
      rw [hT_mat]
      by_cases h1 : k = 0 ∧ n = e1
      · rcases h1 with ⟨rfl, rfl⟩
        simp [witnessBaskakovOp, e1, he1_ne.symm]
      · simp [witnessBaskakovOp, e1, h1]
    rw [hzero] at hsum
    rw [InnerProductSpace.opMatrix_zero]
    exact (hasSum_zero.unique hsum).symm
  have hunit_op : IsUnit (1 + T) := by
    refine ⟨⟨1 + T, 1 - T, ?_, ?_⟩, rfl⟩
    · calc (1 + T) * (1 - T) = (1 + T) * 1 - (1 + T) * T := mul_sub _ _ _
        _ = (1 + T) - (T + T * T) := by rw [mul_one, add_mul, one_mul]
        _ = 1 := by rw [hT2, add_zero, add_sub_cancel_right]
    · calc (1 - T) * (1 + T) = (1 - T) * 1 + (1 - T) * T := mul_add _ _ _
        _ = (1 - T) + (T - T * T) := by rw [mul_one, sub_mul, one_mul]
        _ = 1 := by rw [hT2, sub_zero, sub_add_cancel]
  have h1T_eq : BaskakovMatrix.toOpStarAlgHom (d := 2) (ν := ν) (H := ErratumHilbert)
      (1 + A_bask) = 1 + T := by
    rw [map_add, map_one]
  have hW_bask : IsWienerPair
      (BaskakovMatrix.toOpStarAlgHom (d := 2) (ν := ν) (H := ErratumHilbert)).toAlgHom :=
    baskakov_isWienerPair (d := 2) (ν := ν) (H := ErratumHilbert) hν.hasGRSCondition
  have hunit_bask : IsUnit (1 + A_bask) :=
    ((isWienerPair_iff _).mp hW_bask).2 (1 + A_bask) (h1T_eq ▸ hunit_op)
  exact ⟨T, hT_entry, hT_aniso, hunit_op, 1 + A_bask, h1T_eq, hunit_bask⟩

end DomainWitnesses

end Papers.arxiv_2407_16416
