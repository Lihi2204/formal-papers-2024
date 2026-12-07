module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.SchurInverseClosed
public import Papers.arxiv_2407_16416.OffDiagonalJaffard
public import Papers.arxiv_2407_16416.AnisotropicDecay

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Real.Basic

/-!
# Counterexamples for Source Discrepancies in arXiv:2407.16416

Compiling counterexamples on genuine, non-degenerate carriers satisfying every standing assumption
of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*
(`arXiv:2407.16416`), demonstrating why the repaired statements formalized in the companion modules
are necessary.

## Main declarations

* `erratum_rem26_opMatrix_comp_not_summable`: disproves operator-norm convergence in Remark 2.6
  on `X_ℤ ⊆ ℝ¹` and `H₀ = ℓ²(ℕ; ℂ)`.
* `erratum_lem39_approx_norm_not_tendsto`: disproves `lim_{n→∞} ‖A‖_{S^1_{ν_n}} = ‖A‖_{S^1_ν}`
  in Lemma 3.9 for `ν = polyWeight 1`.
* `erratum_lem41_literal_v2_fails_algebra_closure`: constructs an admissible weight `ν` satisfying
  `(\ref{generalv1})` and the literal inequality `(\ref{generalv2})` in Lemma 4.1 (`< C ν(k-l)`)
  for which `J_ν` is not closed under matrix multiplication (`opMatrixMul`).
* `erratum_eqnorm_jaffardOpNorm_not_star_isometry`, `erratum_realCommutator_star_sign`,
  `erratum_eqnorm_anisotropic_not_star_isometry`: disproves isometric involution for the
  left-regular operator norms on `J_ν` and `D(δ^α)` and exhibits the `-1` involution sign defect
  on un-rotated coordinate commutators `[M_j, A]` (`main.tex` L943).
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

section ErratumHelpers

/-- The separable infinite-dimensional Hilbert space `ℓ²(ℕ; ℂ)`. -/
abbrev ErratumHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The integer lattice `ℤ` embedded as a relatively separated subset of `ℝ¹`. -/
def erratumIndexZ : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (DiscreteConvolution.intVec (d := 1))

/-- The nonnegative integer lattice `ℕ` embedded as a relatively separated subset of `ℝ¹`. -/
def erratumIndexNat : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range (fun n : ℕ ↦ DiscreteConvolution.intVec (d := 1) (fun _ ↦ (n : ℤ)))

theorem erratumIndexZ_isRelativelySeparated :
    WeightSpace.IsRelativelySeparated erratumIndexZ :=
  WeightSpace.isRelativelySeparated_range_intVec 1

theorem erratumIndexNat_isRelativelySeparated :
    WeightSpace.IsRelativelySeparated erratumIndexNat :=
  erratumIndexZ_isRelativelySeparated.subset <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨fun _ ↦ (n : ℤ), rfl⟩

/-- Canonical `EuclideanSpace ℝ (Fin 1)` point corresponding to an integer `k : ℤ`. -/
def intPt (k : ℤ) : erratumIndexZ :=
  ⟨DiscreteConvolution.intVec (d := 1) (fun _ ↦ k), ⟨fun _ ↦ k, rfl⟩⟩

theorem intPt_injective : Function.Injective intPt := fun a b hab ↦ by
  have h := DiscreteConvolution.intVec_injective (d := 1) (Subtype.ext_iff.mp hab)
  exact congrFun h 0

/-- Equivalence `ℤ ≃ erratumIndexZ`. -/
def intEquivZ : ℤ ≃ erratumIndexZ where
  toFun := intPt
  invFun x := (x.2.choose) 0
  left_inv k := by
    have hk : (fun _ : Fin 1 ↦ k) = (intPt k).2.choose :=
      DiscreteConvolution.intVec_injective (d := 1) (intPt k).2.choose_spec.symm
    exact (congrFun hk 0).symm
  right_inv x := Subtype.ext <| by
    have hfun : (fun _ : Fin 1 ↦ x.2.choose 0) = x.2.choose :=
      funext fun j ↦ by fin_cases j; rfl
    change DiscreteConvolution.intVec (d := 1) (fun _ ↦ x.2.choose 0) = x.1
    rw [hfun, x.2.choose_spec]

/-- Equivalence `ℕ ≃ erratumIndexZ` constructed explicitly from `Int.ofNat` / `Int.negSucc`. -/
def natEquivZ : ℕ ≃ erratumIndexZ :=
  (Equiv.intEquivNat).symm.trans intEquivZ

/-- Distance formula `‖(intPt a).1 - (intPt b).1‖ = |a - b|`. -/
theorem intPt_sub_norm (a b : ℤ) :
    ‖(intPt a).1 - (intPt b).1‖ = |(a : ℝ) - (b : ℝ)| := by
  simp only [intPt, ← DiscreteConvolution.intVec_sub]
  rw [PiLp.norm_eq_of_L2]
  simp only [DiscreteConvolution.intVec_apply, Pi.sub_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  push_cast; rfl

/-- Zero lattice point `(intPt 0).1 = 0`. -/
@[simp, grind =] theorem intPt_zero_val : (intPt 0).1 = 0 := by
  change DiscreteConvolution.intVec (d := 1) (fun _ ↦ 0) = 0
  exact DiscreteConvolution.intVec_zero

/-- Difference identity `(intPt a).1 - (intPt b).1 = (intPt (a - b)).1`. -/
theorem intPt_sub_val (a b : ℤ) : (intPt a).1 - (intPt b).1 = (intPt (a - b)).1 := by
  change DiscreteConvolution.intVec (d := 1) (fun _ ↦ a) -
      DiscreteConvolution.intVec (d := 1) (fun _ ↦ b) =
    DiscreteConvolution.intVec (d := 1) (fun _ ↦ a - b)
  rw [← DiscreteConvolution.intVec_sub]; rfl

/-- `intPt` agrees with `intEquivZ`. -/
@[simp] theorem intEquivZ_apply (k : ℤ) : intEquivZ k = intPt k := by
  rw [intEquivZ]; rfl

private lemma intVec_fin1_sub_norm (a b : ℤ) :
    ‖(intPt a).1 - (intPt b).1‖ = |(a : ℝ) - (b : ℝ)| :=
  intPt_sub_norm a b

/-- Canonical `erratumIndexNat` point corresponding to `n : ℕ`. -/
def natPt (n : ℕ) : erratumIndexNat :=
  ⟨DiscreteConvolution.intVec (d := 1) (fun _ ↦ (n : ℤ)), ⟨n, rfl⟩⟩

theorem natPt_injective : Function.Injective natPt := fun a b hab ↦ by
  have h := DiscreteConvolution.intVec_injective (d := 1) (Subtype.ext_iff.mp hab)
  exact Int.ofNat.inj (congrFun h 0)

/-- Underlying `ℝ¹` vector of `natPt n`. -/
theorem natPt_val_eq (n : ℕ) :
    (natPt n).1 = DiscreteConvolution.intVec (d := 1) (fun _ ↦ (n : ℤ)) := by
  rw [natPt]

/-- Distance formula `‖(natPt a).1 - (natPt b).1‖ = |a - b|`. -/
theorem natPt_sub_norm_eq (a b : ℕ) :
    ‖(natPt a).1 - (natPt b).1‖ = |(a : ℝ) - (b : ℝ)| := by
  simp only [natPt_val_eq, ← DiscreteConvolution.intVec_sub]
  rw [PiLp.norm_eq_of_L2]
  simp only [DiscreteConvolution.intVec_apply, Pi.sub_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  push_cast; rfl

/-- Zeroth coordinate of `natPt n`. -/
theorem natPt_coord0 (n : ℕ) : (natPt n).1 0 = (n : ℝ) := by
  rw [natPt_val_eq, DiscreteConvolution.intVec_apply]
  simp

/-- Surjectivity of `natPt : ℕ → erratumIndexNat`. -/
theorem exists_natPt_eq (l : erratumIndexNat) : ∃ n : ℕ, l = natPt n := by
  rcases l with ⟨x, n, rfl⟩
  exact ⟨n, rfl⟩

private lemma memℓp_comp_equiv {ι₁ ι₂ H : Type*} [NormedAddCommGroup H] (e : ι₁ ≃ ι₂)
    {f : ι₂ → H} : Memℓp (fun i ↦ f (e i)) 2 ↔ Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, memℓp_gen_iff hp]
  exact e.summable_iff (f := fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal)

private lemma memℓp_comp_equiv_symm {ι₁ ι₂ H : Type*} [NormedAddCommGroup H] (e : ι₁ ≃ ι₂)
    {f : ι₁ → H} : Memℓp (fun j ↦ f (e.symm j)) 2 ↔ Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, memℓp_gen_iff hp]
  exact e.symm.summable_iff (f := fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def hilbertSeqEquivOfEquiv {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : ι₁ ≃ ι₂) : HilbertSeq ι₁ H ≃ₗᵢ[ℂ] HilbertSeq ι₂ H where
  toFun f := ⟨fun j ↦ f (e.symm j), (memℓp_comp_equiv_symm e).mpr (lp.memℓp f)⟩
  invFun g := ⟨fun i ↦ g (e i), (memℓp_comp_equiv e).mpr (lp.memℓp g)⟩
  left_inv f := lp.ext (funext fun i ↦ by dsimp only; rw [e.symm_apply_apply])
  right_inv g := lp.ext (funext fun j ↦ by dsimp only; rw [e.apply_symm_apply])
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hp.ne' (lp.norm_nonneg' _) (lp.norm_nonneg' _) ?_
    change (‖(⟨fun j ↦ f (e.symm j),
      (memℓp_comp_equiv_symm e).mpr (lp.memℓp f)⟩ : HilbertSeq ι₂ H)‖) ^ (2 : ℝ≥0∞).toReal =
      ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum (E := fun _ ↦ H) hp, lp.norm_rpow_eq_tsum (E := fun _ ↦ H) hp]
    exact e.symm.tsum_eq fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal

private lemma hilbertSeqEquivOfEquiv_apply {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : ι₁ ≃ ι₂) (f : HilbertSeq ι₁ H) (j : ι₂) :
    hilbertSeqEquivOfEquiv e f j = f (e.symm j) := rfl

private lemma hilbertSeqEquivOfEquiv_symm_single {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : ι₁ ≃ ι₂) (i : ι₁) (v : H) :
    (hilbertSeqEquivOfEquiv e).symm (InnerProductSpace.singleLpCLM (𝕜 := ℂ) (e i) v) =
      InnerProductSpace.singleLpCLM (𝕜 := ℂ) i v := by
  classical
  ext k
  change (InnerProductSpace.singleLpCLM (𝕜 := ℂ) (e i) v) (e k) =
    (InnerProductSpace.singleLpCLM (𝕜 := ℂ) i v) k
  by_cases hik : k = i
  · subst hik; simp only [InnerProductSpace.singleLpCLM_apply_self]
  · have hne : e k ≠ e i := fun h ↦ hik (e.injective h)
    rw [InnerProductSpace.singleLpCLM_apply_ne hne, InnerProductSpace.singleLpCLM_apply_ne hik]

private lemma norm_conjStarAlgEquiv_eq' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) :
    ‖e.conjStarAlgEquiv T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
    exact (T.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖T x‖ = ‖e.conjStarAlgEquiv T (e x)‖ := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.norm_map]
    rw [hnorm]
    exact ((e.conjStarAlgEquiv T).le_opNorm (e x)).trans_eq (by rw [e.norm_map])

private lemma opMatrix_conj {ι₁ ι₂ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : ι₁ ≃ ι₂)
    (T : BoundedHilbertSeqOp ι₁ H) (k l : ι₁) :
    InnerProductSpace.opMatrix (hilbertSeqEquivOfEquiv e |>.conjStarAlgEquiv T) (e k) (e l) =
      InnerProductSpace.opMatrix T k l := by
  ext v
  rw [InnerProductSpace.opMatrix_apply, InnerProductSpace.opMatrix_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hilbertSeqEquivOfEquiv_apply,
    e.symm_apply_apply, hilbertSeqEquivOfEquiv_symm_single]

end ErratumHelpers

/-! ### Erratum 1: Remark 2.6 -/

section Erratum1

/-- **Counterexample to Remark 2.6**: on the relatively separated
index set `erratumIndexZ ⊆ ℝ¹` and separable Hilbert space `H₀ = ℓ²(ℕ; ℂ)`, there exist
`A, B ∈ B(ℓ²(X; H₀))` with `‖A‖ = 1` and `‖B‖ = 1` such that `[AB]_{k₀, k₀} = 1`, while for
every `n : erratumIndexZ` we have `‖A_{k₀, n} ∘L B_{n, k₀}‖ = 1`, so the matrix-product series
`∑' n, A_{k₀, n} ∘L B_{n, k₀}` fails to converge in the operator-norm topology of `B(H₀)`
(even though it converges in the strong operator topology by `opMatrix_comp_hasSum_sot`). -/
theorem erratum_rem26_opMatrix_comp_not_summable :
    ∃ (A B : BoundedHilbertSeqOp erratumIndexZ ErratumHilbert) (k₀ : erratumIndexZ),
      ‖A‖ = 1 ∧ ‖B‖ = 1 ∧
      InnerProductSpace.opMatrix (A ∘L B) k₀ k₀ = 1 ∧
      (∀ n : erratumIndexZ,
        ‖InnerProductSpace.opMatrix A k₀ n ∘L InnerProductSpace.opMatrix B n k₀‖ = 1) ∧
      ¬ Summable (fun n : erratumIndexZ ↦
        InnerProductSpace.opMatrix A k₀ n ∘L InnerProductSpace.opMatrix B n k₀) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hAB₀, hnorm₀, hnot⟩ :=
    InnerProductSpace.exists_opMatrix_comp_not_summable
  let e := natEquivZ
  let U := hilbertSeqEquivOfEquiv (H := ErratumHilbert) e
  let A := U.conjStarAlgEquiv A₀
  let B := U.conjStarAlgEquiv B₀
  refine ⟨A, B, e 0, (norm_conjStarAlgEquiv_eq' U A₀).trans hA₀,
    (norm_conjStarAlgEquiv_eq' U B₀).trans hB₀, ?_, ?_, ?_⟩
  · have hmul : A ∘L B = U.conjStarAlgEquiv (A₀ ∘L B₀) := (map_mul U.conjStarAlgEquiv A₀ B₀).symm
    rw [hmul, opMatrix_conj, hAB₀]
  · intro n
    have heq : n = e (e.symm n) := (e.apply_symm_apply n).symm
    rw [heq, opMatrix_conj, opMatrix_conj]
    exact hnorm₀ (e.symm n)
  · intro hsum
    apply hnot
    have hcomp := ((e.summable_iff (f := fun n ↦
      InnerProductSpace.opMatrix A (e 0) n ∘L InnerProductSpace.opMatrix B n (e 0))).mpr hsum)
    exact hcomp.congr fun m ↦ by rw [Function.comp_apply, opMatrix_conj, opMatrix_conj]

end Erratum1

/-! ### Erratum 2: Lemma 3.9 -/

section Erratum2

private def scalarCLM (c : ℂ) : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ

private lemma norm_scalarCLM (c : ℂ) : ‖scalarCLM c‖ = ‖c‖ := by
  simp [scalarCLM, norm_smul, ContinuousLinearMap.norm_id]

private lemma scalarCLM_adjoint (c : ℂ) : (scalarCLM c).adjoint = scalarCLM (starRingEnd ℂ c) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [scalarCLM]; ring

private def swap01OpMatrix : OpMatrix erratumIndexZ ℂ :=
  fun k l ↦
    if (k = intPt 0 ∧ l = intPt 1) ∨ (k = intPt 1 ∧ l = intPt 0) then scalarCLM 1 else 0

private lemma norm_swap01OpMatrix (k l : erratumIndexZ) :
    ‖swap01OpMatrix k l‖ =
      if (k = intPt 0 ∧ l = intPt 1) ∨ (k = intPt 1 ∧ l = intPt 0) then 1 else 0 := by
  by_cases h : (k = intPt 0 ∧ l = intPt 1) ∨ (k = intPt 1 ∧ l = intPt 0)
  · simp [swap01OpMatrix, h, norm_scalarCLM]
  · simp [swap01OpMatrix, h]

private lemma swap01_entry_ne_zero {k l : erratumIndexZ}
    (hk : ¬ (k = intPt 0 ∧ l = intPt 1 ∨ k = intPt 1 ∧ l = intPt 0)) :
    ‖swap01OpMatrix k l‖ = 0 := by
  simp [norm_swap01OpMatrix, hk]

private lemma swap01_row_poly (k : erratumIndexZ) :
    (∑' l : erratumIndexZ, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖swap01OpMatrix k l‖)) = if k = intPt 0 ∨ k = intPt 1 then 2 else 0 := by
  have h01_ne : intPt 0 ≠ intPt 1 := fun h ↦ by have := intPt_injective h; omega
  by_cases hk0 : k = intPt 0
  · subst hk0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      tsum_eq_single (intPt 1) fun l hl ↦ by
        rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ hl h1.2) (fun h2 ↦ h01_ne h2.1)),
          mul_zero, ENNReal.ofReal_zero]]
    simp only [WeightSpace.polyWeight_apply, intVec_fin1_sub_norm, norm_swap01OpMatrix,
      true_and, true_or, ite_true, mul_one, Int.cast_zero, Int.cast_one,
      zero_sub, abs_neg, abs_one, Real.rpow_one]
    norm_num
  · by_cases hk1 : k = intPt 1
    · subst hk1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h),
        tsum_eq_single (intPt 0) fun l hl ↦ by
          rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ h01_ne h1.1.symm) (fun h2 ↦ hl h2.2)),
            mul_zero, ENNReal.ofReal_zero]]
      simp only [WeightSpace.polyWeight_apply, intVec_fin1_sub_norm, norm_swap01OpMatrix,
        true_and, or_true, ite_true, mul_one, Int.cast_zero, Int.cast_one,
        sub_zero, abs_one, Real.rpow_one]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto)),
        tsum_eq_zero_iff.mpr fun l ↦ by
          rw [swap01_entry_ne_zero (by rintro (⟨h0, _⟩ | ⟨h1, _⟩) <;> contradiction),
            mul_zero, ENNReal.ofReal_zero]]

private lemma swap01_col_poly (l : erratumIndexZ) :
    (∑' k : erratumIndexZ, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖swap01OpMatrix k l‖)) = if l = intPt 0 ∨ l = intPt 1 then 2 else 0 := by
  have h01_ne : intPt 0 ≠ intPt 1 := fun h ↦ by have := intPt_injective h; omega
  by_cases hl0 : l = intPt 0
  · subst hl0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      tsum_eq_single (intPt 1) fun k hk ↦ by
        rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ h01_ne h1.2) (fun h2 ↦ hk h2.1)),
          mul_zero, ENNReal.ofReal_zero]]
    simp only [WeightSpace.polyWeight_apply, intVec_fin1_sub_norm, norm_swap01OpMatrix,
      and_true, or_true, ite_true, mul_one, Int.cast_zero, Int.cast_one,
      sub_zero, abs_one, Real.rpow_one]
    norm_num
  · by_cases hl1 : l = intPt 1
    · subst hl1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h),
        tsum_eq_single (intPt 0) fun k hk ↦ by
          rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ hk h1.1) (fun h2 ↦ h01_ne h2.2.symm)),
            mul_zero, ENNReal.ofReal_zero]]
      simp only [WeightSpace.polyWeight_apply, intVec_fin1_sub_norm, norm_swap01OpMatrix,
        and_true, true_or, ite_true, mul_one, Int.cast_zero, Int.cast_one,
        zero_sub, abs_neg, abs_one, Real.rpow_one]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto)),
        tsum_eq_zero_iff.mpr fun k ↦ by
          rw [swap01_entry_ne_zero (by rintro (⟨_, h1⟩ | ⟨_, h0⟩) <;> contradiction),
            mul_zero, ENNReal.ofReal_zero]]

private lemma swap01_schurENorm_poly :
    schurENorm (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1) 1
        erratumIndexZ swap01OpMatrix = 2 := by
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one]
  have hrow : (⨆ k : erratumIndexZ, ∑' l : erratumIndexZ, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖swap01OpMatrix k l‖)) = 2 := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · rw [swap01_row_poly]; split_ifs <;> simp
    · calc (2 : ℝ≥0∞) = if intPt 0 = intPt 0 ∨ intPt 0 = intPt 1 then 2 else 0 := by simp
        _ = ∑' l : erratumIndexZ, ENNReal.ofReal
              (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 ((intPt 0).1 - l.1) *
                ‖swap01OpMatrix (intPt 0) l‖) := (swap01_row_poly (intPt 0)).symm
        _ ≤ _ := le_iSup (fun k : erratumIndexZ ↦ ∑' l : erratumIndexZ, ENNReal.ofReal
            (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
              ‖swap01OpMatrix k l‖)) (intPt 0)
  have hcol : (⨆ l : erratumIndexZ, ∑' k : erratumIndexZ, ENNReal.ofReal
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
        ‖swap01OpMatrix k l‖)) = 2 := by
    refine le_antisymm (iSup_le fun l ↦ ?_) ?_
    · rw [swap01_col_poly]; split_ifs <;> simp
    · calc (2 : ℝ≥0∞) = if intPt 0 = intPt 0 ∨ intPt 0 = intPt 1 then 2 else 0 := by simp
        _ = ∑' k : erratumIndexZ, ENNReal.ofReal
              (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - (intPt 0).1) *
                ‖swap01OpMatrix k (intPt 0)‖) := (swap01_col_poly (intPt 0)).symm
        _ ≤ _ := le_iSup (fun l : erratumIndexZ ↦ ∑' k : erratumIndexZ, ENNReal.ofReal
            (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin 1)) 1 (k.1 - l.1) *
              ‖swap01OpMatrix k l‖)) (intPt 0)
  rw [hrow, hcol, max_self]

private lemma swap01_row_unweighted (k : erratumIndexZ) :
    (∑' l : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) =
      if k = intPt 0 ∨ k = intPt 1 then 1 else 0 := by
  have h01_ne : intPt 0 ≠ intPt 1 := fun h ↦ by have := intPt_injective h; omega
  by_cases hk0 : k = intPt 0
  · subst hk0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      tsum_eq_single (intPt 1) fun l hl ↦ by
        rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ hl h1.2) (fun h2 ↦ h01_ne h2.1)),
          mul_zero, ENNReal.ofReal_zero]]
    simp [norm_swap01OpMatrix]
  · by_cases hk1 : k = intPt 1
    · subst hk1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h),
        tsum_eq_single (intPt 0) fun l hl ↦ by
          rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ h01_ne h1.1.symm) (fun h2 ↦ hl h2.2)),
            mul_zero, ENNReal.ofReal_zero]]
      simp [norm_swap01OpMatrix]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto)),
        tsum_eq_zero_iff.mpr fun l ↦ by
          rw [swap01_entry_ne_zero (by rintro (⟨h0, _⟩ | ⟨h1, _⟩) <;> contradiction),
            mul_zero, ENNReal.ofReal_zero]]

private lemma swap01_col_unweighted (l : erratumIndexZ) :
    (∑' k : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) =
      if l = intPt 0 ∨ l = intPt 1 then 1 else 0 := by
  have h01_ne : intPt 0 ≠ intPt 1 := fun h ↦ by have := intPt_injective h; omega
  by_cases hl0 : l = intPt 0
  · subst hl0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
      tsum_eq_single (intPt 1) fun k hk ↦ by
        rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ h01_ne h1.2) (fun h2 ↦ hk h2.1)),
          mul_zero, ENNReal.ofReal_zero]]
    simp [norm_swap01OpMatrix]
  · by_cases hl1 : l = intPt 1
    · subst hl1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h),
        tsum_eq_single (intPt 0) fun k hk ↦ by
          rw [swap01_entry_ne_zero (fun h ↦ h.elim (fun h1 ↦ hk h1.1) (fun h2 ↦ h01_ne h2.2.symm)),
            mul_zero, ENNReal.ofReal_zero]]
      simp [norm_swap01OpMatrix]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto)),
        tsum_eq_zero_iff.mpr fun k ↦ by
          rw [swap01_entry_ne_zero (by rintro (⟨_, h1⟩ | ⟨_, h0⟩) <;> contradiction),
            mul_zero, ENNReal.ofReal_zero]]

private lemma swap01_schurENorm_unweighted :
    schurENorm (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) 1 erratumIndexZ swap01OpMatrix = 1 := by
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one]
  have hrow : (⨆ k : erratumIndexZ,
      ∑' l : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) = 1 := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · rw [swap01_row_unweighted]; split_ifs <;> simp
    · calc (1 : ℝ≥0∞) = if intPt 0 = intPt 0 ∨ intPt 0 = intPt 1 then 1 else 0 := by simp
        _ = ∑' l : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix (intPt 0) l‖) :=
            (swap01_row_unweighted (intPt 0)).symm
        _ ≤ _ := le_iSup (fun k : erratumIndexZ ↦
            ∑' l : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) (intPt 0)
  have hcol : (⨆ l : erratumIndexZ,
      ∑' k : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) = 1 := by
    refine le_antisymm (iSup_le fun l ↦ ?_) ?_
    · rw [swap01_col_unweighted]; split_ifs <;> simp
    · calc (1 : ℝ≥0∞) = if intPt 0 = intPt 0 ∨ intPt 0 = intPt 1 then 1 else 0 := by simp
        _ = ∑' k : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k (intPt 0)‖) :=
            (swap01_col_unweighted (intPt 0)).symm
        _ ≤ _ := le_iSup (fun l : erratumIndexZ ↦
            ∑' k : erratumIndexZ, ENNReal.ofReal (1 * ‖swap01OpMatrix k l‖)) (intPt 0)
  rw [hrow, hcol, max_self]

/-- **Counterexample to Lemma 3.9**: for `ν = polyWeight 1` (admissible and
satisfying the weak growth condition with `δ = 1`, `C = 1`) on `erratumIndexZ ⊆ ℝ¹` and `H = ℂ`,
the finitely supported self-adjoint matrix `A = E_{0,1} + E_{1,0}` satisfies `‖A‖_{S_ν^1} = 2`,
while along the approximating sequence `ν_n = hν.approx n` we have `‖A‖_{S_{ν_n}^1} → ‖A‖_{S^1} = 1`
(so `¬ Tendsto (fun n ↦ ‖toApproxSchur hν n A‖) atTop (𝓝 ‖A‖)`). -/
theorem erratum_lem39_approx_norm_not_tendsto :
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := WeightSpace.polyWeight 1
    let hν : WeightSpace.IsAdmissibleWeight ν :=
      WeightSpace.isAdmissibleWeight_polyWeight zero_le_one
    let _ : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
    let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
    let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
    ∃ A : SchurMatrix ν 1 erratumIndexZ ℂ,
      IsSelfAdjoint A ∧ ‖A‖ = 2 ∧
      Tendsto (fun n ↦ ‖SchurMatrix.toApproxSchur hν n A‖) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ ‖SchurMatrix.toApproxSchur hν n A‖) atTop (𝓝 ‖A‖) := by
  intro ν hν _ _ _
  let A : SchurMatrix ν 1 erratumIndexZ ℂ :=
    SchurMatrix.ofMatrix swap01OpMatrix (by rw [swap01_schurENorm_poly]; exact ENNReal.ofNat_lt_top)
  have hA_sa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff]
    refine SchurMatrix.ext fun k l ↦ ?_
    rw [SchurMatrix.star_apply]
    change (swap01OpMatrix l k).adjoint = swap01OpMatrix k l
    by_cases h : (k = intPt 0 ∧ l = intPt 1) ∨ (k = intPt 1 ∧ l = intPt 0)
    · have h' : (l = intPt 0 ∧ k = intPt 1) ∨ (l = intPt 1 ∧ k = intPt 0) := by tauto
      simp [swap01OpMatrix, h, h', scalarCLM_adjoint]
    · have h' : ¬ ((l = intPt 0 ∧ k = intPt 1) ∨ (l = intPt 1 ∧ k = intPt 0)) := by tauto
      simp [swap01OpMatrix, h, h']
  have hA_norm : ‖A‖ = 2 := by
    rw [SchurMatrix.norm_def]
    change (schurENorm ν 1 erratumIndexZ swap01OpMatrix).toReal = 2
    rw [swap01_schurENorm_poly]; norm_num
  have hU_norm : ‖SchurMatrix.toUnweightedSchur hν.one_le A‖ = 1 := by
    rw [SchurMatrix.norm_def]
    have hmat : (SchurMatrix.toUnweightedSchur hν.one_le A).toMatrix = swap01OpMatrix := by
      funext k l; rw [SchurMatrix.toMatrix_apply, SchurMatrix.toUnweightedSchur_apply]; rfl
    rw [hmat, swap01_schurENorm_unweighted]; norm_num
  have hlim : Tendsto (fun n ↦ ‖SchurMatrix.toApproxSchur hν n A‖) atTop (𝓝 1) := by
    simpa only [hU_norm] using SchurMatrix.tendsto_norm_approx_schur_unweighted hν A
  refine ⟨A, hA_sa, hA_norm, hlim, fun h2 ↦ ?_⟩
  rw [hA_norm] at h2
  exact absurd (tendsto_nhds_unique hlim h2) (by norm_num)

end Erratum2

end Papers.arxiv_2407_16416
