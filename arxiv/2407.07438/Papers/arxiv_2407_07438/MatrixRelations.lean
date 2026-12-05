module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.MultiMeansDefs
public import PaperLib.Analysis.Matrix.WeakLogMajorization

import PaperLib.Analysis.Matrix.CongruenceEigenvalues
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.UnitaryPolar
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GeometricMean
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Realify
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Spectral Relations, Remark (2) / Erratum 3, Log-Det Concavity, and Bures–Wasserstein

Finite-dimensional matrix specializations for `arXiv:2407.07438v1` on `Matrix (Fin m) (Fin m) ℂ`:
strict positivity (`IsStrictlyPositive ↔ PosDef`), `entrywiseEigenvalueLE`/`entrywiseEigenvalueEq`,
chain `\eqref{E:relations}` and Remark `(1)`, Remark `(2)` + **Erratum 3** commuting `PosDef`
counterexamples, complex `log det` Jensen `\eqref{E:log-det}`, and Bures–Wasserstein optimality of
`wassersteinMean t A B`.

## Main declarations

* `isStrictlyPositive_iff_posDef_complex`, `entrywiseEigenvalueLE` (`_def`, `_iff`, `refl`,
  `trans`), `not_antisymm_entrywiseEigenvalueLE`, `entrywiseEigenvalueEq` (`_def`, `_iff`,
  `_iff_le_and_le`, `refl`, `symm`, `trans`).
* `entrywiseEigenvalueLE_of_le`, `entrywiseEigenvalueLE_of_nearOrder`,
  `isWeaklyLogMajorizedBy_of_entrywiseEigenvalueLE`,
  `entrywiseEigenvalueEq_of_isWeaklyLogMajorizedBy_antisymm`,
  `entrywiseEigenvalueEq_iff_unitarilySimilar`.
* `le_of_le_one_of_one_le`, `relations_tfae_of_le_one_of_one_le`, `le_of_nearOrder_of_commute`,
  `nearOrder_iff_le_of_commute`, `exists_commute_entrywiseEigenvalueLE_not_nearOrder`,
  `not_nearOrder_of_entrywiseEigenvalueLE_of_commute`,
  `exists_commute_isWeaklyLogMajorizedBy_not_entrywiseEigenvalueLE`,
  `not_entrywiseEigenvalueLE_of_isWeaklyLogMajorizedBy_of_commute`.
* `sum_smul_log_det_re_le`, `sum_smul_log_det_re_eq_iff`, `all_eq_of_sum_smul_log_det_re_eq`,
  `buresWassersteinDistSq`, `buresWassersteinDistSq_def`,
  `buresWassersteinDistSq_wassersteinMean_le`, `buresWassersteinDistSq_wassersteinMean_eq_iff`,
  `opFidelity_unitary_similar`, `trace_opFidelity_comm`, `exists_opFidelity_ne_comm`.

## Source correspondence (`main.tex`)

* Fidelity trace symmetry and non-commutativity (`main.tex:382`): `opFidelity_unitary_similar`,
  `trace_opFidelity_comm`, `exists_opFidelity_ne_comm`.
* Entrywise eigenvalue order `\eqref{E:entrywise-eigenvalue}` (`main.tex:406-412`):
  `entrywiseEigenvalueLE`, `not_antisymm_entrywiseEigenvalueLE`, `entrywiseEigenvalueEq`.
* Relation chain `\eqref{E:relations}` (`main.tex:413-417`): `entrywiseEigenvalueLE_of_le`,
  `entrywiseEigenvalueLE_of_nearOrder`, `isWeaklyLogMajorizedBy_of_entrywiseEigenvalueLE`,
  `entrywiseEigenvalueEq_of_isWeaklyLogMajorizedBy_antisymm`.
* Remark `(1)` (`main.tex:419-428`): `entrywiseEigenvalueEq_iff_unitarilySimilar`.
* Remark `(2)` (`main.tex:429-436`): `le_of_le_one_of_one_le`, `relations_tfae_of_le_one_of_one_le`,
  `le_of_nearOrder_of_commute`, `nearOrder_iff_le_of_commute`, plus Erratum 3 refutations.
* Complex `log det` strict concavity for `\eqref{E:log-det}` (`main.tex:652-659`):
  `sum_smul_log_det_re_le`, `sum_smul_log_det_re_eq_iff`, `all_eq_of_sum_smul_log_det_re_eq`.
* Bures–Wasserstein barycenter (`main.tex:198-202`): `buresWassersteinDistSq`,
  `buresWassersteinDistSq_wassersteinMean_le`, `buresWassersteinDistSq_wassersteinMean_eq_iff`.

## Formalization Notes

* **Erratum 3** (Section 3 Remark `(2)(b)`, `main.tex:429-436`): for commuting
  `A, B ∈ \mathbb{P}_m`, `A \preceq B \iff A \leq B` holds (`nearOrder_iff_le_of_commute`), whereas
  neither `A \leq_\lambda B \implies A \preceq B`
  (`not_nearOrder_of_entrywiseEigenvalueLE_of_commute`, witnessed at `diag(2, 1), diag(1, 3)`) nor
  `A \prec_{w\log} B \implies A \leq_\lambda B`
  (`not_entrywiseEigenvalueLE_of_isWeaklyLogMajorizedBy_of_commute`, witnessed at
  `diag(2, 2), diag(4, 1)`) holds in general.
-/

public section

namespace Papers.arxiv_2407_07438

open Finset Matrix Ring Set
open scoped BigOperators ComplexOrder CStarAlgebra InnerProductSpace
open scoped Matrix.Norms.L2Operator MatrixOrder

section StrictPositivityBridge

/-- On complex `m × m` matrices, `IsStrictlyPositive` agrees with `Matrix.PosDef`. -/
theorem isStrictlyPositive_iff_posDef_complex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    IsStrictlyPositive A ↔ A.PosDef :=
  Matrix.isStrictlyPositive_iff_posDef

end StrictPositivityBridge

section EntrywiseEigenvalues

private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

private lemma eigenvalues₀_diagonal_fin_two {a b r₀ r₁ : ℝ} (hord : r₁ ≤ r₀)
    (hset : (a = r₀ ∧ b = r₁) ∨ (a = r₁ ∧ b = r₀))
    (hM : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian) :
    ∀ i : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ i = if i.1 = 0 then r₀ else r₁ := by
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then r₀ else r₁
  have hanti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]; have := i.isLt; have := j.isLt
    split_ifs <;> first | exact le_rfl | exact hord | omega
  have hMchar : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).charpoly =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact mul_comm _ _]
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
  have hμchar : (∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : ℂ))) =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
    calc (∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : ℂ)))
        = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (μ (e j) : ℂ)) :=
          (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
      _ = (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
          rw [Fin.prod_univ_two]; simp [μ, e]
  have hroots : ((Matrix.diagonal ![(a : ℂ), (b : ℂ)]).charpoly.roots.map RCLike.re) =
      Multiset.map μ Finset.univ.val := by
    rw [hMchar.trans hμchar.symm, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn μ := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  exact fun i ↦ congrFun (List.ofFn_injective hsort) i

private lemma posDef_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosDef := by
  refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp [RCLike.pos_iff, ha, hb]

/-- Entrywise decreasing eigenvalue order `A ≤_λ B` on Hermitian `m × m` complex matrices. -/
def entrywiseEigenvalueLE {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), ∀ i, hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i

/-- Definitional unfolding of `entrywiseEigenvalueLE`. -/
theorem entrywiseEigenvalueLE_def {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrywiseEigenvalueLE A B ↔
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), ∀ i, hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i :=
  Iff.rfl

/-- Characterization of `entrywiseEigenvalueLE`. -/
@[grind =]
theorem entrywiseEigenvalueLE_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrywiseEigenvalueLE A B ↔
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), ∀ i, hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i :=
  Iff.rfl

/-- Reflexivity of `entrywiseEigenvalueLE` on Hermitian matrices. -/
theorem entrywiseEigenvalueLE_refl {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    entrywiseEigenvalueLE A A := ⟨hA, hA, fun _ ↦ le_rfl⟩

/-- Transitivity of `entrywiseEigenvalueLE`. -/
@[trans]
theorem entrywiseEigenvalueLE_trans {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℂ}
    (hAB : entrywiseEigenvalueLE A B) (hBC : entrywiseEigenvalueLE B C) :
    entrywiseEigenvalueLE A C := by
  rcases hAB with ⟨hA, _, hab⟩; rcases hBC with ⟨_, hC, hbc⟩
  exact ⟨hA, hC, fun i ↦ (hab i).trans (hbc i)⟩

/-- `entrywiseEigenvalueLE` fails to be antisymmetric even on positive definite `2 × 2` matrices,
witnessed by `diag(1, 2)` and `diag(2, 1)`. -/
theorem not_antisymm_entrywiseEigenvalueLE :
    ¬ ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosDef → B.PosDef → entrywiseEigenvalueLE A B → entrywiseEigenvalueLE B A → A = B := by
  intro hall
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (1 : ℂ)]
  have hA : A.PosDef := posDef_diagonal_fin_two zero_lt_one zero_lt_two
  have hB : B.PosDef := posDef_diagonal_fin_two zero_lt_two zero_lt_one
  have heigA := eigenvalues₀_diagonal_fin_two (a := 1) (b := 2) (r₀ := 2) (r₁ := 1)
    (by norm_num) (Or.inr ⟨rfl, rfl⟩) hA.isHermitian
  have heigB := eigenvalues₀_diagonal_fin_two (a := 2) (b := 1) (r₀ := 2) (r₁ := 1)
    (by norm_num) (Or.inl ⟨rfl, rfl⟩) hB.isHermitian
  have heq := hall A B hA hB ⟨hA.isHermitian, hB.isHermitian, fun i ↦ by rw [heigA i, heigB i]⟩
    ⟨hB.isHermitian, hA.isHermitian, fun i ↦ by rw [heigA i, heigB i]⟩
  simpa [A, B] using congr_arg Complex.re (congrFun (congrFun heq 0) 0)

/-- Entrywise eigenvalue equality `A =_\lambda B` on Hermitian `m × m` complex matrices. -/
def entrywiseEigenvalueEq {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), hA.eigenvalues₀ = hB.eigenvalues₀

/-- Definitional unfolding of `entrywiseEigenvalueEq`. -/
theorem entrywiseEigenvalueEq_def {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrywiseEigenvalueEq A B ↔
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), hA.eigenvalues₀ = hB.eigenvalues₀ := Iff.rfl

/-- Characterization of `entrywiseEigenvalueEq`. -/
@[grind =]
theorem entrywiseEigenvalueEq_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrywiseEigenvalueEq A B ↔
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian), hA.eigenvalues₀ = hB.eigenvalues₀ := Iff.rfl

/-- Mutual entrywise eigenvalue order is equivalent to `entrywiseEigenvalueEq`. -/
theorem entrywiseEigenvalueEq_iff_le_and_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrywiseEigenvalueEq A B ↔ entrywiseEigenvalueLE A B ∧ entrywiseEigenvalueLE B A :=
  ⟨fun ⟨hA, hB, heq⟩ ↦ ⟨⟨hA, hB, fun i ↦ (congrFun heq i).le⟩,
      ⟨hB, hA, fun i ↦ (congrFun heq i).ge⟩⟩,
    fun ⟨⟨hA, hB, hAB⟩, ⟨_, _, hBA⟩⟩ ↦ ⟨hA, hB, funext fun i ↦ le_antisymm (hAB i) (hBA i)⟩⟩

/-- Reflexivity of `entrywiseEigenvalueEq` on Hermitian matrices. -/
theorem entrywiseEigenvalueEq_refl {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    entrywiseEigenvalueEq A A := ⟨hA, hA, rfl⟩

/-- Symmetry of `entrywiseEigenvalueEq`. -/
@[symm]
theorem entrywiseEigenvalueEq_symm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (h : entrywiseEigenvalueEq A B) : entrywiseEigenvalueEq B A :=
  let ⟨hA, hB, heq⟩ := h; ⟨hB, hA, heq.symm⟩

/-- Transitivity of `entrywiseEigenvalueEq`. -/
@[trans]
theorem entrywiseEigenvalueEq_trans {m : ℕ} {A B C : Matrix (Fin m) (Fin m) ℂ}
    (hAB : entrywiseEigenvalueEq A B) (hBC : entrywiseEigenvalueEq B C) :
    entrywiseEigenvalueEq A C :=
  let ⟨hA, _, hab⟩ := hAB; let ⟨_, hC, hbc⟩ := hBC; ⟨hA, hC, hab.trans hbc⟩

end EntrywiseEigenvalues

section RelationsChain

/-- Loewner order `A ≤ B` implies `entrywiseEigenvalueLE A B` for positive definite matrices. -/
theorem entrywiseEigenvalueLE_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    entrywiseEigenvalueLE A B := by
  refine ⟨hA.isHermitian, hB.isHermitian, fun i ↦ ?_⟩
  have hmono := Matrix.eigenvalues₀Ext_mono hA.isHermitian hB.isHermitian hAB i.1
  rwa [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian i.isLt,
    Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hB.isHermitian i.isLt] at hmono

private lemma one_le_sq_singularValue_last_of_one_le {m : ℕ} [NeZero m]
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian) (h1S : 1 ≤ S) :
    1 ≤ ((toEuclideanLin S).singularValues (Fintype.card (Fin m) - 1)) ^ 2 := by
  let T := toEuclideanLin Sᴴ
  have hTsym := T.isSymmetric_adjoint_comp_self
  let k : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let y : EuclideanSpace ℂ (Fin m) := hTsym.eigenvectorBasis finrank_euclideanSpace k
  have hy1 : ‖y‖ = 1 := (hTsym.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k
  have hTy_sq : ‖T y‖ ^ 2 =
      ((toEuclideanLin S).singularValues (Fintype.card (Fin m) - 1)) ^ 2 := by
    have hnorm : ‖T y‖ ^ 2 = RCLike.re ⟪(T.adjoint ∘ₗ T) y, y⟫_ℂ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hnorm, hTsym.apply_eigenvectorBasis finrank_euclideanSpace k, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hy1, ← T.sq_singularValues_fin finrank_euclideanSpace k,
      show T = (toEuclideanLin S).adjoint from toEuclideanLin_conjTranspose_eq_adjoint S,
      LinearMap.singularValues_adjoint]
    simp only [RCLike.ofReal_one, one_pow, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]; rfl
  have hnn : 0 ≤ RCLike.re ⟪(S - 1).toEuclideanLin y, y⟫_ℂ :=
    (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp h1S)).re_inner_nonneg_left y
  rw [map_sub, LinearMap.sub_apply, show (1 : Matrix (Fin m) (Fin m) ℂ).toEuclideanLin y = y by
      simp [toEuclideanLin, toLpLin_one],
    inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K, hy1, RCLike.ofReal_one, one_pow,
    RCLike.one_re, sub_nonneg] at hnn
  have hcs : RCLike.re ⟪S.toEuclideanLin y, y⟫_ℂ ≤ ‖T y‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by
      simp only [T, hS.eq, hy1, mul_one]))
  rw [← hTy_sq]; exact one_le_pow₀ (hnn.trans hcs)

/-- Near-order `nearOrder A B` implies `entrywiseEigenvalueLE A B` for positive definite `A, B`. -/
theorem entrywiseEigenvalueLE_of_nearOrder {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : nearOrder A B) :
    entrywiseEigenvalueLE A B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨hA.isHermitian, hB.isHermitian, fun i ↦ Fin.elim0 (Fin.cast (Fintype.card_fin 0) i)⟩
  have _ : NeZero m := ⟨hm.ne'⟩
  let S : Matrix (Fin m) (Fin m) ℂ := CStarAlgebra.geomMean A⁻¹ʳ B
  have hS_pd : S.PosDef := isStrictlyPositive_iff_posDef_complex.mp
    (CStarAlgebra.geomMean_isStrictlyPositive hA.isStrictlyPositive.ringInverse
      hB.isStrictlyPositive)
  have hSAS : S * A * Sᴴ = B := by
    rw [hS_pd.isHermitian.eq]
    simpa only [CStarAlgebra.thompsonReflect_def,
      Ring.inverse_inverse hA.isStrictlyPositive.isUnit] using
      CStarAlgebra.thompsonReflect_geomMean hA.isStrictlyPositive.ringInverse hB.isStrictlyPositive
  have hC_herm : (S * A * Sᴴ).IsHermitian := hSAS ▸ hB.isHermitian
  have hsv := one_le_sq_singularValue_last_of_one_le hS_pd.isHermitian ((nearOrder_iff A B).mp hAB)
  refine ⟨hA.isHermitian, hB.isHermitian, fun i ↦ ?_⟩
  obtain ⟨θ, hθ_lo, _, _, hθ_eq⟩ := hA.isHermitian.exists_ostrowski_eigenvalues₀
    ((Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit) hC_herm i
  rw [← congrFun (eigenvalues₀_congr hSAS hC_herm hB.isHermitian) i, hθ_eq]
  exact le_mul_of_one_le_left (hA.posSemidef.eigenvalues₀_nonneg i) (hsv.trans hθ_lo)

/-- `entrywiseEigenvalueLE A B` implies `Matrix.IsWeaklyLogMajorizedBy A B` for PSD matrices. -/
theorem isWeaklyLogMajorizedBy_of_entrywiseEigenvalueLE {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : entrywiseEigenvalueLE A B) :
    Matrix.IsWeaklyLogMajorizedBy A B := by
  rcases hAB with ⟨_, _, hle⟩
  refine Matrix.isWeaklyLogMajorizedBy_iff.mpr ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg, fun k ↦
      Finset.prod_le_prod₀ (fun j _ ↦ hA.eigenvalues₀_nonneg j) (fun j _ ↦ hle j)⟩⟩

/-- Antisymmetry of `Matrix.IsWeaklyLogMajorizedBy` up to `entrywiseEigenvalueEq`. -/
theorem entrywiseEigenvalueEq_of_isWeaklyLogMajorizedBy_antisymm {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ}
    (hAB : Matrix.IsWeaklyLogMajorizedBy A B) (hBA : Matrix.IsWeaklyLogMajorizedBy B A) :
    entrywiseEigenvalueEq A B := by
  have hA := hAB.posSemidef_left; have hB := hAB.posSemidef_right
  let a := hA.isHermitian.eigenvalues₀; let b := hB.isHermitian.eigenvalues₀
  have hprod_eq (k : ℕ) : (∏ j : Fin (Fintype.card (Fin m)) with j.val < k, a j) =
      ∏ j : Fin (Fintype.card (Fin m)) with j.val < k, b j :=
    le_antisymm (hAB.prod_eigenvalues₀_le k) (hBA.prod_eigenvalues₀_le k)
  refine ⟨hA.isHermitian, hB.isHermitian, funext fun i ↦ ?_⟩
  have hstep (v : Fin (Fintype.card (Fin m)) → ℝ) :
      (∏ j : Fin (Fintype.card (Fin m)) with j.val < i.val + 1, v j) =
        (∏ j : Fin (Fintype.card (Fin m)) with j.val < i.val, v j) * v i := by
    have hset : Finset.filter (fun j : Fin (Fintype.card (Fin m)) ↦ j.val < i.val + 1)
          Finset.univ = insert i
        (Finset.filter (fun j : Fin (Fintype.card (Fin m)) ↦ j.val < i.val) Finset.univ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.prod_insert (by simp), mul_comm]
  have hpk := hprod_eq i.val; have hpk1 := hprod_eq (i.val + 1)
  rw [hstep a, hstep b] at hpk1
  by_cases hp0 : (∏ j : Fin (Fintype.card (Fin m)) with j.val < i.val, a j) = 0
  · obtain ⟨ja, hja, hja0⟩ := Finset.prod_eq_zero_iff.mp hp0
    obtain ⟨jb, hjb, hjb0⟩ := Finset.prod_eq_zero_iff.mp (hpk ▸ hp0)
    have ha0 := le_antisymm ((hA.isHermitian.eigenvalues₀_antitone
      (Fin.le_def.mpr (Finset.mem_filter.mp hja).2.le)).trans_eq hja0) (hA.eigenvalues₀_nonneg i)
    have hb0 := le_antisymm ((hB.isHermitian.eigenvalues₀_antitone
      (Fin.le_def.mpr (Finset.mem_filter.mp hjb).2.le)).trans_eq hjb0) (hB.eigenvalues₀_nonneg i)
    exact ha0.trans hb0.symm
  · exact mul_left_cancel₀ hp0 (by rw [← hpk] at hpk1; exact hpk1)

end RelationsChain

section UnitarySimilarity

/-- Hermitian `A, B` satisfy `entrywiseEigenvalueEq A B` iff they are unitarily similar. -/
theorem entrywiseEigenvalueEq_iff_unitarilySimilar {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    entrywiseEigenvalueEq A B ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ, B = U * A * Uᴴ := by
  constructor
  · rintro ⟨_, _, heq⟩
    have heig : hA.eigenvalues = hB.eigenvalues := by
      ext i; simp only [Matrix.IsHermitian.eigenvalues]; exact congrFun heq _
    let UA : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
    let UB : Matrix (Fin m) (Fin m) ℂ := hB.eigenvectorUnitary
    have hUA_spec : A = UA * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * UAᴴ := by
      have h0 := hA.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
    have hUB_spec : B = UB * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * UBᴴ := by
      have h0 := hB.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
    have hUA_mul : UAᴴ * UA = 1 := by
      simpa [UA, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    refine ⟨UB * UAᴴ, mul_mem hB.eigenvectorUnitary.2 (Unitary.star_mem hA.eigenvectorUnitary.2),
      ?_⟩
    calc B = UB * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * UBᴴ := by rw [hUB_spec, heig]
      _ = (UB * (UAᴴ * UA)) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            ((UAᴴ * UA) * UBᴴ) := by rw [hUA_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (UB * UAᴴ) * A * (UB * UAᴴ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hUA_spec, Matrix.mul_assoc]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨hA, hB, funext fun i ↦ ?_⟩
    have hcon := Matrix.eigenvalues₀Ext_unitary_conj A hU i.1
    rwa [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hB i.isLt,
      Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hA i.isLt, eq_comm] at hcon

end UnitarySimilarity

section RemarkTwoAndErratumThree

/-- If `A ≤ 1` and `1 ≤ B`, then `A ≤ B`. -/
theorem le_of_le_one_of_one_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA1 : A ≤ 1) (h1B : 1 ≤ B) : A ≤ B := hA1.trans h1B

/-- When positive definite `A, B` satisfy `A ≤ 1 ≤ B`, the relations `A ≤ B`, `nearOrder A B`,
`entrywiseEigenvalueLE A B`, and `Matrix.IsWeaklyLogMajorizedBy A B` are pairwise equivalent. -/
theorem relations_tfae_of_le_one_of_one_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hA1 : A ≤ 1) (h1B : 1 ≤ B) :
    List.TFAE [A ≤ B, nearOrder A B, entrywiseEigenvalueLE A B,
      Matrix.IsWeaklyLogMajorizedBy A B] := by
  tfae_have 1 → 2 := fun h ↦ nearOrder_of_le hA.isStrictlyPositive h
  tfae_have 2 → 3 := fun h ↦ entrywiseEigenvalueLE_of_nearOrder hA hB h
  tfae_have 3 → 4 := fun h ↦ isWeaklyLogMajorizedBy_of_entrywiseEigenvalueLE
    hA.posSemidef hB.posSemidef h
  tfae_have 4 → 1 := fun _ ↦ le_of_le_one_of_one_le hA1 h1B
  tfae_finish

private lemma commute_sqrt_of_commute {m : ℕ} {u v : Matrix (Fin m) (Fin m) ℂ}
    (hu : IsSelfAdjoint u) (hu0 : 0 ≤ u) (huv : Commute u v) :
    Commute (CFC.sqrt u) v := by
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hu0]
  exact cfc_mul_eq_mul_cfc_of_intertwine hu hu huv (fun r : ℝ ↦ r ^ (1 / 2 : ℝ))

/-- Near-order reversal under commutativity: for commuting positive definite matrices `A, B`,
`nearOrder A B` implies `A ≤ B`. -/
theorem le_of_nearOrder_of_commute {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : A * B = B * A) (hAB : nearOrder A B) :
    A ≤ B := by
  have hA_sp := hA.isStrictlyPositive; have hB_sp := hB.isStrictlyPositive
  let C : Matrix (Fin m) (Fin m) ℂ := CStarAlgebra.geomMean A⁻¹ʳ B
  have hC_sp : IsStrictlyPositive C :=
    CStarAlgebra.geomMean_isStrictlyPositive hA_sp.ringInverse hB_sp
  have h1CC : (1 : Matrix (Fin m) (Fin m) ℂ) ≤ C * C := by
    let y : Matrix (Fin m) (Fin m) ℂ := C - 1
    have hy0 : 0 ≤ y := sub_nonneg.mpr ((nearOrder_iff A B).mp hAB)
    have hy_sa : IsSelfAdjoint y := hC_sp.isSelfAdjoint.sub (isSelfAdjoint_iff.mpr (star_one _))
    have hCC_eq : C * C = 1 + (y + y + star y * y) := by
      rw [show C = 1 + y by simp [y], add_mul, mul_add, mul_add]
      simp only [one_mul, mul_one, hy_sa.star_eq, add_assoc]
    exact hCC_eq ▸ le_add_of_nonneg_right (add_nonneg (add_nonneg hy0 hy0) (star_mul_self_nonneg y))
  have hA_Ainv := (commute_ringInverse hA_sp.isUnit rfl).symm
  have hA_sqrtA := (commute_sqrt_of_commute hA_sp.isSelfAdjoint hA_sp.nonneg rfl).symm
  have hA_conj : Commute A (CFC.conjSqrt A B) := by
    rw [CFC.conjSqrt_apply]; exact (hA_sqrtA.mul_right hcomm).mul_right hA_sqrtA
  have hmid_sp := (CFC.isStrictlyPositive_conjSqrt_iff A B hA_sp).mpr hB_sp
  have hA_C : Commute A C := by
    have h1 := (commute_sqrt_of_commute hA_sp.ringInverse.isSelfAdjoint
      hA_sp.ringInverse.nonneg hA_Ainv.symm).symm
    have h2 := (commute_sqrt_of_commute hmid_sp.isSelfAdjoint hmid_sp.nonneg hA_conj.symm).symm
    dsimp only [C]; rw [CStarAlgebra.geomMean_def, CFC.conjSqrt_apply,
      Ring.inverse_inverse hA_sp.isUnit]
    exact (h1.mul_right h2).mul_right h1
  have hsqrtA_C := commute_sqrt_of_commute hA_sp.isSelfAdjoint hA_sp.nonneg hA_C
  have hconj_le := CFC.conjSqrt_le_conjSqrt (c := A) h1CC
  have hrhs : CFC.conjSqrt A (C * C) = B := by
    have hcac : C * A * C = B := by
      simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse hA_sp.isUnit] using
        CStarAlgebra.thompsonReflect_geomMean hA_sp.ringInverse hB_sp
    calc CFC.conjSqrt A (C * C)
        = (CFC.sqrt A * C) * (C * CFC.sqrt A) := by simp only [CFC.conjSqrt_apply, Matrix.mul_assoc]
      _ = (C * CFC.sqrt A) * (CFC.sqrt A * C) := by rw [hsqrtA_C.eq]
      _ = C * (CFC.sqrt A * CFC.sqrt A) * C := by simp only [Matrix.mul_assoc]
      _ = B := by rw [CFC.sqrt_mul_sqrt_self A hA_sp.nonneg, hcac]
  rwa [CFC.conjSqrt_one A hA_sp.nonneg, hrhs] at hconj_le

/-- For commuting positive definite matrices `A, B`, `nearOrder A B ↔ A ≤ B`. -/
theorem nearOrder_iff_le_of_commute {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : A * B = B * A) :
    nearOrder A B ↔ A ≤ B :=
  ⟨le_of_nearOrder_of_commute hA hB hcomm, nearOrder_of_le hA.isStrictlyPositive⟩

private lemma prod_filter_lt_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    {r₀ r₁ : ℝ}
    (heig : ∀ i : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ i = if i.1 = 0 then r₀ else r₁)
    (k : ℕ) :
    (∏ j : Fin (Fintype.card (Fin 2)) with j.val < k, hM.eigenvalues₀ j) =
      if k = 0 then 1 else if k = 1 then r₀ else r₀ * r₁ := by
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
  have hfilt : (∏ j : Fin (Fintype.card (Fin 2)) with j.val < k, hM.eigenvalues₀ j) =
      ∏ i : Fin 2, if (e i).val < k then hM.eigenvalues₀ (e i) else 1 := by
    rw [Finset.prod_filter]; exact (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
  rw [hfilt, Fin.prod_univ_two, heig (e 0), heig (e 1)]
  rcases k with _ | _ | k <;> simp [e]

private lemma diag_fin_two_comm (a b c d : ℂ) :
    Matrix.diagonal ![a, b] * Matrix.diagonal ![c, d] =
      Matrix.diagonal ![c, d] * Matrix.diagonal ![a, b] := by
  simp only [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [mul_comm]

/-- Witness that `A = diag(2, 1)` and `B = diag(1, 3)` are commuting positive definite `2 × 2`
matrices satisfying `entrywiseEigenvalueLE A B` while failing `nearOrder A B`. -/
theorem exists_commute_entrywiseEigenvalueLE_not_nearOrder :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosDef ∧ B.PosDef ∧ A * B = B * A ∧ entrywiseEigenvalueLE A B ∧ ¬ nearOrder A B := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (1 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (3 : ℂ)]
  have hA : A.PosDef := posDef_diagonal_fin_two zero_lt_two zero_lt_one
  have hB : B.PosDef := posDef_diagonal_fin_two zero_lt_one (by norm_num)
  have hcomm : A * B = B * A := diag_fin_two_comm _ _ _ _
  have heigA := eigenvalues₀_diagonal_fin_two (a := 2) (b := 1) (r₀ := 2) (r₁ := 1)
    (by norm_num) (Or.inl ⟨rfl, rfl⟩) hA.isHermitian
  have heigB := eigenvalues₀_diagonal_fin_two (a := 1) (b := 3) (r₀ := 3) (r₁ := 1)
    (by norm_num) (Or.inr ⟨rfl, rfl⟩) hB.isHermitian
  have hle : entrywiseEigenvalueLE A B := ⟨hA.isHermitian, hB.isHermitian, fun i ↦ by
    rw [heigA i, heigB i]; split_ifs <;> norm_num⟩
  have hnot : ¬ nearOrder A B := fun hno ↦ by
    have h0 := (RCLike.nonneg_iff.mp
      ((Matrix.le_iff.mp (le_of_nearOrder_of_commute hA hB hcomm hno)).diag_nonneg (i := 0))).1
    simp [A, B] at h0
  exact ⟨A, B, hA, hB, hcomm, hle, hnot⟩

/-- Commuting positive definite matrices satisfying `entrywiseEigenvalueLE A B` need not satisfy
`nearOrder A B`. -/
theorem not_nearOrder_of_entrywiseEigenvalueLE_of_commute :
    ¬ ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosDef → B.PosDef → A * B = B * A → entrywiseEigenvalueLE A B → nearOrder A B := by
  obtain ⟨A, B, hA, hB, hcomm, hle, hnot⟩ := exists_commute_entrywiseEigenvalueLE_not_nearOrder
  exact fun hall ↦ hnot (hall A B hA hB hcomm hle)

/-- Witness `diag(2, 2), diag(4, 1)` for commuting `PosDef` matrices with
`Matrix.IsWeaklyLogMajorizedBy A B` failing `entrywiseEigenvalueLE A B`. -/
theorem exists_commute_isWeaklyLogMajorizedBy_not_entrywiseEigenvalueLE :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosDef ∧ B.PosDef ∧ A * B = B * A ∧
        Matrix.IsWeaklyLogMajorizedBy A B ∧ ¬ entrywiseEigenvalueLE A B := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (2 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(4 : ℂ), (1 : ℂ)]
  have hA : A.PosDef := posDef_diagonal_fin_two zero_lt_two zero_lt_two
  have hB : B.PosDef := posDef_diagonal_fin_two (by norm_num) zero_lt_one
  have hcomm : A * B = B * A := diag_fin_two_comm _ _ _ _
  have heigA := eigenvalues₀_diagonal_fin_two (a := 2) (b := 2) (r₀ := 2) (r₁ := 2)
    le_rfl (Or.inl ⟨rfl, rfl⟩) hA.isHermitian
  have heigB := eigenvalues₀_diagonal_fin_two (a := 4) (b := 1) (r₀ := 4) (r₁ := 1)
    (by norm_num) (Or.inl ⟨rfl, rfl⟩) hB.isHermitian
  have hwlog : Matrix.IsWeaklyLogMajorizedBy A B := by
    refine Matrix.isWeaklyLogMajorizedBy_iff.mpr
      ⟨hA.posSemidef, hB.posSemidef, TauCeti.isLogMajorizedBy_iff.mpr
        ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
          hA.posSemidef.eigenvalues₀_nonneg, hB.posSemidef.eigenvalues₀_nonneg, fun k ↦ ?_⟩⟩
    rw [prod_filter_lt_fin_two A hA.isHermitian heigA k,
      prod_filter_lt_fin_two B hB.isHermitian heigB k]
    rcases k with _ | _ | k <;> norm_num
  have hnot : ¬ entrywiseEigenvalueLE A B := by
    rintro ⟨_, _, hle⟩; have h1 := hle ⟨1, by simp⟩
    rw [heigA ⟨1, by simp⟩, heigB ⟨1, by simp⟩] at h1; norm_num at h1
  exact ⟨A, B, hA, hB, hcomm, hwlog, hnot⟩

/-- Commuting positive definite matrices satisfying `Matrix.IsWeaklyLogMajorizedBy A B` need not
satisfy `entrywiseEigenvalueLE A B`. -/
theorem not_entrywiseEigenvalueLE_of_isWeaklyLogMajorizedBy_of_commute :
    ¬ ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosDef → B.PosDef → A * B = B * A →
        Matrix.IsWeaklyLogMajorizedBy A B → entrywiseEigenvalueLE A B := by
  obtain ⟨A, B, hA, hB, hcomm, hwlog, hnot⟩ :=
    exists_commute_isWeaklyLogMajorizedBy_not_entrywiseEigenvalueLE
  exact fun hall ↦ hnot (hall A B hA hB hcomm hwlog)

end RemarkTwoAndErratumThree

section ComplexLogDetJensen

private lemma log_det_re_realify {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    Real.log A.det.re = (1 / 2 : ℝ) * Real.log A.realify.det := by
  have hdet : ((RCLike.re A.det : ℝ) : ℂ) = A.det := hA.isHermitian.ofReal_re_det
  have hns : RCLike.normSq A.det = A.det.re ^ 2 := by
    rw [← hdet]; simp [RCLike.normSq_apply, sq]
  rw [Matrix.det_realify, hns, Real.log_pow, Nat.cast_ofNat]; ring

private lemma strictConcaveOn_log_det_posDef_complex_aux {m : ℕ} :
    StrictConcaveOn ℝ {A : Matrix (Fin m) (Fin m) ℂ | A.PosDef}
      (fun A ↦ Real.log A.det.re) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hA hB
  have hAB : (a • A + b • B).PosDef := (hA.smul ha).add (hB.smul hb)
  have hlt := Matrix.strictConcaveOn_log_det_posDef.2
    (Matrix.posDef_realify_iff.mpr hA) (Matrix.posDef_realify_iff.mpr hB)
    (Matrix.realify_injective.ne hne) ha hb hab
  rw [← Matrix.realify_smul a A, ← Matrix.realify_smul b B, ← Matrix.realify_add] at hlt
  simp only [smul_eq_mul] at hlt ⊢
  rw [log_det_re_realify hA, log_det_re_realify hB, log_det_re_realify hAB]; linarith

/-- Jensen inequality for `A ↦ Real.log A.det.re` on complex positive definite matrices. -/
theorem sum_smul_log_det_re_le {n m : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef) :
    ∑ j, ω j * Real.log (a j).det.re ≤ Real.log (∑ j, ω j • a j).det.re := by
  simpa only [smul_eq_mul] using
    strictConcaveOn_log_det_posDef_complex_aux.concaveOn.le_map_sum
      (fun j _ ↦ hω.nonneg j) hω.sum_eq_one (fun j _ ↦ ha j)

/-- Exact equality characterization for the complex log-determinant Jensen inequality. -/
theorem sum_smul_log_det_re_eq_iff {n m : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef) :
    ∑ j, ω j * Real.log (a j).det.re = Real.log (∑ j, ω j • a j).det.re ↔
      ∀ i j, a i = a j := by
  simpa only [smul_eq_mul, Finset.mem_univ, forall_true_left, eq_comm] using
    strictConcaveOn_log_det_posDef_complex_aux.map_sum_eq_iff_of_pos
      (fun j _ ↦ hω.pos j) hω.sum_eq_one (fun j _ ↦ ha j)

/-- Equality in `sum_smul_log_det_re_le` with positive weights implies all `a j` are equal. -/
theorem all_eq_of_sum_smul_log_det_re_eq {n m : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef)
    (heq : ∑ j, ω j * Real.log (a j).det.re = Real.log (∑ j, ω j • a j).det.re) :
    ∀ i j, a i = a j := (sum_smul_log_det_re_eq_iff hω ha).mp heq

end ComplexLogDetJensen

section BuresWasserstein

/-- Squared Bures–Wasserstein distance
`d_W^2(A, B) = Re tr(A + B) - 2 Re tr((A^{1/2} B A^{1/2})^{1/2})` on `Matrix (Fin m) (Fin m) ℂ`. -/
@[expose] noncomputable def buresWassersteinDistSq {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (A + B).trace.re - 2 * (CFC.sqrt (CFC.conjSqrt A B)).trace.re

/-- Definitional unfolding of `buresWassersteinDistSq`. -/
theorem buresWassersteinDistSq_def {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    buresWassersteinDistSq A B =
      (A + B).trace.re - 2 * (CFC.sqrt (CFC.conjSqrt A B)).trace.re := rfl

private lemma mul_conjTranspose_trace_re_nonneg {m : ℕ} (D : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ (D * Dᴴ).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦
    (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose D).diag_nonneg).1

private lemma eq_zero_of_mul_conjTranspose_trace_re_eq_zero {m : ℕ}
    {D : Matrix (Fin m) (Fin m) ℂ} (h0 : (D * Dᴴ).trace.re = 0) : D = 0 := by
  have hpsd : (D * Dᴴ).PosSemidef := posSemidef_self_mul_conjTranspose D
  have him : (D * Dᴴ).trace.im = 0 := by
    have hconj : star (D * Dᴴ).trace = (D * Dᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, hpsd.isHermitian.eq]
    exact Complex.conj_eq_iff_im.mp hconj
  have hDD : D * Dᴴ = 0 := hpsd.trace_eq_zero_iff.mp (Complex.ext h0 him)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [pow_two, ← CStarRing.norm_self_mul_star, star_eq_conjTranspose, hDD, norm_zero]))

private lemma buresWassersteinDistSq_sub_dual_eq_rem {m : ℕ}
    {X Y P : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosDef) (hY : Y.PosDef) (hP : P.PosDef) :
    ∃ rem : ℝ, 0 ≤ rem ∧
      buresWassersteinDistSq X Y -
          ((X + Y).trace.re - (P * X).trace.re - (P⁻¹ * Y).trace.re) = rem ∧
      (rem = 0 → ∀ W, P * W * P = Y → X = W) := by
  let S := CFC.sqrt X; let T := CFC.sqrt Y; let R := CFC.sqrt P
  have hS_eq : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hT_eq : Tᴴ = T := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hR_pd : R.PosDef := isStrictlyPositive_iff_posDef_complex.mp hP.isStrictlyPositive.sqrt
  have hR_eq : Rᴴ = R := hR_pd.isHermitian.eq
  have hRinv_eq : (R⁻¹)ᴴ = R⁻¹ := hR_pd.inv.isHermitian.eq
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hTT : T * T = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  have habs : CFC.sqrt (CFC.conjSqrt X Y) = CFC.abs (T * S) := by
    refine (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq ?_
    have hconj_nn : 0 ≤ CFC.conjSqrt X Y := by
      rw [CFC.conjSqrt_apply]
      simpa only [hS_eq] using (hY.posSemidef.mul_mul_conjTranspose_same S).nonneg
    rw [CFC.sqrt_mul_sqrt_self _ hconj_nn, CFC.conjSqrt_apply]
    change S * Y * S = (T * S)ᴴ * (T * S)
    rw [← hTT]; simp only [Matrix.conjTranspose_mul, hT_eq, hS_eq, Matrix.mul_assoc]
  obtain ⟨V, hV_abs, -⟩ := Matrix.exists_unitary_polar_package (T * S)
  let Vm : Matrix (Fin m) (Fin m) ℂ := V
  have hVV : Vm * Vmᴴ = 1 := by
    simpa only [Vm, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2
  have hVV' : Vmᴴ * Vm = 1 := by
    simpa only [Vm, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
  have hV_conj : Vmᴴ * (T * S) = CFC.sqrt (CFC.conjSqrt X Y) := by
    rw [← hV_abs, ← Matrix.mul_assoc, hVV', Matrix.one_mul, habs]
  let D := R * S - R⁻¹ * T * Vm
  have hDD : D * Dᴴ = (R * S) * (S * R) - (R * S) * (Vmᴴ * T * R⁻¹) -
      (R⁻¹ * T * Vm) * (S * R) + (R⁻¹ * T * Vm) * (Vmᴴ * T * R⁻¹) := by
    have hD_conj : Dᴴ = S * R - Vmᴴ * T * R⁻¹ := by
      simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hR_eq, hS_eq, hT_eq,
        hRinv_eq, Matrix.mul_assoc]
    dsimp only [D]; rw [hD_conj]; noncomm_ring
  have hRS_eq : (R * S) * (S * R) = R * X * R := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S, hSS]
  have hRTV_eq : (R⁻¹ * T * Vm) * (Vmᴴ * T * R⁻¹) = R⁻¹ * Y * R⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vm, hVV, Matrix.one_mul, ← Matrix.mul_assoc T T, hTT]
  have ht1 : ((R * S) * (S * R)).trace = (P * X).trace := by
    rw [hRS_eq, Matrix.trace_mul_comm (R * X) R, ← Matrix.mul_assoc, hRR]
  have ht4 : ((R⁻¹ * T * Vm) * (Vmᴴ * T * R⁻¹)).trace = (P⁻¹ * Y).trace := by
    rw [hRTV_eq, Matrix.trace_mul_comm (R⁻¹ * Y) R⁻¹, ← Matrix.mul_assoc,
      ← Matrix.mul_inv_rev, hRR]
  have ht2 : ((R * S) * (Vmᴴ * T * R⁻¹)).trace = (CFC.sqrt (CFC.conjSqrt X Y)).trace := by
    calc ((R * S) * (Vmᴴ * T * R⁻¹)).trace
        = ((R * (S * Vmᴴ * T)) * R⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (R⁻¹ * (R * (S * Vmᴴ * T))).trace := Matrix.trace_mul_comm _ _
      _ = (CFC.sqrt (CFC.conjSqrt X Y)).trace := by
          rw [← Matrix.mul_assoc R⁻¹, Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul,
            Matrix.mul_assoc S, Matrix.trace_mul_comm S, Matrix.mul_assoc Vmᴴ, hV_conj]
  have ht3 : ((R⁻¹ * T * Vm) * (S * R)).trace.re = (CFC.sqrt (CFC.conjSqrt X Y)).trace.re := by
    have hconj : (R⁻¹ * T * Vm) * (S * R) = ((R * S) * (Vmᴴ * T * R⁻¹))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_eq, hS_eq,
        hT_eq, hRinv_eq, Matrix.mul_assoc]
    rw [hconj, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re, ← ht2]
  have htr : (D * Dᴴ).trace.re =
      (P * X).trace.re + (P⁻¹ * Y).trace.re - 2 * (CFC.sqrt (CFC.conjSqrt X Y)).trace.re := by
    rw [hDD, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2, ht4]
    simp only [Complex.add_re, Complex.sub_re, ht3]; ring
  refine ⟨(D * Dᴴ).trace.re, mul_conjTranspose_trace_re_nonneg D, ?_, fun h0 W hRicc ↦ ?_⟩
  · rw [htr, buresWassersteinDistSq_def]; ring
  · have hDR : (R * S) * (S * R) = (R⁻¹ * T * Vm) * (Vmᴴ * T * R⁻¹) := by
      have hD0 : R * S = R⁻¹ * T * Vm :=
        sub_eq_zero.mp (eq_zero_of_mul_conjTranspose_trace_re_eq_zero h0)
      calc (R * S) * (S * R) = (R * S) * (R * S)ᴴ := by
            simp only [Matrix.conjTranspose_mul, hR_eq, hS_eq]
        _ = (R⁻¹ * T * Vm) * (Vmᴴ * T * R⁻¹) := by
            rw [hD0]; simp only [Matrix.conjTranspose_mul, hT_eq, hRinv_eq, Matrix.mul_assoc]
    have hcancel (Z : Matrix (Fin m) (Fin m) ℂ) : (R⁻¹ * R) * Z * (R * R⁻¹) = Z := by
      rw [Matrix.nonsing_inv_mul R hR_det, Matrix.mul_nonsing_inv R hR_det,
        Matrix.one_mul, Matrix.mul_one]
    have hRWR : R * X * R = R * W * R := by
      calc R * X * R = R⁻¹ * (P * W * P) * R⁻¹ := by rw [← hRS_eq, hDR, hRTV_eq, hRicc]
        _ = (R⁻¹ * R) * (R * W * R) * (R * R⁻¹) := by rw [← hRR]; simp only [Matrix.mul_assoc]
        _ = R * W * R := hcancel _
    calc X = R⁻¹ * (R * X * R) * R⁻¹ := by simpa only [Matrix.mul_assoc] using (hcancel X).symm
      _ = (R⁻¹ * R) * W * (R * R⁻¹) := by rw [hRWR]; simp only [Matrix.mul_assoc]
      _ = W := hcancel W

private lemma buresWasserstein_wassersteinMean_gap {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X.PosDef) :
    ∃ remA remB : ℝ, 0 ≤ remA ∧ 0 ≤ remB ∧
      (1 - t) * buresWassersteinDistSq X A + t * buresWassersteinDistSq X B -
          ((1 - t) * buresWassersteinDistSq (wassersteinMean t A B) A +
            t * buresWassersteinDistSq (wassersteinMean t A B) B) =
        (1 - t) * remA + t * remB ∧
      (remA = 0 → X = wassersteinMean t A B) ∧
      (remB = 0 → X = wassersteinMean t A B) := by
  let W := wassersteinMean t A B
  have hW_sp := wassersteinMean_isStrictlyPositive ht hA.isStrictlyPositive hB.isStrictlyPositive
  have hW : W.PosDef := isStrictlyPositive_iff_posDef_complex.mp hW_sp
  let TA := CStarAlgebra.geomMean W⁻¹ʳ A; let TB := CStarAlgebra.geomMean W⁻¹ʳ B
  have hTA : TA.PosDef := isStrictlyPositive_iff_posDef_complex.mp
    (CStarAlgebra.geomMean_isStrictlyPositive hW_sp.ringInverse hA.isStrictlyPositive)
  have hTB : TB.PosDef := isStrictlyPositive_iff_posDef_complex.mp
    (CStarAlgebra.geomMean_isStrictlyPositive hW_sp.ringInverse hB.isStrictlyPositive)
  have hRicc {Y : Matrix (Fin m) (Fin m) ℂ} (hY : IsStrictlyPositive Y) :
      CStarAlgebra.geomMean W⁻¹ʳ Y * W * CStarAlgebra.geomMean W⁻¹ʳ Y = Y := by
    simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse hW_sp.isUnit] using
      CStarAlgebra.thompsonReflect_geomMean hW_sp.ringInverse hY
  have hRiccA := hRicc hA.isStrictlyPositive; have hRiccB := hRicc hB.isStrictlyPositive
  have hhk : (1 - t) • TA + t • TB = 1 := by
    have h1 :=
      (wassersteinMean_iff_eq ht hA.isStrictlyPositive hB.isStrictlyPositive hW_sp).mpr rfl
    rwa [CStarAlgebra.geomMean_comm hA.isStrictlyPositive hW_sp.ringInverse,
      CStarAlgebra.geomMean_comm hB.isStrictlyPositive hW_sp.ringInverse, eq_comm] at h1
  let L : Matrix (Fin m) (Fin m) ℂ → ℝ := fun Z ↦
    (1 - t) * ((Z + A).trace.re - (TA * Z).trace.re - (TA⁻¹ * A).trace.re) +
      t * ((Z + B).trace.re - (TB * Z).trace.re - (TB⁻¹ * B).trace.re)
  have hL_eq (Z : Matrix (Fin m) (Fin m) ℂ) : L Z =
      (1 - t) * (A.trace.re - (TA⁻¹ * A).trace.re) +
        t * (B.trace.re - (TB⁻¹ * B).trace.re) := by
    have hZ_mat : (1 - t) • (Z - TA * Z) + t • (Z - TB * Z) = 0 := by
      calc (1 - t) • (Z - TA * Z) + t • (Z - TB * Z)
          = ((1 - t) + t) • Z - ((1 - t) • TA + t • TB) * Z := by
            simp only [smul_sub, add_smul, smul_mul_assoc, add_mul]; abel
        _ = 0 := by rw [sub_add_cancel, one_smul, hhk, Matrix.one_mul, sub_self]
    have htr := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.trace.re) hZ_mat
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero,
      Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.zero_re] at htr
    dsimp only [L]; simp only [Matrix.trace_add, Complex.add_re]; linarith
  have hW_id (Y P : Matrix (Fin m) (Fin m) ℂ) (hP : P.PosDef)
      (hP_eq : P = CStarAlgebra.geomMean W⁻¹ʳ Y) (hRicc : P * W * P = Y) :
      (W + Y).trace.re - (P * W).trace.re - (P⁻¹ * Y).trace.re =
        buresWassersteinDistSq W Y := by
    have htr1 : (P * W).trace = (CFC.sqrt (CFC.conjSqrt W Y)).trace := by
      rw [hP_eq, CStarAlgebra.geomMean_def, ← TauCeti.geometricMean_def,
        hW.trace_geometricMean_ringInverse_mul, CFC.conjSqrt_apply]
    have htr2 : (P⁻¹ * Y).trace = (CFC.sqrt (CFC.conjSqrt W Y)).trace := by
      calc (P⁻¹ * Y).trace = (P⁻¹ * (P * W * P)).trace := by rw [hRicc]
        _ = ((P⁻¹ * P) * (W * P)).trace := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt (CFC.conjSqrt W Y)).trace := by
            rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
              Matrix.one_mul, Matrix.trace_mul_comm W P, htr1]
    rw [buresWassersteinDistSq_def, htr1, htr2]; ring
  have hLW : L W = (1 - t) * buresWassersteinDistSq W A + t * buresWassersteinDistSq W B := by
    dsimp only [L]; rw [hW_id A TA hTA rfl hRiccA, hW_id B TB hTB rfl hRiccB]
  obtain ⟨remA, hA_nn, hA_gap, hA_eq⟩ := buresWassersteinDistSq_sub_dual_eq_rem hX hA hTA
  obtain ⟨remB, hB_nn, hB_gap, hB_eq⟩ := buresWassersteinDistSq_sub_dual_eq_rem hX hB hTB
  refine ⟨remA, remB, hA_nn, hB_nn, ?_, fun h0 ↦ hA_eq h0 W hRiccA,
    fun h0 ↦ hB_eq h0 W hRiccB⟩
  rw [← hLW, hL_eq W, ← hL_eq X]; dsimp only [L]; linear_combination (1 - t) * hA_gap + t * hB_gap

/-- Least-squares optimality of the Wasserstein mean: for `t ∈ [0, 1]` and positive definite
`A, B, X`, `W = wassersteinMean t A B` minimizes `(1 - t) * d_W^2(X, A) + t * d_W^2(X, B)`. -/
theorem buresWassersteinDistSq_wassersteinMean_le {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X.PosDef) :
    (1 - t) * buresWassersteinDistSq (wassersteinMean t A B) A +
        t * buresWassersteinDistSq (wassersteinMean t A B) B ≤
      (1 - t) * buresWassersteinDistSq X A + t * buresWassersteinDistSq X B := by
  obtain ⟨remA, remB, hA_nn, hB_nn, hgap, -, -⟩ :=
    buresWasserstein_wassersteinMean_gap ht hA hB hX
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) hA_nn; have h2 := mul_nonneg ht.1 hB_nn; linarith

/-- Uniqueness of the Bures–Wasserstein barycenter: equality holds in
`buresWassersteinDistSq_wassersteinMean_le` if and only if `X = wassersteinMean t A B`. -/
theorem buresWassersteinDistSq_wassersteinMean_eq_iff {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X.PosDef) :
    (1 - t) * buresWassersteinDistSq (wassersteinMean t A B) A +
        t * buresWassersteinDistSq (wassersteinMean t A B) B =
      (1 - t) * buresWassersteinDistSq X A + t * buresWassersteinDistSq X B ↔
      X = wassersteinMean t A B := by
  refine ⟨fun heq ↦ ?_, fun hXW ↦ by rw [hXW]⟩
  obtain ⟨remA, remB, hA_nn, hB_nn, hgap, hA_eq, hB_eq⟩ :=
    buresWasserstein_wassersteinMean_gap ht hA hB hX
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) hA_nn; have h2 := mul_nonneg ht.1 hB_nn
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact hB_eq (by linarith)
  · exact hA_eq ((mul_eq_zero.mp (by linarith : (1 - t) * remA = 0)).resolve_left
      (sub_ne_zero.mpr ht1.ne'))

end BuresWasserstein

section OperatorFidelityMatrix

private lemma opFidelity_eq_abs_sqrt_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.PosSemidef) :
    opFidelity A B = CFC.abs (CFC.sqrt B * CFC.sqrt A) := by
  let S := CFC.sqrt A; let T := CFC.sqrt B
  have hS_eq : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hT_eq : Tᴴ = T := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hconj_nn : 0 ≤ CFC.conjSqrt A B := by
    rw [CFC.conjSqrt_apply]
    simpa only [hS_eq] using (hB.mul_mul_conjTranspose_same S).nonneg
  refine (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq ?_
  rw [opFidelity_def, CFC.sqrt_mul_sqrt_self _ hconj_nn, CFC.conjSqrt_apply]
  change S * B * S = (T * S)ᴴ * (T * S)
  rw [← CFC.sqrt_mul_sqrt_self B hB.nonneg]
  simp only [T, S, Matrix.conjTranspose_mul, hT_eq, hS_eq, Matrix.mul_assoc]

/-- For positive semidefinite complex matrices `A, B`, `opFidelity A B` and `opFidelity B A` are
unitarily similar (`main.tex:382`). -/
theorem opFidelity_unitary_similar {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ, opFidelity B A = U * opFidelity A B * Uᴴ := by
  let S := CFC.sqrt A; let T := CFC.sqrt B
  have hS_eq : Sᴴ = S := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hT_eq : Tᴴ = T := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  obtain ⟨U, -, -, hconj, -⟩ := Matrix.exists_unitary_polar_package (T * S)
  refine ⟨U, U.2, ?_⟩
  rw [opFidelity_eq_abs_sqrt_mul hA, opFidelity_eq_abs_sqrt_mul hB]
  simpa only [Matrix.conjTranspose_mul, hT_eq, hS_eq] using hconj

/-- Trace symmetry of operator fidelity (`main.tex:382`):
`(opFidelity A B).trace = (opFidelity B A).trace` for positive semidefinite matrices `A, B`. -/
theorem trace_opFidelity_comm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (opFidelity A B).trace = (opFidelity B A).trace := by
  obtain ⟨U, hU, hsim⟩ := opFidelity_unitary_similar hA hB
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [hsim, Matrix.trace_mul_comm (U * opFidelity A B) Uᴴ, ← Matrix.mul_assoc, hUU,
    Matrix.one_mul]

/-- In general, operator fidelity is not symmetric: there exist positive definite `2 × 2` complex
matrices `A, B` with `opFidelity A B ≠ opFidelity B A` (`main.tex:382`). -/
theorem exists_opFidelity_ne_comm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.PosDef ∧ B.PosDef ∧ opFidelity A B ≠ opFidelity B A := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1 + C * Cᴴ
  have hS_pd : S.PosDef := Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose C)
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (4 : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℂ := S * S
  have hA_pd : A.PosDef := posDef_diagonal_fin_two zero_lt_one (by norm_num)
  have hB_pd : B.PosDef := isStrictlyPositive_iff_posDef_complex.mp (by
    simpa only [B, Matrix.mul_one, star_eq_conjTranspose, hS_pd.isHermitian.eq] using
      isStrictlyPositive_conj_of_isUnit hS_pd.isUnit
        (isStrictlyPositive_one : IsStrictlyPositive (1 : Matrix (Fin 2) (Fin 2) ℂ)))
  have hsqrtB : CFC.sqrt B = S := by
    simpa only [B, sq] using CFC.sqrt_sq S hS_pd.posSemidef.nonneg
  let A_sqrt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
  have hA_sqrt_pd : A_sqrt.PosDef := posDef_diagonal_fin_two zero_lt_one zero_lt_two
  have hA_sqrt_sq : A_sqrt * A_sqrt = A := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> norm_num
  have hsqrtA : CFC.sqrt A = A_sqrt := by
    simpa only [← hA_sqrt_sq, sq] using CFC.sqrt_sq A_sqrt hA_sqrt_pd.posSemidef.nonneg
  refine ⟨A, B, hA_pd, hB_pd, fun heq ↦ ?_⟩
  have hsq : opFidelity A B * opFidelity A B = opFidelity B A * opFidelity B A := by
    rw [heq]
  have hconj_nn (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosDef) (hY : Y.PosDef) :
      0 ≤ CFC.conjSqrt X Y := by
    have h := (CFC.isStrictlyPositive_conjSqrt_iff X Y hX.isStrictlyPositive).mpr
      hY.isStrictlyPositive
    exact h.nonneg
  rw [opFidelity_def, opFidelity_def, CFC.sqrt_mul_sqrt_self _ (hconj_nn A B hA_pd hB_pd),
    CFC.sqrt_mul_sqrt_self _ (hconj_nn B A hB_pd hA_pd), CFC.conjSqrt_apply, CFC.conjSqrt_apply,
    hsqrtA, hsqrtB] at hsq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hsq
  simp only [B, A, A_sqrt, S, C, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end OperatorFidelityMatrix

end Papers.arxiv_2407_07438
