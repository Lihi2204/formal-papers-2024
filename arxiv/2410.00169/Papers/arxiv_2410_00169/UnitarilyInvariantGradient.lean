module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Daniel Haider, Peter Balazs,
   "(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through
   Differentiable Regularization of the Condition Number", arXiv:2410.00169 (v1),
   https://arxiv.org/abs/2410.00169. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00169.SubdifferentialCalculus

import PaperLib.Analysis.Convex.BoundaryC1
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Appendix B: Subdifferentials and Gradients of Unitarily Invariant Functions

Formalization of Appendix B Theorems B.14 (convex and limiting subdifferential characterization)
and B.15 (extended-real differentiability and Frobenius gradient formula, together with globally
finite real specializations `differentiableAt_comp_singularValuesVec_real_iff_paper`,
`hasFDerivAt_comp_singularValuesVec_real_paper`,
`hasGradientAt_and_gradient_comp_singularValuesVec_real_paper`, and extended-real convex barrier
witnesses `barrierNormSq`) of Nenov, Haider, and Balazs (`arXiv:2410.00169v1`), under standard
Lean axioms.
-/

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

public section
namespace Papers.arxiv_2410_00169
noncomputable section

/-! ### 1. Theorem B.14: Subdifferential of Unitarily Invariant Maps -/

/-- **Appendix B, Theorem B.14 (convex & limiting)**. -/
theorem subdifferential_comp_singularValuesVec_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (X : Matrix m n ℝ) :
    TauCeti.subdifferential (Matrix.frobeniusInnerBilin m n) (f ∘ Matrix.singularValuesVec) X =
      {Y : Matrix m n ℝ | ∃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ)
          (μ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))),
          X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec *
            (V : Matrix n n ℝ)ᵀ ∧
          Y = (U : Matrix m m ℝ) * Matrix.diagRect m n μ * (V : Matrix n n ℝ)ᵀ ∧
          μ ∈ TauCeti.subdifferential (innerₗ _) f X.singularValuesVec} :=
  Matrix.subdifferential_frobeniusInnerBilin_comp_singularValuesVec hf_sym X

/-- **Appendix B, Theorem B.14 (limiting subdifferential)**. -/
theorem limitingSubdiff_comp_singularValuesVec_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f)
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (X : Matrix m n ℝ) :
    VariationalAnalysis.limitingSubdiff (f ∘ Matrix.singularValuesVec) X =
      Matrix.frobeniusDualCLM ''
        {Y : Matrix m n ℝ | ∃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ)
            (μ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))),
            X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec *
              (V : Matrix n n ℝ)ᵀ ∧
            Y = (U : Matrix m m ℝ) * Matrix.diagRect m n μ * (V : Matrix n n ℝ)ᵀ ∧
            μ ∈ TauCeti.subdifferential (innerₗ _) f X.singularValuesVec} := by
  have hF_conv := Matrix.convex_epigraph_comp_singularValuesVec (m := m) (n := n)
    hf_sym hf_conv hf_lsc (Or.inl hf_bot)
  rw [VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hF_conv,
    ← subdifferential_comp_singularValuesVec_eq hf_sym X]
  refine Set.ext fun ξ ↦ ⟨fun hξ ↦ ?_, fun ⟨Y, hY, hEq⟩ ↦ ?_⟩
  · let Eij (i : m) (j : n) : Matrix m n ℝ := Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
    let Y : Matrix m n ℝ := Matrix.of fun i j ↦ ξ (Eij i j)
    have hξ_apply : ∀ W : Matrix m n ℝ, inner ℝ Y W = ξ W := fun W ↦ by
      have hW : W = ∑ i : m, ∑ j : n, W i j • Eij i j := by
        ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eij, Matrix.of_apply]
        rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi.symm]) (by simp),
          Finset.sum_eq_single b (fun _ _ hj ↦ by simp [hj.symm]) (by simp)]; simp
      let ξadd : Matrix m n ℝ →+ ℝ := ⟨⟨ξ, ξ.map_zero⟩, ξ.map_add⟩
      rw [Matrix.frobenius_real_inner_eq_sum_mul]; change ∑ i, ∑ j, Y i j * W i j = ξadd W
      conv_rhs => rw [hW, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Y i j * W i j = ξ (W i j • Eij i j); rw [ξ.map_smul, smul_eq_mul, mul_comm]; rfl
    rw [TauCeti.mem_subdifferential_iff] at hξ
    refine ⟨Y, (TauCeti.mem_subdifferential_iff _).2 ⟨hξ.1, hξ.2.1, fun Z ↦ ?_⟩,
      ContinuousLinearMap.ext fun W ↦ by rw [Matrix.frobeniusDualCLM_apply]; exact hξ_apply W⟩
    have hZ := hξ.2.2 Z; change (f ∘ Matrix.singularValuesVec) X + (ξ (Z - X) : EReal) ≤
      (f ∘ Matrix.singularValuesVec) Z at hZ
    rw [← hξ_apply (Z - X), real_inner_comm] at hZ
    simpa only [Matrix.frobeniusInnerBilin_apply] using hZ
  · subst hEq; rw [TauCeti.mem_subdifferential_iff] at hY
    refine (TauCeti.mem_subdifferential_iff _).2 ⟨hY.1, hY.2.1, fun Z ↦ ?_⟩
    have hZ := hY.2.2 Z; rw [Matrix.frobeniusInnerBilin_apply, real_inner_comm] at hZ
    change (f ∘ Matrix.singularValuesVec) X + ((Matrix.frobeniusDualCLM Y (Z - X) : ℝ) : EReal) ≤
      (f ∘ Matrix.singularValuesVec) Z; rw [Matrix.frobeniusDualCLM_apply]; exact hZ

/-! ### 2. Theorem B.15: Differentiability and Gradient Formula -/

private lemma convex_epigraph_comp_singularValuesVec_of_isConvex {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f) :
    IsConvexERealFun (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → EReal) := by
  rintro ⟨X, r⟩ hr ⟨Y, s⟩ hs a b ha hb hab
  let q := min (Fintype.card m) (Fintype.card n)
  let c : ℝ := a * r + b * s
  have hr' : (X.singularValuesVec, r) ∈
      {p : EuclideanSpace ℝ (Fin q) × ℝ | f p.1 ≤ (p.2 : EReal)} := hr
  have hs' : (Y.singularValuesVec, s) ∈
      {p : EuclideanSpace ℝ (Fin q) × ℝ | f p.1 ≤ (p.2 : EReal)} := hs
  have hx : (a • X.singularValuesVec + b • Y.singularValuesVec).ofLp ∈
      {x : Fin q → ℝ | f (WithLp.toLp 2 x) ≤ (c : EReal)} := by
    have hcomb := hf_conv hr' hs' ha hb hab
    change f (WithLp.toLp 2 (a • X.singularValuesVec + b • Y.singularValuesVec).ofLp) ≤ (c : EReal)
    rw [WithLp.toLp_ofLp]
    exact hcomb
  have hmaj : TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin q ↦ (a • X + b • Y).singularValuesVec i)
      (fun i : Fin q ↦ (a • X.singularValuesVec + b • Y.singularValuesVec).ofLp i) := by
    have hadd := LinearMap.isWeaklyMajorizedBy_singularValues_add
      (a • X).toEuclideanLin (b • Y).toEuclideanLin q
    have hLHS : (fun i : Fin q ↦ ((a • X).toEuclideanLin +
        (b • Y).toEuclideanLin).singularValues i) =
        fun i : Fin q ↦ (a • X + b • Y).singularValuesVec i := by
      ext i; rw [← map_add]; rfl
    have hRHS : (fun i : Fin q ↦
        (a • X).toEuclideanLin.singularValues i + (b • Y).toEuclideanLin.singularValues i) =
        fun i : Fin q ↦ (a • X.singularValuesVec + b • Y.singularValuesVec).ofLp i := by
      ext i; simp [LinearMap.singularValues_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rwa [hLHS, hRHS] at hadd
  have hmem := hmaj.mem (hf_sym.isSymmetricConvex_sublevel hf_conv c) hx
  change f (WithLp.toLp 2 (a • X + b • Y).singularValuesVec.ofLp) ≤ (c : EReal) at hmem
  rw [WithLp.toLp_ofLp] at hmem
  exact hmem

private lemma diagRect_eq_sum_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    Matrix.diagRect m n x = ∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      x k • Matrix.single ((Fintype.equivFin m).symm ⟨k, k.2.trans_le (min_le_left _ _)⟩)
        ((Fintype.equivFin n).symm ⟨k, k.2.trans_le (min_le_right _ _)⟩) (1 : ℝ) := by
  let q := min (Fintype.card m) (Fintype.card n)
  ext i j
  simp only [Matrix.diagRect_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · let k₀ : Fin q := ⟨Fintype.equivFin m i, Nat.lt_min.2 ⟨(Fintype.equivFin m i).2,
      h ▸ (Fintype.equivFin n j).2⟩⟩
    rw [Finset.sum_eq_single k₀]
    · have hn : (Fintype.equivFin n).symm ⟨k₀, k₀.2.trans_le (min_le_right _ _)⟩ = j := by
        apply (Fintype.equivFin n).injective; apply Fin.ext; simpa [k₀] using h
      simp [hn, k₀]
    · intro k _ hk
      have hne : (Fintype.equivFin m).symm ⟨k, k.2.trans_le (min_le_left _ _)⟩ ≠ i := fun h1 ↦ by
        apply hk; apply Fin.ext
        simpa [k₀] using congrArg (fun u : m ↦ ((Fintype.equivFin m u : ℕ))) h1
      simp [hne]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hnot : ¬ ((Fintype.equivFin m).symm ⟨k, k.2.trans_le (min_le_left _ _)⟩ = i ∧
        (Fintype.equivFin n).symm ⟨k, k.2.trans_le (min_le_right _ _)⟩ = j) := by
      rintro ⟨h1, h2⟩
      have h1' := congrArg (fun u : m ↦ ((Fintype.equivFin m u : ℕ))) h1
      have h2' := congrArg (fun v : n ↦ ((Fintype.equivFin n v : ℕ))) h2
      simp only [Equiv.apply_symm_apply, Fin.val_mk] at h1' h2'
      exact h (h1'.symm.trans h2')
    simp [hnot]

private lemma matrix_single_one_mul_apply {R l m n : Type*} [Semiring R] [Fintype m]
    [DecidableEq l] [DecidableEq m] (a : l) (b : m) (A : Matrix m n R) (i : l) (j : n) :
    (Matrix.single a b (1 : R) * A) i j = if i = a then A b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi; rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hi]

private lemma svd_diagRect_unique_of_level_const {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {X : Matrix m n ℝ}
    {μ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))}
    (hconst : ∀ i j, X.singularValuesVec i = X.singularValuesVec j → μ i = μ j)
    (hzero : ∀ i, X.singularValuesVec i = 0 → μ i = 0)
    {U₁ U₂ : Matrix.orthogonalGroup m ℝ} {V₁ V₂ : Matrix.orthogonalGroup n ℝ}
    (h₁ : X = (U₁ : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec * (V₁ : Matrix n n ℝ)ᵀ)
    (h₂ : X = (U₂ : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec * (V₂ : Matrix n n ℝ)ᵀ)
      :
    (U₁ : Matrix m m ℝ) * Matrix.diagRect m n μ * (V₁ : Matrix n n ℝ)ᵀ =
      (U₂ : Matrix m m ℝ) * Matrix.diagRect m n μ * (V₂ : Matrix n n ℝ)ᵀ := by
  classical
  let q := min (Fintype.card m) (Fintype.card n)
  let σ : EuclideanSpace ℝ (Fin q) := X.singularValuesVec
  let S : Finset ℝ := (Finset.univ.filter fun k : Fin q ↦ σ k ≠ 0).image fun k ↦ σ k ^ 2
  let val : ℝ → ℝ := fun t ↦
    if h : ∃ k : Fin q, σ k ^ 2 = t ∧ σ k ≠ 0 then μ h.choose / σ h.choose else 0
  let P : Polynomial ℝ := Lagrange.interpolate S id val
  have hP_eval : ∀ k : Fin q, σ k * P.eval (σ k ^ 2) = μ k := fun k ↦ by
    by_cases hk0 : σ k = 0
    · rw [hk0, zero_mul, hzero k hk0]
    · have hkS : σ k ^ 2 ∈ S := Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hk0⟩, rfl⟩
      change σ k * Polynomial.eval (id (σ k ^ 2)) ((Lagrange.interpolate S id) val) = μ k
      rw [Lagrange.eval_interpolate_at_node val (Set.injOn_id (s := (S : Set ℝ))) hkS]
      have hex : ∃ j : Fin q, σ j ^ 2 = σ k ^ 2 ∧ σ j ≠ 0 := ⟨k, rfl, hk0⟩
      simp only [val, hex, ↓reduceDIte]
      have hjk : σ hex.choose = σ k := (sq_eq_sq₀ (Matrix.singularValuesVec_nonneg X _)
        (Matrix.singularValuesVec_nonneg X _)).1 hex.choose_spec.1
      rw [hjk, hconst hex.choose k hjk, mul_div_cancel₀ _ hk0]
  let eM := Fintype.equivFin m; let eN := Fintype.equivFin n
  let mEmb : Fin q → m := fun k ↦ eM.symm ⟨k, k.2.trans_le (min_le_left _ _)⟩
  let nEmb : Fin q → n := fun k ↦ eN.symm ⟨k, k.2.trans_le (min_le_right _ _)⟩
  have hmInj : Function.Injective mEmb := fun a b hab ↦
    Fin.ext (by simpa [mEmb, eM] using congrArg (fun u ↦ (eM u : ℕ)) hab)
  let d : n → ℝ := fun j ↦ if hj : (eN j : ℕ) < q then σ ⟨eN j, hj⟩ ^ 2 else 0
  have hDσ_sum : Matrix.diagRect m n σ =
      ∑ k : Fin q, σ k • Matrix.single (mEmb k) (nEmb k) (1 : ℝ) :=
    diagRect_eq_sum_single σ
  have hgram : (Matrix.diagRect m n σ)ᵀ * Matrix.diagRect m n σ = Matrix.diagonal d := by
    have hsingle : (Matrix.diagRect m n σ)ᵀ * Matrix.diagRect m n σ =
        ∑ k : Fin q, (σ k ^ 2) • Matrix.single (nEmb k) (nEmb k) (1 : ℝ) := by
      rw [hDσ_sum, Matrix.transpose_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.mul_sum,
        Finset.sum_eq_single k _ (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.transpose_single]
        congr 1; ext a b
        simp [matrix_single_one_mul_apply, Matrix.single_apply, eq_comm, ite_and]
      · intro l _ hlk
        have hmk : mEmb k ≠ mEmb l := fun h ↦ hlk (hmInj h).symm
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_single,
          show Matrix.single (nEmb k) (mEmb k) (1 : ℝ) *
            Matrix.single (mEmb l) (nEmb l) (1 : ℝ) = 0 from by
            ext a b; simp [matrix_single_one_mul_apply, hmk.symm],
          smul_zero, smul_zero]
    rw [hsingle]; ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      Matrix.diagonal_apply, d]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      by_cases ha : (eN a : ℕ) < q
      · rw [Finset.sum_eq_single ⟨eN a, ha⟩]
        · have hn : nEmb ⟨eN a, ha⟩ = a := by simp [nEmb, eN]
          simp [hn, ha]
        · intro k _ hk
          have hne : nEmb k ≠ a := fun h ↦ by
            apply hk; apply Fin.ext; simpa [nEmb, eN] using congrArg (fun v ↦ (eN v : ℕ)) h
          simp [hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · rw [dite_eq_right ha]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : nEmb k ≠ a := fun h ↦ ha <| by
          have hk := congrArg (fun v ↦ (eN v : ℕ)) h
          simp only [nEmb, Equiv.apply_symm_apply, Fin.val_mk] at hk
          exact hk ▸ k.2
        simp [hne]
    · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : nEmb k = a <;> simp [hka, hab]
  have haeval_diag : Polynomial.aeval (Matrix.diagonal d) P =
      Matrix.diagonal (fun j ↦ P.eval (d j)) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add, Matrix.diagonal_add]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Matrix.diagonal_pow, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, ← Matrix.diagonal_smul]
      ext i j; simp [Matrix.diagonal_apply, smul_eq_mul, Polynomial.eval_monomial]
  have hformula : ∀ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ),
      X = (U : Matrix m m ℝ) * Matrix.diagRect m n σ * (V : Matrix n n ℝ)ᵀ →
      X * Polynomial.aeval (Xᵀ * X) P =
        (U : Matrix m m ℝ) * Matrix.diagRect m n μ * (V : Matrix n n ℝ)ᵀ := fun U V hX ↦ by
    have hUt : (U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
    have hVr : (V : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff n ℝ).mp V.2
    have hVt : (V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
    let φ : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ :=
      { toFun := fun M ↦ (V : Matrix n n ℝ) * M * (V : Matrix n n ℝ)ᵀ
        map_one' := by rw [Matrix.mul_one, hVr]
        map_mul' := fun A B ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (V : Matrix n n ℝ)ᵀ (V : Matrix n n ℝ), hVt, Matrix.one_mul]
        map_zero' := by simp
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hVr] }
    have hXtX : Xᵀ * X = φ (Matrix.diagonal d) := by
      conv_lhs => rw [hX]
      rw [show φ (Matrix.diagonal d) =
          (V : Matrix n n ℝ) * Matrix.diagonal d * (V : Matrix n n ℝ)ᵀ from rfl]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix m m ℝ)ᵀ, hUt, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagRect m n σ)ᵀ, hgram]
    have hDμ : Matrix.diagRect m n σ * Matrix.diagonal (fun j ↦ P.eval (d j)) =
        Matrix.diagRect m n μ := by
      ext i j; rw [Matrix.mul_diagonal, Matrix.diagRect_apply, Matrix.diagRect_apply]
      by_cases hij : (eM i : ℕ) = (eN j : ℕ)
      · have hqj : (eN j : ℕ) < q := Nat.lt_min.2 ⟨hij ▸ (eM i).2, (eN j).2⟩
        rw [dite_eq_left hij, dite_eq_left hij]
        simp only [d, hqj, ↓reduceDIte]
        rw [show (⟨(Fintype.equivFin m i : ℕ),
            Nat.lt_min.2 ⟨(Fintype.equivFin m i).2, hij ▸ (Fintype.equivFin n j).2⟩⟩ : Fin q) =
            ⟨eN j, hqj⟩ from Fin.ext hij]
        exact hP_eval ⟨eN j, hqj⟩
      · rw [dite_eq_right hij, dite_eq_right hij, zero_mul]
    rw [hXtX, Polynomial.aeval_algHom_apply, haeval_diag]
    conv_lhs => rw [hX]
    calc ((U : Matrix m m ℝ) * Matrix.diagRect m n σ * (V : Matrix n n ℝ)ᵀ) *
          ((V : Matrix n n ℝ) * Matrix.diagonal (fun j ↦ P.eval (d j)) * (V : Matrix n n ℝ)ᵀ)
        = (U : Matrix m m ℝ) * (Matrix.diagRect m n σ * ((V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ)) *
            Matrix.diagonal (fun j ↦ P.eval (d j))) * (V : Matrix n n ℝ)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m ℝ) * (Matrix.diagRect m n σ * Matrix.diagonal (fun j ↦ P.eval (d j))) *
            (V : Matrix n n ℝ)ᵀ := by rw [hVt, Matrix.mul_one]
      _ = (U : Matrix m m ℝ) * Matrix.diagRect m n μ * (V : Matrix n n ℝ)ᵀ := by rw [hDμ]
  exact (hformula U₁ V₁ h₁).symm.trans (hformula U₂ V₂ h₂)

private lemma hasFDerivAt_toReal_comp_singularValuesVec_aux {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f)
    (hf_bot : ∀ x, f x ≠ ⊥)
    {X : Matrix m n ℝ} (hdiff : DifferentiableAtEReal f X.singularValuesVec)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hX : X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec *
      (V : Matrix n n ℝ)ᵀ) :
    HasFDerivAt (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal)
      (Matrix.frobeniusDualCLM ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ)) X := by
  let F : Matrix m n ℝ → EReal := f ∘ Matrix.singularValuesVec
  let e := Matrix.toEuclideanFrobCLE m n
  let Ftilde : EuclideanSpace ℝ (m × n) → EReal := F ∘ e.symm
  have hF_conv : IsConvexERealFun F :=
    convex_epigraph_comp_singularValuesVec_of_isConvex hf_sym hf_conv
  have hFtilde_conv : Convex ℝ {p : EuclideanSpace ℝ (m × n) × ℝ | Ftilde p.1 ≤ p.2} := by
    rintro ⟨u, r⟩ hr ⟨v, s⟩ hs a b ha hb hab
    have h := hF_conv (x := (e.symm u, r)) (y := (e.symm v, s)) hr hs ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Ftilde, Function.comp_apply, map_add, map_smul] using h
  have hFtilde_bot : ∀ w, Ftilde w ≠ ⊥ := fun w ↦ hf_bot (e.symm w).singularValuesVec
  have hdom_σ : ∀ᶠ y in 𝓝 X.singularValuesVec, f y ≠ ⊥ ∧ f y ≠ ⊤ := hdiff.1
  have hdom_X : ∀ᶠ Z in 𝓝 X, F Z ≠ ⊥ ∧ F Z ≠ ⊤ :=
    Matrix.continuous_singularValuesVec.continuousAt.tendsto.eventually hdom_σ
  have hdom_eX : ∀ᶠ w in 𝓝 (e X), Ftilde w ≠ ⊤ := by
    have ht : Tendsto e.symm (𝓝 (e X)) (𝓝 (e.symm (e X))) := e.symm.continuousAt.tendsto
    rw [e.symm_apply_apply] at ht; exact ht.eventually (hdom_X.mono fun _ h ↦ h.2)
  have heX_int : e X ∈ interior {w | Ftilde w ≠ ⊤} := mem_interior_iff_mem_nhds.2 hdom_eX
  have hmem_sub : ∀ v : EuclideanSpace ℝ (m × n),
      v ∈ TauCeti.subdifferential (innerₗ _) Ftilde (e X) ↔
        e.symm v ∈ TauCeti.subdifferential (Matrix.frobeniusInnerBilin m n) F X := fun v ↦ by
    rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
    refine and_congr (by simp [Ftilde]) (and_congr (by simp [Ftilde]) ⟨fun h Z ↦ ?_, fun h w ↦ ?_⟩)
    · have hinner : inner ℝ (e Z - e X) v = inner ℝ (Z - X) (e.symm v) := by
        rw [← map_sub]; conv_lhs => rw [← e.apply_symm_apply v]
        exact Matrix.inner_toEuclideanFrobCLE (Z - X) (e.symm v)
      have h1 := h (e Z)
      simp only [Ftilde, Function.comp_apply, e.symm_apply_apply, innerₗ_apply_apply] at h1
      rw [hinner] at h1; simpa only [Matrix.frobeniusInnerBilin_apply] using h1
    · have hinner : inner ℝ (w - e X) v = inner ℝ (e.symm w - X) (e.symm v) := by
        have hw : w - e X = e (e.symm w - X) := by simp [map_sub]
        rw [hw]; conv_lhs => rw [← e.apply_symm_apply v]
        exact Matrix.inner_toEuclideanFrobCLE (e.symm w - X) (e.symm v)
      have h1 := h (e.symm w)
      simp only [Matrix.frobeniusInnerBilin_apply] at h1; rw [← hinner] at h1
      simpa only [Ftilde, Function.comp_apply, e.symm_apply_apply, innerₗ_apply_apply] using h1
  let g₀ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) :=
    gradient (fun y ↦ (f y).toReal) X.singularValuesVec
  have hg₀_mem : g₀ ∈ TauCeti.subdifferential (innerₗ _) f X.singularValuesVec :=
    TauCeti.gradient_toReal_mem_subdifferential hf_conv hf_bot hdom_σ.self_of_nhds.2 hdiff.2
  let G : Matrix m n ℝ := (U : Matrix m m ℝ) * Matrix.diagRect m n g₀ * (V : Matrix n n ℝ)ᵀ
  have hG_mem : e G ∈ TauCeti.subdifferential (innerₗ _) Ftilde (e X) := by
    rw [hmem_sub, e.symm_apply_apply]
    exact (Matrix.mem_subdifferential_frobeniusInnerBilin_comp_singularValuesVec_iff
      hf_sym X G).2 ⟨U, V, g₀, hX, rfl, hg₀_mem⟩
  have hsub_singleton : (TauCeti.subdifferential (innerₗ _) Ftilde (e X)).Subsingleton := by
    intro v₁ hv₁ v₂ hv₂
    have huniq : ∀ v ∈ TauCeti.subdifferential (innerₗ _) Ftilde (e X), v = e G := fun v hv ↦ by
      obtain ⟨U', V', μ, hX', hY_eq, hμ⟩ :=
        (Matrix.mem_subdifferential_frobeniusInnerBilin_comp_singularValuesVec_iff
          hf_sym X (e.symm v)).1 ((hmem_sub v).1 hv)
      have hμ_eq : μ = g₀ := (TauCeti.gradient_toReal_eq_of_mem_subdifferential hμ
        (hdom_σ.mono fun _ h ↦ h.2) hdiff.2).symm
      have hsym_real : Matrix.IsAbsolutelySymmetric (fun y ↦ (f y).toReal) :=
        hf_sym.comp EReal.toReal
      have heq : e.symm v = G := by
        rw [hY_eq, hμ_eq]
        exact svd_diagRect_unique_of_level_const
          (fun i j hij ↦ hsym_real.gradient_apply_eq_of_apply_eq hdiff.2 hij)
          (fun i hi ↦ hsym_real.gradient_apply_eq_zero_of_apply_eq_zero hdiff.2 hi) hX' hX
      simpa using congrArg e heq
    rw [huniq v₁ hv₁, huniq v₂ hv₂]
  have hd_Ftilde : DifferentiableAt ℝ (fun w ↦ (Ftilde w).toReal) (e X) :=
    (TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential hFtilde_conv hFtilde_bot
      heX_int).2 hsub_singleton
  have hg_Ftilde : HasGradientAt (fun w ↦ (Ftilde w).toReal) (e G) (e X) :=
    TauCeti.hasGradientAt_toReal_of_mem_subdifferential hG_mem hdom_eX hd_Ftilde
  have hfd := (hasGradientAt_iff_hasFDerivAt.1 hg_Ftilde).comp X e.hasFDerivAt
  have hfeq : (fun w ↦ (Ftilde w).toReal) ∘ e = fun Z ↦ (F Z).toReal := by
    ext Z; simp [Ftilde, F]
  rw [hfeq] at hfd
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change inner ℝ (e G) (e H) = inner ℝ G H; exact Matrix.inner_toEuclideanFrobCLE G H

/-- **Appendix B, Theorem B.15**: extended-real differentiability equivalence for convex
unitarily invariant matrix functions. -/
theorem differentiableAt_comp_singularValuesVec_iff_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f)
    (hf_bot : ∀ x, f x ≠ ⊥) (X : Matrix m n ℝ) :
    DifferentiableAtEReal (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → EReal) X ↔
      DifferentiableAtEReal f X.singularValuesVec := by
  classical
  constructor
  · intro hdiff
    obtain ⟨U, V, hX⟩ := Matrix.exists_svd_diagRect X
    let L : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) →L[ℝ] Matrix m n ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ (U : Matrix m m ℝ) * Matrix.diagRect m n x * (V : Matrix n n ℝ)ᵀ
          map_add' := fun x y ↦ by rw [Matrix.diagRect_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r x ↦ by
            simp only [Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have hVt_mem : (V : Matrix n n ℝ)ᵀ ∈ Matrix.orthogonalGroup n ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
    have hcomp : (f ∘ Matrix.singularValuesVec) ∘ L = f := funext fun x ↦ by
      simp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Matrix.singularValuesVec_orthogonal_mul U _ ⟨(V : Matrix n n ℝ)ᵀ, hVt_mem⟩,
        hf_sym.apply_singularValuesVec_diagRect x]
    have hLX : L X.singularValuesVec = X := hX.symm
    have hdom : ∀ᶠ y in 𝓝 X.singularValuesVec, f y ≠ ⊥ ∧ f y ≠ ⊤ := by
      have ht : Tendsto L (𝓝 X.singularValuesVec) (𝓝 X) := by
        simpa only [hLX] using (L.continuous.continuousAt (x := X.singularValuesVec)).tendsto
      have hcomp_pt : ∀ y, (f ∘ Matrix.singularValuesVec) (L y) = f y := congrFun hcomp
      exact (ht.eventually hdiff.1).mono fun y hy ↦ by simpa only [hcomp_pt] using hy
    have hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) X.singularValuesVec := by
      have hcomp_real : (fun y ↦ (f y).toReal) =
          (fun Z ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal) ∘ L := funext fun y ↦ by
        exact congrArg EReal.toReal (congrFun hcomp.symm y)
      rw [hcomp_real]; exact (hLX.symm ▸ hdiff.2).comp X.singularValuesVec L.differentiableAt
    exact ⟨hdom, hd⟩
  · intro hdiff
    obtain ⟨U, V, hX⟩ := Matrix.exists_svd_diagRect X
    have hdom : ∀ᶠ Z in 𝓝 X, (f ∘ Matrix.singularValuesVec) Z ≠ ⊥ ∧
        (f ∘ Matrix.singularValuesVec) Z ≠ ⊤ :=
      Matrix.continuous_singularValuesVec.continuousAt.tendsto.eventually hdiff.1
    exact ⟨hdom, (hasFDerivAt_toReal_comp_singularValuesVec_aux hf_sym hf_conv hf_bot hdiff
      hX).differentiableAt⟩

/-- **Appendix B, Theorem B.15**: Fréchet derivative formula for extended-real convex
unitarily invariant matrix functions. -/
theorem hasFDerivAt_comp_singularValuesVec_paper {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f)
    (hf_bot : ∀ x, f x ≠ ⊥)
    {X : Matrix m n ℝ} (hdiff : DifferentiableAtEReal f X.singularValuesVec)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hX : X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec *
      (V : Matrix n n ℝ)ᵀ) :
    HasFDerivAt (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal)
      (Matrix.frobeniusDualCLM ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ)) X :=
  hasFDerivAt_toReal_comp_singularValuesVec_aux hf_sym hf_conv hf_bot hdiff hX

/-- **Appendix B, Theorem B.15**: Frobenius gradient formula for extended-real convex
unitarily invariant matrix functions. -/
theorem hasGradientAt_and_gradient_comp_singularValuesVec_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : IsConvexERealFun f)
    (hf_bot : ∀ x, f x ≠ ⊥)
    {X : Matrix m n ℝ} (hdiff : DifferentiableAtEReal f X.singularValuesVec)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hX : X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec *
      (V : Matrix n n ℝ)ᵀ) :
    HasGradientAt (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal)
      ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ) X ∧
    gradient (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal) X =
      (U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ := by
  have hfd := hasFDerivAt_comp_singularValuesVec_paper hf_sym hf_conv hf_bot hdiff hX
  have hg : HasGradientAt (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal)
      ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ) X := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine @HasFDerivAt.of_isLittleO ℝ _ (Matrix m n ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _
      (fun Z : Matrix m n ℝ ↦ ((f ∘ Matrix.singularValuesVec) Z).toReal)
      (InnerProductSpace.toDual ℝ (Matrix m n ℝ) ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
        (V : Matrix n n ℝ)ᵀ)) X ?_
    have hfn : (fun X' : Matrix m n ℝ ↦
        ((f ∘ Matrix.singularValuesVec) X').toReal - ((f ∘ Matrix.singularValuesVec) X).toReal -
          (InnerProductSpace.toDual ℝ (Matrix m n ℝ) ((U : Matrix m m ℝ) *
            Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
            (V : Matrix n n ℝ)ᵀ)) (X' - X)) =
        (fun X' : Matrix m n ℝ ↦
          ((f ∘ Matrix.singularValuesVec) X').toReal - ((f ∘ Matrix.singularValuesVec) X).toReal -
            Matrix.frobeniusDualCLM ((U : Matrix m m ℝ) *
              Matrix.diagRect m n (gradient (fun y ↦ (f y).toReal) X.singularValuesVec) *
              (V : Matrix n n ℝ)ᵀ) (X' - X)) := funext fun _ ↦ rfl
    rw [hfn]; exact hfd.isLittleO
  exact ⟨hg, hg.gradient⟩

/-- Globally finite real-valued specialization of Theorem B.15. -/
theorem differentiableAt_comp_singularValuesVec_real_iff_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → ℝ}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : ConvexOn ℝ Set.univ f)
    (X : Matrix m n ℝ) : DifferentiableAt ℝ (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → ℝ) X ↔
      DifferentiableAt ℝ f X.singularValuesVec :=
  Matrix.differentiableAt_comp_singularValuesVec_iff hf_sym hf_conv X

theorem hasFDerivAt_comp_singularValuesVec_real_paper {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → ℝ}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : ConvexOn ℝ Set.univ f)
    {X : Matrix m n ℝ} (hdiff : DifferentiableAt ℝ f X.singularValuesVec)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hX : X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasFDerivAt (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → ℝ)
      (Matrix.frobeniusDualCLM ((U : Matrix m m ℝ) *
        Matrix.diagRect m n (gradient f X.singularValuesVec) * (V : Matrix n n ℝ)ᵀ)) X :=
  Matrix.hasFDerivAt_comp_singularValuesVec hf_sym hf_conv hdiff hX

theorem hasGradientAt_and_gradient_comp_singularValuesVec_real_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → ℝ}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_conv : ConvexOn ℝ Set.univ f)
    {X : Matrix m n ℝ} (hdiff : DifferentiableAt ℝ f X.singularValuesVec)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hX : X = (U : Matrix m m ℝ) * Matrix.diagRect m n X.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasGradientAt (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → ℝ) ((U : Matrix m m ℝ) *
      Matrix.diagRect m n (gradient f X.singularValuesVec) * (V : Matrix n n ℝ)ᵀ) X ∧
    gradient (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → ℝ) X = (U : Matrix m m ℝ) *
      Matrix.diagRect m n (gradient f X.singularValuesVec) * (V : Matrix n n ℝ)ᵀ :=
  ⟨Matrix.hasGradientAt_comp_singularValuesVec hf_sym hf_conv hdiff hX,
    Matrix.gradient_comp_singularValuesVec hf_sym hf_conv hdiff hX⟩

/-! ### 3. Extended-Real Convex Barrier Witnesses -/

/-- Extended-real convex barrier witness `x ↦ ‖x‖²` on `‖x‖ < 1` and `⊤` elsewhere. -/
@[expose] def barrierNormSq (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if ‖x‖ < 1 then ((‖x‖ ^ 2 : ℝ) : EReal) else ⊤

@[simp] theorem barrierNormSq_of_norm_lt_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    barrierNormSq x = ((‖x‖ ^ 2 : ℝ) : EReal) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp] theorem barrierNormSq_of_one_le_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    barrierNormSq x = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem isAbsolutelySymmetric_barrierNormSq : Matrix.IsAbsolutelySymmetric barrierNormSq :=
  fun σ ε hε x ↦ by simp [barrierNormSq, norm_signedPerm_eq σ ε hε x]

theorem isConvexERealFun_barrierNormSq : IsConvexERealFun barrierNormSq := by
  classical
  have hdom : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1} = Metric.ball 0 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  have hfeq : barrierNormSq = fun x ↦ if x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      ((‖x‖ ^ 2 : ℝ) : EReal) else ⊤ := funext fun x ↦ by rw [← hdom]; rfl
  rw [isConvexERealFun_iff, hfeq]; dsimp only
  convert (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (u := fun x ↦ ‖x‖ ^ 2)).1
    (convexOn_norm_sq (convex_ball 0 1))

theorem barrierNormSq_ne_bot (x : EuclideanSpace ℝ (Fin 2)) : barrierNormSq x ≠ ⊥ := by
  dsimp [barrierNormSq]; split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

theorem differentiableAtEReal_barrierNormSq_comp_zero :
    DifferentiableAtEReal (barrierNormSq ∘ Matrix.singularValuesVec)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine (differentiableAt_comp_singularValuesVec_iff_paper (m := Fin 2) (n := Fin 2)
    isAbsolutelySymmetric_barrierNormSq isConvexERealFun_barrierNormSq barrierNormSq_ne_bot _).2 ?_
  rw [Matrix.singularValuesVec_zero]
  have hball : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0, ‖y‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hdom : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 0,
      barrierNormSq y ≠ ⊥ ∧ barrierNormSq y ≠ ⊤ := by
    filter_upwards [hball] with y hy
    rw [barrierNormSq_of_norm_lt_one hy]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =ᶠ[𝓝 0]
      fun y ↦ (barrierNormSq y).toReal := by
    filter_upwards [hball] with y hy; rw [barrierNormSq_of_norm_lt_one hy, EReal.toReal_coe]
  have hcd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact ⟨hdom, (hcd.differentiable (by simp) 0).congr_of_eventuallyEq hev.symm⟩

theorem not_differentiableAtEReal_barrierNormSq_comp_diag :
    ¬ DifferentiableAtEReal (barrierNormSq ∘ Matrix.singularValuesVec)
      (Matrix.diagonal ![1, 0]) := by
  intro hdiff
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hF : ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) A.toEuclideanLin := by
    rw [← LinearMap.frobenius_norm_toMatrix _ (EuclideanSpace.basisFun (Fin 2) ℝ)
      (EuclideanSpace.basisFun (Fin 2) ℝ), Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hsum : ‖A.singularValuesVec‖ ^ 2 = ‖A‖ ^ 2 := by
    have hnn : 0 ≤ A.toEuclideanLin.singularValues.sum fun _ s ↦ s ^ 2 :=
      Finsupp.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hF, TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
      Real.sq_sqrt hnn, EuclideanSpace.norm_sq_eq]
    have hsf := A.toEuclideanLin.sum_fin_singularValues (· ^ 2) (by simp)
    rw [← hsf]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i ↦ ?_
    simp [Real.norm_eq_abs, sq_abs, Matrix.singularValuesVec_apply]
  have hAnorm : ‖A‖ = 1 := by
    rw [Matrix.frobenius_norm_diagonal, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  have hsv_norm : ‖A.singularValuesVec‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hsum, hAnorm, one_pow])
  exact hdiff.1.self_of_nhds.2 (barrierNormSq_of_one_le_norm (le_of_eq hsv_norm.symm))

/-- Positive gradient witness for `barrierNormSq ∘ Matrix.singularValuesVec` at `0`
(`U = 1`, `V = 1`). -/
theorem hasGradientAt_and_gradient_barrierNormSq_comp_zero :
    HasGradientAt
      (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦
        ((barrierNormSq ∘ Matrix.singularValuesVec) Z).toReal)
      0 0 ∧
    gradient
      (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦
        ((barrierNormSq ∘ Matrix.singularValuesVec) Z).toReal)
      0 = 0 := by
  have hdiff : DifferentiableAtEReal barrierNormSq
      (0 : Matrix (Fin 2) (Fin 2) ℝ).singularValuesVec :=
    (differentiableAt_comp_singularValuesVec_iff_paper (m := Fin 2) (n := Fin 2)
      isAbsolutelySymmetric_barrierNormSq isConvexERealFun_barrierNormSq
      barrierNormSq_ne_bot 0).1 differentiableAtEReal_barrierNormSq_comp_zero
  have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 0 := by
    rw [hasGradientAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, inner_zero_left, Real.norm_eq_abs, sq,
      abs_of_nonneg (mul_self_nonneg ‖y‖)]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (barrierNormSq y).toReal) =ᶠ[𝓝 0]
      fun y ↦ ‖y‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [barrierNormSq_of_norm_lt_one hy, EReal.toReal_coe]
  have hgrad0 : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (barrierNormSq y).toReal) 0 = 0 :=
    (h0.congr_of_eventuallyEq hev).gradient
  have hX : (0 : Matrix (Fin 2) (Fin 2) ℝ) =
      ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagRect (Fin 2) (Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ).singularValuesVec *
        ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [Matrix.singularValuesVec_zero, Matrix.diagRect_zero]
  have hres := hasGradientAt_and_gradient_comp_singularValuesVec_paper (m := Fin 2) (n := Fin 2)
    isAbsolutelySymmetric_barrierNormSq isConvexERealFun_barrierNormSq barrierNormSq_ne_bot
    hdiff hX
  erw [Matrix.singularValuesVec_zero, hgrad0, Matrix.diagRect_zero, Matrix.mul_zero,
    Matrix.zero_mul] at hres
  exact hres

end
end Papers.arxiv_2410_00169
