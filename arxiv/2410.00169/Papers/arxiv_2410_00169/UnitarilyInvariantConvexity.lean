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

import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Singular
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Appendix B: Convexity and Lower Semicontinuity of Unitarily Invariant Functions

Appendix B, Theorem B.13 of Nenov, Haider, and Balazs (`arXiv:2410.00169v1`).
Develops the `[RCLike 𝕜]` rectangular singular-value vector `singularValuesVecK`, its Lipschitz
and continuity properties, `[RCLike 𝕜]` unitary SVD and von Neumann / Fenchel-conjugate transfer,
and Theorem B.13 over `ℂ`, general `[RCLike 𝕜]`, and `ℝ`
(`convex_and_lowerSemicontinuous_comp_singularValuesVecK_iff`,
`convex_and_lowerSemicontinuous_comp_singularValuesVec_iff_paper`,
`convex_and_lowerSemicontinuous_comp_singularValuesVec_real_iff_paper`, and
`convexOn_comp_singularValuesVec_iff_paper`), together with the concrete `2 × 2` complex unitary
witness `complex_unitary_singularValuesVecK_witness`.

See `README.md` for full module overview and formalization notes.
-/

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius Pointwise RealInnerProductSpace Topology

public section
namespace Papers.arxiv_2410_00169
noncomputable section

/-- Singular value vector of `A : Matrix m n 𝕜` over any `[RCLike 𝕜]` scalar field, in
nonincreasing order (`q = min |m| |n|`). -/
@[expose] def singularValuesVecK {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) :=
  WithLp.toLp 2 fun i ↦ A.toEuclideanLin.singularValues i

theorem singularValuesVecK_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    singularValuesVecK A i = A.toEuclideanLin.singularValues i := rfl

@[simp] theorem singularValuesVecK_real_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : singularValuesVecK A = A.singularValuesVec := rfl

private lemma norm_singularValuesVecK_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n 𝕜) :
    ‖singularValuesVecK A - singularValuesVecK B‖ ≤ ‖A - B‖ := by
  let e := EuclideanSpace.basisFun n 𝕜
  let f := EuclideanSpace.basisFun m 𝕜
  have hF : ‖A - B‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (Matrix.toEuclideanLin (A - B)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have h := LinearMap.sum_sq_singularValues_sub_le_sq_frobenius_apply_sub
    (k := min (Fintype.card m) (Fintype.card n))
    (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B)
  have hF' : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
      (Matrix.toEuclideanLin A - Matrix.toEuclideanLin B) = ‖A - B‖ := by rw [← map_sub, hF]
  rw [hF'] at h
  have hsum : ‖singularValuesVecK A - singularValuesVecK B‖ ^ 2 =
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        (A.toEuclideanLin.singularValues i - B.toEuclideanLin.singularValues i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [singularValuesVecK_apply, Real.norm_eq_abs, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsum ▸ h)

theorem lipschitzWith_singularValuesVecK {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : LipschitzWith 1 (singularValuesVecK : Matrix m n 𝕜 →
      EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa [dist_eq_norm] using norm_singularValuesVecK_sub_le A B

@[fun_prop] theorem continuous_singularValuesVecK {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] : Continuous (singularValuesVecK : Matrix m n 𝕜 →
      EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :=
  lipschitzWith_singularValuesVecK.continuous

private lemma singularValuesVecK_unitary_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜)
    (V : Matrix.unitaryGroup n 𝕜) :
    singularValuesVecK ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) = singularValuesVecK A := by
  ext i; simp only [singularValuesVecK_apply]
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary ((U : Matrix m m 𝕜) * A) V,
    Matrix.singularValues_toEuclideanLin_unitary_mul A U]

private def diagRectK (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) : Matrix m n 𝕜 :=
  (Matrix.diagRect m n x).map (algebraMap ℝ 𝕜)

private lemma diagRectK_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) (i : m) (j : n) :
    diagRectK 𝕜 m n x i j =
      if h : (Fintype.equivFin m i : ℕ) = (Fintype.equivFin n j : ℕ) then
        ((x ⟨(Fintype.equivFin m i : ℕ),
          Nat.lt_min.2 ⟨(Fintype.equivFin m i).2, h ▸ (Fintype.equivFin n j).2⟩⟩ : ℝ) : 𝕜)
      else 0 := by
  simp only [diagRectK, Matrix.map_apply, Matrix.diagRect_apply]; split_ifs <;> simp

private lemma diagRectK_add {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (x y : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    diagRectK 𝕜 m n (x + y) = diagRectK 𝕜 m n x + diagRectK 𝕜 m n y := by
  ext i j; simp only [diagRectK, Matrix.map_apply, Matrix.add_apply, Matrix.diagRect_add, map_add]

private lemma diagRectK_smul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    diagRectK 𝕜 m n (c • x) = c • diagRectK 𝕜 m n x := by
  ext i j; simp only [diagRectK, Matrix.map_apply, Matrix.smul_apply, Matrix.diagRect_smul,
    smul_eq_mul, RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul]

private def diagRectKCLM (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] :
    EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) →L[ℝ] Matrix m n 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := diagRectK 𝕜 m n, map_add' := diagRectK_add, map_smul' := diagRectK_smul }

private lemma diagRectK_eq_sum_single {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    diagRectK 𝕜 m n x = ∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      (x k : 𝕜) • Matrix.single
        ((Fintype.equivFin m).symm ⟨k, k.2.trans_le (min_le_left _ _)⟩)
        ((Fintype.equivFin n).symm ⟨k, k.2.trans_le (min_le_right _ _)⟩) (1 : 𝕜) := by
  let eM := Fintype.equivFin m; let eN := Fintype.equivFin n
  let q := min (Fintype.card m) (Fintype.card n)
  ext i j
  simp only [diagRectK_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · let k₀ : Fin q := ⟨eM i, Nat.lt_min.2 ⟨(eM i).2, h ▸ (eN j).2⟩⟩
    rw [Finset.sum_eq_single k₀]
    · have hm : eM.symm ⟨k₀, k₀.2.trans_le (min_le_left _ _)⟩ = i := by simp [k₀, eM]
      have hn : eN.symm ⟨k₀, k₀.2.trans_le (min_le_right _ _)⟩ = j := by
        apply eN.injective; apply Fin.ext; simpa [k₀, eN] using h
      rw [hm, hn]; simp [k₀, eM]
    · intro k _ hk
      have hne : eM.symm ⟨k, k.2.trans_le (min_le_left _ _)⟩ ≠ i := fun h1 ↦ by
        apply hk; apply Fin.ext
        simpa [k₀, eM] using congrArg (fun u : m ↦ (eM u : ℕ)) h1
      rw [ite_eq_right_iff.2 fun ⟨h1, _⟩ ↦ absurd h1 hne]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    have hnot : ¬ (eM.symm ⟨k, k.2.trans_le (min_le_left _ _)⟩ = i ∧
        eN.symm ⟨k, k.2.trans_le (min_le_right _ _)⟩ = j) := by
      rintro ⟨h1, h2⟩
      have h1' : (k : ℕ) = (eM i : ℕ) := by
        simpa [eM] using congrArg (fun u : m ↦ (eM u : ℕ)) h1
      have h2' : (k : ℕ) = (eN j : ℕ) := by
        simpa [eN] using congrArg (fun v : n ↦ (eN v : ℕ)) h2
      exact h (h1'.symm.trans h2')
    rw [ite_eq_right_iff.2 fun h12 ↦ absurd h12 hnot]

private lemma matrix_single_one_mul_apply {R l m n : Type*} [Semiring R] [Fintype m]
    [DecidableEq l] [DecidableEq m] (a : l) (b : m) (A : Matrix m n R) (i : l) (j : n) :
    (Matrix.single a b (1 : R) * A) i j = if i = a then A b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi; rw [Finset.sum_eq_single b]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hi]

private lemma matrix_single_one_mulVec {R m n : Type*} [Semiring R] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : m) (b : n) (v : n → R) (j : m) :
    (Matrix.single a b (1 : R) *ᵥ v) j = if j = a then v b else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hj : j = a
  · subst hj; rw [Finset.sum_eq_single b]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hj]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hj]

private lemma singularValues_diagRectK_of_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (hnm : Fintype.card n ≤ Fintype.card m)
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))))
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    (diagRectK 𝕜 m n x).toEuclideanLin.singularValues i =
      |x (Tuple.sort (OrderDual.toDual ∘ fun k ↦ |x k|) i)| := by
  classical
  let eM := Fintype.equivFin m; let eN := Fintype.equivFin n
  let q := min (Fintype.card m) (Fintype.card n)
  let mEmb : Fin q → m := fun k ↦ eM.symm ⟨k, k.2.trans_le (min_le_left _ _)⟩
  let nEmb : Fin q → n := fun k ↦ eN.symm ⟨k, k.2.trans_le (min_le_right _ _)⟩
  have hmInj : Function.Injective mEmb := fun a b hab ↦
    Fin.ext (by simpa [mEmb, eM] using congrArg (fun u ↦ (eM u : ℕ)) hab)
  have hnInj : Function.Injective nEmb := fun a b hab ↦
    Fin.ext (by simpa [nEmb, eN] using congrArg (fun v ↦ (eN v : ℕ)) hab)
  let σ : Equiv.Perm (Fin q) := Tuple.sort (OrderDual.toDual ∘ fun k ↦ |x k|)
  have hanti : Antitone (fun k ↦ |x (σ k)|) := fun a b hab ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ fun k ↦ |x k|) hab
  have hqn : q = Fintype.card n := min_eq_right hnm
  let e : Fin q ≃ n := (Fin.castOrderIso hqn).toEquiv.trans eN.symm
  let b : OrthonormalBasis (Fin q) 𝕜 (EuclideanSpace 𝕜 n) :=
    (EuclideanSpace.basisFun n 𝕜).reindex (e.symm.trans σ.symm)
  have hgram : (diagRectK 𝕜 m n x)ᴴ * diagRectK 𝕜 m n x =
      ∑ k : Fin q, ((|x k| ^ 2 : ℝ) : 𝕜) • Matrix.single (nEmb k) (nEmb k) (1 : 𝕜) := by
    rw [diagRectK_eq_sum_single, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, Matrix.mul_sum,
      Finset.sum_eq_single k _ (fun hc ↦ absurd (Finset.mem_univ _) hc)]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, ← sq, ← sq_abs]
      congr 1; ext a b
      rw [show (Matrix.single (mEmb k) (nEmb k) (1 : 𝕜))ᴴ =
        Matrix.single (nEmb k) (mEmb k) (1 : 𝕜) by
          ext u v; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm],
        matrix_single_one_mul_apply]
      dsimp only [mEmb, nEmb, eM, eN]
      by_cases ha : a = (Fintype.equivFin n).symm ⟨k, k.2.trans_le (min_le_right _ _)⟩
      · subst ha
        by_cases hb : b = (Fintype.equivFin n).symm ⟨k, k.2.trans_le (min_le_right _ _)⟩
        · subst hb; simp
        · simp [Ne.symm hb]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h ha, Matrix.single_apply,
          ite_eq_right_iff.2 fun h ↦ absurd h.1.symm ha]
    · intro l _ hlk
      rw [Matrix.smul_mul, Matrix.mul_smul]
      have h0 : (Matrix.single (mEmb k) (nEmb k) (1 : 𝕜))ᴴ *
          Matrix.single (mEmb l) (nEmb l) (1 : 𝕜) = 0 := by
        ext a b
        have hmk : mEmb k ≠ mEmb l := fun h ↦ hlk (hmInj h).symm
        rw [show (Matrix.single (mEmb k) (nEmb k) (1 : 𝕜))ᴴ =
          Matrix.single (nEmb k) (mEmb k) (1 : 𝕜) by
            ext u v; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm],
          matrix_single_one_mul_apply]
        simp [hmk.symm]
      rw [h0, smul_zero, smul_zero]
  have heig : ∀ k : Fin q,
      (LinearMap.adjoint (diagRectK 𝕜 m n x).toEuclideanLin ∘ₗ
          (diagRectK 𝕜 m n x).toEuclideanLin) (b k) = ((|x (σ k)| ^ 2 : ℝ) : 𝕜) • b k := fun k ↦ by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext j
    have he_eq : e (σ k) = nEmb (σ k) := congrArg eN.symm (Fin.ext rfl)
    have hbk : (b k).ofLp = Pi.single (nEmb (σ k)) (1 : 𝕜) := by
      ext j'; have hb_app : b k = EuclideanSpace.basisFun n 𝕜 (e (σ k)) := by simp [b]
      rw [hb_app, he_eq, EuclideanSpace.basisFun_apply]
      change (PiLp.single 2 (nEmb (σ k)) (1 : 𝕜) : EuclideanSpace 𝕜 n).ofLp j' = _
      rw [PiLp.single_apply, Pi.single_apply]
    have hcomp : ((diagRectK 𝕜 m n x)ᴴ.toEuclideanLin
        ((diagRectK 𝕜 m n x).toEuclideanLin (b k))).ofLp j =
        (((diagRectK 𝕜 m n x)ᴴ * diagRectK 𝕜 m n x) *ᵥ (b k).ofLp) j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp, hgram, Matrix.sum_mulVec, Finset.sum_apply]
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hbk, matrix_single_one_mulVec]
    rw [Finset.sum_eq_single (σ k)]
    · rw [PiLp.smul_apply, hbk]; by_cases hj : j = nEmb (σ k) <;> simp [hj]
    · intro l _ hl
      have hne : nEmb l ≠ nEmb (σ k) := fun h ↦ hl (hnInj h)
      simp [hne.symm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hanti_sq : Antitone (fun k : Fin q ↦ |x (σ k)| ^ 2) :=
    fun a b hab ↦ pow_le_pow_left₀ (abs_nonneg _) (hanti hab) 2
  have hsq :=
    (diagRectK 𝕜 m n x).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      b hanti_sq heig ⟨(i : ℕ), i.2⟩
  exact (sq_eq_sq₀ ((diagRectK 𝕜 m n x).toEuclideanLin.singularValues_nonneg _)
    (abs_nonneg _)).mp hsq

private lemma exists_perm_singularValuesVecK_diagRect {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    ∃ σ : Equiv.Perm (Fin (min (Fintype.card m) (Fintype.card n))),
      ∀ i, singularValuesVecK (diagRectK 𝕜 m n x) i = |x (σ i)| := by
  classical
  rcases le_total (Fintype.card n) (Fintype.card m) with hnm | hmn
  · refine ⟨Tuple.sort (OrderDual.toDual ∘ fun i ↦ |x i|), fun i ↦ ?_⟩
    simpa [singularValuesVecK_apply] using singularValues_diagRectK_of_le hnm x i
  · let e : Fin (min (Fintype.card n) (Fintype.card m)) ≃
        Fin (min (Fintype.card m) (Fintype.card n)) := finCongr (min_comm _ _)
    let x' : EuclideanSpace ℝ (Fin (min (Fintype.card n) (Fintype.card m))) :=
      WithLp.toLp 2 (x.ofLp ∘ e)
    have hdiagH : (diagRectK 𝕜 m n x)ᴴ = diagRectK 𝕜 n m x' := by
      ext j i; simp only [Matrix.conjTranspose_apply, diagRectK_apply, RCLike.star_def, x']
      split_ifs with h1 h2 h2
      · rw [RCLike.conj_ofReal]
        exact congrArg (fun k ↦ (x k : 𝕜)) (Fin.ext (by simpa [e] using h1))
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · simp
    have hadj : ((diagRectK 𝕜 m n x)ᴴ).toEuclideanLin.singularValues =
        (diagRectK 𝕜 m n x).toEuclideanLin.singularValues := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    let σ' : Equiv.Perm (Fin (min (Fintype.card n) (Fintype.card m))) :=
      Tuple.sort (OrderDual.toDual ∘ fun i ↦ |x' i|)
    refine ⟨e.symm.trans (σ'.trans e), fun i ↦ ?_⟩
    have hle := singularValues_diagRectK_of_le (𝕜 := 𝕜) hmn x' (e.symm i)
    rw [← hdiagH, hadj] at hle; exact hle

private lemma apply_singularValuesVecK_diagRect {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {α : Type*}
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → α}
    (hf : Matrix.IsAbsolutelySymmetric f)
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    f (singularValuesVecK (diagRectK 𝕜 m n x)) = f x := by
  obtain ⟨σ, hσ⟩ := exists_perm_singularValuesVecK_diagRect (𝕜 := 𝕜) (m := m) (n := n) x
  have heq : singularValuesVecK (diagRectK 𝕜 m n x) = WithLp.toLp 2 fun i ↦ |x (σ i)| := by
    ext i; exact hσ i
  rw [heq, hf.apply_abs_comp_perm σ x]

private lemma exists_unitarySVD_diagRectK {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    ∃ (U : Matrix.unitaryGroup m 𝕜) (V : Matrix.unitaryGroup n 𝕜),
      A = (U : Matrix m m 𝕜) * diagRectK 𝕜 m n (singularValuesVecK A) *
        (V : Matrix n n 𝕜)ᴴ := by
  let B : Matrix m n 𝕜 := diagRectK 𝕜 m n (singularValuesVecK A)
  obtain ⟨σ, hσ⟩ := exists_perm_singularValuesVecK_diagRect (𝕜 := 𝕜) (m := m) (n := n)
    (singularValuesVecK A)
  have hle : ∀ {u v : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ},
      Antitone u → Antitone v →
      ∀ (τ : Equiv.Perm (Fin (min (Fintype.card m) (Fintype.card n)))),
        (∀ j, v j = u (τ j)) → ∀ i, v i ≤ u i := by
    intro u v hu hv τ hτ i
    by_contra! hlt
    have himg : (Finset.Iic i).image τ ⊆ Finset.Iio i := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_Iio]
      by_contra! hge
      exact absurd (hlt.trans_le ((hv (Finset.mem_Iic.1 hj)).trans_eq (hτ j)))
        (not_lt_of_ge (hu hge))
    have hcard := (Finset.card_image_of_injective (Finset.Iic i) τ.injective).symm.trans_le
      (Finset.card_le_card himg)
    simp [Fin.card_Iic, Fin.card_Iio] at hcard
  have hσ_eq : ∀ i, singularValuesVecK B i = singularValuesVecK A (σ i) := fun i ↦ by
    rw [hσ i, abs_of_nonneg (by
      rw [singularValuesVecK_apply]; exact A.toEuclideanLin.singularValues_nonneg _)]
  have hA_anti : Antitone (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      singularValuesVecK A i) :=
    fun _ _ hij ↦ A.toEuclideanLin.singularValues_antitone hij
  have hB_anti : Antitone (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
      singularValuesVecK B i) :=
    fun _ _ hij ↦ B.toEuclideanLin.singularValues_antitone hij
  have hsv_eq : B.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
    ext i
    by_cases hi : i < min (Fintype.card m) (Fintype.card n)
    · let i' : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨i, hi⟩
      change B.toEuclideanLin.singularValues i' = A.toEuclideanLin.singularValues i'
      rw [← singularValuesVecK_apply B i', ← singularValuesVecK_apply A i']
      exact le_antisymm (hle hA_anti hB_anti σ hσ_eq i')
        (hle hB_anti hA_anti σ.symm (fun j ↦ ((hσ_eq (σ.symm j)).trans (by simp)).symm) i')
    · rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
      · have hm : Fintype.card m ≤ i := by simpa [min_eq_left hmn] using not_lt.1 hi
        have hfm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) ≤ i := by
          simpa [finrank_euclideanSpace] using hm
        rw [← LinearMap.singularValues_adjoint B.toEuclideanLin,
          ← LinearMap.singularValues_adjoint A.toEuclideanLin,
          LinearMap.singularValues_of_finrank_le _ hfm,
          LinearMap.singularValues_of_finrank_le _ hfm]
      · have hn : Fintype.card n ≤ i := by simpa [min_eq_right hnm] using not_lt.1 hi
        have hfn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ i := by
          simpa [finrank_euclideanSpace] using hn
        rw [LinearMap.singularValues_of_finrank_le _ hfn,
          LinearMap.singularValues_of_finrank_le _ hfn]
  obtain ⟨U, V, hUV⟩ :=
    (Matrix.exists_unitary_mul_mul_unitary_iff_singularValues_eq B A).2 hsv_eq
  refine ⟨U, ⟨(V : Matrix n n 𝕜)ᴴ, Unitary.star_mem V.2⟩, ?_⟩
  simpa [B] using hUV

private lemma unitary_sum_sq_row {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) (hM : M ∈ Matrix.unitaryGroup ι 𝕜) (i : ι) : ∑ j : ι, ‖M i j‖ ^ 2 = 1 := by
  have hMM : (M * Mᴴ) i i = 1 := by
    simpa [Matrix.one_apply_eq, Matrix.star_eq_conjTranspose] using
      congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp hM) i) i
  have hdiag : (M * Mᴴ) i i = ((∑ j : ι, ‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
      RCLike.mul_conj, RCLike.ofReal_sum, RCLike.ofReal_pow]
  exact RCLike.ofReal_injective (hdiag.symm.trans (hMM.trans RCLike.ofReal_one.symm))

private lemma unitary_sum_sq_col {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) (hM : M ∈ Matrix.unitaryGroup ι 𝕜) (j : ι) : ∑ i : ι, ‖M i j‖ ^ 2 = 1 := by
  have hMM : (Mᴴ * M) j j = 1 := by
    simpa [Matrix.one_apply_eq, Matrix.star_eq_conjTranspose] using
      congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hM) j) j
  have hdiag : (Mᴴ * M) j j = ((∑ i : ι, ‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
      RCLike.conj_mul, RCLike.ofReal_sum, RCLike.ofReal_pow]
  exact RCLike.ofReal_injective (hdiag.symm.trans (hMM.trans RCLike.ofReal_one.symm))

private lemma re_frobenius_inner_le_inner_singularValuesVecK {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (X Y : Matrix m n 𝕜) :
    RCLike.re (Xᴴ * Y).trace ≤ inner ℝ (singularValuesVecK X) (singularValuesVecK Y) := by
  classical
  obtain ⟨U₁, V₁, hX⟩ := exists_unitarySVD_diagRectK X
  obtain ⟨U₂, V₂, hY⟩ := exists_unitarySVD_diagRectK Y
  let q := min (Fintype.card m) (Fintype.card n)
  let σ : Fin q → ℝ := singularValuesVecK X
  let γ : Fin q → ℝ := singularValuesVecK Y
  let A : Matrix m m 𝕜 := (U₁ : Matrix m m 𝕜)ᴴ * (U₂ : Matrix m m 𝕜)
  let B : Matrix n n 𝕜 := (V₂ : Matrix n n 𝕜)ᴴ * (V₁ : Matrix n n 𝕜)
  have hA_mem : A ∈ Matrix.unitaryGroup m 𝕜 :=
    Submonoid.mul_mem _ (Unitary.star_mem U₁.2) U₂.2
  have hB_mem : B ∈ Matrix.unitaryGroup n 𝕜 :=
    Submonoid.mul_mem _ (Unitary.star_mem V₂.2) V₁.2
  let eM := Fintype.equivFin m; let eN := Fintype.equivFin n
  let mEmb : Fin q → m := fun k ↦ eM.symm ⟨k, k.2.trans_le (min_le_left _ _)⟩
  let nEmb : Fin q → n := fun k ↦ eN.symm ⟨k, k.2.trans_le (min_le_right _ _)⟩
  have hmInj : Function.Injective mEmb := fun a b hab ↦
    Fin.ext (by simpa [mEmb, eM] using congrArg (fun x ↦ (eM x : ℕ)) hab)
  have hnInj : Function.Injective nEmb := fun a b hab ↦
    Fin.ext (by simpa [nEmb, eN] using congrArg (fun x ↦ (eN x : ℕ)) hab)
  have htr_single : ∀ (a c : m) (b d : n),
      (Matrix.single b a (1 : 𝕜) * A * Matrix.single c d (1 : 𝕜) * B).trace = A a c * B d b := by
    intro a c b d
    have h1 : ∀ i j, (Matrix.single b a (1 : 𝕜) * A * Matrix.single c d (1 : 𝕜)) i j =
        if i = b ∧ j = d then A a c else 0 := fun i j ↦ by
      rw [Matrix.mul_apply]
      simp only [matrix_single_one_mul_apply]
      by_cases hi : i = b
      · subst hi; rw [Finset.sum_eq_single c]
        · by_cases hj : j = d
          · subst hj; simp
          · simp only [true_and, ↓reduceIte, Matrix.single_apply]
            rw [ite_eq_right_iff.2 fun h ↦ absurd h.symm hj,
              ite_eq_right_iff.2 fun h ↦ absurd h hj, mul_zero]
        · intro r _ hr; simp [hr.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp [hi]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, h1, ite_mul, zero_mul]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single d]
      · simp
      · intro j _ hj; simp [hj]
      · intro hd; exact absurd (Finset.mem_univ _) hd
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have htrace : (Xᴴ * Y).trace = ∑ k : Fin q, ∑ l : Fin q,
      ((σ k * γ l : ℝ) : 𝕜) * (A (mEmb k) (mEmb l) * B (nEmb l) (nEmb k)) := by
    have htr_cyc : (Xᴴ * Y).trace =
        ((diagRectK 𝕜 m n (singularValuesVecK X))ᴴ * A *
          diagRectK 𝕜 m n (singularValuesVecK Y) * B).trace := by
      conv_lhs => rw [hX, hY]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (V₁ : Matrix n n 𝕜)]
      simp only [Matrix.mul_assoc, A, B]
    rw [htr_cyc, diagRectK_eq_sum_single, diagRectK_eq_sum_single, Matrix.conjTranspose_sum,
      Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (Matrix.single (mEmb k) (nEmb k) (1 : 𝕜))ᴴ = Matrix.single (nEmb k) (mEmb k) (1 : 𝕜)
        by ext i j; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm],
      htr_single (mEmb k) (mEmb l) (nEmb k) (nEmb l), RCLike.ofReal_mul]
    ring
  let W : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun k l ↦
    (‖A (mEmb k) (mEmb l)‖ ^ 2 + ‖B (nEmb l) (nEmb k)‖ ^ 2) / 2
  have hW : W.IsDoublySubstochastic := by
    refine ⟨fun k l ↦ div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num),
      fun k ↦ ?_, fun l ↦ ?_⟩
    · have hA1 : ∑ l : Fin q, ‖A (mEmb k) (mEmb l)‖ ^ 2 ≤ 1 :=
        (Finset.sum_image (f := fun i ↦ ‖A (mEmb k) i‖ ^ 2) (g := mEmb)
          fun _ _ _ _ h ↦ hmInj h).symm.trans_le
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (unitary_sum_sq_row A hA_mem (mEmb k)))
      have hB1 : ∑ l : Fin q, ‖B (nEmb l) (nEmb k)‖ ^ 2 ≤ 1 :=
        (Finset.sum_image (f := fun j ↦ ‖B j (nEmb k)‖ ^ 2) (g := nEmb)
          fun _ _ _ _ h ↦ hnInj h).symm.trans_le
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (unitary_sum_sq_col B hB_mem (nEmb k)))
      simp only [W, Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]; linarith
    · have hA1 : ∑ k : Fin q, ‖A (mEmb k) (mEmb l)‖ ^ 2 ≤ 1 :=
        (Finset.sum_image (f := fun i ↦ ‖A i (mEmb l)‖ ^ 2) (g := mEmb)
          fun _ _ _ _ h ↦ hmInj h).symm.trans_le
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (unitary_sum_sq_col A hA_mem (mEmb l)))
      have hB1 : ∑ k : Fin q, ‖B (nEmb l) (nEmb k)‖ ^ 2 ≤ 1 :=
        (Finset.sum_image (f := fun j ↦ ‖B (nEmb l) j‖ ^ 2) (g := nEmb)
          fun _ _ _ _ h ↦ hnInj h).symm.trans_le
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (unitary_sum_sq_row B hB_mem (nEmb l)))
      simp only [W, Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]; linarith
  have hre : RCLike.re (Xᴴ * Y).trace ≤ ∑ k : Fin q, ∑ l : Fin q, σ k * γ l * W k l := by
    rw [htrace, map_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [map_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [RCLike.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (X.toEuclideanLin.singularValues_nonneg k)
        (Y.toEuclideanLin.singularValues_nonneg l))
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖A (mEmb k) (mEmb l)‖ - ‖B (nEmb l) (nEmb k)‖),
      show W k l = (‖A (mEmb k) (mEmb l)‖ ^ 2 + ‖B (nEmb l) (nEmb k)‖ ^ 2) / 2 from rfl]
  refine hre.trans ((Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq
    (fun k ↦ X.toEuclideanLin.singularValues_nonneg k)
      (fun _ _ h ↦ X.toEuclideanLin.singularValues_antitone h)
    (fun k ↦ Y.toEuclideanLin.singularValues_nonneg k)
      (fun _ _ h ↦ Y.toEuclideanLin.singularValues_antitone h)
    hW).trans_eq ?_)
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, singularValuesVecK_apply, mul_comm]

private lemma re_trace_conjTranspose_mul_comm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (X Y : Matrix m n 𝕜) : RCLike.re (Xᴴ * Y).trace = RCLike.re (Yᴴ * X).trace := by
  have h : (Xᴴ * Y)ᴴ = Yᴴ * X := by simp [Matrix.conjTranspose_mul]
  rw [← h, Matrix.trace_conjTranspose, RCLike.star_def, RCLike.conj_re]

private def frobeniusReInnerBilin (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] :
    Matrix m n 𝕜 →ₗ[ℝ] Matrix m n 𝕜 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ RCLike.re (Xᴴ * Y).trace)
    (fun X₁ X₂ Y ↦ by
      rw [re_trace_conjTranspose_mul_comm (X₁ + X₂), Matrix.mul_add, Matrix.trace_add, map_add,
        re_trace_conjTranspose_mul_comm Y X₁, re_trace_conjTranspose_mul_comm Y X₂])
    (fun r X Y ↦ by
      rw [re_trace_conjTranspose_mul_comm (r • X), Matrix.mul_smul, Matrix.trace_smul,
        RCLike.smul_re, re_trace_conjTranspose_mul_comm Y X, smul_eq_mul])
    (fun X Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, map_add])
    (fun r X Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re, smul_eq_mul])

private lemma fenchelConjugate_frobeniusReInnerBilin_comp_singularValuesVecK
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf : Matrix.IsAbsolutelySymmetric f) (Y : Matrix m n 𝕜) :
    TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n) (f ∘ singularValuesVecK) Y =
      TauCeti.fenchelConjugate (innerₗ _) f (singularValuesVecK Y) := by
  classical
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun X ↦ ?_
    change ((RCLike.re (Xᴴ * Y).trace : ℝ) : EReal) - f (singularValuesVecK X) ≤ _
    refine (EReal.sub_le_sub (EReal.coe_le_coe_iff.2
      (re_frobenius_inner_le_inner_singularValuesVecK X Y)) le_rfl).trans ?_
    simpa only [innerₗ_apply_apply] using
      TauCeti.sub_le_fenchelConjugate (innerₗ _) f (singularValuesVecK X) (singularValuesVecK Y)
  · obtain ⟨U, V, hY⟩ := exists_unitarySVD_diagRectK Y
    refine TauCeti.fenchelConjugate_le _ fun x ↦ ?_
    let X : Matrix m n 𝕜 := (U : Matrix m m 𝕜) * diagRectK 𝕜 m n x * (V : Matrix n n 𝕜)ᴴ
    have hXY : frobeniusReInnerBilin 𝕜 m n X Y = inner ℝ x (singularValuesVecK Y) := by
      have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp U.2
      have hV : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp V.2
      have htr : (Xᴴ * Y).trace =
          ((diagRectK 𝕜 m n x)ᴴ * diagRectK 𝕜 m n (singularValuesVecK Y)).trace := by
        conv_lhs => dsimp [X]; rw [hY]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (V : Matrix n n 𝕜)]
        simp only [Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mul_assoc (U : Matrix m m 𝕜)ᴴ,
          hU, Matrix.one_mul]
      have hdiag : ((diagRectK 𝕜 m n x)ᴴ * diagRectK 𝕜 m n (singularValuesVecK Y)) =
          ((Matrix.diagRect m n x)ᵀ * Matrix.diagRect m n (singularValuesVecK Y)).map
            (algebraMap ℝ 𝕜) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagRectK, Matrix.map_apply,
          RCLike.star_def, RCLike.conj_ofReal, Matrix.transpose_apply, RCLike.ofReal_sum,
          RCLike.ofReal_mul]
      change RCLike.re (Xᴴ * Y).trace = _
      rw [htr, hdiag, ← AddMonoidHom.map_trace, RCLike.ofReal_re]
      have htr_real : ∀ A B : Matrix m n ℝ, (Aᵀ * B).trace = inner ℝ A B := fun A B ↦ by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm.symm
      rw [htr_real, Matrix.inner_diagRect_diagRect]
    have hfX : (f ∘ singularValuesVecK) X = f x := by
      dsimp [X, Function.comp_def]
      rw [singularValuesVecK_unitary_mul U _ ⟨(V : Matrix n n 𝕜)ᴴ, Unitary.star_mem V.2⟩,
        apply_singularValuesVecK_diagRect hf x]
    rw [innerₗ_apply_apply, ← hXY, ← hfX]
    exact TauCeti.sub_le_fenchelConjugate (frobeniusReInnerBilin 𝕜 m n)
      (f ∘ singularValuesVecK) X Y

/-- **Appendix B, Theorem B.13 (general `[RCLike 𝕜]` form)**:
an absolutely symmetric function `f : ℝ^q → (-∞, +∞]` gives a convex lower-semicontinuous
unitarily invariant function `f ∘ singularValuesVecK` on `Matrix m n 𝕜` iff `f` is convex and
lower semicontinuous. -/
theorem convex_and_lowerSemicontinuous_comp_singularValuesVecK_iff {𝕜 m n : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_bot : ∀ x, f x ≠ ⊥) :
    (IsConvexERealFun (f ∘ singularValuesVecK : Matrix m n 𝕜 → EReal) ∧
        LowerSemicontinuous (f ∘ singularValuesVecK : Matrix m n 𝕜 → EReal)) ↔
      (IsConvexERealFun f ∧ LowerSemicontinuous f) := by
  classical
  constructor
  · rintro ⟨hconv, hlsc⟩
    refine ⟨?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      have h1 : f (singularValuesVecK (diagRectK 𝕜 m n p₁.1)) ≤ p₁.2 := by
        rwa [apply_singularValuesVecK_diagRect hf_sym]
      have h2 : f (singularValuesVecK (diagRectK 𝕜 m n p₂.1)) ≤ p₂.2 := by
        rwa [apply_singularValuesVecK_diagRect hf_sym]
      have hcomb := hconv (x := (diagRectK 𝕜 m n p₁.1, p₁.2)) (y := (diagRectK 𝕜 m n p₂.1, p₂.2))
        h1 h2 ha hb hab
      have hlin : a • diagRectK 𝕜 m n p₁.1 + b • diagRectK 𝕜 m n p₂.1 =
          diagRectK 𝕜 m n (a • p₁.1 + b • p₂.1) := by
        rw [diagRectK_add, diagRectK_smul, diagRectK_smul]
      dsimp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add] at hcomb
      rwa [hlin, Function.comp_apply, apply_singularValuesVecK_diagRect hf_sym] at hcomb
    · have hcomp : f = (f ∘ singularValuesVecK) ∘ (diagRectKCLM 𝕜 m n) := funext fun x ↦ by
        simp only [Function.comp_apply, diagRectKCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, apply_singularValuesVecK_diagRect hf_sym]
      rw [hcomp]; exact hlsc.comp (diagRectKCLM 𝕜 m n).continuous
  · rintro ⟨hconv, hlsc⟩
    have hbiconj : TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n)
        (TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n) (f ∘ singularValuesVecK)) =
        f ∘ singularValuesVecK := by
      funext X
      have h1 : TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n) (f ∘ singularValuesVecK) =
          TauCeti.fenchelConjugate (innerₗ _) f ∘ singularValuesVecK :=
        funext (fenchelConjugate_frobeniusReInnerBilin_comp_singularValuesVecK hf_sym)
      rw [h1,
        fenchelConjugate_frobeniusReInnerBilin_comp_singularValuesVecK hf_sym.fenchelConjugate,
        TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hf_bot]
      rfl
    have hconv_f : IsConvexERealFun (f ∘ singularValuesVecK : Matrix m n 𝕜 → EReal) := by
      rw [isConvexERealFun_iff,
        show {p : Matrix m n 𝕜 × ℝ | (f ∘ singularValuesVecK) p.1 ≤ p.2} =
          {p : Matrix m n 𝕜 × ℝ |
            TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n)
              (TauCeti.fenchelConjugate (frobeniusReInnerBilin 𝕜 m n)
                (f ∘ singularValuesVecK)) p.1 ≤ p.2} from by ext p; simp [hbiconj]]
      exact TauCeti.convex_epigraph_fenchelConjugate (frobeniusReInnerBilin 𝕜 m n) _
    exact ⟨hconv_f, hlsc.comp continuous_singularValuesVecK⟩

/-- **Appendix B, Theorem B.13 (complex `Matrix m n ℂ`)**. -/
theorem convex_and_lowerSemicontinuous_comp_singularValuesVec_iff_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_bot : ∀ x, f x ≠ ⊥) :
    (IsConvexERealFun (f ∘ singularValuesVecK : Matrix m n ℂ → EReal) ∧
        LowerSemicontinuous (f ∘ singularValuesVecK : Matrix m n ℂ → EReal)) ↔
      (IsConvexERealFun f ∧ LowerSemicontinuous f) :=
  convex_and_lowerSemicontinuous_comp_singularValuesVecK_iff hf_sym hf_bot

/-- **Appendix B, Theorem B.13 (real `Matrix m n ℝ` specialization)**. -/
theorem convex_and_lowerSemicontinuous_comp_singularValuesVec_real_iff_paper {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) (hf_bot : ∀ x, f x ≠ ⊥) :
    (IsConvexERealFun (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → EReal) ∧
        LowerSemicontinuous (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → EReal)) ↔
      (IsConvexERealFun f ∧ LowerSemicontinuous f) :=
  Matrix.convex_and_lowerSemicontinuous_comp_singularValuesVec_iff hf_sym hf_bot

theorem convexOn_comp_singularValuesVec_iff_paper {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → ℝ}
    (hf_sym : Matrix.IsAbsolutelySymmetric f) : ConvexOn ℝ Set.univ
      (f ∘ Matrix.singularValuesVec : Matrix m n ℝ → ℝ) ↔ ConvexOn ℝ Set.univ f :=
  Matrix.convexOn_comp_singularValuesVec_iff hf_sym

/-- Concrete complex witness for Theorem B.13 on `!![Complex.I, 0; 0, (1 : ℂ)]`. -/
theorem complex_unitary_singularValuesVecK_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, (1 : ℂ)]
    let f : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ if ‖x‖ ≤ 2 then ((‖x‖ ^ 2 : ℝ) : EReal) else ⊤
    Matrix.IsAbsolutelySymmetric f ∧ (∀ x, f x ≠ ⊥) ∧
      IsConvexERealFun (f ∘ singularValuesVecK : Matrix (Fin 2) (Fin 2) ℂ → EReal) ∧
      LowerSemicontinuous (f ∘ singularValuesVecK : Matrix (Fin 2) (Fin 2) ℂ → EReal) ∧
      singularValuesVecK M = WithLp.toLp 2 ![1, 1] ∧
      (f ∘ singularValuesVecK) M = (2 : EReal) := by
  classical
  intro M f
  have hsym : Matrix.IsAbsolutelySymmetric f := fun σ ε hε x ↦ by
    simp [f, norm_signedPerm_eq σ ε hε x]
  have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    dsimp [f]; split_ifs
    · exact EReal.coe_ne_bot _
    · simp
  have hconv : IsConvexERealFun f := by
    have hdom : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 2} = Metric.closedBall 0 2 := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    have hfeq : f = fun x ↦ if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 then
        ((‖x‖ ^ 2 : ℝ) : EReal) else ⊤ := funext fun x ↦ by rw [← hdom]; rfl
    rw [isConvexERealFun_iff, hfeq]
    convert (TauCeti.convexOn_iff_convex_epigraph_ite
      (Ω := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (u := fun x ↦ ‖x‖ ^ 2)).1 (convexOn_norm_sq (convex_closedBall 0 2))
  have hlsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro c
    cases c using EReal.rec with
    | bot => convert isClosed_empty; ext x; simp [hbot x]
    | top => convert isClosed_univ; ext x; simp
    | coe r =>
      have hset : f ⁻¹' Set.Iic (r : EReal) =
          Metric.closedBall 0 2 ∩ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ r} := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff,
          Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq, f]
        by_cases hx : ‖x‖ ≤ 2
        · simp only [hx, ↓reduceIte, true_and]; exact EReal.coe_le_coe_iff
        · simp [hx]
      rw [hset]; exact Metric.isClosed_closedBall.inter (isClosed_le (by fun_prop) continuous_const)
  have htr : Mᴴ * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have heig : ∀ k : Fin 2, (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin)
        (EuclideanSpace.basisFun (Fin 2) ℂ k) =
        ((1 : ℝ) : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ k := fun k ↦ by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show Mᴴ.toEuclideanLin (M.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℂ k)) =
        (Mᴴ * M).toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℂ k) by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply],
      htr]
    ext i; simp [Matrix.toEuclideanLin]
  have hsing : singularValuesVecK M = WithLp.toLp 2 ![1, 1] := by
    ext k
    have hsq :=
      M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        (EuclideanSpace.basisFun (Fin 2) ℂ) (fun _ _ _ ↦ le_rfl) heig k
    have hsq' : (M.toEuclideanLin.singularValues k) ^ 2 = 1 := hsq
    have hk : singularValuesVecK M k = 1 := by
      rw [singularValuesVecK_apply]; nlinarith [M.toEuclideanLin.singularValues_nonneg k]
    fin_cases k
    · exact hk
    · exact hk
  have hval : (f ∘ singularValuesVecK) M = (2 : EReal) := by
    have hnorm : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
    have hnorm_le : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ ≤ 2 := by nlinarith
    have hsing' : (singularValuesVecK M : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 1] :=
      hsing
    have hM : f (singularValuesVecK M) = (2 : EReal) := by
      rw [hsing']; dsimp [f]; rw [ite_eq_left_iff.2 fun h ↦ absurd hnorm_le h, hnorm]; norm_cast
    exact hM
  have hcl := (convex_and_lowerSemicontinuous_comp_singularValuesVec_iff_paper
    (m := Fin 2) (n := Fin 2) hsym hbot).2 ⟨hconv, hlsc⟩
  exact ⟨hsym, hbot, hcl.1, hcl.2, hsing, hval⟩

end
end Papers.arxiv_2410_00169
