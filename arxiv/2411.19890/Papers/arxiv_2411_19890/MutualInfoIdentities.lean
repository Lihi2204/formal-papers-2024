module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.FlaggedChannels

import PaperLib.InformationTheory.QuantumEntropy.Bipartite
import TauCeti.Analysis.Matrix.Entropy

/-!
# Mutual Information Identities for Classical-Quantum States and Flagged Mixtures

Establishes the block-diagonal entropy and mutual-information identities used in Sections 6 and 7:
- `cfc_blockDiag_sum`, `vonNeumannEntropy_cqState`, and the Holevo identity
  `quantumMutualInfo_cqState_eq_sum_relativeEntropy`.
- Additivity of quantum mutual information under flagged mixtures
  (`quantumMutualInfo_flaggedSum_tensorId`, `quantumMutualInfo_flaggedMixture_tensorId`).
- Relative-expansion and contraction bounds on classical-quantum mutual information
  (`quantumMutualInfo_cqState_le_of_relExpansion`, `quantumMutualInfo_cqState_le_of_contraction`).
-/

public section

namespace Papers.arxiv_2411_19890

open scoped ENNReal Matrix Kronecker ComplexOrder
open InformationTheory

section MutualInfoIdentities

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma partialTraceRight_tensorId {v m k : Type*} [Fintype v] [DecidableEq v]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (M : QuantumChannel m k) (ρ : Matrix (v × m) (v × m) ℂ) :
    (M.tensorId v ρ).partialTraceRight = ρ.partialTraceRight := by
  ext x y
  rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply]
  have htr := M.map_trace (Matrix.of fun i j ↦ ρ (x, i) (y, j))
  simpa [Matrix.trace, QuantumChannel.tensorId_apply] using htr

private lemma partialTraceLeft_tensorId {v m k : Type*} [Fintype v] [DecidableEq v]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (M : QuantumChannel m k) (ρ : Matrix (v × m) (v × m) ℂ) :
    (M.tensorId v ρ).partialTraceLeft = M ρ.partialTraceLeft := by
  ext a b
  rw [Matrix.partialTraceLeft_apply]
  have hsum : ∑ x : v, M.toLinearMap (Matrix.of fun i j ↦ ρ (x, i) (x, j)) a b =
      M.toLinearMap (∑ x : v, Matrix.of fun i j ↦ ρ (x, i) (x, j)) a b := by
    rw [map_sum, Matrix.sum_apply]
  have hblk : (∑ x : v, Matrix.of fun i j ↦ ρ (x, i) (x, j)) = ρ.partialTraceLeft := by
    ext i j; simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  simpa [QuantumChannel.tensorId_apply, hblk] using hsum

/-- Functional calculus on a block-diagonal sum `∑ x, E_{xx} ⊗ A x` acts blockwise. -/
theorem cfc_blockDiag_sum {χ m : Type*} [Fintype χ] [DecidableEq χ]
    [Fintype m] [DecidableEq m] {A : χ → Matrix m m ℂ} (hA : ∀ x, (A x).IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (∑ x : χ, Matrix.single x x (1 : ℂ) ⊗ₖ A x) =
      ∑ x : χ, Matrix.single x x (1 : ℂ) ⊗ₖ cfc f (A x) := by
  set M : Matrix (χ × m) (χ × m) ℂ := ∑ x : χ, Matrix.single x x (1 : ℂ) ⊗ₖ A x
  have hM_apply (a b : χ × m) : M a b = if a.1 = b.1 then A a.1 a.2 b.2 else 0 := by
    simp only [M, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hab : a.1 = b.1
    · simp only [hab, ↓reduceIte]
      rw [Finset.sum_eq_single b.1 (fun x _ hxb ↦ by simp [hxb]) (by simp)]; simp
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hax : a.1 = x
        · subst hax; simp [hab]
        · simp [Ne.symm hax]
  have hM : M.IsHermitian := by
    ext a b; rw [Matrix.conjTranspose_apply, hM_apply, hM_apply]
    by_cases hab : a.1 = b.1
    · simp [hab, (hA b.1).apply]
    · simp [hab, Ne.symm hab]
  let v (x : χ) (k : m) : EuclideanSpace ℂ (χ × m) :=
    WithLp.toLp 2 fun q : χ × m ↦ if q.1 = x then (hA x).eigenvectorBasis k q.2 else 0
  have hv_eig (x : χ) (k : m) :
      M.toEuclideanLin (v x k) = ((hA x).eigenvalues k : ℂ) • v x k := by
    ext ⟨y, i⟩
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, hM_apply, v, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [Ne.symm hzy]) (by simp)]
      have heig := congrFun ((hA y).mulVec_eigenvectorBasis k) i
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using heig
    · simp only [hyx, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases hyz : y = z
        · subst hyz; simp [hyx]
        · simp [hyz]
  have hspan : Submodule.span ℂ (Set.range fun p : χ × m ↦ v p.1 p.2) = ⊤ := by
    refine top_le_iff.mp fun w _ ↦ ?_
    have hw : w = ∑ x : χ, ∑ k : m, (@inner ℂ _ _ (v x k) w) • v x k := by
      ext ⟨y, i⟩
      have hwy := congrArg (fun u : EuclideanSpace ℂ m ↦ u i)
        ((hA y).eigenvectorBasis.sum_repr' (WithLp.toLp 2 fun j : m ↦ w (y, j))).symm
      rw [WithLp.ofLp_sum] at hwy
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hwy
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single y (fun x _ hxy ↦ by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [v, Ne.symm hxy]) (by simp)]
      rw [WithLp.ofLp_sum, Finset.sum_apply, hwy]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinn : @inner ℂ _ _ (v y k) w =
          @inner ℂ _ _ ((hA y).eigenvectorBasis k) (WithLp.toLp 2 fun j : m ↦ w (y, j)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, v,
          Pi.star_apply]
        rw [Finset.sum_eq_single y (fun z _ hzy ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hzy])
          (by simp)]
        simp
      simp [v, hinn]
    rw [hw]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x, k), rfl⟩)
  refine Matrix.toEuclideanLin.injective (LinearMap.ext_on_range hspan fun ⟨x, k⟩ ↦ ?_)
  rw [hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hv_eig x k)]
  ext ⟨y, i⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    v, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single y (fun z _ hzy ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hzy])
      (by simp)]
    have heig0 : (A y).toEuclideanLin ((hA y).eigenvectorBasis k) =
        ((hA y).eigenvalues k : ℂ) • (hA y).eigenvectorBasis k := by
      ext j; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrFun ((hA y).mulVec_eigenvectorBasis k) j
    have heig := congrArg (fun u : EuclideanSpace ℂ m ↦ u i)
      ((hA y).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig0)
    have hdiag (j : m) : (∑ z : χ, (if z = y ∧ z = y then (1 : ℂ) else 0) * cfc f (A z) i j) =
        cfc f (A y) i j := by
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy]) (by simp)]; simp
    simp_rw [hdiag]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using heig.symm
  · simp only [hyx, ↓reduceIte, mul_zero]
    exact (Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases hzx : z = x
      · subst hzx
        have h0 : ∑ u : χ, (if u = y ∧ u = z then (1 : ℂ) else 0) * cfc f (A u) i j = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            by_cases huy : u = y
            · subst huy; simp [hyx]
            · simp [huy]
        rw [h0, zero_mul]
      · simp [hzx]).symm

/-- Von Neumann entropy of a classical-quantum state `cqState p ρ`. -/
theorem vonNeumannEntropy_cqState {χ m : Type*} [Fintype χ] [DecidableEq χ]
    [Fintype m] [DecidableEq m] {p : χ → ℝ} {ρ : χ → Matrix m m ℂ}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqState p ρ).vonNeumannEntropy =
      ∑ x : χ, (p x * (ρ x).vonNeumannEntropy + Real.negMulLog (p x)) := by
  have heq : cqState p ρ = ∑ x : χ, Matrix.single x x (1 : ℂ) ⊗ₖ (p x • ρ x) := by
    rw [cqState_def]; exact Finset.sum_congr rfl fun x _ ↦ (Matrix.kronecker_smul _ _ _).symm
  rw [heq, Matrix.vonNeumannEntropy_def,
    cfc_blockDiag_sum (fun x ↦ isHermitian_smul_real (hρ x).isHermitian (p x)),
    Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have htr1 : (Matrix.single x x (1 : ℂ)).trace = 1 := by simp [Matrix.trace]
  rw [Matrix.trace_kronecker, htr1, one_mul, ← Matrix.vonNeumannEntropy_def,
    (hρ x).isHermitian.vonNeumannEntropy_smul (p x), (hρ x).trace]
  simp

/-- **Holevo identity**: the quantum mutual information of `cqState p ρ` equals the
probability-weighted sum of relative entropies $D(\rho_x \| \bar\rho)$. -/
theorem quantumMutualInfo_cqState_eq_sum_relativeEntropy {χ m : Type*}
    [Fintype χ] [DecidableEq χ] [Fintype m] [DecidableEq m]
    {p : χ → ℝ} {ρ : χ → Matrix m m ℂ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqState p ρ).quantumMutualInfo =
      ∑ x : χ, p x * (Matrix.relativeEntropy (ρ x) (∑ y : χ, p y • ρ y)).toReal := by
  set σ : Matrix m m ℂ := ∑ y : χ, p y • ρ y
  have hσ_dm : σ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.posSemidef_sum Finset.univ fun y _ ↦ (hρ y).posSemidef.smul (hp y), ?_⟩
    simp only [σ, Matrix.trace_sum, Matrix.trace_smul, (hρ _).trace, Complex.real_smul, mul_one]
    exact_mod_cast hsum
  have hptr : (cqState p ρ).partialTraceRight = Matrix.diagonal fun x : χ ↦ (p x : ℂ) := by
    ext x y
    rw [Matrix.partialTraceRight_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [cqState_apply, ↓reduceIte, Matrix.diagonal_apply_eq, ← Finset.mul_sum]
      simpa [Matrix.trace] using congrArg ((p x : ℂ) * ·) (hρ x).trace
    · simp [cqState_apply, hxy]
  have hptl : (cqState p ρ).partialTraceLeft = σ := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, cqState_apply, σ, Matrix.sum_apply, Complex.real_smul]
  have hent_diag : (Matrix.diagonal fun x : χ ↦ (p x : ℂ)).vonNeumannEntropy =
      ∑ x : χ, Real.negMulLog (p x) := by
    rw [Matrix.vonNeumannEntropy_def]
    have hcfc : cfc Real.negMulLog (Matrix.diagonal fun x : χ ↦ (p x : ℂ)) =
        Matrix.diagonal fun x : χ ↦ (Real.negMulLog (p x) : ℂ) := by
      refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun χ ℂ).toBasis.ext fun x ↦ ?_)
      have hH : (Matrix.diagonal fun y : χ ↦ (p y : ℂ)).IsHermitian := by
        ext a b; by_cases hab : a = b <;> simp [hab, Matrix.conjTranspose_apply, eq_comm]
      have heig : (Matrix.diagonal fun y : χ ↦ (p y : ℂ)).toEuclideanLin
          (EuclideanSpace.basisFun χ ℂ x) = (p x : ℂ) • EuclideanSpace.basisFun χ ℂ x := by
        ext y; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
          eq_comm]
      simp only [OrthonormalBasis.coe_toBasis]
      rw [hH.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig]
      ext y; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
        eq_comm]
    rw [hcfc, Matrix.trace_diagonal, map_sum]; simp
  have hker (x : χ) (hpx : 0 < p x) :
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hsum0 : ∑ y : χ, p y • (star v ⬝ᵥ ρ y *ᵥ v) = 0 := by
      have : star v ⬝ᵥ σ *ᵥ v = 0 := by rw [hv, dotProduct_zero]
      simpa [σ, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul] using this
    have hre0 : ∑ y : χ, p y * (star v ⬝ᵥ ρ y *ᵥ v).re = 0 := by
      simpa [Complex.real_smul] using congrArg Complex.re hsum0
    have hterm_nn (y : χ) : 0 ≤ p y * (star v ⬝ᵥ ρ y *ᵥ v).re :=
      mul_nonneg (hp y) (Complex.nonneg_iff.mp ((hρ y).posSemidef.dotProduct_mulVec_nonneg v)).1
    have hterm0 : p x * (star v ⬝ᵥ ρ x *ᵥ v).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y).mp hre0 x (Finset.mem_univ x)
    have hq0 : star v ⬝ᵥ ρ x *ᵥ v = 0 :=
      Complex.ext ((mul_eq_zero.mp hterm0).resolve_left hpx.ne')
        (Complex.nonneg_iff.mp ((hρ x).posSemidef.dotProduct_mulVec_nonneg v)).2.symm
    exact (hρ x).posSemidef.dotProduct_mulVec_zero_iff.mp hq0
  have hterm (x : χ) : p x * (Matrix.relativeEntropy (ρ x) σ).toReal =
      -p x * (ρ x).vonNeumannEntropy - RCLike.re ((p x • ρ x) * cfc Real.log σ).trace := by
    rcases (hp x).eq_or_lt with hpx0 | hpx
    · rw [← hpx0]; simp
    · rw [(hρ x).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker x hpx),
        EReal.toReal_coe, Matrix.smul_mul, Matrix.trace_smul]
      simp only [RCLike.re_eq_complex_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
  rw [Matrix.quantumMutualInfo_def, hptr, hptl, hent_diag, vonNeumannEntropy_cqState hρ]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hσ_ent : σ.vonNeumannEntropy = -RCLike.re (σ * cfc Real.log σ).trace :=
    hσ_dm.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hneg : ∑ x : χ, -p x * (ρ x).vonNeumannEntropy =
      -(∑ x : χ, p x * (ρ x).vonNeumannEntropy) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hneg, hσ_ent]; ring

/-- Von Neumann entropy of a `Sum`-block-diagonal matrix `p • A₁ ⊕ (1 - p) • A₂`. -/
theorem vonNeumannEntropy_sumBlock {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {p : ℝ} {A₁ : Matrix n₁ n₁ ℂ} {A₂ : Matrix n₂ n₂ ℂ}
    (hA₁ : A₁.IsDensityMatrix) (hA₂ : A₂.IsDensityMatrix) :
    (Matrix.of fun a b : n₁ ⊕ n₂ ↦
        match a, b with
        | Sum.inl i, Sum.inl j => (p : ℂ) * A₁ i j
        | Sum.inr i, Sum.inr j => ((1 - p : ℝ) : ℂ) * A₂ i j
        | _, _ => 0).vonNeumannEntropy =
      p * A₁.vonNeumannEntropy + (1 - p) * A₂.vonNeumannEntropy +
        Real.negMulLog p + Real.negMulLog (1 - p) := by
  set M : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.of fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inl j => (p : ℂ) * A₁ i j
    | Sum.inr i, Sum.inr j => ((1 - p : ℝ) : ℂ) * A₂ i j
    | _, _ => 0
  have hM : M.IsHermitian := by
    ext a b
    cases a <;> cases b <;>
      simp [M, Matrix.conjTranspose_apply, hA₁.isHermitian.apply, hA₂.isHermitian.apply]
  have hcfc : cfc Real.negMulLog M = Matrix.of fun a b : n₁ ⊕ n₂ ↦
      match a, b with
      | Sum.inl i, Sum.inl j => cfc Real.negMulLog (p • A₁) i j
      | Sum.inr i, Sum.inr j => cfc Real.negMulLog ((1 - p) • A₂) i j
      | _, _ => 0 := by
    have hH₁ : (p • A₁).IsHermitian := isHermitian_smul_real hA₁.isHermitian p
    have hH₂ : ((1 - p) • A₂).IsHermitian := isHermitian_smul_real hA₂.isHermitian (1 - p)
    let v : n₁ ⊕ n₂ → EuclideanSpace ℂ (n₁ ⊕ n₂) := fun q ↦
      match q with
      | Sum.inl k =>
        WithLp.toLp 2 fun x ↦ match x with | Sum.inl i => hH₁.eigenvectorBasis k i | _ => 0
      | Sum.inr k =>
        WithLp.toLp 2 fun x ↦ match x with | Sum.inr i => hH₂.eigenvectorBasis k i | _ => 0
    let lam : n₁ ⊕ n₂ → ℝ := fun q ↦
      match q with | Sum.inl k => hH₁.eigenvalues k | Sum.inr k => hH₂.eigenvalues k
    have hv_eig : ∀ q : n₁ ⊕ n₂, M.toEuclideanLin (v q) = (lam q : ℂ) • v q := by
      rintro (k | k)
      · ext (i | i)
        · have heig := congrFun (hH₁.mulVec_eigenvectorBasis k) i
          simpa [M, v, lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Complex.real_smul] using heig
        · simp [M, v, lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type]
      · ext (i | i)
        · simp [M, v, lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type]
        · have heig := congrFun (hH₂.mulVec_eigenvectorBasis k) i
          simpa [M, v, lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Complex.real_smul] using heig
    have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
      refine top_le_iff.mp fun w _ ↦ ?_
      have hw : w = (∑ k : n₁, (@inner ℂ _ _ (v (Sum.inl k)) w) • v (Sum.inl k)) +
          ∑ k : n₂, (@inner ℂ _ _ (v (Sum.inr k)) w) • v (Sum.inr k) := by
        ext (i | i)
        · have h1 := congrArg (fun u : EuclideanSpace ℂ n₁ ↦ u i)
            (hH₁.eigenvectorBasis.sum_repr' (WithLp.toLp 2 fun j : n₁ ↦ w (Sum.inl j))).symm
          rw [WithLp.ofLp_sum] at h1
          simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
          rw [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
          have h0 :
              ∑ k : n₂, (@inner ℂ _ _ (v (Sum.inr k)) w • v (Sum.inr k)).ofLp (Sum.inl i) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [v]
          rw [h0, add_zero, h1]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinn : @inner ℂ _ _ (v (Sum.inl k)) w =
              @inner ℂ _ _ (hH₁.eigenvectorBasis k) (WithLp.toLp 2 fun j : n₁ ↦ w (Sum.inl j)) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, v]
          simp [v, hinn]
        · have h2 := congrArg (fun u : EuclideanSpace ℂ n₂ ↦ u i)
            (hH₂.eigenvectorBasis.sum_repr' (WithLp.toLp 2 fun j : n₂ ↦ w (Sum.inr j))).symm
          rw [WithLp.ofLp_sum] at h2
          simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h2
          rw [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
          have h0 :
              ∑ k : n₁, (@inner ℂ _ _ (v (Sum.inl k)) w • v (Sum.inl k)).ofLp (Sum.inr i) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [v]
          rw [h0, zero_add, h2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinn : @inner ℂ _ _ (v (Sum.inr k)) w =
              @inner ℂ _ _ (hH₂.eigenvectorBasis k) (WithLp.toLp 2 fun j : n₂ ↦ w (Sum.inr j)) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, v]
          simp [v, hinn]
      rw [hw]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩))
        (Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩))
    refine Matrix.toEuclideanLin.injective (LinearMap.ext_on_range hspan fun q ↦ ?_)
    rw [hM.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog (hv_eig q)]
    cases q with
    | inl k =>
      ext (i | i)
      · have heig0 : (p • A₁).toEuclideanLin (hH₁.eigenvectorBasis k) =
            (lam (Sum.inl k) : ℂ) • hH₁.eigenvectorBasis k := by
          ext j; simpa [lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
            congrFun (hH₁.mulVec_eigenvectorBasis k) j
        have heig := congrArg (fun u : EuclideanSpace ℂ n₁ ↦ u i)
          (hH₁.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog
            (μ := lam (Sum.inl k)) heig0)
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul] at heig
        simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Matrix.of_apply,
          mul_zero, Finset.sum_const_zero, add_zero]
        exact heig.symm
      · simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
    | inr k =>
      ext (i | i)
      · simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type]
      · have heig0 : ((1 - p) • A₂).toEuclideanLin (hH₂.eigenvectorBasis k) =
            (lam (Sum.inr k) : ℂ) • hH₂.eigenvectorBasis k := by
          ext j; simpa [lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
            congrFun (hH₂.mulVec_eigenvectorBasis k) j
        have heig := congrArg (fun u : EuclideanSpace ℂ n₂ ↦ u i)
          (hH₂.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog
            (μ := lam (Sum.inr k)) heig0)
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul] at heig
        simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Matrix.of_apply,
          mul_zero, Finset.sum_const_zero, zero_add]
        exact heig.symm
  change M.vonNeumannEntropy = _
  rw [Matrix.vonNeumannEntropy_def, hcfc]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.of_apply, map_add]
  have ht1 : RCLike.re (∑ i : n₁, cfc Real.negMulLog (p • A₁) i i) =
      (p • A₁).vonNeumannEntropy := by rw [Matrix.vonNeumannEntropy_def]; rfl
  have ht2 : RCLike.re (∑ j : n₂, cfc Real.negMulLog ((1 - p) • A₂) j j) =
      ((1 - p) • A₂).vonNeumannEntropy := by rw [Matrix.vonNeumannEntropy_def]; rfl
  rw [ht1, ht2, hA₁.isHermitian.vonNeumannEntropy_smul p,
    hA₂.isHermitian.vonNeumannEntropy_smul (1 - p), hA₁.trace, hA₂.trace]
  simp; ring

/-- **Additivity of quantum mutual information under flagged direct-sum mixtures**
(`Final.tex:1548`): for any bipartite density matrix $\rho_{VA}$,
$I(V; B) = p I(V; B_1) + (1 - p) I(V; B_2)$. -/
theorem quantumMutualInfo_flaggedSum_tensorId {v m n₁ n₂ : Type*}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N₁ : QuantumChannel m n₁) (N₂ : QuantumChannel m n₂)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).quantumMutualInfo =
      p * (N₁.tensorId v ρ).quantumMutualInfo +
        (1 - p) * (N₂.tensorId v ρ).quantumMutualInfo := by
  let e : (v × n₁) ⊕ (v × n₂) ≃ v × (n₁ ⊕ n₂) := (Equiv.prodSumDistrib v n₁ n₂).symm
  have hsub_ent : ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).vonNeumannEntropy =
      (((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).submatrix e e).vonNeumannEntropy := by
    let U : Matrix ((v × n₁) ⊕ (v × n₂)) (v × (n₁ ⊕ n₂)) ℂ :=
      Matrix.of fun a b ↦ if e a = b then 1 else 0
    have hU : Uᴴ * U = 1 := by
      ext x y
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm x) (fun a _ ha ↦ by
        simp [show e a ≠ x from fun h ↦ ha (e.injective (by simp [h]))]) (by simp)]
      simp [e.apply_symm_apply]
    have hconj : ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).submatrix e e =
        U * ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ) * Uᴴ := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (e b) (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
      rw [Finset.sum_eq_single (e a) (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
      simp
    rw [hconj]
    have hdm := ((flaggedSumChannel p hp N₁ N₂).tensorId v).map_isDensityMatrix hρ
    exact (hdm.isHermitian.vonNeumannEntropy_isometry_conj hU).symm
  have hsub_eq : ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).submatrix e e =
      Matrix.of fun a b : (v × n₁) ⊕ (v × n₂) ↦
        match a, b with
        | Sum.inl p₁, Sum.inl q₁ => (p : ℂ) * (N₁.tensorId v ρ) p₁ q₁
        | Sum.inr p₂, Sum.inr q₂ => ((1 - p : ℝ) : ℂ) * (N₂.tensorId v ρ) p₂ q₂
        | _, _ => 0 := by
    ext (⟨x, i⟩ | ⟨x, i⟩) (⟨y, j⟩ | ⟨y, j⟩) <;>
      simp [e, Equiv.prodSumDistrib, QuantumChannel.tensorId_apply, flaggedSumChannel_apply]
  have hB_eq : flaggedSumChannel p hp N₁ N₂ ρ.partialTraceLeft =
      Matrix.of fun a b : n₁ ⊕ n₂ ↦
        match a, b with
        | Sum.inl i, Sum.inl j => (p : ℂ) * (N₁ ρ.partialTraceLeft) i j
        | Sum.inr i, Sum.inr j => ((1 - p : ℝ) : ℂ) * (N₂ ρ.partialTraceLeft) i j
        | _, _ => 0 := by
    ext a b; exact flaggedSumChannel_apply p hp N₁ N₂ ρ.partialTraceLeft a b
  have hEntB : (flaggedSumChannel p hp N₁ N₂ ρ.partialTraceLeft).vonNeumannEntropy =
      p * (N₁ ρ.partialTraceLeft).vonNeumannEntropy +
        (1 - p) * (N₂ ρ.partialTraceLeft).vonNeumannEntropy +
        Real.negMulLog p + Real.negMulLog (1 - p) := by
    rw [hB_eq]
    exact vonNeumannEntropy_sumBlock (p := p) (N₁.map_isDensityMatrix hρ.partialTraceLeft)
      (N₂.map_isDensityMatrix hρ.partialTraceLeft)
  have hEntVB : ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).vonNeumannEntropy =
      p * (N₁.tensorId v ρ).vonNeumannEntropy +
        (1 - p) * (N₂.tensorId v ρ).vonNeumannEntropy +
        Real.negMulLog p + Real.negMulLog (1 - p) := by
    rw [hsub_ent, hsub_eq]
    convert vonNeumannEntropy_sumBlock (p := p) ((N₁.tensorId v).map_isDensityMatrix hρ)
      ((N₂.tensorId v).map_isDensityMatrix hρ)
    rename_i a b; cases a <;> cases b <;> rfl
  rw [Matrix.quantumMutualInfo_def, Matrix.quantumMutualInfo_def, Matrix.quantumMutualInfo_def,
    partialTraceRight_tensorId, partialTraceRight_tensorId, partialTraceRight_tensorId,
    partialTraceLeft_tensorId, partialTraceLeft_tensorId, partialTraceLeft_tensorId,
    hEntB, hEntVB]
  ring

/-- Additivity of quantum mutual information for `QuantumChannel.flaggedMixture`. -/
theorem quantumMutualInfo_flaggedMixture_tensorId {v m n : Type*}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (N₁ N₂ : QuantumChannel m n)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    ((QuantumChannel.flaggedMixture p hp N₁ N₂).tensorId v ρ).quantumMutualInfo =
      p * (N₁.tensorId v ρ).quantumMutualInfo +
        (1 - p) * (N₂.tensorId v ρ).quantumMutualInfo := by
  let e : n ⊕ n ≃ Fin 2 × n :=
    { toFun := fun s ↦ match s with | Sum.inl i => (0, i) | Sum.inr i => (1, i)
      invFun := fun q ↦ if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> rfl }
  let U : Matrix (Fin 2 × n) (n ⊕ n) ℂ := Matrix.of fun a b ↦ if e b = a then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext x y
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e x) (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : e y ≠ e x := fun h ↦ hxy (e.injective h.symm)
      simp [hxy, hne]
  have hch : QuantumChannel.flaggedMixture p hp N₁ N₂ =
      (QuantumChannel.ofIsometry U hU).comp (flaggedSumChannel p hp N₁ N₂) := by
    ext X ⟨a, i⟩ ⟨b, j⟩
    rw [QuantumChannel.flaggedMixture_apply, QuantumChannel.comp_apply,
      QuantumChannel.ofIsometry_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    have hsum1 (k : n ⊕ n) :
        (∑ l : n ⊕ n, (if e l = (a, i) then (1 : ℂ) else 0) * flaggedSumChannel p hp N₁ N₂ X l k) =
          flaggedSumChannel p hp N₁ N₂ X (e.symm (a, i)) k := by
      rw [Finset.sum_eq_single (e.symm (a, i)) (fun l _ hl ↦ by
        simp [show e l ≠ (a, i) from fun h ↦ hl (e.injective (by simp [h]))]) (by simp)]
      simp [e.apply_symm_apply]
    simp_rw [hsum1]
    rw [Finset.sum_eq_single (e.symm (b, j)) (fun k _ hk ↦ by
      simp [show e k ≠ (b, j) from fun h ↦ hk (e.injective (by simp [h]))]) (by simp)]
    simp only [e.apply_symm_apply, ↓reduceIte, star_one, mul_one]
    fin_cases a <;> fin_cases b <;> simp [e, flaggedSumChannel_apply, Complex.real_smul]
  have hmi_eq : ((QuantumChannel.flaggedMixture p hp N₁ N₂).tensorId v ρ).quantumMutualInfo =
      ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).quantumMutualInfo := by
    rw [hch]
    have hten : (((QuantumChannel.ofIsometry U hU).comp
        (flaggedSumChannel p hp N₁ N₂)).tensorId v ρ) =
        ((1 : Matrix v v ℂ) ⊗ₖ U) * ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ) *
          ((1 : Matrix v v ℂ) ⊗ₖ U)ᴴ := by
      ext ⟨x, a⟩ ⟨y, b⟩
      simp only [QuantumChannel.tensorId_apply, QuantumChannel.comp_apply,
        QuantumChannel.ofIsometry_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y (fun z _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [Ne.symm hz]) (by simp)]
      simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single x (fun z _ hz ↦ Finset.sum_eq_zero fun l _ ↦ by
        simp [Ne.symm hz]) (by simp)]
      simp
    have hIU : ((1 : Matrix v v ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix v v ℂ) ⊗ₖ U) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
        one_mul, hU, Matrix.one_kronecker_one]
    have hptl : (((QuantumChannel.ofIsometry U hU).comp
        (flaggedSumChannel p hp N₁ N₂)).tensorId v ρ).partialTraceLeft =
        U * ((flaggedSumChannel p hp N₁ N₂).tensorId v ρ).partialTraceLeft * Uᴴ := by
      rw [partialTraceLeft_tensorId, partialTraceLeft_tensorId, QuantumChannel.comp_apply,
        QuantumChannel.ofIsometry_apply]
    have hdm_sum := ((flaggedSumChannel p hp N₁ N₂).tensorId v).map_isDensityMatrix hρ
    rw [Matrix.quantumMutualInfo_def, Matrix.quantumMutualInfo_def,
      partialTraceRight_tensorId, partialTraceRight_tensorId, hptl, hten,
      hdm_sum.partialTraceLeft.isHermitian.vonNeumannEntropy_isometry_conj hU,
      hdm_sum.isHermitian.vonNeumannEntropy_isometry_conj hIU]
  rw [hmi_eq, quantumMutualInfo_flaggedSum_tensorId hp N₁ N₂ hρ]

/-- Relative entropy inequality implies mutual-information inequality on every cq-state
(`[HRS22, Proposition 2.3]`, `Final.tex:1558`). -/
theorem quantumMutualInfo_cqState_le_of_relExpansion {χ m n₁ n₂ : Type*}
    [Fintype χ] [DecidableEq χ] [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c : ℝ} (hc : 0 ≤ c) (hη : ENNReal.ofReal c ≤ relExpansionCoeff N M)
    {p : χ → ℝ} {ρ : χ → Matrix m m ℂ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    c * (M.tensorId χ (cqState p ρ)).quantumMutualInfo ≤
      (N.tensorId χ (cqState p ρ)).quantumMutualInfo := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_mul]
    exact ((N.tensorId χ).map_isDensityMatrix
      (isDensityMatrix_cqState hp hsum hρ)).quantumMutualInfo_nonneg
  rw [tensorId_cqState, tensorId_cqState,
    quantumMutualInfo_cqState_eq_sum_relativeEntropy hp hsum (fun x ↦ M.map_isDensityMatrix (hρ x)),
    quantumMutualInfo_cqState_eq_sum_relativeEntropy hp hsum (fun x ↦ N.map_isDensityMatrix (hρ x)),
    Finset.mul_sum]
  set σ : Matrix m m ℂ := ∑ y : χ, p y • ρ y
  have hσ_dm : σ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.posSemidef_sum Finset.univ fun y _ ↦ (hρ y).posSemidef.smul (hp y), ?_⟩
    simp only [σ, Matrix.trace_sum, Matrix.trace_smul, (hρ _).trace, Complex.real_smul, mul_one]
    exact_mod_cast hsum
  have hsmul_m (r : ℝ) (X : Matrix m m ℂ) : r • X = (r : ℂ) • X := by
    ext i j; simp [Complex.real_smul]
  have hsmul_n₁ (r : ℝ) (X : Matrix n₁ n₁ ℂ) : r • X = (r : ℂ) • X := by
    ext i j; simp [Complex.real_smul]
  have hsmul_n₂ (r : ℝ) (X : Matrix n₂ n₂ ℂ) : r • X = (r : ℂ) • X := by
    ext i j; simp [Complex.real_smul]
  have hMσ : ∑ y : χ, p y • M (ρ y) = M σ := by
    change ∑ y : χ, p y • M.toLinearMap (ρ y) = M.toLinearMap (∑ y : χ, p y • ρ y)
    rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsmul_n₂, hsmul_m, map_smul]
  have hNσ : ∑ y : χ, p y • N (ρ y) = N σ := by
    change ∑ y : χ, p y • N.toLinearMap (ρ y) = N.toLinearMap (∑ y : χ, p y • ρ y)
    rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsmul_n₁, hsmul_m, map_smul]
  rw [hMσ, hNσ]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases (hp x).eq_or_lt with hpx0 | hpx
  · rw [← hpx0]; simp
  · have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρ x).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have hre0 : ∑ y : χ, p y * (star v ⬝ᵥ ρ y *ᵥ v).re = 0 := by
        have hsum0 : ∑ y : χ, p y • (star v ⬝ᵥ ρ y *ᵥ v) = 0 := by
          have : star v ⬝ᵥ σ *ᵥ v = 0 := by rw [hv, dotProduct_zero]
          simpa [σ, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]
            using this
        simpa [Complex.real_smul] using congrArg Complex.re hsum0
      have hterm0 : p x * (star v ⬝ᵥ ρ x *ᵥ v).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
          mul_nonneg (hp y)
            (Complex.nonneg_iff.mp ((hρ y).posSemidef.dotProduct_mulVec_nonneg v)).1).mp
          hre0 x (Finset.mem_univ x)
      exact (hρ x).posSemidef.dotProduct_mulVec_zero_iff.mp (Complex.ext
        ((mul_eq_zero.mp hterm0).resolve_left hpx.ne')
        (Complex.nonneg_iff.mp ((hρ x).posSemidef.dotProduct_mulVec_nonneg v)).2.symm)
    have hrel := (le_relExpansionCoeff_iff N M hc_pos).mp hη (ρ x) σ (hρ x) hσ_dm hker
    have hMfin : Matrix.relativeEntropy (M (ρ x)) (M σ) ≠ ⊤ :=
      mt Matrix.relativeEntropy_eq_top_iff.mp
        (not_not.mpr (M.ker_le_map (hρ x).posSemidef hσ_dm.posSemidef hker))
    have hNfin : Matrix.relativeEntropy (N (ρ x)) (N σ) ≠ ⊤ :=
      mt Matrix.relativeEntropy_eq_top_iff.mp
        (not_not.mpr (N.ker_le_map (hρ x).posSemidef hσ_dm.posSemidef hker))
    have hMnn : 0 ≤ Matrix.relativeEntropy (M (ρ x)) (M σ) :=
      (M.map_isDensityMatrix (hρ x)).posSemidef.relativeEntropy_nonneg
        (M.map_isDensityMatrix hσ_dm).posSemidef
        ((M.map_isDensityMatrix (hρ x)).trace.trans (M.map_isDensityMatrix hσ_dm).trace.symm)
    have hNnn : 0 ≤ Matrix.relativeEntropy (N (ρ x)) (N σ) :=
      (N.map_isDensityMatrix (hρ x)).posSemidef.relativeEntropy_nonneg
        (N.map_isDensityMatrix hσ_dm).posSemidef
        ((N.map_isDensityMatrix (hρ x)).trace.trans (N.map_isDensityMatrix hσ_dm).trace.symm)
    have hreal : c * (Matrix.relativeEntropy (M (ρ x)) (M σ)).toReal ≤
        (Matrix.relativeEntropy (N (ρ x)) (N σ)).toReal := by
      have hMcoe := EReal.coe_toReal hMfin (ne_bot_of_le_ne_bot (by simp) hMnn)
      have hNcoe := EReal.coe_toReal hNfin (ne_bot_of_le_ne_bot (by simp) hNnn)
      rw [← hMcoe, ← hNcoe, EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le, ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at hrel
      exact hrel
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hreal (hp x)

/-- Relative contraction inequality implies mutual-information contraction on every cq-state
(`Final.tex:1560`). -/
theorem quantumMutualInfo_cqState_le_of_contraction {χ m n : Type*}
    [Fintype χ] [DecidableEq χ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : QuantumChannel m n) {c : ℝ} (hc : 0 < c)
    (hη : contractionCoeff D ≤ ENNReal.ofReal c)
    {p : χ → ℝ} {ρ : χ → Matrix m m ℂ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (D.tensorId χ (cqState p ρ)).quantumMutualInfo ≤
      c * (cqState p ρ).quantumMutualInfo := by
  have hinv : ENNReal.ofReal c⁻¹ ≤ relExpansionCoeff (QuantumChannel.id m) D := by
    rw [relExpansionCoeff_eq_inv_relContractionCoeff, ← contractionCoeff_def,
      ENNReal.ofReal_inv_of_pos hc]
    exact ENNReal.inv_le_inv.mpr hη
  have h1 := quantumMutualInfo_cqState_le_of_relExpansion (QuantumChannel.id m) D
    (inv_nonneg.mpr hc.le) hinv hp hsum hρ
  have hid : (QuantumChannel.id m).tensorId χ (cqState p ρ) = cqState p ρ := by
    rw [tensorId_cqState]; simp
  rw [hid] at h1
  have := mul_le_mul_of_nonneg_left h1 hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

end MutualInfoIdentities

end Papers.arxiv_2411_19890

end
