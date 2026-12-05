module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.GaussianKernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Canonical State Space and Block Matrices for Hypoelliptic Kolmogorov Diffusions

Canonical Euclidean block state space $\mathbb{R}^{m_0} \times \cdots \times \mathbb{R}^{m_r}$,
block projections/inclusions/gradients, the $A_0$-seminorm $\|\cdot\|_{A_0}$, iterated block
products $\prod_{j=1}^k B_j$, full-state diffusion matrix $A = \mathrm{diag}(A_0, 0)$, and
nilpotent superdiagonal drift matrix $B$ for Bin Qian and Beibei Zhang, *Gradient bounds and
Liouville property for a class of hypoelliptic diffusion via coupling* (`arXiv:2411.13788`,
`main.tex`).

## Main declarations

- `KolmogorovIndex`, `KolmogorovSpace`, `kolmogorovBlock`, `kolmogorovBlockIncl`,
  `kolmogorovBlockGrad`, `kolmogorovPairEquiv`, `kolmogorovPair`: state space and block API.
- `kolmogorovNormA0Sq`, `kolmogorovNormA0`, `kolmogorovBlockProd`, `kolmogorovDiffMatrix`,
  `kolmogorovDriftMatrix`: $\|\cdot\|_{A_0}$, iterated block products, matrices $A$ and $B$.
- `matrix_rank_eq_width_iff_toEuclideanLin_injective`, `antitone_of_rank_eq`,
  `injective_kolmogorovBlockProd`, `kolmogorovDriftMatrix_pow_succ_eq_zero`: rank conditions
  and nilpotency.

## Source correspondence

- `main.tex`, §1, lines 72–95 and 134–140: `KolmogorovIndex`, `KolmogorovSpace`,
  `kolmogorovBlockGrad`,
  `kolmogorovNormA0`, `kolmogorovBlockProd`, `kolmogorovDiffMatrix`, `kolmogorovDriftMatrix`.

## Formalization Notes

None in this module; see `Papers/arxiv_2411_13788/Covariance.lean` and
`Papers/arxiv_2411_13788/README.md` for the positive-definiteness assumption on $A_0$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators Matrix.Norms.Operator InnerProductSpace

namespace Papers.arxiv_2411_13788

/-! ### 1. Canonical State Space and Block Structure -/

section StateSpace

variable {r : ℕ} {m : Fin (r + 1) → ℕ}

/-- Block-coordinate index type $\bigsqcup_{k=0}^r \mathrm{Fin}(m_k)$ of total cardinality
$\sum_k m_k$. -/
abbrev KolmogorovIndex (m : Fin (r + 1) → ℕ) : Type := Σ k : Fin (r + 1), Fin (m k)

/-- Total dimension $|\mathrm{KolmogorovIndex}(m)| = \sum_{k=0}^r m_k$. -/
lemma card_kolmogorovIndex (m : Fin (r + 1) → ℕ) :
    Fintype.card (KolmogorovIndex m) = ∑ k : Fin (r + 1), m k := by simp [KolmogorovIndex]

/-- Canonical Euclidean state space $\mathbb{R}^{m_0} \times \cdots \times \mathbb{R}^{m_r}$. -/
abbrev KolmogorovSpace (m : Fin (r + 1) → ℕ) : Type :=
  EuclideanSpace ℝ (KolmogorovIndex m)

/-- Orthogonal projection $x \mapsto x^{(k+1)} \in \mathbb{R}^{m_k}$ onto the $k$-th block. -/
noncomputable def kolmogorovBlock (k : Fin (r + 1)) :
    KolmogorovSpace m →L[ℝ] EuclideanSpace ℝ (Fin (m k)) :=
  (PiLp.proj (p := 2) (β := fun i : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin (m i))) k).comp
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (m i)) ↦ ℝ)).toContinuousLinearMap

lemma kolmogorovBlock_def (k : Fin (r + 1)) :
    kolmogorovBlock (m := m) k =
      (PiLp.proj (p := 2) (β := fun i : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin (m i))) k).comp
        (LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (m i)) ↦ ℝ)).toContinuousLinearMap := by
  rfl

@[simp, grind =] lemma kolmogorovBlock_ofLp_apply (k : Fin (r + 1)) (x : KolmogorovSpace m)
    (j : Fin (m k)) : (kolmogorovBlock k x).ofLp j = x.ofLp ⟨k, j⟩ := by rfl

/-- Isometric coordinate inclusion $\mathbb{R}^{m_k} \hookrightarrow \mathrm{KolmogorovSpace}(m)$.
-/
noncomputable def kolmogorovBlockIncl (k : Fin (r + 1)) :
    EuclideanSpace ℝ (Fin (m k)) →L[ℝ] KolmogorovSpace m :=
  (LinearIsometryEquiv.piLpCurry ℝ 2
    (fun i (_ : Fin (m i)) ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ
        (∀ i : Fin (r + 1), EuclideanSpace ℝ (Fin (m i)))).symm.toLinearMap.comp
          (LinearMap.single ℝ (fun i : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin (m i))) k)
      ).toContinuousLinearMap

lemma kolmogorovBlockIncl_def (k : Fin (r + 1)) (v : EuclideanSpace ℝ (Fin (m k))) :
    kolmogorovBlockIncl (m := m) k v =
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (m i)) ↦ ℝ)).symm
        (WithLp.toLp 2 (Pi.single k v)) := by rfl

@[simp, grind =] lemma kolmogorovBlock_kolmogorovBlockIncl_self (k : Fin (r + 1))
    (v : EuclideanSpace ℝ (Fin (m k))) : kolmogorovBlock k (kolmogorovBlockIncl k v) = v := by
  ext j; simp [kolmogorovBlockIncl_def, Sigma.uncurry]

lemma kolmogorovBlock_kolmogorovBlockIncl_of_ne {l k : Fin (r + 1)} (h : l ≠ k)
    (v : EuclideanSpace ℝ (Fin (m k))) : kolmogorovBlock l (kolmogorovBlockIncl k v) = 0 := by
  ext j; simp [kolmogorovBlockIncl_def, Sigma.uncurry, Pi.single_eq_of_ne h]

@[simp, grind =] lemma kolmogorovBlockIncl_ofLp_same (k : Fin (r + 1))
    (v : EuclideanSpace ℝ (Fin (m k))) (j : Fin (m k)) :
    (kolmogorovBlockIncl k v).ofLp ⟨k, j⟩ = v.ofLp j := by
  rw [← kolmogorovBlock_ofLp_apply, kolmogorovBlock_kolmogorovBlockIncl_self]

lemma kolmogorovBlockIncl_ofLp_of_ne {l k : Fin (r + 1)} (h : l ≠ k)
    (v : EuclideanSpace ℝ (Fin (m k))) (j : Fin (m l)) :
    (kolmogorovBlockIncl k v).ofLp ⟨l, j⟩ = 0 := by
  rw [← kolmogorovBlock_ofLp_apply, kolmogorovBlock_kolmogorovBlockIncl_of_ne h,
    WithLp.ofLp_zero, Pi.zero_apply]

@[simp] lemma kolmogorovBlockIncl_single (k : Fin (r + 1)) (j : Fin (m k)) (a : ℝ) :
    kolmogorovBlockIncl (m := m) k (EuclideanSpace.single j a) =
      EuclideanSpace.single ⟨k, j⟩ a := by
  ext ⟨l, i⟩; by_cases h : l = k
  · subst h; simp [EuclideanSpace.single]
  · rw [kolmogorovBlockIncl_ofLp_of_ne h]; simp [EuclideanSpace.single, h]

/-- Orthogonal block decomposition $x = \sum_{k=0}^r \iota_k (x^{(k+1)})$. -/
lemma sum_kolmogorovBlockIncl_kolmogorovBlock (x : KolmogorovSpace m) :
    ∑ k : Fin (r + 1), kolmogorovBlockIncl k (kolmogorovBlock k x) = x := by
  ext ⟨l, j⟩; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro k _ hk; exact kolmogorovBlockIncl_ofLp_of_ne hk.symm _ _
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Blockwise expansion of the Euclidean inner product on `KolmogorovSpace m`. -/
lemma inner_eq_sum_kolmogorovBlock (x y : KolmogorovSpace m) :
    ⟪x, y⟫_ℝ = ∑ k : Fin (r + 1), ⟪kolmogorovBlock k x, kolmogorovBlock k y⟫_ℝ := by
  let C := LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (m i)) ↦ ℝ)
  exact (C.inner_map_map x y).symm.trans (PiLp.inner_apply (C x) (C y))

/-- Blockwise Pythagorean identity $\|x\|^2 = \sum_{k=0}^r \|x^{(k+1)}\|^2$. -/
lemma norm_sq_eq_sum_kolmogorovBlock (x : KolmogorovSpace m) :
    ‖x‖ ^ 2 = ∑ k : Fin (r + 1), ‖kolmogorovBlock k x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact inner_eq_sum_kolmogorovBlock x x

@[simp] lemma inner_kolmogorovBlockIncl_left (k : Fin (r + 1)) (v : EuclideanSpace ℝ (Fin (m k)))
    (x : KolmogorovSpace m) : ⟪kolmogorovBlockIncl k v, x⟫_ℝ = ⟪v, kolmogorovBlock k x⟫_ℝ := by
  rw [inner_eq_sum_kolmogorovBlock, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; rw [kolmogorovBlock_kolmogorovBlockIncl_of_ne hl, inner_zero_left]
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp] lemma inner_kolmogorovBlockIncl_right (k : Fin (r + 1)) (x : KolmogorovSpace m)
    (v : EuclideanSpace ℝ (Fin (m k))) :
    ⟪x, kolmogorovBlockIncl k v⟫_ℝ = ⟪kolmogorovBlock k x, v⟫_ℝ := by
  rw [real_inner_comm, inner_kolmogorovBlockIncl_left, real_inner_comm]

/-- Partial block gradient $\nabla^{(k+1)} f(x) \in \mathbb{R}^{m_k}$ of $f$. -/
noncomputable def kolmogorovBlockGrad (k : Fin (r + 1)) (f : KolmogorovSpace m → ℝ)
    (x : KolmogorovSpace m) : EuclideanSpace ℝ (Fin (m k)) := kolmogorovBlock k (gradient f x)

lemma kolmogorovBlockGrad_def (k : Fin (r + 1)) (f : KolmogorovSpace m → ℝ) :
    kolmogorovBlockGrad k f = fun x ↦ kolmogorovBlock k (gradient f x) := by rfl

@[simp, grind =] lemma kolmogorovBlockGrad_apply (k : Fin (r + 1)) (f : KolmogorovSpace m → ℝ)
    (x : KolmogorovSpace m) : kolmogorovBlockGrad k f x = kolmogorovBlock k (gradient f x) := by rfl

/-- Directional derivative expansion $Df(x)(v) = \sum_{k=0}^r \langle \nabla^{(k+1)} f(x),
v^{(k+1)} \rangle$ for $f$ differentiable at $x$. -/
theorem fderiv_apply_eq_sum_inner_kolmogorovBlockGrad {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf : DifferentiableAt ℝ f x) (v : KolmogorovSpace m) :
    fderiv ℝ f x v = ∑ k : Fin (r + 1), ⟪kolmogorovBlockGrad k f x, kolmogorovBlock k v⟫_ℝ := by
  have hg := hf.hasGradientAt; rw [hasGradientAt_iff_hasFDerivAt] at hg
  rw [hg.fderiv, InnerProductSpace.toDual_apply_apply, inner_eq_sum_kolmogorovBlock]; rfl

/-- Canonical linear isometry equivalence between $\mathbb{R}^{m_0} \times_2 \mathbb{R}^{m_1}$
and `KolmogorovSpace ![m₀, m₁]` ($r = 1$). -/
noncomputable def kolmogorovPairEquiv (m₀ m₁ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m₀) × EuclideanSpace ℝ (Fin m₁)) ≃ₗᵢ[ℝ]
      KolmogorovSpace ![m₀, m₁] :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m₀ ⊕ Fin m₁ ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      { toFun := fun | .inl i => ⟨0, i⟩ | .inr j => ⟨1, j⟩
        invFun := fun
          | ⟨⟨0, _⟩, i⟩ => .inl i | ⟨⟨1, _⟩, j⟩ => .inr j
          | ⟨⟨_ + 2, hk⟩, _⟩ => absurd hk (by omega)
        left_inv := fun | .inl _ => rfl | .inr _ => rfl
        right_inv := fun
          | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
          | ⟨⟨_ + 2, hk⟩, _⟩ => absurd hk (by omega) })

/-- Pair constructor $(x^{(1)}, x^{(2)}) \in \mathrm{KolmogorovSpace}\ ![m_0, m_1]$ ($r = 1$). -/
noncomputable def kolmogorovPair {m₀ m₁ : ℕ} (x₁ : EuclideanSpace ℝ (Fin m₀))
    (x₂ : EuclideanSpace ℝ (Fin m₁)) : KolmogorovSpace ![m₀, m₁] :=
  kolmogorovPairEquiv m₀ m₁ (WithLp.toLp 2 (x₁, x₂))

lemma kolmogorovPair_def {m₀ m₁ : ℕ} (x₁ : EuclideanSpace ℝ (Fin m₀))
    (x₂ : EuclideanSpace ℝ (Fin m₁)) :
    kolmogorovPair x₁ x₂ = kolmogorovPairEquiv m₀ m₁ (WithLp.toLp 2 (x₁, x₂)) := by rfl

lemma kolmogorovBlock_zero_kolmogorovPair {m₀ m₁ : ℕ} (x₁ : EuclideanSpace ℝ (Fin m₀))
    (x₂ : EuclideanSpace ℝ (Fin m₁)) : kolmogorovBlock 0 (kolmogorovPair x₁ x₂) = x₁ := by ext; rfl

lemma kolmogorovBlock_one_kolmogorovPair {m₀ m₁ : ℕ} (x₁ : EuclideanSpace ℝ (Fin m₀))
    (x₂ : EuclideanSpace ℝ (Fin m₁)) : kolmogorovBlock 1 (kolmogorovPair x₁ x₂) = x₂ := by ext; rfl

lemma kolmogorovPair_kolmogorovBlock {m₀ m₁ : ℕ} (x : KolmogorovSpace ![m₀, m₁]) :
    kolmogorovPair (kolmogorovBlock 0 x) (kolmogorovBlock 1 x) = x := by
  ext ⟨k, i⟩; fin_cases k
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin m₀) ↦ v.ofLp i)
      (kolmogorovBlock_zero_kolmogorovPair (kolmogorovBlock 0 x) (kolmogorovBlock 1 x))
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin m₁) ↦ v.ofLp i)
      (kolmogorovBlock_one_kolmogorovPair (kolmogorovBlock 0 x) (kolmogorovBlock 1 x))

@[simp] lemma kolmogorovPairEquiv_symm_apply {m₀ m₁ : ℕ} (x : KolmogorovSpace ![m₀, m₁]) :
    (kolmogorovPairEquiv m₀ m₁).symm x =
      WithLp.toLp 2 (kolmogorovBlock 0 x, kolmogorovBlock 1 x) := by
  apply (kolmogorovPairEquiv m₀ m₁).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; exact (kolmogorovPair_kolmogorovBlock x).symm

end StateSpace

/-! ### 2. Block Matrices, $A_0$-Seminorm, Rank Conditions, and Nilpotency -/

section BlockMatrices

section NormA0

variable {m₀ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m₀) ℝ)

/-- Quadratic form $\|v\|_{A_0}^2 = \langle A_0 v, v \rangle$ on $\mathbb{R}^{m_0}$. -/
noncomputable def kolmogorovNormA0Sq (v : EuclideanSpace ℝ (Fin m₀)) : ℝ :=
  ⟪A₀.toEuclideanLin v, v⟫_ℝ

lemma kolmogorovNormA0Sq_def : kolmogorovNormA0Sq A₀ = fun v ↦ ⟪A₀.toEuclideanLin v, v⟫_ℝ := by rfl

@[grind =] lemma kolmogorovNormA0Sq_apply (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0Sq A₀ v = ⟪A₀.toEuclideanLin v, v⟫_ℝ := by rfl

/-- Seminorm $\|v\|_{A_0} = \sqrt{\langle A_0 v, v \rangle}$ on $\mathbb{R}^{m_0}$. -/
noncomputable def kolmogorovNormA0 (v : EuclideanSpace ℝ (Fin m₀)) : ℝ :=
  Real.sqrt (kolmogorovNormA0Sq A₀ v)

lemma kolmogorovNormA0_def : kolmogorovNormA0 A₀ = fun v ↦ Real.sqrt (kolmogorovNormA0Sq A₀ v) := by
  rfl

@[grind =] lemma kolmogorovNormA0_apply (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0 A₀ v = Real.sqrt (kolmogorovNormA0Sq A₀ v) := by rfl

@[simp, grind =] lemma kolmogorovNormA0Sq_zero : kolmogorovNormA0Sq A₀ 0 = 0 := by
  simp [kolmogorovNormA0Sq_apply]

@[simp, grind =] lemma kolmogorovNormA0_zero : kolmogorovNormA0 A₀ 0 = 0 := by
  simp [kolmogorovNormA0_apply]

@[simp, grind =] lemma kolmogorovNormA0Sq_neg (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0Sq A₀ (-v) = kolmogorovNormA0Sq A₀ v := by simp [kolmogorovNormA0Sq_apply]

@[simp, grind =] lemma kolmogorovNormA0_neg (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0 A₀ (-v) = kolmogorovNormA0 A₀ v := by simp [kolmogorovNormA0_apply]

@[simp, grind =] lemma kolmogorovNormA0Sq_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0Sq A₀ (c • v) = c ^ 2 * kolmogorovNormA0Sq A₀ v := by
  rw [kolmogorovNormA0Sq_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
    kolmogorovNormA0Sq_apply]; ring

lemma kolmogorovNormA0_nonneg (v : EuclideanSpace ℝ (Fin m₀)) : 0 ≤ kolmogorovNormA0 A₀ v :=
  Real.sqrt_nonneg _

lemma kolmogorovNormA0Sq_eq_dotProduct (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0Sq A₀ v = dotProduct v.ofLp (A₀.mulVec v.ofLp) := by
  rw [kolmogorovNormA0Sq_apply, PiLp.inner_apply]; simp [dotProduct, Matrix.toLpLin_apply, mul_comm]

/-- Nonnegativity of $\|v\|_{A_0}^2$ for positive semidefinite $A_0$. -/
lemma kolmogorovNormA0Sq_nonneg {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosSemidef)
    (v : EuclideanSpace ℝ (Fin m₀)) : 0 ≤ kolmogorovNormA0Sq A₀ v := by
  rw [kolmogorovNormA0Sq_eq_dotProduct]; simpa [star_trivial] using hA₀.dotProduct_mulVec_nonneg _

/-- Exact identity $(\|v\|_{A_0})^2 = \|v\|_{A_0}^2$ for positive semidefinite $A_0$. -/
lemma sq_kolmogorovNormA0 {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ} (hA₀ : A₀.PosSemidef)
    (v : EuclideanSpace ℝ (Fin m₀)) : (kolmogorovNormA0 A₀ v) ^ 2 = kolmogorovNormA0Sq A₀ v :=
  Real.sq_sqrt (kolmogorovNormA0Sq_nonneg hA₀ v)

/-- Representation $\|v\|_{A_0}^2 = \|\sigma^* v\|^2$ for $\sigma = \mathrm{posDefFactor}(hA_0)$. -/
lemma kolmogorovNormA0Sq_eq_norm_posDefFactor_sq {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ}
    (hA₀ : A₀.PosDef) (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0Sq A₀ v = ‖(posDefFactor hA₀)ᵀ.toEuclideanLin v‖ ^ 2 := by
  calc kolmogorovNormA0Sq A₀ v
      = dotProduct v.ofLp ((posDefFactor hA₀ * (posDefFactor hA₀)ᵀ).mulVec v.ofLp) := by
        rw [kolmogorovNormA0Sq_eq_dotProduct, posDefFactor_mul_transpose hA₀]
    _ = dotProduct ((posDefFactor hA₀)ᵀ.mulVec v.ofLp) ((posDefFactor hA₀)ᵀ.mulVec v.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ‖(posDefFactor hA₀)ᵀ.toEuclideanLin v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, Matrix.toLpLin_apply]

/-- Representation $\|v\|_{A_0} = \|\sigma^* v\|$ for $\sigma = \mathrm{posDefFactor}(hA_0)$. -/
lemma kolmogorovNormA0_eq_norm_posDefFactor {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ}
    (hA₀ : A₀.PosDef) (v : EuclideanSpace ℝ (Fin m₀)) :
    kolmogorovNormA0 A₀ v = ‖(posDefFactor hA₀)ᵀ.toEuclideanLin v‖ := by
  rw [kolmogorovNormA0_apply, kolmogorovNormA0Sq_eq_norm_posDefFactor_sq hA₀,
    Real.sqrt_sq (norm_nonneg _)]

end NormA0

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)

/-- Iterated block matrix product $\prod_{j=1}^k B_j \in \mathbb{R}^{m_0 \times m_k}$. -/
def kolmogorovBlockProd : (k : Fin (r + 1)) → Matrix (Fin (m 0)) (Fin (m k)) ℝ :=
  Fin.induction (1 : Matrix (Fin (m 0)) (Fin (m 0)) ℝ) (fun k prev ↦ prev * B k)

lemma kolmogorovBlockProd_def : kolmogorovBlockProd B =
    Fin.induction (1 : Matrix (Fin (m 0)) (Fin (m 0)) ℝ) (fun k prev ↦ prev * B k) := by rfl

@[simp, grind =] lemma kolmogorovBlockProd_zero : kolmogorovBlockProd B 0 = 1 := by rfl

@[simp, grind =] lemma kolmogorovBlockProd_succ (k : Fin r) :
    kolmogorovBlockProd B k.succ = kolmogorovBlockProd B k.castSucc * B k := by
  simp [kolmogorovBlockProd]

@[simp] lemma kolmogorovBlockProd_one {m' : Fin 2 → ℕ}
    (B' : ∀ k : Fin 1, Matrix (Fin (m' k.castSucc)) (Fin (m' k.succ)) ℝ) :
    kolmogorovBlockProd B' 1 = B' 0 := by simpa using kolmogorovBlockProd_succ B' 0

/-- Full column rank $\mathrm{rank}(M) = q$ of a real $p \times q$ matrix is equivalent to
injectivity of `M.mulVec`. -/
theorem matrix_rank_eq_width_iff_mulVec_injective {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    M.rank = q ↔ Function.Injective M.mulVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = q ↔ Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- Full column rank $\mathrm{rank}(M) = q$ is equivalent to injectivity of `M.toEuclideanLin`. -/
theorem matrix_rank_eq_width_iff_toEuclideanLin_injective {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) : M.rank = q ↔ Function.Injective M.toEuclideanLin := by
  rw [matrix_rank_eq_width_iff_mulVec_injective]
  exact ⟨fun h _ _ huv ↦ WithLp.ofLp_injective 2 (h (congrArg (WithLp.ofLp (p := 2)) huv)),
    fun h _ _ huv ↦ congrArg (WithLp.ofLp (p := 2)) (h (congrArg (WithLp.toLp 2) huv))⟩

/-- Full column rank $\mathrm{rank}(B_k) = m_k$ implies $m_0 \ge m_1 \ge \cdots \ge m_r$. -/
theorem antitone_of_rank_eq {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) : Antitone m := by
  have hstep (k : Fin r) : m k.succ ≤ m k.castSucc := by
    have hle := Matrix.rank_le_card_height (B k); rwa [hB k, Fintype.card_fin] at hle
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = (i : ℕ) + d := ⟨(j : ℕ) - (i : ℕ), by omega⟩
  induction d generalizing j with
  | zero => obtain rfl : i = j := Fin.ext (by omega); exact le_rfl
  | succ d ih =>
    let k : Fin r := ⟨(i : ℕ) + d, by omega⟩
    rw [show j = k.succ from Fin.ext (by simp [k]; omega)]
    exact (hstep k).trans (ih (Fin.le_def.mpr (by simp [k])) rfl)

/-- Full column rank $\mathrm{rank}(B_k) = m_k$ implies injectivity of $\prod_{j=1}^k B_j$. -/
theorem injective_kolmogorovBlockProd
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (k : Fin (r + 1)) :
    Function.Injective (kolmogorovBlockProd B k).toEuclideanLin := by
  induction k using Fin.induction with
  | zero => rw [kolmogorovBlockProd_zero, Matrix.toLpLin_one]; exact Function.injective_id
  | succ k ih =>
    rw [kolmogorovBlockProd_succ, Matrix.toLpLin_mul (q := 2)]
    exact ih.comp ((matrix_rank_eq_width_iff_toEuclideanLin_injective (B k)).mp (hB k))

/-- Full-state diffusion matrix $A = \mathrm{diag}(A_0, 0, \dots, 0)$ on `KolmogorovIndex m`. -/
def kolmogorovDiffMatrix : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    if h₁ : idx₁.1 = 0 then
      if h₂ : idx₂.1 = 0 then
        A₀ (Fin.cast (congrArg m h₁) idx₁.2) (Fin.cast (congrArg m h₂) idx₂.2)
      else 0
    else 0

lemma kolmogorovDiffMatrix_def : kolmogorovDiffMatrix (m := m) A₀ = Matrix.of fun idx₁ idx₂ ↦
    if h₁ : idx₁.1 = 0 then
      if h₂ : idx₂.1 = 0 then
        A₀ (Fin.cast (congrArg m h₁) idx₁.2) (Fin.cast (congrArg m h₂) idx₂.2)
      else 0
    else 0 := by rfl

@[simp, grind =] lemma kolmogorovDiffMatrix_zero_zero (i j : Fin (m 0)) :
    kolmogorovDiffMatrix (m := m) A₀ ⟨0, i⟩ ⟨0, j⟩ = A₀ i j := by simp [kolmogorovDiffMatrix]

lemma kolmogorovDiffMatrix_of_fst_ne_zero {idx₁ idx₂ : KolmogorovIndex m}
    (h : idx₁.1 ≠ 0 ∨ idx₂.1 ≠ 0) : kolmogorovDiffMatrix A₀ idx₁ idx₂ = 0 := by
  rcases h with h₁ | h₂ <;> [simp [kolmogorovDiffMatrix, h₁]; simp [kolmogorovDiffMatrix, h₂]]

@[simp] lemma kolmogorovDiffMatrix_transpose :
    (kolmogorovDiffMatrix (m := m) A₀)ᵀ = kolmogorovDiffMatrix (m := m) A₀ᵀ := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; by_cases h₁ : k₁ = 0 <;> by_cases h₂ : k₂ = 0
  · subst h₁; subst h₂; simp
  all_goals simp [kolmogorovDiffMatrix, h₁, h₂]

lemma kolmogorovDiffMatrix_isSymm {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.IsSymm) :
    (kolmogorovDiffMatrix (m := m) A₀).IsSymm := by
  rw [Matrix.IsSymm, kolmogorovDiffMatrix_transpose, hA₀.eq]

@[simp] lemma kolmogorovDiffMatrix_toEuclideanLin_apply (v : KolmogorovSpace m) :
    (kolmogorovDiffMatrix A₀).toEuclideanLin v =
      kolmogorovBlockIncl 0 (A₀.toEuclideanLin (kolmogorovBlock 0 v)) := by
  ext ⟨k, i⟩; by_cases hk : k = 0
  · subst hk; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      kolmogorovBlockIncl_ofLp_same, kolmogorovBlock_ofLp_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single 0]
    · simp
    · intro l _ hl; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [kolmogorovDiffMatrix_of_fst_ne_zero A₀ (Or.inr hl), zero_mul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · rw [kolmogorovBlockIncl_ofLp_of_ne hk]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [kolmogorovDiffMatrix_of_fst_ne_zero A₀ (Or.inl hk), zero_mul]

/-- Superdiagonal nilpotent block drift matrix $B$ on `KolmogorovIndex m`. -/
def kolmogorovDriftMatrix : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    if h : (idx₁.1 : ℕ) + 1 = (idx₂.1 : ℕ) then
      let k : Fin r := ⟨idx₁.1, by omega⟩
      B k (Fin.cast (congrArg m (Fin.ext rfl)) idx₁.2)
        (Fin.cast (congrArg m (Fin.ext h.symm)) idx₂.2)
    else 0

lemma kolmogorovDriftMatrix_def : kolmogorovDriftMatrix B = Matrix.of fun idx₁ idx₂ ↦
    if h : (idx₁.1 : ℕ) + 1 = (idx₂.1 : ℕ) then
      let k : Fin r := ⟨idx₁.1, by omega⟩
      B k (Fin.cast (congrArg m (Fin.ext rfl)) idx₁.2)
        (Fin.cast (congrArg m (Fin.ext h.symm)) idx₂.2)
    else 0 := by rfl

@[simp, grind =] lemma kolmogorovDriftMatrix_castSucc_succ (k : Fin r) (i : Fin (m k.castSucc))
    (j : Fin (m k.succ)) : kolmogorovDriftMatrix B ⟨k.castSucc, i⟩ ⟨k.succ, j⟩ = B k i j := by
  simp [kolmogorovDriftMatrix]

lemma kolmogorovDriftMatrix_of_ne {idx₁ idx₂ : KolmogorovIndex m}
    (h : (idx₁.1 : ℕ) + 1 ≠ (idx₂.1 : ℕ)) : kolmogorovDriftMatrix B idx₁ idx₂ = 0 := by
  simp [kolmogorovDriftMatrix, h]

/-- Off-superdiagonal vanishing of powers $B^n$ whenever `idx₁.1 + n ≠ idx₂.1`. -/
theorem kolmogorovDriftMatrix_pow_apply_of_ne (n : ℕ) {idx₁ idx₂ : KolmogorovIndex m}
    (h : (idx₁.1 : ℕ) + n ≠ (idx₂.1 : ℕ)) : ((kolmogorovDriftMatrix B) ^ n) idx₁ idx₂ = 0 := by
  induction n generalizing idx₂ with
  | zero => simp [show idx₁ ≠ idx₂ from fun heq ↦ h (by subst heq; omega)]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun mid _ ↦ ?_
    by_cases hmid : (idx₁.1 : ℕ) + n = (mid.1 : ℕ)
    · rw [kolmogorovDriftMatrix_of_ne B (by omega), mul_zero]
    · rw [ih hmid, zero_mul]

/-- Explicit `(0, k)` block entry of `(kolmogorovDriftMatrix B) ^ (k : ℕ)`. -/
@[simp] theorem kolmogorovDriftMatrix_pow_zero_block (k : Fin (r + 1)) (i : Fin (m 0))
    (j : Fin (m k)) :
    ((kolmogorovDriftMatrix B) ^ (k : ℕ)) ⟨0, i⟩ ⟨k, j⟩ = kolmogorovBlockProd B k i j := by
  induction k using Fin.induction with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [Fin.val_succ, pow_succ, kolmogorovBlockProd_succ, Matrix.mul_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k.castSucc]
    · simp only [Matrix.mul_apply, Fin.val_castSucc] at ih ⊢
      exact Finset.sum_congr rfl fun l _ ↦ by rw [kolmogorovDriftMatrix_castSucc_succ, ih l]
    · intro l _ hl; refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : (0 : ℕ) + (k : ℕ) ≠ (l : ℕ) := fun heq ↦ hl (Fin.ext (by simp; omega)).symm
      rw [kolmogorovDriftMatrix_pow_apply_of_ne B (k : ℕ) (idx₁ := ⟨0, i⟩) (idx₂ := ⟨l, p⟩) hne,
        zero_mul]
    · intro hk'; exact absurd (Finset.mem_univ k.castSucc) hk'

/-- Top-block projection of `(kolmogorovDriftMatrix B) ^ (k : ℕ)` equals
`(kolmogorovBlockProd B k) x^{(k+1)}`. -/
theorem kolmogorovBlock_zero_kolmogorovDriftMatrix_pow (k : Fin (r + 1))
    (v : KolmogorovSpace m) :
    kolmogorovBlock 0 (((kolmogorovDriftMatrix B) ^ (k : ℕ)).toEuclideanLin v) =
      (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v) := by
  ext i; simp only [kolmogorovBlock_ofLp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [kolmogorovDriftMatrix_pow_zero_block]
  · intro l _ hl; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (0 : ℕ) + (k : ℕ) ≠ (l : ℕ) := fun heq ↦ hl (Fin.ext (by omega)).symm
    rw [kolmogorovDriftMatrix_pow_apply_of_ne B (k : ℕ) (idx₁ := ⟨0, i⟩) (idx₂ := ⟨l, j⟩) hne,
      zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Vanishing of `(kolmogorovDriftMatrix B) ^ n` for all $n \ge r + 1$. -/
theorem kolmogorovDriftMatrix_pow_eq_zero_of_le {n : ℕ} (hn : r + 1 ≤ n) :
    (kolmogorovDriftMatrix B) ^ n = 0 := by
  ext idx₁ idx₂; exact kolmogorovDriftMatrix_pow_apply_of_ne B n (by omega)

/-- Nilpotency `(kolmogorovDriftMatrix B) ^ (r + 1) = 0`. -/
@[simp] theorem kolmogorovDriftMatrix_pow_succ_eq_zero : (kolmogorovDriftMatrix B) ^ (r + 1) = 0 :=
  kolmogorovDriftMatrix_pow_eq_zero_of_le B le_rfl

/-- Nilpotency `((kolmogorovDriftMatrix B)ᵀ) ^ (r + 1) = 0`. -/
@[simp] theorem kolmogorovDriftMatrix_transpose_pow_succ_eq_zero :
    ((kolmogorovDriftMatrix B)ᵀ) ^ (r + 1) = 0 := by
  rw [← Matrix.transpose_pow, kolmogorovDriftMatrix_pow_succ_eq_zero, Matrix.transpose_zero]

/-- Action of $B^*$ on the $k$-th block inclusion shifts to block $k+1$ via $B_{k+1}^*$. -/
@[simp] lemma kolmogorovDriftMatrix_transpose_kolmogorovBlockIncl_castSucc (k : Fin r)
    (u : EuclideanSpace ℝ (Fin (m k.castSucc))) :
    (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin (kolmogorovBlockIncl k.castSucc u) =
      kolmogorovBlockIncl k.succ ((B k)ᵀ.toEuclideanLin u) := by
  ext ⟨l, j⟩; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k.castSucc]
  · by_cases hl : l = k.succ
    · subst hl; simp only [kolmogorovBlockIncl_ofLp_same, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, kolmogorovDriftMatrix_castSucc_succ]
    · rw [kolmogorovBlockIncl_ofLp_of_ne hl]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [kolmogorovDriftMatrix_of_ne B (fun heq ↦ hl (Fin.ext heq.symm)), zero_mul]
  · intro p _ hp; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [kolmogorovBlockIncl_ofLp_of_ne hp, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k.castSucc) hk

@[simp] lemma kolmogorovDriftMatrix_transpose_kolmogorovBlockIncl_last
    (u : EuclideanSpace ℝ (Fin (m (Fin.last r)))) :
    (kolmogorovDriftMatrix B)ᵀ.toEuclideanLin (kolmogorovBlockIncl (Fin.last r) u) = 0 := by
  ext ⟨l, j⟩; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    WithLp.ofLp_zero, Pi.zero_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Fin.last r)]
  · exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : ((Fin.last r : Fin (r + 1)) : ℕ) + 1 ≠ (l : ℕ) := by simp [Fin.last]; omega
      rw [kolmogorovDriftMatrix_of_ne B (idx₁ := ⟨Fin.last r, i⟩) (idx₂ := ⟨l, j⟩) hne, zero_mul]
  · intro p _ hp; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [kolmogorovBlockIncl_ofLp_of_ne hp, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end BlockMatrices

end Papers.arxiv_2411_13788
