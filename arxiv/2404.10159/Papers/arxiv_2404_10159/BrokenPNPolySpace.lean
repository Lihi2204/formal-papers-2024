module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.BrokenPolyGluing

import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Product Broken Polynomial Spaces, Reaction Matrix, Source Moments, and Table 1 DOFs

Formalizes the product discontinuous Galerkin finite element spaces $\mathbf{V}^h$
(`arXiv:2404.10159v1`, Section 2.5 and Section 3.3), the diagonal reaction matrix $\mathbf{Q}$,
$P_N$ source moments, and the degrees-of-freedom table (Table 1) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Product broken spaces** $\mathbf{V}^h$ (`BrokenPNPoly`) supporting both homogeneous
   (`homogDeg k`) and heterogeneous (`heterDeg k₀`) angular-degree assignments, along with
   `InnerProductSpace ℝ`, `liftBrokenPoly`, `BrokenPNPoly.single`, uniform-degree lifting
   `BrokenPNPoly.toUniform`, and mode-vector evaluation/trace/derivative extractors (`*Vec`).
2. **Reaction matrix & source moments**: `matQ` (`\eqref{eq:def_Q}`), diagonalization and
   coercivity bounds, `pnMomentF`, $L^2(\mathbb{T}^3)$ moment regularity `memLp_two_pnMomentF`,
   and cell integrability `integrableOn_pnMomentF_mul_cellPoly`.
3. **Degrees of freedom (Table 1)**: exact `Module.finrank ℝ` formulas for
   `FiniteElement.coordPolySubmodule` ($\mathbb{Q}_p$), `totalDegreePolySubmodule d 0`
   ($\mathbb{P}_0$), and every 1D, 2D, and 3D row of Table 1 (`tab:no_unkonwns`).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Product Broken Space $\mathbf{V}^h$ and Uniform Lifting -/

section ProductBrokenSpace

/-- Homogeneous polynomial degree assignment `ℓ ↦ k` across all spherical harmonic degrees. -/
def homogDeg (k : ℕ) : ℕ → ℕ := fun _ ↦ k

lemma homogDeg_def (k : ℕ) : homogDeg k = fun _ ↦ k := by rfl

@[simp] theorem homogDeg_apply (k ℓ : ℕ) : homogDeg k ℓ = k := by rfl

/-- Heterogeneous polynomial degree assignment `k₀` for $\ell = 0$ and `0` for $\ell \ge 1$. -/
def heterDeg (k₀ : ℕ) : ℕ → ℕ := fun ℓ ↦ if ℓ = 0 then k₀ else 0

lemma heterDeg_def (k₀ : ℕ) : heterDeg k₀ = fun ℓ ↦ if ℓ = 0 then k₀ else 0 := by rfl

@[simp]
theorem heterDeg_apply (k₀ ℓ : ℕ) : heterDeg k₀ ℓ = if ℓ = 0 then k₀ else 0 := by rfl

/-- Product broken polynomial space $\mathbf{V}^h = \prod_{\ell=0}^N [V^{h,k_\ell}]^{2\ell+1}$
indexed by flat $P_N$ mode `a : Fin (pnDim N)` with degree `kDeg (modeDeg a)`. -/
@[ext]
structure BrokenPNPoly (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) where
  /-- Scalar broken polynomial component for mode index `a : Fin (pnDim N)`. -/
  comp : ∀ a : Fin (pnDim N), BrokenPoly T kind (kDeg (modeDeg a))

variable {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {N : ℕ} {kDeg : ℕ → ℕ}

instance instZeroBrokenPNPoly : Zero (BrokenPNPoly T kind N kDeg) := ⟨⟨fun _ ↦ 0⟩⟩
instance instAddBrokenPNPoly : Add (BrokenPNPoly T kind N kDeg) :=
  ⟨fun u v ↦ ⟨fun a ↦ u.comp a + v.comp a⟩⟩
instance instNegBrokenPNPoly : Neg (BrokenPNPoly T kind N kDeg) := ⟨fun u ↦ ⟨fun a ↦ -u.comp a⟩⟩
instance instSubBrokenPNPoly : Sub (BrokenPNPoly T kind N kDeg) :=
  ⟨fun u v ↦ ⟨fun a ↦ u.comp a - v.comp a⟩⟩
instance instSMulNatBrokenPNPoly : SMul ℕ (BrokenPNPoly T kind N kDeg) :=
  ⟨fun c u ↦ ⟨fun a ↦ c • u.comp a⟩⟩
instance instSMulIntBrokenPNPoly : SMul ℤ (BrokenPNPoly T kind N kDeg) :=
  ⟨fun c u ↦ ⟨fun a ↦ c • u.comp a⟩⟩
instance instSMulRealBrokenPNPoly : SMul ℝ (BrokenPNPoly T kind N kDeg) :=
  ⟨fun c u ↦ ⟨fun a ↦ c • u.comp a⟩⟩

@[simp] lemma comp_zero (a : Fin (pnDim N)) :
    (0 : BrokenPNPoly T kind N kDeg).comp a = 0 := rfl
@[simp] lemma comp_add (u v : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N)) :
    (u + v).comp a = u.comp a + v.comp a := rfl
@[simp] lemma comp_neg (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N)) :
    (-u).comp a = -u.comp a := rfl
@[simp] lemma comp_sub (u v : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N)) :
    (u - v).comp a = u.comp a - v.comp a := rfl
@[simp] lemma comp_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N)) :
    (c • u).comp a = c • u.comp a := rfl

instance instAddCommGroupBrokenPNPoly : AddCommGroup (BrokenPNPoly T kind N kDeg) where
  add_assoc a b c := by ext i : 2; exact add_assoc _ _ _
  zero_add a := by ext i : 2; exact zero_add _
  add_zero a := by ext i : 2; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext i : 2; exact zero_nsmul _
  nsmul_succ n a := by ext i : 2; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext i : 2; exact zero_zsmul _
  zsmul_succ' n a := by ext i : 2; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext i : 2; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext i : 2; exact neg_add_cancel _
  add_comm a b := by ext i : 2; exact add_comm _ _
  sub_eq_add_neg a b := by ext i : 2; exact sub_eq_add_neg _ _

instance instModuleBrokenPNPoly : Module ℝ (BrokenPNPoly T kind N kDeg) where
  one_smul a := by ext i : 2; exact one_smul ℝ _
  mul_smul c d a := by ext i : 2; exact mul_smul c d _
  smul_zero c := by ext i : 2; exact smul_zero c
  smul_add c a b := by ext i : 2; exact smul_add c _ _
  add_smul c d a := by ext i : 2; exact add_smul c d _
  zero_smul a := by ext i : 2; exact zero_smul ℝ _

/-- Linear equivalence between `BrokenPNPoly T kind N kDeg` and mode-indexed broken polynomials. -/
def brokenPNPolyEquiv (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (N : ℕ)
    (kDeg : ℕ → ℕ) :
    BrokenPNPoly T kind N kDeg ≃ₗ[ℝ]
      (∀ a : Fin (pnDim N), BrokenPoly T kind (kDeg (modeDeg a))) where
  toFun u := u.comp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem brokenPNPolyEquiv_apply (u : BrokenPNPoly T kind N kDeg) :
    brokenPNPolyEquiv T kind N kDeg u = u.comp := by rfl

@[simp] theorem brokenPNPolyEquiv_symm_apply
    (f : ∀ a : Fin (pnDim N), BrokenPoly T kind (kDeg (modeDeg a))) :
    (brokenPNPolyEquiv T kind N kDeg).symm f = ⟨f⟩ := by rfl

instance instFiniteDimensionalBrokenPNPoly :
    FiniteDimensional ℝ (BrokenPNPoly T kind N kDeg) :=
  (brokenPNPolyEquiv T kind N kDeg).symm.finiteDimensional

/-- Inner product core structure on `BrokenPNPoly T kind N kDeg`. -/
local instance instInnerProductSpaceCoreBrokenPNPoly :
    InnerProductSpace.Core ℝ (BrokenPNPoly T kind N kDeg) where
  inner u v := ∑ a : Fin (pnDim N), ⟪u.comp a, v.comp a⟫
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun a _ ↦ real_inner_comm (u.comp a) (v.comp a)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun a _ ↦ real_inner_self_nonneg
  add_left u₁ u₂ v := by simp only [comp_add, inner_add_left, Finset.sum_add_distrib]
  smul_left u v r := by simp only [comp_smul, inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
  definite u hu := by
    have h0 : ∀ a ∈ (Finset.univ : Finset (Fin (pnDim N))), ⟪u.comp a, u.comp a⟫ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ real_inner_self_nonneg).mp hu
    exact BrokenPNPoly.ext (funext fun a ↦ inner_self_eq_zero.mp (h0 a (Finset.mem_univ a)))

instance instNormedAddCommGroupBrokenPNPoly :
    NormedAddCommGroup (BrokenPNPoly T kind N kDeg) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpaceBrokenPNPoly :
    InnerProductSpace ℝ (BrokenPNPoly T kind N kDeg) :=
  InnerProductSpace.ofCore _

/-- Inner product on `BrokenPNPoly` equals the sum of component $L^2(\mathcal{T}^h)$ inner
products. -/
@[simp] theorem inner_brokenPNPoly_eq (u v : BrokenPNPoly T kind N kDeg) :
    ⟪u, v⟫ = ∑ a : Fin (pnDim N), ⟪u.comp a, v.comp a⟫ := by rfl

private lemma integrableOn_cellOpen_of_continuous (T : PeriodicPolyhedralPartition) (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) : IntegrableOn g (T.cellOpen K) volume :=
  (hg.continuousOn.integrableOn_compact (T.isCompact_cellClosed K)).mono_set
    (T.closure_cellOpen_eq K ▸ subset_closure)

/-- Squared $L^2(\mathcal{T}^h)$ norm of `u : BrokenPNPoly T kind N kDeg`. -/
theorem norm_sq_brokenPNPoly_eq (u : BrokenPNPoly T kind N kDeg) :
    ‖u‖ ^ 2 = ∑ K : T.Cell, ∫ x in T.cellOpen K,
      ∑ a : Fin (pnDim N), ((u.comp a).cellPoly K : E3 → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_brokenPNPoly_eq]
  have hcomp (a : Fin (pnDim N)) : ⟪u.comp a, u.comp a⟫ =
      ∑ K : T.Cell, ∫ x in T.cellOpen K, ((u.comp a).cellPoly K : E3 → ℝ) x ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_brokenPoly_eq]
  simp_rw [hcomp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  exact (integral_finsetSum Finset.univ
    (f := fun a x ↦ ((u.comp a).cellPoly K : E3 → ℝ) x ^ 2) fun a _ ↦
      integrableOn_cellOpen_of_continuous T K ((continuous_pow 2).comp
        (contDiff_of_mem_localPolySpace ((u.comp a).cellPoly K).2).continuous)).symm

/-- Linear degree-raising embedding `BrokenPoly T kind k₁ →ₗ[ℝ] BrokenPoly T kind k₂`. -/
def liftBrokenPoly {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    BrokenPoly T kind k₁ →ₗ[ℝ] BrokenPoly T kind k₂ where
  toFun v := ⟨fun K ↦ ⟨(v.cellPoly K : E3 → ℝ), localPolySpace_mono hk (v.cellPoly K).2⟩⟩
  map_add' _ _ := by ext K x; rfl
  map_smul' _ _ := by ext K x; rfl

@[simp] theorem cellPoly_liftBrokenPoly_apply {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) (K : T.Cell) (x : E3) :
    ((liftBrokenPoly hk v).cellPoly K : E3 → ℝ) x = (v.cellPoly K : E3 → ℝ) x := by rfl

theorem partialDerivBroken_liftBrokenPoly_apply {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (i : Fin 3) (v : BrokenPoly T kind k₁) (K : T.Cell) (x : E3) :
    ((partialDerivBroken i (liftBrokenPoly hk v)).cellPoly K : E3 → ℝ) x =
      ((partialDerivBroken i v).cellPoly K : E3 → ℝ) x := by
  simp only [cellPoly_partialDerivBroken_apply]
  have hfun : ((liftBrokenPoly hk v).cellPoly K : E3 → ℝ) = (v.cellPoly K : E3 → ℝ) :=
    funext (cellPoly_liftBrokenPoly_apply hk v K)
  rw [hfun]

@[simp] theorem traceMinus_liftBrokenPoly {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) (K : T.Cell) (j : T.facetIdx K) (x : E3) :
    traceMinus (liftBrokenPoly hk v) K j x = traceMinus v K j x := by
  rw [traceMinus_def, traceMinus_def]; rfl

@[simp] theorem tracePlus_liftBrokenPoly {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) (K : T.Cell) (j : T.facetIdx K) (x : E3) :
    tracePlus (liftBrokenPoly hk v) K j x = tracePlus v K j x := by
  rw [tracePlus_def, tracePlus_def]; rfl

@[simp] theorem facetAvg_liftBrokenPoly {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) (K : T.Cell) (j : T.facetIdx K) (x : E3) :
    facetAvg (liftBrokenPoly hk v) K j x = facetAvg v K j x := by
  rw [facetAvg_def, facetAvg_def, tracePlus_liftBrokenPoly, traceMinus_liftBrokenPoly]

@[simp] theorem facetJump_liftBrokenPoly {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) (K : T.Cell) (j : T.facetIdx K) (x : E3) :
    facetJump (liftBrokenPoly hk v) K j x = facetJump v K j x := by
  rw [facetJump_def, facetJump_def, tracePlus_liftBrokenPoly, traceMinus_liftBrokenPoly]

theorem isContinuousPeriodic_liftBrokenPoly_iff {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (v : BrokenPoly T kind k₁) :
    IsContinuousPeriodic (liftBrokenPoly hk v) ↔ IsContinuousPeriodic v := by
  rw [isContinuousPeriodic_def, isContinuousPeriodic_def]; rfl

namespace BrokenPNPoly

/-- Inject a single scalar broken polynomial into mode `a` of `BrokenPNPoly T kind N kDeg`. -/
def single (a : Fin (pnDim N)) (v : BrokenPoly T kind (kDeg (modeDeg a))) :
    BrokenPNPoly T kind N kDeg :=
  ⟨fun b ↦ if h : b = a then h ▸ v else 0⟩

lemma single_def (a : Fin (pnDim N)) (v : BrokenPoly T kind (kDeg (modeDeg a))) :
    single a v = ⟨fun b ↦ if h : b = a then h ▸ v else 0⟩ := by rfl

@[simp] theorem comp_single_self (a : Fin (pnDim N))
    (v : BrokenPoly T kind (kDeg (modeDeg a))) : (single a v).comp a = v := by simp [single_def]

@[simp] theorem comp_single_of_ne {a b : Fin (pnDim N)} (h : b ≠ a)
    (v : BrokenPoly T kind (kDeg (modeDeg a))) : (single a v).comp b = 0 := by simp [single_def, h]

@[simp] theorem single_zero (a : Fin (pnDim N)) :
    (single a (0 : BrokenPoly T kind (kDeg (modeDeg a))) : BrokenPNPoly T kind N kDeg) = 0 := by
  ext b : 2; by_cases h : b = a
  · subst h; simp
  · simp [h]

theorem single_add (a : Fin (pnDim N)) (u v : BrokenPoly T kind (kDeg (modeDeg a))) :
    single a (u + v) = single a u + single a v := by
  ext b : 2; by_cases h : b = a
  · subst h; simp
  · simp [h]

theorem single_smul (a : Fin (pnDim N)) (c : ℝ) (v : BrokenPoly T kind (kDeg (modeDeg a))) :
    single a (c • v) = c • single a v := by
  ext b : 2; by_cases h : b = a
  · subst h; simp
  · simp [h]

/-- Lift all mode components of `u : BrokenPNPoly T kind N kDeg` into the uniform maximum degree
`Finset.univ.sup fun a ↦ kDeg (modeDeg a)`. -/
def toUniform (u : BrokenPNPoly T kind N kDeg) :
    Fin (pnDim N) →
      BrokenPoly T kind (Finset.univ.sup fun a : Fin (pnDim N) ↦ kDeg (modeDeg a)) :=
  fun a ↦ liftBrokenPoly
    (Finset.le_sup (f := fun b : Fin (pnDim N) ↦ kDeg (modeDeg b)) (Finset.mem_univ a))
    (u.comp a)

lemma toUniform_def (u : BrokenPNPoly T kind N kDeg) :
    u.toUniform = fun a ↦ liftBrokenPoly
      (Finset.le_sup (f := fun b : Fin (pnDim N) ↦ kDeg (modeDeg b)) (Finset.mem_univ a))
      (u.comp a) := by rfl

@[simp] theorem cellPoly_toUniform_apply (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N))
    (K : T.Cell) (x : E3) :
    ((u.toUniform a).cellPoly K : E3 → ℝ) x = ((u.comp a).cellPoly K : E3 → ℝ) x := by
  rw [toUniform_def, cellPoly_liftBrokenPoly_apply]

theorem partialDerivBroken_toUniform_apply (u : BrokenPNPoly T kind N kDeg) (j : Fin 3)
    (a : Fin (pnDim N)) (K : T.Cell) (x : E3) :
    ((partialDerivBroken j (u.toUniform a)).cellPoly K : E3 → ℝ) x =
      ((partialDerivBroken j (u.comp a)).cellPoly K : E3 → ℝ) x := by
  rw [toUniform_def, partialDerivBroken_liftBrokenPoly_apply]

@[simp] theorem traceMinus_toUniform (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N))
    (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    traceMinus (u.toUniform a) K i x = traceMinus (u.comp a) K i x := by
  rw [toUniform_def, traceMinus_liftBrokenPoly]

@[simp] theorem tracePlus_toUniform (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N))
    (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    tracePlus (u.toUniform a) K i x = tracePlus (u.comp a) K i x := by
  rw [toUniform_def, tracePlus_liftBrokenPoly]

@[simp] theorem facetAvg_toUniform (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N))
    (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetAvg (u.toUniform a) K i x = facetAvg (u.comp a) K i x := by
  rw [toUniform_def, facetAvg_liftBrokenPoly]

@[simp] theorem facetJump_toUniform (u : BrokenPNPoly T kind N kDeg) (a : Fin (pnDim N))
    (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    facetJump (u.toUniform a) K i x = facetJump (u.comp a) K i x := by
  rw [toUniform_def, facetJump_liftBrokenPoly]

/-- Cell-polynomial vector evaluation of `u` at `x ∈ E3`. -/
def evalVec (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (x : E3) : Fin (pnDim N) → ℝ :=
  fun a ↦ ((u.comp a).cellPoly K : E3 → ℝ) x

/-- Inside trace vector `u⁻` on facet `(K, i)`. -/
def traceMinusVec (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : Fin (pnDim N) → ℝ := fun a ↦ traceMinus (u.comp a) K i x

/-- Outside periodic trace vector `u⁺` on facet `(K, i)`. -/
def tracePlusVec (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : Fin (pnDim N) → ℝ := fun a ↦ tracePlus (u.comp a) K i x

/-- Facet average vector `{{u}}` on facet `(K, i)`. -/
def facetAvgVec (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : Fin (pnDim N) → ℝ := fun a ↦ facetAvg (u.comp a) K i x

/-- Facet jump vector `[[u]]` on facet `(K, i)`. -/
def facetJumpVec (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : Fin (pnDim N) → ℝ := fun a ↦ facetJump (u.comp a) K i x

/-- Cellwise partial derivative vector `∂_j u` on cell `K`. -/
def partialDerivVec (u : BrokenPNPoly T kind N kDeg) (j : Fin 3) (K : T.Cell)
    (x : E3) : Fin (pnDim N) → ℝ :=
  fun a ↦ ((partialDerivBroken j (u.comp a)).cellPoly K : E3 → ℝ) x

lemma evalVec_def (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (x : E3) :
    u.evalVec K x = fun a ↦ ((u.comp a).cellPoly K : E3 → ℝ) x := by rfl
lemma traceMinusVec_def (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : u.traceMinusVec K i x = fun a ↦ traceMinus (u.comp a) K i x := by rfl
lemma tracePlusVec_def (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : u.tracePlusVec K i x = fun a ↦ tracePlus (u.comp a) K i x := by rfl
lemma facetAvgVec_def (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : u.facetAvgVec K i x = fun a ↦ facetAvg (u.comp a) K i x := by rfl
lemma facetJumpVec_def (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (i : T.facetIdx K)
    (x : E3) : u.facetJumpVec K i x = fun a ↦ facetJump (u.comp a) K i x := by rfl
lemma partialDerivVec_def (u : BrokenPNPoly T kind N kDeg) (j : Fin 3) (K : T.Cell) (x : E3) :
    u.partialDerivVec j K x = fun a ↦ ((partialDerivBroken j (u.comp a)).cellPoly K : E3 → ℝ) x :=
  by rfl

@[simp] theorem evalVec_apply (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (x : E3)
    (a : Fin (pnDim N)) : u.evalVec K x a = ((u.comp a).cellPoly K : E3 → ℝ) x := by rfl
@[simp] theorem traceMinusVec_apply (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    u.traceMinusVec K i x a = traceMinus (u.comp a) K i x := by rfl
@[simp] theorem tracePlusVec_apply (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    u.tracePlusVec K i x a = tracePlus (u.comp a) K i x := by rfl
@[simp] theorem facetAvgVec_apply (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    u.facetAvgVec K i x a = facetAvg (u.comp a) K i x := by rfl
@[simp] theorem facetJumpVec_apply (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) (a : Fin (pnDim N)) :
    u.facetJumpVec K i x a = facetJump (u.comp a) K i x := by rfl
@[simp] theorem partialDerivVec_apply (u : BrokenPNPoly T kind N kDeg) (j : Fin 3)
    (K : T.Cell) (x : E3) (a : Fin (pnDim N)) :
    u.partialDerivVec j K x a = ((partialDerivBroken j (u.comp a)).cellPoly K : E3 → ℝ) x := by
  rfl

@[simp] theorem evalVec_zero (K : T.Cell) (x : E3) :
    (0 : BrokenPNPoly T kind N kDeg).evalVec K x = 0 := by ext a; simp
@[simp] theorem evalVec_add (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell) (x : E3) :
    (u + v).evalVec K x = u.evalVec K x + v.evalVec K x := by ext a; simp
@[simp] theorem evalVec_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (K : T.Cell) (x : E3) :
    (c • u).evalVec K x = c • u.evalVec K x := by ext a; simp

@[simp] theorem traceMinusVec_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    (0 : BrokenPNPoly T kind N kDeg).traceMinusVec K i x = 0 := by ext a; simp
@[simp] theorem traceMinusVec_add (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (u + v).traceMinusVec K i x = u.traceMinusVec K i x + v.traceMinusVec K i x := by ext a; simp
@[simp] theorem traceMinusVec_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (c • u).traceMinusVec K i x = c • u.traceMinusVec K i x := by ext a; simp

@[simp] theorem facetAvgVec_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    (0 : BrokenPNPoly T kind N kDeg).facetAvgVec K i x = 0 := by ext a; simp
@[simp] theorem facetAvgVec_add (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (u + v).facetAvgVec K i x = u.facetAvgVec K i x + v.facetAvgVec K i x := by ext a; simp
@[simp] theorem facetAvgVec_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (c • u).facetAvgVec K i x = c • u.facetAvgVec K i x := by ext a; simp

@[simp] theorem facetJumpVec_zero (K : T.Cell) (i : T.facetIdx K) (x : E3) :
    (0 : BrokenPNPoly T kind N kDeg).facetJumpVec K i x = 0 := by ext a; simp
@[simp] theorem facetJumpVec_add (u v : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (u + v).facetJumpVec K i x = u.facetJumpVec K i x + v.facetJumpVec K i x := by ext a; simp
@[simp] theorem facetJumpVec_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (K : T.Cell)
    (i : T.facetIdx K) (x : E3) :
    (c • u).facetJumpVec K i x = c • u.facetJumpVec K i x := by ext a; simp

@[simp] theorem partialDerivVec_zero (j : Fin 3) (K : T.Cell) (x : E3) :
    (0 : BrokenPNPoly T kind N kDeg).partialDerivVec j K x = 0 := by
  ext a; simp [map_zero]
@[simp] theorem partialDerivVec_add (u v : BrokenPNPoly T kind N kDeg) (j : Fin 3)
    (K : T.Cell) (x : E3) :
    (u + v).partialDerivVec j K x = u.partialDerivVec j K x + v.partialDerivVec j K x := by
  ext a; simp [map_add]
@[simp] theorem partialDerivVec_smul (c : ℝ) (u : BrokenPNPoly T kind N kDeg) (j : Fin 3)
    (K : T.Cell) (x : E3) :
    (c • u).partialDerivVec j K x = c • u.partialDerivVec j K x := by
  ext a; simp [map_smul]

end BrokenPNPoly

end ProductBrokenSpace

/-! ### Section 2: Reaction Matrix $\mathbf{Q}$ and $P_N$ Source Moments -/

section ReactionAndSource

/-- Reaction matrix $\mathbf{Q} = \varepsilon \sigma_{\mathrm{a}} \mathbf{I} +
(\frac{\sigma_{\mathrm{t}}}{\varepsilon} - \varepsilon \sigma_{\mathrm{a}}) \mathbf{R}$ from
`\eqref{eq:def_Q}`. -/
def matQ (N : ℕ) (ε σ_t σ_a : ℝ) : Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℝ :=
  (ε * σ_a) • 1 + (σ_t / ε - ε * σ_a) • matR N

lemma matQ_def (N : ℕ) (ε σ_t σ_a : ℝ) :
    matQ N ε σ_t σ_a = (ε * σ_a) • 1 + (σ_t / ε - ε * σ_a) • matR N := by rfl

/-- Diagonal form $\mathbf{Q} = \mathrm{diag}(\varepsilon \sigma_{\mathrm{a}},
\frac{\sigma_{\mathrm{t}}}{\varepsilon} \mathbf{I}_{L-1})$. -/
theorem matQ_eq_diagonal (N : ℕ) (ε σ_t σ_a : ℝ) :
    matQ N ε σ_t σ_a = Matrix.diagonal fun a : Fin (pnDim N) ↦
      if a.1 = 0 then ε * σ_a else σ_t / ε := by
  ext a b; rw [matQ_def]
  by_cases hab : a = b
  · subst hab
    by_cases ha0 : a.1 = 0
    · have h0 : a = 0 := Fin.ext ha0; subst h0; simp
    · have hne : a ≠ 0 := fun h ↦ ha0 (by simp [h]); simp [hne]
  · simp [Matrix.one_apply_ne hab, hab]

@[simp] theorem matQ_apply (N : ℕ) (ε σ_t σ_a : ℝ) (a b : Fin (pnDim N)) :
    matQ N ε σ_t σ_a a b =
      if a = b then (if a.1 = 0 then ε * σ_a else σ_t / ε) else 0 := by
  rw [matQ_eq_diagonal, Matrix.diagonal_apply]

theorem isSymm_matQ (N : ℕ) (ε σ_t σ_a : ℝ) : (matQ N ε σ_t σ_a).IsSymm := by
  rw [matQ_eq_diagonal]; exact Matrix.isSymm_diagonal _

theorem matQ_posSemidef (N : ℕ) {ε σ_t σ_a : ℝ} (hε : 0 < ε) (ht : 0 ≤ σ_t)
    (ha : 0 ≤ σ_a) : (matQ N ε σ_t σ_a).PosSemidef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [matQ_eq_diagonal]
  refine Matrix.PosSemidef.diagonal fun a ↦ ?_
  split_ifs <;> [exact mul_nonneg hε.le ha; exact div_nonneg ht hε.le]

theorem matQ_dotProduct_mulVec_eq (N : ℕ) (ε σ_t σ_a : ℝ) (v : Fin (pnDim N) → ℝ) :
    v ⬝ᵥ (matQ N ε σ_t σ_a).mulVec v =
      ∑ a : Fin (pnDim N), (if a.1 = 0 then ε * σ_a else σ_t / ε) * v a ^ 2 := by
  simp only [matQ_eq_diagonal, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem matQ_dotProduct_mulVec_ge (N : ℕ) {ε σ_t σ_a c₀ c₁ : ℝ}
    (hc₀ : c₀ ≤ ε * σ_a) (hc₁ : c₁ ≤ σ_t / ε) (v : Fin (pnDim N) → ℝ) :
    min c₀ c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (matQ N ε σ_t σ_a).mulVec v := by
  rw [matQ_dotProduct_mulVec_eq]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hdiag : min c₀ c₁ ≤ if a.1 = 0 then ε * σ_a else σ_t / ε := by
    split_ifs <;> [exact (min_le_left _ _).trans hc₀; exact (min_le_right _ _).trans hc₁]
  simpa [sq] using mul_le_mul_of_nonneg_right hdiag (sq_nonneg (v a))

/-- $P_N$ source moment $f_a(x) = \int_{\mathbb{S}^2} m_a(\boldsymbol{\omega})\,
f(x, \boldsymbol{\omega})\,\mathrm{d}\boldsymbol{\omega}$. -/
def pnMomentF (N : ℕ) (f : T3 → S2 → ℝ) (a : Fin (pnDim N)) (x : T3) : ℝ :=
  ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas

lemma pnMomentF_def (N : ℕ) (f : T3 → S2 → ℝ) (a : Fin (pnDim N)) (x : T3) :
    pnMomentF N f a x = ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas := by rfl

/-- Zeroth source moment equals $\sqrt{4\pi} \langle f(x) \rangle$. -/
theorem pnMomentF_zero (N : ℕ) (f : T3 → S2 → ℝ) (x : T3) :
    pnMomentF N f 0 x = Real.sqrt (4 * Real.pi) * angularAvg (f x) := by
  rw [pnMomentF_def, angularAvg_def]
  have h0 : ∀ ω : S2, pnBasis N 0 ω = 1 / Real.sqrt (4 * Real.pi) := fun ω ↦ by
    rw [pnBasis_apply, modeDeg_zero, modeOrder_zero, realHarmonic_zero_zero]
  simp_rw [h0, integral_const_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hne : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← mul_assoc]; congr 1
  calc 1 / Real.sqrt (4 * Real.pi)
      = Real.sqrt (4 * Real.pi) * (Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ := by
          field_simp [hne]
    _ = Real.sqrt (4 * Real.pi) * (4 * Real.pi)⁻¹ := by rw [hsq]

private lemma isFiniteMeasure_sphereMeas_local : IsFiniteMeasure sphereMeas :=
  isFiniteMeasure_sphereMeas

/-- If $f \in L^2(\mathbb{T}^3 \times \mathbb{S}^2)$, each moment $f_a$ lies in
$L^2(\mathbb{T}^3)$. -/
theorem memLp_two_pnMomentF {N : ℕ} {f : T3 → S2 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) (a : Fin (pnDim N)) :
    MemLp (pnMomentF N f a) 2 volume := by
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas_local
  have hint_sq : Integrable (fun p : T3 × S2 ↦ (Function.uncurry f p) ^ 2)
      (volume.prod sphereMeas) := by simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hae_sq := hint_sq.prod_right_ae
  have hae_int := (hf.integrable (by norm_num)).prod_right_ae
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set S2)).exists_bound_of_continuousOn
    (pnBasis N a).continuous.continuousOn
  have hprod_int : Integrable (fun p : T3 × S2 ↦ pnBasis N a p.2 * Function.uncurry f p)
      (volume.prod sphereMeas) := by
    refine Integrable.mono' ((hf.integrable (by norm_num)).norm.const_mul C)
      (((pnBasis N a).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC p.2 (Set.mem_univ _)) (abs_nonneg _)
  have hmeas : AEStronglyMeasurable (pnMomentF N f a) volume :=
    hprod_int.aestronglyMeasurable.integral_prod_right'
  have hbound_sq : ∀ᵐ x : T3 ∂volume,
      ‖pnMomentF N f a x‖ ^ 2 ≤ ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas := by
    filter_upwards [hae_sq, hae_int] with x hsq hint_x
    have hsq' : Integrable (fun ω : S2 ↦ (f x ω) ^ 2) sphereMeas := hsq
    have hint_x' : Integrable (f x) sphereMeas := hint_x
    have hint_m : Integrable (fun ω : S2 ↦ pnBasis N a ω * f x ω) sphereMeas :=
      Integrable.mono' (hint_x'.norm.const_mul C)
        ((pnBasis N a).continuous.aestronglyMeasurable.mul hint_x'.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hC ω (Set.mem_univ _)) (abs_nonneg _))
    have hint_m2 : Integrable (fun ω : S2 ↦ pnBasis N a ω ^ 2) sphereMeas :=
      integrable_of_continuous_sphereMeas ((pnBasis N a).continuous.pow 2)
    let t : ℝ := pnMomentF N f a x
    have hnonneg : 0 ≤ ∫ ω : S2, (f x ω - t * pnBasis N a ω) ^ 2 ∂sphereMeas :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω : S2 ↦ (f x ω - t * pnBasis N a ω) ^ 2) =
        fun ω ↦ (f x ω) ^ 2 - (2 * t) * (pnBasis N a ω * f x ω) + t ^ 2 * pnBasis N a ω ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω : S2 ↦ f x ω ^ 2 - (2 * t) * (pnBasis N a ω * f x ω))
        sphereMeas := hsq'.sub (hint_m.const_mul (2 * t))
    have hint2 : Integrable (fun ω : S2 ↦ t ^ 2 * pnBasis N a ω ^ 2) sphereMeas :=
      hint_m2.const_mul (t ^ 2)
    rw [hexp, integral_add hint1 hint2, integral_sub hsq' (hint_m.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    have hnorm1 : ∫ ω : S2, pnBasis N a ω ^ 2 ∂sphereMeas = 1 := by
      simpa [sq] using integral_pnBasis_mul N a a
    have ht_eq : ∫ ω : S2, pnBasis N a ω * f x ω ∂sphereMeas = t := rfl
    rw [hnorm1, ht_eq] at hnonneg
    change ‖t‖ ^ 2 ≤ ∫ ω : S2, (f x ω) ^ 2 ∂sphereMeas
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine Integrable.mono' hint_sq.integral_prod_left
    ((continuous_pow 2).comp_aestronglyMeasurable hmeas) ?_
  filter_upwards [hbound_sq] with x hx
  simpa [Real.norm_eq_abs, abs_sq] using hx

private lemma memLp_two_comp_toUnitAddTorus_cellOpen {T : PeriodicPolyhedralPartition}
    (K : T.Cell) {g : T3 → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x : E3 ↦ g (toUnitAddTorus x)) 2 (volume.restrict (T.cellOpen K)) :=
  (hg.comp_measurePreserving measurePreserving_toUnitAddTorus_unitCubeOpen).mono_measure
    (Measure.restrict_mono (T.cellOpen_subset' K) le_rfl)

private lemma memLp_two_of_continuous_cellOpen {T : PeriodicPolyhedralPartition} (K : T.Cell)
    {g : E3 → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict (T.cellOpen K)) := by
  obtain ⟨M, hM⟩ := (T.isCompact_cellClosed K).exists_bound_of_continuousOn hg.continuousOn
  have hsub : T.cellOpen K ⊆ T.cellClosed K := T.closure_cellOpen_eq K ▸ subset_closure
  have _ : IsFiniteMeasure (volume.restrict (T.cellOpen K)) :=
    ⟨by simpa using (measure_mono hsub).trans_lt (T.isCompact_cellClosed K).measure_lt_top⟩
  exact MemLp.of_bound hg.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (T.measurableSet_cellOpen K) fun x hx ↦ hM x (hsub hx))

/-- Product of `pnMomentF N f a ∘ toUnitAddTorus` with any cell polynomial is integrable on
`T.cellOpen K`. -/
theorem integrableOn_pnMomentF_mul_cellPoly {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k : ℕ} (K : T.Cell) {N : ℕ} {f : T3 → S2 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (a : Fin (pnDim N)) (p : localPolySpace kind k) :
    IntegrableOn (fun x : E3 ↦ pnMomentF N f a (toUnitAddTorus x) * (p : E3 → ℝ) x)
      (T.cellOpen K) volume :=
  (memLp_two_comp_toUnitAddTorus_cellOpen K (memLp_two_pnMomentF hf a)).integrable_mul
    (memLp_two_of_continuous_cellOpen K (contDiff_of_mem_localPolySpace p.2).continuous)

end ReactionAndSource

/-! ### Section 3: Table 1 Degrees of Freedom (`tab:no_unkonwns`, `results.tex:88-105`) -/

section DegreesOfFreedom

/-- Dimension $\prod_{i=0}^{d-1} (p_i + 1)$ of the tensor-product polynomial space
`FiniteElement.coordPolySubmodule p`. -/
theorem finrank_coordPolySubmodule_eq {d : ℕ} (p : Fin d → ℕ) :
    Module.finrank ℝ (FiniteElement.coordPolySubmodule p) = ∏ i : Fin d, (p i + 1) := by
  let S : Set (Fin d →₀ ℕ) := {m | ∀ i, m i ≤ p i}
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toAffineEquiv
  have heval_mono (m : Fin d →₀ ℕ) :
      MvPolynomial.evalFunLM e (MvPolynomial.monomial m (1 : ℝ)) =
        FiniteElement.monomialFun (fun i ↦ m i) := by
    ext x; simp only [MvPolynomial.evalFunLM_apply, MvPolynomial.eval_monomial, one_mul,
      FiniteElement.monomialFun_def]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]; rfl
  have hmap : (MvPolynomial.restrictSupport ℝ S).map (MvPolynomial.evalFunLM e) =
      FiniteElement.coordPolySubmodule p := by
    rw [MvPolynomial.restrictSupport_eq_span, Submodule.map_span,
      FiniteElement.coordPolySubmodule_def]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨fun i ↦ m i, hm, heval_mono m⟩
    · rintro ⟨α, hα, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm α, fun i ↦ by simpa using hα i, ?_⟩
      have hfn : (fun i ↦ (Finsupp.equivFunOnFinite.symm α) i) = α := by ext i; simp
      rw [heval_mono, hfn]
  let eMap : MvPolynomial.restrictSupport ℝ S ≃ₗ[ℝ] FiniteElement.coordPolySubmodule p :=
    ((MvPolynomial.restrictSupport ℝ S).equivMapOfInjective (MvPolynomial.evalFunLM e)
      (MvPolynomial.evalFunLM_injective e)).trans (LinearEquiv.ofEq _ _ hmap)
  let eS : S ≃ (∀ i : Fin d, Fin (p i + 1)) :=
    { toFun := fun m i ↦ ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1),
        fun i ↦ Nat.le_of_lt_succ (by simpa using (f i).2)⟩
      left_inv := fun m ↦ Subtype.ext (by ext i; simp)
      right_inv := fun f ↦ funext fun i ↦ Fin.ext (by simp) }
  let b := (MvPolynomial.basisRestrictSupport ℝ S).reindex eS
  rw [← eMap.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_pi]; simp

private lemma totalDegreePolySubmodule_zero_eq_coordPolySubmodule (d : ℕ) :
    FiniteElement.totalDegreePolySubmodule d 0 = FiniteElement.coordPolySubmodule (fun _ ↦ 0) := by
  rw [FiniteElement.totalDegreePolySubmodule_def, FiniteElement.coordPolySubmodule_def]
  congr 1; ext f; constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, fun i ↦ Nat.le_zero.mpr (Finset.sum_eq_zero_iff.mp
      (Nat.le_zero.mp hα) i (Finset.mem_univ i)), rfl⟩
  · rintro ⟨α, hα, rfl⟩; exact ⟨α, by simp [fun i ↦ Nat.le_zero.mp (hα i)], rfl⟩

/-- Dimension `1` of the constant polynomial space `FiniteElement.totalDegreePolySubmodule d 0`. -/
theorem finrank_totalDegreePolySubmodule_zero (d : ℕ) :
    Module.finrank ℝ (FiniteElement.totalDegreePolySubmodule d 0) = 1 := by
  rw [totalDegreePolySubmodule_zero_eq_coordPolySubmodule, finrank_coordPolySubmodule_eq]; simp

/-- Reduced 2D $P_N$ angular mode count $(N + 1)(N + 2) / 2$ from `appendix.tex:280-293`. -/
def reducedPNCount (N : ℕ) : ℕ := (N + 1) * (N + 2) / 2

lemma reducedPNCount_def (N : ℕ) : reducedPNCount N = (N + 1) * (N + 2) / 2 := by rfl

theorem one_le_reducedPNCount (N : ℕ) : 1 ≤ reducedPNCount N := by
  rw [reducedPNCount_def]; exact Nat.div_pos (by nlinarith) (by norm_num)

theorem two_mul_reducedPNCount (N : ℕ) : 2 * reducedPNCount N = (N + 1) * (N + 2) := by
  rw [reducedPNCount_def]
  rcases Nat.even_or_odd (N + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmul : (N + 1) * (N + 2) = 2 * (k * (N + 2)) := by rw [hk]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  · have hmul : (N + 1) * (N + 2) = 2 * ((N + 1) * (k + 1)) := by
      have hk2 : N + 2 = 2 * (k + 1) := by omega
      rw [hk2]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]

/-- Exact `Module.finrank ℝ` of `localPolySpace kind 0`. -/
theorem finrank_localPolySpace_zero (kind : PolyElementKind) :
    Module.finrank ℝ (localPolySpace kind 0) = 1 := by
  cases kind
  · rw [localPolySpace_simplicial, finrank_totalDegreePolySubmodule_zero]
  · rw [localPolySpace_rectangular, finrank_coordPolySubmodule_eq]; simp

/-- Exact `Module.finrank ℝ` of `localPolySpace .rectangular k`. -/
theorem finrank_localPolySpace_rectangular (k : ℕ) :
    Module.finrank ℝ (localPolySpace .rectangular k) = (k + 1) ^ 3 := by
  rw [localPolySpace_rectangular, finrank_coordPolySubmodule_eq]; simp [pow_three]

/-- Full-mesh `Module.finrank ℝ` of `BrokenPoly T kind k`. -/
theorem finrank_brokenPoly_eq (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ) :
    Module.finrank ℝ (BrokenPoly T kind k) =
      Fintype.card T.Cell * Module.finrank ℝ (localPolySpace kind k) := by
  rw [(brokenPolyEquiv T kind k).finrank_eq, Module.finrank_pi_fintype]; simp

/-- Full-mesh `Module.finrank ℝ` of `BrokenPNPoly T kind N kDeg`. -/
theorem finrank_brokenPNPoly_eq (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (N : ℕ) (kDeg : ℕ → ℕ) :
    Module.finrank ℝ (BrokenPNPoly T kind N kDeg) = Fintype.card T.Cell *
      ∑ a : Fin (pnDim N), Module.finrank ℝ (localPolySpace kind (kDeg (modeDeg a))) := by
  rw [(brokenPNPolyEquiv T kind N kDeg).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_brokenPoly_eq, ← Finset.mul_sum]

/-- Table 1 (1D rows): per-cell degrees of freedom for $\mathbb{Q}_1$ DG (`2 * (N + 1)`),
second-order FV (`N + 1`), and second-order hybrid (`N + 2`). -/
theorem table1_1d_cell_finranks (N : ℕ) :
    Module.finrank ℝ (Fin (N + 1) → FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1)) =
        2 * (N + 1) ∧
      Module.finrank ℝ (Fin (N + 1) → FiniteElement.totalDegreePolySubmodule 1 0) = N + 1 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1) ×
        (Fin N → FiniteElement.totalDegreePolySubmodule 1 0)) = N + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_pi_fintype]; simp [finrank_coordPolySubmodule_eq, mul_comm]
  · rw [Module.finrank_pi_fintype]; simp [finrank_totalDegreePolySubmodule_zero]
  · rw [Module.finrank_prod, finrank_coordPolySubmodule_eq, Module.finrank_pi_fintype]
    simp [finrank_totalDegreePolySubmodule_zero]; ring

theorem table1_1d_examples :
    (Module.finrank ℝ (Fin 2 → FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1)) = 4 ∧
      Module.finrank ℝ (Fin 2 → FiniteElement.totalDegreePolySubmodule 1 0) = 2 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1) ×
        (Fin 1 → FiniteElement.totalDegreePolySubmodule 1 0)) = 3) ∧
    (Module.finrank ℝ (Fin 4 → FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1)) = 8 ∧
      Module.finrank ℝ (Fin 4 → FiniteElement.totalDegreePolySubmodule 1 0) = 4 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 1 ↦ 1) ×
        (Fin 3 → FiniteElement.totalDegreePolySubmodule 1 0)) = 5) :=
  ⟨table1_1d_cell_finranks 1, table1_1d_cell_finranks 3⟩

/-- Table 1 (2D rows): per-cell degrees of freedom for $\mathbb{Q}_1$ DG (`2 * (N + 1) * (N + 2)`),
second-order FV (`(N + 1) * (N + 2) / 2`), and second-order hybrid (`(N + 1) * (N + 2) / 2 + 3`).
-/
theorem table1_2d_cell_finranks (N : ℕ) :
    Module.finrank ℝ (Fin (reducedPNCount N) →
        FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1)) = 2 * (N + 1) * (N + 2) ∧
      Module.finrank ℝ (Fin (reducedPNCount N) → FiniteElement.totalDegreePolySubmodule 2 0) =
        (N + 1) * (N + 2) / 2 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) ×
        (Fin (reducedPNCount N - 1) → FiniteElement.totalDegreePolySubmodule 2 0)) =
        (N + 1) * (N + 2) / 2 + 3 := by
  have hred := two_mul_reducedPNCount N
  have h1 := one_le_reducedPNCount N
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_pi_fintype]
    simp only [finrank_coordPolySubmodule_eq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, smul_eq_mul]; linarith
  · rw [Module.finrank_pi_fintype]; simp [finrank_totalDegreePolySubmodule_zero, reducedPNCount_def]
  · rw [Module.finrank_prod, finrank_coordPolySubmodule_eq, Module.finrank_pi_fintype]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      finrank_totalDegreePolySubmodule_zero, smul_eq_mul, mul_one]
    rw [← reducedPNCount_def]; omega

theorem table1_2d_p3_example :
    Module.finrank ℝ (Fin (reducedPNCount 3) →
        FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1)) = 40 ∧
      Module.finrank ℝ (Fin (reducedPNCount 3) → FiniteElement.totalDegreePolySubmodule 2 0) = 10 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1) ×
        (Fin (reducedPNCount 3 - 1) → FiniteElement.totalDegreePolySubmodule 2 0)) = 13 :=
  table1_2d_cell_finranks 3

/-- Table 1 (3D row): per-cell degrees of freedom for $\mathbb{Q}_1$ DG (`8 * (N + 1) ^ 2`),
second-order FV (`(N + 1) ^ 2`), and second-order hybrid (`(N + 1) ^ 2 + 7`). -/
theorem table1_3d_cell_finranks (N : ℕ) :
    Module.finrank ℝ (Fin (pnDim N) →
        FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ 1)) = 8 * (N + 1) ^ 2 ∧
      Module.finrank ℝ (Fin (pnDim N) → FiniteElement.totalDegreePolySubmodule 3 0) =
        (N + 1) ^ 2 ∧
      Module.finrank ℝ (FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ 1) ×
        (Fin (pnDim N - 1) → FiniteElement.totalDegreePolySubmodule 3 0)) = (N + 1) ^ 2 + 7 := by
  have hpos := pnDim_pos N
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_pi_fintype]; simp [finrank_coordPolySubmodule_eq, pnDim_def]; ring
  · rw [Module.finrank_pi_fintype]; simp [finrank_totalDegreePolySubmodule_zero, pnDim_def]
  · rw [Module.finrank_prod, finrank_coordPolySubmodule_eq, Module.finrank_pi_fintype]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      finrank_totalDegreePolySubmodule_zero, smul_eq_mul, mul_one]
    rw [← pnDim_def]; omega

/-- Full-mesh 3D `Module.finrank ℝ` formulas matching Table 1 for homogeneous $\mathbb{Q}_1$ DG,
piecewise-constant $\mathbb{P}_0$, and heterogeneous $\mathbb{Q}_1 \times \mathbb{P}_0$
spaces on `BrokenPNPoly`. -/
theorem finrank_brokenPNPoly_table1_3d (T : PeriodicPolyhedralPartition) (N : ℕ) :
    Module.finrank ℝ (BrokenPNPoly T .rectangular N (homogDeg 1)) =
        Fintype.card T.Cell * (8 * (N + 1) ^ 2) ∧
      Module.finrank ℝ (BrokenPNPoly T .simplicial N (homogDeg 0)) =
        Fintype.card T.Cell * (N + 1) ^ 2 ∧
      Module.finrank ℝ (BrokenPNPoly T .rectangular N (heterDeg 1)) =
        Fintype.card T.Cell * ((N + 1) ^ 2 + 7) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_brokenPNPoly_eq]
    have hcell (a : Fin (pnDim N)) :
        Module.finrank ℝ (localPolySpace .rectangular (homogDeg 1 (modeDeg a))) = 8 := by
      rw [(LinearEquiv.ofEq _ _ (congrArg (localPolySpace .rectangular)
        (homogDeg_apply 1 (modeDeg a)))).finrank_eq, finrank_localPolySpace_rectangular]
      norm_num
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pnDim_def]
    ring
  · rw [finrank_brokenPNPoly_eq]
    have hcell (a : Fin (pnDim N)) :
        Module.finrank ℝ (localPolySpace .simplicial (homogDeg 0 (modeDeg a))) = 1 := by
      rw [(LinearEquiv.ofEq _ _ (congrArg (localPolySpace .simplicial)
        (homogDeg_apply 0 (modeDeg a)))).finrank_eq, finrank_localPolySpace_zero]
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      pnDim_def]
  · rw [finrank_brokenPNPoly_eq]; congr 1
    have hsum : (∑ a : Fin (pnDim N),
        Module.finrank ℝ (localPolySpace .rectangular (heterDeg 1 (modeDeg a)))) =
        8 + ∑ a ∈ Finset.univ.erase (0 : Fin (pnDim N)), (1 : ℕ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (pnDim N)))]
      congr 1
      · have h0 : heterDeg 1 (modeDeg (0 : Fin (pnDim N))) = 1 := by simp [modeDeg_zero]
        rw [(LinearEquiv.ofEq _ _ (congrArg (localPolySpace .rectangular) h0)).finrank_eq,
          finrank_localPolySpace_rectangular]; norm_num
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hdeg : modeDeg a ≠ 0 :=
          fun h ↦ Finset.ne_of_mem_erase ha ((modeDeg_eq_zero_iff a).mp h)
        have hdeg_val : heterDeg 1 (modeDeg a) = 0 := by
          rw [heterDeg_apply, ite_eq_right (fun h ↦ absurd h hdeg)]
        rw [(LinearEquiv.ofEq _ _ (congrArg (localPolySpace .rectangular) hdeg_val)).finrank_eq,
          finrank_localPolySpace_zero]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have hpos := pnDim_pos N; rw [pnDim_def] at hpos ⊢; omega

end DegreesOfFreedom

end Papers.arxiv_2404_10159
