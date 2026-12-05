module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev (Ph. G. Korablev),
   "Pentagon relation and Biedenharn-Elliott identity", arXiv:2402.16682 (v1),
   https://arxiv.org/abs/2402.16682v1. Original paper copyright (c) 2024 Philipp Korablev,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Papers.arxiv_2402_16682.Pentagon
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Tensor and Normalized Tensor Forms of the Pentagon Relation

Over a commutative ring `K`, a colour type `I`, and a family of `K`-modules `V a b c`, we
formalize Sections 3.2 and 3.3 of Korablev's paper under standard Lean axioms. Each `6j`-symbol
operator `sixJComponent F a b c d x y` induces a functional `sixJTensor F a b c d x y` whose dual
basis values equal its matrix coordinates `R_{ij}^{rs}`. Using canonical dual coevaluation
`coevalDual` and basis-independent contraction `contractDual`, we prove the tensor pentagon
identity `sixJTensor_pentagon_eq`, the normalized symbol pentagon identity
`normSixJSymbol_pentagon_eq` for unit weights `w : I → Kˣ`, their equivalences with
`IsPentagonSolution`, the tetrahedral symmetry predicate `IsSymmetricNormSixJSymbol`, and a
counterexample `printed_theoremSymbols_misprint_false` to the misprinted third factor in
`\label{Theorem:Symbols}`.

## Main declarations

* `coevalDual`, `contractDual`, `contractDual_eq_sum_basis`, `contractDual_comm`, `contractVec`:
  basis-independent dual-space contraction operators and their commutativity.
* `sixJTensor`, `sixJTensor_basis_eq`, `sixJDualVec`, `sixJDualVec_eq_sum_basis`:
  `6j`-symbol functional tensor, dual-vector form, and matrix-coordinate identities (Section 3.2).
* `pentagonLHSContract`, `pentagonRHSContract`, `sixJTensor_pentagon_eq`,
  `isPentagonSolution_iff_sixJTensor_eq`: contracted tensor pentagon identity
  (`\label{Theorem:Tensors}`, lines 396--442) and equivalence with `IsPentagonSolution`.
* `normSixJSymbol`, `normSixJSymbol_pentagon_eq`, `isPentagonSolution_iff_normSixJSymbol_eq`,
  `IsSymmetricNormSixJSymbol`: normalized `6j`-symbols, normalized pentagon identity
  (`\label{Theorem:Symbols}`, lines 444--516), equivalence, and tetrahedral symmetry.
* `printed_theoremSymbols_misprint_false`: disproof of the misprinted third left-hand factor in
  `\label{Theorem:Symbols}` (lines 461--463) on a nontrivial `ZMod 2` pentagon solution.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2402_16682

open scoped DirectSum TensorProduct

universe uK uI uV

/-- Product of two `K`-valued linear functionals on a tensor product `A ⊗[K] B`. -/
def mulTensor {K A B : Type*} [CommRing K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (f : A →ₗ[K] K) (g : B →ₗ[K] K) : A ⊗[K] B →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map f g

private lemma mulTensor_tmul {K A B : Type*} [CommRing K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (f : A →ₗ[K] K) (g : B →ₗ[K] K) (a : A) (b : B) :
    mulTensor f g (a ⊗ₜ[K] b) = f a * g b :=
  rfl

private lemma mulTensor_smul_left {K A B : Type*} [CommRing K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (r : K) (f : A →ₗ[K] K) (g : B →ₗ[K] K) :
    mulTensor (r • f) g = r • mulTensor f g := by
  ext a b
  change (r * f a) * g b = r * (f a * g b)
  ring

private lemma mulTensor_smul_right {K A B : Type*} [CommRing K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (r : K) (f : A →ₗ[K] K) (g : B →ₗ[K] K) :
    mulTensor f (r • g) = r • mulTensor f g := by
  ext a b
  change f a * (r * g b) = r * (f a * g b)
  ring

/-! ### Canonical dual coevaluation and contraction operators -/

section DualContraction

variable (K : Type uK) [CommRing K]

/-- Canonical dual coevaluation element `∑ᵢ eᵢ ⊗ eⁱ ∈ U ⊗[K] Module.Dual K U` for a finite free
`K`-module `U`, defined basis-independently via `dualTensorHomEquiv`. -/
def coevalDual (U : Type*)
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U] :
    U ⊗[K] Module.Dual K U :=
  TensorProduct.comm K (Module.Dual K U) U ((dualTensorHomEquiv K U U).symm LinearMap.id)

/-- In any finite basis `b` of `U`, `coevalDual K U` expands as `∑ i, b i ⊗ₜ b.dualBasis i`. -/
theorem coevalDual_eq_sum_basis {U : Type*}
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K U) :
    coevalDual K U = ∑ i : ι, b i ⊗ₜ[K] b.dualBasis i := by
  dsimp only [coevalDual]
  rw [← dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv b]
  change TensorProduct.comm K (Module.Dual K U) U
    ((∑ i : ι, TensorProduct.mk K (Module.Dual K U) U (b.dualBasis i) ∘ₗ
      LinearMap.applyₗ (R := K) (b i)) LinearMap.id) = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    LinearMap.id_apply, TensorProduct.mk_apply, map_sum, TensorProduct.comm_tmul]

/-- Contraction `*_{U}` of a multilinear functional `T : (U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] K`
along the dual pair `(U, Module.Dual K U)`. -/
def contractDual (U W : Type*)
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W] :
    ((U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] K) →ₗ[K] (W →ₗ[K] K) where
  toFun T := T ∘ₗ TensorProduct.mk K (U ⊗[K] Module.Dual K U) W (coevalDual K U)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem contractDual_def (U W : Type*)
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W]
    (T : (U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] K) :
    contractDual K U W T =
      T ∘ₗ TensorProduct.mk K (U ⊗[K] Module.Dual K U) W (coevalDual K U) :=
  rfl

@[simp, grind =]
theorem contractDual_apply (U W : Type*)
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W]
    (T : (U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] K) (w : W) :
    contractDual K U W T w = T (coevalDual K U ⊗ₜ[K] w) :=
  rfl

/-- Coordinate formula for `contractDual`: for any finite basis `b` of `U` and dual basis
`b.dualBasis`, `(contractDual K U W T) w = ∑ i, T ((b i ⊗ₜ b.dualBasis i) ⊗ₜ w)`. -/
theorem contractDual_eq_sum_basis {U W : Type*}
    [AddCommGroup U] [Module K U] [Module.Free K U] [Module.Finite K U]
    [AddCommGroup W] [Module K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K U)
    (T : (U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] K) (w : W) :
    contractDual K U W T w = ∑ i : ι, T ((b i ⊗ₜ[K] b.dualBasis i) ⊗ₜ[K] w) := by
  rw [contractDual_apply, coevalDual_eq_sum_basis K b, TensorProduct.sum_tmul, map_sum]

/-- Contractions along distinct pairs of dual modules `(U₁, U₁*)` and `(U₂, U₂*)` commute. -/
theorem contractDual_comm (U₁ U₂ W : Type*)
    [AddCommGroup U₁] [Module K U₁] [Module.Free K U₁] [Module.Finite K U₁]
    [AddCommGroup U₂] [Module K U₂] [Module.Free K U₂] [Module.Finite K U₂]
    [AddCommGroup W] [Module K W]
    (T : ((U₁ ⊗[K] Module.Dual K U₁) ⊗[K] (U₂ ⊗[K] Module.Dual K U₂)) ⊗[K] W →ₗ[K] K) :
    contractDual K U₂ W
      (contractDual K U₁ ((U₂ ⊗[K] Module.Dual K U₂) ⊗[K] W)
        (T ∘ₗ (TensorProduct.assoc K (U₁ ⊗[K] Module.Dual K U₁)
          (U₂ ⊗[K] Module.Dual K U₂) W).symm.toLinearMap)) =
    contractDual K U₁ W
      (contractDual K U₂ ((U₁ ⊗[K] Module.Dual K U₁) ⊗[K] W)
        (T ∘ₗ LinearMap.rTensor W
          (TensorProduct.comm K (U₂ ⊗[K] Module.Dual K U₂)
            (U₁ ⊗[K] Module.Dual K U₁)).toLinearMap ∘ₗ
          (TensorProduct.assoc K (U₂ ⊗[K] Module.Dual K U₂)
            (U₁ ⊗[K] Module.Dual K U₁) W).symm.toLinearMap)) := by
  ext w
  rfl

/-- Contraction `*_{U}` of a tensor vector in `(U ⊗[K] Module.Dual K U) ⊗[K] W` along the dual
pairing `contractRight K U : U ⊗[K] Module.Dual K U →ₗ[K] K`. -/
def contractVec (U W : Type*)
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] :
    (U ⊗[K] Module.Dual K U) ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ LinearMap.rTensor W (contractRight K U)

@[simp, grind =]
theorem contractVec_tmul (U W : Type*)
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (u : U) (φ : Module.Dual K U) (w : W) :
    contractVec K U W ((u ⊗ₜ[K] φ) ⊗ₜ[K] w) = φ u • w :=
  rfl

/-- Basis coordinate formula for `contractVec`: contracting
`∑ i j k, α i j k • ((b i ⊗ₜ b.dualBasis j) ⊗ₜ c k)` yields `∑ i k, α i i k • c k`. -/
theorem contractVec_eq_sum_basis {U W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Module.Basis ι K U) (c : Module.Basis κ K W) (α : ι → ι → κ → K) :
    contractVec K U W
      (∑ i : ι, ∑ j : ι, ∑ k : κ, α i j k • ((b i ⊗ₜ[K] b.dualBasis j) ⊗ₜ[K] c k)) =
      ∑ i : ι, ∑ k : κ, α i i k • c k := by
  simp only [map_sum, map_smul, contractVec_tmul, Module.Basis.dualBasis_apply_self]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end DualContraction

/-! ### `6j`-symbol functional tensors and dual vectors -/

section SixJTensor

/-- Multilinear functional space `((V x c d ⊗[K] V a b x) ⊗[K] (V a y d)*) ⊗[K] (V b c y)* →ₗ[K] K`
for a `6j`-symbol tensor `𝔽_{abc}^d|_y^x`. -/
abbrev SixJFunctional (K : Type uK) [CommRing K] {I : Type uI}
    (V : I → I → I → Type uV) [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (a b c d x y : I) : Type (max uK uV) :=
  ((V x c d ⊗[K] V a b x) ⊗[K] Module.Dual K (V a y d)) ⊗[K] Module.Dual K (V b c y) →ₗ[K] K

variable {K : Type uK} [CommRing K] {I : Type uI}
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

/-- The `6j`-symbol tensor `𝔽_{abc}^d|_y^x` induced by `sixJComponent F a b c d x y` via dual
evaluation on `(V a y d)* ⊗ (V b c y)*`. -/
def sixJTensor (F : FlipFamily K V) (a b c d x y : I) :
    SixJFunctional K V a b c d x y :=
  TensorProduct.lift (LinearMap.flip (TensorProduct.dualDistrib K (V a y d) (V b c y))) ∘ₗ
    LinearMap.rTensor (Module.Dual K (V a y d) ⊗[K] Module.Dual K (V b c y))
      (sixJComponent F a b c d x y) ∘ₗ
    (TensorProduct.assoc K (V x c d ⊗[K] V a b x)
      (Module.Dual K (V a y d)) (Module.Dual K (V b c y))).toLinearMap

theorem sixJTensor_def (F : FlipFamily K V) (a b c d x y : I) :
    sixJTensor F a b c d x y =
      TensorProduct.lift (LinearMap.flip (TensorProduct.dualDistrib K (V a y d) (V b c y))) ∘ₗ
        LinearMap.rTensor _ (sixJComponent F a b c d x y) ∘ₗ
        (TensorProduct.assoc K _ _ _).toLinearMap :=
  rfl

@[simp, grind =]
theorem sixJTensor_tmul (F : FlipFamily K V) (a b c d x y : I)
    (v : V x c d ⊗[K] V a b x) (φ : Module.Dual K (V a y d)) (ψ : Module.Dual K (V b c y)) :
    sixJTensor F a b c d x y ((v ⊗ₜ[K] φ) ⊗ₜ[K] ψ) =
      TensorProduct.dualDistrib K (V a y d) (V b c y) (φ ⊗ₜ[K] ψ)
        (sixJComponent F a b c d x y v) :=
  rfl

@[simp, grind =]
theorem sixJTensor_zero (a b c d x y : I) :
    sixJTensor (0 : FlipFamily K V) a b c d x y = 0 := by
  ext v φ ψ
  simp

@[simp, grind =]
theorem sixJTensor_add (F G : FlipFamily K V) (a b c d x y : I) :
    sixJTensor (F + G) a b c d x y =
      sixJTensor F a b c d x y + sixJTensor G a b c d x y := by
  ext v φ ψ
  simp

@[simp, grind =]
theorem sixJTensor_smul (r : K) (F : FlipFamily K V) (a b c d x y : I) :
    sixJTensor (r • F) a b c d x y = r • sixJTensor F a b c d x y := by
  ext v φ ψ
  simp

private lemma dualDistrib_tmul_apply_tensor_repr
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (b₁ : Module.Basis κ₁ K A) (b₂ : Module.Basis κ₂ K B)
    (φ : Module.Dual K A) (ψ : Module.Dual K B) (w : A ⊗[K] B) :
    TensorProduct.dualDistrib K A B (φ ⊗ₜ[K] ψ) w =
      ∑ r : κ₁, ∑ s : κ₂, ((b₁.tensorProduct b₂).repr w (r, s)) * (φ (b₁ r) * ψ (b₂ s)) := by
  conv_lhs => rw [← (b₁.tensorProduct b₂).sum_repr w]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp [TensorProduct.dualDistrib_apply, smul_eq_mul]

/-- Evaluation of `sixJTensor F a b c d x y` on dual basis vectors `b_g.dualBasis r` and
`b_h.dualBasis s` extracts the `(r, s)` coordinate of `sixJComponent F a b c d x y` in the tensor
product basis `b_g.tensorProduct b_h`. -/
theorem sixJTensor_basis_repr (F : FlipFamily K V) (a b c d x y : I)
    {ι₁ ι₂ : Type*} [_root_.Finite ι₁] [_root_.Finite ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (b_g : Module.Basis ι₁ K (V a y d)) (b_h : Module.Basis ι₂ K (V b c y))
    (v : V x c d ⊗[K] V a b x) (r : ι₁) (s : ι₂) :
    sixJTensor F a b c d x y ((v ⊗ₜ[K] b_g.dualBasis r) ⊗ₜ[K] b_h.dualBasis s) =
      (b_g.tensorProduct b_h).repr (sixJComponent F a b c d x y v) (r, s) := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  rw [sixJTensor_tmul, dualDistrib_tmul_apply_tensor_repr b_g b_h]
  simp only [Module.Basis.dualBasis_apply_self]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp [hs']
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    simp [hr']
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Coordinate identity for `sixJTensor`: if `sixJComponent F a b c d x y (b_e i ⊗ₜ b_f j)` expands
with coefficients `R i j r s` in bases `b_g` and `b_h`, then `sixJTensor F a b c d x y` takes the
exact same value `R i j r s` on `(b_e i ⊗ₜ b_f j) ⊗ₜ b_g.dualBasis r ⊗ₜ b_h.dualBasis s`. -/
theorem sixJTensor_basis_eq (F : FlipFamily K V) (a b c d x y : I)
    {ι₃ ι₄ : Type*} [Fintype ι₃] [DecidableEq ι₃] [Fintype ι₄] [DecidableEq ι₄]
    {ι₁ ι₂ : Type*} (b_e : Module.Basis ι₁ K (V x c d)) (b_f : Module.Basis ι₂ K (V a b x))
    (b_g : Module.Basis ι₃ K (V a y d)) (b_h : Module.Basis ι₄ K (V b c y))
    (R : ι₁ → ι₂ → ι₃ → ι₄ → K)
    (hR : ∀ i j, sixJComponent F a b c d x y (b_e i ⊗ₜ[K] b_f j) =
      ∑ r : ι₃, ∑ s : ι₄, R i j r s • (b_g r ⊗ₜ[K] b_h s))
    (i : ι₁) (j : ι₂) (r : ι₃) (s : ι₄) :
    sixJTensor F a b c d x y
      (((b_e i ⊗ₜ[K] b_f j) ⊗ₜ[K] b_g.dualBasis r) ⊗ₜ[K] b_h.dualBasis s) = R i j r s := by
  rw [sixJTensor_basis_repr, hR i j]
  simp [Finsupp.single_apply]

section DualVector

variable [∀ a b c, Module.Free K (V a b c)] [∀ a b c, Module.Finite K (V a b c)]

/-- Dual-vector form `F_{abc}^d|_y^x ∈ ((V x c d)* ⊗[K] (V a b x)*) ⊗[K] V a y d ⊗[K] V b c y`
associated to `sixJComponent F a b c d x y` over finite free modules. -/
def sixJDualVec (F : FlipFamily K V) (a b c d x y : I) :
    ((Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x)) ⊗[K] V a y d) ⊗[K] V b c y :=
  have : Module.Finite K (V x c d ⊗[K] V a b x) :=
    Module.Finite.of_basis
      ((Module.Free.chooseBasis K (V x c d)).tensorProduct (Module.Free.chooseBasis K (V a b x)))
  (TensorProduct.assoc K (Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x))
      (V a y d) (V b c y)).symm
    (TensorProduct.congr (TensorProduct.dualDistribEquiv K (V x c d) (V a b x)).symm
        (LinearEquiv.refl K (V a y d ⊗[K] V b c y))
      ((dualTensorHomEquiv K (V x c d ⊗[K] V a b x) (V a y d ⊗[K] V b c y)).symm
        (sixJComponent F a b c d x y)))

/-- Basis expansion `F_{abc}^d|_y^x = ∑_{i,j,r,s} R_{ij}^{rs} e^i ⊗ f^j ⊗ g_r ⊗ h_s` in dual
bases. -/
theorem sixJDualVec_eq_sum_basis (F : FlipFamily K V) (a b c d x y : I)
    {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [Fintype ι₄]
    (b_e : Module.Basis ι₁ K (V x c d)) (b_f : Module.Basis ι₂ K (V a b x))
    (b_g : Module.Basis ι₃ K (V a y d)) (b_h : Module.Basis ι₄ K (V b c y))
    (R : ι₁ → ι₂ → ι₃ → ι₄ → K)
    (hR : ∀ i j, sixJComponent F a b c d x y (b_e i ⊗ₜ[K] b_f j) =
      ∑ r : ι₃, ∑ s : ι₄, R i j r s • (b_g r ⊗ₜ[K] b_h s)) :
    sixJDualVec F a b c d x y =
      ∑ i : ι₁, ∑ j : ι₂, ∑ r : ι₃, ∑ s : ι₄,
        R i j r s • (((b_e.dualBasis i ⊗ₜ[K] b_f.dualBasis j) ⊗ₜ[K] b_g r) ⊗ₜ[K] b_h s) := by
  have : Module.Finite K (V x c d ⊗[K] V a b x) :=
    Module.Finite.of_basis (b_e.tensorProduct b_f)
  let bDom := b_e.tensorProduct b_f
  have h1 : (dualTensorHomEquiv K (V x c d ⊗[K] V a b x) (V a y d ⊗[K] V b c y)).symm
      (sixJComponent F a b c d x y) =
      ∑ p : ι₁ × ι₂, bDom.dualBasis p ⊗ₜ[K] sixJComponent F a b c d x y (bDom p) := by
    rw [← dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv bDom]
    simp [dualTensorHomEquivOfBasis]
  have h2 : ∀ i j, TensorProduct.dualDistrib K (V x c d) (V a b x)
      (b_e.dualBasis i ⊗ₜ[K] b_f.dualBasis j) = bDom.dualBasis (i, j) := by
    intro i j
    apply bDom.ext
    rintro ⟨i', j'⟩
    simp only [bDom, Module.Basis.tensorProduct_apply, TensorProduct.dualDistrib_apply,
      Module.Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero]
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
  have h3 : ∀ i j, (TensorProduct.dualDistribEquiv K (V x c d) (V a b x)).symm
      (bDom.dualBasis (i, j)) = b_e.dualBasis i ⊗ₜ[K] b_f.dualBasis j := by
    intro i j
    rw [← h2 i j, ← TensorProduct.toLinearMap_dualDistribEquiv]
    exact (TensorProduct.dualDistribEquiv K (V x c d) (V a b x)).symm_apply_apply _
  dsimp only [sixJDualVec]
  rw [h1, Fintype.sum_prod_type]
  simp only [map_sum, TensorProduct.congr_tmul, LinearEquiv.refl_apply, h3]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hbDom : bDom (i, j) = b_e i ⊗ₜ[K] b_f j := by
    simp [bDom]
  rw [hbDom, hR i j, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TensorProduct.tmul_smul, map_smul]
  rfl

/-- Rearrangement linear equivalence grouping `(u ⊗ v)` with `F_{abc}^d|_y^x` for dual
contraction. -/
def rearrangeSixJDualVec (a b c d x y : I) (u : V x c d) (v : V a b x) :
    (((Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x)) ⊗[K] V a y d) ⊗[K] V b c y) →ₗ[K]
      (V x c d ⊗[K] Module.Dual K (V x c d)) ⊗[K]
        ((V a b x ⊗[K] Module.Dual K (V a b x)) ⊗[K] (V a y d ⊗[K] V b c y)) :=
  (TensorProduct.assoc K (V x c d ⊗[K] Module.Dual K (V x c d))
      (V a b x ⊗[K] Module.Dual K (V a b x)) (V a y d ⊗[K] V b c y)).toLinearMap ∘ₗ
    (TensorProduct.congr
      (TensorProduct.tensorTensorTensorComm K (V x c d) (V a b x)
        (Module.Dual K (V x c d)) (Module.Dual K (V a b x)))
      (LinearEquiv.refl K (V a y d ⊗[K] V b c y))).toLinearMap ∘ₗ
    (TensorProduct.assoc K (V x c d ⊗[K] V a b x)
      (Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x))
      (V a y d ⊗[K] V b c y)).symm.toLinearMap ∘ₗ
    TensorProduct.mk K (V x c d ⊗[K] V a b x) _ (u ⊗ₜ[K] v) ∘ₗ
    (TensorProduct.assoc K (Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x))
      (V a y d) (V b c y)).toLinearMap

/-- Dual-vector contraction `*_{xc}^d *_{ab}^x (ξ ⊗ (u ⊗ v))` pairing `ξ` with `u ⊗ v`. -/
def contractSixJDualVec (a b c d x y : I) (u : V x c d) (v : V a b x) :
    (((Module.Dual K (V x c d) ⊗[K] Module.Dual K (V a b x)) ⊗[K] V a y d) ⊗[K] V b c y) →ₗ[K]
      V a y d ⊗[K] V b c y :=
  contractVec K (V a b x) (V a y d ⊗[K] V b c y) ∘ₗ
    contractVec K (V x c d)
      ((V a b x ⊗[K] Module.Dual K (V a b x)) ⊗[K] (V a y d ⊗[K] V b c y)) ∘ₗ
    rearrangeSixJDualVec a b c d x y u v

/-- Contraction identity `𝓕_{abc}^d|_y^x(u ⊗ v) = *_{xc}^d *_{ab}^x (F_{abc}^d|_y^x ⊗ (u ⊗ v))`. -/
theorem sixJComponent_eq_contract_sixJDualVec (F : FlipFamily K V) (a b c d x y : I)
    (u : V x c d) (v : V a b x) :
    sixJComponent F a b c d x y (u ⊗ₜ[K] v) =
      contractSixJDualVec a b c d x y u v (sixJDualVec F a b c d x y) := by
  let b_e := Module.Free.chooseBasis K (V x c d)
  let b_f := Module.Free.chooseBasis K (V a b x)
  let b_g := Module.Free.chooseBasis K (V a y d)
  let b_h := Module.Free.chooseBasis K (V b c y)
  let R := fun i j r s ↦
    (b_g.tensorProduct b_h).repr (sixJComponent F a b c d x y (b_e i ⊗ₜ[K] b_f j)) (r, s)
  have hR : ∀ i j, sixJComponent F a b c d x y (b_e i ⊗ₜ[K] b_f j) =
      ∑ r, ∑ s, R i j r s • (b_g r ⊗ₜ[K] b_h s) := by
    intro i j
    conv_lhs => rw [← (b_g.tensorProduct b_h).sum_repr
      (sixJComponent F a b c d x y (b_e i ⊗ₜ[K] b_f j))]
    rw [Fintype.sum_prod_type]
    simp only [Module.Basis.tensorProduct_apply]
    rfl
  rw [sixJDualVec_eq_sum_basis F a b c d x y b_e b_f b_g b_h R hR]
  simp only [map_sum, map_smul, contractSixJDualVec, LinearMap.comp_apply]
  have hterm : ∀ i j r s,
      contractVec K (V a b x) (V a y d ⊗[K] V b c y)
        (contractVec K (V x c d)
          ((V a b x ⊗[K] Module.Dual K (V a b x)) ⊗[K] (V a y d ⊗[K] V b c y))
          (rearrangeSixJDualVec a b c d x y u v
            (((b_e.dualBasis i ⊗ₜ[K] b_f.dualBasis j) ⊗ₜ[K] b_g r) ⊗ₜ[K] b_h s))) =
        (b_e.repr u i * b_f.repr v j) • (b_g r ⊗ₜ[K] b_h s) := by
    intro i j r s
    simp only [rearrangeSixJDualVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul, TensorProduct.mk_apply, TensorProduct.assoc_symm_tmul,
      TensorProduct.congr_tmul, TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.refl_apply,
      contractVec_tmul, Module.Basis.dualBasis_apply, map_smul]
    rw [smul_smul, mul_comm]
  simp only [hterm]
  conv_lhs =>
    rw [← b_e.sum_repr u, ← b_f.sum_repr v, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, hR i j,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, smul_smul]
  have hmul : b_e.repr u i * b_f.repr v j * R i j r s =
      R i j r s * (b_e.repr u i * b_f.repr v j) := by ring
  rw [hmul, ← smul_smul]

/-- Pairing the contracted dual vector `F_{abc}^d|_y^x` with `φ ⊗ ψ` reproduces `sixJTensor`. -/
theorem sixJDualVec_pair_eq_sixJTensor (F : FlipFamily K V) (a b c d x y : I)
    (u : V x c d) (v : V a b x) (φ : Module.Dual K (V a y d)) (ψ : Module.Dual K (V b c y)) :
    TensorProduct.dualDistrib K (V a y d) (V b c y) (φ ⊗ₜ[K] ψ)
      (contractSixJDualVec a b c d x y u v (sixJDualVec F a b c d x y)) =
      sixJTensor F a b c d x y (((u ⊗ₜ[K] v) ⊗ₜ[K] φ) ⊗ₜ[K] ψ) := by
  rw [← sixJComponent_eq_contract_sixJDualVec]
  rfl

end DualVector

end SixJTensor

/-! ### Tensor form of the pentagon relation -/

section TensorPentagon

/-- Target multilinear functional space for the contracted pentagon relation on the six external
modules `V y d e`, `V x c y`, `V a b x`, `(V a p e)*`, `(V b q p)*`, `(V c d q)*`. -/
abbrev PentagonTensorOut (K : Type uK) [CommRing K] {I : Type uI}
    (V : I → I → I → Type uV) [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]
    (a b c d e x y p q : I) : Type (max uK uV) :=
  ((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
    ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K] Module.Dual K (V c d q)) →ₗ[K] K

variable {K : Type uK} [CommRing K] {I : Type uI}
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

/-- First reordering step for `lhsReorder`: pairs `(V a z y, (V a z y)*)` with the external
tensors `V y d e` and `(V a p e)*`. -/
def lhsReorderStep3 (a b c d e x y z p q : I) :
    ((V a z y ⊗[K] Module.Dual K (V a z y)) ⊗[K]
      (((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
        ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K]
          Module.Dual K (V c d q)))) ≃ₗ[K]
      ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)) ⊗[K]
        ((V x c y ⊗[K] V a b x) ⊗[K]
          ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
            Module.Dual K (V a z y))) :=
  TensorProduct.congr (LinearEquiv.refl K _)
    (TensorProduct.congr (TensorProduct.assoc K (V y d e) (V x c y) (V a b x))
        (TensorProduct.assoc K (Module.Dual K (V a p e)) (Module.Dual K (V b q p))
          (Module.Dual K (V c d q))) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm K (V y d e) (V x c y ⊗[K] V a b x)
        (Module.Dual K (V a p e)) (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))) ≪≫ₗ
  TensorProduct.tensorTensorTensorComm K (V a z y) (Module.Dual K (V a z y))
    (V y d e ⊗[K] Module.Dual K (V a p e))
    ((V x c y ⊗[K] V a b x) ⊗[K] (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))) ≪≫ₗ
  TensorProduct.congr
    ((TensorProduct.leftComm K (V a z y) (V y d e) (Module.Dual K (V a p e))) ≪≫ₗ
      (TensorProduct.assoc K (V y d e) (V a z y) (Module.Dual K (V a p e))).symm)
    ((TensorProduct.leftComm K (Module.Dual K (V a z y)) (V x c y ⊗[K] V a b x)
        (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl K _)
        (TensorProduct.comm K (Module.Dual K (V a z y))
          (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))))

/-- Second reordering step for `lhsReorder`: interleaves `(V b c z, (V b c z)*)`. -/
def lhsReorderStep2 (a b c d e x y z p q : I) :
    ((V b c z ⊗[K] Module.Dual K (V b c z)) ⊗[K]
      (((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)) ⊗[K]
        ((V x c y ⊗[K] V a b x) ⊗[K]
          ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
            Module.Dual K (V a z y))))) ≃ₗ[K]
      (V b c z ⊗[K] ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))) ⊗[K]
        ((V x c y ⊗[K] V a b x) ⊗[K]
          (Module.Dual K (V b c z) ⊗[K]
            ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
              Module.Dual K (V a z y)))) :=
  TensorProduct.tensorTensorTensorComm K (V b c z) (Module.Dual K (V b c z))
    ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))
    ((V x c y ⊗[K] V a b x) ⊗[K]
      ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K] Module.Dual K (V a z y))) ≪≫ₗ
  TensorProduct.congr (LinearEquiv.refl K _)
    (TensorProduct.leftComm K (Module.Dual K (V b c z)) (V x c y ⊗[K] V a b x)
      ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K] Module.Dual K (V a z y)))

/-- Third reordering step for `lhsReorder`: interleaves `(V z d p, (V z d p)*)` and groups the
three tensor factors `(T₁, (T₂, T₃))`. -/
def lhsReorderStep1 (a b c d e x y z p q : I) :
    ((V z d p ⊗[K] Module.Dual K (V z d p)) ⊗[K]
      ((V b c z ⊗[K] ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))) ⊗[K]
        ((V x c y ⊗[K] V a b x) ⊗[K]
          (Module.Dual K (V b c z) ⊗[K]
            ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
              Module.Dual K (V a z y)))))) ≃ₗ[K]
      (((V z d p ⊗[K] V b c z) ⊗[K] Module.Dual K (V b q p)) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
        ((((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)) ⊗[K] Module.Dual K (V z d p)) ⊗[K]
          (((V x c y ⊗[K] V a b x) ⊗[K] Module.Dual K (V a z y)) ⊗[K] Module.Dual K (V b c z))) :=
  TensorProduct.tensorTensorTensorComm K (V z d p) (Module.Dual K (V z d p))
    (V b c z ⊗[K] ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)))
    ((V x c y ⊗[K] V a b x) ⊗[K]
      (Module.Dual K (V b c z) ⊗[K]
        ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K] Module.Dual K (V a z y)))) ≪≫ₗ
  TensorProduct.congr
    ((TensorProduct.assoc K (V z d p) (V b c z)
        ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))).symm ≪≫ₗ
      TensorProduct.comm K (V z d p ⊗[K] V b c z)
        ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)))
    ((TensorProduct.leftComm K (Module.Dual K (V z d p)) (V x c y ⊗[K] V a b x)
        (Module.Dual K (V b c z) ⊗[K]
          ((Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
            Module.Dual K (V a z y)))) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl K _)
        (TensorProduct.congr (LinearEquiv.refl K _)
            (TensorProduct.leftComm K (Module.Dual K (V b c z))
              (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))
              (Module.Dual K (V a z y))) ≪≫ₗ
          TensorProduct.leftComm K (Module.Dual K (V z d p))
            (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))
            (Module.Dual K (V b c z) ⊗[K] Module.Dual K (V a z y)) ≪≫ₗ
          TensorProduct.comm K (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))
            (Module.Dual K (V z d p) ⊗[K]
              (Module.Dual K (V b c z) ⊗[K] Module.Dual K (V a z y))) ≪≫ₗ
          TensorProduct.congr
            (TensorProduct.congr (LinearEquiv.refl K _)
              (TensorProduct.comm K (Module.Dual K (V b c z)) (Module.Dual K (V a z y))))
            (LinearEquiv.refl K _)) ≪≫ₗ
      (TensorProduct.assoc K (V x c y ⊗[K] V a b x)
        (Module.Dual K (V z d p) ⊗[K]
          (Module.Dual K (V a z y) ⊗[K] Module.Dual K (V b c z)))
        (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))).symm ≪≫ₗ
      TensorProduct.congr
        ((TensorProduct.leftComm K (V x c y ⊗[K] V a b x) (Module.Dual K (V z d p))
            (Module.Dual K (V a z y) ⊗[K] Module.Dual K (V b c z))) ≪≫ₗ
          TensorProduct.congr (LinearEquiv.refl K _)
            (TensorProduct.assoc K (V x c y ⊗[K] V a b x) (Module.Dual K (V a z y))
              (Module.Dual K (V b c z))).symm)
        (LinearEquiv.refl K _)) ≪≫ₗ
  TensorProduct.tensorTensorTensorComm K
    ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))
    (V z d p ⊗[K] V b c z)
    (Module.Dual K (V z d p) ⊗[K]
      (((V x c y ⊗[K] V a b x) ⊗[K] Module.Dual K (V a z y)) ⊗[K] Module.Dual K (V b c z)))
    (Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)) ≪≫ₗ
  TensorProduct.congr
    (TensorProduct.assoc K ((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e))
      (Module.Dual K (V z d p))
      (((V x c y ⊗[K] V a b x) ⊗[K] Module.Dual K (V a z y)) ⊗[K] Module.Dual K (V b c z))).symm
    (TensorProduct.assoc K (V z d p ⊗[K] V b c z) (Module.Dual K (V b q p))
      (Module.Dual K (V c d q))).symm ≪≫ₗ
  TensorProduct.comm K
    ((((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)) ⊗[K] Module.Dual K (V z d p)) ⊗[K]
      (((V x c y ⊗[K] V a b x) ⊗[K] Module.Dual K (V a z y)) ⊗[K] Module.Dual K (V b c z)))
    (((V z d p ⊗[K] V b c z) ⊗[K] Module.Dual K (V b q p)) ⊗[K] Module.Dual K (V c d q))

/-- Tensor-factor reordering grouping the three left-hand `6j`-symbol tensor arguments before
contraction along `(V z d p, (V z d p)*)`, `(V b c z, (V b c z)*)`, and `(V a z y, (V a z y)*)`. -/
def lhsReorder (a b c d e x y z p q : I) :
    ((V z d p ⊗[K] Module.Dual K (V z d p)) ⊗[K]
      ((V b c z ⊗[K] Module.Dual K (V b c z)) ⊗[K]
        ((V a z y ⊗[K] Module.Dual K (V a z y)) ⊗[K]
          (((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
            ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K]
              Module.Dual K (V c d q)))))) ≃ₗ[K]
      (((V z d p ⊗[K] V b c z) ⊗[K] Module.Dual K (V b q p)) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
        ((((V y d e ⊗[K] V a z y) ⊗[K] Module.Dual K (V a p e)) ⊗[K] Module.Dual K (V z d p)) ⊗[K]
          (((V x c y ⊗[K] V a b x) ⊗[K] Module.Dual K (V a z y)) ⊗[K] Module.Dual K (V b c z))) :=
  TensorProduct.congr (LinearEquiv.refl K _)
    (TensorProduct.congr (LinearEquiv.refl K _) (lhsReorderStep3 a b c d e x y z p q) ≪≫ₗ
      lhsReorderStep2 a b c d e x y z p q) ≪≫ₗ
  lhsReorderStep1 a b c d e x y z p q

/-- Tensor-factor reordering grouping the two right-hand `6j`-symbol tensor arguments before
contraction along `(V x q e, (V x q e)*)`. -/
def rhsReorder (a b c d e x y p q : I) :
    ((V x q e ⊗[K] Module.Dual K (V x q e)) ⊗[K]
      (((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
        ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K]
          Module.Dual K (V c d q)))) ≃ₗ[K]
      (((V y d e ⊗[K] V x c y) ⊗[K] Module.Dual K (V x q e)) ⊗[K] Module.Dual K (V c d q)) ⊗[K]
        (((V x q e ⊗[K] V a b x) ⊗[K] Module.Dual K (V a p e)) ⊗[K] Module.Dual K (V b q p)) :=
  TensorProduct.congr (LinearEquiv.refl K _)
    (TensorProduct.tensorTensorTensorComm K (V y d e ⊗[K] V x c y) (V a b x)
      (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) (Module.Dual K (V c d q))) ≪≫ₗ
  TensorProduct.tensorTensorTensorComm K (V x q e) (Module.Dual K (V x q e))
    ((V y d e ⊗[K] V x c y) ⊗[K] (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)))
    (V a b x ⊗[K] Module.Dual K (V c d q)) ≪≫ₗ
  TensorProduct.congr
    (TensorProduct.leftComm K (V x q e) (V y d e ⊗[K] V x c y)
      (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)))
    ((TensorProduct.leftComm K (Module.Dual K (V x q e)) (V a b x) (Module.Dual K (V c d q))) ≪≫ₗ
      TensorProduct.comm K (V a b x) (Module.Dual K (V x q e) ⊗[K] Module.Dual K (V c d q))) ≪≫ₗ
  TensorProduct.tensorTensorTensorComm K (V y d e ⊗[K] V x c y)
    (V x q e ⊗[K] (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)))
    (Module.Dual K (V x q e) ⊗[K] Module.Dual K (V c d q)) (V a b x) ≪≫ₗ
  TensorProduct.congr
    (TensorProduct.assoc K (V y d e ⊗[K] V x c y) (Module.Dual K (V x q e))
      (Module.Dual K (V c d q))).symm
    ((TensorProduct.rightComm K (V x q e)
        (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) (V a b x)) ≪≫ₗ
      (TensorProduct.assoc K (V x q e ⊗[K] V a b x) (Module.Dual K (V a p e))
        (Module.Dual K (V b q p))).symm)

/-- Uncontracted triple functional `T₁ ⊗ T₂ ⊗ T₃` reordered for `pentagonLHSContract`. -/
def lhsPreContract (a b c d e x y z p q : I)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z) :
    ((V z d p ⊗[K] Module.Dual K (V z d p)) ⊗[K]
      ((V b c z ⊗[K] Module.Dual K (V b c z)) ⊗[K]
        ((V a z y ⊗[K] Module.Dual K (V a z y)) ⊗[K]
          (((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
            ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K]
              Module.Dual K (V c d q)))))) →ₗ[K] K :=
  mulTensor T₁ (mulTensor T₂ T₃) ∘ₗ (lhsReorder a b c d e x y z p q).toLinearMap

/-- Uncontracted double functional `T₁ ⊗ T₂` reordered for `pentagonRHSContract`. -/
def rhsPreContract (a b c d e x y p q : I)
    (T₁ : SixJFunctional K V x c d e y q)
    (T₂ : SixJFunctional K V a b q e x p) :
    ((V x q e ⊗[K] Module.Dual K (V x q e)) ⊗[K]
      (((V y d e ⊗[K] V x c y) ⊗[K] V a b x) ⊗[K]
        ((Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p)) ⊗[K]
          Module.Dual K (V c d q)))) →ₗ[K] K :=
  mulTensor T₁ T₂ ∘ₗ (rhsReorder a b c d e x y p q).toLinearMap

section ContractOps

variable [∀ a b c, Module.Free K (V a b c)] [∀ a b c, Module.Finite K (V a b c)]

/-- Triple dual contraction `*_{zd}^p *_{bc}^z *_{az}^y (T₁ ⊗ T₂ ⊗ T₃)` on the left-hand side of
the tensor pentagon identity. -/
def pentagonLHSContract (a b c d e x y z p q : I)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z) :
    PentagonTensorOut K V a b c d e x y p q :=
  contractDual K (V a z y)
    ((V y d e ⊗[K] V x c y ⊗[K] V a b x) ⊗[K]
      (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)))
    (contractDual K (V b c z)
      ((V a z y ⊗[K] Module.Dual K (V a z y)) ⊗[K]
        ((V y d e ⊗[K] V x c y ⊗[K] V a b x) ⊗[K]
          (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q))))
      (contractDual K (V z d p)
        ((V b c z ⊗[K] Module.Dual K (V b c z)) ⊗[K]
          ((V a z y ⊗[K] Module.Dual K (V a z y)) ⊗[K]
            ((V y d e ⊗[K] V x c y ⊗[K] V a b x) ⊗[K]
              (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)))))
        (lhsPreContract a b c d e x y z p q T₁ T₂ T₃)))

/-- Single dual contraction `*_{xq}^e (T₁ ⊗ T₂)` on the right-hand side of the tensor pentagon
identity. -/
def pentagonRHSContract (a b c d e x y p q : I)
    (T₁ : SixJFunctional K V x c d e y q)
    (T₂ : SixJFunctional K V a b q e x p) :
    PentagonTensorOut K V a b c d e x y p q :=
  contractDual K (V x q e)
    ((V y d e ⊗[K] V x c y ⊗[K] V a b x) ⊗[K]
      (Module.Dual K (V a p e) ⊗[K] Module.Dual K (V b q p) ⊗[K] Module.Dual K (V c d q)))
    (rhsPreContract a b c d e x y p q T₁ T₂)

theorem pentagonLHSContract_smul_left (a b c d e x y z p q : I) (r : K)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z) :
    pentagonLHSContract a b c d e x y z p q (r • T₁) T₂ T₃ =
      r • pentagonLHSContract a b c d e x y z p q T₁ T₂ T₃ := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [pentagonLHSContract, contractDual_apply, lhsPreContract, mulTensor_smul_left,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem pentagonLHSContract_smul_mid (a b c d e x y z p q : I) (r : K)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z) :
    pentagonLHSContract a b c d e x y z p q T₁ (r • T₂) T₃ =
      r • pentagonLHSContract a b c d e x y z p q T₁ T₂ T₃ := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [pentagonLHSContract, contractDual_apply, lhsPreContract, mulTensor_smul_left,
    mulTensor_smul_right, LinearMap.comp_apply, LinearMap.smul_apply]

theorem pentagonLHSContract_smul_right (a b c d e x y z p q : I) (r : K)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z) :
    pentagonLHSContract a b c d e x y z p q T₁ T₂ (r • T₃) =
      r • pentagonLHSContract a b c d e x y z p q T₁ T₂ T₃ := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [pentagonLHSContract, contractDual_apply, lhsPreContract, mulTensor_smul_right,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem pentagonRHSContract_smul_left (a b c d e x y p q : I) (r : K)
    (T₁ : SixJFunctional K V x c d e y q)
    (T₂ : SixJFunctional K V a b q e x p) :
    pentagonRHSContract a b c d e x y p q (r • T₁) T₂ =
      r • pentagonRHSContract a b c d e x y p q T₁ T₂ := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [pentagonRHSContract, contractDual_apply, rhsPreContract, mulTensor_smul_left,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem pentagonRHSContract_smul_right (a b c d e x y p q : I) (r : K)
    (T₁ : SixJFunctional K V x c d e y q)
    (T₂ : SixJFunctional K V a b q e x p) :
    pentagonRHSContract a b c d e x y p q T₁ (r • T₂) =
      r • pentagonRHSContract a b c d e x y p q T₁ T₂ := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [pentagonRHSContract, contractDual_apply, rhsPreContract, mulTensor_smul_right,
    LinearMap.comp_apply, LinearMap.smul_apply]

theorem pentagonLHSContract_apply_tmul (a b c d e x y z p q : I)
    (T₁ : SixJFunctional K V b c d p z q)
    (T₂ : SixJFunctional K V a z d e y p)
    (T₃ : SixJFunctional K V a b c y x z)
    (u₁ : V y d e) (u₂ : V x c y) (u₃ : V a b x)
    (ψ₁ : Module.Dual K (V a p e)) (ψ₂ : Module.Dual K (V b q p)) (ψ₃ : Module.Dual K (V c d q)) :
    pentagonLHSContract a b c d e x y z p q T₁ T₂ T₃
      (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃) ⊗ₜ[K] ((ψ₁ ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)) =
      ∑ i : Module.Free.ChooseBasisIndex K (V a z y),
        ∑ j : Module.Free.ChooseBasisIndex K (V b c z),
          ∑ k : Module.Free.ChooseBasisIndex K (V z d p),
            T₁ (((Module.Free.chooseBasis K (V z d p) k ⊗ₜ[K]
                  Module.Free.chooseBasis K (V b c z) j) ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃) *
              (T₂ (((u₁ ⊗ₜ[K] Module.Free.chooseBasis K (V a z y) i) ⊗ₜ[K] ψ₁) ⊗ₜ[K]
                  (Module.Free.chooseBasis K (V z d p)).dualBasis k) *
                T₃ (((u₂ ⊗ₜ[K] u₃) ⊗ₜ[K]
                  (Module.Free.chooseBasis K (V a z y)).dualBasis i) ⊗ₜ[K]
                  (Module.Free.chooseBasis K (V b c z)).dualBasis j)) := by
  dsimp only [pentagonLHSContract]
  rw [contractDual_eq_sum_basis K (Module.Free.chooseBasis K (V a z y))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contractDual_eq_sum_basis K (Module.Free.chooseBasis K (V b c z))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [contractDual_eq_sum_basis K (Module.Free.chooseBasis K (V z d p))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lhsPreContract, lhsReorder, lhsReorderStep1, lhsReorderStep2, lhsReorderStep3,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, TensorProduct.leftComm_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, mulTensor_tmul]

theorem pentagonRHSContract_apply_tmul (a b c d e x y p q : I)
    (T₁ : SixJFunctional K V x c d e y q)
    (T₂ : SixJFunctional K V a b q e x p)
    (u₁ : V y d e) (u₂ : V x c y) (u₃ : V a b x)
    (ψ₁ : Module.Dual K (V a p e)) (ψ₂ : Module.Dual K (V b q p)) (ψ₃ : Module.Dual K (V c d q)) :
    pentagonRHSContract a b c d e x y p q T₁ T₂
      (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃) ⊗ₜ[K] ((ψ₁ ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)) =
      ∑ k : Module.Free.ChooseBasisIndex K (V x q e),
        T₁ (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] (Module.Free.chooseBasis K (V x q e)).dualBasis k) ⊗ₜ[K] ψ₃) *
          T₂ (((Module.Free.chooseBasis K (V x q e) k ⊗ₜ[K] u₃) ⊗ₜ[K] ψ₁) ⊗ₜ[K] ψ₂) := by
  dsimp only [pentagonRHSContract]
  rw [contractDual_eq_sum_basis K (Module.Free.chooseBasis K (V x q e))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [rhsPreContract, rhsReorder, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, TensorProduct.leftComm_tmul,
    TensorProduct.rightComm_tmul, TensorProduct.tensorTensorTensorComm_tmul, mulTensor_tmul]

private def tripleDualEval (A B C : Type*)
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (ψ₁ : Module.Dual K A) (ψ₂ : Module.Dual K B) (ψ₃ : Module.Dual K C) :
    Module.Dual K ((A ⊗[K] B) ⊗[K] C) :=
  TensorProduct.dualDistrib K (A ⊗[K] B) C
    (TensorProduct.dualDistrib K A B (ψ₁ ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)

private lemma tripleDualEval_tmul {A B C : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (ψ₁ : Module.Dual K A) (ψ₂ : Module.Dual K B) (ψ₃ : Module.Dual K C)
    (a : A) (b : B) (c : C) :
    tripleDualEval (K := K) A B C ψ₁ ψ₂ ψ₃ ((a ⊗ₜ[K] b) ⊗ₜ[K] c) =
      (ψ₁ a * ψ₂ b) * ψ₃ c :=
  rfl

private lemma sixJTensor_sum_dualBasis_left (F : FlipFamily K V) (a b c d x y : I)
    (v : V x c d ⊗[K] V a b x)
    (φ : Module.Dual K (V a y d)) (ψ : Module.Dual K (V b c y)) :
    ∑ i : Module.Free.ChooseBasisIndex K (V a y d),
      sixJTensor F a b c d x y
          ((v ⊗ₜ[K] (Module.Free.chooseBasis K (V a y d)).dualBasis i) ⊗ₜ[K] ψ) *
        φ (Module.Free.chooseBasis K (V a y d) i) =
      sixJTensor F a b c d x y ((v ⊗ₜ[K] φ) ⊗ₜ[K] ψ) := by
  let b₁ := Module.Free.chooseBasis K (V a y d)
  have hφ : φ = ∑ i, φ (b₁ i) • b₁.dualBasis i := by
    ext u
    conv_lhs => rw [← b₁.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.dualBasis_apply]
    ring
  conv_rhs => rw [hφ]
  simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sixJTensor_sum_dualBasis_right (F : FlipFamily K V) (a b c d x y : I)
    (v : V x c d ⊗[K] V a b x)
    (φ : Module.Dual K (V a y d)) (ψ : Module.Dual K (V b c y)) :
    ∑ j : Module.Free.ChooseBasisIndex K (V b c y),
      sixJTensor F a b c d x y
          ((v ⊗ₜ[K] φ) ⊗ₜ[K] (Module.Free.chooseBasis K (V b c y)).dualBasis j) *
        ψ (Module.Free.chooseBasis K (V b c y) j) =
      sixJTensor F a b c d x y ((v ⊗ₜ[K] φ) ⊗ₜ[K] ψ) := by
  let b₂ := Module.Free.chooseBasis K (V b c y)
  have hψ : ψ = ∑ j, ψ (b₂ j) • b₂.dualBasis j := by
    ext u
    conv_lhs => rw [← b₂.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.dualBasis_apply]
    ring
  conv_rhs => rw [hψ]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma tripleDualEval_lhs_step (F : FlipFamily K V) (a b c d e x y z p q : I)
    (u₁ : V y d e) (u₂ : V x c y) (u₃ : V a b x)
    (ψ₁ : Module.Dual K (V a p e)) (ψ₂ : Module.Dual K (V b q p)) (ψ₃ : Module.Dual K (V c d q)) :
    tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
      ((lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
        LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
        lTensorAssoc (V y d e) (sixJComponent F a b c y x z))
        ((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃)) =
      pentagonLHSContract a b c d e x y z p q
        (sixJTensor F b c d p z q)
        (sixJTensor F a z d e y p)
        (sixJTensor F a b c y x z)
        (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃) ⊗ₜ[K] ((ψ₁ ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)) := by
  let b_az := Module.Free.chooseBasis K (V a z y)
  let b_bc := Module.Free.chooseBasis K (V b c z)
  let b_ap := Module.Free.chooseBasis K (V a p e)
  let b_zd := Module.Free.chooseBasis K (V z d p)
  have hexp1 : sixJComponent F a b c y x z (u₂ ⊗ₜ[K] u₃) =
      ∑ i, ∑ j,
        sixJTensor F a b c y x z (((u₂ ⊗ₜ[K] u₃) ⊗ₜ[K] b_az.dualBasis i) ⊗ₜ[K] b_bc.dualBasis j) •
          (b_az i ⊗ₜ[K] b_bc j) := by
    conv_lhs =>
      rw [← (b_az.tensorProduct b_bc).sum_repr (sixJComponent F a b c y x z (u₂ ⊗ₜ[K] u₃))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sixJTensor_basis_repr, Module.Basis.tensorProduct_apply (R := K)]
  have hexp2 : ∀ i, sixJComponent F a z d e y p (u₁ ⊗ₜ[K] b_az i) =
      ∑ r, ∑ k,
        sixJTensor F a z d e y p
            (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) •
          (b_ap r ⊗ₜ[K] b_zd k) := by
    intro i
    conv_lhs => rw [← (b_ap.tensorProduct b_zd).sum_repr
      (sixJComponent F a z d e y p (u₁ ⊗ₜ[K] b_az i))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sixJTensor_basis_repr, Module.Basis.tensorProduct_apply (R := K)]
  simp only [LinearMap.comp_apply, lTensorAssoc_tmul, hexp1, TensorProduct.tmul_sum, map_sum]
  rw [pentagonLHSContract_apply_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, map_smul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, hexp2, TensorProduct.sum_tmul,
    map_sum, map_sum]
  have hinner : ∀ r,
      tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
        ((lTensorAssoc (V a p e) (sixJComponent F b c d p z q))
          ((∑ k,
              sixJTensor F a z d e y p
                  (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) •
                (b_ap r ⊗ₜ[K] b_zd k)) ⊗ₜ[K] b_bc j)) =
      ∑ k,
        tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
          ((lTensorAssoc (V a p e) (sixJComponent F b c d p z q))
            ((sixJTensor F a z d e y p
                (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) •
              (b_ap r ⊗ₜ[K] b_zd k)) ⊗ₜ[K] b_bc j)) := by
    intro r
    rw [TensorProduct.sum_tmul, map_sum, map_sum]
  simp_rw [hinner, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpair : ∀ r,
      tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
        ((TensorProduct.assoc K (V a p e) (V b q p) (V c d q)).symm
          (b_ap r ⊗ₜ[K] sixJComponent F b c d p z q (b_zd k ⊗ₜ[K] b_bc j))) =
      ψ₁ (b_ap r) * sixJTensor F b c d p z q (((b_zd k ⊗ₜ[K] b_bc j) ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃) := by
    intro r
    let b_bq := Module.Free.chooseBasis K (V b q p)
    let b_cd := Module.Free.chooseBasis K (V c d q)
    have hexp3 : sixJComponent F b c d p z q (b_zd k ⊗ₜ[K] b_bc j) =
        ∑ u, ∑ v,
          sixJTensor F b c d p z q (((b_zd k ⊗ₜ[K] b_bc j) ⊗ₜ[K] b_bq.dualBasis u) ⊗ₜ[K]
            b_cd.dualBasis v) • (b_bq u ⊗ₜ[K] b_cd v) := by
      conv_lhs => rw [← (b_bq.tensorProduct b_cd).sum_repr
        (sixJComponent F b c d p z q (b_zd k ⊗ₜ[K] b_bc j))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [sixJTensor_basis_repr, Module.Basis.tensorProduct_apply (R := K)]
    rw [hexp3, TensorProduct.tmul_sum, map_sum, map_sum]
    rw [sixJTensor_tmul, dualDistrib_tmul_apply_tensor_repr b_bq b_cd]
    simp only [sixJTensor_basis_repr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [TensorProduct.tmul_smul, map_smul, smul_eq_mul,
      TensorProduct.assoc_symm_tmul, tripleDualEval_tmul]
    ring
  have hsum_r := sixJTensor_sum_dualBasis_left F a z d e y p
    (u₁ ⊗ₜ[K] b_az i) ψ₁ (b_zd.dualBasis k)
  have hterm_r : ∀ r,
      tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
        ((lTensorAssoc (V a p e) (sixJComponent F b c d p z q))
          ((sixJTensor F a z d e y p
              (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) •
            (b_ap r ⊗ₜ[K] b_zd k)) ⊗ₜ[K] b_bc j)) =
      sixJTensor F a z d e y p
          (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) *
        (ψ₁ (b_ap r) *
          sixJTensor F b c d p z q (((b_zd k ⊗ₜ[K] b_bc j) ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)) := by
    intro r
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul, smul_eq_mul]
    dsimp only [lTensorAssoc_tmul]
    rw [hpair]
  simp_rw [hterm_r]
  simp only [smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  have hfactor : (∑ r,
      sixJTensor F a b c y x z (((u₂ ⊗ₜ[K] u₃) ⊗ₜ[K] b_az.dualBasis i) ⊗ₜ[K] b_bc.dualBasis j) *
        sixJTensor F a z d e y p
          (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) *
        ψ₁ (b_ap r)) =
      sixJTensor F a b c y x z (((u₂ ⊗ₜ[K] u₃) ⊗ₜ[K] b_az.dualBasis i) ⊗ₜ[K] b_bc.dualBasis j) *
        (∑ r,
          sixJTensor F a z d e y p
            (((u₁ ⊗ₜ[K] b_az i) ⊗ₜ[K] b_ap.dualBasis r) ⊗ₜ[K] b_zd.dualBasis k) *
          ψ₁ (b_ap r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hfactor, hsum_r]
  ring

private lemma tripleDualEval_rhs (F : FlipFamily K V) (a b c d e x y p q : I)
    (u₁ : V y d e) (u₂ : V x c y) (u₃ : V a b x)
    (ψ₁ : Module.Dual K (V a p e)) (ψ₂ : Module.Dual K (V b q p)) (ψ₃ : Module.Dual K (V c d q)) :
    tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
      ((LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
        swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
        LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q))
        ((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃)) =
      pentagonRHSContract a b c d e x y p q
        (sixJTensor F x c d e y q)
        (sixJTensor F a b q e x p)
        (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃) ⊗ₜ[K] ((ψ₁ ⊗ₜ[K] ψ₂) ⊗ₜ[K] ψ₃)) := by
  let b_xq := Module.Free.chooseBasis K (V x q e)
  let b_cd := Module.Free.chooseBasis K (V c d q)
  have hexp : sixJComponent F x c d e y q (u₁ ⊗ₜ[K] u₂) =
      ∑ k, ∑ l,
        sixJTensor F x c d e y q (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] b_xq.dualBasis k) ⊗ₜ[K] b_cd.dualBasis l) •
          (b_xq k ⊗ₜ[K] b_cd l) := by
    conv_lhs =>
      rw [← (b_xq.tensorProduct b_cd).sum_repr (sixJComponent F x c d e y q (u₁ ⊗ₜ[K] u₂))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sixJTensor_basis_repr, Module.Basis.tensorProduct_apply (R := K)]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hexp, TensorProduct.sum_tmul, map_sum]
  rw [pentagonRHSContract_apply_tmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_l := sixJTensor_sum_dualBasis_right F x c d e y q
    (u₁ ⊗ₜ[K] u₂) (b_xq.dualBasis k) ψ₃
  rw [← hsum_l, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [(swap23 (V x q e) (V c d q) (V a b x)).map_smul, map_smul, map_smul,
    swap23_tmul, LinearMap.rTensor_tmul, smul_eq_mul]
  have hpair : tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
      (sixJComponent F a b q e x p (b_xq k ⊗ₜ[K] u₃) ⊗ₜ[K] b_cd l) =
      sixJTensor F a b q e x p (((b_xq k ⊗ₜ[K] u₃) ⊗ₜ[K] ψ₁) ⊗ₜ[K] ψ₂) * ψ₃ (b_cd l) :=
    rfl
  rw [hpair]
  ring

/-- Tensor form of the pentagon relation: if `F` is a solution of the
pentagon relation over a finite colour set `I` and finite free `K`-modules `V a b c`, then for all
`a, b, c, d, e, x, y, p, q : I`,
`∑ z : I, *_{zd}^p *_{bc}^z *_{az}^y (𝔽_{bcd}^p|_q^z ⊗ 𝔽_{azd}^e|_p^y ⊗ 𝔽_{abc}^y|_z^x) =`
`*_{xq}^e (𝔽_{xcd}^e|_q^y ⊗ 𝔽_{abq}^e|_p^x)`. -/
theorem sixJTensor_pentagon_eq [Fintype I] {F : FlipFamily K V} (hF : IsPentagonSolution F)
    (a b c d e x y p q : I) :
    ∑ z : I,
      pentagonLHSContract a b c d e x y z p q
        (sixJTensor F b c d p z q)
        (sixJTensor F a z d e y p)
        (sixJTensor F a b c y x z) =
    pentagonRHSContract a b c d e x y p q
      (sixJTensor F x c d e y q)
      (sixJTensor F a b q e x p) := by
  ext u₁ u₂ u₃ ψ₁ ψ₂ ψ₃
  simp only [LinearMap.sum_apply, LinearMap.restrictScalars_apply, TensorProduct.curry_apply,
    TensorProduct.AlgebraTensorModule.curry_apply]
  have hcomp := congr_arg
    (fun f ↦ tripleDualEval (K := K) (V a p e) (V b q p) (V c d q) ψ₁ ψ₂ ψ₃
      (f ((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃)))
    (sixJComponent_pentagon_eq hF a b c d e x y p q)
  simp only [LinearMap.sum_apply, map_sum, tripleDualEval_lhs_step, tripleDualEval_rhs] at hcomp
  exact hcomp

/-- Converse of `sixJTensor_pentagon_eq` at the component level: over finite free `K`-modules, the
contracted tensor pentagon identity implies `sixJComponent_pentagon_eq`. -/
theorem sixJComponent_eq_of_sixJTensor_eq [Fintype I] {F : FlipFamily K V}
    (hT : ∀ a b c d e x y p q : I,
      ∑ z : I,
        pentagonLHSContract a b c d e x y z p q
          (sixJTensor F b c d p z q)
          (sixJTensor F a z d e y p)
          (sixJTensor F a b c y x z) =
      pentagonRHSContract a b c d e x y p q
        (sixJTensor F x c d e y q)
        (sixJTensor F a b q e x p))
    (a b c d e x y p q : I) :
    ∑ z : I,
      lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
        LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
        lTensorAssoc (V y d e) (sixJComponent F a b c y x z) =
      LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
        swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
        LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q) := by
  let b₁ := Module.Free.chooseBasis K (V a p e)
  let b₂ := Module.Free.chooseBasis K (V b q p)
  let b₃ := Module.Free.chooseBasis K (V c d q)
  let bCod := (b₁.tensorProduct b₂).tensorProduct b₃
  ext u₁ u₂ u₃
  apply bCod.repr.injective
  ext ⟨⟨r, s⟩, t⟩
  have hcoord : ∀ w : (V a p e ⊗[K] V b q p) ⊗[K] V c d q,
      bCod.repr w ((r, s), t) =
        tripleDualEval (K := K) (V a p e) (V b q p) (V c d q)
          (b₁.dualBasis r) (b₂.dualBasis s) (b₃.dualBasis t) w := by
    intro w
    conv_rhs => rw [← bCod.sum_repr w]
    rw [map_sum]
    rw [Finset.sum_eq_single ((r, s), t)]
    · simp [bCod, tripleDualEval_tmul]
    · intro ⟨⟨r', s'⟩, t'⟩ _ hne
      have hne' : ¬ (r = r' ∧ s = s' ∧ t = t') := by
        intro ⟨hr, hs, ht⟩
        subst hr; subst hs; subst ht
        exact hne rfl
      simp only [bCod, Module.Basis.tensorProduct_apply, map_smul, tripleDualEval_tmul,
        Module.Basis.dualBasis_apply_self, smul_eq_mul]
      by_cases hr : r = r'
      · by_cases hs : s = s'
        · have ht : t ≠ t' := fun ht ↦ hne' ⟨hr, hs, ht⟩
          simp [Ne.symm ht]
        · simp [Ne.symm hs]
      · simp [Ne.symm hr]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcoord, hcoord]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.restrictScalars_apply,
    TensorProduct.curry_apply, TensorProduct.AlgebraTensorModule.curry_apply]
  have hcomp := DFunLike.congr_fun (hT a b c d e x y p q)
    (((u₁ ⊗ₜ[K] u₂) ⊗ₜ[K] u₃) ⊗ₜ[K]
      ((b₁.dualBasis r ⊗ₜ[K] b₂.dualBasis s) ⊗ₜ[K] b₃.dualBasis t))
  simp only [LinearMap.sum_apply, ← tripleDualEval_lhs_step, ← tripleDualEval_rhs] at hcomp
  exact hcomp

/-- Over a finite colour set `I` and finite free `K`-modules, `F` satisfies `IsPentagonSolution F`
if its `6j`-symbol tensors satisfy the contracted pentagon identity. -/
theorem isPentagonSolution_of_sixJTensor_eq [Fintype I] {F : FlipFamily K V}
    (hT : ∀ a b c d e x y p q : I,
      ∑ z : I,
        pentagonLHSContract a b c d e x y z p q
          (sixJTensor F b c d p z q)
          (sixJTensor F a z d e y p)
          (sixJTensor F a b c y x z) =
      pentagonRHSContract a b c d e x y p q
        (sixJTensor F x c d e y q)
        (sixJTensor F a b q e x p)) :
    IsPentagonSolution F :=
  isPentagonSolution_of_sixJComponent_eq (sixJComponent_eq_of_sixJTensor_eq hT)

/-- Equivalence between `IsPentagonSolution F` and the contracted `6j`-symbol tensor pentagon
identity over a finite colour set `I` and finite free `K`-modules. -/
theorem isPentagonSolution_iff_sixJTensor_eq [Fintype I] (F : FlipFamily K V) :
    IsPentagonSolution F ↔
      ∀ a b c d e x y p q : I,
        ∑ z : I,
          pentagonLHSContract a b c d e x y z p q
            (sixJTensor F b c d p z q)
            (sixJTensor F a z d e y p)
            (sixJTensor F a b c y x z) =
        pentagonRHSContract a b c d e x y p q
          (sixJTensor F x c d e y q)
          (sixJTensor F a b q e x p) :=
  ⟨sixJTensor_pentagon_eq, isPentagonSolution_of_sixJTensor_eq⟩

end ContractOps

end TensorPentagon

/-! ### Normalized tensor form and tetrahedral symmetry -/

section NormalizedSymbols

variable {K : Type uK} [CommRing K] {I : Type uI}
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

/-- Normalized `6j`-symbol tensor `|a b x; c d y| = w_y⁻¹ • 𝔽_{abc}^d|_y^x` for unit weights
`w : I → Kˣ`. -/
def normSixJSymbol (F : FlipFamily K V) (w : I → Kˣ) (a b c d x y : I) :
    SixJFunctional K V a b c d x y :=
  (w y)⁻¹ • sixJTensor F a b c d x y

theorem normSixJSymbol_def (F : FlipFamily K V) (w : I → Kˣ) (a b c d x y : I) :
    normSixJSymbol F w a b c d x y = (w y)⁻¹ • sixJTensor F a b c d x y :=
  rfl

@[simp, grind =]
theorem normSixJSymbol_apply (F : FlipFamily K V) (w : I → Kˣ) (a b c d x y : I)
    (t : ((V x c d ⊗[K] V a b x) ⊗[K] Module.Dual K (V a y d)) ⊗[K] Module.Dual K (V b c y)) :
    normSixJSymbol F w a b c d x y t = ((w y)⁻¹ : Kˣ) • sixJTensor F a b c d x y t :=
  rfl

/-- Inverse relation `𝔽_{abc}^d|_y^x = w_y • |a b x; c d y|`. -/
theorem sixJTensor_eq_smul_normSixJSymbol (F : FlipFamily K V) (w : I → Kˣ) (a b c d x y : I) :
    sixJTensor F a b c d x y = (w y : K) • normSixJSymbol F w a b c d x y := by
  refine LinearMap.ext fun t ↦ ?_
  simp only [normSixJSymbol, LinearMap.smul_apply, Units.smul_def, smul_eq_mul, ← mul_assoc,
    Units.mul_inv, one_mul]

section NormalizedPentagon

variable [∀ a b c, Module.Free K (V a b c)] [∀ a b c, Module.Finite K (V a b c)]

private lemma normSixJSymbol_lhs_summand_eq (F : FlipFamily K V) (w : I → Kˣ)
    (a b c d e x y z p q : I) :
    (w z : K) •
      pentagonLHSContract a b c d e x y z p q
        (normSixJSymbol F w b c d p z q)
        (normSixJSymbol F w a z d e y p)
        (normSixJSymbol F w a b c y x z) =
    (((w q)⁻¹ * (w p)⁻¹ : Kˣ) : K) •
      pentagonLHSContract a b c d e x y z p q
        (sixJTensor F b c d p z q)
        (sixJTensor F a z d e y p)
        (sixJTensor F a b c y x z) := by
  simp only [normSixJSymbol, Units.smul_def, pentagonLHSContract_smul_left,
    pentagonLHSContract_smul_mid, pentagonLHSContract_smul_right]
  refine LinearMap.ext fun t ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, Units.val_mul]
  generalize pentagonLHSContract a b c d e x y z p q
    (sixJTensor F b c d p z q) (sixJTensor F a z d e y p) (sixJTensor F a b c y x z) t = X
  calc
    (w z : K) * (((w z)⁻¹ : Kˣ) * (((w p)⁻¹ : Kˣ) * (((w q)⁻¹ : Kˣ) * X)))
      = (((w z : K) * ((w z)⁻¹ : Kˣ)) * (((w q)⁻¹ : Kˣ) * ((w p)⁻¹ : Kˣ))) * X := by ring
    _ = (((w q)⁻¹ : Kˣ) * ((w p)⁻¹ : Kˣ)) * X := by
      rw [Units.mul_inv, one_mul]

private lemma normSixJSymbol_rhs_eq (F : FlipFamily K V) (w : I → Kˣ)
    (a b c d e x y p q : I) :
    pentagonRHSContract a b c d e x y p q
      (normSixJSymbol F w x c d e y q)
      (normSixJSymbol F w a b q e x p) =
    (((w q)⁻¹ * (w p)⁻¹ : Kˣ) : K) •
      pentagonRHSContract a b c d e x y p q
        (sixJTensor F x c d e y q)
        (sixJTensor F a b q e x p) := by
  simp only [normSixJSymbol, Units.smul_def, pentagonRHSContract_smul_left,
    pentagonRHSContract_smul_right]
  refine LinearMap.ext fun t ↦ ?_
  simp only [LinearMap.smul_apply, smul_eq_mul, Units.val_mul]
  ring

/-- Normalized tensor form of the pentagon relation (`\label{Theorem:Symbols}`, with the third
left-hand factor `normSixJSymbol F w a b c y x z` matching the proof of the theorem):
for any pentagon solution `F` over a finite colour set `I` and finite free `K`-modules,
`∑ z : I, w_z • *_{zd}^p *_{bc}^z *_{az}^y (|b c z; d p q| ⊗ |a z y; d e p| ⊗ |a b x; c y z|) =`
`*_{xq}^e (|x c y; d e q| ⊗ |a b x; q e p|)`. -/
theorem normSixJSymbol_pentagon_eq [Fintype I] {F : FlipFamily K V} (hF : IsPentagonSolution F)
    (w : I → Kˣ) (a b c d e x y p q : I) :
    ∑ z : I,
      (w z : K) •
        pentagonLHSContract a b c d e x y z p q
          (normSixJSymbol F w b c d p z q)
          (normSixJSymbol F w a z d e y p)
          (normSixJSymbol F w a b c y x z) =
    pentagonRHSContract a b c d e x y p q
      (normSixJSymbol F w x c d e y q)
      (normSixJSymbol F w a b q e x p) := by
  simp only [normSixJSymbol_lhs_summand_eq, normSixJSymbol_rhs_eq, ← Finset.smul_sum]
  rw [sixJTensor_pentagon_eq hF a b c d e x y p q]

/-- Over a finite colour set `I` and finite free `K`-modules, `F` satisfies `IsPentagonSolution F`
if its normalized `6j`-symbols satisfy the normalized pentagon identity for some unit weight
family `w : I → Kˣ`. -/
theorem isPentagonSolution_of_normSixJSymbol_eq [Fintype I] {F : FlipFamily K V} (w : I → Kˣ)
    (hS : ∀ a b c d e x y p q : I,
      ∑ z : I,
        (w z : K) •
          pentagonLHSContract a b c d e x y z p q
            (normSixJSymbol F w b c d p z q)
            (normSixJSymbol F w a z d e y p)
            (normSixJSymbol F w a b c y x z) =
      pentagonRHSContract a b c d e x y p q
        (normSixJSymbol F w x c d e y q)
        (normSixJSymbol F w a b q e x p)) :
    IsPentagonSolution F := by
  refine isPentagonSolution_of_sixJTensor_eq fun a b c d e x y p q ↦ ?_
  have h1 := congr_arg (((w q * w p : Kˣ) : K) • ·) (hS a b c d e x y p q)
  simp only [normSixJSymbol_lhs_summand_eq, normSixJSymbol_rhs_eq, ← Finset.smul_sum] at h1
  have hunit : ((w q * w p : Kˣ) : K) * (((w q)⁻¹ * (w p)⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul]
    have hg : (w q * w p) * ((w q)⁻¹ * (w p)⁻¹) = 1 := by
      rw [mul_comm (w q), mul_assoc, ← mul_assoc (w q), mul_inv_cancel, one_mul, mul_inv_cancel]
    rw [hg, Units.val_one]
  simpa only [← mul_smul, hunit, one_smul] using h1

/-- Equivalence between `IsPentagonSolution F` and the normalized `6j`-symbol pentagon identity
for any unit weight family `w : I → Kˣ`. -/
theorem isPentagonSolution_iff_normSixJSymbol_eq [Fintype I] (F : FlipFamily K V) (w : I → Kˣ) :
    IsPentagonSolution F ↔
      ∀ a b c d e x y p q : I,
        ∑ z : I,
          (w z : K) •
            pentagonLHSContract a b c d e x y z p q
              (normSixJSymbol F w b c d p z q)
              (normSixJSymbol F w a z d e y p)
              (normSixJSymbol F w a b c y x z) =
        pentagonRHSContract a b c d e x y p q
          (normSixJSymbol F w x c d e y q)
          (normSixJSymbol F w a b q e x p) :=
  ⟨fun hF ↦ normSixJSymbol_pentagon_eq hF w, isPentagonSolution_of_normSixJSymbol_eq w⟩

end NormalizedPentagon

/-- Tetrahedral symmetry condition on a normalized `6j`-symbol family over a uniform state
module `M`: `|a b x; c d y| = |b a x; d c y| = |y d a; x b c|` for all `a, b, c, d, x, y : I`. -/
def IsSymmetricNormSixJSymbol {M : Type uV} [AddCommGroup M] [Module K M]
    (F : FlipFamily K (fun _ _ _ : I ↦ M)) (w : I → Kˣ) : Prop :=
  ∀ a b c d x y : I,
    normSixJSymbol F w a b c d x y = normSixJSymbol F w b a d c x y ∧
      normSixJSymbol F w a b c d x y = normSixJSymbol F w y d x b a c

theorem isSymmetricNormSixJSymbol_def {M : Type uV} [AddCommGroup M] [Module K M]
    (F : FlipFamily K (fun _ _ _ : I ↦ M)) (w : I → Kˣ) :
    IsSymmetricNormSixJSymbol F w =
      ∀ a b c d x y : I,
        normSixJSymbol F w a b c d x y = normSixJSymbol F w b a d c x y ∧
          normSixJSymbol F w a b c d x y = normSixJSymbol F w y d x b a c :=
  rfl

@[simp, grind =]
theorem isSymmetricNormSixJSymbol_iff {M : Type uV} [AddCommGroup M] [Module K M]
    (F : FlipFamily K (fun _ _ _ : I ↦ M)) (w : I → Kˣ) :
    IsSymmetricNormSixJSymbol F w ↔
      ∀ a b c d x y : I,
        normSixJSymbol F w a b c d x y = normSixJSymbol F w b a d c x y ∧
          normSixJSymbol F w a b c d x y = normSixJSymbol F w y d x b a c :=
  Iff.rfl

end NormalizedSymbols

/-! ### Erratum disproof for the misprinted third LHS factor in `\label{Theorem:Symbols}` -/

section ErratumCounterexample

/-- Diagonal-flip family on `I = ZMod 2`, `K = ℚ`, `V_{ab}^c = ℚ` induced by addition in
`ZMod 2`. -/
def zmod2Flip : FlipFamily ℚ (fun _ _ _ : ZMod 2 ↦ ℚ) :=
  flipFamilyOfComponents fun a b c d x y ↦
    if x = a + b ∧ y = b + c ∧ a + b + c = d then LinearMap.id else 0

/-- Unit weights `w 0 = 1` and `w 1 = 2` on `ZMod 2`. -/
def zmod2Weights : ZMod 2 → ℚˣ
  | 0 => 1
  | 1 => Units.mk0 2 (by norm_num)

private lemma swap23_rat_self :
    swap23 (K := ℚ) ℚ ℚ ℚ = LinearMap.id := by
  ext
  simp

private lemma lTensorAssoc_ite_rat (P : Prop) [Decidable P] :
    lTensorAssoc ℚ (if P then (LinearMap.id : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ) else 0) =
      if P then LinearMap.id else 0 := by
  split_ifs <;> simp

private lemma rTensor_ite_rat (P : Prop) [Decidable P] :
    LinearMap.rTensor ℚ (if P then (LinearMap.id : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ) else 0) =
      if P then LinearMap.id else 0 := by
  split_ifs <;> simp

private lemma ite_id_comp_rat (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (LinearMap.id : (ℚ ⊗[ℚ] ℚ) ⊗[ℚ] ℚ →ₗ[ℚ] (ℚ ⊗[ℚ] ℚ) ⊗[ℚ] ℚ) else 0) ∘ₗ
      (if Q then LinearMap.id else 0) =
      if P ∧ Q then LinearMap.id else 0 := by
  split_ifs <;> simp_all

/-- `zmod2Flip` is a genuine solution of the algebraic pentagon relation. -/
theorem isPentagonSolution_zmod2Flip : IsPentagonSolution zmod2Flip := by
  refine isPentagonSolution_of_sixJComponent_eq fun a b c d e x y p q ↦ ?_
  dsimp only [zmod2Flip]
  simp only [sixJComponent_flipFamilyOfComponents, swap23_rat_self, LinearMap.id_comp,
    lTensorAssoc_ite_rat, rTensor_ite_rat, ite_id_comp_rat]
  rw [Finset.sum_eq_single (b + c)]
  · split_ifs with hL hR hR
    · rfl
    · exfalso
      rcases hL with ⟨⟨-, rfl, rfl⟩, ⟨-, -, rfl⟩, ⟨rfl, -, rfl⟩⟩
      exact hR ⟨⟨rfl, by ring, by ring⟩, ⟨rfl, rfl, by ring⟩⟩
    · exfalso
      rcases hR with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, -⟩⟩
      exact hL ⟨⟨rfl, rfl, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨rfl, rfl, rfl⟩⟩
    · rfl
  · intro z _ hz
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.1 hz
  · intro hbc
    exact absurd (Finset.mem_univ (b + c)) hbc

/-- `zmod2Flip` is nonzero. -/
theorem zmod2Flip_ne_zero : zmod2Flip ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun
    (congr_arg (fun G ↦ sixJComponent G (0 : ZMod 2) 0 0 0 0 0) h0)
    ((1 : ℚ) ⊗ₜ[ℚ] 1)
  simp only [zmod2Flip, sixJComponent_flipFamilyOfComponents, add_zero, and_self, ↓reduceIte,
    LinearMap.id_apply, sixJComponent_zero, LinearMap.zero_apply] at h1
  have h2 : (1 : ℚ) = 0 := by
    simpa using congr_arg (TensorProduct.lid ℚ ℚ) h1
  norm_num at h2

/-- Disproof of the misprinted third left-hand factor in `\label{Theorem:Symbols}`
(`main.tex`, lines 461--463): on the genuine nontrivial pentagon solution `zmod2Flip` over
`I = ZMod 2`, `K = ℚ`, `V_{ab}^c = ℚ` with unit weights `w 0 = 1`, `w 1 = 2`, replacing the
third left-hand symbol `|a b x; c y z|` by the printed `|a b x; q e p|` yields `1 = 1 / 2` at
`(a, b, c, d, e, x, y, p, q) = (0, 1, 0, 1, 0, 1, 1, 0, 1)`. -/
theorem printed_theoremSymbols_misprint_false :
    ¬ (∀ (a b c d e x y p q : ZMod 2),
      ∑ z : ZMod 2,
        (zmod2Weights z : ℚ) •
          pentagonLHSContract a b c d e x y z p q
            (normSixJSymbol zmod2Flip zmod2Weights b c d p z q)
            (normSixJSymbol zmod2Flip zmod2Weights a z d e y p)
            (normSixJSymbol zmod2Flip zmod2Weights a b q e x p) =
      pentagonRHSContract a b c d e x y p q
        (normSixJSymbol zmod2Flip zmod2Weights x c d e y q)
        (normSixJSymbol zmod2Flip zmod2Weights a b q e x p)) := by
  intro h
  have hinst := DFunLike.congr_fun
    (h 0 1 0 1 0 1 1 0 1)
    ((((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ]
      (((LinearMap.id : Module.Dual ℚ ℚ) ⊗ₜ[ℚ] (LinearMap.id : Module.Dual ℚ ℚ)) ⊗ₜ[ℚ]
        (LinearMap.id : Module.Dual ℚ ℚ)))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    pentagonLHSContract_apply_tmul, pentagonRHSContract_apply_tmul] at hinst
  have hpair : ∀ (a b c d x y : ZMod 2) (u v : ℚ)
      (φ ψ : Module.Dual ℚ ℚ),
      normSixJSymbol zmod2Flip zmod2Weights a b c d x y (((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] φ) ⊗ₜ[ℚ] ψ) =
        (u * v * φ 1 * ψ 1) *
          (if x = a + b ∧ y = b + c ∧ a + b + c = d then
            (((zmod2Weights y)⁻¹ : ℚˣ) : ℚ) else 0) := by
    intro a b c d x y u v φ ψ
    rw [normSixJSymbol_apply, sixJTensor_tmul]
    dsimp only [zmod2Flip]
    rw [sixJComponent_flipFamilyOfComponents]
    split_ifs with hc
    · simp only [LinearMap.id_apply, TensorProduct.dualDistrib_apply, Units.smul_def, smul_eq_mul]
      have hφ : φ u = u * φ 1 := by
        have hu : φ u = φ (u • (1 : ℚ)) := by simp
        rw [hu, map_smul, smul_eq_mul]
      have hψ : ψ v = v * ψ 1 := by
        have hv : ψ v = ψ (v • (1 : ℚ)) := by simp
        rw [hv, map_smul, smul_eq_mul]
      rw [hφ, hψ]
      ring
    · simp only [LinearMap.zero_apply, map_zero, smul_zero, mul_zero]
  simp only [hpair] at hinst
  have hsum_q : ∀ (C : ℚ),
      (∑ i : Module.Free.ChooseBasisIndex ℚ ℚ,
        C * ((Module.Free.chooseBasis ℚ ℚ i : ℚ) *
          ((Module.Free.chooseBasis ℚ ℚ).dualBasis i : Module.Dual ℚ ℚ) 1)) = C := by
    intro C
    let b' := Module.Free.chooseBasis ℚ ℚ
    have h0 : (1 : ℚ) = ∑ i, b'.repr 1 i * b' i := by
      conv_lhs => rw [← b'.sum_repr 1]
      simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    conv_rhs => rw [← mul_one C, h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.dualBasis_apply, mul_comm]
  simp only [LinearMap.id_apply, one_mul, mul_one] at hinst
  have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hz, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hinst
  rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim ((by decide : ¬ ((0 : ZMod 2) = 1 + 0 ∧
        (1 : ZMod 2) = 0 + 1 ∧ (1 : ZMod 2) + 0 + 1 = 0)) h')),
    ite_eq_right_iff.mpr (fun h' ↦ False.elim ((by decide : ¬ ((1 : ZMod 2) = 0 + 0 ∧
        (0 : ZMod 2) = 0 + 1 ∧ (0 : ZMod 2) + 0 + 1 = 0)) h')),
    ite_eq_left_iff.mpr (fun h' ↦ absurd (by decide : (1 : ZMod 2) = 0 + 1 ∧
        (0 : ZMod 2) = 1 + 1 ∧ (0 : ZMod 2) + 1 + 1 = 0) h'),
    ite_eq_left_iff.mpr (fun h' ↦ absurd (by decide : (1 : ZMod 2) = 1 + 0 ∧
        (1 : ZMod 2) = 0 + 1 ∧ (1 : ZMod 2) + 0 + 1 = 0) h')] at hinst
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add] at hinst
  have h1 :
      (∑ x, ∑ x_1, ∑ x_2,
        ((Module.Free.chooseBasis ℚ ℚ x_2 : ℚ) * (Module.Free.chooseBasis ℚ ℚ x_1 : ℚ) *
            ↑(zmod2Weights 1)⁻¹) *
          (((Module.Free.chooseBasis ℚ ℚ x : ℚ) *
              ((Module.Free.chooseBasis ℚ ℚ).dualBasis x_2 : Module.Dual ℚ ℚ) 1 *
              ↑(zmod2Weights 0)⁻¹) *
            (((Module.Free.chooseBasis ℚ ℚ).dualBasis x : Module.Dual ℚ ℚ) 1 *
              ((Module.Free.chooseBasis ℚ ℚ).dualBasis x_1 : Module.Dual ℚ ℚ) 1 *
              ↑(zmod2Weights 0)⁻¹))) =
      ↑(zmod2Weights 1)⁻¹ * (↑(zmod2Weights 0)⁻¹ * ↑(zmod2Weights 0)⁻¹) := by
    trans (∑ x, ∑ x_1, ∑ x_2,
      (((↑(zmod2Weights 1)⁻¹ * (↑(zmod2Weights 0)⁻¹ * ↑(zmod2Weights 0)⁻¹)) *
          ((Module.Free.chooseBasis ℚ ℚ x : ℚ) *
            ((Module.Free.chooseBasis ℚ ℚ).dualBasis x : Module.Dual ℚ ℚ) 1)) *
        ((Module.Free.chooseBasis ℚ ℚ x_1 : ℚ) *
          ((Module.Free.chooseBasis ℚ ℚ).dualBasis x_1 : Module.Dual ℚ ℚ) 1)) *
      ((Module.Free.chooseBasis ℚ ℚ x_2 : ℚ) *
        ((Module.Free.chooseBasis ℚ ℚ).dualBasis x_2 : Module.Dual ℚ ℚ) 1))
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦
        Finset.sum_congr rfl fun x_2 _ ↦ ?_
      ring
    · simp_rw [hsum_q]
  have h2 :
      (∑ x,
        (((Module.Free.chooseBasis ℚ ℚ).dualBasis x : Module.Dual ℚ ℚ) 1 *
            ↑(zmod2Weights 1)⁻¹) *
          ((Module.Free.chooseBasis ℚ ℚ x : ℚ) * ↑(zmod2Weights 0)⁻¹)) =
      ↑(zmod2Weights 1)⁻¹ * ↑(zmod2Weights 0)⁻¹ := by
    trans (∑ x,
      (↑(zmod2Weights 1)⁻¹ * ↑(zmod2Weights 0)⁻¹) *
        ((Module.Free.chooseBasis ℚ ℚ x : ℚ) *
          ((Module.Free.chooseBasis ℚ ℚ).dualBasis x : Module.Dual ℚ ℚ) 1))
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    · exact hsum_q _
  rw [h1, h2] at hinst
  norm_num [zmod2Weights] at hinst

end ErratumCounterexample

end Papers.arxiv_2402_16682
