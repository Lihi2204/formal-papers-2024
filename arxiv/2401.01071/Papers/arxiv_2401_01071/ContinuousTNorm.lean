module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ResiduatedTriangularNorm
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompleteSublattice

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Continuous Triangular Norms, Idempotent Sublattice, and T-Norm Square Roots

This module formalizes continuous triangular norms on the real unit interval $[0, 1]$, their
induced commutative unital quantale structure, the closed complete sublattice of idempotent
elements $\mathbf{Idm}_T$, the t-norm square-root operation $x_T^{1/2}$ and its Galois
adjunction, and the idempotent separating lemma under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.IsContinuousTNorm`, `Papers.arxiv_2401_01071.TNormQuantale`,
  `Papers.arxiv_2401_01071.IsContinuousTNorm.isQuantale_tNormQuantale`: continuity predicate
  for t-norms, join preservation, and commutative unital quantale instance.
- `Papers.arxiv_2401_01071.idemSet`, `Papers.arxiv_2401_01071.idemCompleteSublattice`:
  idempotent set $\mathbf{Idm}_T$ and its complete sublattice structure.
- `Papers.arxiv_2401_01071.tnormSqrt`, `Papers.arxiv_2401_01071.le_tnormSqrt_iff`,
  `Papers.arxiv_2401_01071.tnormSqrtPairSet`: t-norm square root, Galois connection, and
  associated complete sublattice pair relation.
- `Papers.arxiv_2401_01071.apply_eq_min_of_mem_idemSet_between`: idempotent separating property
  $T(x, y) = \min(x, y)$ whenever $x \le p \le y$ for an idempotent $p \in \mathbf{Idm}_T$.

## Source correspondence

From `main.tex`:

- Section 2 preliminaries (lines 159–176): `IsContinuousTNorm`, `isContinuousTNorm_godel`,
  `isContinuousTNorm_product`, `isContinuousTNorm_lukasiewicz`, `IsContinuousTNorm.mul_sSup`,
  `IsContinuousTNorm.sSup_mul`, `IsContinuousTNorm.mul_iSup`, `TNormQuantale`,
  `IsContinuousTNorm.isQuantale_tNormQuantale`, `idemSet`, `idemCompleteSublattice`.
- Lemma 2.2 (`\label{contain idem}`, lines 204–207): `apply_eq_min_of_mem_idemSet_between`,
  `apply_eq_left_of_mem_idemSet_between`, `apply_eq_min_of_mem_idemSet_uIcc`.
- Example 3.4(1)–(2) (lines 440–458): `tnormSqrt`, `isGreatest_tnormSqrt`, `le_tnormSqrt_iff`,
  `mul_self_le_and_le_tnormSqrt_iff`, `tnormSqrtPairSet`, `swap_mem_tnormSqrtPairSet`,
  `sSup_mem_tnormSqrtPairSet`, `sInf_mem_tnormSqrtPairSet`, `mul_mem_tnormSqrtPairSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open unitInterval

section ContinuousTNormAndQuantale

/-- A triangular norm $T$ on $[0, 1]$ is continuous if $(x, y) \mapsto T(x, y)$ is continuous on
$[0, 1]^2$ with respect to the product topology. -/
def IsContinuousTNorm (T : TNorm) : Prop := Continuous (fun p : I × I ↦ T p.1 p.2)

/-- Definitional expansion of `IsContinuousTNorm`. -/
lemma isContinuousTNorm_def (T : TNorm) :
    IsContinuousTNorm T = Continuous (fun p : I × I ↦ T p.1 p.2) := rfl

/-- Unfolding characterization of `IsContinuousTNorm`. -/
@[simp, grind =] lemma isContinuousTNorm_iff {T : TNorm} :
    IsContinuousTNorm T ↔ Continuous (fun p : I × I ↦ T p.1 p.2) := Iff.rfl

/-- Joint continuity of a continuous triangular norm on $[0, 1]^2$. -/
lemma IsContinuousTNorm.continuous {T : TNorm} (hT : IsContinuousTNorm T) :
    Continuous (fun p : I × I ↦ T p.1 p.2) := hT

/-- Left-slice continuity $x \mapsto T(x, y)$ for a continuous t-norm $T$. -/
lemma IsContinuousTNorm.continuous_left {T : TNorm} (hT : IsContinuousTNorm T) (y : I) :
    Continuous (fun x : I ↦ T x y) := hT.comp (continuous_id.prodMk continuous_const)

/-- Right-slice continuity $y \mapsto T(x, y)$ for a continuous t-norm $T$. -/
lemma IsContinuousTNorm.continuous_right {T : TNorm} (hT : IsContinuousTNorm T) (x : I) :
    Continuous (fun y : I ↦ T x y) := hT.comp (continuous_const.prodMk continuous_id)

/-- Diagonal continuity $x \mapsto T(x, x)$ for a continuous t-norm $T$. -/
lemma IsContinuousTNorm.continuous_diag {T : TNorm} (hT : IsContinuousTNorm T) :
    Continuous (fun x : I ↦ T x x) := hT.comp (continuous_id.prodMk continuous_id)

/-- Every continuous t-norm is residuated. -/
lemma IsContinuousTNorm.isResiduated {T : TNorm} (hT : IsContinuousTNorm T) : T.IsResiduated :=
  T.isResiduated_of_continuous hT

/-- The Gödel t-norm $x \wedge y$ is continuous. -/
lemma isContinuousTNorm_godel : IsContinuousTNorm TNorm.godel := TNorm.continuous_godel

/-- The product t-norm $x \cdot y$ is continuous. -/
lemma isContinuousTNorm_product : IsContinuousTNorm TNorm.product := TNorm.continuous_product

/-- The Łukasiewicz t-norm $\max(0, x + y - 1)$ is continuous. -/
lemma isContinuousTNorm_lukasiewicz : IsContinuousTNorm TNorm.lukasiewicz :=
  TNorm.continuous_lukasiewicz

private instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

@[simp] private lemma bot_unitInterval_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma top_unitInterval_eq_one : (⊤ : I) = 1 := rfl

/-- For a continuous t-norm $T$, left translation $y \mapsto T(x, y)$ distributes over arbitrary
suprema in $[0, 1]$ (including $\sup \emptyset = 0$). -/
theorem IsContinuousTNorm.mul_sSup {T : TNorm} (hT : IsContinuousTNorm T) (x : I) (S : Set I) :
    T x (sSup S) = ⨆ y ∈ S, T x y := by
  apply eq_of_forall_ge_iff; intro z
  rw [T.comm x (sSup S), ← T.le_resid_iff hT x z (sSup S), sSup_le_iff, iSup₂_le_iff]
  exact forall₂_congr fun y _ ↦ by rw [T.le_resid_iff hT x z y, T.comm y x]

/-- For a continuous t-norm $T$, right translation $x \mapsto T(x, y)$ distributes over arbitrary
suprema in $[0, 1]$. -/
theorem IsContinuousTNorm.sSup_mul {T : TNorm} (hT : IsContinuousTNorm T) (S : Set I) (y : I) :
    T (sSup S) y = ⨆ x ∈ S, T x y := by
  rw [T.comm (sSup S) y, hT.mul_sSup y S]; simp only [T.comm y]

/-- Image-set form of left join preservation for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.mul_sSup_image {T : TNorm} (hT : IsContinuousTNorm T)
    (x : I) (S : Set I) : T x (sSup S) = sSup (T x '' S) := by rw [hT.mul_sSup, sSup_image]

/-- Image-set form of right join preservation for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.sSup_mul_image {T : TNorm} (hT : IsContinuousTNorm T)
    (S : Set I) (y : I) : T (sSup S) y = sSup ((fun x ↦ T x y) '' S) := by
  rw [hT.sSup_mul, sSup_image]

/-- Indexed supremum preservation on the right for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.mul_iSup {T : TNorm} (hT : IsContinuousTNorm T)
    {ι : Sort*} (x : I) (f : ι → I) : T x (⨆ i, f i) = ⨆ i, T x (f i) := by
  rw [iSup, hT.mul_sSup, iSup_range]

/-- Indexed supremum preservation on the left for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.iSup_mul {T : TNorm} (hT : IsContinuousTNorm T)
    {ι : Sort*} (f : ι → I) (y : I) : T (⨆ i, f i) y = ⨆ i, T (f i) y := by
  rw [iSup, hT.sSup_mul, iSup_range]

/-- Wrapper equipping $[0, 1]$ with the commutative monoid multiplication of a given triangular
norm $T$ and unit $1$, witnessing the commutative unital quantale $([0, 1], T, 1)$. -/
structure TNormQuantale (_ : TNorm) where
  /-- Underlying value in $[0, 1]$. -/
  val : I

namespace TNormQuantale

/-- Extensionality for `TNormQuantale T`. -/
@[ext] lemma ext {T : TNorm} {x y : TNormQuantale T} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instLE (T : TNorm) : LE (TNormQuantale T) := ⟨fun x y ↦ x.val ≤ y.val⟩
instance instLT (T : TNorm) : LT (TNormQuantale T) := ⟨fun x y ↦ x.val < y.val⟩
instance instMax (T : TNorm) : Max (TNormQuantale T) := ⟨fun x y ↦ ⟨x.val ⊔ y.val⟩⟩
instance instMin (T : TNorm) : Min (TNormQuantale T) := ⟨fun x y ↦ ⟨x.val ⊓ y.val⟩⟩
noncomputable instance instSupSet (T : TNorm) : SupSet (TNormQuantale T) :=
  ⟨fun S ↦ ⟨sSup (val '' S)⟩⟩
noncomputable instance instInfSet (T : TNorm) : InfSet (TNormQuantale T) :=
  ⟨fun S ↦ ⟨sInf (val '' S)⟩⟩
instance instTop (T : TNorm) : Top (TNormQuantale T) := ⟨⟨1⟩⟩
instance instBot (T : TNorm) : Bot (TNormQuantale T) := ⟨⟨0⟩⟩

/-- Complete lattice structure on `TNormQuantale T` inherited from $[0, 1]$. -/
noncomputable instance instCompleteLattice (T : TNorm) : CompleteLattice (TNormQuantale T) :=
  Function.Injective.completeLattice val (fun _ _ ↦ ext) .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ by change sSup (val '' S) = _; rw [sSup_image])
    (fun S ↦ by change sInf (val '' S) = _; rw [sInf_image]) rfl rfl

/-- Commutative monoid structure on `TNormQuantale T` with multiplication $T$ and unit $1$. -/
instance instCommMonoid (T : TNorm) : CommMonoid (TNormQuantale T) where
  mul x y := ⟨T x.val y.val⟩
  mul_assoc _ _ _ := ext (by exact T.assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := ext (by exact T.one_left _)
  mul_one _ := ext (by exact T.one_right _)
  mul_comm _ _ := ext (by exact T.comm _ _)

/-- Multiplication in `TNormQuantale T` evaluates via $T$. -/
@[simp, grind =] lemma val_mul (T : TNorm) (x y : TNormQuantale T) :
    (x * y).val = T x.val y.val := rfl

/-- Unit in `TNormQuantale T` evaluates to $1 \in [0, 1]$. -/
@[simp, grind =] lemma val_one (T : TNorm) : (1 : TNormQuantale T).val = 1 := rfl

/-- Supremum in `TNormQuantale T` evaluates via `sSup` in $[0, 1]$. -/
@[simp] lemma val_sSup (T : TNorm) (S : Set (TNormQuantale T)) :
    (sSup S).val = sSup (val '' S) := rfl

/-- Indexed supremum in `TNormQuantale T` evaluates via `iSup` in $[0, 1]$. -/
@[simp] lemma val_iSup {ι : Sort*} (T : TNorm) (f : ι → TNormQuantale T) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by rw [iSup, val_sSup, sSup_image, iSup_range]

end TNormQuantale

/-- Every continuous triangular norm $T$ makes $([0, 1], T, 1)$ into a commutative unital
quantale. -/
theorem IsContinuousTNorm.isQuantale_tNormQuantale {T : TNorm} (hT : IsContinuousTNorm T) :
    IsQuantale (TNormQuantale T) where
  mul_sSup_distrib x S := le_antisymm
    (by
      change T x.val (sSup (TNormQuantale.val '' S)) ≤ (⨆ y ∈ S, x * y).val
      rw [hT.mul_sSup]
      refine iSup₂_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact le_iSup₂_of_le (f := fun y (_ : y ∈ S) ↦ x * y) y hy le_rfl)
    (iSup₂_le fun y hy ↦ T.mono le_rfl (le_sSup (Set.mem_image_of_mem _ hy)))
  sSup_mul_distrib S y := le_antisymm
    (by
      change T (sSup (TNormQuantale.val '' S)) y.val ≤ (⨆ x ∈ S, x * y).val
      rw [hT.sSup_mul]
      refine iSup₂_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_iSup₂_of_le (f := fun x (_ : x ∈ S) ↦ x * y) x hx le_rfl)
    (iSup₂_le fun x hx ↦ T.mono (le_sSup (Set.mem_image_of_mem _ hx)) le_rfl)

lemma isClosed_sSup_mem_of_nonempty {C : Set I} (hC : IsClosed C) (hne : C.Nonempty) :
    sSup C ∈ C := closure_minimal Set.Subset.rfl hC ((isLUB_sSup C).mem_closure hne)

lemma isClosed_sSup_mem {C : Set I} (hC : IsClosed C) (h0 : (0 : I) ∈ C)
    {S : Set I} (hS : S ⊆ C) : sSup S ∈ C := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa only [sSup_empty, bot_unitInterval_eq_zero] using h0
  · exact closure_minimal hS hC ((isLUB_sSup S).mem_closure hne)

lemma isClosed_sInf_mem {C : Set I} (hC : IsClosed C) (h1 : (1 : I) ∈ C)
    {S : Set I} (hS : S ⊆ C) : sInf S ∈ C := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa only [sInf_empty, top_unitInterval_eq_one] using h1
  · exact closure_minimal hS hC ((isGLB_sInf S).mem_closure hne)

/-- The set $\mathbf{Idm}_T = \{x \in [0, 1] \mid T(x, x) = x\}$ of idempotent elements of $T$. -/
def idemSet (T : TNorm) : Set I := {x : I | T x x = x}

/-- Definitional expansion of `idemSet`. -/
lemma idemSet_def (T : TNorm) : idemSet T = {x : I | T x x = x} := rfl

/-- Membership criterion for `idemSet T`. -/
@[simp, grind =] lemma mem_idemSet_iff {T : TNorm} {x : I} : x ∈ idemSet T ↔ T x x = x := Iff.rfl

/-- Zero is idempotent for every triangular norm $T$. -/
lemma zero_mem_idemSet (T : TNorm) : (0 : I) ∈ idemSet T := T.zero_left 0

/-- One is idempotent for every triangular norm $T$. -/
lemma one_mem_idemSet (T : TNorm) : (1 : I) ∈ idemSet T := T.one_left 1

/-- For a continuous t-norm $T$, the idempotent set $\mathbf{Idm}_T$ is closed in $[0, 1]$. -/
lemma isClosed_idemSet {T : TNorm} (hT : IsContinuousTNorm T) : IsClosed (idemSet T) :=
  isClosed_eq hT.continuous_diag continuous_id

/-- Arbitrary suprema of idempotent elements of any t-norm $T$ are idempotent. -/
lemma sSup_mem_idemSet {T : TNorm} {S : Set I} (hS : S ⊆ idemSet T) : sSup S ∈ idemSet T :=
  le_antisymm (T.le_left _ _) (sSup_le fun _ hx ↦
    (hS hx).symm.trans_le (T.mono (le_sSup hx) (le_sSup hx)))

/-- For a continuous t-norm $T$, arbitrary infima of idempotent elements are idempotent. -/
lemma sInf_mem_idemSet {T : TNorm} (hT : IsContinuousTNorm T) {S : Set I}
    (hS : S ⊆ idemSet T) : sInf S ∈ idemSet T :=
  isClosed_sInf_mem (isClosed_idemSet hT) (one_mem_idemSet T) hS

/-- The idempotent elements of a continuous t-norm $T$ form a complete sublattice of $[0, 1]$. -/
noncomputable def idemCompleteSublattice (T : TNorm) (hT : IsContinuousTNorm T) :
    CompleteSublattice I :=
  CompleteSublattice.mk' (idemSet T) (fun _ hS ↦ sSup_mem_idemSet hS)
    (fun _ hS ↦ sInf_mem_idemSet hT hS)

/-- Carrier coercion of `idemCompleteSublattice`. -/
@[simp] lemma coe_idemCompleteSublattice (T : TNorm) (hT : IsContinuousTNorm T) :
    (idemCompleteSublattice T hT : Set I) = idemSet T := rfl

/-- Membership in `idemCompleteSublattice` coincides with `idemSet`. -/
@[simp, grind =] lemma mem_idemCompleteSublattice_iff {T : TNorm} {hT : IsContinuousTNorm T}
    {x : I} : x ∈ idemCompleteSublattice T hT ↔ x ∈ idemSet T := Iff.rfl

/-- The t-norm square root $x_T^{1/2} = \sup \{z \in [0, 1] \mid T(z, z) \le x\}$ of $x$. -/
noncomputable def tnormSqrt (T : TNorm) (x : I) : I := sSup {z : I | T z z ≤ x}

/-- Definitional expansion of `tnormSqrt`. -/
lemma tnormSqrt_def (T : TNorm) (x : I) : tnormSqrt T x = sSup {z : I | T z z ≤ x} := rfl

/-- Any $z \in [0, 1]$ with $T(z, z) \le x$ lies below `tnormSqrt T x`. -/
lemma le_tnormSqrt_of_mul_self_le {T : TNorm} {x z : I} (h : T z z ≤ x) : z ≤ tnormSqrt T x :=
  le_sSup h

/-- For a continuous t-norm $T$, the t-norm square of `tnormSqrt T x` is bounded by $x$. -/
lemma mul_self_tnormSqrt_le {T : TNorm} (hT : IsContinuousTNorm T) (x : I) :
    T (tnormSqrt T x) (tnormSqrt T x) ≤ x := by
  refine isClosed_sSup_mem (isClosed_le hT.continuous_diag continuous_const) ?_ Set.Subset.rfl
  simp only [Set.mem_ofPred_eq, T.zero_left, nonneg']

/-- For a continuous t-norm $T$, `tnormSqrt T x` is the greatest element of
$\{z \in [0, 1] \mid T(z, z) \le x\}$. -/
theorem isGreatest_tnormSqrt {T : TNorm} (hT : IsContinuousTNorm T) (x : I) :
    IsGreatest {z : I | T z z ≤ x} (tnormSqrt T x) :=
  ⟨mul_self_tnormSqrt_le hT x, fun _ hz ↦ le_tnormSqrt_of_mul_self_le hz⟩

/-- Galois adjunction characterization of `tnormSqrt` for a continuous t-norm $T$:
$z \le x_T^{1/2} \iff T(z, z) \le x$. -/
@[grind =] theorem le_tnormSqrt_iff {T : TNorm} (hT : IsContinuousTNorm T) {x z : I} :
    z ≤ tnormSqrt T x ↔ T z z ≤ x :=
  ⟨fun hz ↦ (T.mono hz hz).trans (mul_self_tnormSqrt_le hT x), le_tnormSqrt_of_mul_self_le⟩

/-- Diagonal squaring $z \mapsto T(z, z)$ and `tnormSqrt T` form a Galois connection. -/
lemma galoisConnection_mul_self_tnormSqrt {T : TNorm} (hT : IsContinuousTNorm T) :
    GaloisConnection (fun z : I ↦ T z z) (tnormSqrt T) := fun _ _ ↦ (le_tnormSqrt_iff hT).symm

/-- Monotonicity of `tnormSqrt T`. -/
lemma tnormSqrt_mono (T : TNorm) : Monotone (tnormSqrt T) :=
  fun _ _ hxy ↦ sSup_le_sSup fun _ hz ↦ hz.trans hxy

/-- The t-norm square root of $1$ is $1$. -/
@[simp] lemma tnormSqrt_one (T : TNorm) : tnormSqrt T 1 = 1 :=
  le_antisymm le_one' (le_tnormSqrt_of_mul_self_le le_one')

/-- For a continuous t-norm $T$, `tnormSqrt T` preserves arbitrary infima. -/
lemma tnormSqrt_sInf {T : TNorm} (hT : IsContinuousTNorm T) (S : Set I) :
    tnormSqrt T (sInf S) = ⨅ x ∈ S, tnormSqrt T x :=
  (galoisConnection_mul_self_tnormSqrt hT).u_sInf

/-- For a continuous t-norm $T$, diagonal squaring $z \mapsto T(z, z)$ preserves arbitrary
suprema in $[0, 1]$. -/
lemma mul_self_sSup {T : TNorm} (hT : IsContinuousTNorm T) (S : Set I) :
    T (sSup S) (sSup S) = ⨆ z ∈ S, T z z :=
  (galoisConnection_mul_self_tnormSqrt hT).l_sSup

/-- Symmetric characterization of $T(x, x) \le y \le x_T^{1/2}$. -/
lemma mul_self_le_and_le_tnormSqrt_iff {T : TNorm} (hT : IsContinuousTNorm T) {x y : I} :
    T x x ≤ y ∧ y ≤ tnormSqrt T x ↔ T x x ≤ y ∧ T y y ≤ x := by rw [le_tnormSqrt_iff hT]

/-- Submultiplicativity of `tnormSqrt` with respect to $T$. -/
lemma mul_tnormSqrt_le_tnormSqrt_mul {T : TNorm} (hT : IsContinuousTNorm T) (x₁ x₂ : I) :
    T (tnormSqrt T x₁) (tnormSqrt T x₂) ≤ tnormSqrt T (T x₁ x₂) := by
  rw [le_tnormSqrt_iff hT]
  have hc : T (T (tnormSqrt T x₁) (tnormSqrt T x₂)) (T (tnormSqrt T x₁) (tnormSqrt T x₂)) =
      T (T (tnormSqrt T x₁) (tnormSqrt T x₁)) (T (tnormSqrt T x₂) (tnormSqrt T x₂)) := by
    rw [T.assoc, ← T.assoc (tnormSqrt T x₂), T.comm (tnormSqrt T x₂) (tnormSqrt T x₁),
      T.assoc, ← T.assoc]
  exact hc.trans_le (T.mono (mul_self_tnormSqrt_le hT x₁) (mul_self_tnormSqrt_le hT x₂))

/-- The pair relation $S = \{(x, y) \in [0, 1]^2 \mid T(x, x) \le y \le x_T^{1/2}\}$. -/
def tnormSqrtPairSet (T : TNorm) : Set (I × I) :=
  {p : I × I | T p.1 p.1 ≤ p.2 ∧ p.2 ≤ tnormSqrt T p.1}

/-- Membership characterization for `tnormSqrtPairSet`. -/
@[simp, grind =] lemma mem_tnormSqrtPairSet_iff {T : TNorm} {p : I × I} :
    p ∈ tnormSqrtPairSet T ↔ T p.1 p.1 ≤ p.2 ∧ p.2 ≤ tnormSqrt T p.1 := Iff.rfl

/-- Symmetry of `tnormSqrtPairSet T` under coordinate swap when $T$ is continuous. -/
lemma swap_mem_tnormSqrtPairSet {T : TNorm} (hT : IsContinuousTNorm T) {p : I × I}
    (hp : p ∈ tnormSqrtPairSet T) : p.swap ∈ tnormSqrtPairSet T := by
  rcases p with ⟨x, y⟩
  rw [mem_tnormSqrtPairSet_iff, mul_self_le_and_le_tnormSqrt_iff hT] at hp ⊢
  exact hp.symm

/-- Closure of `tnormSqrtPairSet T` under arbitrary suprema in $[0, 1]^2$. -/
lemma sSup_mem_tnormSqrtPairSet {T : TNorm} (hT : IsContinuousTNorm T) {U : Set (I × I)}
    (hU : U ⊆ tnormSqrtPairSet T) : sSup U ∈ tnormSqrtPairSet T := by
  rw [mem_tnormSqrtPairSet_iff, mul_self_le_and_le_tnormSqrt_iff hT, Prod.fst_sSup, Prod.snd_sSup,
    mul_self_sSup hT, mul_self_sSup hT]
  refine ⟨iSup₂_le fun _ ⟨p, hpU, hxeq⟩ ↦ ?_, iSup₂_le fun _ ⟨p, hpU, hyeq⟩ ↦ ?_⟩
  · subst hxeq
    exact ((mul_self_le_and_le_tnormSqrt_iff hT).mp (hU hpU)).1.trans
      (le_sSup (Set.mem_image_of_mem Prod.snd hpU))
  · subst hyeq
    exact ((mul_self_le_and_le_tnormSqrt_iff hT).mp (hU hpU)).2.trans
      (le_sSup (Set.mem_image_of_mem Prod.fst hpU))

/-- Closure of `tnormSqrtPairSet T` under arbitrary infima in $[0, 1]^2$. -/
lemma sInf_mem_tnormSqrtPairSet {T : TNorm} (hT : IsContinuousTNorm T) {U : Set (I × I)}
    (hU : U ⊆ tnormSqrtPairSet T) : sInf U ∈ tnormSqrtPairSet T := by
  rw [mem_tnormSqrtPairSet_iff, mul_self_le_and_le_tnormSqrt_iff hT, Prod.fst_sInf, Prod.snd_sInf]
  refine ⟨le_sInf fun _ ⟨p, hpU, hyeq⟩ ↦ ?_, le_sInf fun _ ⟨p, hpU, hxeq⟩ ↦ ?_⟩
  · subst hyeq
    have hle : sInf (Prod.fst '' U) ≤ p.1 := sInf_le (Set.mem_image_of_mem Prod.fst hpU)
    exact (T.mono hle hle).trans ((mul_self_le_and_le_tnormSqrt_iff hT).mp (hU hpU)).1
  · subst hxeq
    have hle : sInf (Prod.snd '' U) ≤ p.2 := sInf_le (Set.mem_image_of_mem Prod.snd hpU)
    exact (T.mono hle hle).trans ((mul_self_le_and_le_tnormSqrt_iff hT).mp (hU hpU)).2

/-- Closure of `tnormSqrtPairSet T` under componentwise application of $T$. -/
lemma mul_mem_tnormSqrtPairSet {T : TNorm} (hT : IsContinuousTNorm T) {p q : I × I}
    (hp : p ∈ tnormSqrtPairSet T) (hq : q ∈ tnormSqrtPairSet T) :
    (T p.1 q.1, T p.2 q.2) ∈ tnormSqrtPairSet T := by
  rw [mem_tnormSqrtPairSet_iff, mul_self_le_and_le_tnormSqrt_iff hT] at hp hq ⊢
  have hcomm (a b : I) : T (T a b) (T a b) = T (T a a) (T b b) := by
    rw [T.assoc, ← T.assoc b, T.comm b a, T.assoc, ← T.assoc]
  exact ⟨(hcomm p.1 q.1).trans_le (T.mono hp.1 hq.1),
    (hcomm p.2 q.2).trans_le (T.mono hp.2 hq.2)⟩

end ContinuousTNormAndQuantale

section IdempotentSeparatingLemma

/-- If $p$ is idempotent for a continuous t-norm $T$ and $x \le p$, then $T(x, p) = x$. -/
lemma apply_idem_eq_left_of_le {T : TNorm} (hT : IsContinuousTNorm T) {p x : I}
    (hp : p ∈ idemSet T) (hxp : x ≤ p) : T x p = x := by
  have hmem : x ∈ Set.Icc (T x p) (T p p) := ⟨T.le_left x p, hxp.trans_eq hp.symm⟩
  rcases intermediate_value_Icc hxp (hT.continuous_left p).continuousOn hmem with ⟨w, -, hw⟩
  dsimp only at hw; rw [← hw, T.assoc, hp]

/-- If $p$ is idempotent for a continuous t-norm $T$ and $x \le p$, then $T(p, x) = x$. -/
lemma apply_idem_eq_right_of_le {T : TNorm} (hT : IsContinuousTNorm T) {p x : I}
    (hp : p ∈ idemSet T) (hxp : x ≤ p) : T p x = x := by
  rw [T.comm, apply_idem_eq_left_of_le hT hp hxp]

/-- For a continuous t-norm $T$ and an idempotent element $p \in \mathbf{Idm}_T$, whenever
$x \le p \le y$ one has $T(x, y) = \min(x, y)$. -/
theorem apply_eq_min_of_mem_idemSet_between {T : TNorm} (hT : IsContinuousTNorm T) {p x y : I}
    (hp : p ∈ idemSet T) (hxp : x ≤ p) (hpy : p ≤ y) : T x y = min x y := by
  rw [min_eq_left (hxp.trans hpy)]
  exact le_antisymm (T.le_left x y)
    ((apply_idem_eq_left_of_le hT hp hxp).symm.trans_le (T.mono le_rfl hpy))

/-- Under the hypotheses of `apply_eq_min_of_mem_idemSet_between`, $T(x, y) = x$. -/
lemma apply_eq_left_of_mem_idemSet_between {T : TNorm} (hT : IsContinuousTNorm T) {p x y : I}
    (hp : p ∈ idemSet T) (hxp : x ≤ p) (hpy : p ≤ y) : T x y = x := by
  rw [apply_eq_min_of_mem_idemSet_between hT hp hxp hpy, min_eq_left (hxp.trans hpy)]

/-- Symmetric unordered-interval form: if an idempotent element $p$ lies between $x$ and $y$,
then $T(x, y) = \min(x, y)$. -/
lemma apply_eq_min_of_mem_idemSet_uIcc {T : TNorm} (hT : IsContinuousTNorm T) {p x y : I}
    (hp : p ∈ idemSet T) (hxy : p ∈ Set.uIcc x y) : T x y = min x y := by
  rcases le_total x y with h | h
  · rw [Set.uIcc_of_le h] at hxy; exact apply_eq_min_of_mem_idemSet_between hT hp hxy.1 hxy.2
  · rw [Set.uIcc_of_ge h] at hxy; rw [T.comm, min_comm]
    exact apply_eq_min_of_mem_idemSet_between hT hp hxy.1 hxy.2

/-- For a continuous t-norm $T$, $\mathbf{Idm}_T$ is closed under $T$. -/
lemma mul_mem_idemSet {T : TNorm} (hT : IsContinuousTNorm T) {x y : I}
    (hx : x ∈ idemSet T) (hy : y ∈ idemSet T) : T x y ∈ idemSet T := by
  rcases le_total x y with hxy | hyx
  · rwa [apply_eq_left_of_mem_idemSet_between hT hx le_rfl hxy]
  · rwa [T.comm, apply_eq_left_of_mem_idemSet_between hT hy le_rfl hyx]

lemma mul_mem_Icc_of_idem {T : TNorm} {a b x y : I} (ha : a ∈ idemSet T)
    (hb : b ∈ idemSet T) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    T x y ∈ Set.Icc a b :=
  ⟨ha.symm.trans_le (T.mono hx.1 hy.1), (T.mono hx.2 hy.2).trans_eq hb⟩

end IdempotentSeparatingLemma

end Papers.arxiv_2401_01071
