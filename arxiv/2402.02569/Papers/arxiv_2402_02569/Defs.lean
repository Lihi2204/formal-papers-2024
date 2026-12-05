module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Problem Setup and Smooth/Polyak--Łojasiewicz Assumptions (`arXiv:2402.02569v1`)

This module formalizes the core optimization setup in Section 2.1 of Yunyan Bai, Yuxing Liu, and
Luo Luo, *On the Complexity of Finite-Sum Smooth Optimization under the Polyak--Łojasiewicz
Condition* (`arXiv:2402.02569v1`): coordinate-prefix support in $\mathbb{R}^d$, the finite-sum
objective $f(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n f_i(\mathbf{x})$, Assumptions 2.1--2.3 (lower
boundedness, $L$-mean-squared smoothness, and $\mu$-Polyak--Łojasiewicz condition), the condition
number $\kappa = L / \mu$, and $\epsilon$-suboptimality.

Canonical shared carriers from `Mathlib` and `PaperLib` are used throughout:
`EuclideanSpace ℝ (Fin d)` with `gradient` for $\mathbb{R}^d$, `TauCeti.finiteSumObj` and
`TauCeti.finiteSumGrad` for finite-sum objectives, `TauCeti.HasLipschitzGrad` /
`Optimization.IsLipschitzGrad` for smoothness, `Optimization.IsAvgSmooth` for mean-squared
smoothness, and `TauCeti.IsPolyakLojasiewicz` for the Polyak--Łojasiewicz condition.

## Main declarations

- `Papers.arxiv_2402_02569.vecSupport`, `IsSupportedPrefix`: support and coordinate-prefix
  predicates on $\mathbb{R}^d$.
- `Papers.arxiv_2402_02569.optVal`, `IsLowerBounded`: Assumption 2.1.
- `Papers.arxiv_2402_02569.IsSmooth`, `IsMeanSquaredSmooth`: $L$-smoothness and Assumption 2.2.
- `Papers.arxiv_2402_02569.IsPL`: Assumption 2.3.
- `Papers.arxiv_2402_02569.conditionNumber`, `IsEpsSuboptimal`: Definitions 2.4 and 2.5
  (problem condition number and $\epsilon$-suboptimal solution).
- `Papers.arxiv_2402_02569.mu_le_of_isSmooth_of_isPL`,
  `apply_sub_inv_smul_grad_eq_optVal_of_eq`: fundamental comparison $\mu \le L$ on non-constant
  functions and exact 1-step optimality when $L = \mu$.

## Source correspondence

- `main.tex`, lines 113--175 (Section 2.1).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_02569

open Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ### Support and coordinate prefixes in $\mathbb{R}^d$ -/

/-- Support of a vector in $\mathbb{R}^d$, i.e. the finite set of indices with nonzero entry. -/
noncomputable def vecSupport {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter (fun j ↦ x j ≠ 0)

theorem vecSupport_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecSupport x = Finset.univ.filter (fun j ↦ x j ≠ 0) := by rfl

@[simp]
theorem mem_vecSupport_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} :
    j ∈ vecSupport x ↔ x j ≠ 0 := by
  simp [vecSupport]

@[simp]
theorem vecSupport_zero {d : ℕ} : vecSupport (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by
  ext j
  simp

/-- Predicate expressing $\mathrm{supp}(\mathbf{x}) \subseteq \{1, \dots, k\}$ (in 0-indexed
coordinates `Fin d`, every nonzero entry has index `< k`). -/
def IsSupportedPrefix {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, k ≤ (j : ℕ) → x j = 0

theorem isSupportedPrefix_def {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSupportedPrefix k x = ∀ j : Fin d, k ≤ (j : ℕ) → x j = 0 := by rfl

theorem isSupportedPrefix_iff {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsSupportedPrefix k x ↔ ∀ j : Fin d, k ≤ (j : ℕ) → x j = 0 := by rfl

theorem isSupportedPrefix_iff_vecSupport {d : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsSupportedPrefix k x ↔ ∀ j ∈ vecSupport x, (j : ℕ) < k := by
  simp only [IsSupportedPrefix, mem_vecSupport_iff]
  constructor
  · intro h j hj
    by_contra hle
    exact hj (h j (Nat.le_of_not_lt hle))
  · intro h j hj
    by_contra hne
    exact Nat.not_lt.mpr hj (h j hne)

@[simp]
theorem isSupportedPrefix_zero_vec {d : ℕ} (k : ℕ) :
    IsSupportedPrefix k (0 : EuclideanSpace ℝ (Fin d)) :=
  fun _ _ ↦ rfl

@[simp]
theorem isSupportedPrefix_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsSupportedPrefix 0 x ↔ x = 0 := by
  constructor
  · intro h
    ext j
    exact h j (Nat.zero_le _)
  · rintro rfl
    exact isSupportedPrefix_zero_vec 0

theorem IsSupportedPrefix.apply_eq_zero {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsSupportedPrefix k x) (j : Fin d) (hj : k ≤ (j : ℕ)) : x j = 0 :=
  hx j hj

theorem IsSupportedPrefix.mono {d k₁ k₂ : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (h : IsSupportedPrefix k₁ x) (hk : k₁ ≤ k₂) : IsSupportedPrefix k₂ x :=
  fun j hj ↦ h j (le_trans hk hj)

theorem isSupportedPrefix_top {d k : ℕ} (hk : d ≤ k) (x : EuclideanSpace ℝ (Fin d)) :
    IsSupportedPrefix k x :=
  fun j hj ↦ absurd (lt_of_lt_of_le j.isLt hk) (not_lt_of_ge hj)

theorem IsSupportedPrefix.add {d k : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : IsSupportedPrefix k x) (hy : IsSupportedPrefix k y) :
    IsSupportedPrefix k (x + y) := by
  intro j hj
  simp [hx j hj, hy j hj]

theorem IsSupportedPrefix.smul {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hx : IsSupportedPrefix k x) : IsSupportedPrefix k (c • x) := by
  intro j hj
  simp [hx j hj]

theorem IsSupportedPrefix.neg {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsSupportedPrefix k x) : IsSupportedPrefix k (-x) := by
  simpa using hx.smul (-1 : ℝ)

theorem IsSupportedPrefix.sub {d k : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : IsSupportedPrefix k x) (hy : IsSupportedPrefix k y) :
    IsSupportedPrefix k (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Linear combinations of vectors supported on the first `k` coordinates remain supported on the
first `k` coordinates. -/
theorem isSupportedPrefix_of_mem_span {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ v ∈ S, IsSupportedPrefix k v) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Submodule.span ℝ S) : IsSupportedPrefix k x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · exact hS
  · exact isSupportedPrefix_zero_vec k
  · intro u v _ _ hu hv
    exact hu.add hv
  · intro c u _ hu
    exact hu.smul c

/-! ### Finite-sum objective, smoothness, and Polyak--Łojasiewicz condition -/

/-- Greatest lower bound $g^* = \inf_{y} g(y)$ of a real-valued objective. -/
noncomputable def optVal {E : Type*} (g : E → ℝ) : ℝ :=
  sInf (Set.range g)

theorem optVal_def {E : Type*} (g : E → ℝ) : optVal g = sInf (Set.range g) := by rfl

/-- Lower boundedness of an objective $g : E \to \mathbb{R}$ ($\inf_y g(y) > -\infty$). -/
def IsLowerBounded {E : Type*} (g : E → ℝ) : Prop :=
  BddBelow (Set.range g)

theorem isLowerBounded_iff {E : Type*} {g : E → ℝ} :
    IsLowerBounded g ↔ BddBelow (Set.range g) := by rfl

theorem isLowerBounded_of_forall_le {E : Type*} {g : E → ℝ} {c : ℝ}
    (h : ∀ x : E, c ≤ g x) : IsLowerBounded g :=
  ⟨c, by rintro _ ⟨x, rfl⟩; exact h x⟩

theorem IsLowerBounded.optVal_le {E : Type*} {g : E → ℝ} (hg : IsLowerBounded g) (x : E) :
    optVal g ≤ g x :=
  csInf_le hg ⟨x, rfl⟩

theorem IsLowerBounded.sub_optVal_nonneg {E : Type*} {g : E → ℝ} (hg : IsLowerBounded g) (x : E) :
    0 ≤ g x - optVal g :=
  sub_nonneg.mpr (hg.optVal_le x)

theorem le_optVal_iff {E : Type*} [Nonempty E] {g : E → ℝ} (hg : IsLowerBounded g) {c : ℝ} :
    c ≤ optVal g ↔ ∀ x : E, c ≤ g x := by
  rw [optVal_def, le_csInf_iff hg (Set.range_nonempty (f := g))]
  constructor
  · intro h x
    exact h (g x) ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact h x

theorem exists_lt_of_optVal_lt {E : Type*} [Nonempty E] {g : E → ℝ} {b : ℝ}
    (h : optVal g < b) : ∃ y : E, g y < b := by
  rw [optVal_def] at h
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (f := g)) h
  exact ⟨y, hy⟩

theorem optVal_eq_of_isMin {E : Type*} {g : E → ℝ} {xStar : E}
    (hmin : ∀ x : E, g xStar ≤ g x) : optVal g = g xStar := by
  have hbdd : IsLowerBounded g := isLowerBounded_of_forall_le hmin
  exact le_antisymm (hbdd.optVal_le xStar) ((@le_optVal_iff E ⟨xStar⟩ g hbdd (g xStar)).mpr hmin)

/-- $L$-smoothness of a differentiable function $g : E \to \mathbb{R}$ on a Hilbert space, defined
directly via `TauCeti.HasLipschitzGrad L g (gradient g)`. -/
def IsSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (g : E → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L g (gradient g)

theorem isSmooth_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (g : E → ℝ) :
    IsSmooth L g = TauCeti.HasLipschitzGrad L g (gradient g) := by rfl

theorem isSmooth_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} {g : E → ℝ} :
    IsSmooth L g ↔
      0 ≤ L ∧ Differentiable ℝ g ∧ ∀ x y : E, ‖gradient g x - gradient g y‖ ≤ L * ‖x - y‖ := by
  rw [isSmooth_def, TauCeti.hasLipschitzGrad_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hd, hlip⟩
    exact ⟨fun x ↦ (hd x).differentiableAt, hlip⟩
  · rintro ⟨hdiff, hlip⟩
    refine ⟨fun x ↦ ?_, hlip⟩
    have hgrad : HasGradientAt g (gradient g x) x := (hdiff x).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    exact hgrad

theorem IsSmooth.nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} (h : IsSmooth L g) : 0 ≤ L :=
  TauCeti.HasLipschitzGrad.nonneg h

theorem IsSmooth.differentiable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} (h : IsSmooth L g) : Differentiable ℝ g :=
  fun x ↦ (TauCeti.HasLipschitzGrad.hasFDerivAt h x).differentiableAt

theorem IsSmooth.hasGradientAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} (h : IsSmooth L g) (x : E) :
    HasGradientAt g (gradient g x) x :=
  (h.differentiable x).hasGradientAt

theorem IsSmooth.lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} (h : IsSmooth L g) (x y : E) :
    ‖gradient g x - gradient g y‖ ≤ L * ‖x - y‖ :=
  TauCeti.HasLipschitzGrad.lipschitz h x y

theorem IsSmooth.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L L' : ℝ} {g : E → ℝ} (h : IsSmooth L g) (hle : L ≤ L') :
    IsSmooth L' g :=
  TauCeti.HasLipschitzGrad.mono h hle

theorem IsSmooth.quad_upper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} (h : IsSmooth L g) (x y : E) :
    g y ≤ g x + ⟪gradient g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq h x y

/-- Constructing `IsSmooth L g` from an explicit gradient field `grad` with `HasGradientAt`. -/
theorem isSmooth_of_hasGradientAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} {grad : E → E}
    (hL : 0 ≤ L) (hg : ∀ x : E, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : E, ‖grad x - grad y‖ ≤ L * ‖x - y‖) :
    IsSmooth L g ∧ gradient g = grad := by
  have heq : gradient g = grad := gradient_eq hg
  refine ⟨?_, heq⟩
  rw [isSmooth_iff, heq]
  exact ⟨hL, fun x ↦ (hg x).differentiableAt, hlip⟩

theorem isSmooth_iff_isLipschitzGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {g : E → ℝ} :
    IsSmooth L g ↔ Optimization.IsLipschitzGrad L g :=
  Optimization.isLipschitzGrad_iff_hasLipschitzGrad.symm

/-- $L$-mean-squared smoothness of a component family $\{f_i\}_{i=1}^n$, directly specialized
from `Optimization.IsAvgSmooth`. -/
def IsMeanSquaredSmooth {n d : ℕ} (L : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Optimization.IsAvgSmooth L f

theorem isMeanSquaredSmooth_def {n d : ℕ} (L : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanSquaredSmooth L f = Optimization.IsAvgSmooth L f := by rfl

theorem isMeanSquaredSmooth_iff {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMeanSquaredSmooth L f ↔
      0 ≤ L ∧ (∀ i : Fin n, Differentiable ℝ (f i)) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤
            L ^ 2 * ‖x - y‖ ^ 2 := by
  simp [IsMeanSquaredSmooth, Optimization.isAvgSmooth_iff, Fintype.card_fin]

theorem IsMeanSquaredSmooth.mk {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ i : Fin n, Differentiable ℝ (f i))
    (hbound : ∀ x y : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    IsMeanSquaredSmooth L f :=
  isMeanSquaredSmooth_iff.mpr ⟨hL, hdiff, hbound⟩

theorem IsMeanSquaredSmooth.nonneg {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsMeanSquaredSmooth L f) : 0 ≤ L :=
  Optimization.IsAvgSmooth.nonneg h

theorem IsMeanSquaredSmooth.differentiable {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsMeanSquaredSmooth L f) (i : Fin n) :
    Differentiable ℝ (f i) :=
  Optimization.IsAvgSmooth.differentiable h i

theorem IsMeanSquaredSmooth.bound {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsMeanSquaredSmooth L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - gradient (f i) y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  simpa [Fintype.card_fin] using Optimization.IsAvgSmooth.avg_norm_gradient_sub_sq_le h x y

theorem IsMeanSquaredSmooth.mono {n d : ℕ} {L L' : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsMeanSquaredSmooth L f) (hle : L ≤ L') : IsMeanSquaredSmooth L' f :=
  Optimization.IsAvgSmooth.mono h hle

/-- If every component $f_i$ is $L$-smooth, then $\{f_i\}_{i=1}^n$ is $L$-mean-squared smooth. -/
theorem isMeanSquaredSmooth_of_forall_isSmooth {n d : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hL : 0 ≤ L)
    (hf : ∀ i : Fin n, IsSmooth L (f i)) :
    IsMeanSquaredSmooth L f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine IsMeanSquaredSmooth.mk hL (fun i ↦ Fin.elim0 i) fun x y ↦ ?_
    simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Optimization.IsLipschitzGrad.isAvgSmooth
      fun i ↦ isSmooth_iff_isLipschitzGrad.mp (hf i)

/-- Differentiability of `TauCeti.finiteSumObj f`. -/
theorem differentiable_finiteSumObj {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin n → E → ℝ} (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    Differentiable ℝ (TauCeti.finiteSumObj f) := by
  have hfun : TauCeti.finiteSumObj f = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by
    ext x
    exact TauCeti.finiteSumObj_def f x
  rw [hfun]
  exact Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦ hf i) _

/-- Gradient of `TauCeti.finiteSumObj f` equals `TauCeti.finiteSumGrad` of the individual
gradients. -/
theorem hasGradientAt_finiteSumObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Fin n → E → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (x : E) :
    HasGradientAt (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad (fun i ↦ gradient (f i)) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, TauCeti.finiteSumGrad_def]
  have hfun : TauCeti.finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y := by
    ext y
    exact TauCeti.finiteSumObj_def f y
  rw [hfun]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
      (∑ i : Fin n, InnerProductSpace.toDual ℝ E (gradient (f i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt.mp (hf i x).hasGradientAt
  have hmul := hsum.const_mul (n : ℝ)⁻¹
  refine hmul.congr_fderiv ?_
  ext v
  simp [map_sum, map_smul]

@[scoped simp]
theorem gradient_finiteSumObj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Fin n → E → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (x : E) :
    gradient (TauCeti.finiteSumObj f) x =
      TauCeti.finiteSumGrad (fun i ↦ gradient (f i)) x :=
  (hasGradientAt_finiteSumObj hf x).gradient

/-- $\mu$-Polyak--Łojasiewicz (PL) condition on a differentiable, bounded-below objective
$g : E \to \mathbb{R}$. -/
def IsPL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (g : E → ℝ) : Prop :=
  0 < μ ∧ IsLowerBounded g ∧ Differentiable ℝ g ∧
    ∀ x : E, g x - optVal g ≤ ‖gradient g x‖ ^ 2 / (2 * μ)

theorem isPL_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (g : E → ℝ) :
    IsPL μ g = (0 < μ ∧ IsLowerBounded g ∧ Differentiable ℝ g ∧
      ∀ x : E, g x - optVal g ≤ ‖gradient g x‖ ^ 2 / (2 * μ)) := by rfl

theorem isPL_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {g : E → ℝ} :
    IsPL μ g ↔ 0 < μ ∧ IsLowerBounded g ∧ Differentiable ℝ g ∧
      ∀ x : E, g x - optVal g ≤ ‖gradient g x‖ ^ 2 / (2 * μ) := by rfl

theorem IsPL.mk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {g : E → ℝ} (hμ : 0 < μ) (hbdd : IsLowerBounded g) (hdiff : Differentiable ℝ g)
    (hpl : ∀ x : E, g x - optVal g ≤ ‖gradient g x‖ ^ 2 / (2 * μ)) : IsPL μ g :=
  ⟨hμ, hbdd, hdiff, hpl⟩

theorem IsPL.pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) : 0 < μ := h.1

theorem IsPL.isLowerBounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) : IsLowerBounded g := h.2.1

theorem IsPL.differentiable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) : Differentiable ℝ g := h.2.2.1

theorem IsPL.sub_optVal_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) (x : E) :
    g x - optVal g ≤ ‖gradient g x‖ ^ 2 / (2 * μ) := h.2.2.2 x

theorem IsPL.two_mul_sub_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) (x : E) :
    2 * μ * (g x - optVal g) ≤ ‖gradient g x‖ ^ 2 := by
  have hμ : 0 < 2 * μ := by linarith [h.pos]
  exact (le_div_iff₀' hμ).mp (h.sub_optVal_le x)

/-- Equivalence between `IsPL` and `TauCeti.IsPolyakLojasiewicz` at `fStar = optVal g`. -/
theorem isPL_iff_isPolyakLojasiewicz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} :
    IsPL μ g ↔ Differentiable ℝ g ∧ TauCeti.IsPolyakLojasiewicz μ (optVal g) g (gradient g) := by
  rw [isPL_def, TauCeti.isPolyakLojasiewicz_iff]
  constructor
  · rintro ⟨hμ, hbdd, hdiff, hpl⟩
    refine ⟨hdiff, hμ, fun x ↦ ⟨hbdd.optVal_le x, ?_⟩⟩
    have h2μ : 0 < 2 * μ := by linarith
    exact (le_div_iff₀' h2μ).mp (hpl x)
  · rintro ⟨hdiff, hμ, h⟩
    have hbdd : IsLowerBounded g := isLowerBounded_of_forall_le fun x ↦ (h x).1
    refine ⟨hμ, hbdd, hdiff, fun x ↦ ?_⟩
    have h2μ : 0 < 2 * μ := by linarith
    exact (le_div_iff₀' h2μ).mpr (h x).2

theorem IsPL.isPolyakLojasiewicz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {g : E → ℝ} (h : IsPL μ g) :
    TauCeti.IsPolyakLojasiewicz μ (optVal g) g (gradient g) :=
  (isPL_iff_isPolyakLojasiewicz.mp h).2

theorem IsPL.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ μ' : ℝ} {g : E → ℝ} (h : IsPL μ g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    IsPL μ' g :=
  isPL_iff_isPolyakLojasiewicz.mpr ⟨h.differentiable, h.isPolyakLojasiewicz.mono hμ' hle⟩

/-- Condition number $\kappa = L / \mu$ of an $L$-smooth, $\mu$-PL optimization problem. -/
noncomputable def conditionNumber (L μ : ℝ) : ℝ :=
  L / μ

@[simp]
theorem conditionNumber_def (L μ : ℝ) : conditionNumber L μ = L / μ := by rfl

/-- $\epsilon$-suboptimality predicate: $g$ is bounded below and
$g(\hat{\mathbf{x}}) - g^* \le \epsilon$. -/
def IsEpsSuboptimal {E : Type*} (ε : ℝ) (g : E → ℝ) (x : E) : Prop :=
  IsLowerBounded g ∧ g x - optVal g ≤ ε

theorem isEpsSuboptimal_def {E : Type*} (ε : ℝ) (g : E → ℝ) (x : E) :
    IsEpsSuboptimal ε g x = (IsLowerBounded g ∧ g x - optVal g ≤ ε) := by rfl

theorem isEpsSuboptimal_iff {E : Type*} {ε : ℝ} {g : E → ℝ} {x : E} :
    IsEpsSuboptimal ε g x ↔ IsLowerBounded g ∧ g x - optVal g ≤ ε := by rfl

theorem isEpsSuboptimal_iff_of_isLowerBounded {E : Type*} {ε : ℝ} {g : E → ℝ}
    (hg : IsLowerBounded g) {x : E} :
    IsEpsSuboptimal ε g x ↔ g x - optVal g ≤ ε :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hg, h⟩⟩

/-- For any $L$-smooth, bounded-below function with $L > 0$, one gradient step of size $1/L$
decreases $g(x)$ by at least $\frac{1}{2L} \|\nabla g(x)\|^2$, hence
$\frac{1}{2L}\|\nabla g(x)\|^2 \le g(x) - g^*$. -/
theorem norm_grad_sq_div_two_mul_le_sub_optVal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {g : E → ℝ} (hL : 0 < L)
    (hsmooth : IsSmooth L g) (hbdd : IsLowerBounded g) (x : E) :
    ‖gradient g x‖ ^ 2 / (2 * L) ≤ g x - optVal g := by
  have hstep := hsmooth.quad_upper_bound x (x - L⁻¹ • gradient g x)
  have hsub : x - L⁻¹ • gradient g x - x = -(L⁻¹ • gradient g x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hstep
  have hlow : optVal g ≤ g (x - L⁻¹ • gradient g x) := hbdd.optVal_le _
  have hcalc : -(L⁻¹ * ‖gradient g x‖ ^ 2) + L / 2 * (L⁻¹ * ‖gradient g x‖) ^ 2 =
      -(‖gradient g x‖ ^ 2 / (2 * L)) := by
    field_simp [hL.ne']
    ring
  linarith

/-- Any non-constant $L$-smooth, $\mu$-PL function satisfies $\mu \le L$ ($\kappa \ge 1$). -/
theorem mu_le_of_isSmooth_of_isPL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L μ : ℝ} {g : E → ℝ} (hsmooth : IsSmooth L g) (hpl : IsPL μ g)
    (hnonconst : ∃ x y : E, g x ≠ g y) : μ ≤ L := by
  rcases hnonconst with ⟨x, y, hxy⟩
  have hopt_lt : optVal g < g x ∨ optVal g < g y := by
    by_contra h
    push Not at h
    have hx : g x = optVal g := le_antisymm h.1 (hpl.isLowerBounded.optVal_le x)
    have hy : g y = optVal g := le_antisymm h.2 (hpl.isLowerBounded.optVal_le y)
    exact hxy (hx.trans hy.symm)
  have hex : ∃ z : E, 0 < g z - optVal g := by
    rcases hopt_lt with hx | hy
    · exact ⟨x, sub_pos.mpr hx⟩
    · exact ⟨y, sub_pos.mpr hy⟩
  rcases hex with ⟨z, hz⟩
  have hgrad_pos : 0 < ‖gradient g z‖ ^ 2 := by
    have := hpl.two_mul_sub_le_norm_sq z
    nlinarith [hpl.pos]
  rcases eq_or_lt_of_le hsmooth.nonneg with rfl | hLpos
  · exfalso
    set t := (g z - optVal g + 1) / ‖gradient g z‖ ^ 2
    have h3 := hsmooth.quad_upper_bound z (z - t • gradient g z)
    have hsub2 : z - t • gradient g z - z = -(t • gradient g z) := by abel
    rw [hsub2, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have hcancel : t * ‖gradient g z‖ ^ 2 = g z - optVal g + 1 :=
      div_mul_cancel₀ _ hgrad_pos.ne'
    have hlow := hpl.isLowerBounded.optVal_le (z - t • gradient g z)
    linarith
  · have hlow := norm_grad_sq_div_two_mul_le_sub_optVal hLpos hsmooth hpl.isLowerBounded z
    have hup := hpl.sub_optVal_le z
    have hle : ‖gradient g z‖ ^ 2 / (2 * L) ≤ ‖gradient g z‖ ^ 2 / (2 * μ) := le_trans hlow hup
    have h2L : 0 < 2 * L := by linarith
    have h2μ : 0 < 2 * μ := by linarith [hpl.pos]
    rw [div_le_div_iff₀ h2L h2μ] at hle
    nlinarith

/-- When $L = \mu > 0$, a single gradient step $x - L^{-1} \nabla g(x)$ reaches an exact global
minimizer of any $L$-smooth, $L$-PL function $g$. -/
theorem apply_sub_inv_smul_grad_eq_optVal_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {g : E → ℝ}
    (hsmooth : IsSmooth L g) (hpl : IsPL L g) (x : E) :
    g (x - L⁻¹ • gradient g x) = optVal g := by
  have hL : 0 < L := hpl.pos
  have hstep := hsmooth.quad_upper_bound x (x - L⁻¹ • gradient g x)
  have hsub : x - L⁻¹ • gradient g x - x = -(L⁻¹ • gradient g x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hstep
  have hcalc : -(L⁻¹ * ‖gradient g x‖ ^ 2) + L / 2 * (L⁻¹ * ‖gradient g x‖) ^ 2 =
      -(‖gradient g x‖ ^ 2 / (2 * L)) := by
    field_simp [hL.ne']
    ring
  have hplx := hpl.sub_optVal_le x
  have hlow := hpl.isLowerBounded.optVal_le (x - L⁻¹ • gradient g x)
  linarith

end Papers.arxiv_2402_02569
