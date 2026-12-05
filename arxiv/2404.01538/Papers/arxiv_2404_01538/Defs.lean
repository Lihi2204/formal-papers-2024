module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter, "An Infinite Family of
   Real Quadratic Fields with Three Classes of Perfect Unary Forms", arXiv:2404.01538,
   https://arxiv.org/abs/2404.01538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# General Definitions for Perfect Unary Forms over Totally Real Number Fields

This module formalizes the foundational definitions for positive unary quadratic forms over a
totally real number field $K$, following Section 1 and Section 2 of Christian Porter's
*An Infinite Family of Real Quadratic Fields with Three Classes of Perfect Unary Forms*
(`arXiv:2404.01538`):

- Positive definite quadratic forms $f(x_1,\dots,x_m) = \sum_{i,j=1}^m f_{i,j} x_i x_j$ over $K$
  and positive unary forms $a x^2$ with $a \in K_{>>0}$ (`IsPositiveDefiniteForm`,
  `IsPositiveUnaryForm`, `TotallyPositiveSet`).
- The trace quadratic form $x \mapsto \mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ on $\mathcal{O}_K$,
  its minimum $\mu(a)$ over $x \in \mathcal{O}_K \setminus \{0\}$, and its set of minimal vectors
  $\mathcal{M}(a) = \{x \in \mathcal{O}_K : \mathrm{Tr}_{K/\mathbb{Q}}(a x^2) = \mu(a)\}$
  (`unaryTraceForm`, `unaryMin`, `minimalVectors`).
- Perfect unary forms (`IsPerfectUnaryForm`), proved equivalent to the Koecher non-degeneracy
  condition that no nonzero $c \in K$ is trace-orthogonal to $\{x^2 : x \in \mathcal{M}(a)\}$
  (`isPerfectUnaryForm_iff_trace_orthogonal_eq_zero`).
- Homothety equivalence ($b = \lambda a$, $\lambda \in \mathbb{Q}^+$), $GL_1(\mathcal{O}_K)$
  unit equivalence ($b = a u^2$, $u \in \mathcal{O}_K^\times$), their combined equivalence
  relation, the class count $n_K$, neighbouring perfect forms (both unnormalized and normalized),
  and fundamental units of real number fields (`HomotheticEquiv`, `UnitEquiv`,
  `PerfectFormEquiv`, `perfectFormClassCount`, `IsUnnormalizedNeighbour`, `IsNeighbouringForm`,
  `IsFundamentalUnit`).

## Main declarations

- `Papers.«arxiv-2404.01538».IsPositiveDefiniteForm`
- `Papers.«arxiv-2404.01538».IsPositiveUnaryForm`
- `Papers.«arxiv-2404.01538».unaryTraceForm`
- `Papers.«arxiv-2404.01538».unaryMin`
- `Papers.«arxiv-2404.01538».minimalVectors`
- `Papers.«arxiv-2404.01538».IsPerfectUnaryForm`
- `Papers.«arxiv-2404.01538».isPerfectUnaryForm_iff_trace_orthogonal_eq_zero`
- `Papers.«arxiv-2404.01538».HomotheticEquiv`
- `Papers.«arxiv-2404.01538».UnitEquiv`
- `Papers.«arxiv-2404.01538».PerfectFormEquiv`
- `Papers.«arxiv-2404.01538».perfectFormClassCount`
- `Papers.«arxiv-2404.01538».IsUnnormalizedNeighbour`
- `Papers.«arxiv-2404.01538».IsNeighbouringForm`
- `Papers.«arxiv-2404.01538».IsFundamentalUnit`

## Source correspondence

- `main.tex` (Section 1, lines 61–74; Section 2, lines 135, 211):
  all general definitions of positive definite forms, positive unary forms, $\mu(a)$,
  $\mathcal{M}(a)$, perfection, homothety, $GL_1(\mathcal{O}_K)$-equivalence, $n_K$, and
  neighbouring forms.
-/

@[expose] public section

open NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2404_01538

section PositiveForms

/-- The set $K_{>>0}$ of totally positive elements of $K$. -/
def TotallyPositiveSet (K : Type*) [Field K] : Set K :=
  {a : K | NumberField.IsTotallyPositive a}

variable {K : Type*} [Field K]

/-- Membership in `TotallyPositiveSet K`. -/
@[simp, grind =]
lemma mem_totallyPositiveSet_iff {a : K} :
    a ∈ TotallyPositiveSet K ↔ NumberField.IsTotallyPositive a :=
  Iff.rfl

/-- A symmetric matrix $M \in M_m(K)$ defines a positive definite quadratic form over $K$ if
$\sigma(M)$ is positive definite in $M_m(\mathbb{R})$ for every real embedding
$\sigma : K \to \mathbb{R}$. -/
def IsPositiveDefiniteForm {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), (M.map (embedding_of_isReal hw)).PosDef

/-- Definitional equivalence for `IsPositiveDefiniteForm`. -/
lemma isPositiveDefiniteForm_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    IsPositiveDefiniteForm M ↔
      ∀ (w : InfinitePlace K) (hw : w.IsReal), (M.map (embedding_of_isReal hw)).PosDef :=
  Iff.rfl

/-- A unary quadratic form $a x^2$ over $K$ is a positive unary form if $a$ is totally positive,
i.e., $\sigma(a) > 0$ for every real embedding $\sigma : K \to \mathbb{R}$. -/
def IsPositiveUnaryForm (a : K) : Prop :=
  NumberField.IsTotallyPositive a

/-- Characterizing equivalence for `IsPositiveUnaryForm`. -/
@[simp, grind =]
lemma isPositiveUnaryForm_iff {a : K} :
    IsPositiveUnaryForm a ↔ NumberField.IsTotallyPositive a :=
  Iff.rfl

/-- A $1 \times 1$ matrix $[[a]]$ defines a positive definite quadratic form if and only if $a$
defines a positive unary form. -/
theorem isPositiveDefiniteForm_finOne_iff (a : K) :
    IsPositiveDefiniteForm !![a] ↔ IsPositiveUnaryForm a := by
  rw [isPositiveDefiniteForm_iff, isPositiveUnaryForm_iff, NumberField.isTotallyPositive_iff]
  refine forall₂_congr fun w hw => ?_
  have hdiag : (!![a].map (embedding_of_isReal hw)) =
      Matrix.diagonal ![embedding_of_isReal hw a] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, Matrix.posDef_diagonal_iff]
  simp

end PositiveForms

section TraceAndMinima

variable {K : Type*} [Field K] [NumberField K]

/-- The rational quadratic form $x \mapsto \mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ on $\mathcal{O}_K$
associated to a unary form $a x^2$. -/
noncomputable def unaryTraceForm (a : K) (x : 𝓞 K) : ℚ :=
  Algebra.trace ℚ K (a * (x : K) ^ 2)

/-- Definitional formula for `unaryTraceForm`. -/
lemma unaryTraceForm_def (a : K) (x : 𝓞 K) :
    unaryTraceForm a x = Algebra.trace ℚ K (a * (x : K) ^ 2) :=
  rfl

/-- Evaluating `unaryTraceForm` at $0$ gives $0$. -/
@[simp, grind =]
lemma unaryTraceForm_zero (a : K) : unaryTraceForm a 0 = 0 := by
  simp [unaryTraceForm_def]

/-- Evaluating `unaryTraceForm` is invariant under negation of the argument. -/
@[simp, grind =]
lemma unaryTraceForm_neg (a : K) (x : 𝓞 K) : unaryTraceForm a (-x) = unaryTraceForm a x := by
  simp [unaryTraceForm_def]

/-- Linearity of `unaryTraceForm` in the form coefficient $a$. -/
lemma unaryTraceForm_add_left (a b : K) (x : 𝓞 K) :
    unaryTraceForm (a + b) x = unaryTraceForm a x + unaryTraceForm b x := by
  simp [unaryTraceForm_def, add_mul, map_add]

/-- Linearity of `unaryTraceForm` under subtraction of form coefficients. -/
lemma unaryTraceForm_sub_left (a b : K) (x : 𝓞 K) :
    unaryTraceForm (a - b) x = unaryTraceForm a x - unaryTraceForm b x := by
  simp [unaryTraceForm_def, sub_mul, map_sub]

/-- Scaling the form coefficient by a rational $q \in \mathbb{Q}$ scales `unaryTraceForm` by $q$. -/
lemma unaryTraceForm_ratCast_mul (q : ℚ) (a : K) (x : 𝓞 K) :
    unaryTraceForm (algebraMap ℚ K q * a) x = q * unaryTraceForm a x := by
  rw [unaryTraceForm_def, unaryTraceForm_def, mul_assoc, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

/-- Scaling the form coefficient by $u^2$ for $u \in \mathcal{O}_K^\times$ evaluates at $x$ as
evaluating the original form at $u x$. -/
@[simp]
lemma unaryTraceForm_unit_mul (a : K) (u : (𝓞 K)ˣ) (x : 𝓞 K) :
    unaryTraceForm (a * ((u : 𝓞 K) : K) ^ 2) x = unaryTraceForm a ((u : 𝓞 K) * x) := by
  simp only [unaryTraceForm_def, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_pow]
  ring_nf

/-- In a totally real number field, `unaryTraceForm a x` equals the sum of
$\sigma_w(a) \sigma_w(x)^2$ over all infinite places $w$ of $K$. -/
lemma unaryTraceForm_eq_sum_infinitePlace [IsTotallyReal K] (a : K) (x : 𝓞 K) :
    ((unaryTraceForm a x : ℚ) : ℝ) =
      ∑ w : InfinitePlace K,
        embedding_of_isReal (IsTotallyReal.isReal w) a *
          (embedding_of_isReal (IsTotallyReal.isReal w) (x : K)) ^ 2 := by
  rw [unaryTraceForm_def, ← TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : w.IsReal := IsTotallyReal.isReal w
  rw [hw.mult_eq_one, Nat.cast_one, one_mul, ← embedding_of_isReal_apply hw, Complex.ofReal_re,
    map_mul, map_pow]

/-- For a totally positive element $a$ in a totally real field $K$, `unaryTraceForm a x` is
nonnegative for all $x \in \mathcal{O}_K$. -/
lemma unaryTraceForm_nonneg [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) (x : 𝓞 K) :
    0 ≤ unaryTraceForm a x := by
  have ha' := NumberField.isTotallyPositive_iff.mp ha
  have hreal : (0 : ℝ) ≤ (unaryTraceForm a x : ℚ) := by
    rw [unaryTraceForm_eq_sum_infinitePlace]
    refine Finset.sum_nonneg fun w _ => ?_
    exact mul_nonneg (ha' w (IsTotallyReal.isReal w)).le (sq_nonneg _)
  exact_mod_cast hreal

/-- For a totally positive element $a$ in a totally real field $K$, `unaryTraceForm a x > 0`
whenever $x \in \mathcal{O}_K$ is nonzero. -/
lemma unaryTraceForm_pos [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) {x : 𝓞 K}
    (hx : x ≠ 0) : 0 < unaryTraceForm a x := by
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have htp := NumberField.isTotallyPositive_iff.mp (ha.mul (isTotallyPositive_sq hxK))
  have hreal : (0 : ℝ) < (unaryTraceForm a x : ℚ) := by
    rw [unaryTraceForm_def, ← TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
    refine Finset.sum_pos (fun w _ => ?_) Finset.univ_nonempty
    have hw : w.IsReal := IsTotallyReal.isReal w
    rw [hw.mult_eq_one, Nat.cast_one, one_mul, ← embedding_of_isReal_apply hw, Complex.ofReal_re]
    exact htp w hw
  exact_mod_cast hreal

/-- Sublevel sets $\{x \in \mathcal{O}_K : \mathrm{Tr}_{K/\mathbb{Q}}(a x^2) \le B\}$ are finite
whenever $K$ is totally real and $a \in K_{>>0}$. -/
theorem finite_unaryTraceForm_le [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) (B : ℚ) :
    {x : 𝓞 K | unaryTraceForm a x ≤ B}.Finite := by
  have ha' := NumberField.isTotallyPositive_iff.mp ha
  let f : InfinitePlace K → ℝ := fun v =>
    Real.sqrt (max (B : ℝ) 0 / embedding_of_isReal (IsTotallyReal.isReal v) a)
  set R : ℝ := ∑ v : InfinitePlace K, f v
  have hfin : {z : K | IsIntegral ℤ z ∧ ∀ φ : K →+* ℂ, ‖φ z‖ ≤ R}.Finite :=
    Embeddings.finite_of_norm_le K ℂ R
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  refine (hfin.preimage hinj.injOn).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  refine ⟨RingOfIntegers.isIntegral_coe x, fun φ => ?_⟩
  let w : InfinitePlace K := InfinitePlace.mk φ
  have hw : w.IsReal := IsTotallyReal.isReal w
  have haw : 0 < embedding_of_isReal hw a := ha' w hw
  have hsum : ∑ v : InfinitePlace K,
      embedding_of_isReal (IsTotallyReal.isReal v) a *
        (embedding_of_isReal (IsTotallyReal.isReal v) (x : K)) ^ 2 ≤ (B : ℝ) := by
    rw [← unaryTraceForm_eq_sum_infinitePlace]
    exact_mod_cast hx
  have hterm : embedding_of_isReal hw a * (embedding_of_isReal hw (x : K)) ^ 2 ≤ (B : ℝ) :=
    (Finset.single_le_sum (f := fun v : InfinitePlace K =>
      embedding_of_isReal (IsTotallyReal.isReal v) a *
        (embedding_of_isReal (IsTotallyReal.isReal v) (x : K)) ^ 2)
      (fun v _ => mul_nonneg (ha' v (IsTotallyReal.isReal v)).le (sq_nonneg _))
      (Finset.mem_univ w)).trans hsum
  have hsq : (embedding_of_isReal hw (x : K)) ^ 2 ≤
      max (B : ℝ) 0 / embedding_of_isReal hw a := by
    rw [le_div_iff₀ haw, mul_comm]
    exact hterm.trans (le_max_left _ _)
  have habs : |embedding_of_isReal hw (x : K)| ≤ f w := by
    dsimp only [f]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hφ : ‖φ (x : K)‖ = |embedding_of_isReal hw (x : K)| := by
    rw [← Real.norm_eq_abs, norm_embedding_of_isReal hw]
    rfl
  rw [RingOfIntegers.coe_eq_algebraMap] at hφ
  rw [hφ]
  exact habs.trans (Finset.single_le_sum (f := f) (fun v _ => Real.sqrt_nonneg _)
    (Finset.mem_univ w))

/-- Specification predicate stating that $m \in \mathbb{Q}$ is the minimum of
$\mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ over $x \in \mathcal{O}_K \setminus \{0\}$. -/
def IsUnaryMin (a : K) (m : ℚ) : Prop :=
  (∃ x : 𝓞 K, x ≠ 0 ∧ unaryTraceForm a x = m) ∧ (∀ x : 𝓞 K, x ≠ 0 → m ≤ unaryTraceForm a x)

/-- Characterizing equivalence for `IsUnaryMin`. -/
lemma isUnaryMin_iff (a : K) (m : ℚ) :
    IsUnaryMin a m ↔
      (∃ x : 𝓞 K, x ≠ 0 ∧ unaryTraceForm a x = m) ∧
        (∀ x : 𝓞 K, x ≠ 0 → m ≤ unaryTraceForm a x) :=
  Iff.rfl

/-- Uniqueness of the minimum `IsUnaryMin a m`. -/
lemma IsUnaryMin.unique {a : K} {m₁ m₂ : ℚ} (h₁ : IsUnaryMin a m₁) (h₂ : IsUnaryMin a m₂) :
    m₁ = m₂ := by
  obtain ⟨x₁, hx₁, rfl⟩ := h₁.1
  obtain ⟨x₂, hx₂, rfl⟩ := h₂.1
  exact le_antisymm (h₁.2 x₂ hx₂) (h₂.2 x₁ hx₁)

/-- Existence of the minimum $\mu(a)$ for any totally positive $a$ in a totally real field $K$. -/
theorem exists_isUnaryMin [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    ∃ m : ℚ, IsUnaryMin a m := by
  classical
  have hfin := finite_unaryTraceForm_le ha (unaryTraceForm a 1)
  let S : Finset (𝓞 K) := hfin.toFinset.filter (fun x => x ≠ 0)
  have h1S : (1 : 𝓞 K) ∈ S := by
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq,
      one_ne_zero, not_false_eq_true, and_true]
    exact le_rfl
  let V : Finset ℚ := S.image (unaryTraceForm a)
  have hV : V.Nonempty := ⟨unaryTraceForm a 1, Finset.mem_image_of_mem _ h1S⟩
  refine ⟨V.min' hV, ?_, ?_⟩
  · obtain ⟨x, hxS, hxval⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
    exact ⟨x, (Finset.mem_filter.mp hxS).2, hxval⟩
  · intro x hx0
    by_cases hxle : unaryTraceForm a x ≤ unaryTraceForm a 1
    · have hxS : x ∈ S := by
        simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hxle, hx0⟩
      exact Finset.min'_le V _ (Finset.mem_image_of_mem _ hxS)
    · push Not at hxle
      exact (Finset.min'_le V _ (Finset.mem_image_of_mem _ h1S)).trans hxle.le

/-- The minimum $\mu(a) = \min_{x \in \mathcal{O}_K \setminus \{0\}}
\mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ of a unary form $a x^2$ (defaulting to $0$ when no minimum
exists). -/
noncomputable def unaryMin (a : K) : ℚ := by
  classical
  exact if h : ∃ m : ℚ, IsUnaryMin a m then Classical.choose h else 0

/-- Definitional specification of `unaryMin` when a minimum exists. -/
lemma isUnaryMin_unaryMin_of_exists {a : K} (h : ∃ m : ℚ, IsUnaryMin a m) :
    IsUnaryMin a (unaryMin a) := by
  classical
  rw [unaryMin]
  split_ifs
  exact Classical.choose_spec h

/-- When $K$ is totally real and $a \in K_{>>0}$, `unaryMin a` satisfies `IsUnaryMin a`. -/
lemma isUnaryMin_unaryMin [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    IsUnaryMin a (unaryMin a) :=
  isUnaryMin_unaryMin_of_exists (exists_isUnaryMin ha)

/-- Characterization lemma: if $m$ is achieved at some $x_0 \in \mathcal{O}_K \setminus \{0\}$ and
bounds $\mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ from below on $\mathcal{O}_K \setminus \{0\}$, then
`unaryMin a = m`. -/
theorem unaryMin_eq_of_le {a : K} {m : ℚ}
    (hex : ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTraceForm a x = m)
    (hle : ∀ x : 𝓞 K, x ≠ 0 → m ≤ unaryTraceForm a x) :
    unaryMin a = m := by
  have hm : IsUnaryMin a m := ⟨hex, hle⟩
  exact (isUnaryMin_unaryMin_of_exists ⟨m, hm⟩).unique hm

/-- For any nonzero $x \in \mathcal{O}_K$ in a totally real field with $a \in K_{>>0}$,
$\mu(a) \le \mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$. -/
lemma unaryMin_le_of_ne_zero [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a)
    {x : 𝓞 K} (hx : x ≠ 0) : unaryMin a ≤ unaryTraceForm a x :=
  (isUnaryMin_unaryMin ha).2 x hx

/-- For $a \in K_{>>0}$ in a totally real field $K$, $\mu(a) > 0$. -/
lemma unaryMin_pos [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    0 < unaryMin a := by
  obtain ⟨x, hx0, hxeq⟩ := (isUnaryMin_unaryMin ha).1
  rw [← hxeq]
  exact unaryTraceForm_pos ha hx0

private lemma isUnaryMin_ratCast_mul_iff {q : ℚ} (hq : 0 < q) (a : K) (m : ℚ) :
    IsUnaryMin (algebraMap ℚ K q * a) m ↔ IsUnaryMin a (q⁻¹ * m) := by
  refine ⟨fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ => ⟨⟨x₀, hx₀, ?_⟩, fun x hx => ?_⟩,
    fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ => ⟨⟨x₀, hx₀, ?_⟩, fun x hx => ?_⟩⟩
  · rw [unaryTraceForm_ratCast_mul] at hxeq
    rw [← hxeq, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  · have h := hle x hx
    rw [unaryTraceForm_ratCast_mul] at h
    exact (inv_mul_le_iff₀ hq).mpr h
  · rw [unaryTraceForm_ratCast_mul, hxeq, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  · rw [unaryTraceForm_ratCast_mul]
    have h := hle x hx
    exact (inv_mul_le_iff₀ hq).mp h

private lemma isUnaryMin_unit_mul_iff (a : K) (u : (𝓞 K)ˣ) (m : ℚ) :
    IsUnaryMin (a * ((u : 𝓞 K) : K) ^ 2) m ↔ IsUnaryMin a m := by
  have hu0 : (u : 𝓞 K) ≠ 0 := Units.ne_zero u
  have huinv0 : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ≠ 0 := Units.ne_zero u⁻¹
  refine ⟨fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ =>
      ⟨⟨(u : 𝓞 K) * x₀, mul_ne_zero hu0 hx₀, ?_⟩, fun x hx => ?_⟩,
    fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ =>
      ⟨⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x₀, mul_ne_zero huinv0 hx₀, ?_⟩, fun x hx => ?_⟩⟩
  · rwa [← unaryTraceForm_unit_mul]
  · have h := hle (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x) (mul_ne_zero huinv0 hx)
    rwa [unaryTraceForm_unit_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul] at h
  · rw [unaryTraceForm_unit_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, hxeq]
  · rw [unaryTraceForm_unit_mul]
    exact hle _ (mul_ne_zero hu0 hx)

/-- Scaling $a$ by a positive rational $q > 0$ scales $\mu(a)$ by $q$. -/
lemma unaryMin_ratCast_mul {q : ℚ} (hq : 0 < q) (a : K) :
    unaryMin (algebraMap ℚ K q * a) = q * unaryMin a := by
  classical
  by_cases h : ∃ m : ℚ, IsUnaryMin a m
  · have hm : IsUnaryMin a (unaryMin a) := isUnaryMin_unaryMin_of_exists h
    have hm' : IsUnaryMin (algebraMap ℚ K q * a) (q * unaryMin a) := by
      rw [isUnaryMin_ratCast_mul_iff hq, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
      exact hm
    exact (isUnaryMin_unaryMin_of_exists ⟨_, hm'⟩).unique hm'
  · have h' : ¬ ∃ m : ℚ, IsUnaryMin (algebraMap ℚ K q * a) m := by
      rintro ⟨m, hm⟩
      exact h ⟨q⁻¹ * m, (isUnaryMin_ratCast_mul_iff hq a m).mp hm⟩
    simp only [unaryMin, h', h, ↓reduceDIte, mul_zero]

/-- Scaling $a$ by the square of a unit $u \in \mathcal{O}_K^\times$ preserves $\mu(a)$. -/
@[simp]
lemma unaryMin_unit_mul (a : K) (u : (𝓞 K)ˣ) :
    unaryMin (a * ((u : 𝓞 K) : K) ^ 2) = unaryMin a := by
  classical
  by_cases h : ∃ m : ℚ, IsUnaryMin a m
  · have hm : IsUnaryMin a (unaryMin a) := isUnaryMin_unaryMin_of_exists h
    have hm' : IsUnaryMin (a * ((u : 𝓞 K) : K) ^ 2) (unaryMin a) :=
      (isUnaryMin_unit_mul_iff a u (unaryMin a)).mpr hm
    exact (isUnaryMin_unaryMin_of_exists ⟨_, hm'⟩).unique hm'
  · have h' : ¬ ∃ m : ℚ, IsUnaryMin (a * ((u : 𝓞 K) : K) ^ 2) m := by
      rintro ⟨m, hm⟩
      exact h ⟨m, (isUnaryMin_unit_mul_iff a u m).mp hm⟩
    simp only [unaryMin, h', h, ↓reduceDIte]

/-- The set of minimal vectors $\mathcal{M}(a) = \{x \in \mathcal{O}_K :
\mathrm{Tr}_{K/\mathbb{Q}}(a x^2) = \mu(a)\}$. -/
def minimalVectors (a : K) : Set (𝓞 K) :=
  {x : 𝓞 K | unaryTraceForm a x = unaryMin a}

/-- Membership characterization for `minimalVectors`. -/
@[simp, grind =]
lemma mem_minimalVectors_iff {a : K} {x : 𝓞 K} :
    x ∈ minimalVectors a ↔ unaryTraceForm a x = unaryMin a :=
  Iff.rfl

/-- Every positive unary form over a totally real field has at least one minimal vector. -/
lemma minimalVectors_nonempty [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    (minimalVectors a).Nonempty := by
  obtain ⟨x, _, hxeq⟩ := (isUnaryMin_unaryMin ha).1
  exact ⟨x, hxeq⟩

/-- $0$ is never a minimal vector of a positive unary form over a totally real field. -/
lemma zero_notMem_minimalVectors [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    (0 : 𝓞 K) ∉ minimalVectors a := by
  rw [mem_minimalVectors_iff, unaryTraceForm_zero]
  exact (unaryMin_pos ha).ne

/-- Minimal vectors are closed under negation. -/
lemma neg_mem_minimalVectors {a : K} {x : 𝓞 K} (hx : x ∈ minimalVectors a) :
    -x ∈ minimalVectors a := by
  simpa [mem_minimalVectors_iff] using hx

/-- Scaling $a$ by a positive rational $q > 0$ preserves $\mathcal{M}(a)$. -/
lemma minimalVectors_ratCast_mul {q : ℚ} (hq : 0 < q) (a : K) :
    minimalVectors (algebraMap ℚ K q * a) = minimalVectors a := by
  ext x
  simp only [mem_minimalVectors_iff, unaryTraceForm_ratCast_mul, unaryMin_ratCast_mul hq]
  exact mul_right_inj' hq.ne'

/-- Scaling $a$ by $u^2$ for $u \in \mathcal{O}_K^\times$ transforms $\mathcal{M}(a)$ by
$u^{-1}$. -/
lemma minimalVectors_unit_mul (a : K) (u : (𝓞 K)ˣ) :
    minimalVectors (a * ((u : 𝓞 K) : K) ^ 2) =
      {x : 𝓞 K | (u : 𝓞 K) * x ∈ minimalVectors a} := by
  ext x
  simp only [mem_minimalVectors_iff, unaryTraceForm_unit_mul, unaryMin_unit_mul,
    Set.mem_ofPred_eq]

end TraceAndMinima

section PerfectionAndEquivalence

variable {K : Type*} [Field K] [NumberField K]

/-- A positive unary form $a x^2$ is **perfect** if $a \in K_{>>0}$ and $a$ is uniquely
determined among totally positive elements of $K$ by $\mu(a)$ and $\mathcal{M}(a)$. -/
def IsPerfectUnaryForm (a : K) : Prop :=
  IsTotallyPositive a ∧
    ∀ b : K, IsTotallyPositive b → unaryMin b = unaryMin a → minimalVectors b = minimalVectors a →
      b = a

/-- Definitional equivalence for `IsPerfectUnaryForm`. -/
lemma isPerfectUnaryForm_iff (a : K) :
    IsPerfectUnaryForm a ↔
      IsTotallyPositive a ∧
        ∀ b : K, IsTotallyPositive b →
          unaryMin b = unaryMin a → minimalVectors b = minimalVectors a → b = a :=
  Iff.rfl

/-- Every perfect unary form is totally positive. -/
lemma IsPerfectUnaryForm.isTotallyPositive {a : K} (ha : IsPerfectUnaryForm a) :
    IsTotallyPositive a :=
  ha.1

/-- **Koecher's perfection criterion**: for a totally positive element $a$ in a totally real
number field $K$, $a x^2$ is a perfect unary form if and only if no nonzero $c \in K$ satisfies
$\mathrm{Tr}_{K/\mathbb{Q}}(c x^2) = 0$ for all $x \in \mathcal{M}(a)$. -/
theorem isPerfectUnaryForm_iff_trace_orthogonal_eq_zero [IsTotallyReal K] {a : K}
    (ha : IsTotallyPositive a) :
    IsPerfectUnaryForm a ↔
      ∀ c : K, (∀ x ∈ minimalVectors a, Algebra.trace ℚ K (c * (x : K) ^ 2) = 0) → c = 0 := by
  have ha' := NumberField.isTotallyPositive_iff.mp ha
  refine ⟨fun hperf c hc => ?_, fun horth => ⟨ha, fun b hb hμ hM => ?_⟩⟩
  · by_contra hc0
    classical
    have hfin := finite_unaryTraceForm_le ha (unaryMin a + 1)
    let T : Finset (𝓞 K) :=
      hfin.toFinset.filter (fun x => x ≠ 0 ∧ x ∉ minimalVectors a)
    let δ : ℚ := if hT : T.Nonempty then T.inf' hT (unaryTraceForm a) - unaryMin a else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hT
      · obtain ⟨x₀, hx₀T, hx₀eq⟩ := Finset.exists_mem_eq_inf' hT (unaryTraceForm a)
        rw [hx₀eq]
        have hx₀_props := (Finset.mem_filter.mp hx₀T).2
        have hle := unaryMin_le_of_ne_zero ha hx₀_props.1
        have hne : unaryTraceForm a x₀ ≠ unaryMin a := hx₀_props.2
        exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
      · exact zero_lt_one
    have hδ_le_one : δ ≤ 1 := by
      dsimp only [δ]
      split_ifs with hT
      · obtain ⟨x₀, hx₀T, hx₀eq⟩ := Finset.exists_mem_eq_inf' hT (unaryTraceForm a)
        rw [hx₀eq]
        have hx₀_le : unaryTraceForm a x₀ ≤ unaryMin a + 1 := by
          simpa using (Finset.mem_filter.mp hx₀T).1
        linarith
      · exact le_rfl
    have hgap :
        ∀ x : 𝓞 K, x ≠ 0 → x ∉ minimalVectors a → unaryMin a + δ ≤ unaryTraceForm a x := by
      intro x hx0 hxM
      by_cases hxle : unaryTraceForm a x ≤ unaryMin a + 1
      · have hxT : x ∈ T := by
          simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hxle, hx0, hxM⟩
        have hTne : T.Nonempty := ⟨x, hxT⟩
        have hinf : T.inf' hTne (unaryTraceForm a) ≤ unaryTraceForm a x := Finset.inf'_le _ hxT
        have hδ_eq : δ = T.inf' hTne (unaryTraceForm a) - unaryMin a := by
          dsimp only [δ]
          exact dite_eq_left hTne
        linarith
      · push Not at hxle
        linarith
    let g : InfinitePlace K → ℝ := fun v =>
      |embedding_of_isReal (IsTotallyReal.isReal v) c| /
        embedding_of_isReal (IsTotallyReal.isReal v) a
    let M : ℝ := 1 + ∑ v : InfinitePlace K, g v
    have hM_ge_one : 1 ≤ M := by
      dsimp only [M]
      have hsum : 0 ≤ ∑ v : InfinitePlace K, g v :=
        Finset.sum_nonneg fun v _ => div_nonneg (abs_nonneg _) (ha' v (IsTotallyReal.isReal v)).le
      linarith
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
    have hcw_le : ∀ (w : InfinitePlace K) (hw : w.IsReal),
        |embedding_of_isReal hw c| ≤ M * embedding_of_isReal hw a := by
      intro w hw
      have haw : 0 < embedding_of_isReal hw a := ha' w hw
      have hle := Finset.single_le_sum (f := g)
        (fun v _ => div_nonneg (abs_nonneg _) (ha' v (IsTotallyReal.isReal v)).le)
        (Finset.mem_univ w)
      have hratio : |embedding_of_isReal hw c| / embedding_of_isReal hw a ≤ M := by
        dsimp only [M, g] at hle ⊢
        linarith
      exact (div_le_iff₀ haw).mp hratio
    have hbound : ∀ x : 𝓞 K, |(unaryTraceForm c x : ℝ)| ≤ M * (unaryTraceForm a x : ℝ) := by
      intro x
      have hc_eq : (unaryTraceForm c x : ℝ) = ∑ w : InfinitePlace K,
          embedding_of_isReal (IsTotallyReal.isReal w) c *
            (embedding_of_isReal (IsTotallyReal.isReal w) (x : K)) ^ 2 :=
        unaryTraceForm_eq_sum_infinitePlace c x
      rw [hc_eq, unaryTraceForm_eq_sum_infinitePlace, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      have hw : w.IsReal := IsTotallyReal.isReal w
      have hcw := hcw_le w hw
      rw [abs_mul, abs_of_nonneg (sq_nonneg (embedding_of_isReal hw (x : K)))]
      nlinarith [sq_nonneg (embedding_of_isReal hw (x : K))]
    have hμ_pos : (0 : ℝ) < (unaryMin a : ℝ) := by exact_mod_cast unaryMin_pos ha
    have hδR_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
    have hthresh_pos :
        0 < min (1 / (2 * M)) ((δ : ℝ) / (2 * M * ((unaryMin a : ℝ) + (δ : ℝ)))) :=
      lt_min (by positivity) (by positivity)
    obtain ⟨ε, hε_pos_R, hε_lt⟩ := exists_rat_btwn hthresh_pos
    have hε_pos : 0 < ε := by exact_mod_cast hε_pos_R
    have hεM1 : (ε : ℝ) * M < 1 / 2 := by
      have h1 : (ε : ℝ) < 1 / (2 * M) := hε_lt.trans_le (min_le_left _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp h1
      linarith
    have hεM2 : (ε : ℝ) * M * ((unaryMin a : ℝ) + (δ : ℝ)) < (δ : ℝ) := by
      have h1 : (ε : ℝ) < (δ : ℝ) / (2 * M * ((unaryMin a : ℝ) + (δ : ℝ))) :=
        hε_lt.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * M * ((unaryMin a : ℝ) + (δ : ℝ)))).mp h1
      nlinarith
    let b : K := a + algebraMap ℚ K ε * c
    have hb_tp : IsTotallyPositive b := by
      rw [NumberField.isTotallyPositive_iff]
      intro w hw
      have haw : 0 < embedding_of_isReal hw a := ha' w hw
      have hcw := hcw_le w hw
      have hbw : embedding_of_isReal hw b =
          embedding_of_isReal hw a + (ε : ℝ) * embedding_of_isReal hw c := by
        simp [b, map_add, map_mul]
      rw [hbw]
      have habs_c :
          -(ε : ℝ) * |embedding_of_isReal hw c| ≤ (ε : ℝ) * embedding_of_isReal hw c := by
        have := neg_abs_le (embedding_of_isReal hw c)
        nlinarith
      have hprod :
          (ε : ℝ) * |embedding_of_isReal hw c| ≤ (ε : ℝ) * M * embedding_of_isReal hw a := by
        nlinarith
      nlinarith
    have hb_on_M : ∀ x ∈ minimalVectors a, unaryTraceForm b x = unaryMin a := by
      intro x hx
      have hcx : unaryTraceForm c x = 0 := hc x hx
      have hax : unaryTraceForm a x = unaryMin a := hx
      dsimp only [b]
      rw [unaryTraceForm_add_left, unaryTraceForm_ratCast_mul, hax, hcx, mul_zero, add_zero]
    have hb_off_M :
        ∀ x : 𝓞 K, x ≠ 0 → x ∉ minimalVectors a → unaryMin a < unaryTraceForm b x := by
      intro x hx0 hxM
      have hax_ge : (unaryMin a : ℝ) + (δ : ℝ) ≤ (unaryTraceForm a x : ℝ) := by
        exact_mod_cast hgap x hx0 hxM
      have hbx_eq : (unaryTraceForm b x : ℝ) =
          (unaryTraceForm a x : ℝ) + (ε : ℝ) * (unaryTraceForm c x : ℝ) := by
        dsimp only [b]
        rw [unaryTraceForm_add_left, unaryTraceForm_ratCast_mul]
        push_cast
        ring
      have hcx_le : |(unaryTraceForm c x : ℝ)| ≤ M * (unaryTraceForm a x : ℝ) := hbound x
      have h1 : -((ε : ℝ) * M * (unaryTraceForm a x : ℝ)) ≤
          (ε : ℝ) * (unaryTraceForm c x : ℝ) := by
        have := neg_abs_le (unaryTraceForm c x : ℝ)
        nlinarith
      have h2 : (1 - (ε : ℝ) * M) * ((unaryMin a : ℝ) + (δ : ℝ)) ≤
          (1 - (ε : ℝ) * M) * (unaryTraceForm a x : ℝ) := by
        nlinarith
      have hltR : (unaryMin a : ℝ) < (unaryTraceForm b x : ℝ) := by
        nlinarith
      exact_mod_cast hltR
    obtain ⟨x₁, hx₁M⟩ := minimalVectors_nonempty ha
    have hx₁0 : x₁ ≠ 0 := fun h0 => zero_notMem_minimalVectors ha (h0 ▸ hx₁M)
    have hμb : unaryMin b = unaryMin a := by
      refine unaryMin_eq_of_le ⟨x₁, hx₁0, hb_on_M x₁ hx₁M⟩ fun x hx0 => ?_
      by_cases hxM : x ∈ minimalVectors a
      · exact (hb_on_M x hxM).ge
      · exact (hb_off_M x hx0 hxM).le
    have hMb : minimalVectors b = minimalVectors a := by
      ext x
      simp only [mem_minimalVectors_iff, hμb]
      refine ⟨fun hbx => ?_, fun hax => hb_on_M x hax⟩
      by_contra hxM
      by_cases hx0 : x = 0
      · subst hx0
        rw [unaryTraceForm_zero] at hbx
        exact (unaryMin_pos ha).ne' hbx.symm
      · exact (hb_off_M x hx0 hxM).ne' hbx
    have hba : b = a := hperf.2 b hb_tp hμb hMb
    have hzero : algebraMap ℚ K ε * c = 0 := by
      have : a + algebraMap ℚ K ε * c = a := hba
      linear_combination this
    rcases mul_eq_zero.mp hzero with hεK | hc_zero
    · exact hε_pos.ne' ((map_eq_zero (algebraMap ℚ K)).mp hεK)
    · exact hc0 hc_zero
  · have hdiff : b - a = 0 := by
      refine horth (b - a) fun x hx => ?_
      have hx_b : x ∈ minimalVectors b := hM.symm ▸ hx
      have h1 : unaryTraceForm b x = unaryMin a := (mem_minimalVectors_iff.mp hx_b).trans hμ
      have h2 : unaryTraceForm a x = unaryMin a := mem_minimalVectors_iff.mp hx
      have hsub := unaryTraceForm_sub_left b a x
      rw [h1, h2, sub_self] at hsub
      exact hsub
    exact sub_eq_zero.mp hdiff

end PerfectionAndEquivalence

section FundamentalUnit

variable {K : Type*} [Field K]

/-- $GL_1(\mathcal{O}_K)$-equivalence of unary forms: $b = a u^2$ for some
$u \in \mathcal{O}_K^\times$. -/
def UnitEquiv (a b : K) : Prop :=
  ∃ u : (𝓞 K)ˣ, b = a * ((u : 𝓞 K) : K) ^ 2

/-- Characterizing equivalence for `UnitEquiv`. -/
lemma unitEquiv_iff (a b : K) :
    UnitEquiv a b ↔ ∃ u : (𝓞 K)ˣ, b = a * ((u : 𝓞 K) : K) ^ 2 :=
  Iff.rfl

/-- `UnitEquiv` is an equivalence relation. -/
theorem unitEquiv_equivalence : Equivalence (UnitEquiv (K := K)) where
  refl a := ⟨1, by simp⟩
  symm := by
    rintro a b ⟨u, rfl⟩
    refine ⟨u⁻¹, ?_⟩
    have hu : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, map_one]
    calc a = a * (((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) ^ 2 := by
          rw [hu, one_pow, mul_one]
      _ = a * ((u : 𝓞 K) : K) ^ 2 * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by ring
  trans := by
    rintro a b c ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    refine ⟨u₁ * u₂, ?_⟩
    simp only [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_pow, mul_assoc]

/-- A unit $u \in \mathcal{O}_K^\times$ is a **fundamental unit** of $K$ (with respect to a real
embedding $\sigma : K \to \mathbb{R}$) if $\sigma(u) > 1$ and $\sigma(u) \le \sigma(v)$ for every
unit $v \in \mathcal{O}_K^\times$ with $\sigma(v) > 1$. -/
def IsFundamentalUnit (u : (𝓞 K)ˣ) : Prop :=
  ∃ σ : K →+* ℝ, 1 < σ ((u : 𝓞 K) : K) ∧
    ∀ v : (𝓞 K)ˣ, 1 < σ ((v : 𝓞 K) : K) → σ ((u : 𝓞 K) : K) ≤ σ ((v : 𝓞 K) : K)

/-- Characterizing equivalence for `IsFundamentalUnit`. -/
lemma isFundamentalUnit_iff (u : (𝓞 K)ˣ) :
    IsFundamentalUnit u ↔
      ∃ σ : K →+* ℝ, 1 < σ ((u : 𝓞 K) : K) ∧
        ∀ v : (𝓞 K)ˣ, 1 < σ ((v : 𝓞 K) : K) → σ ((u : 𝓞 K) : K) ≤ σ ((v : 𝓞 K) : K) :=
  Iff.rfl

end FundamentalUnit

section EquivalenceRelations

variable {K : Type*} [Field K] [CharZero K]

/-- Homothety equivalence of unary forms: $b = \lambda a$ for some $\lambda \in \mathbb{Q}^+$. -/
def HomotheticEquiv (a b : K) : Prop :=
  ∃ q : ℚ, 0 < q ∧ b = algebraMap ℚ K q * a

/-- Characterizing equivalence for `HomotheticEquiv`. -/
lemma homotheticEquiv_iff (a b : K) :
    HomotheticEquiv a b ↔ ∃ q : ℚ, 0 < q ∧ b = algebraMap ℚ K q * a :=
  Iff.rfl

/-- `HomotheticEquiv` is an equivalence relation. -/
theorem homotheticEquiv_equivalence : Equivalence (HomotheticEquiv (K := K)) where
  refl a := ⟨1, zero_lt_one, by simp⟩
  symm := by
    rintro a b ⟨q, hq, rfl⟩
    refine ⟨q⁻¹, inv_pos.mpr hq, ?_⟩
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero (algebraMap ℚ K)).mpr hq.ne'),
      one_mul]
  trans := by
    rintro a b c ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
    exact ⟨q₂ * q₁, mul_pos hq₂ hq₁, by rw [map_mul, mul_assoc]⟩

/-- Combined homothety and $GL_1(\mathcal{O}_K)$ equivalence: $b = \lambda a u^2$ for some
$\lambda \in \mathbb{Q}^+$ and $u \in \mathcal{O}_K^\times$. -/
def PerfectFormEquiv (a b : K) : Prop :=
  ∃ (q : ℚ) (u : (𝓞 K)ˣ), 0 < q ∧ b = algebraMap ℚ K q * a * ((u : 𝓞 K) : K) ^ 2

/-- Characterizing equivalence for `PerfectFormEquiv`. -/
lemma perfectFormEquiv_iff (a b : K) :
    PerfectFormEquiv a b ↔
      ∃ (q : ℚ) (u : (𝓞 K)ˣ), 0 < q ∧ b = algebraMap ℚ K q * a * ((u : 𝓞 K) : K) ^ 2 :=
  Iff.rfl

/-- Homothety implies `PerfectFormEquiv`. -/
lemma HomotheticEquiv.perfectFormEquiv {a b : K} (h : HomotheticEquiv a b) :
    PerfectFormEquiv a b := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, 1, hq, by simp⟩

/-- $GL_1(\mathcal{O}_K)$-equivalence implies `PerfectFormEquiv`. -/
lemma UnitEquiv.perfectFormEquiv {a b : K} (h : UnitEquiv a b) :
    PerfectFormEquiv a b := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨1, u, zero_lt_one, by simp⟩

/-- `PerfectFormEquiv` is an equivalence relation. -/
theorem perfectFormEquiv_equivalence : Equivalence (PerfectFormEquiv (K := K)) where
  refl a := ⟨1, 1, zero_lt_one, by simp⟩
  symm := by
    rintro a b ⟨q, u, hq, rfl⟩
    refine ⟨q⁻¹, u⁻¹, inv_pos.mpr hq, ?_⟩
    have hu : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, map_one]
    have hqK : algebraMap ℚ K q⁻¹ * algebraMap ℚ K q = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hq.ne', map_one]
    calc a = (algebraMap ℚ K q⁻¹ * algebraMap ℚ K q) * a *
            (((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) ^ 2 := by
          rw [hqK, hu, one_mul, one_pow, mul_one]
      _ = algebraMap ℚ K q⁻¹ * (algebraMap ℚ K q * a * ((u : 𝓞 K) : K) ^ 2) *
            (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by ring
  trans := by
    rintro a b c ⟨q₁, u₁, hq₁, rfl⟩ ⟨q₂, u₂, hq₂, rfl⟩
    refine ⟨q₂ * q₁, u₁ * u₂, mul_pos hq₂ hq₁, ?_⟩
    simp only [map_mul, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, mul_pow]
    ring

/-- `PerfectFormEquiv` preserves total positivity. -/
lemma PerfectFormEquiv.isTotallyPositive {a b : K} (hab : PerfectFormEquiv a b)
    (ha : IsTotallyPositive a) : IsTotallyPositive b := by
  obtain ⟨q, u, hq, rfl⟩ := hab
  have hu : ((u : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u)
  exact ((isTotallyPositive_ratCast hq).mul ha).mul (isTotallyPositive_sq hu)

end EquivalenceRelations

section ClassCountExplicit

variable (K : Type*) [Field K] [NumberField K]

/-- The subtype of perfect unary forms over $K$. -/
def PerfectUnaryForm : Type _ :=
  {a : K // IsPerfectUnaryForm a}

/-- The setoid on `PerfectUnaryForm K` induced by homothety and
$GL_1(\mathcal{O}_K)$-equivalence. -/
def perfectFormSetoid : Setoid (PerfectUnaryForm K) where
  r x y := PerfectFormEquiv x.1 y.1
  iseqv :=
    { refl := fun x => perfectFormEquiv_equivalence.refl x.1
      symm := fun h => perfectFormEquiv_equivalence.symm h
      trans := fun h₁ h₂ => perfectFormEquiv_equivalence.trans h₁ h₂ }

/-- Equivalence classes of perfect unary forms up to homothety and
$GL_1(\mathcal{O}_K)$-action. -/
def PerfectFormClass : Type _ :=
  Quotient (perfectFormSetoid K)

/-- The number $n_K$ of $GL_1(\mathcal{O}_K)$-inequivalent homothety classes of perfect unary forms
of $K$. -/
noncomputable def perfectFormClassCount : ℕ :=
  Nat.card (PerfectFormClass K)

end ClassCountExplicit

section ClassCountAndNeighbours

variable {K : Type*} [Field K] [NumberField K]

/-- `PerfectFormEquiv` preserves perfection of unary forms. -/
theorem PerfectFormEquiv.isPerfectUnaryForm {a b : K} (hab : PerfectFormEquiv a b)
    (ha : IsPerfectUnaryForm a) : IsPerfectUnaryForm b := by
  refine ⟨hab.isTotallyPositive ha.1, fun c hc hμ hM => ?_⟩
  obtain ⟨q, u, hq, rfl⟩ := hab
  let c' : K := algebraMap ℚ K q⁻¹ * c * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hc'c : PerfectFormEquiv c c' := ⟨q⁻¹, u⁻¹, inv_pos.mpr hq, rfl⟩
  have hc'_tp : IsTotallyPositive c' := hc'c.isTotallyPositive hc
  have hu : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one]
  have hqK : algebraMap ℚ K q * algebraMap ℚ K q⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq.ne', map_one]
  have hμ_c' : unaryMin c' = unaryMin a := by
    dsimp only [c']
    rw [unaryMin_unit_mul, unaryMin_ratCast_mul (inv_pos.mpr hq), hμ,
      unaryMin_unit_mul, unaryMin_ratCast_mul hq, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  have hM_c' : minimalVectors c' = minimalVectors a := by
    ext x
    dsimp only [c']
    rw [minimalVectors_unit_mul, Set.mem_ofPred_eq,
      minimalVectors_ratCast_mul (inv_pos.mpr hq)]
    have hmem : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x) ∈ minimalVectors c ↔
        (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x) ∈
          minimalVectors (algebraMap ℚ K q * a * ((u : 𝓞 K) : K) ^ 2) := by
      rw [hM]
    rw [hmem, minimalVectors_unit_mul, Set.mem_ofPred_eq, minimalVectors_ratCast_mul hq,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hc'_eq : c' = a := ha.2 c' hc'_tp hμ_c' hM_c'
  rw [← hc'_eq]
  dsimp only [c']
  calc c = (algebraMap ℚ K q * algebraMap ℚ K q⁻¹) * c *
          ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((u : 𝓞 K) : K)) ^ 2 := by
        rw [mul_comm (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K), hu, hqK, one_mul, one_pow, mul_one]
    _ = algebraMap ℚ K q * (algebraMap ℚ K q⁻¹ * c * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) *
          ((u : 𝓞 K) : K) ^ 2 := by ring

/-- Homothety preserves perfection of unary forms. -/
lemma HomotheticEquiv.isPerfectUnaryForm {a b : K} (hab : HomotheticEquiv a b)
    (ha : IsPerfectUnaryForm a) : IsPerfectUnaryForm b :=
  hab.perfectFormEquiv.isPerfectUnaryForm ha

/-- $GL_1(\mathcal{O}_K)$-equivalence preserves perfection of unary forms. -/
lemma UnitEquiv.isPerfectUnaryForm {a b : K} (hab : UnitEquiv a b)
    (ha : IsPerfectUnaryForm a) : IsPerfectUnaryForm b :=
  hab.perfectFormEquiv.isPerfectUnaryForm ha

/-- If `fs : Fin n → K` is a complete irredundant list of representatives of perfect unary forms
up to `PerfectFormEquiv`, then `perfectFormClassCount K = n`. -/
theorem perfectFormClassCount_eq_of_equiv_fin {n : ℕ} (fs : Fin n → K)
    (hperf : ∀ i, IsPerfectUnaryForm (fs i))
    (hinj : ∀ i j, i ≠ j → ¬ PerfectFormEquiv (fs i) (fs j))
    (hcover : ∀ a : K, IsPerfectUnaryForm a → ∃ i, PerfectFormEquiv a (fs i)) :
    perfectFormClassCount K = n := by
  let f : Fin n → PerfectFormClass K := fun i => Quotient.mk (perfectFormSetoid K) ⟨fs i, hperf i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hinj i j hne (Quotient.exact hij)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨i, hi⟩ := hcover a ha
    exact ⟨i, Quotient.sound (perfectFormEquiv_equivalence.symm hi)⟩
  rw [perfectFormClassCount, ← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
    Nat.card_fin]

/-- Unnormalized neighbouring perfect unary forms: two perfect forms $a x^2, b x^2$ whose sets of
minimal vectors intersect nontrivially ($\mathcal{M}(a) \cap \mathcal{M}(b) \neq \emptyset$). -/
def IsUnnormalizedNeighbour (a b : K) : Prop :=
  IsPerfectUnaryForm a ∧ IsPerfectUnaryForm b ∧ (minimalVectors a ∩ minimalVectors b).Nonempty

/-- Characterizing equivalence for `IsUnnormalizedNeighbour`. -/
lemma isUnnormalizedNeighbour_iff (a b : K) :
    IsUnnormalizedNeighbour a b ↔
      IsPerfectUnaryForm a ∧ IsPerfectUnaryForm b ∧
        (minimalVectors a ∩ minimalVectors b).Nonempty :=
  Iff.rfl

/-- Normalized neighbouring perfect unary forms: distinct perfect forms $b_1 x^2, b_2 x^2$ with
equal minimum $\mu(b_1) = \mu(b_2)$ and nontrivial intersection
$\mathcal{M}(b_1) \cap \mathcal{M}(b_2) \neq \emptyset$. -/
def IsNeighbouringForm (b₁ b₂ : K) : Prop :=
  IsPerfectUnaryForm b₁ ∧ IsPerfectUnaryForm b₂ ∧ b₁ ≠ b₂ ∧
    unaryMin b₁ = unaryMin b₂ ∧ (minimalVectors b₁ ∩ minimalVectors b₂).Nonempty

/-- Characterizing equivalence for `IsNeighbouringForm`. -/
lemma isNeighbouringForm_iff (b₁ b₂ : K) :
    IsNeighbouringForm b₁ b₂ ↔
      IsPerfectUnaryForm b₁ ∧ IsPerfectUnaryForm b₂ ∧ b₁ ≠ b₂ ∧
        unaryMin b₁ = unaryMin b₂ ∧ (minimalVectors b₁ ∩ minimalVectors b₂).Nonempty :=
  Iff.rfl

/-- Normalized neighbours are in particular unnormalized neighbours. -/
lemma IsNeighbouringForm.isUnnormalizedNeighbour {b₁ b₂ : K} (h : IsNeighbouringForm b₁ b₂) :
    IsUnnormalizedNeighbour b₁ b₂ :=
  ⟨h.1, h.2.1, h.2.2.2.2⟩

end ClassCountAndNeighbours

end Papers.arxiv_2404_01538
