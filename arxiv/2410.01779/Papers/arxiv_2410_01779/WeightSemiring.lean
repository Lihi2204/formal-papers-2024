module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v1),
   https://arxiv.org/abs/2410.01779v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Algebraic Semiring Structure of the Weight Space and Sum Potentials

This module formalizes the weight space $\mathcal{Z} = \bigcup_{q \ge 0} \mathcal{Z}_q$ of a
two-layer quadratic network in the Fourier domain (`arXiv:2410.01779v1`), its commutative semiring
structure under hidden-node concatenation and Khatri-Rao (columnwise Kronecker) multiplication
modulo hidden-node permutation, the ring homomorphism property of sum potentials, the algebra of
$0/1$-sets, and the sufficient conditions for global minimizers of the decoupled spectral $L_2$
loss under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01779.ParamIndex`: Three-element parameter index $\{a, b, c\}$ for the two
  fan-in weight banks and the fan-out weight bank.
* `Papers.arxiv_2410_01779.RawWeight`: Fourier-domain weight tensor
  $\mathbf{z} = \{z_{pkj}\} \in \mathcal{Z}_q$ with $q$ hidden nodes.
* `Papers.arxiv_2410_01779.WeightSpace`: Quotient weight space $\mathcal{Z}$ identifying
  fixed-order raw weights up to hidden-node permutations.
* `Papers.arxiv_2410_01779.instCommSemiringWeightSpace`: Commutative semiring structure
  $\langle \mathcal{Z}, +, * \rangle$ on `WeightSpace K`.
* `Papers.arxiv_2410_01779.sumPotentialHom`: Any sum potential $r : \mathcal{Z} \to \mathbb{C}$
  is a semiring homomorphism (`WeightSpace K →+* ℂ`).
* `Papers.arxiv_2410_01779.ordHom`: Hidden-node order $\mathrm{ord} : \mathcal{Z} \to \mathbb{N}$
  as a semiring homomorphism (`WeightSpace K →+* ℕ`).
* `Papers.arxiv_2410_01779.spCross`, `Papers.arxiv_2410_01779.spSelf`: Specific cubic sum
  potentials $r_{k_1 k_2 k}$ and $r_{p k_1 k_2 k}$ appearing in the analytic $L_2$ loss.
* `Papers.arxiv_2410_01779.hasZeroOneSets_mul`, `Papers.arxiv_2410_01779.hasZeroOneSets_add`:
  Composition rules for $0/1$-sets under multiplication and addition in $\mathcal{Z}$.
* `Papers.arxiv_2410_01779.spectralLoss`, `Papers.arxiv_2410_01779.spectralLossReal`:
  Analytic Fourier-space $L_2$ objective $\ell(\mathbf{z}) = d^{-1} \sum_{k \neq 0} \ell_k +
  (d-1)/d$.
* `Papers.arxiv_2410_01779.spectralLoss_eq_zero_of_sufficient`,
  `Papers.arxiv_2410_01779.spectralLossReal_nonneg`: Non-negativity of the real spectral loss and
  sufficiency of the $(R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*, R_{\mathrm{g}})$ $0/1$-set
  condition for achieving the global minimum $\ell(\mathbf{z}) = 0$.
* `Papers.arxiv_2410_01779.satisfiesSufficientGlobalCond_mul_unit`: Stability of global
  minimizers under multiplication by unit weights.

## Source correspondence

* Section 3, Definition 1 (`0/1-set`): `HasZeroSet`, `HasOneSet`, `HasZeroOneSets`.
* Section 3, Lemma 1 (`co:globalminimizer`): `SatisfiesSufficientGlobalCond`,
  `spectralLossAt_eq_neg_one_of_sufficient`, `spectralLoss_eq_zero_of_sufficient`,
  `spectralLossReal_nonneg`.
* Section 4 & Appendix C, Definitions 2–5 (`def:order-weight`, `def:scalar-multiplication`,
  `def:permutation-invariant`, `def:operationsinz`): `WeightSpace.ord`, `WeightSpace.smul`,
  `PackedWeight.PermRel`, `WeightSpace`, `RawWeight.add`, `RawWeight.mul`.
* Section 4 & Appendix C, Theorem 2 (`thm:semi-ring`): `instCommSemiringWeightSpace`,
  `weightSpace_commSemiring`.
* Section 4 & Appendix C, Definition 6 (`def:sum-potential`), Observation 1, Theorem 3
  (`thm:pothomo`), Observation 2 (`lemma:ordhomo`): `RawWeight.evalSP`, `WeightSpace.evalSP`,
  `sumPotentialHom`, `ordHom`, `spCross`, `spSelf`.
* Section 4, Lemma 2 (`lemma:composesol`), Definition 7, Corollary 1 (`co:algebraoptimizer`):
  `hasZeroOneSets_mul`, `hasZeroOneSets_add`, `IsUnitWeight`,
  `satisfiesSufficientGlobalCond_mul_unit`.

## Formalization Notes

* Section 4, Corollary 1 (`co:algebraoptimizer`, `neurips2025.tex:341-344` in `arXiv:2410.01779v1`):
  states that multiplying any global solution $\mathbf{z}$ (`spectralLossReal z = 0`) by a unit
  $\mathbf{y}$ gives a global solution. While true under `SatisfiesSufficientGlobalCond z`
  (`satisfiesSufficientGlobalCond_mul_unit`), it is false for non-sufficient zero-loss solutions
  such as Corollary 5's $\mathbf{z}_{F4/6}$ (see `cor1_non_sufficient_mul_unit_counterexample` in
  `Papers/arxiv_2410_01779/GlobalSolutions.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Parameter Index and Raw Weights -/

/-- The three parameter bank indices $\{a, b, c\}$ of a two-layer network: `a` and `b` index the
two input weight banks and `c` indexes the output weight bank. -/
inductive ParamIndex : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Finite type instance enumerating the three parameter banks `{a, b, c}`. -/
instance instFintypeParamIndex : Fintype ParamIndex where
  elems := {.a, .b, .c}
  complete := by
    intro x
    cases x <;> simp

theorem ParamIndex.univ_eq : (Finset.univ : Finset ParamIndex) = {.a, .b, .c} := rfl

@[simp]
theorem ParamIndex.card_eq : Fintype.card ParamIndex = 3 := rfl

@[simp]
theorem ParamIndex.sum_univ {M : Type*} [AddCommMonoid M] (f : ParamIndex → M) :
    ∑ p : ParamIndex, f p = f .a + f .b + f .c := by
  change ∑ p ∈ ({.a, .b, .c} : Finset ParamIndex), f p = f .a + f .b + f .c
  simp [add_assoc]

/-- A raw Fourier-domain weight tensor $\mathbf{z} = \{z_{pkj}\} \in \mathcal{Z}_q$ with frequency
index type `K` and `q` hidden nodes. -/
abbrev RawWeight (K : Type*) (q : ℕ) : Type _ :=
  ParamIndex → K → Fin q → ℂ

/-- A raw weight tensor satisfies the Hermitian symmetry constraint if
$z_{p,-k,j} = \overline{z_{pkj}}$ for all parameter banks $p$, frequencies $k$, and hidden nodes
$j$, corresponding to real-valued spatial weights. -/
def RawWeight.IsHermitian {K : Type*} [Neg K] {q : ℕ} (z : RawWeight K q) : Prop :=
  ∀ p k j, z p (-k) j = star (z p k j)

@[simp]
theorem RawWeight.isHermitian_iff {K : Type*} [Neg K] {q : ℕ} (z : RawWeight K q) :
    z.IsHermitian ↔ ∀ p k j, z p (-k) j = star (z p k j) :=
  Iff.rfl

/-- A raw weight tensor has zero DC (constant-frequency) component if $z_{p,0,j} = 0$ for all
parameter banks $p$ and hidden nodes $j$. -/
def RawWeight.IsZeroDC {K : Type*} [Zero K] {q : ℕ} (z : RawWeight K q) : Prop :=
  ∀ p j, z p 0 j = 0

@[simp]
theorem RawWeight.isZeroDC_iff {K : Type*} [Zero K] {q : ℕ} (z : RawWeight K q) :
    z.IsZeroDC ↔ ∀ p j, z p 0 j = 0 :=
  Iff.rfl

/-- The empty raw weight tensor of order $0$, representing a network with $0$ hidden nodes. -/
def RawWeight.zero (K : Type*) : RawWeight K 0 :=
  fun _ _ j => Fin.elim0 j

/-- The multiplicative identity raw weight tensor of order $1$, with all entries equal to $1$. -/
def RawWeight.one (K : Type*) : RawWeight K 1 :=
  fun _ _ _ => 1

@[simp]
theorem RawWeight.one_apply {K : Type*} (p : ParamIndex) (k : K) (j : Fin 1) :
    RawWeight.one K p k j = 1 :=
  rfl

/-- Elementwise complex scalar multiplication $(\alpha \mathbf{z})_{pkj} = \alpha z_{pkj}$ on raw
weight tensors of order $q$. -/
def RawWeight.smul {K : Type*} {q : ℕ} (α : ℂ) (z : RawWeight K q) : RawWeight K q :=
  fun p k j => α * z p k j

@[simp]
theorem RawWeight.smul_apply {K : Type*} {q : ℕ} (α : ℂ) (z : RawWeight K q)
    (p : ParamIndex) (k : K) (j : Fin q) :
    RawWeight.smul α z p k j = α * z p k j :=
  rfl

/-- Hidden-node concatenation $\mathbf{z}_1 + \mathbf{z}_2 \in \mathcal{Z}_{q_1 + q_2}$ of two raw
weight tensors. -/
def RawWeight.add {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    RawWeight K (q₁ + q₂) :=
  fun p k j => Fin.addCases (z₁ p k) (z₂ p k) j

@[simp]
theorem RawWeight.add_apply {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (j : Fin (q₁ + q₂)) :
    RawWeight.add z₁ z₂ p k j = Fin.addCases (z₁ p k) (z₂ p k) j :=
  rfl

theorem RawWeight.add_castAdd {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (j : Fin q₁) :
    RawWeight.add z₁ z₂ p k (Fin.castAdd q₂ j) = z₁ p k j := by
  simp [RawWeight.add]

theorem RawWeight.add_natAdd {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (j : Fin q₂) :
    RawWeight.add z₁ z₂ p k (Fin.natAdd q₁ j) = z₂ p k j := by
  simp [RawWeight.add]

theorem RawWeight.add_finSumFinEquiv {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (s : Fin q₁ ⊕ Fin q₂) :
    RawWeight.add z₁ z₂ p k (finSumFinEquiv s) = Sum.elim (z₁ p k) (z₂ p k) s := by
  cases s with
  | inl j₁ => simp [finSumFinEquiv_apply_left]
  | inr j₂ => simp [finSumFinEquiv_apply_right]

/-- Hidden-node Khatri-Rao (fiberwise Kronecker) product
$\mathbf{z}_1 * \mathbf{z}_2 \in \mathcal{Z}_{q_1 q_2}$ of two raw weight tensors. -/
def RawWeight.mul {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    RawWeight K (q₁ * q₂) :=
  fun p k j => z₁ p k (finProdFinEquiv.symm j).1 * z₂ p k (finProdFinEquiv.symm j).2

@[simp]
theorem RawWeight.mul_apply {K : Type*} {q₁ q₂ : ℕ} (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (j : Fin (q₁ * q₂)) :
    RawWeight.mul z₁ z₂ p k j =
      z₁ p k (finProdFinEquiv.symm j).1 * z₂ p k (finProdFinEquiv.symm j).2 :=
  rfl

theorem RawWeight.mul_finProdFinEquiv {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂)
    (p : ParamIndex) (k : K) (j : Fin q₁ × Fin q₂) :
    RawWeight.mul z₁ z₂ p k (finProdFinEquiv j) = z₁ p k j.1 * z₂ p k j.2 := by
  simp [RawWeight.mul]

theorem RawWeight.isHermitian_zero (K : Type*) [Neg K] :
    (RawWeight.zero K).IsHermitian := by
  intro _ _ j
  exact Fin.elim0 j

theorem RawWeight.isHermitian_one (K : Type*) [Neg K] :
    (RawWeight.one K).IsHermitian := by
  intro _ _ _
  simp [RawWeight.one]

theorem RawWeight.IsHermitian.add {K : Type*} [Neg K] {q₁ q₂ : ℕ}
    {z₁ : RawWeight K q₁} {z₂ : RawWeight K q₂}
    (h₁ : z₁.IsHermitian) (h₂ : z₂.IsHermitian) :
    (RawWeight.add z₁ z₂).IsHermitian := by
  intro p k j
  induction j using Fin.addCases with
  | left j₁ => simp [h₁ p k j₁]
  | right j₂ => simp [h₂ p k j₂]

theorem RawWeight.IsHermitian.mul {K : Type*} [Neg K] {q₁ q₂ : ℕ}
    {z₁ : RawWeight K q₁} {z₂ : RawWeight K q₂}
    (h₁ : z₁.IsHermitian) (h₂ : z₂.IsHermitian) :
    (RawWeight.mul z₁ z₂).IsHermitian := by
  intro p k j
  simp [RawWeight.mul, h₁ p k, h₂ p k, star_mul, mul_comm]

theorem RawWeight.IsHermitian.smul_of_star_eq {K : Type*} [Neg K] {q : ℕ}
    {α : ℂ} (hα : star α = α) {z : RawWeight K q} (hz : z.IsHermitian) :
    (RawWeight.smul α z).IsHermitian := by
  intro p k j
  simp [RawWeight.smul, hz p k j, star_mul, hα, mul_comm]

theorem RawWeight.isZeroDC_zero (K : Type*) [Zero K] :
    (RawWeight.zero K).IsZeroDC := by
  intro _ j
  exact Fin.elim0 j

theorem RawWeight.IsZeroDC.smul {K : Type*} [Zero K] {q : ℕ} (α : ℂ)
    {z : RawWeight K q} (hz : z.IsZeroDC) :
    (RawWeight.smul α z).IsZeroDC := by
  intro p j
  simp [RawWeight.smul, hz p j]

theorem RawWeight.IsZeroDC.add {K : Type*} [Zero K] {q₁ q₂ : ℕ}
    {z₁ : RawWeight K q₁} {z₂ : RawWeight K q₂}
    (h₁ : z₁.IsZeroDC) (h₂ : z₂.IsZeroDC) :
    (RawWeight.add z₁ z₂).IsZeroDC := by
  intro p j
  induction j using Fin.addCases with
  | left j₁ => simp [h₁ p j₁]
  | right j₂ => simp [h₂ p j₂]

theorem RawWeight.IsZeroDC.mul_left {K : Type*} [Zero K] {q₁ q₂ : ℕ}
    {z₁ : RawWeight K q₁} (z₂ : RawWeight K q₂) (h₁ : z₁.IsZeroDC) :
    (RawWeight.mul z₁ z₂).IsZeroDC := by
  intro p j
  simp [RawWeight.mul, h₁ p]

theorem RawWeight.IsZeroDC.mul_right {K : Type*} [Zero K] {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) {z₂ : RawWeight K q₂} (h₂ : z₂.IsZeroDC) :
    (RawWeight.mul z₁ z₂).IsZeroDC := by
  intro p j
  simp [RawWeight.mul, h₂ p]

theorem RawWeight.IsZeroDC.mul {K : Type*} [Zero K] {q₁ q₂ : ℕ}
    {z₁ : RawWeight K q₁} {z₂ : RawWeight K q₂}
    (h₁ : z₁.IsZeroDC) (_h₂ : z₂.IsZeroDC) :
    (RawWeight.mul z₁ z₂).IsZeroDC :=
  h₁.mul_left z₂

/-! ### Permutation Equivalence and Quotient Weight Space $\mathcal{Z}$ -/

/-- A sigma-packaged weight tensor bundling the hidden-node count `ord` with a raw weight tensor of
that order. -/
structure PackedWeight (K : Type*) where
  /-- Number of hidden nodes $q = \mathrm{ord}(\mathbf{z})$. -/
  ord : ℕ
  /-- Raw Fourier-domain weight tensor $\mathbf{z} \in \mathcal{Z}_q$. -/
  val : RawWeight K ord

/-- Two packed weights are permutation-equivalent if they have the same hidden-node order and
differ only by a permutation along the hidden-node index $j$. -/
def PackedWeight.PermRel {K : Type*} (w₁ w₂ : PackedWeight K) : Prop :=
  ∃ h : w₁.ord = w₂.ord, ∃ σ : Equiv.Perm (Fin w₁.ord),
    ∀ p k j, w₂.val p k (Fin.cast h j) = w₁.val p k (σ j)

theorem PackedWeight.PermRel.refl {K : Type*} (w : PackedWeight K) : w.PermRel w :=
  ⟨rfl, Equiv.refl _, fun _ _ _ => rfl⟩

theorem PackedWeight.PermRel.symm {K : Type*} {w₁ w₂ : PackedWeight K}
    (h : w₁.PermRel w₂) : w₂.PermRel w₁ := by
  rcases w₁ with ⟨q₁, z₁⟩
  rcases w₂ with ⟨q₂, z₂⟩
  rcases h with ⟨hq, σ, hval⟩
  dsimp at hq
  subst hq
  refine ⟨rfl, σ.symm, fun p k j => ?_⟩
  have h0 := hval p k (σ.symm j)
  simpa using h0.symm

theorem PackedWeight.PermRel.trans {K : Type*} {w₁ w₂ w₃ : PackedWeight K}
    (h₁₂ : w₁.PermRel w₂) (h₂₃ : w₂.PermRel w₃) : w₁.PermRel w₃ := by
  rcases w₁ with ⟨q₁, z₁⟩
  rcases w₂ with ⟨q₂, z₂⟩
  rcases w₃ with ⟨q₃, z₃⟩
  rcases h₁₂ with ⟨hq₁₂, σ₁, hval₁⟩
  rcases h₂₃ with ⟨hq₂₃, σ₂, hval₂⟩
  dsimp at hq₁₂ hq₂₃
  subst hq₁₂
  subst hq₂₃
  refine ⟨rfl, σ₂.trans σ₁, fun p k j => ?_⟩
  have h2 : z₃ p k j = z₂ p k (σ₂ j) := hval₂ p k j
  have h1 : z₂ p k (σ₂ j) = z₁ p k (σ₁ (σ₂ j)) := hval₁ p k (σ₂ j)
  exact h2.trans h1

/-- Equivalence relation on `PackedWeight K` identifying raw weights up to hidden-node
permutation. -/
instance instSetoidPackedWeight (K : Type*) : Setoid (PackedWeight K) where
  r := PackedWeight.PermRel
  iseqv := ⟨PackedWeight.PermRel.refl, PackedWeight.PermRel.symm, PackedWeight.PermRel.trans⟩

@[simp]
theorem PackedWeight.equiv_iff {K : Type*} (w₁ w₂ : PackedWeight K) :
    w₁ ≈ w₂ ↔ w₁.PermRel w₂ :=
  Iff.rfl

/-- Equivalence criterion between two packed weights via an arbitrary equivalence of hidden-node
index types `Fin w₂.ord ≃ Fin w₁.ord`. -/
theorem PackedWeight.permRel_of_equiv {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) (e : Fin q₂ ≃ Fin q₁)
    (h : ∀ p k j, z₂ p k j = z₁ p k (e j)) :
    PackedWeight.PermRel ⟨q₁, z₁⟩ ⟨q₂, z₂⟩ := by
  have hq : q₁ = q₂ := by
    have hcard := Fintype.card_congr e
    simpa using hcard.symm
  subst hq
  exact ⟨rfl, e, h⟩

/-- Equivalently, if two packed weights are related by `PermRel`, there exists an equivalence
`e : Fin w₂.ord ≃ Fin w₁.ord` intertwining their raw tensors. -/
theorem PackedWeight.exists_equiv_of_permRel {K : Type*} {w₁ w₂ : PackedWeight K}
    (h : w₁.PermRel w₂) :
    ∃ e : Fin w₂.ord ≃ Fin w₁.ord, ∀ p k j, w₂.val p k j = w₁.val p k (e j) := by
  rcases w₁ with ⟨q₁, z₁⟩
  rcases w₂ with ⟨q₂, z₂⟩
  rcases h with ⟨hq, σ, hval⟩
  dsimp at hq hval ⊢
  subst hq
  exact ⟨σ, hval⟩

/-- The weight space $\mathcal{Z} = \bigcup_{q \ge 0} \mathcal{Z}_q$ modulo hidden-node
permutation. -/
def WeightSpace (K : Type*) : Type _ :=
  Quotient (instSetoidPackedWeight K)

/-- Canonical projection from a raw weight tensor $\mathbf{z} \in \mathcal{Z}_q$ to the quotient
weight space $\mathcal{Z}$. -/
def WeightSpace.ofRaw {K : Type*} {q : ℕ} (z : RawWeight K q) : WeightSpace K :=
  Quotient.mk (instSetoidPackedWeight K) ⟨q, z⟩

/-- Induction principle for `WeightSpace K` reducing goals to raw weight tensors `ofRaw z`. -/
theorem WeightSpace.ind {K : Type*} {motive : WeightSpace K → Prop}
    (ofRaw : ∀ (q : ℕ) (z : RawWeight K q), motive (WeightSpace.ofRaw z))
    (z : WeightSpace K) : motive z :=
  Quotient.inductionOn z fun ⟨q, w⟩ => ofRaw q w

/-- Two raw weight tensors of orders $q_1, q_2$ represent the same element of `WeightSpace K`
whenever an equivalence `Fin q₂ ≃ Fin q₁` intertwines their entries. -/
theorem WeightSpace.ofRaw_eq_of_equiv {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) (e : Fin q₂ ≃ Fin q₁)
    (h : ∀ p k j, z₂ p k j = z₁ p k (e j)) :
    WeightSpace.ofRaw z₁ = WeightSpace.ofRaw z₂ :=
  Quotient.sound (PackedWeight.permRel_of_equiv z₁ z₂ e h)

/-- Two raw weight tensors of the same order $q$ that differ by a hidden-node permutation represent
the same element of `WeightSpace K`. -/
theorem WeightSpace.ofRaw_eq_of_perm {K : Type*} {q : ℕ}
    (z₁ z₂ : RawWeight K q) (σ : Equiv.Perm (Fin q))
    (h : ∀ p k j, z₂ p k j = z₁ p k (σ j)) :
    WeightSpace.ofRaw z₁ = WeightSpace.ofRaw z₂ :=
  WeightSpace.ofRaw_eq_of_equiv z₁ z₂ σ h

/-- Two raw weight tensors of order $0$ always define the same element of `WeightSpace K`. -/
theorem WeightSpace.ofRaw_eq_of_ord_zero {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) (h₁ : q₁ = 0) (h₂ : q₂ = 0) :
    WeightSpace.ofRaw z₁ = WeightSpace.ofRaw z₂ := by
  subst h₁; subst h₂
  refine WeightSpace.ofRaw_eq_of_perm z₁ z₂ (Equiv.refl _) ?_
  intro _ _ j
  exact Fin.elim0 j

/-- The order $\mathrm{ord}(\mathbf{z}) \in \mathbb{N}$ of a weight $\mathbf{z} \in \mathcal{Z}$,
equal to its number of hidden nodes. -/
def WeightSpace.ord {K : Type*} (z : WeightSpace K) : ℕ :=
  Quotient.liftOn z PackedWeight.ord fun _ _ h => h.1

@[simp]
theorem WeightSpace.ord_ofRaw {K : Type*} {q : ℕ} (z : RawWeight K q) :
    (WeightSpace.ofRaw z).ord = q :=
  rfl

/-- Complex scalar multiplication $\alpha \mathbf{z}$ on `WeightSpace K`. -/
def WeightSpace.smul {K : Type*} (α : ℂ) (z : WeightSpace K) : WeightSpace K :=
  Quotient.liftOn z (fun w => WeightSpace.ofRaw (RawWeight.smul α w.val)) fun w₁ w₂ h => by
    rcases PackedWeight.exists_equiv_of_permRel h with ⟨e, he⟩
    exact WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => by simp [he p k j]

instance instSMulComplexWeightSpace (K : Type*) : SMul ℂ (WeightSpace K) where
  smul := WeightSpace.smul

theorem WeightSpace.smul_def {K : Type*} (α : ℂ) (z : WeightSpace K) :
    α • z = WeightSpace.smul α z :=
  rfl

@[simp]
theorem WeightSpace.ofRaw_smul {K : Type*} {q : ℕ} (α : ℂ) (z : RawWeight K q) :
    α • WeightSpace.ofRaw z = WeightSpace.ofRaw (RawWeight.smul α z) :=
  rfl

@[simp]
theorem WeightSpace.ord_smul {K : Type*} (α : ℂ) (z : WeightSpace K) :
    (α • z).ord = z.ord := by
  induction z using WeightSpace.ind with
  | ofRaw _ _ => rfl

/-- Hermitian symmetry predicate lifted to the quotient weight space $\mathcal{Z}$. -/
def WeightSpace.IsHermitian {K : Type*} [Neg K] (z : WeightSpace K) : Prop :=
  Quotient.liftOn z (fun w => w.val.IsHermitian) fun w₁ w₂ h => by
    rcases PackedWeight.exists_equiv_of_permRel h with ⟨e, he⟩
    ext
    constructor
    · intro h₁ p k j
      rw [he p (-k) j, he p k j, h₁ p k (e j)]
    · intro h₂ p k j
      have h0 := h₂ p k (e.symm j)
      simpa [he] using h0

@[simp]
theorem WeightSpace.isHermitian_ofRaw {K : Type*} [Neg K] {q : ℕ} (z : RawWeight K q) :
    (WeightSpace.ofRaw z).IsHermitian ↔ z.IsHermitian :=
  Iff.rfl

/-- Zero-DC predicate ($z_{p,0,j} = 0$) lifted to the quotient weight space $\mathcal{Z}$. -/
def WeightSpace.IsZeroDC {K : Type*} [Zero K] (z : WeightSpace K) : Prop :=
  Quotient.liftOn z (fun w => w.val.IsZeroDC) fun w₁ w₂ h => by
    rcases PackedWeight.exists_equiv_of_permRel h with ⟨e, he⟩
    ext
    constructor
    · intro h₁ p j
      rw [he p 0 j, h₁ p (e j)]
    · intro h₂ p j
      have h0 := h₂ p (e.symm j)
      simpa [he] using h0

@[simp]
theorem WeightSpace.isZeroDC_ofRaw {K : Type*} [Zero K] {q : ℕ} (z : RawWeight K q) :
    (WeightSpace.ofRaw z).IsZeroDC ↔ z.IsZeroDC :=
  Iff.rfl

/-! ### Commutative Semiring Structure on `WeightSpace K` -/

/-- The zero weight $\mathbf{0} \in \mathcal{Z}_0 \subset \mathcal{Z}$ with $0$ hidden nodes. -/
def WeightSpace.zero (K : Type*) : WeightSpace K :=
  WeightSpace.ofRaw (RawWeight.zero K)

/-- The identity weight $\mathbf{1} \in \mathcal{Z}_1 \subset \mathcal{Z}$ of order $1$ with all
entries equal to $1$. -/
def WeightSpace.one (K : Type*) : WeightSpace K :=
  WeightSpace.ofRaw (RawWeight.one K)

/-- Addition $\mathbf{z}_1 + \mathbf{z}_2$ in $\mathcal{Z}$ induced by hidden-node
concatenation. -/
def WeightSpace.add {K : Type*} (z₁ z₂ : WeightSpace K) : WeightSpace K :=
  Quotient.liftOn₂ z₁ z₂
    (fun w₁ w₂ => WeightSpace.ofRaw (RawWeight.add w₁.val w₂.val))
    fun w₁ w₂ w₁' w₂' h₁ h₂ => by
      rcases PackedWeight.exists_equiv_of_permRel h₁ with ⟨e₁, he₁⟩
      rcases PackedWeight.exists_equiv_of_permRel h₂ with ⟨e₂, he₂⟩
      let e : Fin (w₁'.ord + w₂'.ord) ≃ Fin (w₁.ord + w₂.ord) :=
        finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
      refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
      cases s with
      | inl j₁ =>
        simp [e, he₁ p k j₁]
      | inr j₂ =>
        simp [e, he₂ p k j₂]

/-- Multiplication $\mathbf{z}_1 * \mathbf{z}_2$ in $\mathcal{Z}$ induced by hidden-node
Khatri-Rao product. -/
def WeightSpace.mul {K : Type*} (z₁ z₂ : WeightSpace K) : WeightSpace K :=
  Quotient.liftOn₂ z₁ z₂
    (fun w₁ w₂ => WeightSpace.ofRaw (RawWeight.mul w₁.val w₂.val))
    fun w₁ w₂ w₁' w₂' h₁ h₂ => by
      rcases PackedWeight.exists_equiv_of_permRel h₁ with ⟨e₁, he₁⟩
      rcases PackedWeight.exists_equiv_of_permRel h₂ with ⟨e₂, he₂⟩
      let e : Fin (w₁'.ord * w₂'.ord) ≃ Fin (w₁.ord * w₂.ord) :=
        finProdFinEquiv.symm.trans ((Equiv.prodCongr e₁ e₂).trans finProdFinEquiv)
      refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
      obtain ⟨s, rfl⟩ := finProdFinEquiv.surjective j
      rcases s with ⟨j₁, j₂⟩
      simp [e, he₁ p k j₁, he₂ p k j₂]

instance instZeroWeightSpace (K : Type*) : Zero (WeightSpace K) := ⟨WeightSpace.zero K⟩
instance instOneWeightSpace (K : Type*) : One (WeightSpace K) := ⟨WeightSpace.one K⟩
instance instAddWeightSpace (K : Type*) : Add (WeightSpace K) := ⟨WeightSpace.add⟩
instance instMulWeightSpace (K : Type*) : Mul (WeightSpace K) := ⟨WeightSpace.mul⟩

@[simp]
theorem WeightSpace.ofRaw_zero (K : Type*) :
    WeightSpace.ofRaw (RawWeight.zero K) = (0 : WeightSpace K) :=
  rfl

@[simp]
theorem WeightSpace.ofRaw_one (K : Type*) :
    WeightSpace.ofRaw (RawWeight.one K) = (1 : WeightSpace K) :=
  rfl

@[simp]
theorem WeightSpace.ofRaw_add {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    WeightSpace.ofRaw (RawWeight.add z₁ z₂) =
      WeightSpace.ofRaw z₁ + WeightSpace.ofRaw z₂ :=
  rfl

@[simp]
theorem WeightSpace.ofRaw_mul {K : Type*} {q₁ q₂ : ℕ}
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    WeightSpace.ofRaw (RawWeight.mul z₁ z₂) =
      WeightSpace.ofRaw z₁ * WeightSpace.ofRaw z₂ :=
  rfl

@[simp]
theorem WeightSpace.ord_zero (K : Type*) : (0 : WeightSpace K).ord = 0 := rfl

@[simp]
theorem WeightSpace.ord_one (K : Type*) : (1 : WeightSpace K).ord = 1 := rfl

@[simp]
theorem WeightSpace.ord_add {K : Type*} (z₁ z₂ : WeightSpace K) :
    (z₁ + z₂).ord = z₁.ord + z₂.ord := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ _ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ _ => rfl

@[simp]
theorem WeightSpace.ord_mul {K : Type*} (z₁ z₂ : WeightSpace K) :
    (z₁ * z₂).ord = z₁.ord * z₂.ord := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ _ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ _ => rfl

private theorem WeightSpace.add_comm_aux {K : Type*} (z₁ z₂ : WeightSpace K) :
    z₁ + z₂ = z₂ + z₁ := by
  induction z₁ using WeightSpace.ind with
  | ofRaw q₁ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw q₂ z₂ =>
      let e : Fin (q₂ + q₁) ≃ Fin (q₁ + q₂) :=
        finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q₂) (Fin q₁)).trans finSumFinEquiv)
      refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
      cases s <;> simp [e]

private theorem WeightSpace.add_assoc_aux {K : Type*} (z₁ z₂ z₃ : WeightSpace K) :
    z₁ + z₂ + z₃ = z₁ + (z₂ + z₃) := by
  induction z₁ using WeightSpace.ind with
  | ofRaw q₁ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw q₂ z₂ =>
      induction z₃ using WeightSpace.ind with
      | ofRaw q₃ z₃ =>
        let eL : (Fin q₁ ⊕ Fin q₂) ⊕ Fin q₃ ≃ Fin (q₁ + q₂ + q₃) :=
          (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin q₃))).trans finSumFinEquiv
        let eR : Fin q₁ ⊕ (Fin q₂ ⊕ Fin q₃) ≃ Fin (q₁ + (q₂ + q₃)) :=
          (Equiv.sumCongr (Equiv.refl (Fin q₁)) finSumFinEquiv).trans finSumFinEquiv
        let e : Fin (q₁ + (q₂ + q₃)) ≃ Fin (q₁ + q₂ + q₃) :=
          eR.symm.trans ((Equiv.sumAssoc (Fin q₁) (Fin q₂) (Fin q₃)).symm.trans eL)
        refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
        obtain ⟨s, rfl⟩ := eR.surjective j
        rcases s with j₁ | (j₂ | j₃) <;> simp [e, eL, eR]

private theorem WeightSpace.zero_add_aux {K : Type*} (z : WeightSpace K) :
    0 + z = z := by
  induction z using WeightSpace.ind with
  | ofRaw q z =>
    let e : Fin q ≃ Fin (0 + q) :=
      (Equiv.emptySum (Fin 0) (Fin q)).symm.trans finSumFinEquiv
    refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
    change z p k j = RawWeight.add (RawWeight.zero K) z p k (finSumFinEquiv (Sum.inr j))
    rw [RawWeight.add_finSumFinEquiv]
    rfl

private theorem WeightSpace.add_zero_aux {K : Type*} (z : WeightSpace K) :
    z + 0 = z := by
  rw [WeightSpace.add_comm_aux, WeightSpace.zero_add_aux]

private theorem WeightSpace.mul_comm_aux {K : Type*} (z₁ z₂ : WeightSpace K) :
    z₁ * z₂ = z₂ * z₁ := by
  induction z₁ using WeightSpace.ind with
  | ofRaw q₁ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw q₂ z₂ =>
      let e : Fin (q₂ * q₁) ≃ Fin (q₁ * q₂) :=
        finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin q₂) (Fin q₁)).trans finProdFinEquiv)
      refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
      obtain ⟨s, rfl⟩ := finProdFinEquiv.surjective j
      rcases s with ⟨j₂, j₁⟩
      simp [e, mul_comm]

private theorem WeightSpace.mul_assoc_aux {K : Type*} (z₁ z₂ z₃ : WeightSpace K) :
    z₁ * z₂ * z₃ = z₁ * (z₂ * z₃) := by
  induction z₁ using WeightSpace.ind with
  | ofRaw q₁ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw q₂ z₂ =>
      induction z₃ using WeightSpace.ind with
      | ofRaw q₃ z₃ =>
        let eL : (Fin q₁ × Fin q₂) × Fin q₃ ≃ Fin (q₁ * q₂ * q₃) :=
          (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin q₃))).trans finProdFinEquiv
        let eR : Fin q₁ × (Fin q₂ × Fin q₃) ≃ Fin (q₁ * (q₂ * q₃)) :=
          (Equiv.prodCongr (Equiv.refl (Fin q₁)) finProdFinEquiv).trans finProdFinEquiv
        let e : Fin (q₁ * (q₂ * q₃)) ≃ Fin (q₁ * q₂ * q₃) :=
          eR.symm.trans ((Equiv.prodAssoc (Fin q₁) (Fin q₂) (Fin q₃)).symm.trans eL)
        refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
        obtain ⟨s, rfl⟩ := eR.surjective j
        rcases s with ⟨j₁, j₂, j₃⟩
        simp [e, eL, eR, mul_assoc]

private theorem WeightSpace.one_mul_aux {K : Type*} (z : WeightSpace K) :
    1 * z = z := by
  induction z using WeightSpace.ind with
  | ofRaw q z =>
    let e : Fin q ≃ Fin (1 * q) :=
      (Equiv.uniqueProd (Fin q) (Fin 1)).symm.trans finProdFinEquiv
    refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
    simp [e]

private theorem WeightSpace.mul_one_aux {K : Type*} (z : WeightSpace K) :
    z * 1 = z := by
  rw [WeightSpace.mul_comm_aux, WeightSpace.one_mul_aux]

private theorem WeightSpace.zero_mul_aux {K : Type*} (z : WeightSpace K) :
    0 * z = 0 := by
  induction z using WeightSpace.ind with
  | ofRaw _ _ =>
    exact WeightSpace.ofRaw_eq_of_ord_zero _ _ (Nat.zero_mul _) rfl

private theorem WeightSpace.mul_zero_aux {K : Type*} (z : WeightSpace K) :
    z * 0 = 0 := by
  rw [WeightSpace.mul_comm_aux, WeightSpace.zero_mul_aux]

private theorem WeightSpace.left_distrib_aux {K : Type*} (z₁ z₂ z₃ : WeightSpace K) :
    z₁ * (z₂ + z₃) = z₁ * z₂ + z₁ * z₃ := by
  induction z₁ using WeightSpace.ind with
  | ofRaw q₁ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw q₂ z₂ =>
      induction z₃ using WeightSpace.ind with
      | ofRaw q₃ z₃ =>
        let eL : Fin q₁ × (Fin q₂ ⊕ Fin q₃) ≃ Fin (q₁ * (q₂ + q₃)) :=
          (Equiv.prodCongr (Equiv.refl (Fin q₁)) finSumFinEquiv).trans finProdFinEquiv
        let eR : (Fin q₁ × Fin q₂) ⊕ (Fin q₁ × Fin q₃) ≃ Fin (q₁ * q₂ + q₁ * q₃) :=
          (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
        let e : Fin (q₁ * q₂ + q₁ * q₃) ≃ Fin (q₁ * (q₂ + q₃)) :=
          eR.symm.trans ((Equiv.prodSumDistrib (Fin q₁) (Fin q₂) (Fin q₃)).symm.trans eL)
        refine WeightSpace.ofRaw_eq_of_equiv _ _ e fun p k j => ?_
        obtain ⟨s, rfl⟩ := eR.surjective j
        rcases s with ⟨j₁, j₂⟩ | ⟨j₁, j₃⟩ <;> simp [e, eL, eR]

private theorem WeightSpace.right_distrib_aux {K : Type*} (z₁ z₂ z₃ : WeightSpace K) :
    (z₁ + z₂) * z₃ = z₁ * z₃ + z₂ * z₃ := by
  rw [WeightSpace.mul_comm_aux, WeightSpace.left_distrib_aux,
    WeightSpace.mul_comm_aux z₁ z₃, WeightSpace.mul_comm_aux z₂ z₃]

/-- The quotient weight space $\langle \mathcal{Z}, +, * \rangle$ forms a commutative semiring. -/
noncomputable instance instCommSemiringWeightSpace (K : Type*) :
    CommSemiring (WeightSpace K) where
  add := (· + ·)
  add_assoc := by exact WeightSpace.add_assoc_aux
  zero := 0
  zero_add := by exact WeightSpace.zero_add_aux
  add_zero := by exact WeightSpace.add_zero_aux
  nsmul := nsmulRec
  add_comm := by exact WeightSpace.add_comm_aux
  mul := (· * ·)
  left_distrib := by exact WeightSpace.left_distrib_aux
  right_distrib := by exact WeightSpace.right_distrib_aux
  zero_mul := by exact WeightSpace.zero_mul_aux
  mul_zero := by exact WeightSpace.mul_zero_aux
  mul_assoc := by exact WeightSpace.mul_assoc_aux
  one := 1
  one_mul := by exact WeightSpace.one_mul_aux
  mul_one := by exact WeightSpace.mul_one_aux
  npow := npowRec
  mul_comm := by exact WeightSpace.mul_comm_aux

/-- Explicit statement of the commutative and distributive semiring laws on $\mathcal{Z}$. -/
theorem weightSpace_commSemiring (K : Type*) :
    ∀ z₁ z₂ z₃ : WeightSpace K,
      z₁ + z₂ = z₂ + z₁ ∧ z₁ * z₂ = z₂ * z₁ ∧ (z₁ + z₂) * z₃ = z₁ * z₃ + z₂ * z₃ :=
  fun z₁ z₂ z₃ => ⟨add_comm z₁ z₂, mul_comm z₁ z₂, add_mul z₁ z₂ z₃⟩

@[simp]
theorem WeightSpace.isHermitian_zero (K : Type*) [Neg K] :
    (0 : WeightSpace K).IsHermitian :=
  RawWeight.isHermitian_zero K

@[simp]
theorem WeightSpace.isHermitian_one (K : Type*) [Neg K] :
    (1 : WeightSpace K).IsHermitian :=
  RawWeight.isHermitian_one K

theorem WeightSpace.IsHermitian.smul_of_star_eq {K : Type*} [Neg K]
    {α : ℂ} (hα : star α = α) {z : WeightSpace K} (hz : z.IsHermitian) :
    (α • z).IsHermitian := by
  induction z using WeightSpace.ind with
  | ofRaw _ _ => exact RawWeight.IsHermitian.smul_of_star_eq hα hz

theorem WeightSpace.IsHermitian.add {K : Type*} [Neg K] {z₁ z₂ : WeightSpace K}
    (h₁ : z₁.IsHermitian) (h₂ : z₂.IsHermitian) :
    (z₁ + z₂).IsHermitian := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.IsHermitian.add h₁ h₂

theorem WeightSpace.IsHermitian.mul {K : Type*} [Neg K] {z₁ z₂ : WeightSpace K}
    (h₁ : z₁.IsHermitian) (h₂ : z₂.IsHermitian) :
    (z₁ * z₂).IsHermitian := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.IsHermitian.mul h₁ h₂

theorem WeightSpace.IsHermitian.pow {K : Type*} [Neg K] {z : WeightSpace K}
    (hz : z.IsHermitian) (n : ℕ) : (z ^ n).IsHermitian := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hz

theorem WeightSpace.IsHermitian.sum {K ι : Type*} [Neg K] (s : Finset ι)
    (f : ι → WeightSpace K) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

@[simp]
theorem WeightSpace.isZeroDC_zero (K : Type*) [Zero K] :
    (0 : WeightSpace K).IsZeroDC :=
  RawWeight.isZeroDC_zero K

theorem WeightSpace.IsZeroDC.smul {K : Type*} [Zero K] (α : ℂ) {z : WeightSpace K}
    (hz : z.IsZeroDC) : (α • z).IsZeroDC := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    exact RawWeight.IsZeroDC.smul α hz

theorem WeightSpace.IsZeroDC.add {K : Type*} [Zero K] {z₁ z₂ : WeightSpace K}
    (h₁ : z₁.IsZeroDC) (h₂ : z₂.IsZeroDC) :
    (z₁ + z₂).IsZeroDC := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.IsZeroDC.add h₁ h₂

theorem WeightSpace.IsZeroDC.mul_left {K : Type*} [Zero K] {z₁ : WeightSpace K}
    (z₂ : WeightSpace K) (h₁ : z₁.IsZeroDC) :
    (z₁ * z₂).IsZeroDC := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ _ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.IsZeroDC.mul_left z₂ h₁

theorem WeightSpace.IsZeroDC.mul_right {K : Type*} [Zero K] (z₁ : WeightSpace K)
    {z₂ : WeightSpace K} (h₂ : z₂.IsZeroDC) :
    (z₁ * z₂).IsZeroDC := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ _ =>
      exact RawWeight.IsZeroDC.mul_right z₁ h₂

theorem WeightSpace.IsZeroDC.mul {K : Type*} [Zero K] {z₁ z₂ : WeightSpace K}
    (h₁ : z₁.IsZeroDC) (_h₂ : z₂.IsZeroDC) :
    (z₁ * z₂).IsZeroDC :=
  h₁.mul_left z₂

theorem WeightSpace.IsZeroDC.sum {K ι : Type*} [Zero K] (s : Finset ι)
    (f : ι → WeightSpace K) (hf : ∀ i ∈ s, (f i).IsZeroDC) :
    (∑ i ∈ s, f i).IsZeroDC := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Sum Potentials and Ring Homomorphisms -/

/-- A sum potential index specification $\mathrm{idx}(r)$, represented as a list of
$(\text{parameter bank}, \text{frequency})$ pairs $(p, k)$. -/
abbrev SumPotentialIdx (K : Type*) : Type _ :=
  List (ParamIndex × K)

/-- Evaluation of a sum potential $r(\mathbf{z}) = \sum_j \prod_{(p, k) \in \mathrm{idx}(r)}
z_{pkj}$ on a raw weight tensor $\mathbf{z} \in \mathcal{Z}_q$. -/
def RawWeight.evalSP {K : Type*} {q : ℕ} (idx : SumPotentialIdx K) (z : RawWeight K q) : ℂ :=
  ∑ j : Fin q, (idx.map fun pk => z pk.1 pk.2 j).prod

@[simp]
theorem RawWeight.evalSP_zero {K : Type*} (idx : SumPotentialIdx K) :
    RawWeight.evalSP idx (RawWeight.zero K) = 0 := by
  simp [RawWeight.evalSP]

@[simp]
theorem RawWeight.evalSP_one {K : Type*} (idx : SumPotentialIdx K) :
    RawWeight.evalSP idx (RawWeight.one K) = 1 := by
  simp [RawWeight.evalSP, RawWeight.one]

private theorem list_prod_map_mul {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x * g x).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ring

private theorem list_prod_map_const_mul {α : Type*} (l : List α) (c : ℂ) (f : α → ℂ) :
    (l.map fun x => c * f x).prod = c ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ring

theorem RawWeight.evalSP_smul {K : Type*} {q : ℕ} (idx : SumPotentialIdx K)
    (α : ℂ) (z : RawWeight K q) :
    RawWeight.evalSP idx (RawWeight.smul α z) = α ^ idx.length * RawWeight.evalSP idx z := by
  unfold RawWeight.evalSP RawWeight.smul
  simp_rw [list_prod_map_const_mul, ← Finset.mul_sum]

theorem RawWeight.evalSP_add {K : Type*} {q₁ q₂ : ℕ} (idx : SumPotentialIdx K)
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    RawWeight.evalSP idx (RawWeight.add z₁ z₂) =
      RawWeight.evalSP idx z₁ + RawWeight.evalSP idx z₂ := by
  unfold RawWeight.evalSP
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    simp [RawWeight.add]

theorem RawWeight.evalSP_mul {K : Type*} {q₁ q₂ : ℕ} (idx : SumPotentialIdx K)
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) :
    RawWeight.evalSP idx (RawWeight.mul z₁ z₂) =
      RawWeight.evalSP idx z₁ * RawWeight.evalSP idx z₂ := by
  unfold RawWeight.evalSP
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [RawWeight.mul_finProdFinEquiv, list_prod_map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.mul_sum]

theorem RawWeight.evalSP_congr_equiv {K : Type*} {q₁ q₂ : ℕ} (idx : SumPotentialIdx K)
    (z₁ : RawWeight K q₁) (z₂ : RawWeight K q₂) (e : Fin q₂ ≃ Fin q₁)
    (h : ∀ p k j, z₂ p k j = z₁ p k (e j)) :
    RawWeight.evalSP idx z₁ = RawWeight.evalSP idx z₂ := by
  unfold RawWeight.evalSP
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine List.map_congr_left fun pk _ => ?_
  exact (h pk.1 pk.2 j).symm

/-- Evaluation of a sum potential $r(\mathbf{z})$ lifted to the quotient weight space
$\mathcal{Z}$. -/
def WeightSpace.evalSP {K : Type*} (idx : SumPotentialIdx K) (z : WeightSpace K) : ℂ :=
  Quotient.liftOn z (fun w => RawWeight.evalSP idx w.val) fun w₁ w₂ h => by
    rcases PackedWeight.exists_equiv_of_permRel h with ⟨e, he⟩
    exact RawWeight.evalSP_congr_equiv idx w₁.val w₂.val e he

@[simp]
theorem WeightSpace.evalSP_ofRaw {K : Type*} {q : ℕ} (idx : SumPotentialIdx K)
    (z : RawWeight K q) :
    WeightSpace.evalSP idx (WeightSpace.ofRaw z) = RawWeight.evalSP idx z :=
  rfl

@[simp]
theorem WeightSpace.evalSP_zero {K : Type*} (idx : SumPotentialIdx K) :
    WeightSpace.evalSP idx (0 : WeightSpace K) = 0 :=
  RawWeight.evalSP_zero idx

@[simp]
theorem WeightSpace.evalSP_one {K : Type*} (idx : SumPotentialIdx K) :
    WeightSpace.evalSP idx (1 : WeightSpace K) = 1 :=
  RawWeight.evalSP_one idx

@[simp]
theorem WeightSpace.evalSP_add {K : Type*} (idx : SumPotentialIdx K)
    (z₁ z₂ : WeightSpace K) :
    WeightSpace.evalSP idx (z₁ + z₂) =
      WeightSpace.evalSP idx z₁ + WeightSpace.evalSP idx z₂ := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.evalSP_add idx z₁ z₂

@[simp]
theorem WeightSpace.evalSP_mul {K : Type*} (idx : SumPotentialIdx K)
    (z₁ z₂ : WeightSpace K) :
    WeightSpace.evalSP idx (z₁ * z₂) =
      WeightSpace.evalSP idx z₁ * WeightSpace.evalSP idx z₂ := by
  induction z₁ using WeightSpace.ind with
  | ofRaw _ z₁ =>
    induction z₂ using WeightSpace.ind with
    | ofRaw _ z₂ =>
      exact RawWeight.evalSP_mul idx z₁ z₂

@[simp]
theorem WeightSpace.evalSP_smul {K : Type*} (idx : SumPotentialIdx K)
    (α : ℂ) (z : WeightSpace K) :
    WeightSpace.evalSP idx (α • z) = α ^ idx.length * WeightSpace.evalSP idx z := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    exact RawWeight.evalSP_smul idx α z

/-- Every sum potential $r : \mathcal{Z} \to \mathbb{C}$ is a semiring homomorphism
(`WeightSpace K →+* ℂ`). -/
def sumPotentialHom {K : Type*} (idx : SumPotentialIdx K) : WeightSpace K →+* ℂ where
  toFun := WeightSpace.evalSP idx
  map_one' := WeightSpace.evalSP_one idx
  map_mul' := WeightSpace.evalSP_mul idx
  map_zero' := WeightSpace.evalSP_zero idx
  map_add' := WeightSpace.evalSP_add idx

@[simp]
theorem sumPotentialHom_apply {K : Type*} (idx : SumPotentialIdx K) (z : WeightSpace K) :
    sumPotentialHom idx z = WeightSpace.evalSP idx z :=
  rfl

theorem sumPotentialHom_smul {K : Type*} (idx : SumPotentialIdx K)
    (α : ℂ) (z : WeightSpace K) :
    sumPotentialHom idx (α • z) = α ^ idx.length * sumPotentialHom idx z :=
  WeightSpace.evalSP_smul idx α z

/-- The hidden-node order function $\mathrm{ord} : \mathcal{Z} \to \mathbb{N}$ is a semiring
homomorphism (`WeightSpace K →+* ℕ`). -/
def ordHom (K : Type*) : WeightSpace K →+* ℕ where
  toFun := WeightSpace.ord
  map_one' := WeightSpace.ord_one K
  map_mul' := WeightSpace.ord_mul
  map_zero' := WeightSpace.ord_zero K
  map_add' := WeightSpace.ord_add

@[simp]
theorem ordHom_apply {K : Type*} (z : WeightSpace K) :
    ordHom K z = z.ord :=
  rfl

/-! ### Specific Cubic Sum Potentials $r_{k_1 k_2 k}$ and $r_{p k_1 k_2 k}$ -/

/-- Index list $[ (a, k_1), (b, k_2), (c, k) ]$ for the cross-bank cubic sum potential
$r_{k_1 k_2 k}(\mathbf{z}) = \sum_j z_{a k_1 j} z_{b k_2 j} z_{c k j}$. -/
def spCrossIdx {K : Type*} (k₁ k₂ k : K) : SumPotentialIdx K :=
  [(.a, k₁), (.b, k₂), (.c, k)]

/-- Index list $[ (p, k_1), (p, k_2), (c, k) ]$ for the same-bank cubic sum potential
$r_{p k_1 k_2 k}(\mathbf{z}) = \sum_j z_{p k_1 j} z_{p k_2 j} z_{c k j}$. -/
def spSelfIdx {K : Type*} (p : ParamIndex) (k₁ k₂ k : K) : SumPotentialIdx K :=
  [(p, k₁), (p, k₂), (.c, k)]

@[simp]
theorem spCrossIdx_length {K : Type*} (k₁ k₂ k : K) :
    (spCrossIdx k₁ k₂ k).length = 3 :=
  rfl

@[simp]
theorem spSelfIdx_length {K : Type*} (p : ParamIndex) (k₁ k₂ k : K) :
    (spSelfIdx p k₁ k₂ k).length = 3 :=
  rfl

/-- The cross-bank cubic sum potential $r_{k_1 k_2 k} : \mathcal{Z} \to \mathbb{C}$ as a semiring
homomorphism. -/
def spCross {K : Type*} (k₁ k₂ k : K) : WeightSpace K →+* ℂ :=
  sumPotentialHom (spCrossIdx k₁ k₂ k)

/-- The same-bank cubic sum potential $r_{p k_1 k_2 k} : \mathcal{Z} \to \mathbb{C}$ as a semiring
homomorphism. -/
def spSelf {K : Type*} (p : ParamIndex) (k₁ k₂ k : K) : WeightSpace K →+* ℂ :=
  sumPotentialHom (spSelfIdx p k₁ k₂ k)

@[simp]
theorem spCross_ofRaw {K : Type*} {q : ℕ} (k₁ k₂ k : K) (z : RawWeight K q) :
    spCross k₁ k₂ k (WeightSpace.ofRaw z) =
      ∑ j : Fin q, z .a k₁ j * z .b k₂ j * z .c k j := by
  change (∑ j : Fin q, z .a k₁ j * (z .b k₂ j * (z .c k j * 1))) = _
  simp [mul_assoc]

theorem spCross_ofRaw_eq {K : Type*} {q : ℕ} (k₁ k₂ k : K) (z : RawWeight K q) :
    spCross k₁ k₂ k (WeightSpace.ofRaw z) =
      ∑ j : Fin q, z .a k₁ j * z .b k₂ j * z .c k j :=
  spCross_ofRaw k₁ k₂ k z

@[simp]
theorem spSelf_ofRaw {K : Type*} {q : ℕ} (p : ParamIndex) (k₁ k₂ k : K) (z : RawWeight K q) :
    spSelf p k₁ k₂ k (WeightSpace.ofRaw z) =
      ∑ j : Fin q, z p k₁ j * z p k₂ j * z .c k j := by
  change (∑ j : Fin q, z p k₁ j * (z p k₂ j * (z .c k j * 1))) = _
  simp [mul_assoc]

theorem spSelf_ofRaw_eq {K : Type*} {q : ℕ} (p : ParamIndex) (k₁ k₂ k : K) (z : RawWeight K q) :
    spSelf p k₁ k₂ k (WeightSpace.ofRaw z) =
      ∑ j : Fin q, z p k₁ j * z p k₂ j * z .c k j :=
  spSelf_ofRaw p k₁ k₂ k z

@[simp]
theorem spCross_smul {K : Type*} (k₁ k₂ k : K) (α : ℂ) (z : WeightSpace K) :
    spCross k₁ k₂ k (α • z) = α ^ 3 * spCross k₁ k₂ k z :=
  sumPotentialHom_smul (spCrossIdx k₁ k₂ k) α z

@[simp]
theorem spSelf_smul {K : Type*} (p : ParamIndex) (k₁ k₂ k : K) (α : ℂ) (z : WeightSpace K) :
    spSelf p k₁ k₂ k (α • z) = α ^ 3 * spSelf p k₁ k₂ k z :=
  sumPotentialHom_smul (spSelfIdx p k₁ k₂ k) α z

/-- Under Hermitian symmetry $z_{p,-k,j} = \overline{z_{pkj}}$, the cross sum potential satisfies
$r_{-k_1, -k_2, -k}(\mathbf{z}) = \overline{r_{k_1 k_2 k}(\mathbf{z})}$. -/
theorem spCross_neg_of_isHermitian {K : Type*} [Neg K] (k₁ k₂ k : K)
    {z : WeightSpace K} (hz : z.IsHermitian) :
    spCross (-k₁) (-k₂) (-k) z = star (spCross k₁ k₂ k z) := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    have hz' : z.IsHermitian := hz
    rw [spCross_ofRaw_eq, spCross_ofRaw_eq, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz' .a k₁ j, hz' .b k₂ j, hz' .c k j, star_mul, star_mul]
    ring

/-! ### Algebra of $0/1$-Sets and Composition of Partial Solutions -/

/-- A weight $\mathbf{z} \in \mathcal{Z}$ has $0$-set $R_0$ if $r(\mathbf{z}) = 0$ for all
$r \in R_0$. -/
def HasZeroSet {K : Type*} (z : WeightSpace K) (R₀ : Set (WeightSpace K →+* ℂ)) : Prop :=
  ∀ r ∈ R₀, r z = 0

/-- A weight $\mathbf{z} \in \mathcal{Z}$ has $1$-set $R_1$ if $r(\mathbf{z}) = 1$ for all
$r \in R_1$. -/
def HasOneSet {K : Type*} (z : WeightSpace K) (R₁ : Set (WeightSpace K →+* ℂ)) : Prop :=
  ∀ r ∈ R₁, r z = 1

/-- A weight $\mathbf{z} \in \mathcal{Z}$ has $0/1$-sets $(R_0, R_1)$ if it has $0$-set $R_0$ and
$1$-set $R_1$. -/
def HasZeroOneSets {K : Type*} (z : WeightSpace K)
    (R₀ R₁ : Set (WeightSpace K →+* ℂ)) : Prop :=
  HasZeroSet z R₀ ∧ HasOneSet z R₁

@[simp]
theorem hasZeroSet_iff {K : Type*} (z : WeightSpace K) (R₀ : Set (WeightSpace K →+* ℂ)) :
    HasZeroSet z R₀ ↔ ∀ r ∈ R₀, r z = 0 :=
  Iff.rfl

@[simp]
theorem hasOneSet_iff {K : Type*} (z : WeightSpace K) (R₁ : Set (WeightSpace K →+* ℂ)) :
    HasOneSet z R₁ ↔ ∀ r ∈ R₁, r z = 1 :=
  Iff.rfl

@[simp]
theorem hasZeroOneSets_iff {K : Type*} (z : WeightSpace K)
    (R₀ R₁ : Set (WeightSpace K →+* ℂ)) :
    HasZeroOneSets z R₀ R₁ ↔ (∀ r ∈ R₀, r z = 0) ∧ (∀ r ∈ R₁, r z = 1) :=
  Iff.rfl

theorem HasZeroSet.mono {K : Type*} {z : WeightSpace K}
    {R₀ R₀' : Set (WeightSpace K →+* ℂ)} (hsub : R₀' ⊆ R₀) (hz : HasZeroSet z R₀) :
    HasZeroSet z R₀' :=
  fun r hr => hz r (hsub hr)

theorem HasOneSet.mono {K : Type*} {z : WeightSpace K}
    {R₁ R₁' : Set (WeightSpace K →+* ℂ)} (hsub : R₁' ⊆ R₁) (hz : HasOneSet z R₁) :
    HasOneSet z R₁' :=
  fun r hr => hz r (hsub hr)

theorem HasZeroOneSets.mono {K : Type*} {z : WeightSpace K}
    {R₀ R₀' R₁ R₁' : Set (WeightSpace K →+* ℂ)}
    (h₀ : R₀' ⊆ R₀) (h₁ : R₁' ⊆ R₁) (hz : HasZeroOneSets z R₀ R₁) :
    HasZeroOneSets z R₀' R₁' :=
  ⟨hz.1.mono h₀, hz.2.mono h₁⟩

/-- Multiplying two partial solutions with $0/1$-sets $(R_1^-, R_1^+)$ and $(R_2^-, R_2^+)$ yields
a weight with $0/1$-sets $(R_1^- \cup R_2^-, R_1^+ \cap R_2^+)$. -/
theorem hasZeroOneSets_mul {K : Type*} {z₁ z₂ : WeightSpace K}
    {R₁m R₁p R₂m R₂p : Set (WeightSpace K →+* ℂ)}
    (h₁ : HasZeroOneSets z₁ R₁m R₁p) (h₂ : HasZeroOneSets z₂ R₂m R₂p) :
    HasZeroOneSets (z₁ * z₂) (R₁m ∪ R₂m) (R₁p ∩ R₂p) := by
  constructor
  · intro r hr
    rw [map_mul]
    rcases hr with hr₁ | hr₂
    · rw [h₁.1 r hr₁, zero_mul]
    · rw [h₂.1 r hr₂, mul_zero]
  · intro r hr
    rw [map_mul, h₁.2 r hr.1, h₂.2 r hr.2, mul_one]

/-- Adding two partial solutions with $0/1$-sets $(R_1^-, R_1^+)$ and $(R_2^-, R_2^+)$ yields a
weight with $0/1$-sets $(R_1^- \cap R_2^-, (R_1^+ \cap R_2^-) \cup (R_1^- \cap R_2^+))$. -/
theorem hasZeroOneSets_add {K : Type*} {z₁ z₂ : WeightSpace K}
    {R₁m R₁p R₂m R₂p : Set (WeightSpace K →+* ℂ)}
    (h₁ : HasZeroOneSets z₁ R₁m R₁p) (h₂ : HasZeroOneSets z₂ R₂m R₂p) :
    HasZeroOneSets (z₁ + z₂) (R₁m ∩ R₂m) ((R₁p ∩ R₂m) ∪ (R₁m ∩ R₂p)) := by
  constructor
  · intro r hr
    rw [map_add, h₁.1 r hr.1, h₂.1 r hr.2, add_zero]
  · intro r hr
    rw [map_add]
    rcases hr with ⟨hr₁p, hr₂m⟩ | ⟨hr₁m, hr₂p⟩
    · rw [h₁.2 r hr₁p, h₂.1 r hr₂m, add_zero]
    · rw [h₁.1 r hr₁m, h₂.2 r hr₂p, zero_add]

/-! ### Potential Collections $R_{\mathrm{g}}, R_{\mathrm{c}}, R_{\mathrm{n}}, R_*$ and Loss -/

/-- The diagonal signal sum potential collection
$R_{\mathrm{g}} = \{ r_{kkk} \mid k \neq 0 \}$. -/
def setRg (K : Type*) [Zero K] : Set (WeightSpace K →+* ℂ) :=
  {r | ∃ k : K, k ≠ 0 ∧ r = spCross k k k}

/-- The off-diagonal cross-bank sum potential collection
$R_{\mathrm{c}} = \{ r_{k_1 k_2 k} \mid \neg (k_1 = k_2 \wedge k_2 = k) \}$. -/
def setRc (K : Type*) : Set (WeightSpace K →+* ℂ) :=
  {r | ∃ k₁ k₂ k : K, ¬(k₁ = k₂ ∧ k₂ = k) ∧ r = spCross k₁ k₂ k}

/-- The zero-sum same-bank sum potential collection
$R_{\mathrm{n}} = \{ r_{p, k', -k', k} \mid p \in \{a, b\},\, k', k \in K \}$. -/
def setRn (K : Type*) [Neg K] : Set (WeightSpace K →+* ℂ) :=
  {r | ∃ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
    ∃ k' k : K, r = spSelf p k' (-k') k}

/-- The nonzero-sum same-bank sum potential collection
$R_* = \{ r_{p, k', m - k', k} \mid p \in \{a, b\},\, m \neq 0,\, k', k \in K \}$. -/
def setRstar (K : Type*) [AddCommGroup K] : Set (WeightSpace K →+* ℂ) :=
  {r | ∃ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
    ∃ m k' k : K, m ≠ 0 ∧ r = spSelf p k' (m - k') k}

/-- Per-frequency spectral loss component
$$\ell_k(\mathbf{z}) = -2 r_{kkk} + \sum_{k_1, k_2} |r_{k_1 k_2 k}|^2
  + \frac{1}{4}\Big|\sum_{p \in \{a, b\}} \sum_{k'} r_{p, k', -k', k}\Big|^2
  + \frac{1}{4}\sum_{m \neq 0}\sum_{p \in \{a, b\}}\Big|\sum_{k'} r_{p, k', m - k', k}\Big|^2$$
evaluated in $\mathbb{C}$. -/
noncomputable def spectralLossAt {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) (k : K) : ℂ :=
  -2 * spCross k k k z +
    (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) +
    (1 / 4 : ℂ) *
      (‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ : ℂ) ^ 2 +
    (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
      ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
        (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2)
theorem spectralLossAt_def {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) (k : K) : spectralLossAt z k =
    -2 * spCross k k k z + (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) +
      (1 / 4 : ℂ) * (‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ : ℂ) ^ 2 +
      (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
        ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
          (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2) := rfl

/-- Analytic $L_2$ loss $\ell(\mathbf{z}) = d^{-1} \sum_{k \neq 0} \ell_k(\mathbf{z}) + (d - 1)/d$
of the two-layer quadratic network in $\mathbb{C}$, where $d = |K|$. -/
noncomputable def spectralLoss {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) : ℂ :=
  ((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k) +
    ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)
theorem spectralLoss_def {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) : spectralLoss z = ((Fintype.card K : ℂ)⁻¹) *
      (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k) +
      ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) := rfl

/-- Real-valued spectral $L_2$ loss $\mathrm{Re} \ell(\mathbf{z})$. -/
noncomputable def spectralLossReal {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) : ℝ :=
  (spectralLoss z).re
theorem spectralLossReal_def {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) : spectralLossReal z = (spectralLoss z).re := rfl

/-! ### Sufficient Condition for Global Solutions and Unit Composition -/

/-- A weight $\mathbf{z} \in \mathcal{Z}$ satisfies the sufficient algebraic condition for being a
global minimizer of the spectral loss if it has $0$-set
$R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and $1$-set $R_{\mathrm{g}}$. -/
def SatisfiesSufficientGlobalCond {K : Type*} [AddCommGroup K] (z : WeightSpace K) : Prop :=
  HasZeroOneSets z (setRc K ∪ setRn K ∪ setRstar K) (setRg K)

/-- Explicit elementwise characterization of `SatisfiesSufficientGlobalCond z`. -/
theorem satisfiesSufficientGlobalCond_iff {K : Type*} [AddCommGroup K] (z : WeightSpace K) :
    SatisfiesSufficientGlobalCond z ↔
      (∀ k : K, k ≠ 0 → spCross k k k z = 1) ∧
      (∀ k₁ k₂ k : K, ¬(k₁ = k₂ ∧ k₂ = k) → spCross k₁ k₂ k z = 0) ∧
      (∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
        ∀ k' k : K, spSelf p k' (-k') k z = 0) ∧
      (∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
        ∀ m k' k : K, m ≠ 0 → spSelf p k' (m - k') k z = 0) := by
  unfold SatisfiesSufficientGlobalCond HasZeroOneSets HasZeroSet HasOneSet
    setRg setRc setRn setRstar
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      exact h1 (spCross k k k) ⟨k, hk, rfl⟩
    · intro k₁ k₂ k hne
      exact h0 (spCross k₁ k₂ k) (Or.inl (Or.inl ⟨k₁, k₂, k, hne, rfl⟩))
    · intro p hp k' k
      exact h0 (spSelf p k' (-k') k) (Or.inl (Or.inr ⟨p, hp, k', k, rfl⟩))
    · intro p hp m k' k hm
      exact h0 (spSelf p k' (m - k') k) (Or.inr ⟨p, hp, m, k', k, hm, rfl⟩)
  · rintro ⟨hg, hc, hn, hstar⟩
    constructor
    · rintro r ((⟨k₁, k₂, k, hne, rfl⟩ | ⟨p, hp, k', k, rfl⟩) | ⟨p, hp, m, k', k, hm, rfl⟩)
      · exact hc k₁ k₂ k hne
      · exact hn p hp k' k
      · exact hstar p hp m k' k hm
    · rintro r ⟨k, hk, rfl⟩
      exact hg k hk

/-- Under the sufficient global condition, every nonzero frequency $k \neq 0$ achieves
$\ell_k(\mathbf{z}) = -1$. -/
theorem spectralLossAt_eq_neg_one_of_sufficient {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : SatisfiesSufficientGlobalCond z)
    {k : K} (hk : k ≠ 0) :
    spectralLossAt z k = -1 := by
  rcases (satisfiesSufficientGlobalCond_iff z).mp hz with ⟨hg, hc, hn, hstar⟩
  unfold spectralLossAt
  have hdiag : spCross k k k z = 1 := hg k hk
  have hsum_cross :
      (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k z‖ : ℂ) ^ 2) = 1 := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [hdiag]
      · intro k₂ _ hk₂
        have h0 : spCross k k₂ k z = 0 := hc k k₂ k fun h => hk₂ h.2
        simp [h0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k))
    · intro k₁ _ hk₁
      refine Finset.sum_eq_zero fun k₂ _ => ?_
      have h0 : spCross k₁ k₂ k z = 0 := hc k₁ k₂ k fun h => hk₁ (h.1.trans h.2)
      simp [h0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k))
  have ha_n : ∀ k' : K, spSelf .a k' (-k') k z = 0 :=
    fun k' => hn .a (by simp) k' k
  have hb_n : ∀ k' : K, spSelf .b k' (-k') k z = 0 :=
    fun k' => hn .b (by simp) k' k
  have hsum_star :
      ∑ m ∈ Finset.univ.erase (0 : K),
        ((‖∑ k' : K, spSelf .a k' (m - k') k z‖ : ℂ) ^ 2 +
          (‖∑ k' : K, spSelf .b k' (m - k') k z‖ : ℂ) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have ha_m : ∀ k' : K, spSelf .a k' (m - k') k z = 0 :=
      fun k' => hstar .a (by simp) m k' k hm0
    have hb_m : ∀ k' : K, spSelf .b k' (m - k') k z = 0 :=
      fun k' => hstar .b (by simp) m k' k hm0
    simp [ha_m, hb_m]
  rw [hdiag, hsum_cross, hsum_star]
  simp [ha_n, hb_n]
  ring

/-- If $\mathbf{z} \in \mathcal{Z}$ has $0$-set $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and
$1$-set $R_{\mathrm{g}}$, then $\ell(\mathbf{z}) = 0$. -/
theorem spectralLoss_eq_zero_of_sufficient {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : SatisfiesSufficientGlobalCond z) :
    spectralLoss z = 0 := by
  unfold spectralLoss
  have hsum :
      ∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k =
        -((Fintype.card K : ℂ) - 1) := by
    have hcongr :
        ∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k =
          ∑ _k ∈ Finset.univ.erase (0 : K), (-1 : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact spectralLossAt_eq_neg_one_of_sufficient hz (Finset.mem_erase.mp hk).1
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]
    ring
  have hd : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum]
  field_simp [hd]
  ring

/-- If $\mathbf{z} \in \mathcal{Z}$ satisfies `SatisfiesSufficientGlobalCond z`, then its real
spectral loss vanishes: $\mathrm{Re} \ell(\mathbf{z}) = 0$. -/
theorem spectralLossReal_eq_zero_of_sufficient {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : SatisfiesSufficientGlobalCond z) :
    spectralLossReal z = 0 := by
  unfold spectralLossReal
  rw [spectralLoss_eq_zero_of_sufficient hz, Complex.zero_re]

private theorem re_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 := by
  norm_cast

private theorem im_ofReal_sq (x : ℝ) : ((x : ℂ) ^ 2).im = 0 := by
  norm_cast

/-- Explicit real-part expansion of the per-frequency spectral loss $\ell_k(\mathbf{z})$. -/
theorem spectralLossAt_re {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) (k : K) :
    (spectralLossAt z k).re =
      -2 * (spCross k k k z).re +
        (∑ k₁ : K, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2) +
        (1 / 4 : ℝ) *
          ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ ^ 2 +
        (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
          (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
            ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) := by
  unfold spectralLossAt
  simp [Complex.mul_re, Complex.re_sum, re_ofReal_sq, im_ofReal_sq]

/-- For every frequency $k \in K$ and weight $\mathbf{z} \in \mathcal{Z}$, the real part of the
per-frequency spectral loss satisfies $\mathrm{Re} \ell_k(\mathbf{z}) + 1 \ge 0$. -/
theorem spectralLossAt_re_add_one_nonneg {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) (k : K) :
    0 ≤ (spectralLossAt z k).re + 1 := by
  rw [spectralLossAt_re]
  have hle1 :
      ‖spCross k k k z‖ ^ 2 ≤ ∑ k₂ : K, ‖spCross k k₂ k z‖ ^ 2 :=
    Finset.single_le_sum (f := fun k₂ => ‖spCross k k₂ k z‖ ^ 2)
      (fun k₂ _ => sq_nonneg _) (Finset.mem_univ k)
  have hle2 :
      ∑ k₂ : K, ‖spCross k k₂ k z‖ ^ 2 ≤
        ∑ k₁ : K, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 :=
    Finset.single_le_sum (f := fun k₁ => ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2)
      (fun k₁ _ => Finset.sum_nonneg fun k₂ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hsum_cross :
      ‖spCross k k k z‖ ^ 2 ≤ ∑ k₁ : K, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 :=
    hle1.trans hle2
  have hterm3 :
      0 ≤ (1 / 4 : ℝ) *
        ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ ^ 2 := by
    positivity
  have hterm4 :
      0 ≤ (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
        (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
          ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
    positivity
  have hsq_re : (spCross k k k z).re ^ 2 ≤ ‖spCross k k k z‖ ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq (spCross k k k z)
    rw [← h1, Complex.normSq_apply]
    linarith [mul_self_nonneg (spCross k k k z).im]
  have hcomplete : 0 ≤ ((spCross k k k z).re - 1) ^ 2 := sq_nonneg _
  linarith

/-- The real spectral loss $\mathrm{Re} \ell(\mathbf{z})$ is non-negative for all weights
$\mathbf{z} \in \mathcal{Z}$, confirming that $\ell(\mathbf{z}) = 0$ is a global minimum. -/
theorem spectralLossReal_nonneg {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) :
    0 ≤ spectralLossReal z := by
  unfold spectralLossReal spectralLoss
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  have hd_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hre :
      (((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k) +
        ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re =
      (Fintype.card K : ℝ)⁻¹ *
        (∑ k ∈ Finset.univ.erase (0 : K), ((spectralLossAt z k).re + 1)) := by
    have hcard_im : ((Fintype.card K : ℂ)⁻¹).im = 0 := by
      simp
    have hcard_re : ((Fintype.card K : ℂ)⁻¹).re = (Fintype.card K : ℝ)⁻¹ := by
      simp
    have hdiv_re :
        (((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re =
          ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) := by
      have hcast :
          ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) =
            ((((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    rw [Complex.add_re, Complex.mul_re, hcard_re, hcard_im, zero_mul, sub_zero,
      Complex.re_sum, hdiv_re, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub hpos]
    ring
  rw [hre]
  refine mul_nonneg (inv_nonneg.mpr hd_pos.le) ?_
  exact Finset.sum_nonneg fun k _ => spectralLossAt_re_add_one_nonneg z k

/-- A weight $\mathbf{y} \in \mathcal{Z}$ is a unit if $r_{kkk}(\mathbf{y}) = 1$ for all
$k \neq 0$, i.e., $\mathbf{y}$ has $1$-set $R_{\mathrm{g}}$. -/
def IsUnitWeight {K : Type*} [Zero K] (y : WeightSpace K) : Prop :=
  HasOneSet y (setRg K)

@[simp] theorem isUnitWeight_iff {K : Type*} [Zero K] (y : WeightSpace K) :
    IsUnitWeight y ↔ ∀ k : K, k ≠ 0 → spCross k k k y = 1 := by
  unfold IsUnitWeight HasOneSet setRg
  refine ⟨fun h k hk => h (spCross k k k) ⟨k, hk, rfl⟩, ?_⟩
  rintro h _ ⟨k, hk, rfl⟩; exact h k hk

theorem isUnitWeight_one (K : Type*) [Zero K] : IsUnitWeight (1 : WeightSpace K) :=
  (isUnitWeight_iff _).mpr fun k _ => map_one (spCross k k k)

theorem IsUnitWeight.mul {K : Type*} [Zero K] {y₁ y₂ : WeightSpace K}
    (h₁ : IsUnitWeight y₁) (h₂ : IsUnitWeight y₂) : IsUnitWeight (y₁ * y₂) :=
  (isUnitWeight_iff _).mpr fun k hk => by
    rw [map_mul, (isUnitWeight_iff _).mp h₁ k hk, (isUnitWeight_iff _).mp h₂ k hk, mul_one]

/-- Multiplying any weight $\mathbf{z}$ satisfying the sufficient global condition by a unit weight
$\mathbf{y}$ yields another weight $\mathbf{z} * \mathbf{y}$ satisfying the sufficient global
condition and achieving $\ell(\mathbf{z} * \mathbf{y}) = 0$. -/
theorem satisfiesSufficientGlobalCond_mul_unit {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z y : WeightSpace K}
    (hz : SatisfiesSufficientGlobalCond z) (hy : IsUnitWeight y) :
    SatisfiesSufficientGlobalCond (z * y) ∧ spectralLoss (z * y) = 0 := by
  have hy01 : HasZeroOneSets y ∅ (setRg K) := ⟨fun _ hr => False.elim hr, hy⟩
  have hzy : SatisfiesSufficientGlobalCond (z * y) := by
    simpa [SatisfiesSufficientGlobalCond] using hasZeroOneSets_mul hz hy01
  exact ⟨hzy, spectralLoss_eq_zero_of_sufficient hzy⟩

/-- For a Hermitian weight $\mathbf{z} \in \mathcal{Z}$, $\sum_{k \neq 0} r_{kkk}(\mathbf{z})$ has
zero imaginary part because $r_{-k,-k,-k}(\mathbf{z}) = \overline{r_{kkk}(\mathbf{z})}$. -/
theorem sum_spCross_im_eq_zero_of_isHermitian {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : z.IsHermitian) :
    (∑ k ∈ Finset.univ.erase (0 : K), spCross k k k z).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  change star (∑ k ∈ Finset.univ.erase (0 : K), spCross k k k z) = _
  rw [star_sum, Finset.sum_congr rfl fun k _ => (spCross_neg_of_isHermitian k k k hz).symm]
  exact Finset.sum_equiv (Equiv.neg K) (fun k => by simp [Finset.mem_erase, neg_eq_zero])
    (fun _ _ => rfl)

/-- For a Hermitian weight $\mathbf{z} \in \mathcal{Z}$, $\mathrm{Im} \ell(\mathbf{z}) = 0$. -/
theorem spectralLoss_im_eq_zero_of_isHermitian {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : z.IsHermitian) :
    (spectralLoss z).im = 0 := by
  have hAt_im : ∀ k : K, (spectralLossAt z k).im = -2 * (spCross k k k z).im := fun k => by
    unfold spectralLossAt; simp [Complex.mul_im, Complex.im_sum, im_ofReal_sq]
  unfold spectralLoss
  have hdiv_im : (((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).im = 0 := by
    rw [show ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) =
      ((((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  have hsum_im : (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k).im = 0 := by
    rw [Complex.im_sum]
    simp_rw [hAt_im, ← Finset.mul_sum, ← Complex.im_sum,
      sum_spCross_im_eq_zero_of_isHermitian hz, mul_zero]
  rw [Complex.add_im, Complex.mul_im, hsum_im, hdiv_im]; simp

/-- For a Hermitian weight $\mathbf{z} \in \mathcal{Z}$,
$(\mathrm{Re} \ell(\mathbf{z}) : \mathbb{C}) = \ell(\mathbf{z})$. -/
theorem ofReal_spectralLossReal_of_isHermitian {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : z.IsHermitian) :
    (spectralLossReal z : ℂ) = spectralLoss z :=
  Complex.ext rfl (by simp [spectralLoss_im_eq_zero_of_isHermitian hz])

end Papers.arxiv_2410_01779
