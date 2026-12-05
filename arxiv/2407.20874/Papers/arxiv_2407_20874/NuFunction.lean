module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian, "On
   the MacWilliams Theorem over Codes and Lattices", arXiv:2407.20874,
   https://arxiv.org/abs/2407.20874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_20874.LatticePoisson
public import Papers.arxiv_2407_20874.MatrixFourier
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Real

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Construction A, the $\nu$-Function over Lattices, and Solé's Conjecture (Theorem 3)

Formalization of Construction A (Eq. 1.6), Eq. (1.7), Lemmas 4.2–4.6, and Theorem 3 (Eq. 1.8,
resolving Conjecture 1 of Solé 1995) from Zheng–Liu–Tian (`arXiv:2407.20874`),
"On the MacWilliams Theorem over Codes and Lattices".

## Main definitions

* `Papers.arxiv_2407_20874.l1Norm`: the $L^1$-norm $|x|_1 = \sum_i |x_i|$ on
  `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2407_20874.nuFunction`: the lattice $\nu$-function
  $\nu_\Lambda(z) = \sum_{x \in \Lambda} z^{|x|_1}$ (`main.tex:140, 360`).
* `Papers.arxiv_2407_20874.intLattice`: the standard integer lattice $\mathbb{Z}^\iota \subseteq
  \mathbb{R}^\iota$.
* `Papers.arxiv_2407_20874.constructionA`: Construction A lattice $A(C)$ associated with a
  binary linear code $C \subseteq \mathbb{F}_2^\iota$ (Eq. 1.6, `main.tex:130`).

## Main results

* `Papers.arxiv_2407_20874.constructionA_iff_mem_tauCeti_realLattice`: scaling bridge
  connecting `constructionA C` with `TauCeti.ConstructionA.realLattice 2 C.toAddSubgroup`.
* `Papers.arxiv_2407_20874.theta_constructionA_eq_weightEnumerator` (Eq. 1.7, `main.tex:134`):
  $\theta_{A(C)}(e^{\pi i \tau}) = W_C(\theta_3(e^{4\pi i \tau}), \theta_2(e^{4\pi i \tau}))$.
* `Papers.arxiv_2407_20874.nuFunction_two_smul` (Lemma 4.2, `main.tex:396`, repaired with
  `0 ≤ z`): $\nu_{2L}(z) = \nu_L(z^2)$.
* `Papers.arxiv_2407_20874.lemma_4_2_counterexample_neg`: Case-1 counterexample showing that
  `0 ≤ z` cannot be omitted in Lemma 4.2 (`L = (1/2)ℤ`, `z = -1/2`, `1/3 ≠ 3`).
* `Papers.arxiv_2407_20874.dualLattice_constructionA` (Lemma 4.3, `main.tex:404-408`):
  $A(C)^* = \frac{1}{2} A(C^\perp)$.
* `Papers.arxiv_2407_20874.nuFunction_constructionA_tanh_half` (Lemma 4.4, `main.tex:419-423`):
  $\nu_{A(C)}(\tanh(\alpha/2)) = W_C(\cosh \alpha, \sinh \alpha)$ for all $\alpha \in \mathbb{R}$.
* `Papers.arxiv_2407_20874.card_mul_covolume_constructionA` (Lemma 4.5, `main.tex:466-470`):
  $|C| \det(A(C)) = 2^n$.
* `Papers.arxiv_2407_20874.lemma_4_6` (Lemma 4.6, `main.tex:490-494`): hyperbolic-covolume
  identity for $e^{-2\beta} = \tanh \alpha$.
* `Papers.arxiv_2407_20874.theorem_3` (**Theorem 3**, Eq. 1.8, `main.tex:388-392`):
  $$2^{n/2} \nu_{\Lambda^*}(\tanh^2(\beta / 2)) =
    \det(\Lambda) (\sinh(2\beta))^{n/2} \nu_\Lambda(\tanh(\alpha / 2)).$$
-/

public section

noncomputable section

namespace Papers.arxiv_2407_20874

open Finset MeasureTheory Module MvPolynomial
open scoped Pointwise RealInnerProductSpace

/-! ### The $L^1$-Norm, $\nu$-Function, and Construction A -/

/-- The $L^1$-norm $|x|_1 = \sum_i |x_i|$ on `EuclideanSpace ℝ ι` (`main.tex:142, 362`). -/
def l1Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, |x.ofLp i|

/-- The $L^1$-norm is nonnegative. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Positive homogeneity of the $L^1$-norm: $|a \cdot x|_1 = |a| \cdot |x|_1$. -/
theorem l1Norm_smul {ι : Type*} [Fintype ι] (a : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Norm (a • x) = |a| * l1Norm x := by
  simp only [l1Norm, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- The $\nu$-function over a subset (in particular a lattice or coset)
$\Lambda \subseteq \mathbb{R}^\iota$ (`main.tex:140, 360`):
$$\nu_\Lambda(z) = \sum_{x \in \Lambda} z^{|x|_1}.$$ -/
def nuFunction {ι : Type*} [Fintype ι] (L : Set (EuclideanSpace ℝ ι)) (z : ℝ) : ℝ :=
  ∑' x : L, z ^ l1Norm (x : EuclideanSpace ℝ ι)

/-- The standard integer lattice $\mathbb{Z}^\iota \subseteq \mathbb{R}^\iota$. -/
def intLattice (ι : Type*) [Fintype ι] : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)

/-- **Construction A** (Eq. 1.6, `main.tex:130`): given a binary linear code
$C \subseteq \mathbb{F}_2^\iota$, the lattice
$$A(C) = \{x \in \mathbb{Z}^\iota \mid \exists c \in C,\; x \equiv c \pmod 2\}
  \subseteq \mathbb{R}^\iota.$$ -/
def constructionA {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) :
    Submodule ℤ (EuclideanSpace ℝ ι) where
  carrier := {x | ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod 2)) ∈ C ∧
    x = WithLp.toLp 2 (fun i ↦ (z i : ℝ))}
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    refine ⟨z₁ + z₂, ?_, ?_⟩
    · simpa [Pi.add_def] using C.add_mem hz₁ hz₂
    · ext i; simp
  zero_mem' := ⟨0, by change (0 : ι → ZMod 2) ∈ C; exact C.zero_mem, by ext i; simp⟩
  smul_mem' := by
    rintro a _ ⟨z, hz, rfl⟩
    refine ⟨a • z, ?_, ?_⟩
    · have ha : (fun i ↦ ((a • z) i : ZMod 2)) = (a : ZMod 2) • (fun i ↦ (z i : ZMod 2)) := by
        ext i; simp
      rw [ha]
      exact C.smul_mem (a : ZMod 2) hz
    · ext i; simp [zsmul_eq_mul]

/-- Characterization of membership in `constructionA C`. -/
theorem mem_constructionA {ι : Type*} {C : TauCeti.LinearCode (ZMod 2) ι}
    {x : EuclideanSpace ℝ ι} :
    x ∈ constructionA C ↔
      ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod 2)) ∈ C ∧ x = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) :=
  Iff.rfl

/-- An integer vector belongs to `constructionA C` iff its mod-2 reduction lies in `C`. -/
@[simp]
theorem intCast_mem_constructionA {ι : Type*} {C : TauCeti.LinearCode (ZMod 2) ι} (z : ι → ℤ) :
    WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ constructionA C ↔ (fun i ↦ (z i : ZMod 2)) ∈ C := by
  rw [mem_constructionA]
  constructor
  · rintro ⟨w, hw, h⟩
    have heq : w = z := funext fun i ↦ by
      have hi := congrFun (congrArg WithLp.ofLp h) i
      exact Int.cast_injective hi.symm
    rwa [← heq]
  · exact fun h ↦ ⟨z, h, rfl⟩

/-- Bridge connecting `constructionA C` with `TauCeti.ConstructionA.realLattice 2 C.toAddSubgroup`
(which normalizes coordinates by `1 / √2`). -/
theorem constructionA_iff_mem_tauCeti_realLattice {ι : Type*}
    (C : TauCeti.LinearCode (ZMod 2) ι) (x : EuclideanSpace ℝ ι) :
    x ∈ constructionA C ↔
      (fun i ↦ x.ofLp i / Real.sqrt 2) ∈ TauCeti.ConstructionA.realLattice 2 C.toAddSubgroup := by
  rw [mem_constructionA, TauCeti.ConstructionA.mem_realLattice]
  have hsq : Real.sqrt (2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by ext i; simp⟩
  · rintro ⟨z, hz, hx⟩
    refine ⟨z, hz, ?_⟩
    ext i
    have hi := congrFun hx i
    simp only [Nat.cast_ofNat] at hi
    exact (div_left_inj₀ hsq).mp hi.symm

section FiniteIndex

variable {ι : Type*} [Fintype ι]

/-- Bijection `ℕ ⊕ ℕ ≃ ℤ` splitting integers into nonnegative (`n`) and negative (`-(n + 1)`). -/
private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
  invFun := fun m ↦ if 0 ≤ m then Sum.inl m.toNat else Sum.inr ((-m - 1).toNat)
  left_inv := fun s ↦ by
    cases s with
    | inl n => simp
    | inr n =>
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [Sum.elim_inr, hneg, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv := fun m ↦ by
    by_cases hm : 0 ≤ m
    · simp [hm]
    · simp [hm]; omega

/-- Membership in `intLattice ι` is characterized by having integer coordinates. -/
theorem mem_intLattice {x : EuclideanSpace ℝ ι} :
    x ∈ intLattice ι ↔ ∃ z : ι → ℤ, x = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by
  classical
  constructor
  · intro hx
    rw [intLattice, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    ext i
    rw [← hc]
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  · rintro ⟨z, rfl⟩
    rw [intLattice, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨z, ?_⟩
    ext i
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]

/-- The standard integer lattice `intLattice ι` has discrete topology. -/
instance instDiscreteTopologyIntLattice : DiscreteTopology (intLattice ι) := by
  unfold intLattice
  infer_instance

/-- The standard integer lattice `intLattice ι` is a full-rank `ℤ`-lattice in `ℝ^ι`. -/
instance instIsZLatticeIntLattice : IsZLattice ℝ (intLattice ι) := by
  unfold intLattice
  infer_instance

/-- The covolume (determinant) of `intLattice ι` is `1`. -/
theorem covolume_intLattice : ZLattice.covolume (intLattice ι) = 1 := by
  let b : Basis ι ℝ (EuclideanSpace ℝ ι) := (EuclideanSpace.basisFun ι ℝ).toBasis
  have hfund : IsAddFundamentalDomain (intLattice ι) (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (intLattice ι) volume hfund]
  have hae := ZSpan.fundamentalDomain_ae_parallelepiped b volume
  rw [measureReal_congr hae]
  have h1 : volume (parallelepiped b) = 1 := by
    simpa [b] using OrthonormalBasis.volume_parallelepiped (EuclideanSpace.basisFun ι ℝ)
  simp [Measure.real, h1]

/-- `constructionA C` is a sublattice of `intLattice ι`. -/
theorem constructionA_le_intLattice (C : TauCeti.LinearCode (ZMod 2) ι) :
    constructionA C ≤ intLattice ι := by
  rintro x ⟨z, _, rfl⟩
  exact mem_intLattice.mpr ⟨z, rfl⟩

/-- Every `2 eᵢ` belongs to `constructionA C`. -/
theorem two_smul_basis_mem_constructionA
    (C : TauCeti.LinearCode (ZMod 2) ι) (i : ι) :
    (2 : ℝ) • EuclideanSpace.basisFun ι ℝ i ∈ constructionA C := by
  classical
  refine ⟨fun j ↦ if j = i then (2 : ℤ) else 0, ?_, ?_⟩
  · have hzero : (fun j ↦ (((if j = i then (2 : ℤ) else 0) : ℤ) : ZMod 2)) = 0 := by
      ext j
      split_ifs
      · change ((2 : ℤ) : ZMod 2) = 0; decide
      · simp
    rw [hzero]
    exact C.zero_mem
  · ext j
    by_cases hji : j = i
    · subst hji; simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, hji]

omit [Fintype ι] in
/-- `constructionA C` has discrete topology (as a sublattice of `ℤ^ι`). -/
instance instDiscreteTopologyConstructionA [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    DiscreteTopology (constructionA C) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hinj : Function.Injective (Submodule.inclusion (constructionA_le_intLattice C)) :=
    Submodule.inclusion_injective _
  have hcont : Continuous (Submodule.inclusion (constructionA_le_intLattice C)) :=
    continuous_subtype_val.subtype_mk _
  exact DiscreteTopology.of_continuous_injective hcont hinj

/-- `constructionA C` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ ι`. -/
instance instIsZLatticeConstructionA (C : TauCeti.LinearCode (ZMod 2) ι) :
    IsZLattice ℝ (constructionA C) := by
  classical
  constructor
  apply top_unique
  rw [← (EuclideanSpace.basisFun ι ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h2 := Submodule.subset_span (R := ℝ) (two_smul_basis_mem_constructionA C i)
  have hsmul := (Submodule.span ℝ (constructionA C : Set (EuclideanSpace ℝ ι))).smul_mem
    (2⁻¹ : ℝ) h2
  simpa [smul_smul] using hsmul

/-! ### Lemma 4.2: Scaling the $\nu$-Function (`main.tex:396-402`) and Counterexample -/

/-- **Lemma 4.2** (`main.tex:396-402`, with the necessary guard `0 ≤ z`): for any lattice
$L \subseteq \mathbb{R}^\iota$ and any $z \ge 0$, $\nu_{2L}(z) = \nu_L(z^2)$. -/
theorem nuFunction_two_smul (L : Submodule ℤ (EuclideanSpace ℝ ι)) {z : ℝ} (hz : 0 ≤ z) :
    nuFunction (((2 : ℝ) • L : Submodule ℤ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) z =
      nuFunction (L : Set (EuclideanSpace ℝ ι)) (z ^ 2) := by
  let e : (L : Set (EuclideanSpace ℝ ι)) ≃
      (((2 : ℝ) • L : Submodule ℤ (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) :=
    { toFun := fun y ↦ ⟨(2 : ℝ) • (y : EuclideanSpace ℝ ι),
        Submodule.smul_mem_pointwise_smul y.1 (2 : ℝ) L y.2⟩
      invFun := fun x ↦
        ⟨(2⁻¹ : ℝ) • (x : EuclideanSpace ℝ ι), by
          rcases (Submodule.mem_smul_pointwise_iff_exists x.1 (2 : ℝ) L).mp x.2 with ⟨y, hy, hyx⟩
          have : (2⁻¹ : ℝ) • (x : EuclideanSpace ℝ ι) = y := by
            rw [← hyx, smul_smul]; norm_num
          rwa [this]⟩
      left_inv := fun y ↦ by ext; simp [smul_smul]
      right_inv := fun x ↦ by ext; simp [smul_smul] }
  rw [nuFunction, nuFunction, ← e.tsum_eq]
  congr 1 with y
  change z ^ l1Norm ((2 : ℝ) • (y : EuclideanSpace ℝ ι)) =
    (z ^ 2) ^ l1Norm (y : EuclideanSpace ℝ ι)
  rw [l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_mul hz, Real.rpow_two]

/-- Case-1 counterexample to Lemma 4.2 (`main.tex:396`) when `z < 0`:
for the rank-1 lattice $L = \frac{1}{2}\mathbb{Z} = A(\{0\})^* \subseteq \mathbb{R}^1$ and
$z = -1/2$, we have $\nu_{2L}(-1/2) = 1/3 \neq 3 = \nu_L((-1/2)^2)$. -/
theorem lemma_4_2_counterexample_neg :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (z : ℝ),
      nuFunction (((2 : ℝ) • L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))) z ≠
        nuFunction (L : Set (EuclideanSpace ℝ (Fin 1))) (z ^ 2) := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) := (1 / 2 : ℝ) • intLattice (Fin 1)
  have h2L : ((2 : ℝ) • L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) = intLattice (Fin 1) := by
    ext x
    simp only [L, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [smul_smul] using hy
    · intro hx
      exact ⟨(1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, by simp [smul_smul]⟩
  have hdisc : DiscreteTopology L := by
    let e : L ≃ₜ intLattice (Fin 1) :=
      { toFun := fun x ↦ ⟨(2 : ℝ) • x.1, by
          rw [← h2L]; exact Submodule.smul_mem_pointwise_smul _ _ _ x.2⟩
        invFun := fun y ↦ ⟨(1 / 2 : ℝ) • y.1, Submodule.smul_mem_pointwise_smul _ _ _ y.2⟩
        left_inv := fun x ↦ by ext; simp [smul_smul]
        right_inv := fun y ↦ by ext; simp [smul_smul]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact DiscreteTopology.of_continuous_injective e.continuous e.injective
  have hlat : IsZLattice ℝ L := by
    constructor
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ i ∈
        (L : Set (EuclideanSpace ℝ (Fin 1))) :=
      Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsmul := (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin 1)))).smul_mem (2 : ℝ)
      (Submodule.subset_span (R := ℝ) hmem)
    simpa [smul_smul] using hsmul
  refine ⟨L, hdisc, hlat, -(1 / 2 : ℝ), ?_⟩
  rw [h2L]
  -- Evaluate `nuFunction (intLattice (Fin 1)) (-1/2) = 1/3` and `nuFunction L (1/4) = 3`.
  let eZ : ℤ ≃ (intLattice (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) :=
    { toFun := fun m ↦ ⟨WithLp.toLp 2 (fun _ ↦ (m : ℝ)), mem_intLattice.mpr ⟨fun _ ↦ m, rfl⟩⟩
      invFun := fun x ↦ (mem_intLattice.mp x.2).choose 0
      left_inv := fun m ↦ by
        have h := congrFun (congrArg WithLp.ofLp (mem_intLattice.mp
          (mem_intLattice.mpr ⟨fun _ : Fin 1 ↦ m, rfl⟩)).choose_spec) 0
        exact Int.cast_injective h.symm
      right_inv := fun x ↦ by
        ext i
        fin_cases i
        exact (congrFun (congrArg WithLp.ofLp (mem_intLattice.mp x.2).choose_spec) 0).symm }
  let eL : ℤ ≃ (L : Set (EuclideanSpace ℝ (Fin 1))) :=
    { toFun := fun m ↦ ⟨(1 / 2 : ℝ) • (eZ m : EuclideanSpace ℝ (Fin 1)),
        Submodule.smul_mem_pointwise_smul _ _ _ (eZ m).2⟩
      invFun := fun x ↦ eZ.symm ⟨(2 : ℝ) • x.1, by
        rw [← h2L]; exact Submodule.smul_mem_pointwise_smul _ _ _ x.2⟩
      left_inv := fun m ↦ by
        dsimp only
        convert eZ.symm_apply_apply m using 2
        ext; simp [smul_smul]
      right_inv := fun x ↦ by
        ext
        simp only [Equiv.apply_symm_apply, smul_smul]
        norm_num }
  have hsum_int : ∀ r : ℝ, |r| < 1 →
      (∑' m : ℤ, r ^ m.natAbs) = (1 + r) / (1 - r) := by
    intro r hr
    have h1 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_abs_lt_one hr
    have h2 : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
      have heq : (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n := funext fun n ↦ pow_succ' r n
      rw [heq]; exact h1.mul_left r
    rw [← intEquivNatSumNat.tsum_eq]
    have hsum_split :
        (∑' s : ℕ ⊕ ℕ, r ^ (intEquivNatSumNat s).natAbs) =
          (∑' n : ℕ, r ^ n) + (∑' n : ℕ, r ^ (n + 1)) := by
      have hL : ((fun s ↦ r ^ (intEquivNatSumNat s).natAbs) ∘ Sum.inl) = fun n ↦ r ^ n := by
        funext n; simp [intEquivNatSumNat]
      have hR : ((fun s ↦ r ^ (intEquivNatSumNat s).natAbs) ∘ Sum.inr) =
          fun n ↦ r ^ (n + 1) := by
        funext n
        simp only [Function.comp_apply, intEquivNatSumNat, Equiv.coe_fn_mk, Sum.elim_inr]
        congr 1
      rw [Summable.tsum_sum (hL.symm ▸ h1) (hR.symm ▸ h2)]
      change (∑' n : ℕ, ((fun s ↦ r ^ (intEquivNatSumNat s).natAbs) ∘ Sum.inl) n) +
          (∑' n : ℕ, ((fun s ↦ r ^ (intEquivNatSumNat s).natAbs) ∘ Sum.inr) n) = _
      rw [hL, hR]
    rw [hsum_split, tsum_geometric_of_abs_lt_one hr]
    have hgeom2 : (∑' n : ℕ, r ^ (n + 1)) = r * (1 - r)⁻¹ := by
      have heq : (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n := funext fun n ↦ pow_succ' r n
      rw [heq, tsum_mul_left, tsum_geometric_of_abs_lt_one hr]
    rw [hgeom2]
    have hne : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
    field_simp [hne]
  have hlhs : nuFunction (intLattice (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) (-(1 / 2 : ℝ)) =
      1 / 3 := by
    rw [nuFunction, ← eZ.tsum_eq]
    have hterm : ∀ m : ℤ,
        (-(1 / 2 : ℝ)) ^ l1Norm (eZ m : EuclideanSpace ℝ (Fin 1)) =
          (-(1 / 2 : ℝ)) ^ m.natAbs := by
      intro m
      have hl : l1Norm (eZ m : EuclideanSpace ℝ (Fin 1)) = (m.natAbs : ℝ) := by
        simp [l1Norm, eZ, Int.cast_abs]
      rw [hl, Real.rpow_natCast]
    simp_rw [hterm]
    rw [hsum_int (-(1 / 2 : ℝ)) (by norm_num)]
    norm_num
  have hrhs : nuFunction (L : Set (EuclideanSpace ℝ (Fin 1))) ((-(1 / 2 : ℝ)) ^ 2) = 3 := by
    rw [nuFunction, ← eL.tsum_eq]
    have hterm : ∀ m : ℤ,
        ((-(1 / 2 : ℝ)) ^ 2) ^ l1Norm (eL m : EuclideanSpace ℝ (Fin 1)) =
          (1 / 2 : ℝ) ^ m.natAbs := by
      intro m
      have hl : l1Norm (eL m : EuclideanSpace ℝ (Fin 1)) = (1 / 2 : ℝ) * (m.natAbs : ℝ) := by
        change l1Norm ((1 / 2 : ℝ) • (eZ m : EuclideanSpace ℝ (Fin 1))) = _
        rw [l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        simp [l1Norm, eZ, Int.cast_abs]
      rw [hl, show (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hmul : (2 : ℝ) * ((1 / 2 : ℝ) * (m.natAbs : ℝ)) = (m.natAbs : ℝ) := by ring
      rw [hmul, Real.rpow_natCast]
    simp_rw [hterm]
    rw [hsum_int (1 / 2 : ℝ) (by norm_num)]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-! ### Lemma 4.3: Dual Lattice of Construction A (`main.tex:404-417`) -/

/-- **Lemma 4.3** (`main.tex:404-408`): for any binary linear code $C \subseteq \mathbb{F}_2^\iota$,
the dual lattice of $A(C)$ is
$$A(C)^* = \frac{1}{2} A(C^\perp).$$ -/
theorem dualLattice_constructionA (C : TauCeti.LinearCode (ZMod 2) ι) :
    dualLattice (constructionA C) =
      (1 / 2 : ℝ) • constructionA C.euclideanDual := by
  classical
  ext x
  rw [mem_dualLattice, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    -- Step 1: Pairing with `2 eᵢ ∈ A(C)` shows `2 xᵢ ∈ ℤ` for all `i`.
    have hint : ∀ i : ι, ∃ m : ℤ, (m : ℝ) = 2 * x.ofLp i := by
      intro i
      have hmem := hx _ (two_smul_basis_mem_constructionA C i)
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp hmem
      refine ⟨m, ?_⟩
      change (m : ℝ) = ⟪x, (2 : ℝ) • EuclideanSpace.basisFun ι ℝ i⟫ at hm
      rw [inner_smul_right, real_inner_comm, EuclideanSpace.basisFun_inner] at hm
      exact hm
    choose z hz using hint
    have hx_eq : x = (1 / 2 : ℝ) • WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, hz i]
      ring
    -- Step 2: Show `z mod 2 ∈ C⊥` (`main.tex:410-414`).
    refine ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), ?_, hx_eq.symm⟩
    rw [intCast_mem_constructionA, Submodule.mem_euclideanDual']
    intro c hc
    let cLift : ι → ℤ := fun i ↦ ((c i).val : ℤ)
    have hcMem : WithLp.toLp 2 (fun i ↦ (cLift i : ℝ)) ∈ constructionA C := by
      rw [intCast_mem_constructionA]
      simpa [cLift, ZMod.natCast_zmod_val] using hc
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hx _ hcMem)
    change (k : ℝ) = ⟪x, WithLp.toLp 2 (fun i ↦ (cLift i : ℝ))⟫ at hk
    have h2k : (2 * k : ℤ) = ∑ i : ι, z i * cLift i := by
      have hreal : ((2 * k : ℤ) : ℝ) = ((∑ i : ι, z i * cLift i : ℤ) : ℝ) := by
        push_cast
        rw [hk, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, hz i]
        ring
      exact Int.cast_injective hreal
    have hmod : ((∑ i : ι, z i * cLift i : ℤ) : ZMod 2) = 0 := by
      rw [← h2k]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    simpa [dotProduct, cLift, ZMod.natCast_zmod_val] using hmod
  · -- Reverse inclusion: `1/2 A(C⊥) ⊆ A(C)*` (`main.tex:416`).
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩ y hy
    obtain ⟨w, hw, rfl⟩ := (mem_constructionA).mp hy
    have hdot : (fun i ↦ (z i : ZMod 2)) ⬝ᵥ (fun i ↦ (w i : ZMod 2)) = 0 :=
      Submodule.mem_euclideanDual'.mp hz _ hw
    have hcast : ((∑ i : ι, z i * w i : ℤ) : ZMod 2) = 0 := by
      simpa [dotProduct] using hdot
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i : ι, z i * w i) 2).mp hcast
    rw [Submodule.mem_one]
    refine ⟨k, ?_⟩
    change (k : ℝ) =
      ⟪(1 / 2 : ℝ) • WithLp.toLp 2 (fun i ↦ (z i : ℝ)),
        WithLp.toLp 2 (fun i ↦ (w i : ℝ))⟫
    rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply]
    have hsum : (∑ i : ι, (w i : ℝ) * (z i : ℝ)) = ((2 * k : ℤ) : ℝ) := by
      have : (∑ i : ι, z i * w i : ℤ) = 2 * k := hk
      have hreal := congrArg (Int.cast (R := ℝ)) this
      push_cast at hreal
      simpa [mul_comm] using hreal
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hsum]
    push_cast
    ring

/-! ### Lemma 4.4: $\nu$-Function of Construction A (`main.tex:419-464`) & Eq. (1.7) -/

/-- Exact bijection `constructionA C ≃ C × (ι → ℤ)` decomposing every vector `y ∈ A(C)` uniquely as
`y i = (c i).val + 2 * m i` (`main.tex:425-433`). -/
private def constructionAEquiv (C : TauCeti.LinearCode (ZMod 2) ι) :
    (constructionA C : Set (EuclideanSpace ℝ ι)) ≃ C × (ι → ℤ) where
  toFun y :=
    let z := (mem_constructionA.mp y.2).choose
    ⟨⟨fun i ↦ (z i : ZMod 2), (mem_constructionA.mp y.2).choose_spec.1⟩, fun i ↦ z i / 2⟩
  invFun p :=
    ⟨WithLp.toLp 2 (fun i ↦ ((((p.1 : ι → ZMod 2) i).val + 2 * p.2 i : ℤ) : ℝ)), by
      rw [SetLike.mem_coe, intCast_mem_constructionA]
      have hmod : (fun i ↦ ((((p.1 : ι → ZMod 2) i).val + 2 * p.2 i : ℤ) : ZMod 2)) =
          (p.1 : ι → ZMod 2) := by
        ext i
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      rw [hmod]
      exact p.1.2⟩
  left_inv y := by
    ext i
    have hz := (mem_constructionA.mp y.2).choose_spec.2
    have hi := congrFun (congrArg WithLp.ofLp hz) i
    rw [hi]
    have hval : ((((mem_constructionA.mp y.2).choose i : ZMod 2).val : ℤ)) =
        (mem_constructionA.mp y.2).choose i % 2 := ZMod.val_intCast _
    have hdiv := Int.emod_add_mul_ediv ((mem_constructionA.mp y.2).choose i) 2
    dsimp only
    exact_mod_cast (by linarith [hval, hdiv] :
      ((((mem_constructionA.mp y.2).choose i : ZMod 2).val : ℤ) +
        2 * ((mem_constructionA.mp y.2).choose i / 2)) =
      (mem_constructionA.mp y.2).choose i)
  right_inv := by
    rintro ⟨c, m⟩
    have hmem :
        WithLp.toLp 2 (fun i ↦ ((((c : ι → ZMod 2) i).val + 2 * m i : ℤ) : ℝ)) ∈
          constructionA C := by
      rw [intCast_mem_constructionA]
      have hmod : (fun i ↦ ((((c : ι → ZMod 2) i).val + 2 * m i : ℤ) : ZMod 2)) =
          (c : ι → ZMod 2) := by
        ext i
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      rw [hmod]; exact c.2
    have hz_eq :
        (mem_constructionA.mp hmem).choose =
          fun i ↦ (((c : ι → ZMod 2) i).val : ℤ) + 2 * m i := by
      funext i
      have hspec := (mem_constructionA.mp hmem).choose_spec.2
      have hi := congrFun (congrArg WithLp.ofLp hspec) i
      exact Int.cast_injective hi.symm
    ext i
    · have hci := congrFun hz_eq i
      simp only [hci]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    · have hci := congrFun hz_eq i
      simp only [hci]
      have hlt : ((c : ι → ZMod 2) i).val < 2 := ZMod.val_lt _
      omega

omit [Fintype ι] in
private theorem constructionAEquiv_symm_val (C : TauCeti.LinearCode (ZMod 2) ι)
    (c : C) (m : ι → ℤ) :
    ((constructionAEquiv C).symm (c, m) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 (fun i ↦ ((((c : ι → ZMod 2) i).val + 2 * m i : ℤ) : ℝ)) :=
  rfl

/-- Helper equivalence splitting `Fin (n + 1) → α` into head `α` and tail `Fin n → α`. -/
private def finSuccProdEquiv (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun k ↦ f k.succ)
  left_inv p := by ext <;> simp
  right_inv f := by ext k; refine Fin.cases ?_ ?_ k <;> simp

/-- Submultiplicativity of norm on finite products in a `NormedCommRing` with `NormOneClass`. -/
private theorem norm_finset_prod_le {γ R : Type*} [NormedCommRing R] [NormOneClass R]
    (s : Finset γ) (f : γ → R) :
    ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Helper: product of coordinatewise nonnegative summable real families over `Fin n → α`. -/
private theorem summable_prod_fin_real {α : Type*} :
    ∀ (n : ℕ) (u : Fin n → α → ℝ), (∀ k a, 0 ≤ u k a) → (∀ k, Summable (u k)) →
      Summable (fun f : Fin n → α ↦ ∏ k : Fin n, u k (f k))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, u, hnn, hu => by
    rw [← (finSuccProdEquiv α n).summable_iff]
    change Summable (fun p : α × (Fin n → α) ↦ ∏ k : Fin (n + 1), u k (finSuccProdEquiv α n p k))
    have hmul : (fun p : α × (Fin n → α) ↦ ∏ k : Fin (n + 1), u k (finSuccProdEquiv α n p k)) =
        fun p ↦ u 0 p.1 * ∏ k : Fin n, u k.succ (p.2 k) := by
      funext p; rw [Fin.prod_univ_succ]; rfl
    rw [hmul]
    have htail := summable_prod_fin_real n (fun k ↦ u k.succ) (fun k a ↦ hnn k.succ a)
      (fun k ↦ hu k.succ)
    exact (hu 0).mul_of_nonneg htail (hnn 0)
      (fun f ↦ Finset.prod_nonneg fun k _ ↦ hnn k.succ (f k))

/-- Helper: product of coordinatewise norm-summable families is summable over `Fin n → α`. -/
private theorem summable_prod_fin {α R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] (n : ℕ) (u : Fin n → α → R) (hu : ∀ k, Summable (fun a ↦ ‖u k a‖)) :
    Summable (fun f : Fin n → α ↦ ∏ k : Fin n, u k (f k)) := by
  refine Summable.of_norm ?_
  have hreal := summable_prod_fin_real n (fun k a ↦ ‖u k a‖) (fun _ _ ↦ norm_nonneg _) hu
  exact hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun f ↦ norm_finset_prod_le _ _)

/-- Helper: product of coordinatewise norm-summable families is summable over `ι → α`. -/
private theorem summable_prod_pi {α R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] {g : ι → α → R} (hg : ∀ i, Summable (fun a ↦ ‖g i a‖)) :
    Summable (fun f : ι → α ↦ ∏ i : ι, g i (f i)) := by
  let e := Fintype.equivFin ι
  let φ : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have he := summable_prod_fin (Fintype.card ι) (fun k a ↦ g (e.symm k) a) (fun k ↦ hg (e.symm k))
  refine φ.summable_iff.mp ?_
  have hcomp : ((fun f : ι → α ↦ ∏ i : ι, g i (f i)) ∘ φ) =
      fun f ↦ ∏ k : Fin (Fintype.card ι), g (e.symm k) (f k) := by
    funext f
    simp only [Function.comp_apply, φ, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
    rw [← e.symm.prod_comp]
    simp
  rw [hcomp]
  exact he

/-- Helper: interchange of `tsum` over `ι → α` and finite product over `ι` for absolutely summable
families in a Banach commutative ring (`ℝ` or `ℂ`). -/
private theorem tsum_prod_pi {α R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    {g : ι → α → R} (hg : ∀ i, Summable (fun a ↦ ‖g i a‖)) :
    (∑' f : ι → α, ∏ i : ι, g i (f i)) = ∏ i : ι, ∑' a : α, g i a := by
  classical
  let e := Fintype.equivFin ι
  let φ : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have h1 : (∑' f : ι → α, ∏ i : ι, g i (f i)) =
      ∑' f : Fin (Fintype.card ι) → α, ∏ k : Fin (Fintype.card ι), g (e.symm k) (f k) := by
    rw [← φ.tsum_eq]
    congr 1 with f
    simp only [φ, Equiv.arrowCongr_apply, Equiv.symm_symm]
    rw [← e.symm.prod_comp]
    simp
  rw [h1, ← e.symm.prod_comp (fun i ↦ ∑' a : α, g i a)]
  suffices ∀ (n : ℕ) (h : Fin n → α → R), (∀ k, Summable (fun a ↦ ‖h k a‖)) →
      (∑' f : Fin n → α, ∏ k : Fin n, h k (f k)) = ∏ k : Fin n, ∑' a : α, h k a by
    exact this (Fintype.card ι) (fun k ↦ g (e.symm k)) (fun k ↦ hg (e.symm k))
  intro n
  induction n with
  | zero =>
    intro _ _
    rw [tsum_fintype]
    simp
  | succ n ih =>
    intro h hh
    rw [← (finSuccProdEquiv α n).tsum_eq]
    have hsplit : ∀ p : α × (Fin n → α),
        ∏ k : Fin (n + 1), h k (finSuccProdEquiv α n p k) =
          h 0 p.1 * ∏ k : Fin n, h k.succ (p.2 k) := fun p ↦ by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hsplit]
    have htail : Summable (fun f : Fin n → α ↦ ∏ k : Fin n, h k.succ (f k)) :=
      summable_prod_fin n (fun k ↦ h k.succ) (fun k ↦ hh k.succ)
    have htail_norm : Summable (fun f : Fin n → α ↦ ‖∏ k : Fin n, h k.succ (f k)‖) := by
      have hreal := summable_prod_fin_real n (fun k a ↦ ‖h k.succ a‖)
        (fun _ _ ↦ norm_nonneg _) (fun k ↦ hh k.succ)
      exact hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun f ↦ norm_finset_prod_le _ _)
    have hmul_summ : Summable (fun p : α × (Fin n → α) ↦
        h 0 p.1 * ∏ k : Fin n, h k.succ (p.2 k)) := by
      refine Summable.of_norm ?_
      have hprod := (hh 0).mul_of_nonneg htail_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _)
    rw [hmul_summ.tsum_prod' (fun a ↦ htail.mul_left (h 0 a))]
    have h0_summ : Summable (h 0) := (hh 0).of_norm
    simp_rw [htail.tsum_mul_left, h0_summ.tsum_mul_right, ih (fun k ↦ h k.succ) (fun k ↦ hh k.succ),
      Fin.prod_univ_succ]

/-- 1D even integer $\nu$-sum (`main.tex:449`):
$\sum_{m \in \mathbb{Z}} z^{|2m|} = \frac{1 + z^2}{1 - z^2}$ for $|z| < 1$. -/
theorem tsum_pow_two_mul_natAbs {z : ℝ} (hz : |z| < 1) :
    (∑' m : ℤ, z ^ (2 * m).natAbs) = (1 + z ^ 2) / (1 - z ^ 2) := by
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg z]
  have h1 : Summable (fun n : ℕ ↦ (z ^ 2) ^ n) := summable_geometric_of_abs_lt_one hz2
  have h2 : Summable (fun n : ℕ ↦ (z ^ 2) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ (z ^ 2) ^ (n + 1)) = fun n ↦ z ^ 2 * (z ^ 2) ^ n :=
      funext fun n ↦ pow_succ' (z ^ 2) n
    rw [heq]; exact h1.mul_left (z ^ 2)
  rw [← intEquivNatSumNat.tsum_eq]
  have hL : ((fun c : ℕ ⊕ ℕ ↦ z ^ (2 * intEquivNatSumNat c).natAbs) ∘ Sum.inl) =
      fun n : ℕ ↦ (z ^ 2) ^ n := by
    funext n
    have : (2 * (n : ℤ)).natAbs = 2 * n := by omega
    simp only [Function.comp_apply, intEquivNatSumNat, Equiv.coe_fn_mk, Sum.elim_inl, this, pow_mul]
  have hR : ((fun c : ℕ ⊕ ℕ ↦ z ^ (2 * intEquivNatSumNat c).natAbs) ∘ Sum.inr) =
      fun n : ℕ ↦ (z ^ 2) ^ (n + 1) := by
    funext n
    have : (2 * (-((n + 1 : ℕ) : ℤ))).natAbs = 2 * (n + 1) := by omega
    simp only [Function.comp_apply, intEquivNatSumNat, Equiv.coe_fn_mk, Sum.elim_inr, this, pow_mul]
  rw [Summable.tsum_sum (hL.symm ▸ h1) (hR.symm ▸ h2)]
  change (∑' n : ℕ, ((fun c ↦ z ^ (2 * intEquivNatSumNat c).natAbs) ∘ Sum.inl) n) +
      (∑' n : ℕ, ((fun c ↦ z ^ (2 * intEquivNatSumNat c).natAbs) ∘ Sum.inr) n) = _
  rw [hL, hR, tsum_geometric_of_abs_lt_one hz2]
  have hgeom2 : (∑' n : ℕ, (z ^ 2) ^ (n + 1)) = z ^ 2 * (1 - z ^ 2)⁻¹ := by
    have heq : (fun n : ℕ ↦ (z ^ 2) ^ (n + 1)) = fun n ↦ z ^ 2 * (z ^ 2) ^ n :=
      funext fun n ↦ pow_succ' (z ^ 2) n
    rw [heq, tsum_mul_left, tsum_geometric_of_abs_lt_one hz2]
  rw [hgeom2]
  have hne : 1 - z ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hz]
  field_simp [hne]

/-- 1D odd integer $\nu$-sum (`main.tex:449`):
$\sum_{m \in \mathbb{Z}} z^{|2m + 1|} = \frac{2z}{1 - z^2}$ for $|z| < 1$. -/
theorem tsum_pow_two_mul_add_one_natAbs {z : ℝ} (hz : |z| < 1) :
    (∑' m : ℤ, z ^ (1 + 2 * m).natAbs) = 2 * z / (1 - z ^ 2) := by
  have hz2 : |z ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg z]
  have h1 : Summable (fun n : ℕ ↦ z * (z ^ 2) ^ n) :=
    (summable_geometric_of_abs_lt_one hz2).mul_left z
  rw [← intEquivNatSumNat.tsum_eq]
  have hL : ((fun c : ℕ ⊕ ℕ ↦ z ^ (1 + 2 * intEquivNatSumNat c).natAbs) ∘ Sum.inl) =
      fun n : ℕ ↦ z * (z ^ 2) ^ n := by
    funext n
    have : (1 + 2 * (n : ℤ)).natAbs = 1 + 2 * n := by omega
    simp only [Function.comp_apply, intEquivNatSumNat, Equiv.coe_fn_mk, Sum.elim_inl, this,
      pow_add, pow_one, pow_mul]
  have hR : ((fun c : ℕ ⊕ ℕ ↦ z ^ (1 + 2 * intEquivNatSumNat c).natAbs) ∘ Sum.inr) =
      fun n : ℕ ↦ z * (z ^ 2) ^ n := by
    funext n
    have : (1 + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs = 1 + 2 * n := by omega
    simp only [Function.comp_apply, intEquivNatSumNat, Equiv.coe_fn_mk, Sum.elim_inr, this,
      pow_add, pow_one, pow_mul]
  rw [Summable.tsum_sum (hL.symm ▸ h1) (hR.symm ▸ h1)]
  change (∑' n : ℕ, ((fun c ↦ z ^ (1 + 2 * intEquivNatSumNat c).natAbs) ∘ Sum.inl) n) +
      (∑' n : ℕ, ((fun c ↦ z ^ (1 + 2 * intEquivNatSumNat c).natAbs) ∘ Sum.inr) n) = _
  rw [hL, hR, tsum_mul_left, tsum_geometric_of_abs_lt_one hz2]
  have hne : 1 - z ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hz]
  field_simp [hne]
  ring

/-- Generic Construction A product-series factorization over a Banach commutative ring `R`:
for coordinate factors `g : ZMod 2 → ℤ → R` that are absolutely summable on `ℤ`,
$$\sum_{(c, m) \in C \times \mathbb{Z}^\iota} \prod_i g(c_i, m_i)
  = W_C\left(\sum_{m \in \mathbb{Z}} g(0, m),\; \sum_{m \in \mathbb{Z}} g(1, m)\right).$$ -/
private theorem tsum_constructionA_prod {R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] (C : TauCeti.LinearCode (ZMod 2) ι) (g : ZMod 2 → ℤ → R)
    (hg : ∀ b : ZMod 2, Summable (fun m : ℤ ↦ ‖g b m‖)) :
    (∑' p : C × (ι → ℤ), ∏ i : ι, g ((p.1 : ι → ZMod 2) i) (p.2 i)) =
      MvPolynomial.aeval ![∑' m : ℤ, g 0 m, ∑' m : ℤ, g 1 m]
        (C : Set (ι → ZMod 2)).weightEnumerator := by
  have hsumm_c : ∀ c : C,
      Summable (fun m : ι → ℤ ↦ ∏ i : ι, g ((c : ι → ZMod 2) i) (m i)) :=
    fun c ↦ summable_prod_pi (fun i ↦ hg ((c : ι → ZMod 2) i))
  have hsumm_norm_c : ∀ c : C,
      Summable (fun m : ι → ℤ ↦ ‖∏ i : ι, g ((c : ι → ZMod 2) i) (m i)‖) := fun c ↦ by
    have hreal : Summable (fun m : ι → ℤ ↦ ∏ i : ι, ‖g ((c : ι → ZMod 2) i) (m i)‖) :=
      summable_prod_pi (R := ℝ) (g := fun i m ↦ ‖g ((c : ι → ZMod 2) i) m‖) fun i ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          hg ((c : ι → ZMod 2) i)
    exact hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_finset_prod_le _ _)
  have hsumm_pair :
      Summable (fun p : C × (ι → ℤ) ↦ ∏ i : ι, g ((p.1 : ι → ZMod 2) i) (p.2 i)) :=
    Summable.of_norm <| (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hsumm_norm_c, Summable.of_finite⟩
  rw [hsumm_pair.tsum_prod' hsumm_c, aeval_weightEnumerator_eq_sum C]
  have hprod : ∀ c : ι → ZMod 2,
      (∏ i : ι, ∑' m : ℤ, g (c i) m) =
        (∑' m : ℤ, g 0 m) ^ (Fintype.card ι - hammingNorm c) *
          (∑' m : ℤ, g 1 m) ^ hammingNorm c := by
    intro c
    have hite : ∀ i : ι, (∑' m : ℤ, g (c i) m) =
        if c i = 0 then (∑' m : ℤ, g 0 m) else (∑' m : ℤ, g 1 m) := by
      intro i
      by_cases h0 : c i = 0
      · simp [h0]
      · have h1 : c i = 1 := by
          have hlt := ZMod.val_lt (c i)
          have hne : (c i).val ≠ 0 :=
            fun hv ↦ h0 (by rw [← ZMod.natCast_zmod_val (c i), hv]; rfl)
          have hv1 : (c i).val = 1 := by omega
          rw [← ZMod.natCast_zmod_val (c i), hv1]; rfl
        simp [h1]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard1 : #{i : ι | ¬c i = 0} = hammingNorm c := by
      rw [hammingNorm]
    have hcard0 : #{i : ι | c i = 0} = Fintype.card ι - hammingNorm c := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : ι ↦ c i = 0)
      simp only [Finset.card_univ] at htot
      omega
    rw [hcard0, hcard1]
  have hinner : ∀ c : C,
      (∑' m : ι → ℤ, ∏ i : ι, g ((c : ι → ZMod 2) i) (m i)) =
        (∑' m : ℤ, g 0 m) ^ (Fintype.card ι - hammingNorm (c : ι → ZMod 2)) *
          (∑' m : ℤ, g 1 m) ^ hammingNorm (c : ι → ZMod 2) := fun c ↦ by
    rw [tsum_prod_pi (fun i ↦ hg ((c : ι → ZMod 2) i)), hprod (c : ι → ZMod 2)]
  simp_rw [hinner]
  let f : (ι → ZMod 2) → R := fun c ↦
    (∑' m : ℤ, g 0 m) ^ (Fintype.card ι - hammingNorm c) * (∑' m : ℤ, g 1 m) ^ hammingNorm c
  change (∑' c : (C : Set (ι → ZMod 2)), f c) =
    ∑ c ∈ (C : Set (ι → ZMod 2)).toFinite.toFinset, f c
  rw [tsum_subtype (C : Set (ι → ZMod 2)) f]
  rw [tsum_eq_sum (s := (C : Set (ι → ZMod 2)).toFinite.toFinset)]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    exact Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hc) f
  · intro c hc
    exact Set.indicator_of_notMem (mt (Set.Finite.mem_toFinset _).mpr hc) f

/-- Intermediate identity in Lemma 4.4 (`main.tex:453`): for any binary linear code
$C \subseteq \mathbb{F}_2^\iota$ and any real $|z| < 1$,
$$\nu_{A(C)}(z) = W_C\left(\frac{1 + z^2}{1 - z^2}, \frac{2z}{1 - z^2}\right).$$ -/
theorem nuFunction_constructionA_eq_weightEnumerator
    (C : TauCeti.LinearCode (ZMod 2) ι) {z : ℝ} (hz : |z| < 1) :
    nuFunction (constructionA C : Set (EuclideanSpace ℝ ι)) z =
      MvPolynomial.aeval ![(1 + z ^ 2) / (1 - z ^ 2), 2 * z / (1 - z ^ 2)]
        (C : Set (ι → ZMod 2)).weightEnumerator := by
  let g : ZMod 2 → ℤ → ℝ := fun b m ↦ z ^ ((b.val : ℤ) + 2 * m).natAbs
  have hsumm1 : ∀ c : ZMod 2, Summable (fun m : ℤ ↦ ‖g c m‖) := by
    intro c
    have hsplit_eq : (fun m : ℤ ↦ ‖g c m‖) =
        fun m : ℤ ↦ |z| ^ ((c.val : ℤ) + 2 * m).natAbs := by
      funext m; simp [g]
    rw [hsplit_eq, ← intEquivNatSumNat.summable_iff]
    refine Summable.sum _ ?_ ?_
    · have hbound : Summable (fun n : ℕ ↦ (|z| ^ 2) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by nlinarith [abs_nonneg z])
      refine hbound.of_nonneg_of_le (fun _ ↦ pow_nonneg (abs_nonneg z) _) fun n ↦ ?_
      change |z| ^ ((c.val : ℤ) + 2 * (n : ℤ)).natAbs ≤ (|z| ^ 2) ^ n
      rw [← pow_mul]
      have hge : 2 * n ≤ ((c.val : ℤ) + 2 * (n : ℤ)).natAbs := by omega
      exact pow_le_pow_of_le_one (abs_nonneg z) hz.le hge
    · have hbound : Summable (fun n : ℕ ↦ (|z| ^ 2) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by nlinarith [abs_nonneg z])
      refine hbound.of_nonneg_of_le (fun _ ↦ pow_nonneg (abs_nonneg z) _) fun n ↦ ?_
      change |z| ^ ((c.val : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs ≤ (|z| ^ 2) ^ n
      rw [← pow_mul]
      have hlt : c.val < 2 := ZMod.val_lt c
      have hge : 2 * n ≤ ((c.val : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs := by omega
      exact pow_le_pow_of_le_one (abs_nonneg z) hz.le hge
  rw [nuFunction, ← (constructionAEquiv C).symm.tsum_eq]
  have hterm : ∀ p : C × (ι → ℤ),
      z ^ l1Norm ((constructionAEquiv C).symm p : EuclideanSpace ℝ ι) =
        ∏ i : ι, g ((p.1 : ι → ZMod 2) i) (p.2 i) := by
    rintro ⟨c, m⟩
    have hl : l1Norm ((constructionAEquiv C).symm (c, m) : EuclideanSpace ℝ ι) =
        ((∑ i : ι, ((((c : ι → ZMod 2) i).val : ℤ) + 2 * m i).natAbs : ℕ) : ℝ) := by
      rw [constructionAEquiv_symm_val, l1Norm, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have habs : |((((c : ι → ZMod 2) i).val + 2 * m i : ℤ) : ℝ)| =
          ((((((c : ι → ZMod 2) i).val : ℤ) + 2 * m i).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      simpa only [WithLp.ofLp_toLp] using habs
    rw [hl, Real.rpow_natCast, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [tsum_constructionA_prod C g hsumm1]
  have hg0 : (∑' m : ℤ, g 0 m) = (1 + z ^ 2) / (1 - z ^ 2) := by
    simp only [g, ZMod.val_zero, Nat.cast_zero, zero_add]
    exact tsum_pow_two_mul_natAbs hz
  have hg1 : (∑' m : ℤ, g 1 m) = 2 * z / (1 - z ^ 2) := by
    simp only [g, ZMod.val_one, Nat.cast_one]
    exact tsum_pow_two_mul_add_one_natAbs hz
  rw [hg0, hg1]

/-- **Lemma 4.4** (`main.tex:419-423`): for any binary linear code $C \subseteq \mathbb{F}_2^\iota$
and any real parameter $\alpha \in \mathbb{R}$,
$$\nu_{A(C)}\left(\tanh\frac{\alpha}{2}\right) = W_C(\cosh \alpha, \sinh \alpha).$$ -/
theorem nuFunction_constructionA_tanh_half
    (C : TauCeti.LinearCode (ZMod 2) ι) (α : ℝ) :
    nuFunction (constructionA C : Set (EuclideanSpace ℝ ι)) (Real.tanh (α / 2)) =
      MvPolynomial.aeval ![Real.cosh α, Real.sinh α]
        (C : Set (ι → ZMod 2)).weightEnumerator := by
  have htanh_abs : |Real.tanh (α / 2)| < 1 := by
    rw [abs_lt]
    refine ⟨?_, Real.tanh_lt_one (α / 2)⟩
    have h := Real.tanh_lt_one (-(α / 2))
    rw [Real.tanh_neg] at h
    linarith
  rw [nuFunction_constructionA_eq_weightEnumerator C htanh_abs]
  have hsum_pos : 0 < Real.exp (α / 2) + Real.exp (-(α / 2)) := by positivity
  have h2a : Real.exp α = Real.exp (α / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h2na : Real.exp (-α) = Real.exp (-(α / 2)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (α / 2) * Real.exp (-(α / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff4 : (Real.exp (α / 2) + Real.exp (-(α / 2))) ^ 2 -
      (Real.exp (α / 2) - Real.exp (-(α / 2))) ^ 2 = 4 := by nlinarith [hmul]
  have hden_ne : 1 - Real.tanh (α / 2) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp htanh_abs]
  have hcosh : (1 + Real.tanh (α / 2) ^ 2) / (1 - Real.tanh (α / 2) ^ 2) = Real.cosh α := by
    rw [div_eq_iff hden_ne, Real.tanh_eq, Real.cosh_eq, h2a, h2na]
    field_simp [hsum_pos.ne']
    nlinarith [hdiff4, hmul]
  have hsinh : 2 * Real.tanh (α / 2) / (1 - Real.tanh (α / 2) ^ 2) = Real.sinh α := by
    rw [div_eq_iff hden_ne, Real.tanh_eq, Real.sinh_eq, h2a, h2na]
    field_simp [hsum_pos.ne']
    nlinarith [hdiff4, hmul]
  rw [hcosh, hsinh]

/-- Classical one-dimensional theta function
$\theta_3(e^{\pi i \tau}) = \sum_{m \in \mathbb{Z}} e^{\pi i \tau m^2}$ (`main.tex:116`). -/
def thetaThree (τ : ℂ) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * τ * ((m : ℂ) ^ 2))

/-- Classical one-dimensional shifted theta function
$\theta_2(e^{\pi i \tau}) = \sum_{m \in \mathbb{Z}} e^{\pi i \tau (m + 1/2)^2}$
(`main.tex:116`). -/
def thetaTwo (τ : ℂ) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * τ * (((m : ℂ) + 1 / 2) ^ 2))

/-- Eq. (1.7) (`main.tex:134`): the lattice theta function of Construction A satisfies
$$\theta_{A(C)}(e^{\pi i \tau}) = W_C(\theta_3(e^{4\pi i \tau}), \theta_2(e^{4\pi i \tau}))$$
for all $\tau \in \mathbb{C}$ with $\mathrm{Im}(\tau) > 0$. -/
theorem theta_constructionA_eq_weightEnumerator
    (C : TauCeti.LinearCode (ZMod 2) ι) {τ : ℂ} (hτ : 0 < τ.im) :
    latticeTheta (constructionA C) τ =
      MvPolynomial.aeval ![thetaThree (4 * τ), thetaTwo (4 * τ)]
        (C : Set (ι → ZMod 2)).weightEnumerator := by
  let g : ZMod 2 → ℤ → ℂ := fun b m ↦
    Complex.exp (Real.pi * Complex.I * τ * ((((b.val : ℤ) + 2 * m : ℤ) : ℂ) ^ 2))
  have hsumm1 : ∀ c : ZMod 2, Summable (fun m : ℤ ↦ ‖g c m‖) := by
    intro c
    let r : ℝ := Real.exp (-(Real.pi * τ.im))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hτ])
    have hnorm : ∀ m : ℤ,
        ‖g c m‖ = r ^ ((((c.val : ℤ) + 2 * m).natAbs) ^ 2) := by
      intro m
      dsimp only [g]
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      have hre : (Real.pi * Complex.I * τ * ((((c.val : ℤ) + 2 * m : ℤ) : ℂ) ^ 2)).re =
          -(Real.pi * τ.im) * ((((c.val : ℤ) + 2 * m : ℤ) : ℝ) ^ 2) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, sq]
        have hcast : ∀ a : ℤ, (a : ℂ).re = (a : ℝ) ∧ (a : ℂ).im = 0 := fun a ↦ by simp
        simp only [(hcast _).1, (hcast _).2]
        ring
      rw [hre]
      have hnat : ((((c.val : ℤ) + 2 * m).natAbs ^ 2 : ℕ) : ℝ) =
          (((c.val : ℤ) + 2 * m : ℤ) : ℝ) ^ 2 := by
        rw [Nat.cast_pow]
        have habs : (((c.val : ℤ) + 2 * m).natAbs : ℝ) = |(((c.val : ℤ) + 2 * m : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs, sq_abs]
      rw [hnat]
      ring
    simp_rw [hnorm]
    rw [← intEquivNatSumNat.summable_iff]
    refine Summable.sum _ ?_ ?_
    · refine (summable_geometric_of_lt_one hr_pos.le hr_lt).of_nonneg_of_le
        (fun _ ↦ pow_nonneg hr_pos.le _) fun n ↦ ?_
      change r ^ (((c.val : ℤ) + 2 * (n : ℤ)).natAbs ^ 2) ≤ r ^ n
      have hge : n ≤ (((c.val : ℤ) + 2 * (n : ℤ)).natAbs) ^ 2 := by
        have h1 : n ≤ ((c.val : ℤ) + 2 * (n : ℤ)).natAbs := by omega
        exact h1.trans (Nat.le_self_pow (by norm_num) _)
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hge
    · refine (summable_geometric_of_lt_one hr_pos.le hr_lt).of_nonneg_of_le
        (fun _ ↦ pow_nonneg hr_pos.le _) fun n ↦ ?_
      change r ^ (((c.val : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs ^ 2) ≤ r ^ n
      have hlt : c.val < 2 := ZMod.val_lt c
      have hge : n ≤ (((c.val : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs) ^ 2 := by
        have h1 : n ≤ ((c.val : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ))).natAbs := by omega
        exact h1.trans (Nat.le_self_pow (by norm_num) _)
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hge
  rw [latticeTheta_eq_tsum]
  change (∑' x : (constructionA C : Set (EuclideanSpace ℝ ι)),
      Complex.exp (Real.pi * Complex.I * τ * ((‖(x : EuclideanSpace ℝ ι)‖ ^ 2 : ℝ) : ℂ))) = _
  rw [← (constructionAEquiv C).symm.tsum_eq]
  have hterm : ∀ p : C × (ι → ℤ),
      Complex.exp (Real.pi * Complex.I * τ *
          ((‖((constructionAEquiv C).symm p : EuclideanSpace ℝ ι)‖ ^ 2 : ℝ) : ℂ)) =
        ∏ i : ι, g ((p.1 : ι → ZMod 2) i) (p.2 i) := by
    rintro ⟨c, m⟩
    dsimp only [g]
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [constructionAEquiv_symm_val, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs]
    rw [← Complex.ofReal_pow, sq_abs]
    push_cast
    rfl
  simp_rw [hterm]
  rw [tsum_constructionA_prod C g hsumm1]
  have hg0 : (∑' m : ℤ, g 0 m) = thetaThree (4 * τ) := by
    simp only [g, ZMod.val_zero, Nat.cast_zero, zero_add, thetaThree]
    congr 1 with m; congr 1; push_cast; ring
  have hg1 : (∑' m : ℤ, g 1 m) = thetaTwo (4 * τ) := by
    simp only [g, ZMod.val_one, Nat.cast_one, thetaTwo]
    congr 1 with m; congr 1; push_cast; ring
  rw [hg0, hg1]

/-! ### Lemma 4.5: Covolume (Determinant) of Construction A (`main.tex:466-488`) -/

private noncomputable def intCoord (x : intLattice ι) : ι → ℤ :=
  (mem_intLattice.mp x.2).choose

private theorem intCoord_spec (x : intLattice ι) (i : ι) :
    (intCoord x i : ℝ) = x.1.ofLp i := by
  have h := congrFun (congrArg WithLp.ofLp (mem_intLattice.mp x.2).choose_spec) i
  exact h.symm

/-- **Lemma 4.5** (`main.tex:466-470`): for any binary linear code $C \subseteq \mathbb{F}_2^\iota$,
$$|C| \det(A(C)) = 2^n.$$ -/
theorem card_mul_covolume_constructionA (C : TauCeti.LinearCode (ZMod 2) ι) :
    (Nat.card C : ℝ) * ZLattice.covolume (constructionA C) = (2 : ℝ) ^ Fintype.card ι := by
  classical
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex'
    (constructionA C) (intLattice ι) (constructionA_le_intLattice C)
  rw [covolume_intLattice, div_one] at hrel
  -- Construct the surjective homomorphism `σ : intLattice ι →+ (ι → ZMod 2)` (`main.tex:472-478`).
  let σ : (intLattice ι) →+ (ι → ZMod 2) :=
    { toFun := fun x i ↦ (intCoord x i : ZMod 2)
      map_zero' := by
        ext i
        have hz : intCoord (0 : intLattice ι) i = 0 :=
          Int.cast_injective (α := ℝ) (by simpa using intCoord_spec (0 : intLattice ι) i)
        simp [hz]
      map_add' := fun x y ↦ by
        ext i
        have hadd : intCoord (x + y) i = intCoord x i + intCoord y i := by
          apply Int.cast_injective (α := ℝ)
          push_cast
          rw [intCoord_spec (x + y) i, intCoord_spec x i, intCoord_spec y i]
          rfl
        simp [hadd] }
  have hsurj : Function.Surjective σ := by
    intro c
    let z : ι → ℤ := fun i ↦ ((c i).val : ℤ)
    let x : intLattice ι := ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), mem_intLattice.mpr ⟨z, rfl⟩⟩
    refine ⟨x, ?_⟩
    ext i
    have heq : intCoord x i = z i :=
      Int.cast_injective (α := ℝ) (by simpa [x] using intCoord_spec x i)
    simp [σ, heq, z]
  have hpre : C.toAddSubgroup.comap σ =
      (constructionA C).toAddSubgroup.addSubgroupOf (intLattice ι).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]
    change (fun i ↦ (intCoord x i : ZMod 2)) ∈ C ↔ x.1 ∈ constructionA C
    have hx_eq : x.1 = WithLp.toLp 2 (fun i ↦ (intCoord x i : ℝ)) := by
      ext i; exact (intCoord_spec x i).symm
    constructor
    · intro hx
      exact ⟨intCoord x, hx, hx_eq⟩
    · rintro ⟨w, hw, hwx⟩
      have heq : intCoord x = w := funext fun i ↦ by
        have h1 := intCoord_spec x i
        have h2 := congrFun (congrArg WithLp.ofLp hwx) i
        exact Int.cast_injective (h1.trans h2)
      rwa [heq]
  have hidx : (constructionA C).toAddSubgroup.relIndex (intLattice ι).toAddSubgroup =
      C.toAddSubgroup.index := by
    rw [AddSubgroup.relIndex, ← hpre, AddSubgroup.index_comap_of_surjective _ hsurj]
  have hlag := AddSubgroup.index_mul_card C.toAddSubgroup
  have hcard_tot : Nat.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [hrel, hidx]
  have hmul_nat : Nat.card C * C.toAddSubgroup.index = 2 ^ Fintype.card ι := by
    rw [mul_comm, ← hcard_tot]
    exact hlag
  exact_mod_cast hmul_nat

/-! ### Lemma 4.6 and Theorem 3 (Solé's Conjecture 1, `main.tex:388-392, 490-591`) -/

private theorem real_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Positivity and symmetry of the dual hyperbolic parameters (`main.tex:394, 496`):
if $e^{-2\beta} = \tanh \alpha$, then $\alpha > 0$, $\beta > 0$, and $e^{-2\alpha} = \tanh \beta$.
-/
theorem params_of_exp_neg_two_mul_eq_tanh {α β : ℝ}
    (hαβ : Real.exp (-2 * β) = Real.tanh α) :
    0 < α ∧ 0 < β ∧ Real.exp (-2 * α) = Real.tanh β := by
  have hα_pos : 0 < α := by
    have ht_pos : 0 < Real.tanh α := hαβ ▸ Real.exp_pos (-2 * β)
    rw [Real.tanh_eq] at ht_pos
    have hden : 0 < Real.exp α + Real.exp (-α) := by positivity
    have hnum : 0 < Real.exp α - Real.exp (-α) := (div_pos_iff_of_pos_right hden).mp ht_pos
    have hlt : Real.exp (-α) < Real.exp α := by linarith
    have : -α < α := Real.exp_lt_exp.mp hlt
    linarith
  have hβ_pos : 0 < β := by
    have ht_lt : Real.exp (-2 * β) < 1 := hαβ ▸ Real.tanh_lt_one α
    have : -2 * β < 0 := Real.exp_lt_one_iff.mp ht_lt
    linarith
  have hsymm : Real.exp (-2 * α) = Real.tanh β := by
    have htanh_exp : ∀ t : ℝ, Real.tanh t = (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
      intro t
      rw [Real.tanh_eq]
      have hpos1 : 0 < Real.exp t + Real.exp (-t) := by positivity
      have hpos2 : 0 < 1 + Real.exp (-2 * t) := by positivity
      rw [div_eq_div_iff hpos1.ne' hpos2.ne']
      have he : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [he]
    rw [htanh_exp α] at hαβ
    rw [htanh_exp β, hαβ]
    have hpos : 0 < 1 + Real.exp (-2 * α) := by positivity
    field_simp [hpos.ne']
    ring
  exact ⟨hα_pos, hβ_pos, hsymm⟩

/-- **Lemma 4.6** (`main.tex:490-494`): for any binary linear code $C \subseteq \mathbb{F}_2^\iota$
and real parameters $\alpha, \beta$ satisfying $e^{-2\beta} = \tanh \alpha$,
$$\det(A(C)) \left(\frac{\sinh(2\beta)}{2}\right)^{n/2}
  \left(\frac{\cosh \alpha}{\cosh \beta}\right)^n = \frac{1}{|C|} (1 + \tanh \beta)^n.$$ -/
theorem lemma_4_6 (C : TauCeti.LinearCode (ZMod 2) ι) {α β : ℝ}
    (hαβ : Real.exp (-2 * β) = Real.tanh α) :
    ZLattice.covolume (constructionA C) *
        (Real.sinh (2 * β) / 2) ^ ((Fintype.card ι : ℝ) / 2) *
        (Real.cosh α / Real.cosh β) ^ Fintype.card ι =
      (Nat.card C : ℝ)⁻¹ * (1 + Real.tanh β) ^ Fintype.card ι := by
  obtain ⟨_, hβ_pos, hsymm⟩ := params_of_exp_neg_two_mul_eq_tanh hαβ
  have hsinhβ_pos : 0 < Real.sinh β := real_sinh_pos hβ_pos
  have hcoshβ_pos : 0 < Real.cosh β := Real.cosh_pos β
  have hsinh2β_eq : Real.sinh (2 * β) = 2 * Real.sinh β * Real.cosh β := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (2 * β) = Real.exp β ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(2 * β)) = Real.exp (-β) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  have hsinh2β_pos : 0 < Real.sinh (2 * β) := by rw [hsinh2β_eq]; positivity
  -- Step 1 (`main.tex:498-509`): `2 * sinh (2 β) * (cosh α / cosh β)^2 = (1 + tanh β)^2`.
  have hsq_id : 2 * Real.sinh (2 * β) * (Real.cosh α / Real.cosh β) ^ 2 =
      (1 + Real.tanh β) ^ 2 := by
    have hcosh2 : Real.cosh α ^ 2 = (Real.cosh β + Real.sinh β) ^ 2 / (2 * Real.sinh (2 * β)) := by
      have he_inv : Real.exp (2 * α) = (Real.tanh β)⁻¹ := by
        rw [← hsymm, ← Real.exp_neg]; congr 1; ring
      have hcosh_sq : Real.cosh α ^ 2 = (Real.exp (2 * α) + Real.exp (-2 * α) + 2) / 4 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp α ^ 2 = Real.exp (2 * α) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-α) ^ 2 = Real.exp (-2 * α) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : Real.exp α * Real.exp (-α) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [h1, h2, h3]
      rw [hcosh_sq, he_inv, hsymm, Real.tanh_eq_sinh_div_cosh, hsinh2β_eq]
      field_simp [hsinhβ_pos.ne', hcoshβ_pos.ne']
      ring
    rw [div_pow, hcosh2, Real.tanh_eq_sinh_div_cosh]
    field_simp [hsinh2β_pos.ne', hcoshβ_pos.ne']
  -- Step 2: Take square roots (both sides are positive) and raise to power `n` (`main.tex:513`).
  have h1_tanh_pos : 0 < 1 + Real.tanh β := by
    have : 0 < Real.tanh β := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
    linarith
  have hroot : (2 * Real.sinh (2 * β)) ^ (1 / 2 : ℝ) * (Real.cosh α / Real.cosh β) =
      1 + Real.tanh β := by
    have hsq_lhs : ((2 * Real.sinh (2 * β)) ^ (1 / 2 : ℝ) * (Real.cosh α / Real.cosh β)) ^ 2 =
        (1 + Real.tanh β) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * Real.sinh (2 * β)) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
        Real.rpow_one]
      exact hsq_id
    nlinarith [sq_eq_sq₀ (by positivity : 0 ≤ (2 * Real.sinh (2 * β)) ^ (1 / 2 : ℝ) *
      (Real.cosh α / Real.cosh β)) h1_tanh_pos.le |>.mp hsq_lhs]
  have hpow_n :
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
          (Real.sinh (2 * β)) ^ ((Fintype.card ι : ℝ) / 2) *
          (Real.cosh α / Real.cosh β) ^ Fintype.card ι =
        (1 + Real.tanh β) ^ Fintype.card ι := by
    have h := congrArg (· ^ Fintype.card ι) hroot
    rw [mul_pow, ← Real.rpow_natCast ((2 * Real.sinh (2 * β)) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / 2 by ring,
      Real.mul_rpow (by positivity) hsinh2β_pos.le] at h
    exact h
  -- Step 3: Substitute Lemma 4.5 (`|C| * covolume A(C) = 2^n`, `main.tex:515-522`).
  have h45 := card_mul_covolume_constructionA C
  have hcard_ne : (Nat.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcov : ZLattice.covolume (constructionA C) =
      (Nat.card C : ℝ)⁻¹ * (2 : ℝ) ^ Fintype.card ι := by
    field_simp [hcard_ne]
    linarith [h45]
  rw [hcov, Real.div_rpow hsinh2β_pos.le (by positivity : (0 : ℝ) ≤ 2)]
  have h2pow : (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) =
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (Fintype.card ι), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc
    (Nat.card C : ℝ)⁻¹ * (2 : ℝ) ^ Fintype.card ι *
        (Real.sinh (2 * β) ^ ((Fintype.card ι : ℝ) / 2) / (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
        (Real.cosh α / Real.cosh β) ^ Fintype.card ι
        = (Nat.card C : ℝ)⁻¹ *
            ((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
              Real.sinh (2 * β) ^ ((Fintype.card ι : ℝ) / 2) *
              (Real.cosh α / Real.cosh β) ^ Fintype.card ι) := by ring
    _ = (Nat.card C : ℝ)⁻¹ *
          ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
            Real.sinh (2 * β) ^ ((Fintype.card ι : ℝ) / 2) *
            (Real.cosh α / Real.cosh β) ^ Fintype.card ι) := by rw [h2pow]
    _ = (Nat.card C : ℝ)⁻¹ * (1 + Real.tanh β) ^ Fintype.card ι := by rw [hpow_n]

/-- **Theorem 3** (`main.tex:388-392`, Eq. 1.8, resolving Conjecture 1 of Solé 1995):
for any binary linear code $C \subseteq \mathbb{F}_2^\iota$, $\Lambda = A(C)$, and real parameters
$\alpha, \beta$ satisfying $e^{-2\beta} = \tanh \alpha$,
$$2^{n/2} \nu_{\Lambda^*}\left(\tanh^2\left(\frac{\beta}{2}\right)\right) =
  \det(\Lambda) (\sinh(2\beta))^{n/2} \nu_\Lambda\left(\tanh\frac{\alpha}{2}\right).$$ -/
theorem theorem_3 (C : TauCeti.LinearCode (ZMod 2) ι) {α β : ℝ}
    (hαβ : Real.exp (-2 * β) = Real.tanh α) :
    (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
        nuFunction (dualLattice (constructionA C) : Set (EuclideanSpace ℝ ι))
          (Real.tanh (β / 2) ^ 2) =
      ZLattice.covolume (constructionA C) *
        (Real.sinh (2 * β)) ^ ((Fintype.card ι : ℝ) / 2) *
        nuFunction (constructionA C : Set (EuclideanSpace ℝ ι))
          (Real.tanh (α / 2)) := by
  obtain ⟨_, hβ_pos, _⟩ := params_of_exp_neg_two_mul_eq_tanh hαβ
  have htanh_half_nonneg : 0 ≤ Real.tanh (β / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (real_sinh_pos (by linarith)).le (Real.cosh_pos _).le
  have hcoshβ_pos : 0 < Real.cosh β := Real.cosh_pos β
  have hsinh2β_pos : 0 < Real.sinh (2 * β) := real_sinh_pos (by linarith)
  -- Step 1 (Eqs. 4.1–4.4, `main.tex:530-545`): reduce `ν_{A(C)*}(tanh²(β/2))` to `W_{C⊥}`.
  have h2dual :
      ((2 : ℝ) • dualLattice (constructionA C) : Submodule ℤ (EuclideanSpace ℝ ι)) =
        constructionA C.euclideanDual := by
    rw [dualLattice_constructionA C]
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [smul_smul] using hy
    · intro hx
      exact ⟨(1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, by simp [smul_smul]⟩
  have h44_dual :
      nuFunction (dualLattice (constructionA C) : Set (EuclideanSpace ℝ ι))
          (Real.tanh (β / 2) ^ 2) =
        MvPolynomial.aeval ![Real.cosh β, Real.sinh β]
          (C.euclideanDual : Set (ι → ZMod 2)).weightEnumerator := by
    rw [← nuFunction_two_smul (dualLattice (constructionA C)) htanh_half_nonneg, h2dual,
      nuFunction_constructionA_tanh_half C.euclideanDual β]
  have h44_primal :
      nuFunction (constructionA C : Set (EuclideanSpace ℝ ι)) (Real.tanh (α / 2)) =
        MvPolynomial.aeval ![Real.cosh α, Real.sinh α]
          (C : Set (ι → ZMod 2)).weightEnumerator :=
    nuFunction_constructionA_tanh_half C α
  -- Step 2 (`main.tex:556-565`): rewrite homogeneous weight enumerators as `(cosh)^n * W(tanh)`.
  have hhom_to_uni : ∀ (D : TauCeti.LinearCode (ZMod 2) ι) (t : ℝ),
      MvPolynomial.aeval ![Real.cosh t, Real.sinh t] (D : Set (ι → ZMod 2)).weightEnumerator =
        Real.cosh t ^ Fintype.card ι * univariateWeightEnumerator D (Real.tanh t) := by
    intro D t
    rw [aeval_weightEnumerator_eq_sum D, univariateWeightEnumerator_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hw : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
    have hcpos : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hpow : Real.cosh t ^ Fintype.card ι =
        Real.cosh t ^ (Fintype.card ι - hammingNorm c) * Real.cosh t ^ hammingNorm c := by
      rw [← pow_add, Nat.sub_add_cancel hw]
    rw [hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hcpos)]
  -- Step 3 (Eq. 4.7, `main.tex:574-585`): apply binary MacWilliams identity (Eq. 1.1) at `tanh β`.
  have h1_tanh_pos : 0 < 1 + Real.tanh β := by
    have : 0 < Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (real_sinh_pos hβ_pos) hcoshβ_pos
    linarith
  have h1_tanh_ne : 1 + ((Fintype.card (ZMod 2) : ℝ) - 1) * Real.tanh β ≠ 0 := by
    rw [ZMod.card]
    norm_num
    exact h1_tanh_pos.ne'
  have hratio : (1 - Real.tanh β) / (1 + Real.tanh β) = Real.tanh α := by
    rw [← hαβ, div_eq_iff h1_tanh_pos.ne', Real.tanh_eq]
    have hsum : 0 < Real.exp β + Real.exp (-β) := by positivity
    have hmul : Real.exp β * Real.exp (-2 * β) = Real.exp (-β) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) *
        (Real.exp β + Real.exp (-β)) = Real.exp β - Real.exp (-β) :=
      div_mul_cancel₀ _ hsum.ne'
    apply mul_right_cancel₀ hsum.ne'
    rw [sub_mul, one_mul, hmul2, mul_assoc, add_mul, one_mul, hmul2]
    nlinarith [hmul]
  have h47 :
      univariateWeightEnumerator C.euclideanDual (Real.tanh β) =
        (Nat.card C : ℝ)⁻¹ * (1 + Real.tanh β) ^ Fintype.card ι *
          univariateWeightEnumerator C (Real.tanh α) := by
    have hmw := macWilliams_univariate (K := ℝ) C h1_tanh_ne
    simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hmw
    rw [hmw, hratio, mul_assoc]
  -- Step 4 (Eqs. 4.6 & 4.8, `main.tex:586-591`): combine with Lemma 4.6 and clear `2^(n/2)`.
  have h46 := lemma_4_6 C hαβ
  have h45_eq :
      MvPolynomial.aeval ![Real.cosh β, Real.sinh β]
          (C.euclideanDual : Set (ι → ZMod 2)).weightEnumerator =
        ZLattice.covolume (constructionA C) *
          (Real.sinh (2 * β) / 2) ^ ((Fintype.card ι : ℝ) / 2) *
          MvPolynomial.aeval ![Real.cosh α, Real.sinh α]
            (C : Set (ι → ZMod 2)).weightEnumerator := by
    rw [hhom_to_uni C.euclideanDual β, hhom_to_uni C α, h47, ← h46, div_pow]
    have hcne : Real.cosh β ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hcoshβ_pos.ne'
    field_simp [hcne]
  rw [h44_dual, h44_primal, h45_eq, Real.div_rpow hsinh2β_pos.le (by positivity : (0 : ℝ) ≤ 2)]
  have h2ne : (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [h2ne]

end FiniteIndex

end Papers.arxiv_2407_20874
