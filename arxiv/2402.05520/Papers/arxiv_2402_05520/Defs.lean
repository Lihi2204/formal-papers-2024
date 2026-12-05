module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Katrine von Bornemann
   Hjelmborg, Frederic Latremoliere, "Domains of quantum metrics on AF algebras",
   arXiv:2402.05520, https://arxiv.org/abs/2402.05520. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Inclusion.ConditionalExpectation
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm
public import PaperLib.Analysis.OperatorAlgebras.QuantumMetric.CompactQuantumMetric
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Section 1 Definitions: State Spaces, Compact Quantum Metric Spaces, Conditional Expectations,
and AF Lip-Seminorms

This module formalizes Section 1 of *Domains of quantum metrics on AF algebras*
(`arXiv:2402.05520`, `main3.tex:200-258`) by Konrad Aguilar, Katrine von Bornemann Hjelmborg,
and Frédéric Latrémolière on canonical shared carriers (`CStarAlgebra`, `TauCeti.stateSpace`,
`CStarAlgebra.ExtendedLipSeminorm`, `TauCeti.CStarConditionalExpectation`):

* **Definition 1.1 (`\label{d:Statespace}`, `main3.tex:210-212`)**:
  `mem_stateSpace_iff_positive_and_map_one`, `weakDualOfPositiveLinearMap`, and
  `IsTracialState_mem_stateSpace` connecting the state space $S(A) = \mathrm{TauCeti.stateSpace}\ A$
  of a unital $C^*$-algebra $A$ to positive unital linear functionals $\varphi : A \to \mathbb{C}$
  with $\varphi(1_A) = 1$.
* **Definition 1.2 (`\label{d:Comquametspa}`, `main3.tex:217-227`)**:
  `selfAdjointDomain`, `dense_selfAdjointDomain_iff`, `IsClosedLSeminorm`, and
  `mongeKantorovichEDist_eq_sSup_selfAdjointDomain` characterizing a compact quantum metric space
  $(A, L)$ via its norm-dense self-adjoint domain $\mathrm{dom}(L) \subseteq \mathfrak{sa}(A)$,
  scalar kernel $\{a \in \mathrm{dom}(L) : L(a) = 0\} = \mathbb{R} 1_A$, Monge–Kantorovich metric
  $mk_L$ metrizing the weak$^*$ topology on $S(A)$, and norm-closed unit ball
  $\{a \in \mathrm{dom}(L) : L(a) \le 1\}$.
* **Definition 1.3 (`\label{d:cond-exp}`, `main3.tex:230-234`)**:
  `conditionalExpectation_idempotent`, `conditionalExpectation_norm_le`,
  `conditionalExpectation_bimodule`, `conditionalExpectation_isFaithful_iff`, and tower
  compatibility `expectation_comp_eq_of_le` for $\tau$-preserving conditional expectations.
* **AF Lip-seminorm construction (`\label{t:af-lip}`, `main3.tex:238-258`)**:
  `afLipSeminorm` and `afStageLipSeminorm` defining
  $L_\beta(a) = \sup_{n \in \mathbb{N}} \|a - E_n(a)\|_A / \beta(n)$ as an
  `ExtendedLipSeminorm A` and its restriction to each finite-dimensional stage $A_n$, together
  with unit-ball closure and stage contraction lemmas.
-/

public section

open scoped ENNReal NNReal ComplexOrder ComplexStarModule PaperLib.CStarAlgebra.Inclusion

namespace Papers.arxiv_2402_05520

/-! ### Definition 1.1: State space of a unital C*-algebra -/

section StateSpace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Definition 1.1 (`\label{d:Statespace}`, `main3.tex:210-212`)**: The state space $S(A)$ of a
unital $C^*$-algebra $A$ (`TauCeti.stateSpace A`) consists of the continuous linear functionals
$\varphi : A \to \mathbb{C}$ that are positive ($\varphi(a) \ge 0$ for all $a \ge 0$) and map the
unit $1_A$ to $1$. -/
theorem mem_stateSpace_iff_positive_and_map_one (φ : WeakDual ℂ A) :
    φ ∈ TauCeti.stateSpace A ↔ (∀ a : A, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1 :=
  TauCeti.mem_stateSpace_iff_map_one

/-- Every positive linear functional $\tau : A \to_{\mathrm{p}}[\mathbb{C}] \mathbb{C}$ on a
unital $C^*$-algebra $A$ is continuous and induces an element of `WeakDual ℂ A`. -/
noncomputable def weakDualOfPositiveLinearMap (τ : A →ₚ[ℂ] ℂ) : WeakDual ℂ A :=
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)

/-- Evaluating `weakDualOfPositiveLinearMap τ` at `a : A` agrees with `τ a`. -/
@[simp, grind =]
theorem weakDualOfPositiveLinearMap_apply (τ : A →ₚ[ℂ] ℂ) (a : A) :
    weakDualOfPositiveLinearMap τ a = τ a := by
  rfl

/-- If a positive linear functional $\tau : A \to_{\mathrm{p}}[\mathbb{C}] \mathbb{C}$ satisfies
$\tau(1_A) = 1$ (in particular, if $\tau$ is a tracial state), then `weakDualOfPositiveLinearMap τ`
belongs to the state space `TauCeti.stateSpace A`. -/
theorem weakDualOfPositiveLinearMap_mem_stateSpace {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) :
    weakDualOfPositiveLinearMap τ ∈ TauCeti.stateSpace A := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  exact ⟨fun a ha ↦ map_nonneg τ ha, hτ1⟩

/-- A tracial state $\tau : A \to_{\mathrm{p}}[\mathbb{C}] \mathbb{C}$ belongs to
`TauCeti.stateSpace A` when viewed as a weak-$*$ functional. -/
theorem IsTracialState_mem_stateSpace {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    weakDualOfPositiveLinearMap τ ∈ TauCeti.stateSpace A :=
  weakDualOfPositiveLinearMap_mem_stateSpace hτ.map_one

end StateSpace

/-! ### Definition 1.2: Compact quantum metric spaces and L-seminorms -/

section CompactQuantumMetric

variable {A : Type*} [CStarAlgebra A]

/-- The **self-adjoint domain** $\mathrm{dom}(L) = \{a \in \mathfrak{sa}(A) : L(a) < \infty\}$ of
an extended Lip-seminorm `L : CStarAlgebra.ExtendedLipSeminorm A` as a real subspace of
$\mathfrak{sa}(A) = \mathrm{selfAdjoint}\ A$ (`\label{d:Comquametspa}`, `main3.tex:218`). -/
def selfAdjointDomain (L : CStarAlgebra.ExtendedLipSeminorm A) : Submodule ℝ (selfAdjoint A) where
  carrier := {a : selfAdjoint A | L (a : A) < ⊤}
  zero_mem' := by simp
  add_mem' {a b} ha hb :=
    (L.map_add_le (a : A) (b : A)).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)
  smul_mem' r {a} ha := by
    change L (((r : ℂ) • (a : A))) < ⊤
    rw [L.map_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ha

/-- Definitional unfolding of the carrier of `selfAdjointDomain L`. -/
theorem selfAdjointDomain_def (L : CStarAlgebra.ExtendedLipSeminorm A) :
    (selfAdjointDomain L : Set (selfAdjoint A)) = {a : selfAdjoint A | L (a : A) < ⊤} := by
  rfl

/-- An element `a : selfAdjoint A` belongs to `selfAdjointDomain L` iff `L (a : A) < ⊤`. -/
@[simp, grind =]
theorem mem_selfAdjointDomain_iff {L : CStarAlgebra.ExtendedLipSeminorm A} {a : selfAdjoint A} :
    a ∈ selfAdjointDomain L ↔ L (a : A) < ⊤ := by
  rfl

/-- The real-valued seminorm on `selfAdjointDomain L` induced by an extended Lip-seminorm
`L : CStarAlgebra.ExtendedLipSeminorm A`. -/
noncomputable def selfAdjointSeminorm (L : CStarAlgebra.ExtendedLipSeminorm A) :
    Seminorm ℝ (selfAdjointDomain L) :=
  Seminorm.ofSMulLE (fun x ↦ (L (x.1 : A)).toReal)
    (by
      change (L (0 : A)).toReal = 0
      simp)
    (fun x y ↦ by
      change (L ((x.1 : A) + (y.1 : A))).toReal ≤ (L (x.1 : A)).toReal + (L (y.1 : A)).toReal
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨x.2.ne, y.2.ne⟩)
        (L.map_add_le _ _)).trans_eq (ENNReal.toReal_add x.2.ne y.2.ne))
    (fun r x ↦ by
      change (L ((r : ℂ) • (x.1 : A))).toReal ≤ ‖r‖ * (L (x.1 : A)).toReal
      rw [L.map_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real])

/-- Evaluation formula for `selfAdjointSeminorm L`. -/
@[simp, grind =]
theorem selfAdjointSeminorm_apply (L : CStarAlgebra.ExtendedLipSeminorm A)
    (x : selfAdjointDomain L) :
    selfAdjointSeminorm L x = (L (x.1 : A)).toReal := by
  rfl

/-- The self-adjoint domain `selfAdjointDomain L` is norm-dense in `selfAdjoint A` if and only if
the complex Lipschitz domain `L.lipschitzSubmodule` is norm-dense in `A`. -/
theorem dense_selfAdjointDomain_iff (L : CStarAlgebra.ExtendedLipSeminorm A) :
    Dense (selfAdjointDomain L : Set (selfAdjoint A)) ↔
      Dense (L.lipschitzSubmodule : Set A) := by
  rw [Metric.dense_iff, Metric.dense_iff]
  constructor
  · intro h x ε hε
    obtain ⟨u, hu_dist, hu_mem⟩ := h (ℜ x) (ε / 2) (half_pos hε)
    obtain ⟨v, hv_dist, hv_mem⟩ := h (ℑ x) (ε / 2) (half_pos hε)
    refine ⟨(u : A) + Complex.I • (v : A), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hx_decomp : x = (ℜ x : A) + Complex.I • (ℑ x : A) :=
        (realPart_add_I_smul_imaginaryPart x).symm
      have hdiff : ((u : A) + Complex.I • (v : A)) - x =
          ((u : A) - (ℜ x : A)) + Complex.I • ((v : A) - (ℑ x : A)) := by
        conv_lhs => rw [hx_decomp]
        rw [smul_sub]
        abel
      rw [hdiff]
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hu_dist hv_dist
      calc ‖((u : A) - (ℜ x : A)) + Complex.I • ((v : A) - (ℑ x : A))‖
        _ ≤ ‖(u : A) - (ℜ x : A)‖ + ‖Complex.I • ((v : A) - (ℑ x : A))‖ := norm_add_le _ _
        _ = ‖(u : A) - (ℜ x : A)‖ + ‖(v : A) - (ℑ x : A)‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
        _ < ε / 2 + ε / 2 := add_lt_add hu_dist hv_dist
        _ = ε := add_halves ε
    · rw [SetLike.mem_coe, CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
      refine (L.map_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hu_mem, ?_⟩)
      rw [L.map_smul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hv_mem
  · intro h x ε hε
    obtain ⟨b, hb_dist, hb_mem⟩ := h (x : A) ε hε
    refine ⟨ℜ b, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hb_dist
      have hsub : (ℜ b : A) - (x : A) = (ℜ (b - (x : A)) : A) := by
        rw [map_sub, AddSubgroup.coe_sub, x.2.coe_realPart]
      have hre_le : ‖(ℜ (b - (x : A)) : A)‖ ≤ ‖b - (x : A)‖ := by
        have h1 : (ℜ (b - (x : A)) : A) = ((2 : ℂ)⁻¹) • ((b - (x : A)) + star (b - (x : A))) := by
          rw [realPart_apply_coe, ← Complex.coe_smul]
          push_cast
          rfl
        rw [h1, norm_smul, norm_inv, Complex.norm_two]
        calc (2 : ℝ)⁻¹ * ‖(b - (x : A)) + star (b - (x : A))‖
          _ ≤ (2 : ℝ)⁻¹ * (‖b - (x : A)‖ + ‖star (b - (x : A))‖) := by
              gcongr
              exact norm_add_le _ _
          _ = ‖b - (x : A)‖ := by
              rw [norm_star]
              ring
      rw [hsub]
      exact hre_le.trans_lt hb_dist
    · exact (L.map_realPart_le b).trans_lt hb_mem

/-- **Definition 1.2 (`\label{d:Comquametspa}`, `main3.tex:217-227`)**: A pair $(A, L)$ is a
**compact quantum metric space** (and $L$ is a closed **$L$-seminorm** on $A$) if:
1. the self-adjoint domain $\mathrm{dom}(L) \subseteq \mathfrak{sa}(A)$ is norm-dense in
   $\mathfrak{sa}(A)$,
2. $\{a \in \mathrm{dom}(L) : L(a) = 0\} = \mathbb{R} 1_A$,
3. the Monge–Kantorovich metric $mk_L$ is finite and metrizes the weak-$^*$ topology on $S(A)$
   (`L.IsCompactQuantumMetric`), and
4. $\{a \in \mathrm{dom}(L) : L(a) \le 1\} = L.\mathrm{selfAdjointUnitBall}$ is closed in
   $\|\cdot\|_A$. -/
def IsClosedLSeminorm [PartialOrder A] (L : CStarAlgebra.ExtendedLipSeminorm A) : Prop :=
  Dense (selfAdjointDomain L : Set (selfAdjoint A)) ∧
    (∀ a : selfAdjoint A, L (a : A) = 0 ↔ ∃ r : ℝ, a = r • (1 : selfAdjoint A)) ∧
    L.IsCompactQuantumMetric ∧
    IsClosed L.selfAdjointUnitBall

/-- Definitional unfolding of `IsClosedLSeminorm`. -/
theorem isClosedLSeminorm_def [PartialOrder A] (L : CStarAlgebra.ExtendedLipSeminorm A) :
    IsClosedLSeminorm L =
      (Dense (selfAdjointDomain L : Set (selfAdjoint A)) ∧
        (∀ a : selfAdjoint A, L (a : A) = 0 ↔ ∃ r : ℝ, a = r • (1 : selfAdjoint A)) ∧
        L.IsCompactQuantumMetric ∧
        IsClosed L.selfAdjointUnitBall) := by
  rfl

/-- Equivalence characterizing `IsClosedLSeminorm L`. -/
@[simp, grind =]
theorem isClosedLSeminorm_iff [PartialOrder A] {L : CStarAlgebra.ExtendedLipSeminorm A} :
    IsClosedLSeminorm L ↔
      Dense (selfAdjointDomain L : Set (selfAdjoint A)) ∧
        (∀ a : selfAdjoint A, L (a : A) = 0 ↔ ∃ r : ℝ, a = r • (1 : selfAdjoint A)) ∧
        L.IsCompactQuantumMetric ∧
        IsClosed L.selfAdjointUnitBall := by
  rfl

theorem IsClosedLSeminorm.dense_selfAdjointDomain [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    Dense (selfAdjointDomain L : Set (selfAdjoint A)) :=
  hL.1

theorem IsClosedLSeminorm.dense_lipschitzSubmodule [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    Dense (L.lipschitzSubmodule : Set A) :=
  (dense_selfAdjointDomain_iff L).mp hL.1

theorem IsClosedLSeminorm.eq_zero_iff_selfAdjoint [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) (a : selfAdjoint A) :
    L (a : A) = 0 ↔ ∃ r : ℝ, a = r • (1 : selfAdjoint A) :=
  hL.2.1 a

theorem IsClosedLSeminorm.isCompactQuantumMetric [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    L.IsCompactQuantumMetric :=
  hL.2.2.1

theorem IsClosedLSeminorm.isClosed_selfAdjointUnitBall [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    IsClosed L.selfAdjointUnitBall :=
  hL.2.2.2

/-- Every `L : CStarAlgebra.ExtendedLipSeminorm A` satisfying `L.IsLSeminorm` and
`IsClosed L.selfAdjointUnitBall` satisfies `IsClosedLSeminorm L` (Definition 1.2). -/
theorem isClosedLSeminorm_of_isLSeminorm [PartialOrder A]
    {L : CStarAlgebra.ExtendedLipSeminorm A}
    (hL : PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm L)
    (hcl : IsClosed L.selfAdjointUnitBall) :
    IsClosedLSeminorm L := by
  refine ⟨(dense_selfAdjointDomain_iff L).mpr hL.dense_lipschitzSubmodule, ?_,
    hL.isCompactQuantumMetric, hcl⟩
  intro a
  rw [hL.eq_zero_iff (a : A)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.re, Subtype.ext ?_⟩
    have hre : (ℜ (a : A) : A) = (a : A) := a.2.coe_realPart
    have hc_re : (ℜ (c • (1 : A)) : A) = c.re • (1 : A) := by
      have h1 : (ℜ (c • (1 : A)) : A) = ((2 : ℂ)⁻¹) • (c • (1 : A) + star (c • (1 : A))) := by
        rw [realPart_apply_coe, ← Complex.coe_smul]
        push_cast
        rfl
      rw [h1, star_smul, star_one, ← add_smul, smul_smul, Complex.star_def,
        show (2 : ℂ)⁻¹ * (c + starRingEnd ℂ c) = (c.re : ℂ) by
          rw [Complex.re_eq_add_conj]; ring,
        Complex.coe_smul]
    rw [← hre, hc, hc_re]
    rfl
  · rintro ⟨r, rfl⟩
    exact ⟨(r : ℂ), by simp [Complex.coe_smul]⟩

/-- **Definition 1.2 (2) (`\label{d:Comquametspa}`, `main3.tex:221-223`)**: For any two states
$\varphi, \psi \in S(A)$, the Monge–Kantorovich extended distance $mk_L(\varphi, \psi)$ equals
$\sup\{|\varphi(a) - \psi(a)| : a \in \mathrm{dom}(L),\; L(a) \le 1\}$ over the self-adjoint
domain $\mathrm{dom}(L) \subseteq \mathfrak{sa}(A)$. -/
theorem mongeKantorovichEDist_eq_sSup_selfAdjointDomain [PartialOrder A] [StarOrderedRing A]
    (L : CStarAlgebra.ExtendedLipSeminorm A) {φ ψ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) (hψ : ψ ∈ TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ ψ =
      sSup ((fun a : selfAdjoint A ↦ (‖φ (a : A) - ψ (a : A)‖₊ : ℝ≥0∞)) ''
        {a : selfAdjoint A | a ∈ selfAdjointDomain L ∧ L (a : A) ≤ 1}) := by
  rw [L.mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall hφ hψ]
  congr 1
  ext r
  simp only [Set.mem_image, CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff,
    Set.mem_ofPred_eq, mem_selfAdjointDomain_iff]
  constructor
  · rintro ⟨a, ⟨hsa, hle⟩, rfl⟩
    exact ⟨⟨a, hsa⟩, ⟨hle.trans_lt ENNReal.one_lt_top, hle⟩, rfl⟩
  · rintro ⟨a, ⟨_, hle⟩, rfl⟩
    exact ⟨(a : A), ⟨a.2, hle⟩, rfl⟩

end CompactQuantumMetric

/-! ### Definition 1.3: Conditional expectations and tower properties -/

section ConditionalExpectation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Definition 1.3 (idempotence, `main3.tex:231`)**: A conditional
expectation $E : A \to B$ onto a unital $C^*$-subalgebra $B \subseteq A$ satisfies $E(b) = b$ for
all $b \in B$. -/
theorem conditionalExpectation_idempotent {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) (b : B) :
    E (b : A) = b :=
  E.map_inclusion b

/-- **Definition 1.3 (contractivity, `main3.tex:231`)**: A conditional
expectation $E : A \to B$ satisfies $\|E(a)\|_A \le \|a\|_A$ for all $a \in A$. -/
theorem conditionalExpectation_norm_le {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) (a : A) :
    ‖(E a : A)‖ ≤ ‖a‖ :=
  E.norm_map_le a

/-- **Definition 1.3 ($B$-bimodularity, `main3.tex:232`)**: A conditional
expectation $E : A \to B$ satisfies $E(b a b') = b E(a) b'$ for all $a \in A$ and $b, b' \in B$. -/
theorem conditionalExpectation_bimodule {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) (a : A) (b b' : B) :
    E ((b : A) * a * (b' : A)) = b * E a * b' := by
  change E (B.subtype b * a * B.subtype b') = b * E a * b'
  rw [E.map_mul_right, E.map_mul_left]

/-- **Definition 1.3 (faithfulness, `main3.tex:233`)**: A conditional
expectation $E : A \to B$ is faithful if and only if $E(a^* a) = 0$ implies $a = 0$ for all
$a \in A$. -/
theorem conditionalExpectation_isFaithful_iff {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) :
    E.IsFaithful ↔ ∀ a : A, E (star a * a) = 0 → a = 0 := by
  rfl

/-- Every $C^*$-conditional expectation preserves the involution: $E(a^*) = E(a)^*$. -/
theorem conditionalExpectation_map_star {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (E : TauCeti.CStarConditionalExpectation B.subtype) (a : A) :
    E (star a) = star (E a) :=
  map_star E a

/-- For nested closed unital $C^*$-subalgebras $A_m \le A_n \le A$, if $E_m : A \to A_m$ and
$E_n : A \to A_n$ are $\tau$-preserving conditional expectations with respect to a faithful
positive linear functional $\tau : A \to_{\mathrm{p}}[\mathbb{C}] \mathbb{C}$, then
$E_m(E_n(a)) = E_m(a)$ for all $a \in A$. -/
theorem expectation_comp_eq_of_le (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    {m n : ℕ} (hle : seq m ≤ seq n)
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ) (a : A) :
    E m (E n a : A) = E m a := by
  let d : seq m := E m (E n a : A) - E m a
  have hd_zero : τ (star (d : A) * (d : A)) = 0 := by
    let d₂ : seq n := ⟨(d : A), hle d.2⟩
    have h1 : τ (star (d : A) * (E m (E n a : A) : A)) = τ (star (d : A) * (E n a : A)) := by
      change τ ((seq m).subtype (star d) * (seq m).subtype (E m (E n a : A))) = _
      rw [← map_mul (seq m).subtype, ← (E m).map_mul_left, hE m]
      rfl
    have h2 : τ (star (d : A) * (E n a : A)) = τ (star (d : A) * a) := by
      change τ ((seq n).subtype (star d₂) * (seq n).subtype (E n a)) = _
      rw [← map_mul (seq n).subtype, ← (E n).map_mul_left, hE n]
      rfl
    have h3 : τ (star (d : A) * (E m a : A)) = τ (star (d : A) * a) := by
      change τ ((seq m).subtype (star d) * (seq m).subtype (E m a)) = _
      rw [← map_mul (seq m).subtype, ← (E m).map_mul_left, hE m]
      rfl
    change τ (star (d : A) * ((E m (E n a : A) : A) - (E m a : A))) = 0
    rw [mul_sub, map_sub, h1, h2, h3, sub_self]
  exact sub_eq_zero.mp (Subtype.ext (hτ (d : A) hd_zero))

/-- When $B = \perp = \mathbb{C} 1_A$ is the scalar subalgebra of a unital $C^*$-algebra $A$ and
$E_0 : A \to \perp$ is a $\tau$-preserving conditional expectation for a functional $\tau$ with
$\tau(1_A) = 1$, we have $E_0(a) = \tau(a) 1_A$ for all $a \in A$. -/
theorem expectation_bot_eq_smul_one {B : StarSubalgebra ℂ A} [IsClosed (B : Set A)]
    (hB : B = ⊥) {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1)
    (E₀ : TauCeti.CStarConditionalExpectation B.subtype) (hE₀ : E₀.IsTracePreserving τ) (a : A) :
    (E₀ a : A) = τ a • (1 : A) := by
  have hmem : (E₀ a : A) ∈ (⊥ : Subalgebra ℂ A) := by
    change (E₀ a : A) ∈ (⊥ : StarSubalgebra ℂ A)
    exact hB ▸ (E₀ a).2
  rw [Algebra.mem_bot] at hmem
  rcases hmem with ⟨c, hc⟩
  have hca : (E₀ a : A) = c • (1 : A) := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
  have hτa : τ a = c := by
    calc τ a = τ (E₀ a : A) := (hE₀ a).symm
      _ = τ (c • (1 : A)) := by rw [hca]
      _ = c := by rw [map_smul, smul_eq_mul, hτ1, mul_one]
  rw [hca, hτa]

end ConditionalExpectation

/-! ### Theorem 1.4 setup: AF Lip-seminorms from conditional expectations -/

section AFLipSeminorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 1.4 Lip-seminorm (`\label{t:af-lip}`, `main3.tex:247`)**: Given a sequence of closed
unital $C^*$-subalgebras $(A_n)_{n \in \mathbb{N}}$ of $A$, conditional expectations
$E_n : A \to A_n$, and a sequence $\beta : \mathbb{N} \to \mathbb{R}$, the extended Lip-seminorm
$L_\beta : A \to \mathbb{R}_{\ge 0}^\infty$ is defined by
$$L_\beta(a) = \sup_{n \in \mathbb{N}} \frac{\|a - E_n(a)\|_A}{\beta(n)}.$$ -/
noncomputable def afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ n, TauCeti.CStarConditionalExpectation (seq n).subtype)
    (β : ℕ → ℝ) : CStarAlgebra.ExtendedLipSeminorm A where
  toFun a := ⨆ n : ℕ, (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n)
  map_zero' := by simp
  map_add_le' a b := by
    refine iSup_le fun n ↦ ?_
    have hsub : (a + b) - (E n (a + b) : A) = (a - (E n a : A)) + (b - (E n b : A)) := by
      rw [map_add, Subalgebra.coe_add]
      abel
    have hnorm : (‖(a + b) - (E n (a + b) : A)‖₊ : ℝ≥0∞) ≤
        (‖a - (E n a : A)‖₊ : ℝ≥0∞) + (‖b - (E n b : A)‖₊ : ℝ≥0∞) := by
      rw [hsub]
      exact_mod_cast nnNorm_add_le (a - (E n a : A)) (b - (E n b : A))
    calc (‖(a + b) - (E n (a + b) : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n)
      _ ≤ ((‖a - (E n a : A)‖₊ : ℝ≥0∞) + (‖b - (E n b : A)‖₊ : ℝ≥0∞)) /
          ENNReal.ofReal (β n) := ENNReal.div_le_div_right hnorm _
      _ = (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n) +
          (‖b - (E n b : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n) := ENNReal.add_div
      _ ≤ (⨆ m : ℕ, (‖a - (E m a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m)) +
          (⨆ m : ℕ, (‖b - (E m b : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m)) :=
          add_le_add (le_iSup (fun m ↦ (‖a - (E m a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m)) n)
            (le_iSup (fun m ↦ (‖b - (E m b : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m)) n)
  map_smul_eq_mul' c a := by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun n ↦ ?_
    have hsmul : c • a - (E n (c • a) : A) = c • (a - (E n a : A)) := by
      rw [map_smul, SetLike.val_smul, smul_sub]
    rw [hsmul, nnNorm_smul, ENNReal.coe_mul, mul_div_assoc]
  map_star' a := by
    refine iSup_congr fun n ↦ ?_
    have hstar : star a - (E n (star a) : A) = star (a - (E n a : A)) := by
      rw [map_star (E n)]
      change star a - star (E n a : A) = star (a - (E n a : A))
      rw [star_sub]
    rw [hstar, nnNorm_star]

/-- Evaluation formula for `afLipSeminorm seq E β a`. -/
@[simp, grind =]
theorem afLipSeminorm_apply (seq : ℕ → StarSubalgebra ℂ A)
    [∀ n, IsClosed ((seq n : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ n, TauCeti.CStarConditionalExpectation (seq n).subtype)
    (β : ℕ → ℝ) (a : A) :
    afLipSeminorm seq E β a =
      ⨆ n : ℕ, (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n) := by
  rfl

/-- The restriction of `afLipSeminorm seq E β` to the $n$-th subalgebra $A_n = \mathrm{seq}\ n$
(`main3.tex:249`). -/
noncomputable def afStageLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (β : ℕ → ℝ) (n : ℕ) : CStarAlgebra.ExtendedLipSeminorm (seq n) where
  toFun a := afLipSeminorm seq E β (a : A)
  map_zero' := by simp
  map_add_le' a b := (afLipSeminorm seq E β).map_add_le (a : A) (b : A)
  map_smul_eq_mul' c a := (afLipSeminorm seq E β).map_smul c (a : A)
  map_star' a := (afLipSeminorm seq E β).map_star (a : A)

/-- Evaluation formula for `afStageLipSeminorm seq E β n a`. -/
@[simp, grind =]
theorem afStageLipSeminorm_apply (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (β : ℕ → ℝ) (n : ℕ) (a : seq n) :
    afStageLipSeminorm seq E β n a = afLipSeminorm seq E β (a : A) := by
  rfl

/-- Each stage ratio `‖a - E_n(a)‖ / β(n)` is bounded by `afLipSeminorm seq E β a`. -/
theorem div_le_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (β : ℕ → ℝ) (a : A) (n : ℕ) :
    (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n) ≤ afLipSeminorm seq E β a :=
  le_iSup (fun m : ℕ ↦ (‖a - (E m a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m)) n

/-- For positive $\beta$, `afLipSeminorm seq E β a ≤ ENNReal.ofReal r` (with $r \ge 0$) holds if
and only if `‖a - E_n(a)‖ ≤ r * β(n)` for every $n \in \mathbb{N}$. -/
theorem afLipSeminorm_le_ofReal_iff (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) {a : A} {r : ℝ} (hr : 0 ≤ r) :
    afLipSeminorm seq E β a ≤ ENNReal.ofReal r ↔
      ∀ n : ℕ, ‖a - (E n a : A)‖ ≤ r * β n := by
  rw [afLipSeminorm_apply, iSup_le_iff]
  refine forall_congr' fun n ↦ ?_
  have hβ_ne : ENNReal.ofReal (β n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (hβ n)).ne'
  have hβ_top : ENNReal.ofReal (β n) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.div_le_iff hβ_ne hβ_top, ← ENNReal.ofReal_mul hr,
    ENNReal.coe_nnreal_eq, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (hβ n).le)]

/-- If `afLipSeminorm seq E β a ≤ 1` and `0 < β n`, then `‖a - E_n(a)‖ ≤ β n`. -/
theorem norm_sub_expectation_le_of_afLipSeminorm_le_one (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) {a : A} (ha : afLipSeminorm seq E β a ≤ 1) (n : ℕ) :
    ‖a - (E n a : A)‖ ≤ β n := by
  have ha' : afLipSeminorm seq E β a ≤ ENNReal.ofReal 1 := by simpa using ha
  simpa using (afLipSeminorm_le_ofReal_iff seq E hβ zero_le_one).mp ha' n

/-- For positive $\beta$, the closed unit ball `{a : A | L_β(a) ≤ 1}` of `afLipSeminorm seq E β`
is norm-closed in $A$. -/
theorem isClosed_closedUnitBall_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) :
    IsClosed (afLipSeminorm seq E β).closedUnitBall := by
  have heq : (afLipSeminorm seq E β).closedUnitBall =
      ⋂ n : ℕ, {a : A | ‖a - (E n a : A)‖ ≤ β n} := by
    ext a
    simp only [CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    simpa using afLipSeminorm_le_ofReal_iff seq E hβ zero_le_one (a := a)
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
  exact continuous_norm.comp (continuous_id.sub
    (continuous_induced_dom.comp (E n).lipschitz.continuous))

/-- For positive $\beta$, the self-adjoint unit ball `{a ∈ sa(A) | L_β(a) ≤ 1}` of
`afLipSeminorm seq E β` is norm-closed in $A$ (Definition 1.2 (3)). -/
theorem isClosed_selfAdjointUnitBall_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) :
    IsClosed (afLipSeminorm seq E β).selfAdjointUnitBall := by
  have heq : (afLipSeminorm seq E β).selfAdjointUnitBall =
      {a : A | star a = a} ∩ (afLipSeminorm seq E β).closedUnitBall := rfl
  rw [heq]
  exact (isClosed_eq continuous_star continuous_id).inter
    (isClosed_closedUnitBall_afLipSeminorm seq E hβ)

/-- Under a monotone filtration with $\tau$-preserving conditional expectations for a faithful
functional $\tau$, every conditional expectation $E_n$ is contractive with respect to $L_\beta$:
$L_\beta(E_n(a)) \le L_\beta(a)$ for all $a \in A$ and $n \in \mathbb{N}$. -/
theorem afLipSeminorm_expectation_le (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ) (β : ℕ → ℝ) (n : ℕ) (a : A) :
    afLipSeminorm seq E β (E n a : A) ≤ afLipSeminorm seq E β a := by
  rw [afLipSeminorm_apply]
  refine iSup_le fun m ↦ ?_
  rcases le_total m n with hmn | hnm
  · have hcomp : E m (E n a : A) = E m a :=
      expectation_comp_eq_of_le seq (hmono hmn) hτ E hE a
    have hdiff : (E n a : A) - (E m (E n a : A) : A) = (E n (a - (E m a : A)) : A) := by
      rw [hcomp, map_sub, Subalgebra.coe_sub]
      have hmem : (E m a : A) ∈ seq n := hmono hmn (E m a).2
      have hfix : (E n (E m a : A) : A) = (E m a : A) := by
        simpa using congrArg Subtype.val ((E n).map_inclusion ⟨(E m a : A), hmem⟩)
      rw [hfix]
    have hnorm : (‖(E n a : A) - (E m (E n a : A) : A)‖₊ : ℝ≥0∞) ≤
        (‖a - (E m a : A)‖₊ : ℝ≥0∞) := by
      rw [hdiff]
      exact_mod_cast (E n).norm_map_le (a - (E m a : A))
    exact (ENNReal.div_le_div_right hnorm _).trans (div_le_afLipSeminorm seq E β a m)
  · have hmem : (E n a : A) ∈ seq m := hmono hnm (E n a).2
    have hfix : (E m (E n a : A) : A) = (E n a : A) := by
      simpa using congrArg Subtype.val ((E m).map_inclusion ⟨(E n a : A), hmem⟩)
    simp [hfix]

end AFLipSeminorm

section EquivalentLipSeminorm

variable {A : Type*} [CStarAlgebra A]

/-- Two extended Lip-seminorms `L₁, L₂ : ExtendedLipSeminorm A` are **equivalent** if there exist
constants $0 < c_1 \le c_2 < \infty$ such that $c_1 L_1(a) \le L_2(a) \le c_2 L_1(a)$ for all
$a \in A$ (in particular, equivalent Lip-seminorms have identical domains). -/
def EquivalentLipSeminorm (L₁ L₂ : CStarAlgebra.ExtendedLipSeminorm A) : Prop :=
  ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ a : A, (c₁ : ℝ≥0∞) * L₁ a ≤ L₂ a ∧ L₂ a ≤ (c₂ : ℝ≥0∞) * L₁ a

/-- Definitional unfolding of `EquivalentLipSeminorm`. -/
theorem equivalentLipSeminorm_def (L₁ L₂ : CStarAlgebra.ExtendedLipSeminorm A) :
    EquivalentLipSeminorm L₁ L₂ =
      (∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ a : A, (c₁ : ℝ≥0∞) * L₁ a ≤ L₂ a ∧ L₂ a ≤ (c₂ : ℝ≥0∞) * L₁ a) := by
  rfl

/-- Equivalence characterizing `EquivalentLipSeminorm L₁ L₂`. -/
@[simp, grind =]
theorem equivalentLipSeminorm_iff {L₁ L₂ : CStarAlgebra.ExtendedLipSeminorm A} :
    EquivalentLipSeminorm L₁ L₂ ↔
      ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ a : A, (c₁ : ℝ≥0∞) * L₁ a ≤ L₂ a ∧ L₂ a ≤ (c₂ : ℝ≥0∞) * L₁ a := by
  rfl

/-- Equivalent extended Lip-seminorms have the same Lipschitz domain and the same self-adjoint
domain. -/
theorem EquivalentLipSeminorm.lipschitzSubmodule_eq {L₁ L₂ : CStarAlgebra.ExtendedLipSeminorm A}
    (heq : EquivalentLipSeminorm L₁ L₂) :
    L₁.lipschitzSubmodule = L₂.lipschitzSubmodule := by
  rcases heq with ⟨c₁, c₂, hc₁, _, hbound⟩
  ext a
  simp only [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
  constructor
  · intro ha
    exact (hbound a).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)
  · intro ha
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have h1 := (hbound a).1
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc₁.ne')] at h1
    exact ha.not_ge h1

end EquivalentLipSeminorm

end Papers.arxiv_2402_05520
