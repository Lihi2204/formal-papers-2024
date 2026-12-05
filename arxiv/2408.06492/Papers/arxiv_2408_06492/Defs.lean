module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.CohenLenstra.HallIdentity
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.Module
import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Canonical State Spaces, Pontryagin Duality, Compact Haar Measures, and Cohen–Lenstra Weights

Foundational state spaces, module classifications, Pontryagin duality, compact Haar probability
measures, and Cohen–Lenstra weights from the Introduction, Section 1.4, Section 2.1, and Section
3.5 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups*
(`arXiv:2408.06492v1`):

1. **Automatic $\mathbb{Z}_p$-linearity on additive $p$-groups**: every additive group
   homomorphism from an additive $p$-group $A$ carrying a $\mathbb{Z}_p$-module structure to any
   $\mathbb{Z}_p$-module $B$ is automatically $\mathbb{Z}_p$-linear, and the $\mathbb{Z}_p$-module
   structure on $A$ is unique.
2. **State space $X_0$ of finite abelian $p$-groups and quotient partial order**: canonical
   partition-indexed state space `X0 p`, canonical group representatives `Group0 G`, isomorphism
   classifier `classOf0`, and the partial order $F' \le F$ by existence of a surjection
   $F \twoheadrightarrow F'$ with finite principal lower sets.
3. **Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$ and Pontryagin self-duality**: identification
   of the $p^m$-torsion of `QpModZp p` with $\mathbb{Z}/p^m\mathbb{Z}$ and noncanonical additive
   isomorphism $\mathrm{Hom}(A, \mathbb{Q}_p/\mathbb{Z}_p) \cong A$ for every finite abelian
   $p$-group $A$.
4. **State space $X_k$ of rank-$k$ finitely generated $\mathbb{Z}_p$-modules**: canonical state
   space `Xk p k`, representatives `GroupK H = Group0 H.tors × (Fin k → ℤ_[p])`, rank-$k$
   predicate `IsFGPadicModuleOfRank`, and existence/uniqueness of classification via torsion
   submodules over the principal ideal domain $\mathbb{Z}_p$.
5. **Compact Haar probability measure and Cohen–Lenstra measures**: normalized compact Haar
   probability measure `haarProb` (uniqueness, pushforward along continuous surjective additive
   homomorphisms, product compatibility, and open-subgroup coset measure) and Cohen–Lenstra
   constants `c0`, `ck` and weights `mu0`, `muk`.

## Main declarations

* **Automatic $\mathbb{Z}_p$-linearity**:
  `Papers.arxiv_2408_06492.padicInt_smul_eq_appr_nsmul`,
  `Papers.arxiv_2408_06492.addMonoidHom_map_padicInt_smul`,
  `Papers.arxiv_2408_06492.padicLinearEquivAddMonoidHom`,
  `Papers.arxiv_2408_06492.padicLinearEquivEquivAddEquiv`.
* **State space $X_0$ and partial order**:
  `Papers.arxiv_2408_06492.X0`, `Papers.arxiv_2408_06492.Group0`,
  `Papers.arxiv_2408_06492.classOf0`, `Papers.arxiv_2408_06492.icFinsetX0`,
  `Papers.arxiv_2408_06492.ioFinsetX0`.
* **Prüfer module and Pontryagin self-duality**:
  `Papers.arxiv_2408_06492.QpModZp`,
  `Papers.arxiv_2408_06492.torsionByQpModZpEquivZMod`,
  `Papers.arxiv_2408_06492.nonempty_charDual_addEquiv`.
* **State space $X_k$ and rank-$k$ classification**:
  `Papers.arxiv_2408_06492.Xk`, `Papers.arxiv_2408_06492.GroupK`,
  `Papers.arxiv_2408_06492.IsFGPadicModuleOfRank`,
  `Papers.arxiv_2408_06492.existsUnique_xk_linearEquiv`,
  `Papers.arxiv_2408_06492.classOfK`.
* **Haar probability measure and Cohen–Lenstra weights**:
  `Papers.arxiv_2408_06492.haarProb`, `Papers.arxiv_2408_06492.c0`,
  `Papers.arxiv_2408_06492.ck`, `Papers.arxiv_2408_06492.mu0`,
  `Papers.arxiv_2408_06492.muk`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Introduction notation and `\label{sec:measures}` — `X0`, `Group0`, `Xk`, `GroupK`, `haarProb`,
  `c0`, `ck`, `mu0`, `muk`.
* Section 0.3 and Section 3.5 quotient partial order — `PartialOrder (X0 p)`, `natCard_le_of_le`,
  `natCard_lt_of_lt`, `finite_ic_x0`, `icFinsetX0`, `ioFinsetX0`.
* `\label{sec:charactersandextensions}` and Section 3.3.1 ($c_k \to 1$) — `QpModZp`,
  `nonempty_charDual_addEquiv`, `tendsto_ck_one`.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function MeasureTheory PaperLib Set TopologicalSpace
open scoped DirectSum ENNReal NNReal Pointwise TensorProduct Topology

/-- Scoped Borel measurable space on $\mathbb{Z}_p$ for Haar integration on profinite
$\mathbb{Z}_p$-modules. -/
noncomputable scoped instance instMeasurableSpacePadicInt {p : ℕ} [Fact p.Prime] :
    MeasurableSpace ℤ_[p] := borel ℤ_[p]

/-- Scoped `BorelSpace` instance on $\mathbb{Z}_p$. -/
scoped instance instBorelSpacePadicInt {p : ℕ} [Fact p.Prime] : BorelSpace ℤ_[p] := ⟨rfl⟩

/-! ### 1. Automatic $\mathbb{Z}_p$-Linearity on Additive $p$-Groups -/

section PadicLinearity

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- In any $\mathbb{Z}_p$-module, acting by $c \in \mathbb{Z}_p$ on an element annihilated by
$p^k$ agrees with acting by the natural-number $p$-adic approximation `c.appr k`. -/
theorem padicInt_smul_eq_appr_nsmul [Module ℤ_[p] A] (c : ℤ_[p]) {a : A} {k : ℕ}
    (ha : (p ^ k) • a = 0) : c • a = c.appr k • a := by
  obtain ⟨q, hq⟩ := PadicInt.dvd_sub_appr c k
  have hpk : ((p : ℤ_[p]) ^ k) • a = 0 := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ha]
  have hsub : (c - (c.appr k : ℤ_[p])) • a = 0 := by rw [hq, mul_comm, mul_smul, hpk, smul_zero]
  rw [sub_smul, sub_eq_zero] at hsub
  rwa [Nat.cast_smul_eq_nsmul] at hsub

/-- On an additive $p$-group $A$, at most one $\mathbb{Z}_p$-module structure exists. -/
theorem module_padicInt_eq_of_isAddPGroup (hA : IsAddPGroup p A) (m₁ m₂ : Module ℤ_[p] A) :
    m₁ = m₂ := by
  refine Module.ext' m₁ m₂ fun c a ↦ ?_
  obtain ⟨k, hk⟩ := hA a
  rw [@padicInt_smul_eq_appr_nsmul p _ A _ m₁ c a k hk,
    @padicInt_smul_eq_appr_nsmul p _ A _ m₂ c a k hk]

/-- Every additive group homomorphism from an additive $p$-group $A$ (carrying a
$\mathbb{Z}_p$-module structure) into an arbitrary $\mathbb{Z}_p$-module $B$ commutes with
$\mathbb{Z}_p$-scalar multiplication. -/
theorem addMonoidHom_map_padicInt_smul [Module ℤ_[p] A] [Module ℤ_[p] B] (hA : IsAddPGroup p A)
    (f : A →+ B) (c : ℤ_[p]) (a : A) : f (c • a) = c • f a := by
  obtain ⟨k, hk⟩ := hA a
  have hfk : (p ^ k) • f a = 0 := by rw [← map_nsmul, hk, map_zero]
  rw [padicInt_smul_eq_appr_nsmul c hk, map_nsmul, padicInt_smul_eq_appr_nsmul c hfk]

/-- Upgrade an `AddMonoidHom` out of an additive $p$-group to a $\mathbb{Z}_p$-linear map. -/
noncomputable def addMonoidHomToPadicLinearMap [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (f : A →+ B) : A →ₗ[ℤ_[p]] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c a := addMonoidHom_map_padicInt_smul hA f c a

@[simp, grind =]
lemma addMonoidHomToPadicLinearMap_apply [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (f : A →+ B) (a : A) :
    addMonoidHomToPadicLinearMap hA f a = f a := by rfl

/-- Additive isomorphism `(A →ₗ[ℤ_[p]] B) ≃+ (A →+ B)` when $A$ is an additive $p$-group. -/
noncomputable def padicLinearEquivAddMonoidHom [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) : (A →ₗ[ℤ_[p]] B) ≃+ (A →+ B) where
  toFun f := f.toAddMonoidHom
  invFun f := addMonoidHomToPadicLinearMap hA f
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp, grind =]
lemma padicLinearEquivAddMonoidHom_apply [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (f : A →ₗ[ℤ_[p]] B) (a : A) :
    padicLinearEquivAddMonoidHom hA f a = f a := by rfl

@[simp, grind =]
lemma padicLinearEquivAddMonoidHom_symm_apply [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (f : A →+ B) (a : A) :
    (padicLinearEquivAddMonoidHom hA).symm f a = f a := by rfl

/-- Equivalence `(A ≃ₗ[ℤ_[p]] B) ≃ (A ≃+ B)` when $A$ is an additive $p$-group. -/
noncomputable def padicLinearEquivEquivAddEquiv [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) : (A ≃ₗ[ℤ_[p]] B) ≃ (A ≃+ B) where
  toFun e := e.toAddEquiv
  invFun e :=
    { e with map_smul' := fun c a ↦ addMonoidHom_map_padicInt_smul hA e.toAddMonoidHom c a }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
lemma padicLinearEquivEquivAddEquiv_apply [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (e : A ≃ₗ[ℤ_[p]] B) (a : A) :
    padicLinearEquivEquivAddEquiv hA e a = e a := by rfl

@[simp, grind =]
lemma padicLinearEquivEquivAddEquiv_symm_apply [Module ℤ_[p] A] [Module ℤ_[p] B]
    (hA : IsAddPGroup p A) (e : A ≃+ B) (a : A) :
    (padicLinearEquivEquivAddEquiv hA).symm e a = e a := by rfl

end PadicLinearity

/-! ### 2. State Space `X0 p` of Finite Abelian $p$-Groups and Quotient Partial Order -/

section StateSpaceX0

/-- The canonical state space $X_0$ of isomorphism classes of finite abelian $p$-groups, indexed
by pairs `(n, λ)` where `λ` is an integer partition of `n`. -/
@[ext]
structure X0 (p : ℕ) : Type where
  /-- Underlying `(n, λ)` partition datum of the finite abelian $p$-group class. -/
  part : Σ n : ℕ, n.Partition

/-- Canonical equivalence between `X0 p` and `Σ n : ℕ, n.Partition`. -/
def equivSigmaPartition (p : ℕ) : X0 p ≃ Σ n : ℕ, n.Partition :=
  ⟨X0.part, X0.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma equivSigmaPartition_apply {p : ℕ} (G : X0 p) : equivSigmaPartition p G = G.part := by rfl

@[simp, grind =]
lemma equivSigmaPartition_symm_apply {p : ℕ} (s : Σ n : ℕ, n.Partition) :
    (equivSigmaPartition p).symm s = ⟨s⟩ := by rfl

instance instInhabitedX0 (p : ℕ) : Inhabited (X0 p) := ⟨⟨⟨0, default⟩⟩⟩
instance instDecidableEqX0 (p : ℕ) : DecidableEq (X0 p) := (equivSigmaPartition p).decidableEq
instance instCountableX0 (p : ℕ) : Countable (X0 p) := (equivSigmaPartition p).injective.countable
instance instInfiniteX0 (p : ℕ) : Infinite (X0 p) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨⟨n, default⟩⟩ : X0 p)) fun _ _ h ↦
    congrArg (fun G : X0 p ↦ G.part.1) h

/-- Canonical finite abelian $p$-group representative attached to `G : X0 p`, wrapping
`AddCommGroup.partitionAbelianPGroup p G.part.2`. -/
@[ext]
structure Group0 {p : ℕ} (G : X0 p) : Type where
  /-- Underlying element of `AddCommGroup.partitionAbelianPGroup p G.part.2`. -/
  val : AddCommGroup.partitionAbelianPGroup p G.part.2

instance instAddCommGroupGroup0 {p : ℕ} (G : X0 p) : AddCommGroup (Group0 G) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.val i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.val i)

/-- Canonical additive equivalence with `AddCommGroup.partitionAbelianPGroup p G.part.2`. -/
def group0EquivPartitionGroup {p : ℕ} (G : X0 p) :
    Group0 G ≃+ AddCommGroup.partitionAbelianPGroup p G.part.2 where
  toFun g := g.val
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl

@[simp, grind =] lemma group0_val_zero {p : ℕ} (G : X0 p) : (0 : Group0 G).val = 0 := by rfl
@[simp, grind =] lemma group0_val_add {p : ℕ} {G : X0 p} (a b : Group0 G) :
    (a + b).val = a.val + b.val := by rfl
@[simp, grind =] lemma group0_val_neg {p : ℕ} {G : X0 p} (a : Group0 G) : (-a).val = -a.val := by
  rfl
@[simp, grind =] lemma group0_val_sub {p : ℕ} {G : X0 p} (a b : Group0 G) :
    (a - b).val = a.val - b.val := by rfl
@[simp, grind =] lemma group0_val_nsmul {p : ℕ} {G : X0 p} (n : ℕ) (a : Group0 G) :
    (n • a).val = n • a.val := by rfl
@[simp, grind =] lemma group0_val_zsmul {p : ℕ} {G : X0 p} (z : ℤ) (a : Group0 G) :
    (z • a).val = z • a.val := by rfl

@[simp, grind =]
lemma group0EquivPartitionGroup_apply {p : ℕ} {G : X0 p} (g : Group0 G) :
    group0EquivPartitionGroup G g = g.val := by rfl

@[simp, grind =]
lemma group0EquivPartitionGroup_symm_apply {p : ℕ} {G : X0 p}
    (v : AddCommGroup.partitionAbelianPGroup p G.part.2) :
    (group0EquivPartitionGroup G).symm v = ⟨v⟩ := by rfl

instance instDecidableEqGroup0 {p : ℕ} (G : X0 p) : DecidableEq (Group0 G) :=
  (group0EquivPartitionGroup G).toEquiv.decidableEq

instance instFintypeGroup0 {p : ℕ} [Fact p.Prime] (G : X0 p) : Fintype (Group0 G) :=
  have : ∀ i : Fin (G.part.2.parts.sort (· ≥ ·)).length,
      NeZero (p ^ ((G.part.2.parts.sort (· ≥ ·)).get i)) :=
    fun _ ↦ ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  Fintype.ofEquiv _ (group0EquivPartitionGroup G).symm.toEquiv

instance instFiniteGroup0 {p : ℕ} [Fact p.Prime] (G : X0 p) : Finite (Group0 G) :=
  Finite.of_fintype (Group0 G)

instance instTopologicalSpaceGroup0 {p : ℕ} (G : X0 p) : TopologicalSpace (Group0 G) := ⊥
instance instDiscreteTopologyGroup0 {p : ℕ} (G : X0 p) : DiscreteTopology (Group0 G) := ⟨rfl⟩
instance instIsTopologicalAddGroupGroup0 {p : ℕ} (G : X0 p) :
    IsTopologicalAddGroup (Group0 G) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology
instance instT2SpaceGroup0 {p : ℕ} (G : X0 p) : T2Space (Group0 G) := DiscreteTopology.toT2Space
instance instCompactSpaceGroup0 {p : ℕ} [Fact p.Prime] (G : X0 p) : CompactSpace (Group0 G) :=
  Finite.compactSpace
instance instSecondCountableTopologyGroup0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    SecondCountableTopology (Group0 G) := Finite.toSecondCountableTopology
instance instMeasurableSpaceGroup0 {p : ℕ} (G : X0 p) : MeasurableSpace (Group0 G) := ⊤
instance instBorelSpaceGroup0 {p : ℕ} (G : X0 p) : BorelSpace (Group0 G) :=
  ⟨borel_eq_top_of_discrete.symm⟩

noncomputable instance instModulePadicIntGroup0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    Module ℤ_[p] (Group0 G) where
  smul c a := ⟨fun i ↦ PadicInt.toZModPow _ c * a.val i⟩
  one_smul a := by ext i; change PadicInt.toZModPow _ 1 * a.val i = a.val i; simp
  mul_smul c₁ c₂ a := by
    ext i
    change PadicInt.toZModPow _ (c₁ * c₂) * a.val i =
      PadicInt.toZModPow _ c₁ * (PadicInt.toZModPow _ c₂ * a.val i)
    rw [map_mul, mul_assoc]
  smul_zero c := by ext i; change PadicInt.toZModPow _ c * 0 = 0; simp
  smul_add c a b := by
    ext i
    change PadicInt.toZModPow _ c * (a.val i + b.val i) =
      PadicInt.toZModPow _ c * a.val i + PadicInt.toZModPow _ c * b.val i
    rw [mul_add]
  add_smul c₁ c₂ a := by
    ext i
    change PadicInt.toZModPow _ (c₁ + c₂) * a.val i =
      PadicInt.toZModPow _ c₁ * a.val i + PadicInt.toZModPow _ c₂ * a.val i
    rw [map_add, add_mul]
  zero_smul a := by ext i; change PadicInt.toZModPow _ 0 * a.val i = 0; simp

@[simp, grind =]
lemma group0_val_padicInt_smul {p : ℕ} [Fact p.Prime] {G : X0 p} (c : ℤ_[p]) (a : Group0 G)
    (i : Fin (G.part.2.parts.sort (· ≥ ·)).length) :
    (c • a).val i = PadicInt.toZModPow _ c * a.val i := by rfl

/-- The canonical group `Group0 G` has cardinality $p^n$ where `G.part = ⟨n, λ⟩`. -/
theorem natCard_group0 {p : ℕ} (hp : p.Prime) (G : X0 p) :
    Nat.card (Group0 G) = p ^ G.part.1 := by
  rw [Nat.card_congr (group0EquivPartitionGroup G).toEquiv,
    AddCommGroup.natCard_partitionAbelianPGroup hp G.part.2]

/-- Every canonical group `Group0 G` is an additive $p$-group. -/
theorem isAddPGroup_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) : IsAddPGroup p (Group0 G) :=
  IsAddPGroup.of_card (natCard_group0 Fact.out G)

/-- The family `fun G : X0 p ↦ Group0 G` is a complete irredundant set of representatives of
finite abelian $p$-groups. -/
theorem isFiniteAbelianPGroupReps_group0 {p : ℕ} (hp : p.Prime) :
    AddCommGroup.IsFiniteAbelianPGroupReps p (fun G : X0 p ↦ Group0 G) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [AddCommGroup.isFiniteAbelianPGroupReps_iff]
  refine ⟨fun _ ↦ inferInstance, fun G ↦ isAddPGroup_group0 G, fun G₁ G₂ ⟨e⟩ ↦ ?_,
    fun A _ _ hA ↦ ?_⟩
  · ext1
    exact (AddCommGroup.nonempty_addEquiv_partitionAbelianPGroup_iff hp).mp
      ⟨(group0EquivPartitionGroup G₁).symm.trans (e.trans (group0EquivPartitionGroup G₂))⟩
  · obtain ⟨s, ⟨e⟩, _⟩ := AddCommGroup.existsUnique_partition_nonempty_addEquiv hp A hA
    exact ⟨⟨s⟩, ⟨(group0EquivPartitionGroup ⟨s⟩).trans e.symm⟩⟩

/-- Map any finite additive $p$-group $A$ to its canonical isomorphism class in `X0 p`. -/
noncomputable def classOf0 (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) : X0 p :=
  ⟨(AddCommGroup.existsUnique_partition_nonempty_addEquiv Fact.out A hA).choose⟩

lemma classOf0_def (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) :
    classOf0 p A hA =
      ⟨(AddCommGroup.existsUnique_partition_nonempty_addEquiv Fact.out A hA).choose⟩ := by rfl

/-- The canonical representative `Group0 (classOf0 p A hA)` is additively isomorphic to $A$. -/
theorem nonempty_addEquiv_group0_classOf0 (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hA : IsAddPGroup p A) :
    Nonempty (Group0 (classOf0 p A hA) ≃+ A) := by
  obtain ⟨e⟩ :=
    (AddCommGroup.existsUnique_partition_nonempty_addEquiv Fact.out A hA).choose_spec.1
  exact ⟨(group0EquivPartitionGroup (classOf0 p A hA)).trans e.symm⟩

/-- Two finite additive $p$-groups have the same class in `X0 p` iff they are isomorphic. -/
theorem classOf0_eq_iff (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) (B : Type*) [AddCommGroup B] [Finite B] (hB : IsAddPGroup p B) :
    classOf0 p A hA = classOf0 p B hB ↔ Nonempty (A ≃+ B) := by
  obtain ⟨eA⟩ := nonempty_addEquiv_group0_classOf0 p A hA
  obtain ⟨eB⟩ := nonempty_addEquiv_group0_classOf0 p B hB
  refine ⟨fun h ↦ ?_, fun ⟨eAB⟩ ↦ (isFiniteAbelianPGroupReps_group0 Fact.out).injective
    ⟨eA.trans (eAB.trans eB.symm)⟩⟩
  have hEq : Nonempty (Group0 (classOf0 p A hA) ≃+ Group0 (classOf0 p B hB)) := by
    rw [h]; exact ⟨AddEquiv.refl _⟩
  obtain ⟨eAB⟩ := hEq
  exact ⟨eA.symm.trans (eAB.trans eB)⟩

/-- Classifying `Group0 G` recovers `G`. -/
@[simp, grind =]
theorem classOf0_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) (hG : IsAddPGroup p (Group0 G)) :
    classOf0 p (Group0 G) hG = G := by
  obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p (Group0 G) hG
  exact (isFiniteAbelianPGroupReps_group0 Fact.out).injective ⟨e⟩

/-- Partial order on `X0 p` where `F' ≤ F` means `Group0 F'` is a quotient of `Group0 F`. -/
instance instPartialOrderX0 {p : ℕ} [Fact p.Prime] : PartialOrder (X0 p) where
  le F' F := ∃ φ : Group0 F →+ Group0 F', Surjective φ
  le_refl F := ⟨AddMonoidHom.id (Group0 F), surjective_id⟩
  le_trans _ _ _ := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ.comp ψ, hφ.comp hψ⟩
  le_antisymm F₁ F₂ := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ by
    have hbij : Bijective φ := (Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hφ, le_antisymm (Fintype.card_le_of_surjective ψ hψ)
        (Fintype.card_le_of_surjective φ hφ)⟩
    exact (isFiniteAbelianPGroupReps_group0 Fact.out).injective
      ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Explicit characterization of the quotient partial order `F' ≤ F` on `X0 p`. -/
@[grind =]
theorem x0_le_iff {p : ℕ} [Fact p.Prime] {F' F : X0 p} :
    F' ≤ F ↔ ∃ φ : Group0 F →+ Group0 F', Surjective φ := by rfl

/-- If `F' ≤ F` in `X0 p`, then `|Group0 F'| ≤ |Group0 F|`. -/
theorem natCard_le_of_le {p : ℕ} [Fact p.Prime] {F' F : X0 p} (h : F' ≤ F) :
    Nat.card (Group0 F') ≤ Nat.card (Group0 F) := by
  obtain ⟨φ, hφ⟩ := h
  exact Nat.card_le_card_of_surjective φ hφ

/-- If `F' ≤ F` in `X0 p`, then the exponent `F'.part.1` is at most `F.part.1`. -/
theorem part_fst_le_of_le {p : ℕ} [Fact p.Prime] {F' F : X0 p} (h : F' ≤ F) :
    F'.part.1 ≤ F.part.1 := by
  have hp : p.Prime := Fact.out
  have hcard := natCard_le_of_le h
  rwa [natCard_group0 hp F', natCard_group0 hp F, Nat.pow_le_pow_iff_right hp.one_lt] at hcard

/-- If `F' < F` in `X0 p`, then `|Group0 F'| < |Group0 F|`. -/
theorem natCard_lt_of_lt {p : ℕ} [Fact p.Prime] {F' F : X0 p} (h : F' < F) :
    Nat.card (Group0 F') < Nat.card (Group0 F) := by
  refine lt_of_le_of_ne (natCard_le_of_le h.le) fun heq ↦ h.ne ?_
  obtain ⟨φ, hφ⟩ := h.le
  have hfcard : Fintype.card (Group0 F) = Fintype.card (Group0 F') := by
    simpa only [Nat.card_eq_fintype_card] using heq.symm
  have hbij : Bijective φ := (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ, hfcard⟩
  exact (isFiniteAbelianPGroupReps_group0 Fact.out).injective
    ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Every principal lower set `{F' : X0 p | F' ≤ F}` is finite. -/
theorem finite_ic_x0 {p : ℕ} [Fact p.Prime] (F : X0 p) :
    Set.Finite {F' : X0 p | F' ≤ F} := by
  let emb : (Σ k : Fin (F.part.1 + 1), k.val.Partition) → X0 p := fun s ↦ ⟨⟨s.1.val, s.2⟩⟩
  refine (Set.finite_range emb).subset fun F' hF' ↦ ?_
  exact ⟨⟨⟨F'.part.1, Nat.lt_succ_of_le (part_fst_le_of_le hF')⟩, F'.part.2⟩, rfl⟩

/-- Every strict principal lower set `{F' : X0 p | F' < F}` is finite. -/
theorem finite_io_x0 {p : ℕ} [Fact p.Prime] (F : X0 p) :
    Set.Finite {F' : X0 p | F' < F} :=
  (finite_ic_x0 F).subset fun _ (h : _ < F) ↦ h.le

/-- Canonical `Finset` of quotients `F' ≤ F` in `X0 p`. -/
noncomputable def icFinsetX0 {p : ℕ} [Fact p.Prime] (F : X0 p) : Finset (X0 p) :=
  (finite_ic_x0 F).toFinset

@[simp, grind =]
theorem mem_icFinsetX0 {p : ℕ} [Fact p.Prime] {F' F : X0 p} : F' ∈ icFinsetX0 F ↔ F' ≤ F := by
  simp [icFinsetX0]

/-- Canonical `Finset` of proper quotients `F' < F` in `X0 p`. -/
noncomputable def ioFinsetX0 {p : ℕ} [Fact p.Prime] (F : X0 p) : Finset (X0 p) :=
  (finite_io_x0 F).toFinset

@[simp, grind =]
theorem mem_ioFinsetX0 {p : ℕ} [Fact p.Prime] {F' F : X0 p} : F' ∈ ioFinsetX0 F ↔ F' < F := by
  simp [ioFinsetX0]

end StateSpaceX0

/-! ### 3. Prüfer $p$-Group `QpModZp p` and Pontryagin Self-Duality -/

section PontryaginDuality

/-- The Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$, realized as the $\mathbb{Z}_p$-module
quotient of $\mathbb{Q}_p$ by `1 : Submodule ℤ_[p] ℚ_[p]`. -/
abbrev QpModZp (p : ℕ) [Fact p.Prime] : Type := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- An element of $\mathbb{Q}_p$ belongs to `1 : Submodule ℤ_[p] ℚ_[p]` iff `‖x‖ ≤ 1`. -/
theorem mem_one_submodule_padic_iff {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} :
    x ∈ (1 : Submodule ℤ_[p] ℚ_[p]) ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Every element of $\mathbb{Q}_p / \mathbb{Z}_p$ is $p$-power torsion. -/
theorem isAddPGroup_qpModZp (p : ℕ) [Fact p.Prime] : IsAddPGroup p (QpModZp p) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  have hp_lt : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hlim : Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k * ‖x‖) atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_lt).mul_const ‖x‖
  rw [zero_mul] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_one_submodule_padic_iff,
    nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p]
  exact hk.le

private noncomputable def padicIntToTorsionByQpModZp {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ℤ_[p] →+ AddSubgroup.torsionBy (QpModZp p) (p ^ m : ℤ) where
  toFun z :=
    ⟨Submodule.Quotient.mk ((z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹), by
      have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
        pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, nsmul_eq_mul, Nat.cast_pow,
        mul_comm ((p : ℚ_[p]) ^ m), mul_assoc, inv_mul_cancel₀ hp0, mul_one,
        mem_one_submodule_padic_iff]
      exact z.2⟩
  map_zero' := by ext; simp
  map_add' z₁ z₂ := by
    ext
    change Submodule.Quotient.mk (((z₁ + z₂ : ℤ_[p]) : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹) = _
    push_cast
    rw [add_mul, Submodule.Quotient.mk_add]

private lemma surjective_padicIntToTorsionByQpModZp {p : ℕ} [Fact p.Prime] (m : ℕ) :
    Surjective (padicIntToTorsionByQpModZp (p := p) m) := by
  rintro ⟨q, hq⟩
  revert hq
  refine Submodule.Quotient.induction_on _ q fun x hx ↦ ?_
  have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hx' : (Submodule.Quotient.mk x : QpModZp p) ∈
      AddSubgroup.torsionBy (QpModZp p) ((p ^ m : ℕ) : ℤ) := by
    rwa [Nat.cast_pow]
  rw [AddSubgroup.torsionBy.nsmul_iff, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, nsmul_eq_mul, Nat.cast_pow, Submodule.mem_one] at hx'
  obtain ⟨z, hz⟩ := hx'
  refine ⟨z, Subtype.ext ?_⟩
  change Submodule.Quotient.mk ((z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹) = Submodule.Quotient.mk x
  have hzx : (z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹ = x := by
    calc
      (z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹ = ((p : ℚ_[p]) ^ m * x) * ((p : ℚ_[p]) ^ m)⁻¹ := by
        rw [← hz]; rfl
      _ = x := by rw [mul_comm ((p : ℚ_[p]) ^ m) x, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  rw [hzx]

private lemma ker_padicIntToTorsionByQpModZp {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (padicIntToTorsionByQpModZp (p := p) m).ker =
      (PadicInt.toZModPow (p := p) m).toAddMonoidHom.ker := by
  ext z
  have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change padicIntToTorsionByQpModZp m z = 0 ↔ PadicInt.toZModPow m z = 0
  rw [PadicInt.toZModPow_eq_zero_iff_dvd, Subtype.ext_iff]
  change Submodule.Quotient.mk ((z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹) = (0 : QpModZp p) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, PadicInt.ext ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
  · have hw' : (w : ℚ_[p]) = (z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹ := hw
    calc
      (z : ℚ_[p]) = ((z : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹) * (p : ℚ_[p]) ^ m := by
        rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one]
      _ = (w : ℚ_[p]) * (p : ℚ_[p]) ^ m := by rw [← hw']
      _ = (((p : ℤ_[p]) ^ m * w : ℤ_[p]) : ℚ_[p]) := by push_cast; ring
  · subst hw
    change (w : ℚ_[p]) = (((p : ℤ_[p]) ^ m * w : ℤ_[p]) : ℚ_[p]) * ((p : ℚ_[p]) ^ m)⁻¹
    push_cast
    rw [mul_comm ((p : ℚ_[p]) ^ m) (w : ℚ_[p]), mul_assoc, mul_inv_cancel₀ hp0, mul_one]

/-- The $p^m$-torsion subgroup of $\mathbb{Q}_p / \mathbb{Z}_p$ is additively isomorphic to
$\mathbb{Z}/p^m\mathbb{Z}$. -/
noncomputable def torsionByQpModZpEquivZMod {p : ℕ} [Fact p.Prime] (m : ℕ) :
    AddSubgroup.torsionBy (QpModZp p) (p ^ m : ℤ) ≃+ ZMod (p ^ m) :=
  have hsurjZ : Surjective (PadicInt.toZModPow (p := p) m).toAddMonoidHom := fun a ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨(k : ℤ_[p]), map_intCast (PadicInt.toZModPow m) k⟩
  (QuotientAddGroup.quotientKerEquivOfSurjective _
    (surjective_padicIntToTorsionByQpModZp m)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_padicIntToTorsionByQpModZp m)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurjZ))

private def piAddMonoidHomEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] (B : Type*) [AddCommGroup B] :
    ((∀ i, G i) →+ B) ≃+ (∀ i, G i →+ B) where
  toFun Φ i :=
    { toFun := fun g ↦ Φ (Pi.single i g)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [Pi.single_add, map_add] }
  invFun ψ :=
    { toFun := fun x ↦ ∑ i, ψ i (x i)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] }
  left_inv Φ := AddMonoidHom.ext fun x ↦ by
    change (∑ i, Φ (Pi.single i (x i))) = Φ x
    rw [← map_sum, Finset.univ_sum_single x]
  right_inv ψ := funext fun i ↦ AddMonoidHom.ext fun g ↦ by
    change (∑ j, ψ j (Pi.single i g j)) = ψ i g
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := rfl

/-- Pontryagin self-duality for finite abelian $p$-groups: for every finite additive $p$-group $A$,
$\mathrm{Hom}(A, \mathbb{Q}_p / \mathbb{Z}_p)$ is additively isomorphic to $A$. -/
theorem nonempty_charDual_addEquiv {p : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) : Nonempty ((A →+ QpModZp p) ≃+ A) := by
  classical
  obtain ⟨s, ⟨eA⟩, _⟩ := AddCommGroup.existsUnique_partition_nonempty_addEquiv Fact.out A hA
  let ePre : (A →+ QpModZp p) ≃+ (AddCommGroup.partitionAbelianPGroup p s.2 →+ QpModZp p) :=
    { toFun := fun f ↦ f.comp eA.symm.toAddMonoidHom
      invFun := fun g ↦ g.comp eA.toAddMonoidHom
      left_inv := fun f ↦ AddMonoidHom.ext fun x ↦ by simp
      right_inv := fun g ↦ AddMonoidHom.ext fun x ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  let ePi := piAddMonoidHomEquiv
    (fun i : Fin (s.2.parts.sort (· ≥ ·)).length ↦ ZMod (p ^ ((s.2.parts.sort (· ≥ ·)).get i)))
    (QpModZp p)
  let eFactors :
      (∀ i : Fin (s.2.parts.sort (· ≥ ·)).length,
        ZMod (p ^ ((s.2.parts.sort (· ≥ ·)).get i)) →+ QpModZp p) ≃+
        AddCommGroup.partitionAbelianPGroup p s.2 :=
    AddEquiv.piCongrRight fun i ↦
      (ZMod.addMonoidHomEquivTorsionBy _ (QpModZp p)).trans
        (torsionByQpModZpEquivZMod ((s.2.parts.sort (· ≥ ·)).get i))
  exact ⟨ePre.trans (ePi.trans (eFactors.trans eA.symm))⟩

/-- For every finite additive $p$-group $A$, $|\mathrm{Hom}(A, \mathbb{Q}_p / \mathbb{Z}_p)| =
|A|$. -/
theorem natCard_addMonoidHom_qpModZp {p : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hA : IsAddPGroup p A) : Nat.card (A →+ QpModZp p) = Nat.card A := by
  obtain ⟨e⟩ := nonempty_charDual_addEquiv A hA
  exact Nat.card_congr e.toEquiv

/-- For every finite $\mathbb{Z}_p$-module $A$ that is an additive $p$-group,
$|\mathrm{Hom}_{\mathbb{Z}_p}(A, \mathbb{Q}_p / \mathbb{Z}_p)| = |A|$. -/
theorem natCard_padicLinearMap_qpModZp {p : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module ℤ_[p] A] [Finite A] (hA : IsAddPGroup p A) :
    Nat.card (A →ₗ[ℤ_[p]] QpModZp p) = Nat.card A := by
  rw [Nat.card_congr (padicLinearEquivAddMonoidHom hA).toEquiv, natCard_addMonoidHom_qpModZp A hA]

/-- For every finite $\mathbb{Z}_p$-module $A$ that is an additive $p$-group and $k \in
\mathbb{N}$, $|\mathrm{Hom}_{\mathbb{Z}_p}(A, (\mathbb{Q}_p / \mathbb{Z}_p)^k)| = |A|^k$. -/
theorem natCard_padicLinearMap_pi_qpModZp {p : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module ℤ_[p] A] [Finite A] (hA : IsAddPGroup p A) (k : ℕ) :
    Nat.card (A →ₗ[ℤ_[p]] (Fin k → QpModZp p)) = (Nat.card A) ^ k := by
  let e : (A →ₗ[ℤ_[p]] (Fin k → QpModZp p)) ≃ (Fin k → (A →ₗ[ℤ_[p]] QpModZp p)) :=
    ⟨fun f j ↦ (LinearMap.proj j).comp f, LinearMap.pi, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_fin,
    natCard_padicLinearMap_qpModZp A hA]

end PontryaginDuality

/-! ### 4. State Space `Xk p k` of Finitely Generated $\mathbb{Z}_p$-Modules of Rank $k$ -/

section StateSpaceXk

/-- The canonical state space $X_k$ of isomorphism classes of finitely generated
$\mathbb{Z}_p$-modules of $\mathbb{Q}_p$-rank $k$, parameterized by their torsion part in `X0 p`. -/
@[ext]
structure Xk (p k : ℕ) : Type where
  /-- Torsion isomorphism class in `X0 p`. -/
  tors : X0 p

/-- Canonical equivalence between `Xk p k` and `X0 p`. -/
def equivX0 (p k : ℕ) : Xk p k ≃ X0 p := ⟨Xk.tors, Xk.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivX0_apply {p k : ℕ} (H : Xk p k) : equivX0 p k H = H.tors := by rfl
@[simp, grind =] lemma equivX0_symm_apply {p k : ℕ} (G : X0 p) : (equivX0 p k).symm G = ⟨G⟩ := by
  rfl

instance instInhabitedXk (p k : ℕ) : Inhabited (Xk p k) := ⟨⟨default⟩⟩
instance instDecidableEqXk (p k : ℕ) : DecidableEq (Xk p k) := (equivX0 p k).decidableEq
instance instCountableXk (p k : ℕ) : Countable (Xk p k) := (equivX0 p k).injective.countable
instance instInfiniteXk (p k : ℕ) : Infinite (Xk p k) :=
  Infinite.of_injective (equivX0 p k).symm (equivX0 p k).symm.injective

/-- Canonical representative $\mathbb{Z}_p$-module attached to `H : Xk p k`:
`Group0 H.tors × (Fin k → ℤ_[p])`. -/
abbrev GroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k) : Type := Group0 H.tors × (Fin k → ℤ_[p])

/-- Predicate stating that a $\mathbb{Z}_p$-module $M$ is finitely generated over $\mathbb{Z}_p$
and has $\mathbb{Q}_p$-rank $\dim_{\mathbb{Q}_p}(\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M) = k$. -/
def IsFGPadicModuleOfRank (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] : Prop :=
  Module.Finite ℤ_[p] M ∧ Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M) = k

lemma isFGPadicModuleOfRank_def (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] :
    IsFGPadicModuleOfRank p k M =
      (Module.Finite ℤ_[p] M ∧ Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M) = k) := by rfl

@[simp, grind =]
lemma isFGPadicModuleOfRank_iff {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] :
    IsFGPadicModuleOfRank p k M ↔
      Module.Finite ℤ_[p] M ∧ Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M) = k := by rfl

private lemma subsingleton_tensor_padic_of_isAddPGroup {p : ℕ} [Fact p.Prime] {T : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] (hT : IsAddPGroup p T) :
    Subsingleton (TensorProduct ℤ_[p] ℚ_[p] T) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices hzero : ∀ z : TensorProduct ℤ_[p] ℚ_[p] T, z = 0 by rw [hzero x, hzero y]
  intro z
  refine TensorProduct.inductionOn z (fun q t ↦ ?_) fun a b ha hb ↦ by rw [ha, hb, add_zero]
  obtain ⟨m, hm⟩ := hT t
  have hp0 : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hq : q = ((p : ℤ_[p]) ^ m) • (q * ((p : ℚ_[p]) ^ m)⁻¹) := by
    change q = (((p : ℤ_[p]) ^ m : ℤ_[p]) : ℚ_[p]) * (q * ((p : ℚ_[p]) ^ m)⁻¹)
    push_cast
    rw [mul_comm ((p : ℚ_[p]) ^ m), mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  have htm : ((p : ℤ_[p]) ^ m) • t = 0 := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hm]
  rw [hq, TensorProduct.smul_tmul, htm, TensorProduct.tmul_zero]

/-- Every canonical module `GroupK H` is a finitely generated $\mathbb{Z}_p$-module of
$\mathbb{Q}_p$-rank $k$. -/
theorem isFGPadicModuleOfRank_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k) :
    IsFGPadicModuleOfRank p k (GroupK H) := by
  have : Module.Finite ℤ_[p] (Group0 H.tors) := Module.Finite.of_finite
  refine ⟨inferInstance, ?_⟩
  have : Subsingleton (TensorProduct ℤ_[p] ℚ_[p] (Group0 H.tors)) :=
    subsingleton_tensor_padic_of_isAddPGroup (isAddPGroup_group0 H.tors)
  let b := (Pi.basisFun ℤ_[p] (Fin k)).baseChange ℚ_[p]
  have : Module.Finite ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] (Fin k → ℤ_[p])) :=
    Module.Finite.of_basis b
  rw [(TensorProduct.prodRight ℤ_[p] ℚ_[p] ℚ_[p] (Group0 H.tors) (Fin k → ℤ_[p])).finrank_eq,
    Module.finrank_prod, Module.finrank_zero_of_subsingleton, zero_add,
    Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- `IsFGPadicModuleOfRank` is preserved under $\mathbb{Z}_p$-linear equivalences. -/
theorem isFGPadicModuleOfRank_congr {p k : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N] (e : M ≃ₗ[ℤ_[p]] N) :
    IsFGPadicModuleOfRank p k M ↔ IsFGPadicModuleOfRank p k N := by
  have eT := LinearEquiv.baseChange ℤ_[p] ℚ_[p] M N e
  exact ⟨fun ⟨_, hrk⟩ ↦ ⟨Module.Finite.equiv e, eT.symm.finrank_eq.trans hrk⟩,
    fun ⟨_, hrk⟩ ↦ ⟨Module.Finite.equiv e.symm, eT.finrank_eq.trans hrk⟩⟩

private noncomputable def linearEquivTorsion {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    Submodule.torsion R M ≃ₗ[R] Submodule.torsion R N where
  toFun x := ⟨e x.1, by
    obtain ⟨a, ha⟩ := x.2
    exact ⟨a, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]⟩⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)

/-- Canonical $\mathbb{Z}_p$-linear isomorphism between `Group0 H.tors` and the torsion submodule
`Submodule.torsion ℤ_[p] (GroupK H)`. -/
noncomputable def torsionGroupKEquiv {p k : ℕ} [Fact p.Prime] (H : Xk p k) :
    Group0 H.tors ≃ₗ[ℤ_[p]] Submodule.torsion ℤ_[p] (GroupK H) where
  toFun g :=
    ⟨(g, 0), by
      obtain ⟨m, hm⟩ := isAddPGroup_group0 H.tors g
      refine ⟨⟨(p : ℤ_[p]) ^ m, mem_nonZeroDivisors_of_ne_zero
        (pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))⟩, ?_⟩
      refine Prod.ext ?_ (by simp [Submonoid.smul_def])
      change ((p : ℤ_[p]) ^ m) • g = 0
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hm]⟩
  invFun x := x.1.1
  left_inv _ := by rfl
  right_inv := by
    rintro ⟨⟨g, v⟩, ⟨r, hr⟩, hrv⟩
    have hr0 : (r : ℤ_[p]) ≠ 0 := nonZeroDivisors.ne_zero hr
    have hv0 : v = 0 := funext fun j ↦
      (mul_eq_zero.mp (congr_fun (congr_arg Prod.snd hrv) j)).resolve_left hr0
    subst hv0; rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm)

@[simp, grind =]
lemma torsionGroupKEquiv_apply_val {p k : ℕ} [Fact p.Prime] (H : Xk p k) (g : Group0 H.tors) :
    (torsionGroupKEquiv H g : GroupK H) = (g, 0) := by rfl

/-- Classification of finitely generated $\mathbb{Z}_p$-modules of $\mathbb{Q}_p$-rank $k$: every
such module $M$ is $\mathbb{Z}_p$-linearly isomorphic to `GroupK H` for a unique `H : Xk p k`. -/
theorem existsUnique_xk_linearEquiv {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) :
    ∃! H : Xk p k, Nonempty (M ≃ₗ[ℤ_[p]] GroupK H) := by
  classical
  have := hM.1
  obtain ⟨n, ι, _, q, hq, e, ⟨ePID⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ_[p]) (M := M)
  have hq_ne : ∀ i : ι, q i ^ e i ≠ 0 := fun i ↦ pow_ne_zero (e i) (hq i).ne_zero
  have : ∀ i : ι, Finite (ℤ_[p] ⧸ Ideal.span {q i ^ e i}) := fun i ↦
    PadicInt.finite_quotient_span (hq_ne i)
  let T₁ := ∀ i : ι, ℤ_[p] ⧸ Ideal.span {q i ^ e i}
  have hcardT₁ : Nat.card T₁ = p ^ (∑ i : ι, (q i ^ e i).valuation) := by
    rw [Nat.card_pi]
    simp_rw [PadicInt.natCard_quotient_span (hq_ne _), Finset.prod_pow_eq_pow_sum]
  have hT₁_pgroup : IsAddPGroup p T₁ := IsAddPGroup.of_card hcardT₁
  let G₀ : X0 p := classOf0 p T₁ hT₁_pgroup
  obtain ⟨eT₁_add⟩ := nonempty_addEquiv_group0_classOf0 p T₁ hT₁_pgroup
  let eT₀ : (⨁ i : ι, ℤ_[p] ⧸ Ideal.span {q i ^ e i}) ≃ₗ[ℤ_[p]] Group0 G₀ :=
    (DirectSum.linearEquivFunOnFintype ℤ_[p] ι _).trans
      ((padicLinearEquivEquivAddEquiv (isAddPGroup_group0 G₀)).symm eT₁_add).symm
  let eMn : M ≃ₗ[ℤ_[p]] GroupK (⟨G₀⟩ : Xk p n) :=
    ePID.trans (((Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (Fin n)).prodCongr eT₀).trans
      (LinearEquiv.prodComm ℤ_[p] (Fin n → ℤ_[p]) (Group0 G₀)))
  have hn_rk : IsFGPadicModuleOfRank p n M :=
    (isFGPadicModuleOfRank_congr eMn).mpr (isFGPadicModuleOfRank_groupK (⟨G₀⟩ : Xk p n))
  have hnk : n = k := hn_rk.2.symm.trans hM.2
  subst hnk
  refine ⟨⟨G₀⟩, ⟨eMn⟩, fun H ⟨eMH⟩ ↦ ?_⟩
  have hIso0 : Nonempty (Group0 H.tors ≃+ Group0 G₀) :=
    ⟨((torsionGroupKEquiv H).trans
      ((linearEquivTorsion (eMn.symm.trans eMH)).symm.trans
        (torsionGroupKEquiv ⟨G₀⟩).symm)).toAddEquiv⟩
  ext1
  exact (isFiniteAbelianPGroupReps_group0 Fact.out).injective hIso0

/-- Map a finitely generated $\mathbb{Z}_p$-module $M$ of $\mathbb{Q}_p$-rank $k$ to its canonical
isomorphism class in `Xk p k`. -/
noncomputable def classOfK (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) : Xk p k :=
  (existsUnique_xk_linearEquiv hM).choose

lemma classOfK_def (p k : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) :
    classOfK p k M hM = (existsUnique_xk_linearEquiv hM).choose := by rfl

/-- The canonical representative `GroupK (classOfK p k M hM)` is $\mathbb{Z}_p$-linearly
isomorphic to $M$. -/
theorem nonempty_linearEquiv_groupK_classOfK (p k : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) :
    Nonempty (GroupK (classOfK p k M hM) ≃ₗ[ℤ_[p]] M) := by
  obtain ⟨e⟩ := (existsUnique_xk_linearEquiv hM).choose_spec.1
  exact ⟨e.symm⟩

/-- Classifying `GroupK H` recovers `H`. -/
@[simp, grind =]
theorem classOfK_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (hH : IsFGPadicModuleOfRank p k (GroupK H)) :
    classOfK p k (GroupK H) hH = H :=
  ((existsUnique_xk_linearEquiv hH).choose_spec.2 H ⟨LinearEquiv.refl ℤ_[p] (GroupK H)⟩).symm

/-- For any finitely generated $\mathbb{Z}_p$-module $M$ of rank $k$, `Submodule.torsion ℤ_[p] M`
is $\mathbb{Z}_p$-linearly isomorphic to `Group0 (classOfK p k M hM).tors`. -/
theorem nonempty_linearEquiv_torsion_classOfK (p k : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) :
    Nonempty (Submodule.torsion ℤ_[p] M ≃ₗ[ℤ_[p]] Group0 (classOfK p k M hM).tors) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_groupK_classOfK p k M hM
  exact ⟨(linearEquivTorsion e.symm).trans (torsionGroupKEquiv (classOfK p k M hM)).symm⟩

/-- The torsion submodule of a finitely generated $\mathbb{Z}_p$-module $M$ of rank $k$ is finite,
is an additive $p$-group, and its `classOf0` equals `(classOfK p k M hM).tors`. -/
theorem classOfK_tors_eq_classOf0_torsion (p k : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p] M] (hM : IsFGPadicModuleOfRank p k M) :
    ∃ (_ : Finite (Submodule.torsion ℤ_[p] M)) (hT : IsAddPGroup p (Submodule.torsion ℤ_[p] M)),
      (classOfK p k M hM).tors = classOf0 p (Submodule.torsion ℤ_[p] M) hT := by
  obtain ⟨e⟩ := nonempty_linearEquiv_torsion_classOfK p k M hM
  have hFin : Finite (Submodule.torsion ℤ_[p] M) := Finite.of_equiv _ e.symm.toEquiv
  have hP : IsAddPGroup p (Submodule.torsion ℤ_[p] M) := fun x ↦ by
    obtain ⟨m, hm⟩ := isAddPGroup_group0 (classOfK p k M hM).tors (e x)
    exact ⟨m, e.injective (by rw [map_nsmul, hm, map_zero])⟩
  refine ⟨hFin, hP, ?_⟩
  rw [← classOf0_group0 (classOfK p k M hM).tors (isAddPGroup_group0 _), classOf0_eq_iff]
  exact ⟨e.symm.toAddEquiv⟩

end StateSpaceXk

/-! ### 5. Compact Haar Probability Measure and Cohen–Lenstra Weights -/

section HaarAndCohenLenstra

/-- Normalized additive Haar probability measure on a compact topological additive group $K$,
scaled so that `⊤ : PositiveCompacts K` has measure $1$. -/
noncomputable def haarProb (K : Type*) [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Measure K :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts K)

lemma haarProb_def (K : Type*) [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    haarProb K = Measure.addHaarMeasure (⊤ : PositiveCompacts K) := by rfl

section HaarProperties

variable {K K₁ K₂ : Type*}
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
  [MeasurableSpace K₁] [BorelSpace K₁]
  [AddCommGroup K₂] [TopologicalSpace K₂] [IsTopologicalAddGroup K₂] [CompactSpace K₂]
  [MeasurableSpace K₂] [BorelSpace K₂]

instance instIsAddHaarMeasureHaarProb : (haarProb K).IsAddHaarMeasure := by
  rw [haarProb_def]; infer_instance

instance instIsProbabilityMeasureHaarProb : IsProbabilityMeasure (haarProb K) where
  measure_univ := by
    rw [haarProb_def, ← PositiveCompacts.coe_top (α := K)]
    exact Measure.addHaarMeasure_self

/-- Uniqueness of the Haar probability measure on a second-countable compact additive group. -/
theorem eq_haarProb_of_isProbability_isAddLeftInvariant [SecondCountableTopology K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] : μ = haarProb K := by
  rw [haarProb_def]
  refine ((Measure.addHaarMeasure_eq_iff (⊤ : PositiveCompacts K) μ).mpr ?_).symm
  rw [PositiveCompacts.coe_top]; exact measure_univ

/-- Pushforward of `haarProb` along any continuous surjective `AddMonoidHom` equals `haarProb`. -/
theorem haarProb_map_of_surjective (f : K₁ →+ K₂) (hf : Continuous f) (hsurj : Surjective f) :
    (haarProb K₁).map f = haarProb K₂ :=
  (f.measurePreserving (μ := haarProb K₁) (ν := haarProb K₂) hf hsurj
    (by rw [measure_univ, measure_univ])).map_eq

/-- Every continuous surjective `AddMonoidHom` is measure-preserving for `haarProb`. -/
theorem measurePreserving_haarProb_of_surjective (f : K₁ →+ K₂) (hf : Continuous f)
    (hsurj : Surjective f) : MeasurePreserving f (haarProb K₁) (haarProb K₂) :=
  f.measurePreserving hf hsurj (by rw [measure_univ, measure_univ])

/-- Pushforward of `haarProb` under a continuous additive isomorphism `e : K₁ ≃+ K₂`. -/
theorem haarProb_map_addEquiv (e : K₁ ≃+ K₂) (he : Continuous e) :
    (haarProb K₁).map e = haarProb K₂ :=
  haarProb_map_of_surjective e.toAddMonoidHom he e.surjective

/-- Binary product compatibility for `haarProb` on second-countable compact additive groups. -/
theorem haarProb_prod [SecondCountableTopology K₁] [SecondCountableTopology K₂] :
    (haarProb K₁).prod (haarProb K₂) = haarProb (K₁ × K₂) :=
  eq_haarProb_of_isProbability_isAddLeftInvariant ((haarProb K₁).prod (haarProb K₂))

/-- Finite product compatibility for `haarProb` on `Fin n → K`. -/
theorem haarProb_pi [SecondCountableTopology K] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ haarProb K) = haarProb (Fin n → K) := by
  have : (Measure.pi (fun _ : Fin n ↦ haarProb K)).IsAddLeftInvariant := by
    rw [← forall_measure_preimage_add_iff]
    intro x A hA
    exact (measurePreserving_pi _ _ fun i ↦
      measurePreserving_add_left (haarProb K) (x i)).measure_preimage hA.nullMeasurableSet
  exact eq_haarProb_of_isProbability_isAddLeftInvariant _

/-- Every open additive subgroup of a compact topological additive group has finite index. -/
theorem finiteIndex_of_isOpen_addSubgroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] {U : AddSubgroup G} (hU : IsOpen (U : Set G)) :
    U.FiniteIndex := by
  have : DiscreteTopology (G ⧸ U) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine isOpen_coinduced.mpr ?_
    change IsOpen ((QuotientAddGroup.mk : G → G ⧸ U) ⁻¹' {QuotientAddGroup.mk x})
    have hpre : ((QuotientAddGroup.mk : G → G ⧸ U) ⁻¹' {QuotientAddGroup.mk x}) =
        (x + ·) '' (U : Set G) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, QuotientAddGroup.eq, mem_image]
      exact ⟨fun hy ↦ ⟨-(-y + x), U.neg_mem hy, by abel⟩,
        fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa using U.neg_mem hu⟩
    rw [hpre]
    exact isOpenMap_add_left x _ hU
  have : Finite (G ⧸ U) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- The `haarProb` measure of any coset `x + U` of an open additive subgroup `U ≤ K` equals
`(U.index : ℝ≥0∞)⁻¹`. -/
theorem haarProb_coset_of_isOpen {U : AddSubgroup K} (hU : IsOpen (U : Set K)) (x : K) :
    haarProb K ((x + ·) '' (U : Set K)) = (U.index : ℝ≥0∞)⁻¹ := by
  have : U.FiniteIndex := finiteIndex_of_isOpen_addSubgroup hU
  have himg : (x + ·) '' (U : Set K) = (-x + ·) ⁻¹' (U : Set K) := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa using hu, fun hy ↦ ⟨-x + y, hy, by abel⟩⟩
  rw [himg, measure_preimage_add (haarProb K) (-x) (U : Set K)]
  have hind := MeasureTheory.AddSubgroup.index_mul_measure U hU.measurableSet (haarProb K)
  rw [measure_univ, mul_comm] at hind
  exact ENNReal.eq_inv_of_mul_eq_one_left hind

/-- Real-valued `haarProb` measure of any coset `x + U` of an open additive subgroup `U ≤ K`. -/
theorem haarProb_real_coset_of_isOpen {U : AddSubgroup K} (hU : IsOpen (U : Set K)) (x : K) :
    (haarProb K).real ((x + ·) '' (U : Set K)) = (U.index : ℝ)⁻¹ := by
  rw [Measure.real_def, haarProb_coset_of_isOpen hU x, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- On any finite discrete additive group $G$, `haarProb G` assigns mass `(|G| : ℝ)⁻¹` to every
singleton. -/
theorem haarProb_real_singleton_of_finite {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (x : G) :
    (haarProb G).real ({x} : Set G) = (Nat.card G : ℝ)⁻¹ := by
  have : CompactSpace G := Finite.compactSpace
  have : IsTopologicalAddGroup G :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have hset : ({x} : Set G) = (x + ·) '' ((⊥ : AddSubgroup G) : Set G) := by ext y; simp [eq_comm]
  rw [hset, haarProb_real_coset_of_isOpen (isOpen_discrete _), AddSubgroup.index_bot]

end HaarProperties

/-- The Cohen–Lenstra normalization constant $c_0 = \prod_{i=1}^\infty (1 - p^{-i})$. -/
noncomputable def c0 (p : ℕ) : ℝ := NumberTheory.CohenLenstra.cohenLenstraConst p

lemma c0_def (p : ℕ) : c0 p = NumberTheory.CohenLenstra.cohenLenstraConst p := by rfl

/-- The rank-$k$ Cohen–Lenstra normalization constant
$c_k = \prod_{j=0}^\infty (1 - p^{-(j+k+1)}) = \prod_{i=k+1}^\infty (1 - p^{-i})$. -/
noncomputable def ck (p k : ℕ) : ℝ := ∏' j : ℕ, (1 - ((p : ℝ) ^ (j + k + 1))⁻¹)

lemma ck_def (p k : ℕ) : ck p k = ∏' j : ℕ, (1 - ((p : ℝ) ^ (j + k + 1))⁻¹) := by rfl

/-- At $k = 0$, $c_0(p) = c_k(p, 0)$. -/
@[simp, grind =]
theorem ck_zero (p : ℕ) : ck p 0 = c0 p := by
  simp only [ck_def, c0_def, NumberTheory.CohenLenstra.cohenLenstraConst_def, add_zero]

private lemma euler_factor_pos {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < 1 - ((p : ℝ) ^ (i + 1))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (Nat.succ_ne_zero i)))

/-- For every prime $p$, $c_0(p) > 0$. -/
theorem c0_pos {p : ℕ} (hp : p.Prime) : 0 < c0 p := by
  rw [c0_def]; exact NumberTheory.CohenLenstra.cohenLenstraConst_pos hp

/-- Convergent infinite product representation of `ck p k` as
$c_0 / \prod_{j < k} (1 - p^{-(j+1)})$. -/
theorem hasProd_ck_eq_div {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HasProd (fun j : ℕ ↦ 1 - ((p : ℝ) ^ (j + k + 1))⁻¹)
      (c0 p / ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) := by
  let f : ℕ → ℝ := fun i ↦ 1 - ((p : ℝ) ^ (i + 1))⁻¹
  let u : ℕ → ℝˣ := fun i ↦ Units.mk0 (f i) (euler_factor_pos hp i).ne'
  let U0 : ℝˣ := Units.mk0 (c0 p) (c0_pos hp).ne'
  have hf_prod : HasProd f (c0 p) := by
    rw [c0_def]; exact NumberTheory.CohenLenstra.hasProd_cohenLenstraConst hp
  have hu_prod : HasProd u U0 := by
    rw [HasProd, Units.isEmbedding_val₀.tendsto_nhds_iff]
    exact hf_prod.congr fun _ ↦ by simp [u, f]
  have hval := ((hasProd_nat_add_iff' k).mpr hu_prod).map (Units.coeHom ℝ) Units.continuous_val
  simpa only [Function.comp_def, Units.coeHom_apply, Units.val_div_eq_div_val, Units.coe_prod,
    Units.val_mk0, f, u, U0, add_assoc] using hval

/-- `ck p k` equals $c_0(p) / \prod_{j < k} (1 - p^{-(j+1)})$. -/
theorem ck_eq_c0_div_prod {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ck p k = c0 p / ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  rw [ck_def, (hasProd_ck_eq_div hp k).tprod_eq]

/-- Product identity $c_0 = \bigl(\prod_{j=0}^{k-1} (1 - p^{-(j+1)})\bigr) c_k$. -/
theorem c0_eq_prod_mul_ck {p : ℕ} (hp : p.Prime) (k : ℕ) :
    c0 p = (∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹)) * ck p k := by
  rw [ck_eq_c0_div_prod hp k,
    mul_div_cancel₀ _ (Finset.prod_pos fun j _ ↦ euler_factor_pos hp j).ne']

/-- Explicit formula $c_1 = \frac{p}{p - 1} c_0$. -/
theorem c1_eq {p : ℕ} (hp : p.Prime) : ck p 1 = ((p : ℝ) / ((p : ℝ) - 1)) * c0 p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  rw [ck_eq_c0_div_prod hp 1, Finset.prod_range_one, zero_add, pow_one]
  field_simp [hp0, hp1]

/-- For every prime $p$ and $k \in \mathbb{N}$, $c_k(p, k) > 0$. -/
theorem ck_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < ck p k := by
  rw [ck_eq_c0_div_prod hp k]
  exact div_pos (c0_pos hp) (Finset.prod_pos fun j _ ↦ euler_factor_pos hp j)

/-- As $k \to \infty$, the normalization constants $c_k$ converge to $1$. -/
theorem tendsto_ck_one {p : ℕ} (hp : p.Prime) : Tendsto (ck p) atTop (nhds 1) := by
  have hf_prod : HasProd (fun j : ℕ ↦ 1 - ((p : ℝ) ^ (j + 1))⁻¹) (c0 p) := by
    rw [c0_def]; exact NumberTheory.CohenLenstra.hasProd_cohenLenstraConst hp
  have hdiv :
      Tendsto (fun k : ℕ ↦ c0 p / ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹))
        atTop (nhds (c0 p / c0 p)) :=
    tendsto_const_nhds.div (hf_prod.comp tendsto_finset_range) (c0_pos hp).ne'
  rw [div_self (c0_pos hp).ne'] at hdiv
  exact hdiv.congr fun k ↦ (ck_eq_c0_div_prod hp k).symm

/-- The Cohen–Lenstra probability weight $\mu_0(G) = c_0 / |\mathrm{Aut}(G)|$ on `X0 p`. -/
noncomputable def mu0 (p : ℕ) [Fact p.Prime] (G : X0 p) : ℝ :=
  NumberTheory.CohenLenstra.cohenLenstraWeight p (Group0 G)

lemma mu0_def (p : ℕ) [Fact p.Prime] :
    mu0 p = fun G : X0 p ↦ NumberTheory.CohenLenstra.cohenLenstraWeight p (Group0 G) := by rfl

@[simp, grind =]
lemma mu0_apply {p : ℕ} [Fact p.Prime] (G : X0 p) :
    mu0 p G = c0 p * (Nat.card (Group0 G ≃+ Group0 G) : ℝ)⁻¹ := by
  change NumberTheory.CohenLenstra.cohenLenstraWeight p (Group0 G) = _
  rw [NumberTheory.CohenLenstra.cohenLenstraWeight_def, c0_def]

/-- The rank-$k$ Cohen–Lenstra probability weight
$\mu_k(H) = c_k / (|H_{\mathrm{tors}}|^k |\mathrm{Aut}(H_{\mathrm{tors}})|)$ on `Xk p k`. -/
noncomputable def muk (p k : ℕ) (H : Xk p k) : ℝ :=
  ck p k / ((Nat.card (Group0 H.tors) : ℝ) ^ k * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ))

lemma muk_def (p k : ℕ) :
    muk p k = fun H : Xk p k ↦
      ck p k / ((Nat.card (Group0 H.tors) : ℝ) ^ k *
        (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ)) := by rfl

@[simp, grind =]
lemma muk_apply (p k : ℕ) (H : Xk p k) :
    muk p k H = ck p k / ((Nat.card (Group0 H.tors) : ℝ) ^ k *
      (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ)) := by rfl

/-- Every state `G : X0 p` has strictly positive Cohen–Lenstra weight $\mu_0(G) > 0$. -/
theorem mu0_pos {p : ℕ} [Fact p.Prime] (G : X0 p) : 0 < mu0 p G :=
  NumberTheory.CohenLenstra.cohenLenstraWeight_pos Fact.out (Group0 G)

/-- The Cohen–Lenstra weights $\mu_0$ sum to $1$ over `X0 p`. -/
theorem hasSum_mu0_one (p : ℕ) [Fact p.Prime] : HasSum (mu0 p) 1 := by
  rw [mu0_def]
  exact NumberTheory.CohenLenstra.hasSum_cohenLenstraWeight_one Fact.out
    (isFiniteAbelianPGroupReps_group0 Fact.out)

/-- Total mass identity $\sum_{G \in X_0} \mu_0(G) = 1$. -/
theorem tsum_mu0 (p : ℕ) [Fact p.Prime] : (∑' G : X0 p, mu0 p G) = 1 :=
  (hasSum_mu0_one p).tsum_eq

/-- Every state `H : Xk p k` has strictly positive Cohen–Lenstra weight $\mu_k(H) > 0$. -/
theorem muk_pos {p k : ℕ} [Fact p.Prime] (H : Xk p k) : 0 < muk p k H := by
  rw [muk_apply]
  have hp : p.Prime := Fact.out
  have hcard : 0 < (Nat.card (Group0 H.tors) : ℝ) := by
    rw [natCard_group0 hp, Nat.cast_pow]
    exact pow_pos (Nat.cast_pos.mpr hp.pos) _
  have haut : 0 < (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) :=
    Nat.cast_pos.mpr (AddCommGroup.natCard_addAut_pos (Group0 H.tors))
  exact div_pos (ck_pos hp k) (mul_pos (pow_pos hcard k) haut)

/-- At $k = 0$, $\mu_0(H_{\mathrm{tors}}) = \mu_k(H)$. -/
@[grind =]
theorem muk_zero_eq_mu0 {p : ℕ} [Fact p.Prime] (H : Xk p 0) :
    muk p 0 H = mu0 p H.tors := by
  rw [muk_apply, ck_zero, pow_zero, one_mul, mu0_apply, div_eq_mul_inv]

end HaarAndCohenLenstra

end Papers.arxiv_2408_06492
