module

public import PaperLib.LinearAlgebra.NearVectorSpace.Dimension
public import Papers.arxiv_2407_17134.Additions
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Boonzaaier, Sophie Marques,
   Daniella Moore, "Distributive decomposition of near-vector spaces", arXiv:2407.17134,
   https://arxiv.org/abs/2407.17134, DOI: https://doi.org/10.1142/s021949882650088x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Distributive Decomposition of a Regular Near-Vector Space (Section 4 through Theorem 4.3)

Formalization of Section 4 through Theorem 4.3 (`\label{Vu}`–`\label{thm1}`) of
*Distributive decomposition of near-vector spaces* (`arXiv:2407.17134v1`) on canonical
`PaperLib.LinearAlgebra.NearVectorSpace` carriers under standard Lean axioms:

1. **Lemma 4.1 (`\label{Vu}`)**: the `(F_u)_d`-vector space structure on
   `quasiKernelAt F u hu hu0` (`lemma_4_1_1`, `quasiKernelAt_nearVectorSpace`), the twisted
   `(F_{lam u})_d`-vector space `TwistedQuasiKernelAt hu hu0 hlam` (`lemma_4_1_2`), and the
   near-vector space isomorphisms `(id, η)` (`lemma_4_1_3`) and `(θ, η)` (`lemma_4_1_4`).
2. **Corollary 4.2 (`\label{deltabasis}`)**: scaling a `(F_u)_d`-basis `B` of `Q_u(V)` by `δ ≠ 0`
   produces a `(F_{δ u})_d`-basis `deltaBasis B hδ` of `Q_{δ u}(V)` (`corollary_4_2`).
3. **Theorem 4.3 (`\label{thm1}`)**: ten equivalent characterizations of regularity for a
   nontrivial left near-vector space (`Thm43Cond1`–`Thm43Cond10`, `theorem_4_3`), following the
   paper's equivalence chain together with `theorem_4_3_cond8_rat_witness` and
   `theorem_4_3_cond8_literal_counterexample` refuting the missing `i ≠ j` side condition in the
   literal wording of `(8)`.
-/

public section

namespace Papers.arxiv_2407_17134

open NearVectorSpace LeftNearField
open scoped NearVectorSpace.CoordinateSpace NearVectorSpace.Decomposition

/-! ### 1. Lemma 4.1: Vector space structures on `Q_u(V)` and twisted actions -/

section Lemma41

variable {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V] [NearVectorSpace F V]

/-- **Lemma 4.1(1)** (`\label{Vu}`): `Q_u(V) = quasiKernelAt F u hu hu0` is a left vector space
over the distributive division subring `(F_u)_d`. -/
@[instance_reducible]
noncomputable def lemma_4_1_1 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    Module (DistributiveSubring (InducedNearField F u hu hu0)) (quasiKernelAt F u hu hu0) :=
  instModuleDistributiveSubringQuasiKernelAt hu hu0

/-- **Lemma 4.1(1)** (`\label{Vu}`): the `(F_u)_d`-vector space `Q_u(V)` carries a canonical
`NearVectorSpace` structure over `(F_u)_d` via `NearVectorSpace.ofModule`. -/
theorem quasiKernelAt_nearVectorSpace {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    NearVectorSpace (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0) :=
  @NearVectorSpace.ofModule _ _ _ _ (lemma_4_1_1 hu hu0)

/-- Thin wrapper over `quasiKernelAt F u hu hu0` carrying the twisted `(F_{lam u})_d`-action
`α ⋆ v = (lam⁻¹ * α * lam) • v` for Lemma 4.1(2)–(3). -/
structure TwistedQuasiKernelAt {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (_hlam : lam ≠ 0) : Type _ where
  /-- The underlying vector in `quasiKernelAt F u hu hu0`. -/
  val : quasiKernelAt F u hu hu0

namespace TwistedQuasiKernelAt

section Ops

variable {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0} {lam : F} {hlam : lam ≠ 0}

/-- Extensionality for `TwistedQuasiKernelAt`. -/
@[ext] theorem ext {x y : TwistedQuasiKernelAt hu hu0 hlam} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance instAddCommGroup : AddCommGroup (TwistedQuasiKernelAt hu hu0 hlam) where
  add x y := ⟨x.val + y.val⟩; add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩; zero_add a := ext (zero_add a.val); add_zero a := ext (add_zero a.val)
  nsmul n x := ⟨n • x.val⟩; nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n); neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  zsmul k x := ⟨k • x.val⟩; zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel a := ext (neg_add_cancel a.val); add_comm a b := ext (add_comm a.val b.val)

noncomputable instance instModule :
    Module (DistributiveSubring (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0))) (TwistedQuasiKernelAt hu hu0 hlam) where
  smul α v := ⟨(inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm α • v.val⟩
  one_smul v := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm 1 • v.val = v.val
    rw [map_one, _root_.one_smul])
  mul_smul α β v := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm (α * β) • v.val = _ • (_ • _)
    rw [map_mul, SemigroupAction.mul_smul])
  smul_zero α := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm α •
      (0 : quasiKernelAt F u hu hu0) = 0; rw [_root_.smul_zero])
  smul_add α x y := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm α • (x.val + y.val) =
      _ • x.val + _ • y.val; rw [_root_.smul_add])
  add_smul α β v := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm (α + β) • v.val =
      _ • v.val + _ • v.val; rw [map_add, _root_.add_smul])
  zero_smul v := ext (by
    change (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm 0 • v.val = 0
    rw [map_zero, _root_.zero_smul])

/-- Projecting a constructed `TwistedQuasiKernelAt` returns the wrapped vector. -/
@[simp] theorem mk_val (v : quasiKernelAt F u hu hu0) :
    (⟨v⟩ : TwistedQuasiKernelAt hu hu0 hlam).val = v := by rfl

/-- Underlying vector of `0 : TwistedQuasiKernelAt hu hu0 hlam`. -/
@[simp] theorem zero_val : (0 : TwistedQuasiKernelAt hu hu0 hlam).val = 0 := by rfl

/-- Underlying vector of `x + y` in `TwistedQuasiKernelAt hu hu0 hlam`. -/
@[simp] theorem add_val (x y : TwistedQuasiKernelAt hu hu0 hlam) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying vector of `-x` in `TwistedQuasiKernelAt hu hu0 hlam`. -/
@[simp] theorem neg_val (x : TwistedQuasiKernelAt hu hu0 hlam) : (-x).val = -x.val := by rfl

/-- Underlying vector of `x - y` in `TwistedQuasiKernelAt hu hu0 hlam`. -/
@[simp] theorem sub_val (x y : TwistedQuasiKernelAt hu hu0 hlam) :
    (x - y).val = x.val - y.val := by rfl

/-- Underlying vector of `α • v` in `TwistedQuasiKernelAt hu hu0 hlam`. -/
@[simp] theorem smul_val
    (α : DistributiveSubring (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0))) (v : TwistedQuasiKernelAt hu hu0 hlam) :
    (α • v).val = (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).symm α • v.val := by rfl

/-- Ambient vector formula for the twisted action: `α ⋆ v = (lam⁻¹ * α * lam) • v`. -/
theorem coe_smul_val
    (α : DistributiveSubring (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0))) (v : TwistedQuasiKernelAt hu hu0 hlam) :
    ((α • v).val : V) =
      (lam⁻¹ * (α : InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
        (NearVectorSpace.smul_ne_zero hlam hu0)).val * lam) • (v.val : V) := by
  rw [smul_val, quasiKernelAt_coe_smul, inducedNearFieldDistributiveRingEquiv_symm_apply]

instance instNearVectorSpace :
    NearVectorSpace (DistributiveSubring (InducedNearField F (lam • u)
      (smul_mem_quasiKernel hu lam) (NearVectorSpace.smul_ne_zero hlam hu0)))
      (TwistedQuasiKernelAt hu hu0 hlam) :=
  NearVectorSpace.ofModule

end Ops

end TwistedQuasiKernelAt

/-- **Lemma 4.1(2)** (`\label{Vu}`): `Q_u(V)` is a left vector space over `(F_{lam u})_d` under
the twisted scalar action `α ⋆ v = (lam⁻¹ * α * lam) • v`. -/
@[instance_reducible]
noncomputable def lemma_4_1_2 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    Module (DistributiveSubring (InducedNearField F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0))) (TwistedQuasiKernelAt hu hu0 hlam) :=
  TwistedQuasiKernelAt.instModule

/-- **Lemma 4.1(3)** (`\label{Vu}`): `(id, η)` is a near-vector space isomorphism from
`(Q_u(V), +, •)` over `(F_u)_d` to `(Q_u(V), +, ⋆)` over `(F_{lam u})_d`, where
`η(α) = lam * α * lam⁻¹`. -/
noncomputable def lemma_4_1_3 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    NearVectorSpaceEquiv (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toMulEquiv
      (quasiKernelAt F u hu hu0) (TwistedQuasiKernelAt hu hu0 hlam) where
  toFun v := ⟨v⟩; invFun v := v.val; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := TwistedQuasiKernelAt.ext rfl
  map_smul' α v := TwistedQuasiKernelAt.ext (by
    change (⟨α • v⟩ : TwistedQuasiKernelAt hu hu0 hlam).val =
      ((inducedNearFieldDistributiveRingEquiv hu hu0 hlam α) •
        (⟨v⟩ : TwistedQuasiKernelAt hu hu0 hlam)).val
    rw [TwistedQuasiKernelAt.smul_val, TwistedQuasiKernelAt.mk_val, RingEquiv.symm_apply_apply])

/-- Evaluation of `lemma_4_1_3`. -/
@[simp] theorem lemma_4_1_3_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (v : quasiKernelAt F u hu hu0) :
    lemma_4_1_3 hu hu0 hlam v = ⟨v⟩ := by rfl

/-- Evaluation of the inverse of `lemma_4_1_3`. -/
@[simp] theorem lemma_4_1_3_symm_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (w : TwistedQuasiKernelAt hu hu0 hlam) :
    (lemma_4_1_3 hu hu0 hlam).symm w = w.val :=
  (lemma_4_1_3 hu hu0 hlam).injective (by rw [NearVectorSpaceEquiv.apply_symm_apply]; rfl)

/-- **Lemma 4.1(4)** (`\label{Vu}`, semilinear equivalence form): `v ↦ lam • v` is an
`η`-semilinear equivalence from `Q_u(V)` over `(F_u)_d` to `Q_{lam u}(V)` over `(F_{lam u})_d`. -/
noncomputable def lemma_4_1_4_semilinear {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    quasiKernelAt F u hu hu0 ≃ₛₗ[(inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toRingHom]
      quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam)
        (NearVectorSpace.smul_ne_zero hlam hu0) :=
  quasiKernelAtSmulEquiv hu hu0 hlam

/-- **Lemma 4.1(4)** (`\label{Vu}`, near-vector space isomorphism form): `(θ, η)` with
`θ(v) = lam • v` and `η(α) = lam * α * lam⁻¹` is a near-vector space isomorphism from `Q_u(V)`
over `(F_u)_d` to `Q_{lam u}(V)` over `(F_{lam u})_d`. -/
noncomputable def lemma_4_1_4 {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) :
    NearVectorSpaceEquiv (inducedNearFieldDistributiveRingEquiv hu hu0 hlam).toMulEquiv
      (quasiKernelAt F u hu hu0)
      (quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam)
        (NearVectorSpace.smul_ne_zero hlam hu0)) where
  toAddEquiv := (quasiKernelAtSmulEquiv hu hu0 hlam).toAddEquiv
  map_smul' α v := (quasiKernelAtSmulEquiv hu hu0 hlam).map_smul' α v

/-- Evaluation of `lemma_4_1_4` in `V`. -/
@[simp] theorem lemma_4_1_4_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (v : quasiKernelAt F u hu hu0) :
    ((lemma_4_1_4 hu hu0 hlam v : quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0)) : V) = lam • (v : V) :=
  quasiKernelAtSmulEquiv_apply hu hu0 hlam v

/-- Evaluation of the inverse of `lemma_4_1_4` in `V`. -/
@[simp] theorem lemma_4_1_4_symm_apply {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {lam : F} (hlam : lam ≠ 0) (w : quasiKernelAt F (lam • u) (smul_mem_quasiKernel hu lam)
      (NearVectorSpace.smul_ne_zero hlam hu0)) :
    (((lemma_4_1_4 hu hu0 hlam).symm w : quasiKernelAt F u hu hu0) : V) = lam⁻¹ • (w : V) := by
  have h := congrArg (fun x : quasiKernelAt F (lam • u) _ _ ↦ (x : V))
    ((lemma_4_1_4 hu hu0 hlam).apply_symm_apply w)
  rw [lemma_4_1_4_apply] at h; rw [← h, NearVectorSpace.inv_smul_smul hlam]

end Lemma41

/-! ### 2. Corollary 4.2: Scaled bases for `Q_{δ u}(V)` -/

section Corollary42

private noncomputable def semilinearMapBasis {κ R₁ R₂ M₁ M₂ : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (heM : ∀ (r : R₁) (x : M₁), eM (r • x) = eR r • eM x)
    (B : Module.Basis κ R₁ M₁) : Module.Basis κ R₂ M₂ :=
  Module.Basis.ofRepr
    { toFun := fun x ↦ (B.repr (eM.symm x)).mapRange eR (map_zero eR)
      invFun := fun c ↦ eM (B.repr.symm (c.mapRange eR.symm (map_zero eR.symm)))
      left_inv := fun x ↦ by
        have h : ((B.repr (eM.symm x)).mapRange eR (map_zero eR)).mapRange eR.symm
            (map_zero eR.symm) = B.repr (eM.symm x) := by ext i; simp
        dsimp only; rw [h, B.repr.symm_apply_apply, eM.apply_symm_apply]
      right_inv := fun c ↦ by
        dsimp only; rw [eM.symm_apply_apply, B.repr.apply_symm_apply]; ext; simp
      map_add' := fun x y ↦ by ext i; simp [Finsupp.mapRange_apply]
      map_smul' := fun r x ↦ by
        have hsymm : eM.symm (r • x) = eR.symm r • eM.symm x := eM.injective (by
          rw [eM.apply_symm_apply, heM, eR.apply_symm_apply, eM.apply_symm_apply])
        ext i; rw [Finsupp.mapRange_apply, hsymm, LinearEquiv.map_smul, Finsupp.smul_apply,
          smul_eq_mul, _root_.map_mul, RingEquiv.apply_symm_apply]; rfl }

private theorem semilinearMapBasis_apply {κ R₁ R₂ M₁ M₂ : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (heM : ∀ (r : R₁) (x : M₁), eM (r • x) = eR r • eM x)
    (B : Module.Basis κ R₁ M₁) (k : κ) : semilinearMapBasis eR eM heM B k = eM (B k) := by
  rw [semilinearMapBasis, Module.Basis.coe_ofRepr]
  change eM (B.repr.symm ((Finsupp.single k (1 : R₂)).mapRange eR.symm (map_zero eR.symm))) = _
  rw [Finsupp.mapRange_single, map_one, B.repr_symm_single_one]

/-- **Corollary 4.2** (`\label{deltabasis}`): given a `(F_u)_d`-basis `B` of `Q_u(V)` and `δ ≠ 0`,
`deltaBasis B hδ` is the `(F_{δ u})_d`-basis `{δ b | b ∈ B}` of `Q_{δ u}(V)`. -/
noncomputable def deltaBasis {F V κ : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    (B : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)) {δ : F} (hδ : δ ≠ 0) :
    Module.Basis κ (DistributiveSubring (InducedNearField F (δ • u) (smul_mem_quasiKernel hu δ)
      (NearVectorSpace.smul_ne_zero hδ hu0)))
      (quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
        (NearVectorSpace.smul_ne_zero hδ hu0)) :=
  let eR := inducedNearFieldDistributiveRingEquiv hu hu0 hδ
  let eM := (quasiKernelAtSmulEquiv hu hu0 hδ).toAddEquiv
  let heM : ∀ (r : DistributiveSubring (InducedNearField F u hu hu0))
      (x : quasiKernelAt F u hu hu0), eM (r • x) = eR r • eM x :=
    fun r x ↦ (quasiKernelAtSmulEquiv hu hu0 hδ).map_smul' r x
  semilinearMapBasis eR eM heM B

/-- Evaluation of `deltaBasis B hδ` in `V`: `(deltaBasis B hδ k : V) = δ • (B k : V)`. -/
@[simp] theorem deltaBasis_apply {F V κ : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    (B : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)) {δ : F} (hδ : δ ≠ 0) (k : κ) :
    ((deltaBasis B hδ k : quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
      (NearVectorSpace.smul_ne_zero hδ hu0)) : V) =
      δ • ((B k : quasiKernelAt F u hu hu0) : V) := by
  rw [deltaBasis]
  exact (congrArg Subtype.val (semilinearMapBasis_apply _ _ _ B k)).trans
    (quasiKernelAtSmulEquiv_apply hu hu0 hδ (B k))

/-- **Corollary 4.2** (`\label{deltabasis}`): existence form of the scaled `(F_{δ u})_d`-basis
`{δ b | b ∈ B}` of `Q_{δ u}(V)` (reading `(F_{δ u})_d` in place of the source typo
`(F_{δ u})^*_d`). -/
theorem corollary_4_2 {F V κ : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} {hu : u ∈ quasiKernel F V} {hu0 : u ≠ 0}
    (B : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)) {δ : F} (hδ : δ ≠ 0) :
    ∃ B' : Module.Basis κ
        (DistributiveSubring (InducedNearField F (δ • u) (smul_mem_quasiKernel hu δ)
          (NearVectorSpace.smul_ne_zero hδ hu0)))
        (quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
          (NearVectorSpace.smul_ne_zero hδ hu0)),
      ∀ k : κ, ((B' k : quasiKernelAt F (δ • u) (smul_mem_quasiKernel hu δ)
        (NearVectorSpace.smul_ne_zero hδ hu0)) : V) =
        δ • ((B k : quasiKernelAt F u hu hu0) : V) :=
  ⟨deltaBasis B hδ, fun k ↦ deltaBasis_apply B hδ k⟩

end Corollary42

/-! ### 3. Theorem 4.3: Ten equivalent characterizations of regularity -/

section Theorem43Defs

universe u v

section NoNVS

variable (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V] [SMul F V]

/-- Condition (1) of Theorem 4.3: `V` is regular over `F`. -/
def Thm43Cond1 : Prop := IsRegular F V

/-- Definitional expansion of `Thm43Cond1`. -/
theorem thm43Cond1_def : Thm43Cond1 F V = IsRegular F V := by rfl

/-- Characterization of `Thm43Cond1`. -/
@[simp] theorem thm43Cond1_iff : Thm43Cond1 F V ↔ IsRegular F V := Iff.rfl

/-- Condition (10) of Theorem 4.3: `V` admits a scalar basis `b : κ → V` whose elements all share
the same induced addition. -/
def Thm43Cond10 : Prop :=
  ∃ (κ : Type v) (b : κ → V), IsScalarBasis F b ∧ ∀ k₁ k₂ : κ, addAt F (b k₁) = addAt F (b k₂)

/-- Definitional expansion of `Thm43Cond10`. -/
theorem thm43Cond10_def : Thm43Cond10 F V = (∃ (κ : Type v) (b : κ → V),
    IsScalarBasis F b ∧ ∀ k₁ k₂ : κ, addAt F (b k₁) = addAt F (b k₂)) := by rfl

/-- Characterization of `Thm43Cond10`. -/
@[simp] theorem thm43Cond10_iff : Thm43Cond10 F V ↔ ∃ (κ : Type v) (b : κ → V),
    IsScalarBasis F b ∧ ∀ k₁ k₂ : κ, addAt F (b k₁) = addAt F (b k₂) := Iff.rfl

end NoNVS

section WithNVS

variable (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V] [SMul F V]
  [NearVectorSpace F V]

/-- Condition (2) of Theorem 4.3: `Q(V) = {lam • v | lam ∈ F, v ∈ Q_u(V)}` for every
`u ∈ Q(V)*`. -/
def Thm43Cond2 : Prop := ∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
  quasiKernel F V = {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v}

/-- Definitional expansion of `Thm43Cond2`. -/
theorem thm43Cond2_def : Thm43Cond2 F V = (∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
    quasiKernel F V =
      {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v}) := by rfl

/-- Characterization of `Thm43Cond2`. -/
@[simp] theorem thm43Cond2_iff :
    Thm43Cond2 F V ↔ ∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      quasiKernel F V =
        {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v} := Iff.rfl

/-- Condition (3) of Theorem 4.3: for some `u ∈ Q(V)*` and a full set of left-coset
representatives `S` of `F_u* / (F_u)_d*`, `Q(V)*` is the disjoint union `⋃_{s ∈ S} Q_{s u}(V)*`.
-/
def Thm43Cond3 : Prop :=
  ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (S : Set F), (∀ s ∈ S, s ≠ 0) ∧
    (∀ c : leftCosetQuotient F u hu hu0, ∃! s ∈ S, ∃ hs : s ≠ 0, Quotient.mk''
      (Units.mk0 (⟨s⟩ : InducedNearField F u hu hu0)
        (fun h ↦ hs (congrArg InducedNearField.val h))) = c) ∧
    S.PairwiseDisjoint (fun s ↦ {v : V | ∃ hs : s ≠ 0, v ∈ quasiKernelAt F (s • u)
      (smul_mem_quasiKernel hu s) (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0}) ∧
    {v : V | v ∈ quasiKernel F V ∧ v ≠ 0} = ⋃ s ∈ S, {v : V | ∃ hs : s ≠ 0,
      v ∈ quasiKernelAt F (s • u) (smul_mem_quasiKernel hu s)
        (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0}

/-- Definitional expansion of `Thm43Cond3`. -/
theorem thm43Cond3_def :
    Thm43Cond3 F V = (∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (S : Set F),
      (∀ s ∈ S, s ≠ 0) ∧ (∀ c : leftCosetQuotient F u hu hu0, ∃! s ∈ S, ∃ hs : s ≠ 0,
        Quotient.mk'' (Units.mk0 (⟨s⟩ : InducedNearField F u hu hu0)
          (fun h ↦ hs (congrArg InducedNearField.val h))) = c) ∧
      S.PairwiseDisjoint (fun s ↦ {v : V | ∃ hs : s ≠ 0, v ∈ quasiKernelAt F (s • u)
        (smul_mem_quasiKernel hu s) (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0}) ∧
      {v : V | v ∈ quasiKernel F V ∧ v ≠ 0} = ⋃ s ∈ S, {v : V | ∃ hs : s ≠ 0,
        v ∈ quasiKernelAt F (s • u) (smul_mem_quasiKernel hu s)
          (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0}) := by rfl

/-- Characterization of `Thm43Cond3`. -/
@[simp] theorem thm43Cond3_iff :
    Thm43Cond3 F V ↔ ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (S : Set F),
      (∀ s ∈ S, s ≠ 0) ∧ (∀ c : leftCosetQuotient F u hu hu0, ∃! s ∈ S, ∃ hs : s ≠ 0,
        Quotient.mk'' (Units.mk0 (⟨s⟩ : InducedNearField F u hu hu0)
          (fun h ↦ hs (congrArg InducedNearField.val h))) = c) ∧
      S.PairwiseDisjoint (fun s ↦ {v : V | ∃ hs : s ≠ 0, v ∈ quasiKernelAt F (s • u)
        (smul_mem_quasiKernel hu s) (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0}) ∧
      {v : V | v ∈ quasiKernel F V ∧ v ≠ 0} = ⋃ s ∈ S, {v : V | ∃ hs : s ≠ 0,
        v ∈ quasiKernelAt F (s • u) (smul_mem_quasiKernel hu s)
          (NearVectorSpace.smul_ne_zero hs hu0) ∧ v ≠ 0} := Iff.rfl

/-- Condition (4) of Theorem 4.3: the quotient addition map `additionQuotMap hu hu0` is
bijective for some `u ∈ Q(V)*`. -/
def Thm43Cond4 : Prop :=
  ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0), Function.Bijective (additionQuotMap hu hu0)

/-- Definitional expansion of `Thm43Cond4`. -/
theorem thm43Cond4_def : Thm43Cond4 F V = (∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
    Function.Bijective (additionQuotMap hu hu0)) := by rfl

/-- Characterization of `Thm43Cond4`. -/
@[simp] theorem thm43Cond4_iff : Thm43Cond4 F V ↔ ∃ (u : V) (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0), Function.Bijective (additionQuotMap hu hu0) := Iff.rfl

/-- Condition (5) of Theorem 4.3: for all `v, w ∈ Q(V)*`, the induced near-fields
`InducedNearField F v hv hv0` and `InducedNearField F w hw hw0` are `F`-isomorphic as left
near-vector spaces. -/
def Thm43Cond5 : Prop :=
  ∀ (v : V) (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) (w : V) (hw : w ∈ quasiKernel F V)
    (hw0 : w ≠ 0), Nonempty (NearVectorSpaceLinearEquiv F
      (InducedNearField F v hv hv0) (InducedNearField F w hw hw0))

/-- Definitional expansion of `Thm43Cond5`. -/
theorem thm43Cond5_def : Thm43Cond5 F V = (∀ (v : V) (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0)
    (w : V) (hw : w ∈ quasiKernel F V) (hw0 : w ≠ 0),
    Nonempty (NearVectorSpaceLinearEquiv F
      (InducedNearField F v hv hv0) (InducedNearField F w hw hw0))) := by rfl

/-- Characterization of `Thm43Cond5`. -/
@[simp] theorem thm43Cond5_iff : Thm43Cond5 F V ↔
    ∀ (v : V) (hv : v ∈ quasiKernel F V) (hv0 : v ≠ 0) (w : V) (hw : w ∈ quasiKernel F V)
      (hw0 : w ≠ 0), Nonempty (NearVectorSpaceLinearEquiv F
        (InducedNearField F v hv hv0) (InducedNearField F w hw hw0)) := Iff.rfl

/-- Condition (6) of Theorem 4.3: `Q(V) = F Q_u(V)` for some `u ∈ Q(V)*`. -/
def Thm43Cond6 : Prop := ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
  quasiKernel F V = {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v}

/-- Definitional expansion of `Thm43Cond6`. -/
theorem thm43Cond6_def : Thm43Cond6 F V = (∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
    quasiKernel F V =
      {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v}) := by rfl

/-- Characterization of `Thm43Cond6`. -/
@[simp] theorem thm43Cond6_iff :
    Thm43Cond6 F V ↔ ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      quasiKernel F V =
        {x : V | ∃ (lam : F) (v : V), v ∈ quasiKernelAt F u hu hu0 ∧ x = lam • v} := Iff.rfl

/-- Condition (7) of Theorem 4.3: `V` is `F`-isomorphic to `F_u^{(ι)}` for some `u ∈ Q(V)*` and
index type `ι`. -/
def Thm43Cond7 : Prop := ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (ι : Type v),
  Nonempty (NearVectorSpaceLinearEquiv F V (ι →₀ InducedNearField F u hu hu0))

/-- Definitional expansion of `Thm43Cond7`. -/
theorem thm43Cond7_def : Thm43Cond7 F V = (∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (ι : Type v), Nonempty (NearVectorSpaceLinearEquiv F V (ι →₀ InducedNearField F u hu hu0))) :=
  by rfl

/-- Characterization of `Thm43Cond7`. -/
@[simp] theorem thm43Cond7_iff : Thm43Cond7 F V ↔
    ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (ι : Type v),
      Nonempty (NearVectorSpaceLinearEquiv F V (ι →₀ InducedNearField F u hu hu0)) := Iff.rfl

/-- Condition (8) of Theorem 4.3 (with the sharp `i ≠ j` side condition): `V` is the internal
direct sum of `Q_{δ_j u}(V)` for some right `(F_u)_d`-basis `{δ_j}_{j ∈ J}` of `F_u` and some
`u ∈ Q(V)*`, with distinct induced additions `+_{δ_i u} ≠ +_{δ_j u}` for `i ≠ j`. -/
def Thm43Cond8 : Prop :=
  ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (J : Type u) (_ : DecidableEq J)
    (b : Module.Basis J (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ
      (InducedNearField F u hu hu0)),
    (∀ i j : J, i ≠ j → addAt F ((b i).val • u) ≠ addAt F ((b j).val • u)) ∧
    DirectSum.IsInternal (fun j : J ↦ quasiKernelAt F ((b j).val • u)
      (smul_mem_quasiKernel hu (b j).val)
      (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h)) hu0))

/-- Definitional expansion of `Thm43Cond8`. -/
theorem thm43Cond8_def : Thm43Cond8 F V = (∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (J : Type u) (_ : DecidableEq J) (b : Module.Basis J
      (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ (InducedNearField F u hu hu0)),
    (∀ i j : J, i ≠ j → addAt F ((b i).val • u) ≠ addAt F ((b j).val • u)) ∧
    DirectSum.IsInternal (fun j : J ↦ quasiKernelAt F ((b j).val • u)
      (smul_mem_quasiKernel hu (b j).val)
      (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h)) hu0))) := by
  rfl

/-- Characterization of `Thm43Cond8`. -/
@[simp] theorem thm43Cond8_iff : Thm43Cond8 F V ↔
    ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (J : Type u) (_ : DecidableEq J)
      (b : Module.Basis J (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ
        (InducedNearField F u hu hu0)),
      (∀ i j : J, i ≠ j → addAt F ((b i).val • u) ≠ addAt F ((b j).val • u)) ∧
      DirectSum.IsInternal (fun j : J ↦ quasiKernelAt F ((b j).val • u)
        (smul_mem_quasiKernel hu (b j).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h)) hu0)) :=
  Iff.rfl

/-- Condition (9) of Theorem 4.3: for every `u ∈ Q(V)*`, any `(F_u)_d`-basis of `Q_u(V)` is a
scalar basis of `V` over `F`. -/
def Thm43Cond9 : Prop :=
  ∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {κ : Type v}
    (b : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)),
    IsScalarBasis F (fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V))

/-- Definitional expansion of `Thm43Cond9`. -/
theorem thm43Cond9_def : Thm43Cond9 F V = (∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {κ : Type v} (b : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)),
    IsScalarBasis F (fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V))) := by rfl

/-- Characterization of `Thm43Cond9`. -/
@[simp] theorem thm43Cond9_iff : Thm43Cond9 F V ↔
    ∀ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {κ : Type v}
      (b : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
        (quasiKernelAt F u hu hu0)),
      IsScalarBasis F (fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V)) := Iff.rfl

end WithNVS

end Theorem43Defs

/-! ### 4. Proof of Theorem 4.3 along the paper's implication chain -/

section Theorem43Proofs

universe u v

private theorem compatible_of_addAt_eq_smul {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u v₁ v₂ : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (hv₁ : v₁ ∈ quasiKernel F V) (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ quasiKernel F V) (hv₂0 : v₂ ≠ 0)
    {s₁ s₂ : F} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₁ : addAt F v₁ = addAt F (s₁ • u)) (h₂ : addAt F v₂ = addAt F (s₂ • u)) :
    Compatible F v₁ v₂ := by
  have ha : addAt F (s₁ • u) = addAt F ((s₁ * s₂⁻¹) • (s₂ • u)) := by
    rw [← NearVectorSpace.mul_smul, mul_assoc, inv_mul_cancel₀ hs₂, mul_one]
  have hb := lemma_3_6_1 (smul_mem_quasiKernel hu s₂) (NearVectorSpace.smul_ne_zero hs₂ hu0)
    hv₂ hv₂0 h₂.symm (mul_ne_zero hs₁ (inv_ne_zero hs₂))
  exact (compatible_iff_exists_addAt_eq hv₁ hv₁0 hv₂ hv₂0).mpr
    ⟨s₁ * s₂⁻¹, mul_ne_zero hs₁ (inv_ne_zero hs₂), h₁.trans (ha.trans hb)⟩

/-- Any nontrivial left near-vector space admits a nonzero element in its quasi-kernel. -/
theorem exists_mem_quasiKernel_ne_zero {F : Type u} {V : Type v} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] [Nontrivial V] :
    ∃ u : V, u ∈ quasiKernel F V ∧ u ≠ 0 := by
  by_contra h; push Not at h
  have hzero : ∀ v : V, v = 0 := fun v ↦ by
    obtain ⟨l, hl, rfl⟩ := NearVectorSpace.exists_list_sum_quasiKernel (F := F) v
    induction l with
    | nil => rfl
    | cons a t ih => simp [h a (hl a (by simp)), ih fun b hb ↦ hl b (by simp [hb])]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V; exact hxy ((hzero x).trans (hzero y).symm)

/-- Theorem 4.3: `(1) ↔ (2)`. -/
theorem thm43_cond1_iff_cond2 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond1 F V ↔ Thm43Cond2 F V := by
  refine ⟨fun h1 u hu hu0 ↦ (isRegular_iff_quasiKernel_eq_smul_quasiKernelAt hu hu0).mp h1,
    fun h2 ↦ ?_⟩
  obtain ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
  exact (isRegular_iff_quasiKernel_eq_smul_quasiKernelAt hu hu0).mpr (h2 u hu hu0)

/-- Theorem 4.3: `(1) ↔ (6)`. -/
theorem thm43_cond1_iff_cond6 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond1 F V ↔ Thm43Cond6 F V :=
  ⟨fun h1 ↦ let ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
      ⟨u, hu, hu0, (isRegular_iff_quasiKernel_eq_smul_quasiKernelAt hu hu0).mp h1⟩,
    fun ⟨_, hu, hu0, hq⟩ ↦ (isRegular_iff_quasiKernel_eq_smul_quasiKernelAt hu hu0).mpr hq⟩

/-- Theorem 4.3: `(6) ↔ (2)` (equivalence between `∃ u ∈ Q(V)*` and `∀ u ∈ Q(V)*`). -/
theorem thm43_cond6_iff_cond2 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond6 F V ↔ Thm43Cond2 F V :=
  thm43_cond1_iff_cond6.symm.trans thm43_cond1_iff_cond2

/-- Theorem 4.3: `(2) ↔ (3)` via left coset representatives of `F_u* / (F_u)_d*`. -/
theorem thm43_cond2_iff_cond3 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond2 F V ↔ Thm43Cond3 F V := by
  constructor
  · intro h2; obtain ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
    let rep : leftCosetQuotient F u hu hu0 → F := fun c ↦
      ((Quotient.out c : (InducedNearField F u hu hu0)ˣ) : InducedNearField F u hu hu0).val
    have hrep_ne : ∀ c, rep c ≠ 0 := fun c h ↦
      (Quotient.out c : (InducedNearField F u hu hu0)ˣ).ne_zero (InducedNearField.ext h)
    let mkU : ∀ s : F, s ≠ 0 → (InducedNearField F u hu hu0)ˣ :=
      fun s hs ↦ Units.mk0 ⟨s⟩ (fun h ↦ hs (congrArg InducedNearField.val h))
    have hrep_mk : ∀ c, Quotient.mk'' (mkU (rep c) (hrep_ne c)) = c := fun c ↦ by
      rw [show mkU (rep c) (hrep_ne c) = Quotient.out c from
        Units.ext (InducedNearField.ext rfl), Quotient.out_eq']
    have hrel_iff : ∀ {a b : F} (ha : a ≠ 0) (hb : b ≠ 0),
        (Quotient.mk'' (mkU a ha) : leftCosetQuotient F u hu hu0) = Quotient.mk'' (mkU b hb) ↔
          addAt F (a • u) = addAt F (b • u) := fun {a b} ha hb ↦ by
      have hcoe : (↑((mkU a ha)⁻¹ * mkU b hb) : InducedNearField F u hu hu0) = ⟨a⁻¹ * b⟩ :=
        InducedNearField.ext (by simp [mkU])
      refine ⟨fun hq ↦ ?_, fun hadd ↦ Quotient.sound ?_⟩
      · have hr : QuotientGroup.leftRel _ _ _ := Quotient.exact hq
        rw [QuotientGroup.leftRel_apply, mem_distributiveUnitsSubgroup_iff, hcoe] at hr
        exact (addAt_smul_eq_addAt_smul_iff' hu hu0 ha hb).mpr hr
      · change QuotientGroup.leftRel _ _ _
        rw [QuotientGroup.leftRel_apply, mem_distributiveUnitsSubgroup_iff, hcoe]
        exact (addAt_smul_eq_addAt_smul_iff' hu hu0 ha hb).mp hadd
    refine ⟨u, hu, hu0, Set.range rep, by rintro s ⟨c, rfl⟩; exact hrep_ne c,
      fun c ↦ ⟨rep c, ⟨⟨c, rfl⟩, hrep_ne c, hrep_mk c⟩, fun s ⟨⟨c', hc'⟩, _, hmk⟩ ↦ by
        subst hc'; rw [hrep_mk c'] at hmk; subst hmk; rfl⟩, ?_, ?_⟩
    · rintro s₁ ⟨c₁, rfl⟩ s₂ ⟨c₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]; rintro v ⟨hs₁, hv₁, hv0⟩ ⟨hs₂, hv₂, _⟩
      have hquot := (hrel_iff hs₁ hs₂).mpr
        ((addAt_eq_of_mem_quasiKernelAt_ne _ _ hv₁ hv0).symm.trans
          (addAt_eq_of_mem_quasiKernelAt_ne _ _ hv₂ hv0))
      rw [hrep_mk c₁, hrep_mk c₂] at hquot; exact hne (congrArg rep hquot)
    · ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      refine ⟨?_, fun ⟨s, _, _, hvQ, hv0⟩ ↦ ⟨quasiKernelAt_subset_quasiKernel _ _ hvQ, hv0⟩⟩
      rintro ⟨hvQ, hv0⟩; rcases (h2 u hu hu0).subset hvQ with ⟨lam, w, hw, rfl⟩
      have hlam0 : lam ≠ 0 := fun h ↦ hv0 (by simp [h, NearVectorSpace.zero_smul])
      have hw0 : w ≠ 0 := fun h ↦ hv0 (by simp [h, NearVectorSpace.smul_zero])
      have hlam_add := lemma_3_6_1 (quasiKernelAt_subset_quasiKernel hu hu0 hw) hw0 hu hu0
        (addAt_eq_of_mem_quasiKernelAt_ne hu hu0 hw hw0) hlam0
      let c : leftCosetQuotient F u hu hu0 := Quotient.mk'' (mkU lam hlam0)
      exact ⟨rep c, ⟨c, rfl⟩, hrep_ne c, (mem_quasiKernelAt_iff _ _).mpr (Or.inr ⟨hvQ, hv0,
        hlam_add.trans ((hrel_iff (hrep_ne c) hlam0).mp (hrep_mk c)).symm⟩), hv0⟩
  · rintro ⟨u, hu, hu0, S, _, _, _, hUnion⟩
    refine thm43_cond1_iff_cond2.mp ?_; rw [thm43Cond1_iff, isRegular_def]
    intro v₁ hv₁ hv₁0 v₂ hv₂ hv₂0
    have h₁ : v₁ ∈ {w : V | w ∈ quasiKernel F V ∧ w ≠ 0} := ⟨hv₁, hv₁0⟩
    have h₂ : v₂ ∈ {w : V | w ∈ quasiKernel F V ∧ w ≠ 0} := ⟨hv₂, hv₂0⟩
    rw [hUnion, Set.mem_iUnion₂] at h₁ h₂
    rcases h₁ with ⟨s₁, _, hs₁0, hv₁_at, _⟩; rcases h₂ with ⟨s₂, _, hs₂0, hv₂_at, _⟩
    exact compatible_of_addAt_eq_smul hu hu0 hv₁ hv₁0 hv₂ hv₂0 hs₁0 hs₂0
      (addAt_eq_of_mem_quasiKernelAt_ne _ _ hv₁_at hv₁0)
      (addAt_eq_of_mem_quasiKernelAt_ne _ _ hv₂_at hv₂0)

/-- Theorem 4.3: `(2) ↔ (4)`. -/
theorem thm43_cond2_iff_cond4 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond2 F V ↔ Thm43Cond4 F V := by
  constructor
  · intro h2; obtain ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
    refine ⟨u, hu, hu0, additionQuotMap_injective hu hu0, fun ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨v, hvQ, hv0, rfl⟩ := mem_additionsSet_iff.mp hf
    rcases (h2 u hu hu0).subset hvQ with ⟨lam, w, hw, rfl⟩
    have hlam0 : lam ≠ 0 := fun h ↦ hv0 (by simp [h, NearVectorSpace.zero_smul])
    have hw0 : w ≠ 0 := fun h ↦ hv0 (by simp [h, NearVectorSpace.smul_zero])
    refine ⟨Quotient.mk'' (Units.mk0 ⟨lam⟩ (fun h ↦ hlam0 (congrArg InducedNearField.val h))),
      Subtype.ext ?_⟩
    simpa using lemma_3_6_1 hu hu0 (quasiKernelAt_subset_quasiKernel hu hu0 hw) hw0
      (addAt_eq_of_mem_quasiKernelAt_ne hu hu0 hw hw0).symm hlam0
  · rintro ⟨u, hu, hu0, _, hsurj⟩
    refine thm43_cond1_iff_cond2.mp ?_; rw [thm43Cond1_iff, isRegular_def]
    intro v₁ hv₁ hv₁0 v₂ hv₂ hv₂0
    obtain ⟨c₁, hc₁⟩ := hsurj ⟨addAt F v₁, mem_additionsSet_iff.mpr ⟨v₁, hv₁, hv₁0, rfl⟩⟩
    obtain ⟨c₂, hc₂⟩ := hsurj ⟨addAt F v₂, mem_additionsSet_iff.mpr ⟨v₂, hv₂, hv₂0, rfl⟩⟩
    refine Quotient.inductionOn₂ c₁ c₂ (fun α₁ α₂ h₁ h₂ ↦ ?_) hc₁ hc₂
    have h₁' := congrArg Subtype.val h₁; rw [additionQuotMap_mk] at h₁'
    have h₂' := congrArg Subtype.val h₂; rw [additionQuotMap_mk] at h₂'
    exact compatible_of_addAt_eq_smul hu hu0 hv₁ hv₁0 hv₂ hv₂0
      (fun h ↦ α₁.ne_zero (InducedNearField.ext h)) (fun h ↦ α₂.ne_zero (InducedNearField.ext h))
      h₁'.symm h₂'.symm

/-- Theorem 4.3: `(2) ↔ (5)`. -/
theorem thm43_cond2_iff_cond5 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond2 F V ↔ Thm43Cond5 F V := by
  constructor
  · intro h2 v hv hv0 w hw hw0
    obtain ⟨lam, hlam, hadd⟩ := isRegular_iff_forall_exists_addAt_eq.mp
      (thm43_cond1_iff_cond2.mpr h2) w hw hw0 v hv hv0
    refine ⟨{
      toFun := fun a ↦ ⟨a.val * lam⁻¹⟩, invFun := fun b ↦ ⟨b.val * lam⟩
      left_inv := fun a ↦ InducedNearField.ext (by simp [hlam])
      right_inv := fun b ↦ InducedNearField.ext (by simp [hlam])
      map_add' := fun a₁ a₂ ↦ InducedNearField.ext (by
        change addAt F v a₁.val a₂.val * lam⁻¹ = addAt F w (a₁.val * lam⁻¹) (a₂.val * lam⁻¹)
        rw [hadd, addAt_smul hv hv0 hlam, mul_assoc, inv_mul_cancel₀ hlam, mul_one,
          mul_assoc, inv_mul_cancel₀ hlam, mul_one])
      map_smul' := fun α a ↦
        InducedNearField.ext (by simp [smul_inducedNearField_val, mul_assoc]) }⟩
  · intro h5; refine thm43_cond1_iff_cond2.mp ?_; rw [thm43Cond1_iff, isRegular_def]
    intro v hv hv0 w hw hw0; obtain ⟨θ⟩ := h5 v hv hv0 w hw hw0; let c : F := (θ 1).val
    have hc0 : c ≠ 0 := fun h ↦
      one_ne_zero (θ.injective ((InducedNearField.ext h).trans (_root_.map_zero θ).symm))
    have hθ_smul : ∀ α : F, θ ⟨α⟩ = ⟨α * c⟩ := fun α ↦ by
      have hα : (⟨α⟩ : InducedNearField F v hv hv0) = α • (1 : InducedNearField F v hv hv0) :=
        InducedNearField.ext (by simp)
      rw [hα, θ.map_smul]; exact InducedNearField.ext (smul_inducedNearField_val α (θ 1))
    have hadd : addAt F v = addAt F (c • w) := funext fun α ↦ funext fun β ↦ by
      have h1 : θ (⟨α⟩ + ⟨β⟩) = ⟨addAt F v α β * c⟩ := hθ_smul (addAt F v α β)
      have h2 : θ (⟨α⟩ + ⟨β⟩) = ⟨addAt F w (α * c) (β * c)⟩ := by
        rw [_root_.map_add, hθ_smul α, hθ_smul β]; rfl
      have hmul := congrArg (· * c⁻¹) (congrArg InducedNearField.val (h1.symm.trans h2))
      simp only [mul_assoc, mul_inv_cancel₀ hc0, mul_one] at hmul
      rw [addAt_smul hw hw0 hc0, ← hmul]
    exact (compatible_iff_exists_addAt_eq hv hv0 hw hw0).mpr ⟨c, hc0, hadd⟩

/-- Theorem 4.3: `(1) → (10)`. -/
theorem thm43_cond1_implies_cond10 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond1 F V → Thm43Cond10 F V := by
  intro h1; obtain ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
  obtain ⟨B₀, hB₀⟩ := exists_scalarBasis F V
  have hlam : ∀ k : ↥B₀, ∃ lam : F, lam ≠ 0 ∧ addAt F u = addAt F (lam • (k : V)) := fun k ↦
    isRegular_iff_forall_exists_addAt_eq.mp h1 u hu hu0 (k : V) (hB₀.mem_quasiKernel k)
      (hB₀.scalarLinearIndependent.ne_zero k)
  refine ⟨↥B₀, fun k ↦ (hlam k).choose • (k : V),
    hB₀.smul_of_ne_zero (fun k ↦ (hlam k).choose_spec.1), fun k₁ k₂ ↦ ?_⟩
  rw [← (hlam k₁).choose_spec.2, ← (hlam k₂).choose_spec.2]

private theorem smul_finsupp_sum_eq {F V κ : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    (f : κ → V) (α : F) (c : κ →₀ InducedNearField F u hu hu0) :
    (α • c).sum (fun k a ↦ a.val • f k) = α • c.sum (fun k a ↦ a.val • f k) := by
  have hsupp : (α • c).support ⊆ c.support := fun k hk ↦ by
    rw [Finsupp.mem_support_iff] at hk ⊢; intro hc0; apply hk
    rw [smul_finsuppInducedNearField_eq, Finsupp.smul_apply, hc0, smul_eq_mul,
      MulZeroClass.mul_zero]
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun k _ ↦ by simp [NearVectorSpace.zero_smul]),
    Finsupp.sum, NearVectorSpace.smul_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_finsuppInducedNearField_eq, Finsupp.smul_apply, smul_eq_mul,
    InducedNearField.mul_val, InducedNearField.mk_val, NearVectorSpace.mul_smul]

/-- Theorem 4.3: `(10) → (7)`. -/
theorem thm43_cond10_implies_cond7 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond10 F V → Thm43Cond7 F V := by
  rintro ⟨κ, b, hb, hadd⟩
  have hκ_ne : Nonempty κ := by
    by_contra h; rw [not_nonempty_iff] at h
    obtain ⟨x, hx⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
    exact hx.2 (NearSubspace.mem_bot.mp ((by rw [← hb.span_eq_top, Set.range_eq_empty b,
      NearSubspace.span_empty] : (⊤ : NearSubspace F V) = ⊥) ▸ NearSubspace.mem_top x))
  let k₀ : κ := Classical.arbitrary κ; let u : V := b k₀
  have hu := hb.mem_quasiKernel k₀; have hu0 := hb.scalarLinearIndependent.ne_zero k₀
  let φInv : (κ →₀ InducedNearField F u hu hu0) → V := fun c ↦ c.sum (fun k a ↦ a.val • b k)
  let φ : V → (κ →₀ InducedNearField F u hu hu0) :=
    fun v ↦ (hb.repr v).mapRange InducedNearField.mk rfl
  have hright : ∀ v, φInv (φ v) = v := fun v ↦ by
    dsimp only [φInv, φ]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ NearVectorSpace.zero_smul _)]; exact hb.sum_repr v
  let eInv : (κ →₀ InducedNearField F u hu hu0) ≃+ V :=
    { toFun := φInv, invFun := φ, right_inv := hright
      left_inv := fun c ↦ by
        have hsum : (c.mapRange InducedNearField.val rfl).sum (fun k α ↦ α • b k) = φInv c :=
          Finsupp.sum_mapRange_index (fun _ ↦ NearVectorSpace.zero_smul _)
        dsimp only [φ]; rw [(hb.eq_repr_of_sum_eq hsum).symm]; ext k; simp
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun k ↦ NearVectorSpace.zero_smul (b k))
        fun k a₁ a₂ ↦ by
          change addAt F u a₁.val a₂.val • b k = _; rw [← hadd k k₀]
          exact addAt_spec (hb.mem_quasiKernel k)
            (hb.scalarLinearIndependent.ne_zero k) a₁.val a₂.val }
  refine ⟨u, hu, hu0, κ, ⟨{
    toAddEquiv := eInv.symm
    map_smul' := fun α v ↦ eInv.injective (by
      change eInv (eInv.symm (α • v)) = eInv (MulEquiv.refl F α • eInv.symm v)
      rw [eInv.apply_symm_apply]; change α • v = φInv (α • φ v)
      dsimp only [φInv]; rw [smul_finsupp_sum_eq hu hu0 b α (φ v)]
      exact congrArg (α • ·) (hright v).symm) }⟩⟩

private theorem isRegular_finsuppInducedNearField {F V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) :
    IsRegular F (ι →₀ InducedNearField F u hu hu0) := by
  rw [isRegular_def]; intro x hx hx0 y hy hy0
  obtain ⟨lam₁, k₁, hk₁, rfl⟩ := mem_quasiKernel_finsuppInducedNearField_iff.mp hx
  obtain ⟨lam₂, k₂, hk₂, rfl⟩ := mem_quasiKernel_finsuppInducedNearField_iff.mp hy
  have hlam₁ : lam₁ ≠ 0 := fun h ↦ hx0 (by simp [h])
  have hlam₂ : lam₂ ≠ 0 := fun h ↦ hy0 (by simp [h])
  rw [compatible_iff]; refine ⟨lam₁ * lam₂⁻¹, mul_ne_zero hlam₁ (inv_ne_zero hlam₂), ?_⟩
  rw [show lam₁ • k₁ + (lam₁ * lam₂⁻¹) • (lam₂ • k₂) = lam₁ • (k₁ + k₂) by
    rw [smul_finsuppInducedNearField_eq lam₁ k₁, smul_finsuppInducedNearField_eq _ (lam₂ • k₂),
      smul_finsuppInducedNearField_eq lam₂ k₂, smul_finsuppInducedNearField_eq lam₁ (k₁ + k₂),
      finsupp_smul_add, ← finsupp_mul_smul,
      show (⟨lam₁ * lam₂⁻¹⟩ : InducedNearField F u hu hu0) * ⟨lam₂⟩ = ⟨lam₁⟩ from
        InducedNearField.ext (by simp [hlam₂])]]
  exact mem_quasiKernel_finsuppInducedNearField_iff.mpr ⟨lam₁, k₁ + k₂, add_mem hk₁ hk₂, rfl⟩

/-- Theorem 4.3: `(7) → (1)`. -/
theorem thm43_cond7_implies_cond1 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] : Thm43Cond7 F V → Thm43Cond1 F V := by
  rintro ⟨u, hu, hu0, ι, ⟨φ⟩⟩
  exact (isRegular_iff_of_nearVectorSpaceEquiv φ).mpr
    (isRegular_finsuppInducedNearField (ι := ι) hu hu0)

/-- Theorem 4.3: `(1) ↔ (7)`. -/
theorem thm43_cond1_iff_cond7 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond1 F V ↔ Thm43Cond7 F V :=
  ⟨fun h1 ↦ thm43_cond10_implies_cond7 (thm43_cond1_implies_cond10 h1), thm43_cond7_implies_cond1⟩

private theorem eq_zero_of_finset_sum_smul_eq_zero {R M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {b : κ → M} (hb : LinearIndependent R b) (s : Finset κ) (c : κ → R)
    (hc : ∑ k ∈ s, c k • b k = 0) : ∀ k ∈ s, c k = 0 := by
  classical
  let l : κ →₀ R := Finsupp.onFinset s (fun k ↦ if k ∈ s then c k else 0)
    (fun k hk ↦ by by_contra hks; exact hk (by simp [hks]))
  have hl : Finsupp.linearCombination R b l = 0 := by
    rw [Finsupp.linearCombination_apply,
      Finsupp.onFinset_sum _ (fun k ↦ _root_.zero_smul R (b k))]
    exact (Finset.sum_congr rfl fun k hk ↦ by simp [hk]).trans hc
  intro k hk
  simpa [l, hk] using congrArg (fun f : κ →₀ R ↦ f k) ((linearIndependent_iff.mp hb) l hl)

private theorem sum_basis_repr_eq {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (x : M) {S : Finset ι} (hS : (b.repr x).support ⊆ S) :
    ∑ i ∈ S, b.repr x i • b i = x := by
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact (Finsupp.sum_of_support_subset _ hS (fun i a ↦ a • b i)
    (fun i _ ↦ _root_.zero_smul R (b i))).symm

/-- Theorem 4.3: `(7) → (8)`. -/
theorem thm43_cond7_implies_cond8 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] : Thm43Cond7 F V → Thm43Cond8 F V := by
  classical
  rintro ⟨u, hu, hu0, ι, ⟨φ⟩⟩
  let Fu := InducedNearField F u hu hu0; let Du := DistributiveSubring Fu
  let J : Type u := Module.Basis.ofVectorSpaceIndex Duᵐᵒᵖ Fu
  let b : Module.Basis J Duᵐᵒᵖ Fu := Module.Basis.ofVectorSpace Duᵐᵒᵖ Fu
  let hb0 : ∀ j : J, (b j).val ≠ 0 := fun j h ↦ b.ne_zero j (InducedNearField.ext h)
  let Q : J → AddSubgroup V := fun j ↦ quasiKernelAt F ((b j).val • u)
    (smul_mem_quasiKernel hu (b j).val) (NearVectorSpace.smul_ne_zero (hb0 j) hu0)
  refine ⟨u, hu, hu0, J, inferInstance, b,
    fun i j hij ↦ lemma_3_6_4 hu hu0 b.linearIndependent hij, fun z₁ z₂ hz ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero]; let z := z₁ - z₂
    have hz_sum : (∑ j ∈ z.support, (z j : V)) = 0 := by
      simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using
        (show DirectSum.coeAddMonoidHom Q z = 0 by rw [map_sub, hz, sub_self])
    have hk : ∀ j : J, ∃ k ∈ distributiveFinsupp Fu ι, φ (z j : V) = (b j).val • k := fun j ↦ by
      have hm : φ (z j : V) ∈ {(b j).val • k | k ∈ distributiveFinsupp Fu ι} :=
        ((lemma_3_10_2 hu hu0 (hb0 j) φ).1.trans (lemma_3_10_2 hu hu0 (hb0 j) φ).2) ▸
          Set.mem_image_of_mem φ (z j).2
      rcases hm with ⟨k, hk, he⟩; exact ⟨k, hk, he.symm⟩
    let k : J → ι →₀ Fu := fun j ↦ (hk j).choose
    let d : J → ι → Du :=
      fun j i ↦ ⟨(k j) i, mem_distributiveFinsupp_iff.mp (hk j).choose_spec.1 i⟩
    have hcoord : ∀ i : ι, ∑ j ∈ z.support, MulOpposite.op (d j i) • b j = 0 := fun i ↦ by
      have hev := congrArg (fun f : ι →₀ Fu ↦ f i)
        (by rw [← _root_.map_sum φ, hz_sum, _root_.map_zero] : ∑ j ∈ z.support, φ (z j : V) = 0)
      rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at hev
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hev
      have hj' := congrArg (fun f : ι →₀ Fu ↦ f i) (hk j).choose_spec.2
      rw [smul_finsuppInducedNearField_eq, Finsupp.smul_apply, smul_eq_mul] at hj'
      rw [hj', LeftNearField.op_smul_eq_mul]
    have hcoeff0 : ∀ i : ι, ∀ j ∈ z.support, MulOpposite.op (d j i) = 0 :=
      fun i ↦ eq_zero_of_finset_sum_smul_eq_zero b.linearIndependent z.support _ (hcoord i)
    refine DFinsupp.ext fun j ↦ if hj : j ∈ z.support then Subtype.ext (φ.injective (by
      have hkj0 : k j = 0 := Finsupp.ext fun i ↦ InducedNearField.ext
        (congrArg (fun x : Duᵐᵒᵖ ↦ ((MulOpposite.unop x : Du) : Fu).val) (hcoeff0 i j hj))
      rw [(hk j).choose_spec.2, show (hk j).choose = 0 from hkj0, NearVectorSpace.smul_zero]
      simp only [DFinsupp.zero_apply, ZeroMemClass.coe_zero, _root_.map_zero]))
    else DFinsupp.notMem_support_iff.mp hj
  · let x : ι →₀ Fu := φ v; let S : Finset J := x.support.biUnion (fun i ↦ (b.repr (x i)).support)
    let k : J → ι →₀ Fu := fun j ↦ Finsupp.onFinset x.support
      (fun i ↦ if i ∈ x.support then ((MulOpposite.unop (b.repr (x i) j) : Du) : Fu) else 0)
      (fun i hi ↦ by by_contra hix; exact hi (by simp [hix]))
    have hk_mem : ∀ j : J, k j ∈ distributiveFinsupp Fu ι := fun j ↦ by
      rw [mem_distributiveFinsupp_iff]; intro i; dsimp only [k]; rw [Finsupp.onFinset_apply]
      split_ifs; exacts [(MulOpposite.unop (b.repr (x i) j)).2, isDistributiveElem_zero]
    have hw : ∀ j ∈ S, ∃ w ∈ Q j, φ w = (b j).val • k j := fun j _ ↦ by
      change (b j).val • k j ∈ φ '' (Q j : Set V)
      rw [(lemma_3_10_2 hu hu0 (hb0 j) φ).1, (lemma_3_10_2 hu hu0 (hb0 j) φ).2]
      exact ⟨k j, hk_mem j, rfl⟩
    let z : DirectSum J (fun j ↦ ↥(Q j)) := ∑ j ∈ S, if hj : j ∈ S then
      DirectSum.of (fun j' ↦ ↥(Q j')) j ⟨(hw j hj).choose, (hw j hj).choose_spec.1⟩ else 0
    refine ⟨z, φ.injective ?_⟩
    have hz_sum : DirectSum.coeAddMonoidHom Q z =
        ∑ j ∈ S, if hj : j ∈ S then (hw j hj).choose else 0 := by
      dsimp only [z]; rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, DirectSum.coeAddMonoidHom_of]
    have hsum_k : (∑ j ∈ S, φ (if hj : j ∈ S then (hw j hj).choose else 0)) =
        ∑ j ∈ S, (b j).val • k j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [hj, (hw j hj).choose_spec.2]
    rw [hz_sum, _root_.map_sum φ, hsum_k]
    refine Finsupp.ext fun i ↦ ?_; rw [Finsupp.finsetSum_apply]
    by_cases hix : i ∈ x.support
    · calc ∑ j ∈ S, ((b j).val • k j) i = ∑ j ∈ S, (b.repr (x i) j) • b j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [smul_finsuppInducedNearField_eq, Finsupp.smul_apply, smul_eq_mul]
              dsimp only [k]
              rw [Finsupp.onFinset_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hix h),
                ← MulOpposite.op_unop (b.repr (x i) j), LeftNearField.op_smul_eq_mul]; rfl
        _ = x i := sum_basis_repr_eq b (x i)
            (Finset.subset_biUnion_of_mem (fun t ↦ (b.repr (x t)).support) hix)
    · rw [Finsupp.notMem_support_iff.mp hix]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_finsuppInducedNearField_eq, Finsupp.smul_apply, smul_eq_mul]; dsimp only [k]
      rw [Finsupp.onFinset_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hix),
        MulZeroClass.mul_zero]

private noncomputable def linearCombAddHom {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {v : V} (hv : v ∈ quasiKernelAt F u hu hu0) : InducedNearField F u hu hu0 →+ V where
  toFun a := a.val • v; map_zero' := NearVectorSpace.zero_smul v
  map_add' a₁ a₂ := by
    change addAt F u a₁.val a₂.val • v = a₁.val • v + a₂.val • v
    exact ((mem_quasiKernelAt_iff_forall_addAt hu hu0).mp hv a₁.val a₂.val).symm

private theorem addSubgroup_coe_sum {V ι : Type*} [AddCommGroup V] (H : AddSubgroup V)
    (s : Finset ι) (f : ι → H) : ((∑ i ∈ s, f i : H) : V) = ∑ i ∈ s, (f i : V) := by
  simpa only [AddSubgroup.coe_subtype] using _root_.map_sum H.subtype f s

private noncomputable def linearCombLinearEquiv {F V κ : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0)
    {J : Type*} [DecidableEq J]
    (b : Module.Basis J (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ
      (InducedNearField F u hu hu0))
    (hInt : DirectSum.IsInternal (fun j : J ↦
      quasiKernelAt F ((b j).val • u) (smul_mem_quasiKernel hu (b j).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h)) hu0)))
    (B : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)) :
    NearVectorSpaceLinearEquiv F (κ →₀ InducedNearField F u hu hu0) V := by
  classical
  let Fu := InducedNearField F u hu hu0; let Du := DistributiveSubring Fu
  let hb0 : ∀ j : J, (b j).val ≠ 0 := fun j h ↦ b.ne_zero j (InducedNearField.ext h)
  let Q : J → AddSubgroup V := fun j ↦ quasiKernelAt F ((b j).val • u)
    (smul_mem_quasiKernel hu (b j).val) (NearVectorSpace.smul_ne_zero (hb0 j) hu0)
  let combFun : (κ →₀ Fu) → V := fun c ↦ c.sum (fun k a ↦ a.val • ((B k : _) : V))
  let combHom : (κ →₀ Fu) →+ V :=
    { toFun := combFun, map_zero' := by simp [combFun]
      map_add' := fun _ _ ↦ Finsupp.sum_add_index'
        (fun k ↦ NearVectorSpace.zero_smul ((B k : _) : V))
        (fun k a₁ a₂ ↦ (linearCombAddHom hu hu0 (B k).2).map_add a₁ a₂) }
  have hcomb_inj : Function.Injective combHom := by
    rw [injective_iff_map_eq_zero]; intro c hc; change combFun c = 0 at hc
    let S : Finset J := c.support.biUnion (fun k ↦ (b.repr (c k)).support)
    let y : J → quasiKernelAt F u hu hu0 := fun j ↦
      ∑ k ∈ c.support, (MulOpposite.unop (b.repr (c k) j) : Du) • B k
    let q : (j : J) → ↥(Q j) := fun j ↦ quasiKernelAtSmulEquiv hu hu0 (hb0 j) (y j)
    have hq_sum : ∑ j ∈ S, (q j : V) = 0 := by
      calc ∑ j ∈ S, (q j : V)
          = ∑ j ∈ S, (b j).val • (y j : V) := Finset.sum_congr rfl fun j _ ↦
              quasiKernelAtSmulEquiv_apply hu hu0 (hb0 j) (y j)
        _ = ∑ j ∈ S, ∑ k ∈ c.support, linearCombAddHom hu hu0 (B k).2 (b.repr (c k) j • b j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [addSubgroup_coe_sum, NearVectorSpace.smul_finset_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [quasiKernelAt_coe_smul, ← NearVectorSpace.mul_smul,
                ← MulOpposite.op_unop (b.repr (c k) j), LeftNearField.op_smul_eq_mul]; rfl
        _ = ∑ k ∈ c.support, linearCombAddHom hu hu0 (B k).2 (∑ j ∈ S, b.repr (c k) j • b j) :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ (_root_.map_sum _ _ _).symm)
        _ = ∑ k ∈ c.support, (c k).val • ((B k : _) : V) := Finset.sum_congr rfl fun k hk ↦ by
            rw [sum_basis_repr_eq b (c k)
              (Finset.subset_biUnion_of_mem (fun t ↦ (b.repr (c t)).support) hk)]; rfl
        _ = 0 := hc
    let z : DirectSum J (fun j ↦ ↥(Q j)) := ∑ j ∈ S, DirectSum.of (fun j' ↦ ↥(Q j')) j (q j)
    have hz_eq : z = 0 := hInt.1 ((by simpa [z, _root_.map_sum, DirectSum.coeAddMonoidHom_of]
      using hq_sum : DirectSum.coeAddMonoidHom Q z = 0).trans (_root_.map_zero _).symm)
    have hyj0 : ∀ j ∈ S, y j = 0 := fun j hj ↦ by
      have heval : z j = q j := by
        dsimp only [z]; rw [DirectSum.sum_apply, Finset.sum_eq_single j]
        · simp [DirectSum.of_eq_same]
        · intro j' _ hj'; simp [DirectSum.of_eq_of_ne (β := fun k ↦ ↥(Q k)) j' j _ hj'.symm]
        · exact fun hjn ↦ absurd hj hjn
      exact (quasiKernelAtSmulEquiv hu hu0 (hb0 j)).injective
        ((heval.symm.trans (by rw [hz_eq]; rfl)).trans (_root_.map_zero _).symm)
    have hcoeff0 : ∀ j ∈ S, ∀ k ∈ c.support, b.repr (c k) j = 0 := fun j hj k hk ↦
      MulOpposite.unop_injective (eq_zero_of_finset_sum_smul_eq_zero B.linearIndependent
        c.support (fun k' ↦ MulOpposite.unop (b.repr (c k') j)) (hyj0 j hj) k hk)
    refine Finsupp.ext fun k ↦ if hk : k ∈ c.support then b.repr.injective
      ((Finsupp.ext fun j ↦ if hj : j ∈ S then hcoeff0 j hj k hk else
        Finsupp.notMem_support_iff.mp fun hsup ↦ hj (Finset.mem_biUnion.mpr ⟨k, hk, hsup⟩)).trans
          (_root_.map_zero _).symm)
    else Finsupp.notMem_support_iff.mp hk
  have hcomb_surj : Function.Surjective combHom := fun v ↦ by
    obtain ⟨z, hz⟩ := hInt.2 v
    let w : J → quasiKernelAt F u hu hu0 :=
      fun j ↦ (quasiKernelAtSmulEquiv hu hu0 (hb0 j)).symm (z j)
    let K : Finset κ := z.support.biUnion (fun j ↦ (B.repr (w j)).support)
    let coeff : κ → Fu := fun k ↦ ∑ j ∈ z.support, MulOpposite.op (B.repr (w j) k) • b j
    let c : κ →₀ Fu := Finsupp.onFinset K coeff fun k hk ↦ by
      by_contra hkK; exact hk (Finset.sum_eq_zero fun j hj ↦ by
        simp [Finsupp.notMem_support_iff.mp fun h ↦ hkK (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)])
    refine ⟨c, ?_⟩; change combFun c = v
    calc combFun c
        = ∑ k ∈ K, (coeff k).val • ((B k : _) : V) :=
            Finsupp.onFinset_sum _ (fun k ↦ NearVectorSpace.zero_smul ((B k : _) : V))
      _ = ∑ k ∈ K, ∑ j ∈ z.support,
            linearCombAddHom hu hu0 (B k).2 (MulOpposite.op (B.repr (w j) k) • b j) :=
          Finset.sum_congr rfl fun k _ ↦ _root_.map_sum (linearCombAddHom hu hu0 (B k).2) _ _
      _ = ∑ j ∈ z.support, ∑ k ∈ K,
            ((b j).val * (B.repr (w j) k : Fu).val) • ((B k : quasiKernelAt F u hu hu0) : V) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            congrArg (· • ((B k : quasiKernelAt F u hu hu0) : V))
              (congrArg InducedNearField.val
                (LeftNearField.op_smul_eq_mul (B.repr (w j) k) (b j))))
      _ = ∑ j ∈ z.support, (b j).val • (w j : V) := Finset.sum_congr rfl fun j hj ↦ by
          have hlin := sum_basis_repr_eq B (w j)
            (Finset.subset_biUnion_of_mem (fun t ↦ (B.repr (w t)).support) hj)
          conv_rhs => rw [← hlin, addSubgroup_coe_sum, NearVectorSpace.smul_finset_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [NearVectorSpace.mul_smul, quasiKernelAt_coe_smul]
      _ = ∑ j ∈ z.support, (z j : V) := Finset.sum_congr rfl fun j _ ↦ by
          rw [← quasiKernelAtSmulEquiv_apply hu hu0 (hb0 j) (w j)]
          exact congrArg Subtype.val
            ((quasiKernelAtSmulEquiv hu hu0 (hb0 j)).apply_symm_apply (z j))
      _ = v := by simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using hz
  exact {
    toAddEquiv := AddEquiv.ofBijective combHom ⟨hcomb_inj, hcomb_surj⟩
    map_smul' := fun α c ↦ smul_finsupp_sum_eq hu hu0 (fun k ↦ ((B k : _) : V)) α c }

/-- Theorem 4.3: `(8) → (7)`. -/
theorem thm43_cond8_implies_cond7 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] : Thm43Cond8 F V → Thm43Cond7 F V := by
  rintro ⟨u, hu, hu0, J, _, b, _, hInt⟩
  let D := DistributiveSubring (InducedNearField F u hu hu0)
  let ψ := linearCombLinearEquiv hu hu0 b hInt
    (Module.Basis.ofVectorSpace D (quasiKernelAt F u hu hu0))
  refine ⟨u, hu, hu0, Module.Basis.ofVectorSpaceIndex D (quasiKernelAt F u hu hu0), ⟨{
    toAddEquiv := ψ.toAddEquiv.symm
    map_smul' := fun α x ↦ ψ.injective (by
      have h1 := ψ.toAddEquiv.apply_symm_apply (α • x)
      have h2 : ψ (MulEquiv.refl F α • ψ.toAddEquiv.symm x) = α • x := by
        rw [ψ.map_smul, MulEquiv.refl_apply]
        exact congrArg (α • ·) (ψ.toAddEquiv.apply_symm_apply x)
      exact h1.trans h2.symm) }⟩⟩

/-- Theorem 4.3: `(7) ↔ (8)`. -/
theorem thm43_cond7_iff_cond8 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] : Thm43Cond7 F V ↔ Thm43Cond8 F V :=
  ⟨thm43_cond7_implies_cond8, thm43_cond8_implies_cond7⟩

private theorem isDistributiveElem_of_addAt_eq {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] {u₁ u₂ : V} (hu₁ : u₁ ∈ quasiKernel F V) (hu₁0 : u₁ ≠ 0)
    (hu₂ : u₂ ∈ quasiKernel F V) (hu₂0 : u₂ ≠ 0) (hadd : addAt F u₁ = addAt F u₂) {x : F}
    (hx : IsDistributiveElem (InducedNearField F u₁ hu₁ hu₁0) ⟨x⟩) :
    IsDistributiveElem (InducedNearField F u₂ hu₂ hu₂0) ⟨x⟩ := fun a b ↦ InducedNearField.ext (by
  have hval := congrArg InducedNearField.val (hx ⟨a.val⟩ ⟨b.val⟩)
  simp only [InducedNearField.add_val, InducedNearField.mul_val] at hval ⊢
  rw [← congrFun (congrFun hadd a.val) b.val, ← congrFun (congrFun hadd (a.val * x)) (b.val * x)]
  exact hval)

private noncomputable def distributiveRingEquivOfAddAtEq {F V : Type*} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] {u₁ u₂ : V} (hu₁ : u₁ ∈ quasiKernel F V)
    (hu₁0 : u₁ ≠ 0) (hu₂ : u₂ ∈ quasiKernel F V) (hu₂0 : u₂ ≠ 0)
    (hadd : addAt F u₁ = addAt F u₂) :
    DistributiveSubring (InducedNearField F u₁ hu₁ hu₁0) ≃+*
      DistributiveSubring (InducedNearField F u₂ hu₂ hu₂0) where
  toFun d := ⟨⟨(d : InducedNearField F u₁ hu₁ hu₁0).val⟩,
    isDistributiveElem_of_addAt_eq hu₁ hu₁0 hu₂ hu₂0 hadd d.2⟩
  invFun e := ⟨⟨(e : InducedNearField F u₂ hu₂ hu₂0).val⟩,
    isDistributiveElem_of_addAt_eq hu₂ hu₂0 hu₁ hu₁0 hadd.symm e.2⟩
  left_inv _ := DistributiveSubring.ext (InducedNearField.ext rfl)
  right_inv _ := DistributiveSubring.ext (InducedNearField.ext rfl)
  map_mul' _ _ := DistributiveSubring.ext (InducedNearField.ext rfl)
  map_add' _ _ := DistributiveSubring.ext (InducedNearField.ext (congrFun (congrFun hadd _) _))

private noncomputable def basisOfAddAtEq {F V κ : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] {u₁ u₂ : V} (hu₁ : u₁ ∈ quasiKernel F V) (hu₁0 : u₁ ≠ 0)
    (hu₂ : u₂ ∈ quasiKernel F V) (hu₂0 : u₂ ≠ 0) (hadd : addAt F u₁ = addAt F u₂)
    (B : Module.Basis κ (DistributiveSubring (InducedNearField F u₁ hu₁ hu₁0))
      (quasiKernelAt F u₁ hu₁ hu₁0)) :
    Module.Basis κ (DistributiveSubring (InducedNearField F u₂ hu₂ hu₂0))
      (quasiKernelAt F u₂ hu₂ hu₂0) :=
  let eR := distributiveRingEquivOfAddAtEq hu₁ hu₁0 hu₂ hu₂0 hadd
  let hQ := quasiKernelAt_eq_of_addAt_eq hu₁ hu₁0 hu₂ hu₂0 hadd
  let eM : quasiKernelAt F u₁ hu₁ hu₁0 ≃+ quasiKernelAt F u₂ hu₂ hu₂0 :=
    { toFun := fun x ↦ ⟨x.val, hQ ▸ x.2⟩, invFun := fun y ↦ ⟨y.val, hQ.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  let heM : ∀ (r : DistributiveSubring (InducedNearField F u₁ hu₁ hu₁0))
      (x : quasiKernelAt F u₁ hu₁ hu₁0), eM (r • x) = eR r • eM x := fun r x ↦ Subtype.ext (by
    have hL : (eM (r • x) : V) = ((r • x : quasiKernelAt F u₁ hu₁ hu₁0) : V) := rfl
    have hR : (eM x : V) = (x : V) := rfl
    rw [hL, quasiKernelAt_coe_smul, quasiKernelAt_coe_smul, hR]; rfl)
  semilinearMapBasis eR eM heM B

private theorem isScalarBasis_of_cond8_base {F : Type u} {V : Type v} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] {u₀ : V} (hu₀ : u₀ ∈ quasiKernel F V)
    (hu₀0 : u₀ ≠ 0) {J : Type*} [DecidableEq J]
    (b₀ : Module.Basis J (DistributiveSubring (InducedNearField F u₀ hu₀ hu₀0))ᵐᵒᵖ
      (InducedNearField F u₀ hu₀ hu₀0))
    (hInt : DirectSum.IsInternal (fun j : J ↦
      quasiKernelAt F ((b₀ j).val • u₀) (smul_mem_quasiKernel hu₀ (b₀ j).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ b₀.ne_zero j (InducedNearField.ext h)) hu₀0)))
    {κ : Type*} (B : Module.Basis κ (DistributiveSubring (InducedNearField F u₀ hu₀ hu₀0))
      (quasiKernelAt F u₀ hu₀ hu₀0)) :
    IsScalarBasis F (fun k ↦ ((B k : quasiKernelAt F u₀ hu₀ hu₀0) : V)) := by
  let ψ := linearCombLinearEquiv hu₀ hu₀0 b₀ hInt B
  rw [isScalarBasis_iff, scalarLinearIndependent_iff]
  refine ⟨⟨fun k ↦ quasiKernelAt_subset_quasiKernel hu₀ hu₀0 (B k).2, fun c hc ↦ ?_⟩,
    le_antisymm le_top fun w _ ↦ ?_⟩
  · let c' : κ →₀ InducedNearField F u₀ hu₀ hu₀0 := c.mapRange InducedNearField.mk rfl
    have hc' : ψ c' = 0 := by
      change c'.sum (fun k a ↦ a.val • ((B k : _) : V)) = 0
      rw [Finsupp.sum_mapRange_index (fun _ ↦ NearVectorSpace.zero_smul _)]; exact hc
    ext k; exact congrArg InducedNearField.val
      (congrArg (fun f : κ →₀ _ ↦ f k) (ψ.injective (hc'.trans (_root_.map_zero ψ).symm)))
  · let c : κ →₀ InducedNearField F u₀ hu₀ hu₀0 := ψ.symm w
    rw [(ψ.apply_symm_apply w).symm]
    change c.sum (fun k a ↦ a.val • ((B k : _) : V)) ∈ _; rw [Finsupp.sum]
    exact sum_mem fun k _ ↦ (NearSubspace.span F _).smul_mem (c k).val
      (NearSubspace.subset_span ⟨k, rfl⟩)

/-- Universe-polymorphic form of Theorem 4.3 `(8) → (9)`: under `(8)`, any `(F_u)_d`-basis of
`Q_u(V)` indexed by any type `κ : Type*` is a scalar basis of `V` over `F`. -/
theorem thm43_cond8_implies_cond9_univ {F : Type u} {V : Type v} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] (h8 : Thm43Cond8 F V)
    {u : V} (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) {κ : Type*}
    (b : Module.Basis κ (DistributiveSubring (InducedNearField F u hu hu0))
      (quasiKernelAt F u hu hu0)) :
    IsScalarBasis F (fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V)) := by
  have hreg : IsRegular F V := thm43_cond7_implies_cond1 (thm43_cond8_implies_cond7 h8)
  rcases h8 with ⟨u₀, hu₀, hu₀0, J, _, b₀, _, hInt⟩
  obtain ⟨δ, hδ, hadd⟩ := isRegular_iff_forall_exists_addAt_eq.mp hreg u₀ hu₀ hu₀0 u hu hu0
  let b_u0 := basisOfAddAtEq (smul_mem_quasiKernel hu δ) (NearVectorSpace.smul_ne_zero hδ hu0)
    hu₀ hu₀0 hadd.symm (deltaBasis b hδ)
  have hsb := isScalarBasis_of_cond8_base hu₀ hu₀0 b₀ hInt b_u0
  have hcoe : (fun k ↦ ((b_u0 k : quasiKernelAt F u₀ hu₀ hu₀0) : V)) =
      fun k ↦ δ • ((b k : quasiKernelAt F u hu hu0) : V) := funext fun k ↦ by
    have hbk : ((b_u0 k : quasiKernelAt F u₀ hu₀ hu₀0) : V) =
        ((deltaBasis b hδ k : _) : V) := by
      dsimp only [b_u0]; rw [basisOfAddAtEq, semilinearMapBasis_apply]; rfl
    exact hbk.trans (deltaBasis_apply b hδ k)
  rw [hcoe] at hsb
  simpa [NearVectorSpace.inv_smul_smul hδ] using hsb.smul_of_ne_zero (fun _ ↦ inv_ne_zero hδ)

/-- Theorem 4.3: `(8) → (9)`. -/
theorem thm43_cond8_implies_cond9 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] : Thm43Cond8 F V → Thm43Cond9 F V :=
  fun h8 _ hu hu0 _ b ↦ thm43_cond8_implies_cond9_univ h8 hu hu0 b

/-- Theorem 4.3: `(9) → (10)`. -/
theorem thm43_cond9_implies_cond10 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] : Thm43Cond9 F V → Thm43Cond10 F V := by
  intro h9; obtain ⟨u, hu, hu0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := V)
  let D := DistributiveSubring (InducedNearField F u hu hu0)
  let b := Module.Basis.ofVectorSpace D (quasiKernelAt F u hu hu0)
  refine ⟨Module.Basis.ofVectorSpaceIndex D (quasiKernelAt F u hu hu0),
    fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V), h9 u hu hu0 b, fun k₁ k₂ ↦ ?_⟩
  exact (addAt_eq_of_mem_quasiKernelAt_ne hu hu0 (b k₁).2 (fun h ↦ b.ne_zero k₁ (Subtype.ext h)))
    |>.trans (addAt_eq_of_mem_quasiKernelAt_ne hu hu0 (b k₂).2
      (fun h ↦ b.ne_zero k₂ (Subtype.ext h))).symm

/-- **Theorem 4.3** (`\label{thm1}`): for any nontrivial left near-vector space `V` over `F`, the
ten conditions `Thm43Cond1` through `Thm43Cond10` are all equivalent. -/
theorem theorem_4_3 (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [Nontrivial V] :
    List.TFAE
      [Thm43Cond1 F V, Thm43Cond2 F V, Thm43Cond3 F V, Thm43Cond4 F V, Thm43Cond5 F V,
       Thm43Cond6 F V, Thm43Cond7 F V, Thm43Cond8 F V, Thm43Cond9 F V, Thm43Cond10 F V] := by
  have h12 : Thm43Cond1 F V ↔ Thm43Cond2 F V := thm43_cond1_iff_cond2
  have h17 : Thm43Cond1 F V ↔ Thm43Cond7 F V := thm43_cond1_iff_cond7
  have h18 : Thm43Cond1 F V ↔ Thm43Cond8 F V := h17.trans thm43_cond7_iff_cond8
  refine List.tfae_of_forall (b := Thm43Cond1 F V) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, h12.symm, (h12.trans thm43_cond2_iff_cond3).symm,
    (h12.trans thm43_cond2_iff_cond4).symm, (h12.trans thm43_cond2_iff_cond5).symm,
    thm43_cond1_iff_cond6.symm, h17.symm, h18.symm,
    ⟨fun h9 ↦ thm43_cond7_implies_cond1
      (thm43_cond10_implies_cond7 (thm43_cond9_implies_cond10 h9)),
      fun h1 ↦ thm43_cond8_implies_cond9 (h18.mp h1)⟩,
    ⟨fun h10 ↦ thm43_cond7_implies_cond1 (thm43_cond10_implies_cond7 h10),
      thm43_cond1_implies_cond10⟩]

/-- Explicit conjunction of the ten key links from Theorem 4.3's proof chain. -/
theorem theorem_4_3_iff_pair (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [Nontrivial V] :
    (Thm43Cond1 F V ↔ Thm43Cond2 F V) ∧ (Thm43Cond2 F V ↔ Thm43Cond3 F V) ∧
      (Thm43Cond2 F V ↔ Thm43Cond4 F V) ∧ (Thm43Cond2 F V ↔ Thm43Cond5 F V) ∧
      (Thm43Cond1 F V ↔ Thm43Cond6 F V) ∧ (Thm43Cond1 F V ↔ Thm43Cond7 F V) ∧
      (Thm43Cond7 F V ↔ Thm43Cond8 F V) ∧ (Thm43Cond8 F V → Thm43Cond9 F V) ∧
      (Thm43Cond9 F V → Thm43Cond10 F V) ∧ (Thm43Cond10 F V → Thm43Cond7 F V) :=
  ⟨thm43_cond1_iff_cond2, thm43_cond2_iff_cond3, thm43_cond2_iff_cond4, thm43_cond2_iff_cond5,
    thm43_cond1_iff_cond6, thm43_cond1_iff_cond7, thm43_cond7_iff_cond8,
    thm43_cond8_implies_cond9, thm43_cond9_implies_cond10, thm43_cond10_implies_cond7⟩

end Theorem43Proofs

/-! ### 5. Counterexample refuting the missing `i ≠ j` side condition in literal (8) -/

section Cond8Counterexample

/-- **Concrete `ℚ` witness for the missing-`i ≠ j` side condition in literal Theorem 4.3(8)**:
on `ℚ` over `ℚ` with `u = 1` and `J = Fin 1`, the singleton basis `b 0 = 1` satisfies
`DirectSum.IsInternal`, yet fails
`∀ i j : Fin 1, addAt ℚ ((b i).val • 1) ≠ addAt ℚ ((b j).val • 1)` at `i = j = 0`. -/
theorem theorem_4_3_cond8_rat_witness :
    let h1Q : (1 : ℚ) ∈ quasiKernel ℚ ℚ := by rw [quasiKernel_self]; trivial
    ∃ (b : Module.Basis (Fin 1)
        (DistributiveSubring (InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero))ᵐᵒᵖ
        (InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero)),
      b 0 = 1 ∧ IsRegular ℚ ℚ ∧ DirectSum.IsInternal (fun j : Fin 1 ↦
        quasiKernelAt ℚ ((b j).val • (1 : ℚ)) (smul_mem_quasiKernel h1Q (b j).val)
          (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h))
            one_ne_zero)) ∧
      ¬ (∀ i j : Fin 1, addAt ℚ ((b i).val • (1 : ℚ)) ≠ addAt ℚ ((b j).val • (1 : ℚ))) := by
  intro h1Q
  let F1 := InducedNearField ℚ (1 : ℚ) h1Q one_ne_zero; let D1 := DistributiveSubring F1
  let dOf : F1 → D1 := fun a ↦ ⟨a, fun x y ↦ InducedNearField.ext (by
    dsimp only [F1]; simp [InducedNearField.mul_val, InducedNearField.add_val, addAt_self_one,
      add_mul])⟩
  let e : F1 ≃ₗ[D1ᵐᵒᵖ] (Fin 1 →₀ D1ᵐᵒᵖ) :=
    { toFun := fun a ↦ Finsupp.single 0 (MulOpposite.op (dOf a))
      invFun := fun f ↦ ((MulOpposite.unop (f 0) : D1) : F1)
      left_inv := fun _ ↦ InducedNearField.ext (by simp only [Finsupp.single_eq_same]; rfl)
      right_inv := fun f ↦ Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i]; apply MulOpposite.unop_injective; apply DistributiveSubring.ext
        apply InducedNearField.ext; simp only [Finsupp.single_eq_same]; rfl
      map_add' := fun a₁ a₂ ↦ Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          ← MulOpposite.op_add]
        exact congrArg MulOpposite.op (DistributiveSubring.ext (InducedNearField.ext rfl))
      map_smul' := fun r a ↦ Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i]; simp only [RingHom.id_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul]; dsimp only [F1, D1] at r ⊢
        rw [← MulOpposite.op_unop r, LeftNearField.op_smul_eq_mul, ← MulOpposite.op_mul]
        exact congrArg MulOpposite.op (DistributiveSubring.ext (InducedNearField.ext rfl)) }
  let b : Module.Basis (Fin 1) D1ᵐᵒᵖ F1 := Module.Basis.ofRepr e
  have hb0 : b 0 = 1 := by rw [Module.Basis.coe_ofRepr]; apply InducedNearField.ext; simp [e, dOf]
  refine ⟨b, hb0, isRegular_self ℚ, ⟨fun z₁ z₂ hz ↦ ?_, fun q ↦ ?_⟩, fun h ↦ h 0 0 rfl⟩
  · have hsub : ∀ z : DirectSum (Fin 1) (fun j ↦ ↥(quasiKernelAt ℚ ((b j).val • (1 : ℚ))
        (smul_mem_quasiKernel h1Q (b j).val) (NearVectorSpace.smul_ne_zero
          (fun h ↦ b.ne_zero j (InducedNearField.ext h)) one_ne_zero))),
        (DirectSum.coeAddMonoidHom _ z : ℚ) = (z 0 : ℚ) := fun z ↦ by
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, Finset.sum_subset
        (Finset.subset_univ z.support) (fun i _ hi ↦ by simp [DFinsupp.notMem_support_iff.mp hi])]
      exact Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (Fin.eq_zero j) hj)
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0)
    refine DFinsupp.ext fun i ↦ ?_; rw [Fin.eq_zero i]
    exact Subtype.ext (by rw [← hsub z₁, ← hsub z₂, hz])
  · have hmem : q ∈ quasiKernelAt ℚ ((b 0).val • (1 : ℚ)) (smul_mem_quasiKernel h1Q (b 0).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero 0 (InducedNearField.ext h))
          one_ne_zero) := by
      rw [mem_quasiKernelAt_iff_forall_addAt]; intro α β; simp [hb0, addAt_self_one, add_mul]
    exact ⟨DirectSum.of _ 0 ⟨q, hmem⟩, by simp [DirectSum.coeAddMonoidHom_of]⟩

/-- **Formal counterexample refuting the literal (missing-`i ≠ j`) statement of Theorem 4.3(8)**.
-/
theorem theorem_4_3_cond8_literal_counterexample :
    ¬ ∀ (F : Type) [LeftNearField F] (V : Type) [AddCommGroup V] [SMul F V]
      [NearVectorSpace F V] [Nontrivial V], IsRegular F V →
        ∃ (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0) (J : Type) (_ : DecidableEq J)
          (b : Module.Basis J (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ
            (InducedNearField F u hu hu0)),
          (∀ i j : J, addAt F ((b i).val • u) ≠ addAt F ((b j).val • u)) ∧
          DirectSum.IsInternal (fun j : J ↦
            quasiKernelAt F ((b j).val • u) (smul_mem_quasiKernel hu (b j).val)
              (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h))
                hu0)) := by
  intro h; obtain ⟨_, _, _, J, _, b, hne, _⟩ := h ℚ ℚ (isRegular_self ℚ)
  obtain ⟨j₀⟩ := b.index_nonempty; exact hne j₀ j₀ rfl

end Cond8Counterexample

end Papers.arxiv_2407_17134
