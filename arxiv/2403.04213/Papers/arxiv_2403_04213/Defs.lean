module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.WittAlgebra.OmegaModule
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Core Definitions for `arXiv:2403.04213` ($\mathrm{Vir}$ and $\mathcal{W}(\pm 1)$)

Core types, bases, Lie brackets, and rank-one enveloping-freeness predicate for Sections 1–2 of
Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang, *Representations of non-finitely graded
Lie algebras related to Virasoro algebra* (`arXiv:2403.04213v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».Vir`: the complex centerless Virasoro Lie algebra
  (`LieAlgebra.Witt ℂ`), with negated generators `Vir.gen`, basis `Vir.basis`, and Cartan
  subalgebra `Vir.cartanVir` (`LieAlgebra.Witt.cartanSubalgebra ℂ`).
- `Papers.«arxiv-2403.04213».WAlg`: the complex non-finitely graded Lie algebra
  $\mathcal{W}(\epsilon)$ (`(ℤ × ℕ) →₀ ℂ`) for $\epsilon = \pm 1$ with basis `WAlg.basis` and
  bracket `[L_{i,m}, L_{j,n}] = (j - i) L_{i+j, m+n} + \epsilon(m - n) L_{i+j, m+n-\epsilon}`.
- `Papers.«arxiv-2403.04213».IsFreeRankOne`: predicate asserting that a `ℂ`-Lie module `M` over
  `L` is free of rank `1` over `UniversalEnvelopingAlgebra ℂ 𝔥`.
- `Papers.«arxiv-2403.04213».OmegaVir`: the rank-one free
  $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-module $\Omega_{\mathrm{Vir}}(\lambda, \alpha) =
  \mathbb{C}[t]$ realized by `LieAlgebra.Witt.OmegaModule ℂ`.
-/

public section

namespace Papers.arxiv_2403_04213

/-! ### The centerless Virasoro Lie algebra `Vir` -/

/-- The complex centerless Virasoro Lie algebra $\mathrm{Vir}$ with basis $\{L_i \mid i \in \Z\}$
and Lie bracket $[L_i, L_j] = (j - i) L_{i+j}$, realized as `LieAlgebra.Witt ℂ` with negated
standard generators. -/
public abbrev Vir : Type := LieAlgebra.Witt ℂ

namespace Vir

/-- The standard basis vector $L_i = -L^{\mathrm{Witt}}_i$ ($i \in \Z$) of `Vir`. -/
@[expose] noncomputable def gen (i : ℤ) : Vir := -(LieAlgebra.Witt.L i : Vir)

/-- Definitional formula for `Vir.gen i`. -/
lemma gen_def (i : ℤ) : gen i = -(LieAlgebra.Witt.L i : Vir) := rfl

/-- The standard `ℤ`-indexed `ℂ`-basis `{L_i | i ∈ ℤ}` of `Vir`. -/
noncomputable def basis : Module.Basis ℤ ℂ Vir :=
  (LieAlgebra.Witt.basis ℂ).unitsSMul (fun _ ↦ (-1 : ℂˣ))

/-- Applying `Vir.basis` to `i : ℤ` yields `Vir.gen i`. -/
@[simp] lemma basis_apply (i : ℤ) : basis i = gen i := by
  simp [basis, gen, Module.Basis.unitsSMul_apply, Units.smul_def]

/-- `Vir.gen i` is nonzero for every `i : ℤ`. -/
lemma gen_ne_zero (i : ℤ) : gen i ≠ 0 := by
  rw [← basis_apply]
  exact basis.ne_zero i

/-- Evaluating `⁅gen i, gen j⁆` in `Vir`: $[L_i, L_j] = (j - i) L_{i+j}$. -/
@[simp] lemma bracket_gen (i j : ℤ) :
    ⁅gen i, gen j⁆ = ((j - i : ℤ) : ℂ) • gen (i + j) := by
  rw [gen_def, gen_def, gen_def, neg_lie, lie_neg, neg_neg, LieAlgebra.Witt.lie_L_L]
  have hneg : ((i - j : ℤ) : ℂ) = -((j - i : ℤ) : ℂ) := by push_cast; ring
  rw [hneg, neg_smul, ← smul_neg]

/-- The 1-dimensional Cartan subalgebra $\mathfrak{h}_{\mathrm{Vir}} = \mathbb{C} L_0$ of `Vir`,
reusing `LieAlgebra.Witt.cartanSubalgebra ℂ`. -/
public noncomputable abbrev cartanVir : LieSubalgebra ℂ Vir := LieAlgebra.Witt.cartanSubalgebra ℂ

/-- Definitional carrier of `cartanVir`. -/
lemma cartanVir_toSubmodule :
    (cartanVir : Submodule ℂ Vir) = Submodule.span ℂ {gen 0} := by
  rw [LieAlgebra.Witt.cartanSubalgebra_toSubmodule, LieAlgebra.Witt.grading_def, gen_def]
  ext x
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc, neg_smul, smul_neg, neg_neg]⟩,
    fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc, smul_neg, neg_smul]⟩⟩

/-- `gen 0` belongs to `cartanVir`. -/
lemma gen_zero_mem_cartanVir : gen 0 ∈ cartanVir :=
  LieAlgebra.Witt.neg_L_zero_mem_cartanSubalgebra ℂ

end Vir

/-! ### The non-finitely graded Lie algebras `W(1)` and `W(-1)` -/

/-- Sign parameter $\epsilon \in \{1, -1\}$ indexing the non-finitely graded Virasoro Lie algebras
$\mathcal{W}(\epsilon)$. -/
inductive Eps : Type
  | plus : Eps
  | minus : Eps
  deriving DecidableEq, Repr

/-- The complex non-finitely graded Lie algebra $\mathcal{W}(\epsilon)$ ($\epsilon = \pm 1$)
with basis $\{L_{i,m} \mid i \in \mathbb{Z},\, m \in \mathbb{N}\}$ and Lie bracket
$[L_{i,m}, L_{j,n}] = (j - i) L_{i+j,m+n} + \epsilon(m - n) L_{i+j,m+n-\epsilon}$. -/
@[ext]
structure WAlg (ε : Eps) : Type where
  /-- Underlying finitely supported `ℤ × ℕ`-indexed complex coefficient vector. -/
  toFinsupp : (ℤ × ℕ) →₀ ℂ

namespace WAlg

section Linear

variable {ε : Eps}

/-- Equivalence between `(ℤ × ℕ) →₀ ℂ` and `WAlg ε`. -/
@[expose] def ofFinsupp : ((ℤ × ℕ) →₀ ℂ) ≃ WAlg ε := ⟨mk, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `WAlg.ofFinsupp`. -/
lemma ofFinsupp_def (x : (ℤ × ℕ) →₀ ℂ) : (ofFinsupp x : WAlg ε) = ⟨x⟩ := rfl

/-- Unwrapping `ofFinsupp` recovers the underlying `Finsupp`. -/
@[simp, grind =] lemma toFinsupp_ofFinsupp (x : (ℤ × ℕ) →₀ ℂ) :
    (ofFinsupp x : WAlg ε).toFinsupp = x := rfl

/-- Wrapping `x.toFinsupp` recovers `x`. -/
@[simp, grind =] lemma ofFinsupp_toFinsupp (x : WAlg ε) : ofFinsupp x.toFinsupp = x := rfl

/-- Additive commutative group structure on `WAlg ε`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WAlg ε) :=
  ofFinsupp.symm.addCommGroup

/-- Complex vector space structure on `WAlg ε`. -/
noncomputable instance instModule : Module ℂ (WAlg ε) :=
  AddEquiv.module ℂ { ofFinsupp.symm with map_add' _ _ := rfl }

/-- Underlying `Finsupp` of `0 : WAlg ε`. -/
@[simp] lemma toFinsupp_zero : (0 : WAlg ε).toFinsupp = 0 := rfl

/-- `toFinsupp` preserves addition. -/
@[simp] lemma toFinsupp_add (x y : WAlg ε) : (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- `toFinsupp` preserves negation. -/
@[simp] lemma toFinsupp_neg (x : WAlg ε) : (-x).toFinsupp = -x.toFinsupp := rfl

/-- `toFinsupp` preserves subtraction. -/
@[simp] lemma toFinsupp_sub (x y : WAlg ε) : (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- `toFinsupp` preserves `ℕ`-scalar multiplication. -/
@[simp] lemma toFinsupp_nsmul (n : ℕ) (x : WAlg ε) : (n • x).toFinsupp = n • x.toFinsupp := rfl

/-- `toFinsupp` preserves `ℤ`-scalar multiplication. -/
@[simp] lemma toFinsupp_zsmul (n : ℤ) (x : WAlg ε) : (n • x).toFinsupp = n • x.toFinsupp := rfl

/-- `toFinsupp` preserves `ℂ`-scalar multiplication. -/
@[simp] lemma toFinsupp_smul (c : ℂ) (x : WAlg ε) : (c • x).toFinsupp = c • x.toFinsupp := rfl

/-- Linear equivalence between `WAlg ε` and `(ℤ × ℕ) →₀ ℂ`. -/
@[expose] noncomputable def toFinsuppLinearEquiv : WAlg ε ≃ₗ[ℂ] ((ℤ × ℕ) →₀ ℂ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `toFinsuppLinearEquiv`. -/
@[simp] lemma toFinsuppLinearEquiv_apply (x : WAlg ε) :
    toFinsuppLinearEquiv x = x.toFinsupp := rfl

/-- Evaluating `toFinsuppLinearEquiv.symm`. -/
@[simp] lemma toFinsuppLinearEquiv_symm_apply (x : (ℤ × ℕ) →₀ ℂ) :
    (toFinsuppLinearEquiv (ε := ε)).symm x = ofFinsupp x := rfl

variable (ε) in
/-- The standard basis generator $L_{i,m}$ ($i \in \Z,\, m \in \N$) of `WAlg ε`. -/
@[expose] noncomputable def gen (i : ℤ) (m : ℕ) : WAlg ε := ⟨Finsupp.single (i, m) 1⟩

/-- Definitional formula for `WAlg.gen ε i m`. -/
lemma gen_def (i : ℤ) (m : ℕ) : gen ε i m = ⟨Finsupp.single (i, m) 1⟩ := rfl

/-- Underlying `Finsupp` of `WAlg.gen ε i m`. -/
@[simp] lemma toFinsupp_gen (i : ℤ) (m : ℕ) :
    (gen ε i m).toFinsupp = Finsupp.single (i, m) 1 := rfl

variable (ε) in
/-- The standard `(ℤ × ℕ)`-indexed `ℂ`-basis `{L_{i,m}}` of `WAlg ε`. -/
noncomputable def basis : Module.Basis (ℤ × ℕ) ℂ (WAlg ε) :=
  (Finsupp.basisSingleOne : Module.Basis (ℤ × ℕ) ℂ ((ℤ × ℕ) →₀ ℂ)).map
    toFinsuppLinearEquiv.symm

/-- Applying `WAlg.basis` to `(i, m)` yields `WAlg.gen ε i m`. -/
@[simp] lemma basis_apply (i : ℤ) (m : ℕ) : basis ε (i, m) = gen ε i m := by
  simp [basis, gen_def, ofFinsupp_def]

/-- `WAlg.gen ε i m` is nonzero. -/
lemma gen_ne_zero (i : ℤ) (m : ℕ) : gen ε i m ≠ 0 := by
  rw [← basis_apply]
  exact (basis ε).ne_zero (i, m)

end Linear

/-! #### Bracket operations on `WAlg ε` -/

/-- Generator bracket for $\mathcal{W}(\epsilon)$ ($\epsilon = \pm 1$). -/
@[expose] noncomputable def genBracket (ε : Eps) (a b : ℤ × ℕ) : WAlg ε :=
  match ε with
  | .plus =>
    ((b.1 - a.1 : ℤ) : ℂ) • gen .plus (a.1 + b.1) (a.2 + b.2) +
      if a.2 + b.2 = 0 then 0 else ((a.2 - b.2 : ℤ) : ℂ) • gen .plus (a.1 + b.1) (a.2 + b.2 - 1)
  | .minus =>
    ((b.1 - a.1 : ℤ) : ℂ) • gen .minus (a.1 + b.1) (a.2 + b.2) -
      ((a.2 - b.2 : ℤ) : ℂ) • gen .minus (a.1 + b.1) (a.2 + b.2 + 1)

/-- Bilinear bracket map on `WAlg ε`. -/
@[expose] noncomputable def bracketBilin (ε : Eps) : WAlg ε →ₗ[ℂ] WAlg ε →ₗ[ℂ] WAlg ε :=
  (basis ε).constr ℂ fun a ↦ (basis ε).constr ℂ fun b ↦ genBracket ε a b

/-- Lie bracket on `WAlg ε`. -/
noncomputable instance instBracket (ε : Eps) : Bracket (WAlg ε) (WAlg ε) :=
  ⟨fun x y ↦ bracketBilin ε x y⟩

end WAlg

/-- The rank-one Lie algebra $\mathcal{W}(1)$. -/
public abbrev WPlus : Type := WAlg .plus

/-- The rank-one Lie algebra $\mathcal{W}(-1)$. -/
public abbrev WMinus : Type := WAlg .minus

/-! ### Free rank-one `U(𝔥)`-modules and `OmegaVir` -/

/-- A `ℂ`-Lie module `M` over `L` is a free $\mathcal{U}(\mathfrak{h})$-module of rank one
with respect to a Lie subalgebra `𝔥 : LieSubalgebra ℂ L` when `M` is free of rank `1` as a module
over `UniversalEnvelopingAlgebra ℂ 𝔥` (via `TauCeti.UniversalEnvelopingAlgebra.asModule`). -/
def IsFreeRankOne (L : Type*) [LieRing L] [LieAlgebra ℂ L] (𝔥 : LieSubalgebra ℂ L)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] : Prop :=
  let : Module (UniversalEnvelopingAlgebra ℂ 𝔥) M :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ 𝔥 M
  Module.Free (UniversalEnvelopingAlgebra ℂ 𝔥) M ∧
    Module.rank (UniversalEnvelopingAlgebra ℂ 𝔥) M = 1

/-- Unfolding characterization of `IsFreeRankOne`. -/
lemma isFreeRankOne_iff (L : Type*) [LieRing L] [LieAlgebra ℂ L] (𝔥 : LieSubalgebra ℂ L)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    IsFreeRankOne L 𝔥 M ↔
      let : Module (UniversalEnvelopingAlgebra ℂ 𝔥) M :=
        TauCeti.UniversalEnvelopingAlgebra.asModule ℂ 𝔥 M
      Module.Free (UniversalEnvelopingAlgebra ℂ 𝔥) M ∧
        Module.rank (UniversalEnvelopingAlgebra ℂ 𝔥) M = 1 :=
  Iff.rfl

/-- The rank-one free $\mathcal{U}(\mathfrak{h}_{\mathrm{Vir}})$-module
$\Omega_{\mathrm{Vir}}(\lambda, \alpha) = \mathbb{C}[t]$ over $\mathrm{Vir}$, realized directly by
`LieAlgebra.Witt.OmegaModule ℂ`. -/
public abbrev OmegaVir (lam α : ℂ) (hlam : lam ≠ 0) : Type :=
  LieAlgebra.Witt.OmegaModule ℂ lam α hlam

end Papers.arxiv_2403_04213
