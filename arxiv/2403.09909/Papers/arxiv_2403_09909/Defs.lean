module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Flags of Modules, Dictionary of Flags, and Cokernel Flags

Core definitions and API for Yifeng Huang, *Cokernels of random matrix products and flag
Cohen--Lenstra heuristic* (`arXiv:2403.09909`):

- **Surjective flags** (`SurjFlag R k`): chains of surjections of finitely generated $R$-modules
  $G_k \twoheadrightarrow \dots \twoheadrightarrow G_1 \twoheadrightarrow G_0 = 0$, together with
  composite surjections (`SurjFlag.compMap`, `SurjFlag.toObj`), flag isomorphisms
  (`SurjFlagEquiv`), and the automorphism group (`SurjFlagAut`).
- **Injective flags and the dictionary of flags** (`InjFlag R n k`, `quotFlag`, `kerFlag`,
  `SurjFlag.Surj`): chains of submodules $F_k \le \dots \le F_1 \le F_0 = R^n$, surjections
  $R^n \twoheadrightarrow \mathbf{G}$, the canonical equivalence
  $R^n / \mathit{ker}(f) \simeq \mathbf{G}$ (`quotFlagKerFlagEquiv`), and the canonical orbit
  correspondence.
- **Isomorphism classes** (`FlagClass R k`, `toFlagClass`): the set $\mathbf{Fl}_k(R)$ of
  isomorphism classes of $k$-surjective flags of finitely generated $R$-modules, realized without
  universe increase as the quotient of $\Sigma_{n \in \mathbb{N}} \mathcal{F}l_k(R^n)$, with
  canonical invariants `FlagClass.IsFinite`, `FlagClass.objCard`, `FlagClass.autCard`,
  `FlagClass.rank`, and `FlagClass.stepExp`.
- **Rank and matrix-chain cokernel flags** (`ModPQuot`, `padicRank`, `uExt`, `MatrixChain`,
  `chainProdLin`, `imFlag`, `cokerFlag`): the $\mathbb{F}_p$-rank
  $r(G) = \dim_{\mathbb{F}_p}(G / pG)$ and the image/cokernel flags
  $\mathit{im}(M_1, \dots, M_k)$ and $\mathbf{cok}(M_1, \dots, M_k)$ for square and non-square
  chains of matrices over $\mathbb{Z}_p$.

## Main declarations

- `SurjFlag`, `SurjFlag.compMap`, `SurjFlag.toObj`, `SurjFlagEquiv`, `SurjFlagAut`.
- `InjFlag`, `quotFlag`, `SurjFlag.Surj`, `kerFlag`, `quotFlagKerFlagEquiv`,
  `kerFlag_quotFlag`, `kerFlag_eq_iff_exists_smul`.
- `FlagClass`, `toFlagClass`, `toFlagClass_eq_iff`, `FlagClass.IsFinite`, `FlagClass.objCard`,
  `FlagClass.autCard`, `FlagClass.rank`, `FlagClass.stepExp`.
- `ModPQuot`, `padicRank`, `uExt`, `MatrixChain`, `chainProdLin`, `imFlag`, `cokerFlag`,
  `cokerFlag_eq_quotFlag_imFlag`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 1.1: `SurjFlag`, `SurjFlagAut`, `FlagClass`, `cokerFlag`.
  - Section 1.3 (rank $r(G)$): `ModPQuot`, `padicRank`.
  - Section 2.1: `SurjFlag.Surj`, `InjFlag`, `quotFlag`, `kerFlag`,
    `quotFlagKerFlagEquiv`, `kerFlag_quotFlag`, `imFlag`, `cokerFlag_eq_quotFlag_imFlag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open scoped Pointwise

universe u v w

/-! ### 1. Surjective Flags, Flag Isomorphisms, and Automorphism Groups -/

/-- A $k$-surjective flag of finitely generated $R$-modules: a chain of surjective $R$-linear maps
$G_k \twoheadrightarrow G_{k-1} \twoheadrightarrow \dots \twoheadrightarrow G_1 \twoheadrightarrow
G_0 = 0$. -/
structure SurjFlag (R : Type u) [CommRing R] (k : ℕ) where
  /-- The underlying finitely generated $R$-modules $G_0, G_1, \dots, G_k$. -/
  obj : Fin (k + 1) → Type v
  /-- Additive commutative group structure on each $G_i$. -/
  addCommGroup : ∀ i, AddCommGroup (obj i)
  /-- $R$-module structure on each $G_i$. -/
  module : ∀ i, Module R (obj i)
  /-- Each $G_i$ is finitely generated over $R$. -/
  finite : ∀ i, Module.Finite R (obj i)
  /-- Normalization $G_0 = 0$. -/
  subsingleton_zero : Subsingleton (obj 0)
  /-- The step surjections $\phi_i : G_{i+1} \twoheadrightarrow G_i$ for $0 \le i < k$. -/
  map : ∀ i : Fin k, obj i.succ →ₗ[R] obj i.castSucc
  /-- Each step map $\phi_i$ is surjective. -/
  surjective : ∀ i : Fin k, Function.Surjective (map i)

/-- Additive commutative group instance on the $i$-th module of a $k$-surjective flag. -/
instance SurjFlag.instAddCommGroupObj {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) : AddCommGroup (G.obj i) :=
  G.addCommGroup i

/-- $R$-module instance on the $i$-th module of a $k$-surjective flag. -/
instance SurjFlag.instModuleObj {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) : Module R (G.obj i) :=
  G.module i

/-- Finite generation instance on the $i$-th module of a $k$-surjective flag. -/
instance SurjFlag.instModuleFiniteObj {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) : Module.Finite R (G.obj i) :=
  G.finite i

/-- Subsingleton instance for the $0$-th module $G_0 = 0$ of a $k$-surjective flag. -/
instance SurjFlag.instSubsingletonZero {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) : Subsingleton (G.obj 0) :=
  G.subsingleton_zero

namespace SurjFlag

variable {R : Type u} [CommRing R] {k : ℕ}

private def compMapAux (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ k), i.1 ≤ m → G.obj ⟨m, Nat.lt_succ_of_le hm⟩ →ₗ[R] G.obj i
  | 0, hm, him =>
      have hi0 : i = ⟨0, Nat.lt_succ_of_le hm⟩ := Fin.ext (Nat.le_zero.mp him)
      hi0 ▸ LinearMap.id
  | m + 1, hm, him =>
      if hEq : i.1 = m + 1 then
        (Fin.ext hEq : i = ⟨m + 1, Nat.lt_succ_of_le hm⟩) ▸ LinearMap.id
      else
        have hle : i.1 ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne him hEq)
        (compMapAux G i m (Nat.le_of_succ_le hm) hle).comp (G.map ⟨m, hm⟩)

/-- Composite transition map $G_j \twoheadrightarrow G_i$ for $i \le j$ in a $k$-surjective flag. -/
def compMap (G : SurjFlag.{u, v} R k) {i j : Fin (k + 1)} (hij : i ≤ j) :
    G.obj j →ₗ[R] G.obj i :=
  compMapAux G i j.1 (Nat.le_of_lt_succ j.2) hij

@[simp] theorem compMap_refl (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    G.compMap (le_refl i) = LinearMap.id := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero => rfl
  | succ m => simp [compMap, compMapAux]

@[simp] theorem compMap_succ (G : SurjFlag.{u, v} R k) {i : Fin (k + 1)} {m : Fin k}
    (h : i ≤ m.castSucc) :
    G.compMap (h.trans (Fin.castSucc_le_succ m)) = (G.compMap h).comp (G.map m) := by
  have hne : i.1 ≠ m.1 + 1 := ne_of_lt (Nat.lt_succ_of_le h)
  change compMapAux G i (m.1 + 1) m.2 _ = (compMapAux G i m.1 _ _).comp (G.map m)
  simp [compMapAux, hne]

theorem compMap_step (G : SurjFlag.{u, v} R k) (i : Fin k) :
    G.compMap (Fin.castSucc_le_succ i) = G.map i := by
  rw [compMap_succ G (le_refl i.castSucc), compMap_refl, LinearMap.id_comp]

theorem compMap_comp (G : SurjFlag.{u, v} R k) {i j l : Fin (k + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
    (G.compMap hij).comp (G.compMap hjl) = G.compMap (hij.trans hjl) := by
  rcases l with ⟨l, hl⟩
  induction l with
  | zero =>
    have hj0 : j = ⟨0, hl⟩ := Fin.ext (Nat.le_zero.mp hjl)
    subst hj0
    have hi0 : i = ⟨0, hl⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    apply LinearMap.ext; intro x
    exact Subsingleton.elim (α := G.obj 0) _ _
  | succ l ih =>
    by_cases hEq : j.1 = l + 1
    · have hj : j = ⟨l + 1, hl⟩ := Fin.ext hEq
      subst hj
      rw [compMap_refl, LinearMap.comp_id]
    · have hjle : j ≤ ⟨l, Nat.lt_of_succ_lt hl⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hjl hEq)
      let m : Fin k := ⟨l, Nat.lt_of_succ_lt_succ hl⟩
      have hsucc : (⟨l + 1, hl⟩ : Fin (k + 1)) = m.succ := rfl
      have hcast : (⟨l, Nat.lt_of_succ_lt hl⟩ : Fin (k + 1)) = m.castSucc := rfl
      have h1 : G.compMap hjl = (G.compMap hjle).comp (G.map m) := by
        simpa [hsucc, hcast] using G.compMap_succ (m := m) (hcast ▸ hjle)
      have h2 : G.compMap (hij.trans hjl) = (G.compMap (hij.trans hjle)).comp (G.map m) := by
        simpa [hsucc, hcast] using G.compMap_succ (m := m) (hij.trans (hcast ▸ hjle))
      rw [h1, h2, ← LinearMap.comp_assoc, ih (Nat.lt_of_succ_lt hl) hjle]

theorem compMap_surjective (G : SurjFlag.{u, v} R k) {i j : Fin (k + 1)} (hij : i ≤ j) :
    Function.Surjective (G.compMap hij) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    intro y
    exact ⟨y, Subsingleton.elim (α := G.obj 0) _ _⟩
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      subst hi
      rw [compMap_refl]
      exact Function.surjective_id
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      let m : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hsucc : (⟨j + 1, hj⟩ : Fin (k + 1)) = m.succ := rfl
      have hcast : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)) = m.castSucc := rfl
      have h1 : G.compMap hij = (G.compMap hile).comp (G.map m) := by
        simpa [hsucc, hcast] using G.compMap_succ (m := m) (hcast ▸ hile)
      rw [h1]
      exact (ih (Nat.lt_of_succ_lt hj) hile).comp (G.surjective m)

/-- The canonical surjection $G_k \twoheadrightarrow G_i$ from the top module of the flag. -/
def toObj (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) : G.obj (Fin.last k) →ₗ[R] G.obj i :=
  G.compMap (Fin.le_last i)

theorem toObj_def (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    G.toObj i = G.compMap (Fin.le_last i) := by rfl

@[simp] theorem toObj_last (G : SurjFlag.{u, v} R k) :
    G.toObj (Fin.last k) = LinearMap.id :=
  G.compMap_refl (Fin.last k)

theorem map_comp_toObj (G : SurjFlag.{u, v} R k) (i : Fin k) :
    (G.map i).comp (G.toObj i.succ) = G.toObj i.castSucc := by
  rw [toObj_def, toObj_def, ← compMap_step G i, compMap_comp]

@[simp] theorem map_toObj (G : SurjFlag.{u, v} R k) (i : Fin k) (x : G.obj (Fin.last k)) :
    G.map i (G.toObj i.succ x) = G.toObj i.castSucc x :=
  LinearMap.congr_fun (G.map_comp_toObj i) x

theorem toObj_surjective (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    Function.Surjective (G.toObj i) :=
  G.compMap_surjective (Fin.le_last i)

/-- Every module $G_i$ in a flag is finite whenever the top module $G_k$ is finite. -/
theorem finite_obj_of_finite_last (G : SurjFlag.{u, v} R k) [Finite (G.obj (Fin.last k))]
    (i : Fin (k + 1)) : Finite (G.obj i) :=
  Finite.of_surjective (G.toObj i) (G.toObj_surjective i)

end SurjFlag

/-- An isomorphism between two $k$-surjective flags of finitely generated $R$-modules. -/
@[ext]
structure SurjFlagEquiv {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (H : SurjFlag.{u, w} R k) where
  /-- Component $R$-linear isomorphisms $G_i \simeq_R H_i$. -/
  equiv : ∀ i : Fin (k + 1), G.obj i ≃ₗ[R] H.obj i
  /-- Compatibility with each step surjection $\phi_i$. -/
  comm : ∀ (i : Fin k) (x : G.obj i.succ),
    equiv i.castSucc (G.map i x) = H.map i (equiv i.succ x)

namespace SurjFlagEquiv

variable {R : Type u} [CommRing R] {k : ℕ}

/-- Identity isomorphism on a $k$-surjective flag. -/
def refl (G : SurjFlag.{u, v} R k) : SurjFlagEquiv G G where
  equiv i := LinearEquiv.refl R (G.obj i)
  comm _ _ := rfl

/-- Inverse of a flag isomorphism. -/
def symm {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k} (e : SurjFlagEquiv G H) :
    SurjFlagEquiv H G where
  equiv i := (e.equiv i).symm
  comm i y := by
    apply (e.equiv i.castSucc).injective
    rw [LinearEquiv.apply_symm_apply, e.comm i, LinearEquiv.apply_symm_apply]

/-- Composition of flag isomorphisms (`e₁.trans e₂` applies `e₁` then `e₂`). -/
def trans {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k} {K : SurjFlag R k}
    (e₁ : SurjFlagEquiv G H) (e₂ : SurjFlagEquiv H K) : SurjFlagEquiv G K where
  equiv i := (e₁.equiv i).trans (e₂.equiv i)
  comm i x := by simp [e₁.comm, e₂.comm]

@[simp] theorem refl_equiv (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    (refl G).equiv i = LinearEquiv.refl R (G.obj i) := by rfl

@[simp] theorem symm_equiv {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k}
    (e : SurjFlagEquiv G H) (i : Fin (k + 1)) :
    e.symm.equiv i = (e.equiv i).symm := by rfl

@[simp] theorem trans_equiv {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k} {K : SurjFlag R k}
    (e₁ : SurjFlagEquiv G H) (e₂ : SurjFlagEquiv H K) (i : Fin (k + 1)) :
    (e₁.trans e₂).equiv i = (e₁.equiv i).trans (e₂.equiv i) := by rfl

theorem comm_compMap {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k}
    (e : SurjFlagEquiv G H) {i j : Fin (k + 1)} (hij : i ≤ j) (x : G.obj j) :
    e.equiv i (G.compMap hij x) = H.compMap hij (e.equiv j x) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    rw [SurjFlag.compMap_refl, SurjFlag.compMap_refl]
    rfl
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      subst hi
      rw [SurjFlag.compMap_refl, SurjFlag.compMap_refl]
      rfl
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      let m : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hsucc : (⟨j + 1, hj⟩ : Fin (k + 1)) = m.succ := rfl
      have hcast : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)) = m.castSucc := rfl
      have hG : G.compMap hij = (G.compMap hile).comp (G.map m) := by
        simpa [hsucc, hcast] using G.compMap_succ (m := m) (hcast ▸ hile)
      have hH : H.compMap hij = (H.compMap hile).comp (H.map m) := by
        simpa [hsucc, hcast] using H.compMap_succ (m := m) (hcast ▸ hile)
      rw [hG, hH]
      simp only [LinearMap.comp_apply]
      rw [ih (Nat.lt_of_succ_lt hj) hile]
      exact congrArg (H.compMap hile) (e.comm m x)

theorem comm_toObj {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k}
    (e : SurjFlagEquiv G H) (i : Fin (k + 1)) (x : G.obj (Fin.last k)) :
    e.equiv i (G.toObj i x) = H.toObj i (e.equiv (Fin.last k) x) :=
  e.comm_compMap (Fin.le_last i) x

/-- Two flag isomorphisms agreeing on the top module $G_k$ are equal. -/
theorem ext_last {G : SurjFlag.{u, v} R k} {H : SurjFlag.{u, w} R k}
    {e₁ e₂ : SurjFlagEquiv G H} (h : e₁.equiv (Fin.last k) = e₂.equiv (Fin.last k)) :
    e₁ = e₂ := by
  ext i y
  obtain ⟨x, rfl⟩ := G.toObj_surjective i y
  rw [e₁.comm_toObj, e₂.comm_toObj, h]

end SurjFlagEquiv

/-- The automorphism group $\mathrm{Aut}(\mathbf{G})$ of a $k$-surjective flag, with group
multiplication given by composition `(σ * τ).equiv i = (τ.equiv i).trans (σ.equiv i)`. -/
abbrev SurjFlagAut {R : Type u} [CommRing R] {k : ℕ} (G : SurjFlag.{u, v} R k) :=
  SurjFlagEquiv G G

namespace SurjFlagAut

variable {R : Type u} [CommRing R] {k : ℕ} {G : SurjFlag.{u, v} R k}

instance instGroup : Group (SurjFlagAut G) where
  mul σ τ := τ.trans σ
  one := SurjFlagEquiv.refl G
  inv σ := σ.symm
  mul_assoc _ _ _ := by ext i x; rfl
  one_mul _ := by ext i x; rfl
  mul_one _ := by ext i x; rfl
  inv_mul_cancel σ := by
    ext i x
    change (σ.equiv i).symm (σ.equiv i x) = x
    exact (σ.equiv i).symm_apply_apply x

@[simp] theorem one_equiv (i : Fin (k + 1)) :
    ((1 : SurjFlagAut G).equiv i) = LinearEquiv.refl R (G.obj i) := by rfl

@[simp] theorem mul_equiv (σ τ : SurjFlagAut G) (i : Fin (k + 1)) :
    (σ * τ).equiv i = (τ.equiv i).trans (σ.equiv i) := by rfl

@[simp] theorem inv_equiv (σ : SurjFlagAut G) (i : Fin (k + 1)) :
    σ⁻¹.equiv i = (σ.equiv i).symm := by rfl

/-- Restriction of a flag automorphism to the top module $G_k$ is an injective group homomorphism
into $\mathrm{Aut}_R(G_k)$. -/
def toLastAut (G : SurjFlag.{u, v} R k) :
    SurjFlagAut G →* (G.obj (Fin.last k) ≃ₗ[R] G.obj (Fin.last k)) where
  toFun σ := σ.equiv (Fin.last k)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toLastAut_injective (G : SurjFlag.{u, v} R k) : Function.Injective (toLastAut G) :=
  fun _ _ h ↦ SurjFlagEquiv.ext_last h

/-- Automorphism groups of isomorphic flags are isomorphic as groups. -/
def congr {H : SurjFlag.{u, w} R k} (e : SurjFlagEquiv G H) :
    SurjFlagAut G ≃* SurjFlagAut H where
  toFun σ := (e.symm.trans σ).trans e
  invFun τ := (e.trans τ).trans e.symm
  left_inv σ := by ext i x; simp
  right_inv τ := by ext i x; simp
  map_mul' σ₁ σ₂ := by ext i x; simp

theorem finite_of_finite_last (G : SurjFlag.{u, v} R k) [Finite (G.obj (Fin.last k))] :
    Finite (SurjFlagAut G) := by
  have : Finite (G.obj (Fin.last k) ≃ₗ[R] G.obj (Fin.last k)) :=
    Finite.of_injective (fun e ↦ (e : G.obj (Fin.last k) → G.obj (Fin.last k)))
      DFunLike.coe_injective
  exact Finite.of_injective (toLastAut G) (toLastAut_injective G)

end SurjFlagAut

/-! ### 2. Injective Flags and the Dictionary of Flags -/

/-- A $k$-injective flag in $R^n$: a descending chain of $R$-submodules
$F_k \le F_{k-1} \le \dots \le F_1 \le F_0 = R^n$. -/
@[ext]
structure InjFlag (R : Type u) [CommRing R] (n k : ℕ) where
  /-- The submodules $F_0, F_1, \dots, F_k \le R^n$. -/
  sub : Fin (k + 1) → Submodule R (Fin n → R)
  /-- Normalization $F_0 = R^n$. -/
  sub_zero : sub 0 = ⊤
  /-- Inclusion $F_{i+1} \le F_i$ for each $0 \le i < k$. -/
  step_le : ∀ i : Fin k, sub i.succ ≤ sub i.castSucc

namespace InjFlag

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- Monotonicity of an injective flag: $i \le j \implies F_j \le F_i$. -/
theorem antitone_sub (F : InjFlag R n k) : Antitone F.sub := by
  intro i j hij
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    exact le_rfl
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      subst hi
      exact le_rfl
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      exact (F.step_le ⟨j, Nat.lt_of_succ_lt_succ hj⟩).trans (ih (Nat.lt_of_succ_lt hj) hile)

end InjFlag

/-- The $k$-surjective quotient flag $R^n / \mathcal{F}$ associated to a $k$-injective flag
$\mathcal{F} \in \mathcal{F}l_k(R^n)$. -/
@[expose] def quotFlag {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k) :
    SurjFlag.{u, u} R k where
  obj i := (Fin n → R) ⧸ F.sub i
  addCommGroup _ := inferInstance
  module _ := inferInstance
  finite _ := inferInstance
  subsingleton_zero := by
    rw [F.sub_zero]
    exact ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective ⊤ y
      exact (Submodule.Quotient.eq ⊤).mpr trivial⟩
  map i := Submodule.factor (F.step_le i)
  surjective i := Submodule.factor_surjective (F.step_le i)

@[simp] theorem quotFlag_obj {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k)
    (i : Fin (k + 1)) : (quotFlag F).obj i = ((Fin n → R) ⧸ F.sub i) := rfl

@[simp] theorem quotFlag_map {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k)
    (i : Fin k) : (quotFlag F).map i = Submodule.factor (F.step_le i) := rfl

theorem quotFlag_compMap {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    (quotFlag F).compMap hij = Submodule.factor (F.antitone_sub hij) := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hij)
    subst hi0
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [SurjFlag.compMap_refl]
    rfl
  | succ j ih =>
    by_cases hEq : i.1 = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext hEq
      subst hi
      apply LinearMap.ext; intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [SurjFlag.compMap_refl]
      rfl
    · have hile : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.le_of_lt_succ (lt_of_le_of_ne hij hEq)
      let m : Fin k := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hsucc : (⟨j + 1, hj⟩ : Fin (k + 1)) = m.succ := rfl
      have hcast : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (k + 1)) = m.castSucc := rfl
      have h1 : (quotFlag F).compMap hij = ((quotFlag F).compMap hile).comp ((quotFlag F).map m) :=
        by simpa [hsucc, hcast] using (quotFlag F).compMap_succ (m := m) (hcast ▸ hile)
      rw [h1, ih (Nat.lt_of_succ_lt hj) hile, quotFlag_map]
      apply LinearMap.ext; intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl

theorem quotFlag_toObj {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k)
    (i : Fin (k + 1)) :
    (quotFlag F).toObj i = Submodule.factor (F.antitone_sub (Fin.le_last i)) :=
  quotFlag_compMap F (Fin.le_last i)

/-- The set $\mathrm{Surj}(R^n, \mathbf{G})$ of surjections from $R^n$ to a $k$-surjective flag
$\mathbf{G}$, represented by surjective $R$-linear maps $f_k : R^n \twoheadrightarrow G_k$. -/
abbrev SurjFlag.Surj {R : Type u} [CommRing R] {k : ℕ} (n : ℕ) (G : SurjFlag.{u, v} R k) :=
  {f : (Fin n → R) →ₗ[R] G.obj (Fin.last k) // Function.Surjective f}

/-- Left action of $\mathrm{Aut}(\mathbf{G})$ on $\mathrm{Surj}(R^n, \mathbf{G})$ by
post-composition on the top module $G_k$. -/
instance instMulActionSurjFlagAutSurj {R : Type u} [CommRing R] {k n : ℕ}
    (G : SurjFlag.{u, v} R k) : MulAction (SurjFlagAut G) (G.Surj n) where
  smul σ f :=
    ⟨(σ.equiv (Fin.last k)).toLinearMap.comp f.1,
      (σ.equiv (Fin.last k)).surjective.comp f.2⟩
  one_smul _ := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  mul_smul _ _ _ := by apply Subtype.ext; apply LinearMap.ext; intro x; rfl

@[simp] theorem smul_surj_coe {R : Type u} [CommRing R] {k n : ℕ} {G : SurjFlag.{u, v} R k}
    (σ : SurjFlagAut G) (f : G.Surj n) (v : Fin n → R) :
    (σ • f).1 v = σ.equiv (Fin.last k) (f.1 v) := by rfl

/-- The action of $\mathrm{Aut}(\mathbf{G})$ on $\mathrm{Surj}(R^n, \mathbf{G})$ is free. -/
theorem surjFlagAut_smul_free {R : Type u} [CommRing R] {k n : ℕ} {G : SurjFlag.{u, v} R k}
    {σ : SurjFlagAut G} {f : G.Surj n} (h : σ • f = f) : σ = 1 := by
  apply SurjFlagEquiv.ext_last
  ext y
  obtain ⟨v, rfl⟩ := f.2 y
  have hv := congrArg (fun g : G.Surj n ↦ g.1 v) h
  simpa using hv

/-- The $k$-injective kernel flag $\mathit{ker}(f : R^n \twoheadrightarrow \mathbf{G})$ with
$F_i = \ker(f_i)$ where $f_i = \phi_{k \to i} \circ f_k$. -/
@[expose] def kerFlag {R : Type u} [CommRing R] {k n : ℕ} (G : SurjFlag.{u, v} R k)
    (f : G.Surj n) : InjFlag R n k where
  sub i := LinearMap.ker ((G.toObj i).comp f.1)
  sub_zero := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ 0
  step_le i v hv := by
    simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
    rw [← G.map_toObj i, hv, map_zero]

@[simp] theorem kerFlag_sub {R : Type u} [CommRing R] {k n : ℕ} (G : SurjFlag.{u, v} R k)
    (f : G.Surj n) (i : Fin (k + 1)) :
    (kerFlag G f).sub i = LinearMap.ker ((G.toObj i).comp f.1) := rfl

/-- Canonical isomorphism $R^n / \mathit{ker}(f) \simeq \mathbf{G}$ from the dictionary of flags. -/
noncomputable def quotFlagKerFlagEquiv {R : Type u} [CommRing R] {k n : ℕ}
    (G : SurjFlag.{u, v} R k) (f : G.Surj n) :
    SurjFlagEquiv (quotFlag (kerFlag G f)) G where
  equiv i := ((G.toObj i).comp f.1).quotKerEquivOfSurjective ((G.toObj_surjective i).comp f.2)
  comm i x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change G.toObj i.castSucc (f.1 v) = G.map i (G.toObj i.succ (f.1 v))
    exact (G.map_toObj i (f.1 v)).symm

theorem quotFlagKerFlagEquiv_mk {R : Type u} [CommRing R] {k n : ℕ}
    (G : SurjFlag.{u, v} R k) (f : G.Surj n) (i : Fin (k + 1)) (v : Fin n → R) :
    (quotFlagKerFlagEquiv G f).equiv i (Submodule.Quotient.mk v) = G.toObj i (f.1 v) := by
  rfl

/-- The canonical surjection $R^n \twoheadrightarrow R^n / \mathcal{F}$ recovers $\mathcal{F}$ as
its kernel flag. -/
theorem kerFlag_quotFlag {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k) :
    kerFlag (quotFlag F) ⟨(F.sub (Fin.last k)).mkQ, Submodule.mkQ_surjective _⟩ = F := by
  ext i v
  simp only [kerFlag_sub, LinearMap.mem_ker, quotFlag_toObj]
  change (Submodule.Quotient.mk v : (Fin n → R) ⧸ F.sub i) = 0 ↔ v ∈ F.sub i
  exact Submodule.Quotient.mk_eq_zero (F.sub i)

/-- Two surjections $f, g : R^n \twoheadrightarrow \mathbf{G}$ have the same kernel flag iff they
lie in the same $\mathrm{Aut}(\mathbf{G})$-orbit. -/
theorem kerFlag_eq_iff_exists_smul {R : Type u} [CommRing R] {k n : ℕ}
    {G : SurjFlag.{u, v} R k} {f g : G.Surj n} :
    kerFlag G f = kerFlag G g ↔ ∃ σ : SurjFlagAut G, σ • f = g := by
  constructor
  · intro hker
    have hsub : ∀ i, (kerFlag G f).sub i = (kerFlag G g).sub i := fun i ↦
      congrArg (fun F : InjFlag R n k ↦ F.sub i) hker
    let eqv : SurjFlagEquiv (quotFlag (kerFlag G f)) (quotFlag (kerFlag G g)) :=
      { equiv := fun i ↦ Submodule.quotEquivOfEq _ _ (hsub i)
        comm := fun i x ↦ by
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    let σ : SurjFlagAut G :=
      ((quotFlagKerFlagEquiv G f).symm.trans eqv).trans (quotFlagKerFlagEquiv G g)
    refine ⟨σ, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
    have h1 : (quotFlagKerFlagEquiv G f).equiv (Fin.last k)
        (Submodule.Quotient.mk v) = f.1 v := by
      rw [quotFlagKerFlagEquiv_mk, SurjFlag.toObj_last, LinearMap.id_apply]
    have h2 : (quotFlagKerFlagEquiv G g).equiv (Fin.last k)
        (Submodule.Quotient.mk v) = g.1 v := by
      rw [quotFlagKerFlagEquiv_mk, SurjFlag.toObj_last, LinearMap.id_apply]
    have hinv : ((quotFlagKerFlagEquiv G f).equiv (Fin.last k)).symm (f.1 v) =
        Submodule.Quotient.mk v :=
      ((quotFlagKerFlagEquiv G f).equiv (Fin.last k)).symm_apply_eq.mpr h1.symm
    rw [smul_surj_coe]
    change (quotFlagKerFlagEquiv G g).equiv (Fin.last k)
      (eqv.equiv (Fin.last k)
        (((quotFlagKerFlagEquiv G f).equiv (Fin.last k)).symm (f.1 v))) = g.1 v
    rw [hinv]
    exact h2
  · rintro ⟨σ, rfl⟩
    ext i v
    simp only [kerFlag_sub, LinearMap.mem_ker, LinearMap.comp_apply, smul_surj_coe]
    rw [← σ.comm_toObj i (f.1 v)]
    exact (map_eq_zero_iff (σ.equiv i) (σ.equiv i).injective).symm

/-! ### 3. Isomorphism Classes `FlagClass R k` ($\mathbf{Fl}_k(R)$) -/

/-- Setoid of flag isomorphism on pairs `(n, F)` with `F : InjFlag R n k`. -/
@[expose] def injFlagSetoid (R : Type u) [CommRing R] (k : ℕ) :
    Setoid (Σ n : ℕ, InjFlag R n k) where
  r a b := Nonempty (SurjFlagEquiv (quotFlag a.2) (quotFlag b.2))
  iseqv :=
    { refl := fun a ↦ ⟨SurjFlagEquiv.refl (quotFlag a.2)⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The set $\mathbf{Fl}_k(R)$ of isomorphism classes of $k$-surjective flags of finitely generated
$R$-modules, living in the same universe as `R`. -/
@[expose] def FlagClass (R : Type u) [CommRing R] (k : ℕ) : Type u :=
  Quotient (injFlagSetoid R k)

/-- Discrete measurable space on $\mathbf{Fl}_k(R)$. -/
instance instMeasurableSpaceFlagClass (R : Type u) [CommRing R] (k : ℕ) :
    MeasurableSpace (FlagClass R k) := ⊤

/-- Discrete measurable singleton class on $\mathbf{Fl}_k(R)$. -/
instance instMeasurableSingletonClassFlagClass (R : Type u) [CommRing R] (k : ℕ) :
    MeasurableSingletonClass (FlagClass R k) := ⟨fun _ ↦ trivial⟩

/-- Every $k$-surjective flag of finitely generated $R$-modules admits a presentation by a
$k$-injective flag in $R^n$ for some $n \in \mathbb{N}$. -/
theorem exists_injFlag_presentation {R : Type u} [CommRing R] {k : ℕ} (G : SurjFlag.{u, v} R k) :
    ∃ (n : ℕ) (F : InjFlag R n k), Nonempty (SurjFlagEquiv (quotFlag F) G) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := G.obj (Fin.last k))
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : (Fin s.card → R) →ₗ[R] G.obj (Fin.last k) :=
    { toFun := fun c ↦ ∑ i : Fin s.card, c i • (e i : G.obj (Fin.last k))
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    intro y hy
    refine ⟨Pi.single (e.symm ⟨y, hy⟩) 1, ?_⟩
    simp [f, Pi.single_apply]
  exact ⟨s.card, kerFlag G ⟨f, hsurj⟩, ⟨quotFlagKerFlagEquiv G ⟨f, hsurj⟩⟩⟩

/-- Map a $k$-surjective flag (in any universe) to its isomorphism class in `FlagClass R k`. -/
noncomputable def toFlagClass {R : Type u} [CommRing R] {k : ℕ} (G : SurjFlag.{u, v} R k) :
    FlagClass R k :=
  let p := exists_injFlag_presentation G
  Quotient.mk (injFlagSetoid R k) ⟨p.choose, p.choose_spec.choose⟩

/-- Pick a concrete representative `SurjFlag.{u, u} R k` for any isomorphism class in
`FlagClass R k`. -/
noncomputable def FlagClass.rep {R : Type u} [CommRing R] {k : ℕ} (x : FlagClass R k) :
    SurjFlag.{u, u} R k :=
  quotFlag (Quotient.out x).2

theorem toFlagClass_quotFlag {R : Type u} [CommRing R] {n k : ℕ} (F : InjFlag R n k) :
    toFlagClass (quotFlag F) = Quotient.mk (injFlagSetoid R k) ⟨n, F⟩ := by
  unfold toFlagClass
  apply Quotient.sound
  exact (exists_injFlag_presentation (quotFlag F)).choose_spec.choose_spec

theorem toFlagClass_rep {R : Type u} [CommRing R] {k : ℕ} (x : FlagClass R k) :
    toFlagClass x.rep = x := by
  rw [FlagClass.rep, toFlagClass_quotFlag]
  exact Quotient.out_eq x

/-- Two $k$-surjective flags define the same element of `FlagClass R k` iff they are isomorphic. -/
theorem toFlagClass_eq_iff {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (H : SurjFlag.{u, w} R k) :
    toFlagClass G = toFlagClass H ↔ Nonempty (SurjFlagEquiv G H) := by
  change Quotient.mk (injFlagSetoid R k) _ = Quotient.mk (injFlagSetoid R k) _ ↔ _
  rw [Quotient.eq]
  obtain ⟨eG⟩ := (exists_injFlag_presentation G).choose_spec.choose_spec
  obtain ⟨eH⟩ := (exists_injFlag_presentation H).choose_spec.choose_spec
  exact ⟨fun ⟨e⟩ ↦ ⟨(eG.symm.trans e).trans eH⟩, fun ⟨e⟩ ↦ ⟨(eG.trans e).trans eH.symm⟩⟩

theorem nonempty_surjFlagEquiv_rep {R : Type u} [CommRing R] {k : ℕ} (G : SurjFlag.{u, v} R k) :
    Nonempty (SurjFlagEquiv (toFlagClass G).rep G) :=
  (toFlagClass_eq_iff (toFlagClass G).rep G).mp (toFlagClass_rep (toFlagClass G))

/-- Predicate that a flag class $\mathbf{G} \in \mathbf{Fl}_k(R)$ has finite top module
$|G_k| < \infty$. -/
def FlagClass.IsFinite {R : Type u} [CommRing R] {k : ℕ} (x : FlagClass R k) : Prop :=
  Finite (x.rep.obj (Fin.last k))

theorem FlagClass.isFinite_toFlagClass_iff {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) :
    (toFlagClass G).IsFinite ↔ Finite (G.obj (Fin.last k)) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  exact ⟨fun h ↦ @Finite.of_equiv _ _ h (e.equiv (Fin.last k)).toEquiv,
    fun h ↦ @Finite.of_equiv _ _ h (e.equiv (Fin.last k)).symm.toEquiv⟩

/-- Cardinality $|G_i|$ of the $i$-th module of a flag class $\mathbf{G} \in \mathbf{Fl}_k(R)$. -/
noncomputable def FlagClass.objCard {R : Type u} [CommRing R] {k : ℕ}
    (x : FlagClass R k) (i : Fin (k + 1)) : ℕ :=
  Nat.card (x.rep.obj i)

theorem FlagClass.objCard_toFlagClass {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) (i : Fin (k + 1)) :
    (toFlagClass G).objCard i = Nat.card (G.obj i) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  exact Nat.card_congr (e.equiv i).toEquiv

@[simp] theorem FlagClass.objCard_zero {R : Type u} [CommRing R] {k : ℕ} (x : FlagClass R k) :
    x.objCard 0 = 1 :=
  Nat.card_unique

/-- Automorphism group order $|\mathrm{Aut}(\mathbf{G})|$ of a flag class. -/
noncomputable def FlagClass.autCard {R : Type u} [CommRing R] {k : ℕ} (x : FlagClass R k) : ℕ :=
  Nat.card (SurjFlagAut x.rep)

theorem FlagClass.autCard_toFlagClass {R : Type u} [CommRing R] {k : ℕ}
    (G : SurjFlag.{u, v} R k) :
    (toFlagClass G).autCard = Nat.card (SurjFlagAut G) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  exact Nat.card_congr (SurjFlagAut.congr e).toEquiv

theorem FlagClass.autCard_pos_of_isFinite {R : Type u} [CommRing R] {k : ℕ}
    {x : FlagClass R k} (hfin : x.IsFinite) : 0 < x.autCard := by
  have : Finite (x.rep.obj (Fin.last k)) := hfin
  have : Finite (SurjFlagAut x.rep) := SurjFlagAut.finite_of_finite_last x.rep
  exact Nat.card_pos

/-! ### 4. $p$-Adic Rank, Step Exponents, and Matrix-Chain Cokernel Flags -/

section PadicDefinitions

variable (p : ℕ) [Fact p.Prime]

/-- The quotient $G / pG$ of a $\mathbb{Z}_p$-module $G$, endowed with its canonical
$\mathbb{F}_p$-vector-space structure. -/
@[expose] def ModPQuot (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] : Type v :=
  G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))

noncomputable instance instAddCommGroupModPQuot (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    AddCommGroup (ModPQuot p G) :=
  inferInstanceAs (AddCommGroup (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))))

noncomputable instance instModulePadicIntModPQuot (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    Module ℤ_[p] (ModPQuot p G) :=
  inferInstanceAs (Module ℤ_[p] (G ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))))

/-- Canonical $\mathbb{Z}_p$-linear quotient map $G \twoheadrightarrow G / pG$. -/
noncomputable def modPQuotMk (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    G →ₗ[ℤ_[p]] ModPQuot p G :=
  Submodule.mkQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G))

theorem modPQuotMk_surjective (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    Function.Surjective (modPQuotMk p G) :=
  Submodule.mkQ_surjective _

theorem p_nsmul_modPQuot (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] (x : ModPQuot p G) :
    p • x = 0 := by
  obtain ⟨g, rfl⟩ := modPQuotMk_surjective p G x
  have hmem : (p : ℤ_[p]) • g ∈ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G) :=
    Submodule.smul_mem_pointwise_smul g (p : ℤ_[p]) ⊤ trivial
  rw [show p • modPQuotMk p G g = modPQuotMk p G ((p : ℤ_[p]) • g) by
    rw [← map_nsmul, Nat.cast_smul_eq_nsmul]]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

/-- Canonical $\mathbb{F}_p$-vector space structure on $G / pG$ for any $\mathbb{Z}_p$-module
$G$. -/
noncomputable instance instModuleZModModPQuot (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    Module (ZMod p) (ModPQuot p G) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  { smul := fun c x ↦ c.val • x
    one_smul := fun x ↦ by
      change (1 : ZMod p).val • x = x
      rw [ZMod.val_one, one_nsmul]
    mul_smul := fun a b x ↦ by
      change (a * b).val • x = a.val • (b.val • x)
      rw [ZMod.val_mul]
      have hdiv := Nat.div_add_mod (a.val * b.val) p
      have hzero : (p * (a.val * b.val / p)) • x = 0 := by
        rw [mul_comm, mul_nsmul, p_nsmul_modPQuot p G]
      calc ((a.val * b.val) % p) • x
          = (p * (a.val * b.val / p)) • x + ((a.val * b.val) % p) • x := by rw [hzero, zero_add]
        _ = (p * (a.val * b.val / p) + (a.val * b.val) % p) • x := (add_nsmul _ _ _).symm
        _ = (a.val * b.val) • x := by rw [hdiv]
        _ = a.val • (b.val • x) := mul_nsmul' x a.val b.val
    smul_zero := fun a ↦ smul_zero a.val
    smul_add := fun a x y ↦ smul_add a.val x y
    add_smul := fun a b x ↦ by
      change (a + b).val • x = a.val • x + b.val • x
      rw [ZMod.val_add]
      have hdiv := Nat.div_add_mod (a.val + b.val) p
      have hzero : (p * ((a.val + b.val) / p)) • x = 0 := by
        rw [mul_comm, mul_nsmul, p_nsmul_modPQuot p G]
      calc ((a.val + b.val) % p) • x
          = (p * ((a.val + b.val) / p)) • x + ((a.val + b.val) % p) • x := by rw [hzero, zero_add]
        _ = (p * ((a.val + b.val) / p) + (a.val + b.val) % p) • x := (add_nsmul _ _ _).symm
        _ = (a.val + b.val) • x := by rw [hdiv]
        _ = a.val • x + b.val • x := add_nsmul x a.val b.val
    zero_smul := fun x ↦ by
      change (0 : ZMod p).val • x = 0
      rw [ZMod.val_zero, zero_nsmul] }

theorem zmod_smul_modPQuot_eq (G : Type v) [AddCommGroup G] [Module ℤ_[p] G]
    (c : ZMod p) (x : ModPQuot p G) : c • x = c.val • x := by rfl

/-- The $\mathbb{F}_p$-rank $r(G) := \dim_{\mathbb{F}_p}(G / pG)$ of a $\mathbb{Z}_p$-module. -/
noncomputable def padicRank (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] : ℕ :=
  Module.finrank (ZMod p) (ModPQuot p G)

theorem padicRank_def (G : Type v) [AddCommGroup G] [Module ℤ_[p] G] :
    padicRank p G = Module.finrank (ZMod p) (ModPQuot p G) := by rfl

/-- The $\mathbb{F}_p$-rank $r(G)$ is invariant under $\mathbb{Z}_p$-linear isomorphisms. -/
theorem padicRank_congr {G : Type v} {H : Type w} [AddCommGroup G] [Module ℤ_[p] G]
    [AddCommGroup H] [Module ℤ_[p] H] (e : G ≃ₗ[ℤ_[p]] H) :
    padicRank p G = padicRank p H := by
  have h1 : (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G) ≤
      Submodule.comap e.toLinearMap ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] H)) := by
    rintro x ⟨g, -, rfl⟩
    change e ((p : ℤ_[p]) • g) ∈ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] H)
    rw [map_smul]
    exact Submodule.smul_mem_pointwise_smul (e g) (p : ℤ_[p]) (⊤ : Submodule ℤ_[p] H) trivial
  have h2 : (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] H) ≤
      Submodule.comap e.symm.toLinearMap ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)) := by
    rintro y ⟨h, -, rfl⟩
    change e.symm ((p : ℤ_[p]) • h) ∈ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] G)
    rw [map_smul]
    exact Submodule.smul_mem_pointwise_smul (e.symm h) (p : ℤ_[p]) (⊤ : Submodule ℤ_[p] G) trivial
  let fwd : ModPQuot p G →ₗ[ℤ_[p]] ModPQuot p H := Submodule.mapQ _ _ e.toLinearMap h1
  let bwd : ModPQuot p H →ₗ[ℤ_[p]] ModPQuot p G := Submodule.mapQ _ _ e.symm.toLinearMap h2
  let eqvK : ModPQuot p G ≃ₗ[ZMod p] ModPQuot p H :=
    { toFun := fwd
      invFun := bwd
      map_add' := fwd.map_add
      map_smul' := fun c x ↦ by
        rw [zmod_smul_modPQuot_eq, zmod_smul_modPQuot_eq, RingHom.id_apply, map_nsmul]
      left_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := modPQuotMk_surjective p G x
        change Submodule.Quotient.mk (e.symm (e g)) = Submodule.Quotient.mk g
        rw [e.symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨h, rfl⟩ := modPQuotMk_surjective p H y
        change Submodule.Quotient.mk (e (e.symm h)) = Submodule.Quotient.mk h
        rw [e.apply_symm_apply] }
  exact eqvK.finrank_eq

/-- The rank $r(G_k)$ of a flag class $\mathbf{G} \in \mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def FlagClass.rank {k : ℕ} (x : FlagClass ℤ_[p] k) : ℕ :=
  padicRank p (x.rep.obj (Fin.last k))

theorem FlagClass.rank_toFlagClass {k : ℕ} (G : SurjFlag.{0, v} ℤ_[p] k) :
    (toFlagClass G).rank p = padicRank p (G.obj (Fin.last k)) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  exact padicRank_congr p (e.equiv (Fin.last k))

/-- The step exponent $n_j(\mathbf{G}) \in \mathbb{N}$ defined by
$p^{n_j(\mathbf{G})} = |G_j| / |G_{j-1}|$ for a finite flag $\mathbf{G} \in
\mathbf{Fl}_k(\mathbb{Z}_p)$. -/
noncomputable def FlagClass.stepExp {k : ℕ} (x : FlagClass ℤ_[p] k) (j : Fin k) : ℕ :=
  (x.objCard j.succ / x.objCard j.castSucc).factorization p

theorem FlagClass.stepExp_def {k : ℕ} (x : FlagClass ℤ_[p] k) (j : Fin k) :
    x.stepExp p j = (x.objCard j.succ / x.objCard j.castSucc).factorization p := by rfl

end PadicDefinitions

/-- Extend $u_1, \dots, u_k \in \mathbb{N}$ by setting $u_0 := 0$. -/
@[expose] def uExt {k : ℕ} (u : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cases 0 u

@[simp] theorem uExt_zero {k : ℕ} (u : Fin k → ℕ) : uExt u 0 = 0 := rfl

@[simp] theorem uExt_succ {k : ℕ} (u : Fin k → ℕ) (i : Fin k) : uExt u i.succ = u i := rfl

/-- A chain of matrices $M_1, \dots, M_k$ over $R$ with dimensions $d(i) \times d(i+1)$. -/
abbrev MatrixChain (R : Type u) {k : ℕ} (d : Fin (k + 1) → ℕ) :=
  ∀ i : Fin k, Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) R

private def chainProdLinAux {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (Fin (d ⟨m, Nat.lt_succ_of_le hm⟩) → R) →ₗ[R] (Fin (d 0) → R)
  | 0, _ => LinearMap.id
  | m + 1, hm =>
      (chainProdLinAux M m (Nat.le_of_succ_le hm)).comp (M ⟨m, hm⟩).mulVecLin

/-- The partial linear map product $M_1 \cdots M_i : R^{d(i)} \to R^{d(0)}$ for
$i \in \mathrm{Fin}(k + 1)$. -/
def chainProdLin {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) (i : Fin (k + 1)) :
    (Fin (d i) → R) →ₗ[R] (Fin (d 0) → R) :=
  chainProdLinAux M i.1 (Nat.le_of_lt_succ i.2)

@[simp] theorem chainProdLin_zero {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) : chainProdLin M 0 = LinearMap.id := by rfl

@[simp] theorem chainProdLin_succ {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) (i : Fin k) :
    chainProdLin M i.succ = (chainProdLin M i.castSucc).comp (M i).mulVecLin := by rfl

/-- The $k$-injective image flag $\mathit{im}(M_1, \dots, M_k)$ in $R^{d(0)}$ with
$F_i = \mathrm{im}(M_1 \cdots M_i)$. -/
@[expose] def imFlag {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) : InjFlag R (d 0) k where
  sub i := LinearMap.range (chainProdLin M i)
  sub_zero := by simp
  step_le i := by
    rw [chainProdLin_succ]
    exact LinearMap.range_comp_le_range _ _

@[simp] theorem imFlag_sub {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) (i : Fin (k + 1)) :
    (imFlag M).sub i = LinearMap.range (chainProdLin M i) := rfl

/-- The $k$-surjective cokernel flag $\mathbf{cok}(M_1, \dots, M_k) = R^{d(0)} / \mathit{im}(M_1,
\dots, M_k)$. -/
@[expose] def cokerFlag {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) : SurjFlag.{u, u} R k :=
  quotFlag (imFlag M)

theorem cokerFlag_eq_quotFlag_imFlag {R : Type u} [CommRing R] {k : ℕ} {d : Fin (k + 1) → ℕ}
    (M : MatrixChain R d) : cokerFlag M = quotFlag (imFlag M) := rfl

end Papers.arxiv_2403_09909
