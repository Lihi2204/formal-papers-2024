/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2405_07254.MatrixSlice

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Quiver Representations, $U$-Actions, Invariants, and Section Subspaces

This module formalizes the quiver representation spaces, unipotent group actions, polynomial and
rational $U$-invariants, and section subspaces following A. N. Panov, *Equidimensional quiver
representations and their $U$-invariants* (`arXiv:2405.07254`, Sections 1–2):

1. **Quivers and Equidimensional Representations (`Quiver`, `RepSpace`)**:
   directed graphs $Q = (V, A, s, t)$ allowing multiple arrows and loops, equidimensional
   representation spaces $\mathcal{H} = \bigoplus_{\alpha \in A} \mathrm{Mat}(n, K)$, and the left
   actions of $\mathrm{GL}_Q = \prod_{v \in V} \mathrm{GL}(n, K)$ and
   $U_Q = \prod_{v \in V} \mathrm{UT}(n, K)$ via
   $(g \cdot h)_\alpha = g_{t(\alpha)} X_\alpha g_{s(\alpha)}^{-1}$.
2. **Polynomial and Rational $U$-Invariants (`polyInvariants`, `ratInvariants`)**:
   contravariant actions $(\rho_g f)(h) = f(g^{-1} \cdot h)$ on $K[\mathcal{H}]$ and
   $K(\mathcal{H})$, invariant subalgebra $K[\mathcal{H}]^{U_Q}$, invariant intermediate field
   $K(\mathcal{H})^{U_Q}$, and $U_Q$-invariance of lower-left corner minors $D_k(X_\alpha)$.
3. **Section Subspace and Restriction (`sectionSubmodule`, `sectionSpace`, `restrictPoly`)**:
   given an incident arrow assignment $\psi : V \to A$, the section subspace
   $\mathcal{S} = \bigoplus_{\alpha \in A} \mathcal{S}_\alpha$ and the polynomial restriction map
   $\pi : K[\mathcal{H}] \to_K K[\mathcal{S}]$.

## Main declarations

- **Quivers, actions, and invariants**:
  `Quiver`, `RepSpace`, `GLQuiver`, `UTQuiver`, `utQuiverToGL`, `glQuiverAct`, `utQuiverAct`,
  `QuiverPoly`, `QuiverRatFunc`, `varMatrix`, `evalRep`, `polyAct`, `polyInvariants`, `ratAct`,
  `ratInvariants`, `minorDQuiver`, `minorDQuiver_mem_polyInvariants`.
- **Section subspace and coordinate restriction**:
  `sectionSubmodule`, `sectionSpace`, `inSectionCoord`, `SectionCoord`, `SectionPoly`,
  `SectionRatFunc`, `secVarMatrix`, `restrictPoly`, `restrictPoly_varMatrix`,
  `restrictPoly_minorDQuiver`, `evalSec`, `evalSec_restrictPoly`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.07254`):
- Section 1, lines 88–106 & 118–133 (quiver $Q = (V, A)$, equidimensional representation space
  $\mathcal{H}$, $\mathrm{GL}_Q$ and $U_Q$ actions on $\mathcal{H}$, $K[\mathcal{H}]$, and
  $K(\mathcal{H})$, invariant algebra and field, and $U$-invariance of $D_k(X_\alpha)$):
  `Quiver`, `RepSpace`, `GLQuiver`, `UTQuiver`, `glQuiverAct`, `polyAct`, `ratAct`,
  `polyInvariants`, `ratInvariants`, `minorDQuiver`, `minorDQuiver_mem_polyInvariants`.
- Section 2, equations `(\ref{Sec-diff})` and `(\ref{Sec-loop})`, lines 149–172 (incident arrow
  selection $\psi : V \to A$ and section subspace $\mathcal{S} = \bigoplus_{\alpha \in A}
  \mathcal{S}_\alpha$ and restriction map $\pi$):
  `sectionSubmodule`, `sectionSpace`, `inSectionCoord`, `SectionCoord`, `SectionPoly`,
  `SectionRatFunc`, `restrictPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07254

/-! ### 1. Quivers, Representation Spaces, and Group Actions -/

section QuiverDefs

/-- A directed graph (quiver) $Q = (V, A, s, t)$ with vertex type `V`, arrow type `A`, source map
`s`, and target map `t`. Multiple arrows and loops are permitted. -/
@[ext]
structure Quiver where
  /-- The vertex set of the quiver. -/
  V : Type*
  /-- The arrow set of the quiver. -/
  A : Type*
  /-- The source vertex of each arrow. -/
  s : A → V
  /-- The target vertex of each arrow. -/
  t : A → V

/-- The equidimensional representation space $\mathcal{H} = \bigoplus_{\alpha \in A}
\mathrm{Mat}(n, K)$ of a quiver `Q` with common vertex dimension `n` over `K`. -/
abbrev RepSpace (Q : Quiver) (K : Type*) (n : ℕ) : Type _ :=
  Q.A → Matrix (Fin n) (Fin n) K

/-- The vertex general linear product group $\mathrm{GL}_Q = \prod_{v \in V} \mathrm{GL}(n, K)$.
-/
abbrev GLQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  Q.V → GL (Fin n) K

/-- The vertex upper-unitriangular product group
$U_Q = \prod_{v \in V} \mathrm{UT}(n, K)$. -/
abbrev UTQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  Q.V → TauCeti.upperUnitriangularGroup (Fin n) K

/-- Canonical group embedding of `UTQuiver Q K n` into `GLQuiver Q K n`. -/
def utQuiverToGL {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    UTQuiver Q K n →* GLQuiver Q K n where
  toFun u v := (u v : GL (Fin n) K)
  map_one' := by
    ext v
    simp
  map_mul' u₁ u₂ := by
    ext v
    simp

/-- Definitional expansion of `EquidimensionalQuiver.utQuiverToGL`. -/
theorem utQuiverToGL_def {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (u : UTQuiver Q K n)
    (v : Q.V) :
    utQuiverToGL u v = (u v : GL (Fin n) K) :=
  rfl

@[simp, grind =]
theorem utQuiverToGL_apply {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (u : UTQuiver Q K n)
    (v : Q.V) :
    utQuiverToGL u v = (u v : GL (Fin n) K) :=
  rfl

/-- Left action of `GLQuiver Q K n` on `RepSpace Q K n` given by
$(g \cdot h)_\alpha = g_{t(\alpha)} h_\alpha g_{s(\alpha)}^{-1}$. -/
def glQuiverAct {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n)
    (h : RepSpace Q K n) : RepSpace Q K n :=
  fun α ↦ (g (Q.t α) : Matrix (Fin n) (Fin n) K) * h α *
    (((g (Q.s α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- Definitional expansion of `EquidimensionalQuiver.glQuiverAct`. -/
theorem glQuiverAct_def {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n)
    (h : RepSpace Q K n) :
    glQuiverAct g h = fun α ↦ (g (Q.t α) : Matrix (Fin n) (Fin n) K) * h α *
      (((g (Q.s α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  rfl

@[simp, grind =]
theorem glQuiverAct_apply {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n)
    (h : RepSpace Q K n) (α : Q.A) :
    glQuiverAct g h α = (g (Q.t α) : Matrix (Fin n) (Fin n) K) * h α *
      (((g (Q.s α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  rfl

/-- Identity element of `GLQuiver Q K n` acts trivially on `RepSpace Q K n`. -/
theorem glQuiverAct_one {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n) :
    glQuiverAct (1 : GLQuiver Q K n) h = h := by
  ext α
  simp

/-- Multiplicativity of the `GLQuiver Q K n` action on `RepSpace Q K n`. -/
theorem glQuiverAct_mul {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (g₁ g₂ : GLQuiver Q K n) (h : RepSpace Q K n) :
    glQuiverAct (g₁ * g₂) h = glQuiverAct g₁ (glQuiverAct g₂ h) := by
  ext α
  simp only [glQuiverAct_apply, Pi.mul_apply, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Left `MulAction` of `GLQuiver Q K n` on `RepSpace Q K n`. -/
instance instMulActionGLQuiverRepSpace {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    MulAction (GLQuiver Q K n) (RepSpace Q K n) where
  smul := glQuiverAct
  one_smul := glQuiverAct_one
  mul_smul := glQuiverAct_mul

/-- Left action of `UTQuiver Q K n` on `RepSpace Q K n` induced by `utQuiverToGL`. -/
def utQuiverAct {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (u : UTQuiver Q K n)
    (h : RepSpace Q K n) : RepSpace Q K n :=
  glQuiverAct (utQuiverToGL u) h

/-- Definitional expansion of `EquidimensionalQuiver.utQuiverAct`. -/
theorem utQuiverAct_def {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (u : UTQuiver Q K n)
    (h : RepSpace Q K n) :
    utQuiverAct u h = glQuiverAct (utQuiverToGL u) h :=
  rfl

@[simp, grind =]
theorem utQuiverAct_apply {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (u : UTQuiver Q K n)
    (h : RepSpace Q K n) (α : Q.A) :
    utQuiverAct u h α = ((u (Q.t α) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * h α *
      ((((u (Q.s α))⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
  simp [utQuiverAct_def, glQuiverAct_apply]

/-- Identity element of `UTQuiver Q K n` acts trivially on `RepSpace Q K n`. -/
theorem utQuiverAct_one {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n) :
    utQuiverAct (1 : UTQuiver Q K n) h = h := by
  rw [utQuiverAct_def, map_one, glQuiverAct_one]

/-- Multiplicativity of the `UTQuiver Q K n` action on `RepSpace Q K n`. -/
theorem utQuiverAct_mul {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (u₁ u₂ : UTQuiver Q K n) (h : RepSpace Q K n) :
    utQuiverAct (u₁ * u₂) h = utQuiverAct u₁ (utQuiverAct u₂ h) := by
  rw [utQuiverAct_def, map_mul, glQuiverAct_mul, ← utQuiverAct_def, ← utQuiverAct_def]

/-- Left `MulAction` of `UTQuiver Q K n` on `RepSpace Q K n`. -/
instance instMulActionUTQuiverRepSpace {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    MulAction (UTQuiver Q K n) (RepSpace Q K n) where
  smul := utQuiverAct
  one_smul := utQuiverAct_one
  mul_smul := utQuiverAct_mul

end QuiverDefs

/-! ### 2. Polynomial and Rational Function Rings and $U$-Invariants -/

section PolynomialAndRationalInvariants

/-- The coordinate ring $K[\mathcal{H}] = K[x_{\alpha, i, j}]$ of regular functions on
`RepSpace Q K n`. -/
abbrev QuiverPoly (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  MvPolynomial (Q.A × Fin n × Fin n) K

/-- The field of rational functions $K(\mathcal{H})$ on `RepSpace Q K n`. -/
abbrev QuiverRatFunc (Q : Quiver) (K : Type*) [Field K] (n : ℕ) : Type _ :=
  FractionRing (QuiverPoly Q K n)

/-- The `n × n` matrix of coordinate variables `(i, j) ↦ X (α, i, j)` for arrow `α : Q.A`. -/
noncomputable def varMatrix (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A) :
    Matrix (Fin n) (Fin n) (QuiverPoly Q K n) :=
  fun i j ↦ MvPolynomial.X (α, i, j)

/-- Definitional expansion of `EquidimensionalQuiver.varMatrix`. -/
theorem varMatrix_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A) :
    varMatrix Q K n α = fun i j ↦ MvPolynomial.X (α, i, j) :=
  rfl

@[simp, grind =]
theorem varMatrix_apply (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A)
    (i j : Fin n) :
    varMatrix Q K n α i j = MvPolynomial.X (α, i, j) :=
  rfl

/-- Evaluation of polynomial functions `f : QuiverPoly Q K n` at a representation
`h : RepSpace Q K n`. -/
noncomputable def evalRep {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n) :
    QuiverPoly Q K n →ₐ[K] K :=
  MvPolynomial.aeval fun p ↦ h p.1 p.2.1 p.2.2

/-- Definitional expansion of `EquidimensionalQuiver.evalRep`. -/
theorem evalRep_def {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n) :
    evalRep h = MvPolynomial.aeval fun p ↦ h p.1 p.2.1 p.2.2 :=
  rfl

@[simp, grind =]
theorem evalRep_X {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n)
    (p : Q.A × Fin n × Fin n) :
    evalRep h (MvPolynomial.X p) = h p.1 p.2.1 p.2.2 :=
  MvPolynomial.aeval_X _ p

/-- Evaluation of constant polynomials at `h`. -/
@[grind =]
theorem evalRep_C {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n) (c : K) :
    evalRep h (MvPolynomial.C c) = c :=
  MvPolynomial.aeval_C _ c

/-- Entrywise evaluation of `varMatrix Q K n α` at `h` recovers `h α`. -/
theorem evalRep_varMatrix {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (h : RepSpace Q K n)
    (α : Q.A) :
    (varMatrix Q K n α).map (evalRep h) = h α := by
  ext i j
  simp

/-- The $K$-algebra endomorphism of `QuiverPoly Q K n` induced by `g : GLQuiver Q K n`. -/
noncomputable def polyActHom {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (g : GLQuiver Q K n) : QuiverPoly Q K n →ₐ[K] QuiverPoly Q K n :=
  MvPolynomial.aeval fun p ↦
    ∑ r : Fin n, ∑ c : Fin n,
      MvPolynomial.C ((((g (Q.t p.1))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 r *
        (g (Q.s p.1) : Matrix (Fin n) (Fin n) K) c p.2.2) * MvPolynomial.X (p.1, r, c)

private lemma polyActHom_one {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    polyActHom (1 : GLQuiver Q K n) = AlgHom.id K (QuiverPoly Q K n) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨α, i, j⟩
  simp only [polyActHom, MvPolynomial.aeval_X, Pi.one_apply, inv_one, Units.val_one,
    Matrix.one_apply, AlgHom.id_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj
      simp [hcj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro r _ hri
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [hri.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma polyActHom_mul {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (g₁ g₂ : GLQuiver Q K n) :
    polyActHom (g₁ * g₂) = (polyActHom g₁).comp (polyActHom g₂) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨α, i, j⟩
  let A₁ : Matrix (Fin n) (Fin n) K := ↑(g₁ (Q.t α))⁻¹
  let A₂ : Matrix (Fin n) (Fin n) K := ↑(g₂ (Q.t α))⁻¹
  let B₁ : Matrix (Fin n) (Fin n) K := ↑(g₁ (Q.s α))
  let B₂ : Matrix (Fin n) (Fin n) K := ↑(g₂ (Q.s α))
  have hA : (↑((g₁ * g₂) (Q.t α))⁻¹ : Matrix (Fin n) (Fin n) K) = A₂ * A₁ := by
    simp [A₁, A₂, mul_inv_rev]
  have hB : (↑((g₁ * g₂) (Q.s α)) : Matrix (Fin n) (Fin n) K) = B₁ * B₂ := by
    simp [B₁, B₂]
  simp only [polyActHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  simp only [← MvPolynomial.C_mul]
  change ∑ u : Fin n, ∑ v : Fin n,
      MvPolynomial.C ((↑((g₁ * g₂) (Q.t α))⁻¹ : Matrix (Fin n) (Fin n) K) i u *
        (↑((g₁ * g₂) (Q.s α)) : Matrix (Fin n) (Fin n) K) v j) * MvPolynomial.X (α, u, v) =
    ∑ u : Fin n, ∑ v : Fin n,
      ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.C (A₂ i u * B₂ v j) *
          (MvPolynomial.C (A₁ u r * B₁ c v) * MvPolynomial.X (α, r, c))
  have h1 : ∀ u v : Fin n,
      ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.C (A₂ i u * B₂ v j) *
          (MvPolynomial.C (A₁ u r * B₁ c v) * MvPolynomial.X (α, r, c)) =
      ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c) := by
    intro u v
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    ring
  have h1_sum :
      (∑ u : Fin n, ∑ v : Fin n,
        ∑ r : Fin n, ∑ c : Fin n,
          MvPolynomial.C (A₂ i u * B₂ v j) *
            (MvPolynomial.C (A₁ u r * B₁ c v) * MvPolynomial.X (α, r, c))) =
      ∑ u : Fin n, ∑ v : Fin n,
        ∑ r : Fin n, ∑ c : Fin n,
          MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ h1 u v
  rw [h1_sum]
  have hswap1 : ∀ u : Fin n,
      (∑ v : Fin n, ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c)) =
      ∑ r : Fin n, ∑ v : Fin n, ∑ c : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  conv_rhs => rw [Finset.sum_comm]
  have hswap2 : ∀ r u : Fin n,
      (∑ v : Fin n, ∑ c : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c)) =
      ∑ c : Fin n, ∑ v : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c) :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [hswap2]
  have hswap3 : ∀ r : Fin n,
      (∑ u : Fin n, ∑ c : Fin n, ∑ v : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c)) =
      ∑ c : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        MvPolynomial.C ((A₂ i u * A₁ u r) * (B₁ c v * B₂ v j)) * MvPolynomial.X (α, r, c) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap3]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hA, hB, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum, Finset.sum_mul]

/-- The contravariant $K$-algebra automorphism $\rho_g$ of `QuiverPoly Q K n` associated with
`g : GLQuiver Q K n`, satisfying $(\rho_g f)(h) = f(g^{-1} \cdot h)$. -/
noncomputable def polyAct {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n) :
    QuiverPoly Q K n ≃ₐ[K] QuiverPoly Q K n :=
  AlgEquiv.ofAlgHom (polyActHom g) (polyActHom g⁻¹)
    (by rw [← polyActHom_mul, mul_inv_cancel, polyActHom_one])
    (by rw [← polyActHom_mul, inv_mul_cancel, polyActHom_one])

/-- Definitional expansion of `polyAct`. -/
theorem polyAct_def {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n) :
    polyAct g = AlgEquiv.ofAlgHom (polyActHom g) (polyActHom g⁻¹)
      (by rw [← polyActHom_mul, mul_inv_cancel, polyActHom_one])
      (by rw [← polyActHom_mul, inv_mul_cancel, polyActHom_one]) :=
  rfl

@[simp, grind =]
theorem polyAct_X {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n)
    (p : Q.A × Fin n × Fin n) :
    polyAct g (MvPolynomial.X p) =
      ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.C ((((g (Q.t p.1))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 r *
          (g (Q.s p.1) : Matrix (Fin n) (Fin n) K) c p.2.2) * MvPolynomial.X (p.1, r, c) := by
  simp [polyAct, polyActHom]

/-- Identity element acts trivially on `QuiverPoly Q K n`. -/
theorem polyAct_one {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    polyAct (1 : GLQuiver Q K n) = AlgEquiv.refl :=
  AlgEquiv.ext fun f ↦ DFunLike.congr_fun polyActHom_one f

/-- Composition law `polyAct (g₁ * g₂) f = polyAct g₁ (polyAct g₂ f)`. -/
theorem polyAct_mul {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g₁ g₂ : GLQuiver Q K n)
    (f : QuiverPoly Q K n) :
    polyAct (g₁ * g₂) f = polyAct g₁ (polyAct g₂ f) :=
  DFunLike.congr_fun (polyActHom_mul g₁ g₂) f

/-- Evaluation of `polyAct g f` at `h` equals evaluation of `f` at `g⁻¹ • h`. -/
theorem evalRep_polyAct {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} (g : GLQuiver Q K n)
    (h : RepSpace Q K n) (f : QuiverPoly Q K n) :
    evalRep h (polyAct g f) = evalRep (g⁻¹ • h) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      evalRep_C, evalRep_C]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X f₁ p h₁ =>
    rw [map_mul, map_mul, map_mul, h₁]
    congr 1
    rw [polyAct_X, evalRep_X]
    simp only [map_sum, map_mul, evalRep_C, evalRep_X, HSMul.hSMul, SMul.smul, glQuiverAct_apply,
      Pi.inv_apply, inv_inv, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring

/-- Entrywise action of `polyAct g` on the coordinate matrix `varMatrix Q K n α`. -/
theorem varMatrix_map_polyAct {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (g : GLQuiver Q K n) (α : Q.A) :
    (varMatrix Q K n α).map (polyAct g) =
      ((((g (Q.t α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) *
        varMatrix Q K n α *
        ((g (Q.s α) : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) := by
  let A : Matrix (Fin n) (Fin n) K := ↑(g (Q.t α))⁻¹
  let B : Matrix (Fin n) (Fin n) K := ↑(g (Q.s α))
  change (varMatrix Q K n α).map (polyAct g) =
    A.map MvPolynomial.C * varMatrix Q K n α * B.map MvPolynomial.C
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, varMatrix_apply, polyAct_X, Matrix.mul_apply]
  change ∑ r : Fin n, ∑ c : Fin n, MvPolynomial.C (A i r * B c j) * MvPolynomial.X (α, r, c) =
    ∑ c : Fin n,
      (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X (α, r, c)) * MvPolynomial.C (B c j)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, mul_assoc, mul_comm (MvPolynomial.C (B c j)), ← mul_assoc]

/-- The $K$-subalgebra $K[\mathcal{H}]^{U_Q}$ of $U_Q$-invariant polynomials on `RepSpace Q K n`.
-/
noncomputable def polyInvariants (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) :
    Subalgebra K (QuiverPoly Q K n) where
  carrier := {f | ∀ u : UTQuiver Q K n, polyAct (utQuiverToGL u) f = f}
  mul_mem' {f₁ f₂} h₁ h₂ u := by
    rw [map_mul, h₁ u, h₂ u]
  one_mem' u := by
    rw [map_one]
  add_mem' {f₁ f₂} h₁ h₂ u := by
    rw [map_add, h₁ u, h₂ u]
  zero_mem' u := by
    rw [map_zero]
  algebraMap_mem' c u := by
    rw [AlgEquiv.commutes]

/-- Membership characterization for `polyInvariants`. -/
@[simp, grind =]
theorem mem_polyInvariants_iff {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    {f : QuiverPoly Q K n} :
    f ∈ polyInvariants Q K n ↔ ∀ u : UTQuiver Q K n, polyAct (utQuiverToGL u) f = f :=
  Iff.rfl

theorem polyAct_frac_injective {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (g : GLQuiver Q K n) :
    Function.Injective
      ((IsScalarTower.toAlgHom K (QuiverPoly Q K n) (QuiverRatFunc Q K n)).comp
        (polyAct g).toAlgHom) :=
  (IsFractionRing.injective (QuiverPoly Q K n) (QuiverRatFunc Q K n)).comp (polyAct g).injective

/-- The $K$-algebra endomorphism of `QuiverRatFunc Q K n` induced by `g : GLQuiver Q K n`. -/
noncomputable def ratActHom {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (g : GLQuiver Q K n) : QuiverRatFunc Q K n →ₐ[K] QuiverRatFunc Q K n :=
  IsFractionRing.liftAlgHom (polyAct_frac_injective g)

private lemma ratActHom_algebraMap {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (g : GLQuiver Q K n) (f : QuiverPoly Q K n) :
    ratActHom g (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) (polyAct g f) := by
  simp [ratActHom]

private lemma ratActHom_one {Q : Quiver} {K : Type*} [Field K] {n : ℕ} :
    ratActHom (1 : GLQuiver Q K n) = AlgHom.id K (QuiverRatFunc Q K n) := by
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := QuiverPoly Q K n)
  intro f
  change ratActHom 1 (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f) =
    algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f
  rw [ratActHom_algebraMap, polyAct_one]
  rfl

private lemma ratActHom_mul {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (g₁ g₂ : GLQuiver Q K n) :
    ratActHom (g₁ * g₂) = (ratActHom g₁).comp (ratActHom g₂) := by
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := QuiverPoly Q K n)
  intro f
  change ratActHom (g₁ * g₂) (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f) =
    ratActHom g₁ (ratActHom g₂ (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f))
  simp only [ratActHom_algebraMap, polyAct_mul]

/-- The contravariant $K$-algebra automorphism of the rational function field `QuiverRatFunc Q K n`
induced by `g : GLQuiver Q K n`. -/
noncomputable def ratAct {Q : Quiver} {K : Type*} [Field K] {n : ℕ} (g : GLQuiver Q K n) :
    QuiverRatFunc Q K n ≃ₐ[K] QuiverRatFunc Q K n :=
  AlgEquiv.ofAlgHom (ratActHom g) (ratActHom g⁻¹)
    (by rw [← ratActHom_mul, mul_inv_cancel, ratActHom_one])
    (by rw [← ratActHom_mul, inv_mul_cancel, ratActHom_one])

/-- Definitional expansion of `ratAct`. -/
theorem ratAct_def {Q : Quiver} {K : Type*} [Field K] {n : ℕ} (g : GLQuiver Q K n) :
    ratAct g = AlgEquiv.ofAlgHom (ratActHom g) (ratActHom g⁻¹)
      (by rw [← ratActHom_mul, mul_inv_cancel, ratActHom_one])
      (by rw [← ratActHom_mul, inv_mul_cancel, ratActHom_one]) :=
  rfl

@[simp, grind =]
theorem ratAct_algebraMap {Q : Quiver} {K : Type*} [Field K] {n : ℕ} (g : GLQuiver Q K n)
    (f : QuiverPoly Q K n) :
    ratAct g (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) (polyAct g f) :=
  ratActHom_algebraMap g f

/-- Identity element acts trivially on `QuiverRatFunc Q K n`. -/
theorem ratAct_one {Q : Quiver} {K : Type*} [Field K] {n : ℕ} :
    ratAct (1 : GLQuiver Q K n) = AlgEquiv.refl := by
  ext x
  exact DFunLike.congr_fun ratActHom_one x

/-- Composition law `ratAct (g₁ * g₂) x = ratAct g₁ (ratAct g₂ x)`. -/
theorem ratAct_mul {Q : Quiver} {K : Type*} [Field K] {n : ℕ} (g₁ g₂ : GLQuiver Q K n)
    (x : QuiverRatFunc Q K n) :
    ratAct (g₁ * g₂) x = ratAct g₁ (ratAct g₂ x) :=
  DFunLike.congr_fun (ratActHom_mul g₁ g₂) x

/-- The field of $U_Q$-invariants $K(\mathcal{H})^{U_Q}$ as an intermediate field of
`QuiverRatFunc Q K n / K`. -/
noncomputable def ratInvariants (Q : Quiver) (K : Type*) [Field K] (n : ℕ) :
    IntermediateField K (QuiverRatFunc Q K n) where
  carrier := {x | ∀ u : UTQuiver Q K n, ratAct (utQuiverToGL u) x = x}
  mul_mem' {x₁ x₂} h₁ h₂ u := by
    rw [map_mul, h₁ u, h₂ u]
  one_mem' u := by
    rw [map_one]
  add_mem' {x₁ x₂} h₁ h₂ u := by
    rw [map_add, h₁ u, h₂ u]
  zero_mem' u := by
    rw [map_zero]
  algebraMap_mem' c u := by
    rw [AlgEquiv.commutes]
  inv_mem' {x} hx u := by
    rw [map_inv₀, hx u]

/-- Membership characterization for `ratInvariants`. -/
@[simp, grind =]
theorem mem_ratInvariants_iff {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    {x : QuiverRatFunc Q K n} :
    x ∈ ratInvariants Q K n ↔ ∀ u : UTQuiver Q K n, ratAct (utQuiverToGL u) x = x :=
  Iff.rfl

/-- Every polynomial invariant in `polyInvariants Q K n` maps into `ratInvariants Q K n`. -/
theorem algebraMap_mem_ratInvariants {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    {f : QuiverPoly Q K n} (hf : f ∈ polyInvariants Q K n) :
    algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f ∈ ratInvariants Q K n := by
  intro u
  rw [ratAct_algebraMap, hf u]

/-- The lower-left corner minor polynomial $D_k(X_\alpha) \in K[\mathcal{H}]$ attached to arrow
`α : Q.A` and row index `k : Fin n`. -/
noncomputable def minorDQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A)
    (k : Fin n) : QuiverPoly Q K n :=
  Matrix.lowerLeftMinor k (varMatrix Q K n α)

/-- Definitional expansion of `minorDQuiver`. -/
theorem minorDQuiver_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A) (k : Fin n) :
    minorDQuiver Q K n α k = Matrix.lowerLeftMinor k (varMatrix Q K n α) :=
  rfl

/-- Every lower-left corner minor $D_k(X_\alpha)$ belongs to `polyInvariants Q K n`. -/
theorem minorDQuiver_mem_polyInvariants (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A)
    (k : Fin n) :
    minorDQuiver Q K n α k ∈ polyInvariants Q K n := by
  intro u
  rw [minorDQuiver_def]
  change (polyAct (utQuiverToGL u)).toRingHom (Matrix.lowerLeftMinor k (varMatrix Q K n α)) = _
  rw [Matrix.lowerLeftMinor_map]
  have hmap : (varMatrix Q K n α).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n α).map (polyAct (utQuiverToGL u)) := rfl
  rw [hmap, varMatrix_map_polyAct]
  let cHom : K →+* QuiverPoly Q K n := MvPolynomial.C
  let utMap : TauCeti.upperUnitriangularGroup (Fin n) K →*
      TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n) :=
    TauCeti.UpperUnitriangularGroup.map cHom
  have h1 :
      ((((utQuiverToGL u (Q.t α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map cHom) =
        (((utMap (u (Q.t α)))⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
          GL (Fin n) (QuiverPoly Q K n)) := by
    rw [Subgroup.coe_inv, TauCeti.UpperUnitriangularGroup.coe_map]
    have hinv :
        Matrix.GeneralLinearGroup.map cHom ((utQuiverToGL u (Q.t α))⁻¹ : GL (Fin n) K) =
          (Matrix.GeneralLinearGroup.map cHom (utQuiverToGL u (Q.t α) : GL (Fin n) K))⁻¹ :=
      map_inv (Matrix.GeneralLinearGroup.map cHom) _
    exact congrArg Units.val hinv
  have h2 :
      ((utQuiverToGL u (Q.s α) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map cHom =
        ((utMap (u (Q.s α)) : TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
          GL (Fin n) (QuiverPoly Q K n)) := by
    ext i j
    simp [utMap, cHom]
  rw [h1, h2, Matrix.lowerLeftMinor_mul_right_of_isUpperUnitriangular
        (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular _),
    Matrix.lowerLeftMinor_mul_left_of_isUpperUnitriangular
        (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular _)]

end PolynomialAndRationalInvariants

/-! ### 3. Section Subspace $\mathcal{S}$, Coordinate Space, and Restriction Map $\pi$ -/

section SectionSubspace

/-- The section matrix subspace $\mathcal{S}_\alpha \le \mathrm{Mat}(n, K)$ attached to an arrow
`α : Q.A` and an arrow-selection map `ψ : Q.V → Q.A` (equations `(\ref{Sec-diff})` and
`(\ref{Sec-loop})`). -/
noncomputable def sectionSubmodule (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) (α : Q.A) : Submodule K (Matrix (Fin n) (Fin n) K) := by
  classical
  exact if Q.s α = Q.t α then
    if ψ (Q.s α) = α then Matrix.lowerAntiTriangularSubmodule K n else ⊤
  else
    if ψ (Q.t α) = α ∧ ψ (Q.s α) = α then Matrix.antiDiagSubmodule K n
    else if ψ (Q.t α) = α then Matrix.lowerAntiTriangularSubmodule K n
    else if ψ (Q.s α) = α then Matrix.upperAntiTriangularSubmodule K n
    else ⊤

/-- For a non-loop arrow `α` outside the image of `ψ`, `sectionSubmodule` is `⊤`
($\mathrm{Mat}(n)$). -/
theorem sectionSubmodule_of_ne_of_not_eq (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) {α : Q.A} (hne : Q.s α ≠ Q.t α) (ht : ψ (Q.t α) ≠ α) (hs : ψ (Q.s α) ≠ α) :
    sectionSubmodule Q ψ K n α = ⊤ := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_right hne, ite_eq_right (fun h ↦ ht h.1), ite_eq_right ht, ite_eq_right hs]

/-- For a non-loop arrow `α` with `α = ψ (t α) ≠ ψ (s α)`, `sectionSubmodule` is $\mathcal{S}^-(n)$.
-/
theorem sectionSubmodule_of_eq_target_ne_source (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [CommRing K] (n : ℕ) {α : Q.A} (hne : Q.s α ≠ Q.t α) (ht : ψ (Q.t α) = α)
    (hs : ψ (Q.s α) ≠ α) :
    sectionSubmodule Q ψ K n α = Matrix.lowerAntiTriangularSubmodule K n := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_right hne, ite_eq_right (fun h ↦ hs h.2), ite_eq_left ht]

/-- For a non-loop arrow `α` with `α = ψ (s α) ≠ ψ (t α)`, `sectionSubmodule` is $\mathcal{S}^+(n)$.
-/
theorem sectionSubmodule_of_eq_source_ne_target (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [CommRing K] (n : ℕ) {α : Q.A} (hne : Q.s α ≠ Q.t α) (hs : ψ (Q.s α) = α)
    (ht : ψ (Q.t α) ≠ α) :
    sectionSubmodule Q ψ K n α = Matrix.upperAntiTriangularSubmodule K n := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_right hne, ite_eq_right (fun h ↦ ht h.1), ite_eq_right ht, ite_eq_left hs]

/-- For a non-loop arrow `α` with `α = ψ (t α) = ψ (s α)`, `sectionSubmodule` is $\Lambda(n)$. -/
theorem sectionSubmodule_of_eq_target_eq_source (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [CommRing K] (n : ℕ) {α : Q.A} (hne : Q.s α ≠ Q.t α) (ht : ψ (Q.t α) = α)
    (hs : ψ (Q.s α) = α) :
    sectionSubmodule Q ψ K n α = Matrix.antiDiagSubmodule K n := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_right hne, ite_eq_left ⟨ht, hs⟩]

/-- For a loop `α` (`s α = t α`) with `α ≠ ψ (s α)`, `sectionSubmodule` is `⊤` ($\mathrm{Mat}(n)$).
-/
theorem sectionSubmodule_of_loop_ne (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) {α : Q.A} (hloop : Q.s α = Q.t α) (hne : ψ (Q.s α) ≠ α) :
    sectionSubmodule Q ψ K n α = ⊤ := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_left hloop, ite_eq_right hne]

/-- For a loop `α` (`s α = t α`) with `α = ψ (s α)`, `sectionSubmodule` is $\mathcal{S}^-(n)$. -/
theorem sectionSubmodule_of_loop_eq (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) {α : Q.A} (hloop : Q.s α = Q.t α) (heq : ψ (Q.s α) = α) :
    sectionSubmodule Q ψ K n α = Matrix.lowerAntiTriangularSubmodule K n := by
  dsimp only [sectionSubmodule]
  rw [ite_eq_left hloop, ite_eq_left heq]

/-- The section subspace $\mathcal{S} = \bigoplus_{\alpha \in A} \mathcal{S}_\alpha$ inside
`RepSpace Q K n`. -/
noncomputable def sectionSpace (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ) :
    Submodule K (RepSpace Q K n) where
  carrier := {h | ∀ α : Q.A, h α ∈ sectionSubmodule Q ψ K n α}
  zero_mem' _α := Submodule.zero_mem _
  add_mem' {_h₁ _h₂} hh₁ hh₂ α := Submodule.add_mem _ (hh₁ α) (hh₂ α)
  smul_mem' c {_h} hh α := Submodule.smul_mem _ c (hh α)

/-- Membership characterization for `sectionSpace`. -/
@[simp, grind =]
theorem mem_sectionSpace_iff {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*} [CommRing K] {n : ℕ}
    {h : RepSpace Q K n} :
    h ∈ sectionSpace Q ψ K n ↔ ∀ α : Q.A, h α ∈ sectionSubmodule Q ψ K n α :=
  Iff.rfl

/-- Predicate characterizing the unconstrained matrix coordinates `(i, j)` of the section subspace
$\mathcal{S}_\alpha$: entries strictly above the anti-diagonal (`j < i.rev`) are constrained to
zero iff `ψ (t α) = α`, and entries strictly below (`i.rev < j`) are constrained to zero iff
`s α ≠ t α ∧ ψ (s α) = α`. -/
def inSectionCoord (Q : Quiver) (ψ : Q.V → Q.A) {n : ℕ} (α : Q.A) (p : Fin n × Fin n) : Prop :=
  (ψ (Q.t α) = α → p.1.rev ≤ p.2) ∧ (Q.s α ≠ Q.t α ∧ ψ (Q.s α) = α → p.2 ≤ p.1.rev)

/-- Definitional expansion of `inSectionCoord`. -/
theorem inSectionCoord_def (Q : Quiver) (ψ : Q.V → Q.A) {n : ℕ} (α : Q.A) (p : Fin n × Fin n) :
    inSectionCoord Q ψ α p ↔
      (ψ (Q.t α) = α → p.1.rev ≤ p.2) ∧ (Q.s α ≠ Q.t α ∧ ψ (Q.s α) = α → p.2 ≤ p.1.rev) :=
  Iff.rfl

/-- Decidability of `inSectionCoord` via classical choice. -/
noncomputable instance instDecidableInSectionCoord (Q : Quiver) (ψ : Q.V → Q.A) {n : ℕ}
    (α : Q.A) (p : Fin n × Fin n) : Decidable (inSectionCoord Q ψ α p) := by
  classical
  exact inferInstance

/-- Anti-diagonal coordinates `(i, i.rev)` are always unconstrained in `inSectionCoord`. -/
theorem inSectionCoord_antiDiag (Q : Quiver) (ψ : Q.V → Q.A) {n : ℕ} (α : Q.A) (i : Fin n) :
    inSectionCoord Q ψ α (i, i.rev) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Membership of `X` in `sectionSubmodule Q ψ K n α` is equivalent to vanishing outside
`inSectionCoord Q ψ α`. -/
theorem mem_sectionSubmodule_iff_inSectionCoord (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [CommRing K] {n : ℕ} (α : Q.A) (X : Matrix (Fin n) (Fin n) K) :
    X ∈ sectionSubmodule Q ψ K n α ↔
      ∀ i j : Fin n, ¬ inSectionCoord Q ψ α (i, j) → X i j = 0 := by
  by_cases hloop : Q.s α = Q.t α
  · by_cases hψs : ψ (Q.s α) = α
    · have hψt : ψ (Q.t α) = α := hloop ▸ hψs
      rw [sectionSubmodule_of_loop_eq Q ψ K n hloop hψs,
        Matrix.mem_lowerAntiTriangularSubmodule_iff, Matrix.isLowerAntiTriangular_def]
      refine ⟨fun hX i j hnot ↦ hX i j ?_, fun hX i j hij ↦ hX i j ?_⟩
      · contrapose! hnot
        exact ⟨fun _ ↦ hnot, fun ⟨h, _⟩ ↦ False.elim (h hloop)⟩
      · intro hc
        exact not_le_of_gt hij (hc.1 hψt)
    · have hψt : ψ (Q.t α) ≠ α := hloop ▸ hψs
      rw [sectionSubmodule_of_loop_ne Q ψ K n hloop hψs]
      refine ⟨fun _ i j hnot ↦ False.elim (hnot ?_), fun _ ↦ trivial⟩
      exact ⟨fun h ↦ False.elim (hψt h), fun ⟨h, _⟩ ↦ False.elim (h hloop)⟩
  · by_cases hψt : ψ (Q.t α) = α <;> by_cases hψs : ψ (Q.s α) = α
    · rw [sectionSubmodule_of_eq_target_eq_source Q ψ K n hloop hψt hψs,
        Matrix.mem_antiDiagSubmodule_iff, Matrix.isAntiDiag_def]
      refine ⟨fun hX i j hnot ↦ hX i j ?_, fun hX i j hij ↦ hX i j ?_⟩
      · intro heq
        exact hnot ⟨fun _ ↦ by rw [heq], fun _ ↦ by rw [heq]⟩
      · intro hc
        exact hij (le_antisymm (hc.2 ⟨hloop, hψs⟩) (hc.1 hψt))
    · rw [sectionSubmodule_of_eq_target_ne_source Q ψ K n hloop hψt hψs,
        Matrix.mem_lowerAntiTriangularSubmodule_iff, Matrix.isLowerAntiTriangular_def]
      refine ⟨fun hX i j hnot ↦ hX i j ?_, fun hX i j hij ↦ hX i j ?_⟩
      · contrapose! hnot
        exact ⟨fun _ ↦ hnot, fun ⟨_, h⟩ ↦ False.elim (hψs h)⟩
      · intro hc
        exact not_le_of_gt hij (hc.1 hψt)
    · rw [sectionSubmodule_of_eq_source_ne_target Q ψ K n hloop hψs hψt,
        Matrix.mem_upperAntiTriangularSubmodule_iff, Matrix.isUpperAntiTriangular_def]
      refine ⟨fun hX i j hnot ↦ hX i j ?_, fun hX i j hij ↦ hX i j ?_⟩
      · contrapose! hnot
        exact ⟨fun h ↦ False.elim (hψt h), fun _ ↦ hnot⟩
      · intro hc
        exact not_le_of_gt hij (hc.2 ⟨hloop, hψs⟩)
    · rw [sectionSubmodule_of_ne_of_not_eq Q ψ K n hloop hψt hψs]
      refine ⟨fun _ i j hnot ↦ False.elim (hnot ?_), fun _ ↦ trivial⟩
      exact ⟨fun h ↦ False.elim (hψt h), fun ⟨_, h⟩ ↦ False.elim (hψs h)⟩

/-- The coordinate index type for the polynomial ring $K[\mathcal{S}]$ of the section subspace.
-/
abbrev SectionCoord (Q : Quiver) (ψ : Q.V → Q.A) (n : ℕ) : Type _ :=
  Σ α : Q.A, {p : Fin n × Fin n // inSectionCoord Q ψ α p}

/-- The coordinate ring $K[\mathcal{S}]$ of regular functions on the section subspace
$\mathcal{S}$. -/
abbrev SectionPoly (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  MvPolynomial (SectionCoord Q ψ n) K

/-- The field of rational functions $K(\mathcal{S})$ on the section subspace $\mathcal{S}$. -/
abbrev SectionRatFunc (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] (n : ℕ) : Type _ :=
  FractionRing (SectionPoly Q ψ K n)

/-- The `n × n` matrix of restricted coordinate functions on $\mathcal{S}_\alpha$ inside
`SectionPoly Q ψ K n`. -/
noncomputable def secVarMatrix (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (α : Q.A) : Matrix (Fin n) (Fin n) (SectionPoly Q ψ K n) :=
  fun i j ↦ if h : inSectionCoord Q ψ α (i, j) then MvPolynomial.X ⟨α, ⟨(i, j), h⟩⟩ else 0

/-- Definitional expansion of `secVarMatrix`. -/
theorem secVarMatrix_def (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ) (α : Q.A) :
    secVarMatrix Q ψ K n α =
      fun i j ↦ if h : inSectionCoord Q ψ α (i, j) then MvPolynomial.X ⟨α, ⟨(i, j), h⟩⟩ else 0 :=
  rfl

/-- Evaluation of `secVarMatrix Q ψ K n α` on an unconstrained coordinate. -/
theorem secVarMatrix_apply_of_inSectionCoord (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    {n : ℕ} (α : Q.A) {i j : Fin n} (h : inSectionCoord Q ψ α (i, j)) :
    secVarMatrix Q ψ K n α i j = MvPolynomial.X ⟨α, ⟨(i, j), h⟩⟩ :=
  dite_eq_left h

/-- Evaluation of `secVarMatrix Q ψ K n α` on a constrained coordinate gives `0`. -/
theorem secVarMatrix_apply_of_not_inSectionCoord (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [CommRing K] {n : ℕ} (α : Q.A) {i j : Fin n} (h : ¬ inSectionCoord Q ψ α (i, j)) :
    secVarMatrix Q ψ K n α i j = 0 :=
  dite_eq_right h

/-- `secVarMatrix Q ψ K n α` belongs to `sectionSubmodule Q ψ (SectionPoly Q ψ K n) n α`. -/
theorem secVarMatrix_mem_sectionSubmodule (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) (α : Q.A) :
    secVarMatrix Q ψ K n α ∈ sectionSubmodule Q ψ (SectionPoly Q ψ K n) n α := by
  rw [mem_sectionSubmodule_iff_inSectionCoord]
  intro i j hnot
  exact secVarMatrix_apply_of_not_inSectionCoord Q ψ K α hnot

/-- The polynomial restriction homomorphism $\pi : K[\mathcal{H}] \to_K K[\mathcal{S}]$. -/
noncomputable def restrictPoly (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ) :
    QuiverPoly Q K n →ₐ[K] SectionPoly Q ψ K n :=
  MvPolynomial.aeval fun p ↦ secVarMatrix Q ψ K n p.1 p.2.1 p.2.2

/-- Definitional expansion of `restrictPoly`. -/
theorem restrictPoly_def (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ) :
    restrictPoly Q ψ K n = MvPolynomial.aeval fun p ↦ secVarMatrix Q ψ K n p.1 p.2.1 p.2.2 :=
  rfl

@[simp, grind =]
theorem restrictPoly_X (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (p : Q.A × Fin n × Fin n) :
    restrictPoly Q ψ K n (MvPolynomial.X p) = secVarMatrix Q ψ K n p.1 p.2.1 p.2.2 :=
  MvPolynomial.aeval_X _ p

/-- Applying `restrictPoly` entrywise to `varMatrix Q K n α` yields `secVarMatrix Q ψ K n α`. -/
theorem restrictPoly_varMatrix (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (α : Q.A) :
    (varMatrix Q K n α).map (restrictPoly Q ψ K n) = secVarMatrix Q ψ K n α := by
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- Restriction of the lower-left corner minor `minorDQuiver Q K n α k` to `SectionPoly Q ψ K n`.
-/
theorem restrictPoly_minorDQuiver (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (α : Q.A) (k : Fin n) :
    restrictPoly Q ψ K n (minorDQuiver Q K n α k) =
      Matrix.lowerLeftMinor k (secVarMatrix Q ψ K n α) := by
  rw [minorDQuiver_def]
  change (restrictPoly Q ψ K n).toRingHom (Matrix.lowerLeftMinor k (varMatrix Q K n α)) = _
  rw [Matrix.lowerLeftMinor_map]
  have hmap : (varMatrix Q K n α).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n α).map (restrictPoly Q ψ K n) := rfl
  rw [hmap, restrictPoly_varMatrix]

/-- Evaluation of a polynomial in `SectionPoly Q ψ K n` at a representation `s`. -/
noncomputable def evalSec {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*} [CommRing K] {n : ℕ}
    (s : RepSpace Q K n) : SectionPoly Q ψ K n →ₐ[K] K :=
  MvPolynomial.aeval fun c ↦ s c.1 c.2.1.1 c.2.1.2

/-- Evaluating `restrictPoly Q ψ K n f` at a representation `s ∈ sectionSpace Q ψ K n` agrees with
evaluating `f` at `s`. -/
theorem evalSec_restrictPoly {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*} [CommRing K] {n : ℕ}
    {s : RepSpace Q K n} (hs : s ∈ sectionSpace Q ψ K n) (f : QuiverPoly Q K n) :
    evalSec s (restrictPoly Q ψ K n f) = evalRep s f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [restrictPoly, evalSec, evalRep]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X f₁ p h₁ =>
    rw [map_mul, map_mul, map_mul, h₁]
    congr 1
    rw [restrictPoly_X, evalRep_X]
    by_cases hp : inSectionCoord Q ψ p.1 (p.2.1, p.2.2)
    · rw [secVarMatrix_apply_of_inSectionCoord Q ψ K p.1 hp, evalSec, MvPolynomial.aeval_X]
    · rw [secVarMatrix_apply_of_not_inSectionCoord Q ψ K p.1 hp, map_zero]
      exact ((mem_sectionSubmodule_iff_inSectionCoord Q ψ K p.1 (s p.1)).mp (hs p.1)
        p.2.1 p.2.2 hp).symm

end SectionSubspace

end Papers.arxiv_2405_07254
