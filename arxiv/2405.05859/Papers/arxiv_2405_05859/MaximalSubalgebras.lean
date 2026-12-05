module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2405_05859.Defs

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Maximal Abelian Subalgebras in Finite-Dimensional Poisson Algebras

Structure of maximal subalgebras that are abelian and associative abelian ideals of maximal
dimension in finite-dimensional non-unital Poisson algebras:
- Subspace and codimension-one coordinate helpers (`bilin_sup_span_mem`, `codimOneCoord`),
  associative abelian extensions (`isAssocAbelian_sup_span_of_zero`,
  `isAssocAbelian_sup_span_mul`), associative abelian maximality (`alphaA = betaA`),
  codimension-one associative ideal promotion, and promotion of maximal-dimension abelian
  Poisson subalgebras that are Lie ideals to full Poisson ideals.
- Nilpotent-or-idempotent dichotomy in finite-dimensional commutative non-unital algebras,
  existence of one-dimensional Poisson subalgebras in positive dimension, and codimension one of
  maximal subalgebras that are Poisson ideals.
- Simultaneous Fitting decomposition `P = fittingZero B A ⊕ fittingOne B A` with respect to the
  commuting operator family `M(A) = {P_a, Q_a : a ∈ A}` of an abelian subalgebra `A`, together with
  identification `fittingZero B A = A` when `A` is self-normalizing.
- Codimension one of maximal subalgebras that are abelian over algebraically closed fields and
  triviality of the associative product in the self-normalizing case.

## Main declarations

- `PoissonAlgebra.bilin_sup_span_mem`, `PoissonAlgebra.disjoint_span_of_notMem`,
  `PoissonAlgebra.finrank_lt_sup_span_of_notMem`, `PoissonAlgebra.sup_span_eq_top_of_codim_one`,
  `PoissonAlgebra.codimOneCoord`, `PoissonAlgebra.codimOneCoord_apply_mem`,
  `PoissonAlgebra.codimOneCoord_self`, `PoissonAlgebra.sub_codimOneCoord_smul_mem`,
  `PoissonAlgebra.isAssocAbelian_sup_span_of_zero`, `PoissonAlgebra.isAssocAbelian_sup_span_mul`
- `PoissonAlgebra.isAssocIdeal_of_isAssocAbelian_finrank_eq_alphaA`,
  `PoissonAlgebra.alphaA_eq_betaA`, `PoissonAlgebra.isAssocIdeal_of_isAssocAbelian_codim_one`,
  `PoissonAlgebra.isIdeal_of_isLieIdeal_of_finrank_eq_alpha`
- `PoissonAlgebra.IsPoissonBracket.apply_eq_zero_of_isIdempotentElem`,
  `PoissonAlgebra.or_exists_isIdempotentElem_mem_span_pow`,
  `PoissonAlgebra.exists_sq_eq_zero_or_isIdempotentElem_of_ne_zero`,
  `PoissonAlgebra.exists_isSubalgebra_finrank_eq_one`,
  `PoissonAlgebra.finrank_add_one_eq_of_isMaximalSubalgebra_of_isIdeal`,
  `PoissonAlgebra.finrank_eq_sub_one_of_isMaximalSubalgebra_of_isIdeal`
- `PoissonAlgebra.fittingZero`, `PoissonAlgebra.fittingOne`,
  `PoissonAlgebra.isCompl_fittingZero_fittingOne`,
  `PoissonAlgebra.exists_mem_fittingZero_notMem_of_lt`,
  `PoissonAlgebra.fittingZero_eq_of_normalizer_eq_self`,
  `PoissonAlgebra.fittingZero_eq_top_iff`
- `PoissonAlgebra.mul_eq_zero_of_isMaximalSubalgebra_of_isAbelian_of_normalizer_eq_self`,
  `PoissonAlgebra.finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.finrank_eq_sub_one_of_isMaximalSubalgebra_of_isAbelian`

## Source correspondence

- Proposition `\label{prop22}`: `PoissonAlgebra.isIdeal_of_isLieIdeal_of_finrank_eq_alpha`.
- One-dimensional subalgebra lemma:
  `PoissonAlgebra.exists_sq_eq_zero_or_isIdempotentElem_of_ne_zero`,
  `PoissonAlgebra.exists_isSubalgebra_finrank_eq_one`.
- Proposition `\label{propac}`:
  `PoissonAlgebra.finrank_add_one_eq_of_isMaximalSubalgebra_of_isIdeal`,
  `PoissonAlgebra.finrank_eq_sub_one_of_isMaximalSubalgebra_of_isIdeal`.
- Theorem `\label{thmpa1}`:
  `PoissonAlgebra.isCompl_fittingZero_fittingOne`,
  `PoissonAlgebra.fittingZero_eq_of_normalizer_eq_self`,
  `PoissonAlgebra.mul_eq_zero_of_isMaximalSubalgebra_of_isAbelian_of_normalizer_eq_self`,
  `PoissonAlgebra.finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian`,
  `PoissonAlgebra.finrank_eq_sub_one_of_isMaximalSubalgebra_of_isAbelian`.
- Proposition `\label{ACCODIM1}`:
  `PoissonAlgebra.isAssocIdeal_of_isAssocAbelian_finrank_eq_alphaA`,
  `PoissonAlgebra.alphaA_eq_betaA`,
  `PoissonAlgebra.isAssocIdeal_of_isAssocAbelian_codim_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section SubspaceHelpers

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- A bilinear map `f` sends `A ⊔ Submodule.span R {v}` into `U` provided `f` maps `A × A`,
`A × {v}`, `{v} × A`, and `(v, v)` into `U`. -/
lemma bilin_sup_span_mem (f : V →ₗ[R] V →ₗ[R] V) {A U : Submodule R V} {v : V}
    (hAA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ a₂ ∈ U)
    (hAv : ∀ a ∈ A, f a v ∈ U ∧ f v a ∈ U) (hvv : f v v ∈ U)
    {x y : V} (hx : x ∈ A ⊔ Submodule.span R {v}) (hy : y ∈ A ⊔ Submodule.span R {v}) :
    f x y ∈ U := by
  rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨a₂, hb₂, w₂, hw₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw₂ with ⟨r₂, rfl⟩
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  exact U.add_mem (U.add_mem (hAA a₁ ha₁ a₂ hb₂) (U.smul_mem r₁ (hAv a₂ hb₂).2))
    (U.smul_mem r₂ (U.add_mem (hAv a₁ ha₁).1 (U.smul_mem r₁ hvv)))

private lemma end_mapsTo_pow {f : Module.End R V} {S : Submodule R V}
    (h : ∀ x ∈ S, f x ∈ S) (k : ℕ) : ∀ x ∈ S, (f ^ k) x ∈ S := by
  induction k with
  | zero => intro x hx; simpa [one_apply_eq_self] using hx
  | succ k ih => intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact h _ (ih x hx)

end SubspaceHelpers

section CodimOneSubspace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A submodule `S` over a field `F` is disjoint from `Submodule.span F {v}` whenever `v ∉ S`. -/
lemma disjoint_span_of_notMem {S : Submodule F V} {v : V} (hv : v ∉ S) :
    Disjoint S (Submodule.span F {v}) := by
  rw [Submodule.disjoint_def]; intro y hyS hyv
  rcases Submodule.mem_span_singleton.mp hyv with ⟨c, rfl⟩
  by_cases hc : c = 0
  · rw [hc, zero_smul]
  · exact absurd (by simpa [hc] using S.smul_mem c⁻¹ hyS) hv

variable [FiniteDimensional F V]

/-- Adjoining an element `v ∉ S` strictly increases the dimension of a submodule `S` in a
finite-dimensional vector space. -/
lemma finrank_lt_sup_span_of_notMem (S : Submodule F V) {v : V} (hv : v ∉ S) :
    Module.finrank F S < Module.finrank F ↥(S ⊔ Submodule.span F {v}) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h ↦ hv ?_)
  have hmem : v ∈ S ⊔ Submodule.span F {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  rwa [← h] at hmem

/-- Adjoining an element `v ∉ S` to a codimension-one submodule `S` spans the whole space `⊤`. -/
lemma sup_span_eq_top_of_codim_one {S : Submodule F V}
    (hcodim : Module.finrank F S + 1 = Module.finrank F V) {v : V} (hv : v ∉ S) :
    S ⊔ Submodule.span F {v} = ⊤ := by
  have hlt := finrank_lt_sup_span_of_notMem S hv
  have hle := Submodule.finrank_le (S ⊔ Submodule.span F {v})
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Linear coordinate functional `V →ₗ[F] F` measuring the coefficient along `e₁ ∉ A` modulo a
codimension-one subspace `A`. -/
noncomputable def codimOneCoord {A : Submodule F V}
    (hcodim : Module.finrank F A + 1 = Module.finrank F V) {e₁ : V} (he₁ : e₁ ∉ A) :
    V →ₗ[F] F :=
  have hq_ne : A.mkQ e₁ ≠ 0 := fun h0 ↦ he₁ ((Submodule.Quotient.mk_eq_zero A).mp h0)
  have hq_dim : Module.finrank F (V ⧸ A) = 1 := by
    have hrn := Submodule.finrank_quotient_add_finrank A; omega
  have htop : Submodule.span F {A.mkQ e₁} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hq_ne).trans hq_dim.symm)
  (((LinearEquiv.ofTop _ htop).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton F (V ⧸ A) (A.mkQ e₁) hq_ne).symm).toLinearMap).comp A.mkQ

/-- The codimension-one coordinate functional `codimOneCoord hcodim he₁` vanishes on `A`. -/
lemma codimOneCoord_apply_mem {A : Submodule F V}
    (hcodim : Module.finrank F A + 1 = Module.finrank F V) {e₁ : V} (he₁ : e₁ ∉ A)
    {a : V} (ha : a ∈ A) : codimOneCoord hcodim he₁ a = 0 := by
  have hmk : A.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero A).mpr ha
  simp [codimOneCoord, hmk]

/-- The codimension-one coordinate functional `codimOneCoord hcodim he₁` evaluates to `1` at
`e₁`. -/
lemma codimOneCoord_self {A : Submodule F V}
    (hcodim : Module.finrank F A + 1 = Module.finrank F V) {e₁ : V} (he₁ : e₁ ∉ A) :
    codimOneCoord hcodim he₁ e₁ = 1 := by
  have hq_ne : A.mkQ e₁ ≠ 0 := fun h0 ↦ he₁ ((Submodule.Quotient.mk_eq_zero A).mp h0)
  change (LinearEquiv.toSpanNonzeroSingleton F (V ⧸ A) (A.mkQ e₁) hq_ne).symm
    ⟨A.mkQ e₁, Submodule.mem_span_singleton_self _⟩ = 1
  exact (LinearEquiv.toSpanNonzeroSingleton F (V ⧸ A) (A.mkQ e₁) hq_ne).symm_apply_eq.mpr
    (Subtype.ext (one_smul F (A.mkQ e₁)).symm)

/-- Subtracting the `codimOneCoord`-multiple of `e₁` from any vector `z` lands in `A`. -/
lemma sub_codimOneCoord_smul_mem {A : Submodule F V}
    (hcodim : Module.finrank F A + 1 = Module.finrank F V) {e₁ : V} (he₁ : e₁ ∉ A) (z : V) :
    z - codimOneCoord hcodim he₁ z • e₁ ∈ A := by
  have htop := sup_span_eq_top_of_codim_one hcodim he₁
  rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ A ⊔ Submodule.span F {e₁}) with
    ⟨a, ha, w, hw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [map_add, map_smul, codimOneCoord_apply_mem hcodim he₁ ha, codimOneCoord_self hcodim he₁,
    smul_eq_mul, mul_one, zero_add, add_sub_cancel_right]
  exact ha

end CodimOneSubspace

section AssocAbelianExt

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P]

private lemma smul_mul_smul_comm (r s : R) (x y : P) :
    (r • x) * (s • y) = (r * s) • (x * y) := by
  rw [smul_mul_assoc, mul_comm x (s • y), smul_mul_assoc, mul_comm y x, smul_smul]

/-- Extending an associatively abelian submodule `A` by an element `v` that annihilates `A` and
satisfies `v * v = 0` preserves associative abelianness. -/
lemma isAssocAbelian_sup_span_of_zero {A : Submodule R P} (hA : IsAssocAbelian A) {v : P}
    (hAv : ∀ a ∈ A, a * v = 0) (hvv : v * v = 0) :
    IsAssocAbelian (A ⊔ Submodule.span R {v}) := fun x hx y hy ↦
  (Submodule.mem_bot R).mp (bilin_sup_span_mem (mulBil R P) (U := ⊥)
    (fun a₁ ha₁ a₂ ha₂ ↦ (Submodule.mem_bot R).mpr (hA a₁ ha₁ a₂ ha₂))
    (fun a ha ↦ ⟨(Submodule.mem_bot R).mpr (hAv a ha),
      (Submodule.mem_bot R).mpr (by rw [mulBil_apply, mul_comm, hAv a ha])⟩)
    ((Submodule.mem_bot R).mpr hvv) hx hy)

/-- Extending an associatively abelian submodule `A` by a product `a * x` with `a ∈ A` yields an
associatively abelian submodule. -/
lemma isAssocAbelian_sup_span_mul {A : Submodule R P} (hA : IsAssocAbelian A)
    {a : P} (ha : a ∈ A) (x : P) :
    IsAssocAbelian (A ⊔ Submodule.span R {a * x}) :=
  isAssocAbelian_sup_span_of_zero hA
    (fun b hb ↦ by rw [← mul_assoc, hA b hb a ha, zero_mul])
    (by rw [mul_assoc, mul_left_comm x a x, ← mul_assoc, hA a ha a ha, zero_mul])

end AssocAbelianExt

section MaximalDimIdeals

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
  [FiniteDimensional F P]

/-- In a finite-dimensional commutative non-unital algebra, every associatively abelian subspace of
maximal dimension `alphaA F P` is an associative ideal. -/
theorem isAssocIdeal_of_isAssocAbelian_finrank_eq_alphaA {A : Submodule F P}
    (hA : IsAssocAbelian A) (hdim : Module.finrank F A = alphaA F P) :
    IsAssocIdeal A := by
  intro a ha x; by_contra hnot
  have hlt := finrank_lt_sup_span_of_notMem A hnot
  have hle := finrank_le_alphaA F (isAssocAbelian_sup_span_mul hA ha x)
  omega

/-- In a finite-dimensional commutative non-unital algebra, the maximal dimension of an
associatively abelian subalgebra equals the maximal dimension of an associatively abelian ideal. -/
theorem alphaA_eq_betaA : alphaA F P = betaA F P := by
  obtain ⟨A, hA, hdim⟩ := exists_isAssocAbelian_finrank_eq_alphaA F (P := P)
  exact le_antisymm
    (hdim ▸ finrank_le_betaA F (isAssocIdeal_of_isAssocAbelian_finrank_eq_alphaA hA hdim) hA)
    (betaA_le_alphaA F)

/-- Every associatively abelian subspace of codimension one in a finite-dimensional commutative
non-unital algebra is an associative ideal. -/
theorem isAssocIdeal_of_isAssocAbelian_codim_one {A : Submodule F P}
    (hA : IsAssocAbelian A) (hcodim : Module.finrank F A + 1 = Module.finrank F P) :
    IsAssocIdeal A := by
  intro a ha x; by_contra hnot
  have hAb' := isAssocAbelian_sup_span_mul hA ha x
  have htop := sup_span_eq_top_of_codim_one hcodim hnot
  exact hnot ((hAb' a (htop ▸ Submodule.mem_top) x (htop ▸ Submodule.mem_top)) ▸ A.zero_mem)

/-- In a finite-dimensional Poisson algebra, an abelian subalgebra of maximal dimension `alpha F B`
that is a Lie ideal is also a full Poisson ideal. -/
theorem isIdeal_of_isLieIdeal_of_finrank_eq_alpha {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hdim : Module.finrank F A = alpha F B) (hL : IsLieIdeal B A) :
    IsIdeal B A := by
  rw [isIdeal_iff_of_isPoissonBracket hB]; intro a ha x
  refine ⟨?_, (hL a ha x).1⟩
  by_contra hnot
  have hAssoc' := isAssocAbelian_sup_span_mul hA.isAssocAbelian ha x
  have hbax : ∀ b ∈ A, B b (a * x) = 0 := fun b hb ↦ by
    rw [hB.leibniz_right, hA.isLieAbelian b hb a ha, zero_mul, zero_add,
      hA.isAssocAbelian a ha (B b x) (hL b hb x).1]
  have hLie' : IsLieAbelian B (A ⊔ Submodule.span F {a * x}) := fun u hu v hv ↦
    (Submodule.mem_bot F).mp (bilin_sup_span_mem B (U := ⊥)
      (fun b₁ hb₁ b₂ hb₂ ↦ (Submodule.mem_bot F).mpr (hA.isLieAbelian b₁ hb₁ b₂ hb₂))
      (fun b hb ↦ ⟨(Submodule.mem_bot F).mpr (hbax b hb),
        (Submodule.mem_bot F).mpr (by rw [hB.skew, hbax b hb, neg_zero])⟩)
      ((Submodule.mem_bot F).mpr (hB.apply_self (a * x))) hu hv)
  have hlt := finrank_lt_sup_span_of_notMem A hnot
  have hle := finrank_le_alpha F (fun u hu v hv ↦ ⟨hAssoc' u hu v hv, hLie' u hu v hv⟩)
  omega

end MaximalDimIdeals

section IdempotentBracket

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- Every associative idempotent of a Poisson algebra lies in its Lie center (`B e x = 0`). -/
theorem IsPoissonBracket.apply_eq_zero_of_isIdempotentElem {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsPoissonBracket B) {e : P} (he : IsIdempotentElem e) (x : P) :
    B e x = 0 := by
  have h1 : B e x = e * B e x + e * B e x := by
    calc B e x = B (e * e) x := by rw [he.eq]
      _ = B e x * e + e * B e x := hB.leibniz_left e e x
      _ = e * B e x + e * B e x := by rw [mul_comm (B e x) e]
  have h2 : e * B e x = e * B e x + e * B e x := by
    calc e * B e x = e * (e * B e x + e * B e x) := congrArg (e * ·) h1
      _ = (e * e) * B e x + (e * e) * B e x := by rw [mul_add, ← mul_assoc]
      _ = e * B e x + e * B e x := by rw [he.eq]
  have h3 : B e x = e * B e x := h1.trans h2.symm
  have h4 : B e x + B e x = B e x := by
    calc B e x + B e x = e * B e x + e * B e x := by rw [← h3]
      _ = B e x := h1.symm
  exact add_left_cancel (h4.trans (add_zero (B e x)).symm)

end IdempotentBracket

section OneDimSubalgebra

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]

/-- Product of associative powers `(PMap F x ^ j) x` and `(PMap F x ^ k) x`. -/
theorem PMap_pow_apply_mul_PMap_pow_apply (x : P) (j k : ℕ) :
    ((PMap F x ^ j) x) * ((PMap F x ^ k) x) = (PMap F x ^ (j + k + 1)) x := by
  induction j with
  | zero => rw [pow_zero, one_apply_eq_self, zero_add, pow_succ', mul_apply_eq_comp, PMap_apply]
  | succ j ih =>
    calc ((PMap F x ^ (j + 1)) x) * ((PMap F x ^ k) x)
        = (x * ((PMap F x ^ j) x)) * ((PMap F x ^ k) x) := by
          rw [pow_succ', mul_apply_eq_comp, PMap_apply]
      _ = PMap F x ((PMap F x ^ (j + k + 1)) x) := by rw [mul_assoc, ih, PMap_apply]
      _ = (PMap F x ^ (j + 1 + k + 1)) x := by
          rw [← mul_apply_eq_comp, ← pow_succ', show j + k + 1 + 1 = j + 1 + k + 1 by omega]
private lemma PMap_pow_apply_eq_zero_of_ge {x : P} {m : ℕ} (hm : (PMap F x ^ m) x = 0)
    {k : ℕ} (hk : m ≤ k) : (PMap F x ^ k) x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm m d, pow_add, mul_apply_eq_comp, hm, map_zero]

/-- Left-multiplication operators `PMap F a` and `PMap F b` commute for all `a, b : P`. -/
theorem commute_PMap_PMap (a b : P) : Commute (PMap F a) (PMap F b) := by
  ext z; simp only [mul_apply_eq_comp, PMap_apply, mul_left_comm]

variable [FiniteDimensional F P]

/-- For every element `x` of a finite-dimensional commutative non-unital `F`-algebra, either some
iterated power `(PMap F x ^ m) x` vanishes or the associative subalgebra spanned by positive powers
of `x` contains a nonzero idempotent. -/
theorem or_exists_isIdempotentElem_mem_span_pow (x : P) :
    (∃ m : ℕ, (PMap F x ^ m) x = 0) ∨
      ∃ e ∈ Submodule.span F (Set.range fun k : ℕ ↦ (PMap F x ^ k) x),
        e ≠ 0 ∧ IsIdempotentElem e := by
  classical
  by_cases hnil : ∃ m : ℕ, (PMap F x ^ m) x = 0
  · exact Or.inl hnil
  · right; push Not at hnil
    let S : Submodule F P := Submodule.span F (Set.range fun k : ℕ ↦ (PMap F x ^ k) x)
    have hxS : x ∈ S := Submodule.subset_span ⟨0, by simp [one_apply_eq_self]⟩
    have hmul_u : ∀ (n : ℕ), ∀ s ∈ S, ((PMap F x ^ n) x) * s = (PMap F x ^ (n + 1)) s := by
      intro n s hs
      induction hs using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨k, rfl⟩
        change ((PMap F x ^ n) x) * ((PMap F x ^ k) x) = (PMap F x ^ (n + 1)) ((PMap F x ^ k) x)
        rw [PMap_pow_apply_mul_PMap_pow_apply, ← mul_apply_eq_comp, ← pow_add,
          show n + 1 + k = n + k + 1 by omega]
      | zero => simp
      | add _ _ _ _ ihy ihz => rw [mul_add, map_add, ihy, ihz]
      | smul _ y _ ihy => rw [mul_comm, smul_mul_assoc, mul_comm y, ihy, map_smul]
    have hMapsS : ∀ s ∈ S, PMap F x s ∈ S := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k + 1, by dsimp only; rw [pow_succ', mul_apply_eq_comp]⟩
      | zero => simp
      | add _ _ _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
      | smul c _ _ hy => rw [map_smul]; exact S.smul_mem c hy
    have hS_sub : IsAssocSubalgebra S := by
      intro y hy z hz
      induction hy using Submodule.span_induction with
      | mem _ hw =>
        rcases hw with ⟨n, rfl⟩; rw [hmul_u n z hz]; exact end_mapsTo_pow hMapsS (n + 1) z hz
      | zero => rw [zero_mul]; exact S.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact S.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [smul_mul_assoc]; exact S.smul_mem c ih
    let g : Module.End F S := (PMap F x).restrict hMapsS
    have hg_pow : ∀ (m : ℕ) (s : S), ((g ^ m) s : P) = (PMap F x ^ m) s.1 := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro s; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        exact congrArg (PMap F x) (ih s)
    obtain ⟨n, hk, hr, -, -⟩ := g.exists_stable_genEigenspace_genEigenrange 0
    let φ : g.genEigenrange 0 n ≃ₗ[F] g.genEigenrange 0 n :=
      g.restrictSubSMulGenEigenrangeEquiv hk hr
    let ψ : g.genEigenrange 0 n ≃ₗ[F] g.genEigenrange 0 n := φ ^ (n + 1)
    have hφ_iter : ∀ (m : ℕ) (z : g.genEigenrange 0 n),
        (((φ ^ m) z : g.genEigenrange 0 n) : P) = (PMap F x ^ m) (z : P) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro z
        have hstep : (((φ ^ (m + 1)) z : g.genEigenrange 0 n) : S) =
            g (((φ ^ m) z : g.genEigenrange 0 n) : S) := by
          rw [pow_succ', mul_apply_eq_comp,
            Module.End.coe_restrictSubSMulGenEigenrangeEquiv_apply, zero_smul, sub_zero]
        have hstepP : (((φ ^ (m + 1)) z : g.genEigenrange 0 n) : P) =
            PMap F x (((φ ^ m) z : g.genEigenrange 0 n) : P) := congrArg Subtype.val hstep
        rw [hstepP, ihm z, ← mul_apply_eq_comp, ← pow_succ']
    have hψ_val : ∀ z : g.genEigenrange 0 n,
        ((ψ z : g.genEigenrange 0 n) : P) = ((PMap F x ^ n) x) * (z : P) := fun z ↦
      (hφ_iter (n + 1) z).trans (hmul_u n (z : P) z.1.2).symm
    have hu_mem : (g ^ n) ⟨x, hxS⟩ ∈ g.genEigenrange 0 n := by
      rw [Module.End.genEigenrange_zero_nat]; exact ⟨⟨x, hxS⟩, rfl⟩
    let u₀ : g.genEigenrange 0 n := ⟨(g ^ n) ⟨x, hxS⟩, hu_mem⟩
    let e₀ : g.genEigenrange 0 n := ψ.symm u₀
    let e : P := (e₀ : P)
    have he_mem_S : e ∈ S := e₀.1.2
    have hue : ((PMap F x ^ n) x) * e = (PMap F x ^ n) x := by
      have h1 := hψ_val e₀; rw [ψ.apply_symm_apply u₀] at h1
      exact h1.symm.trans (hg_pow n ⟨x, hxS⟩)
    have he_ne : e ≠ 0 := fun he0 ↦ hnil n (by rw [he0, mul_zero] at hue; exact hue.symm)
    have hee_mem : ⟨e * e, hS_sub e he_mem_S e he_mem_S⟩ ∈ g.genEigenrange 0 n := by
      have he_rng := Module.End.mem_genEigenrange_nat.mp e₀.2
      rw [zero_smul, sub_zero] at he_rng; obtain ⟨w, hw⟩ := he_rng
      rw [Module.End.genEigenrange_zero_nat]
      refine ⟨⟨e * w.1, hS_sub e he_mem_S w.1 w.2⟩, Subtype.ext ?_⟩
      rw [hg_pow n]
      have hval := DFunLike.congr_fun ((commute_PMap_PMap (F := F) x e).pow_left n).eq w.1
      simp only [mul_apply_eq_comp, PMap_apply] at hval; rw [hval, ← hg_pow n w, hw]
    let d₀ : g.genEigenrange 0 n := ⟨⟨e * e, hS_sub e he_mem_S e he_mem_S⟩, hee_mem⟩ - e₀
    have hψd₀ : ψ d₀ = 0 := Subtype.ext <| Subtype.ext <| by
      rw [hψ_val d₀]; change ((PMap F x ^ n) x) * (e * e - e) = 0
      rw [mul_sub, ← mul_assoc, hue, hue, sub_self]
    have hd₀ : d₀ = 0 := ψ.injective (hψd₀.trans (map_zero ψ).symm)
    exact ⟨e, he_mem_S, he_ne, sub_eq_zero.mp (by change (d₀ : P) = 0; rw [hd₀]; rfl)⟩

/-- For any nonzero element `x` of a finite-dimensional commutative non-unital `F`-algebra, the
associative subalgebra generated by `x` contains either a nonzero square-zero element or a nonzero
idempotent. -/
theorem exists_sq_eq_zero_or_isIdempotentElem_of_ne_zero {x : P} (hx : x ≠ 0) :
    ∃ y ∈ Submodule.span F (Set.range fun k : ℕ ↦ (PMap F x ^ k) x),
      y ≠ 0 ∧ (y * y = 0 ∨ IsIdempotentElem y) := by
  classical
  rcases or_exists_isIdempotentElem_mem_span_pow (F := F) x with hnil | ⟨e, heS, he_ne, he_idem⟩
  · have hm₀_spec : (PMap F x ^ Nat.find hnil) x = 0 := Nat.find_spec hnil
    have hm₀_ne : Nat.find hnil ≠ 0 := fun hz ↦
      hx (by rw [hz, pow_zero, one_apply_eq_self] at hm₀_spec; exact hm₀_spec)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
    refine ⟨(PMap F x ^ k) x, Submodule.subset_span ⟨k, rfl⟩, Nat.find_min hnil (by omega),
      Or.inl ((PMap_pow_apply_mul_PMap_pow_apply (F := F) x k k).trans
        (PMap_pow_apply_eq_zero_of_ge hm₀_spec (by omega)))⟩
  · exact ⟨e, heS, he_ne, Or.inr he_idem⟩

/-- Every finite-dimensional Poisson algebra of positive dimension has a one-dimensional Poisson
subalgebra. -/
theorem exists_isSubalgebra_finrank_eq_one {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hpos : 0 < Module.finrank F P) :
    ∃ S : Submodule F P, IsSubalgebra B S ∧ Module.finrank F S = 1 := by
  have _ : Nontrivial P := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  obtain ⟨y, -, hy_ne, hy_prop⟩ := exists_sq_eq_zero_or_isIdempotentElem_of_ne_zero (F := F) hx
  refine ⟨Submodule.span F {y}, isSubalgebra_iff.mpr fun u hu v hv ↦ ?_,
    finrank_span_singleton hy_ne⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨r₂, rfl⟩
  refine ⟨?_, by simp only [map_smul, LinearMap.smul_apply, hB.apply_self y, smul_zero, zero_mem]⟩
  rw [smul_mul_smul_comm]
  rcases hy_prop with hsq | hidem
  · rw [hsq, smul_zero]; exact (Submodule.span F {y}).zero_mem
  · rw [hidem.eq]; exact Submodule.mem_span_singleton.mpr ⟨r₁ * r₂, rfl⟩

/-- If a maximal subalgebra `A` of a finite-dimensional Poisson algebra `P` is a Poisson ideal,
then `Module.finrank F A + 1 = Module.finrank F P`. -/
theorem finrank_add_one_eq_of_isMaximalSubalgebra_of_isIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hmax : IsMaximalSubalgebra B A)
    (hI : IsIdeal B A) :
    Module.finrank F A + 1 = Module.finrank F P := by
  let _ : NonUnitalCommRing (Quotient A) := Quotient.nonUnitalCommRing hI.isAssocIdeal
  have _ : IsScalarTower F (Quotient A) (Quotient A) := Quotient.isScalarTower hI.isAssocIdeal
  have _ : FiniteDimensional F (Quotient A) := Quotient.toQuotEquiv.symm.finiteDimensional
  let QB : Quotient A →ₗ[F] Quotient A →ₗ[F] Quotient A := quotientBracket hI
  have hQB : IsPoissonBracket QB := Quotient.isPoissonBracket_quotientBracket hB hI
  have hlt : Module.finrank F A < Module.finrank F P := Submodule.finrank_lt hmax.2.1
  have hq_add := Quotient.finrank_quotient_add_finrank A
  obtain ⟨S, hS_sub, hS_dim⟩ := exists_isSubalgebra_finrank_eq_one hQB (by omega)
  let S' : Submodule F P := S.comap (Quotient.mkQ A)
  have hS'_sub : IsSubalgebra B S' := isSubalgebra_iff.mpr fun x hx y hy ↦ by
    change Quotient.mkQ A (x * y) ∈ S ∧ Quotient.mkQ A (B x y) ∈ S
    rw [← Quotient.mkQ_mul hI.isAssocIdeal x y, ← Quotient.mkQ_bracket hI.isLieIdeal x y]
    exact hS_sub _ hx _ hy
  have hA_le : A ≤ S' := fun a ha ↦ by
    change Quotient.mkQ A a ∈ S; rw [(Quotient.mkQ_eq_zero_iff a).mpr ha]; exact S.zero_mem
  have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hS_dim; omega
  obtain ⟨q, hqS, hq_ne⟩ := (Submodule.ne_bot_iff S).mp hS_ne_bot
  obtain ⟨x, rfl⟩ := Quotient.mkQ_surjective A q
  have hS'_ne_A : S' ≠ A := fun heq ↦ hq_ne ((Quotient.mkQ_eq_zero_iff x).mpr (heq ▸ hqS))
  have hS'_top : S' = ⊤ := (hmax.2.2 S' hS'_sub hA_le).resolve_left hS'_ne_A
  have hS_top : S = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by
    obtain ⟨y, rfl⟩ := Quotient.mkQ_surjective A z
    have hy : y ∈ S' := hS'_top ▸ Submodule.mem_top; exact hy
  have hq_one : Module.finrank F (Quotient A) = 1 := by
    rw [← finrank_top F (Quotient A), ← hS_top, hS_dim]
  omega

/-- If a maximal subalgebra `A` of a finite-dimensional Poisson algebra `P` is a Poisson ideal,
then `Module.finrank F A = Module.finrank F P - 1`. -/
theorem finrank_eq_sub_one_of_isMaximalSubalgebra_of_isIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hmax : IsMaximalSubalgebra B A)
    (hI : IsIdeal B A) :
    Module.finrank F A = Module.finrank F P - 1 := by
  have h := finrank_add_one_eq_of_isMaximalSubalgebra_of_isIdeal hB hmax hI; omega

end OneDimSubalgebra

section SimultaneousFittingAux

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
private lemma maxGenEigenspace_restrict_eq_comap {f : Module.End F V} {E : Submodule F V}
    (hMaps : Set.MapsTo f E E) :
    Module.End.maxGenEigenspace (f.restrict hMaps) 0 =
      (f.maxGenEigenspace 0).comap E.subtype := by
  let f' : Module.End F E := f.restrict hMaps
  ext ⟨v, hv⟩; change ⟨v, hv⟩ ∈ f'.maxGenEigenspace 0 ↔ v ∈ f.maxGenEigenspace 0
  rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero]
  have hpow : ∀ k : ℕ, (((f' ^ k) ⟨v, hv⟩ : E) : V) = (f ^ k) v := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg f ih
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hpow k, hk]; rfl⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by rw [hpow k, hk]; rfl)⟩⟩
private lemma map_genEigenrange_restrict_le {f : Module.End F V} {E : Submodule F V}
    (hMaps : Set.MapsTo f E E) :
    Submodule.map E.subtype (Module.End.genEigenrange (f.restrict hMaps) 0 ⊤) ≤
      f.genEigenrange 0 ⊤ := by
  let f' : Module.End F E := f.restrict hMaps
  rintro _ ⟨⟨v, hv⟩, hmem, rfl⟩
  change ⟨v, hv⟩ ∈ f'.genEigenrange 0 ⊤ at hmem
  rw [Module.End.mem_genEigenrange_top] at hmem ⊢; intro k
  obtain ⟨⟨w, hw⟩, hwk⟩ := hmem k
  have hpow : ∀ m : ℕ, ((((f' - (0 : F) • 1) ^ m) ⟨w, hw⟩ : E) : V) =
      ((f - (0 : F) • 1) ^ m) w := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      simp only [zero_smul, sub_zero] at ih ⊢; exact congrArg f ih
  exact ⟨w, (hpow k).symm.trans (congrArg Subtype.val hwk)⟩
private lemma list_exists_notMem_mapsTo_of_nilpotent {V₀ U : Submodule F V}
    (L : List (Module.End F V)) (hcomm : ∀ f ∈ L, ∀ g ∈ L, Commute f g)
    (hV₀ : ∀ f ∈ L, ∀ v ∈ V₀, f v ∈ V₀) (hU : ∀ f ∈ L, ∀ u ∈ U, f u ∈ U)
    (hnil : ∀ f ∈ L, ∀ v ∈ V₀, ∃ k : ℕ, (f ^ k) v ∈ U) (hex : ∃ x ∈ V₀, x ∉ U) :
    ∃ y ∈ V₀, y ∉ U ∧ ∀ f ∈ L, f y ∈ U := by
  classical
  induction L with
  | nil => obtain ⟨x, hxV₀, hxU⟩ := hex; exact ⟨x, hxV₀, hxU, fun _ h ↦ nomatch h⟩
  | cons f L' ih =>
    have hhead : f ∈ f :: L' := List.mem_cons_self
    have htail : ∀ g ∈ L', g ∈ f :: L' := fun _ hg ↦ List.mem_cons_of_mem f hg
    obtain ⟨z, hzV₀, hzU, hzL'⟩ := ih
      (fun g₁ hg₁ g₂ hg₂ ↦ hcomm g₁ (htail g₁ hg₁) g₂ (htail g₂ hg₂))
      (fun g hg ↦ hV₀ g (htail g hg)) (fun g hg ↦ hU g (htail g hg))
      (fun g hg ↦ hnil g (htail g hg))
    have hfnil : ∃ m : ℕ, (f ^ m) z ∈ U := hnil f hhead z hzV₀
    have hm₀_spec : (f ^ Nat.find hfnil) z ∈ U := Nat.find_spec hfnil
    have hm₀_ne : Nat.find hfnil ≠ 0 := fun hm0 ↦
      hzU (by rw [hm0, pow_zero, one_apply_eq_self] at hm₀_spec; exact hm₀_spec)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
    refine ⟨(f ^ k) z, end_mapsTo_pow (hV₀ f hhead) k z hzV₀, Nat.find_min hfnil (by omega),
      fun g hg ↦ ?_⟩
    rcases List.mem_cons.mp hg with hgf | hg'
    · rw [hgf, ← mul_apply_eq_comp, ← pow_succ', show k + 1 = Nat.find hfnil by omega]
      exact hm₀_spec
    · have hval := DFunLike.congr_fun ((hcomm f hhead g (htail g hg')).pow_left k).eq.symm z
      simp only [mul_apply_eq_comp] at hval
      rw [hval]; exact end_mapsTo_pow (hU f hhead) k (g z) (hzL' g hg')

variable [FiniteDimensional F V]
private lemma isCompl_iInf_maxGenEigenspace_iSup_genEigenrange {ι : Type*}
    (f : ι → Module.End F V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) :
    IsCompl (⨅ i, (f i).maxGenEigenspace 0) (⨆ i, (f i).genEigenrange 0 ⊤) := by
  generalize hdim : Module.finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    classical
    by_cases hall : ∀ i, (f i).maxGenEigenspace 0 = ⊤
    · have h0 : (⨅ i, (f i).maxGenEigenspace 0) = ⊤ := iInf_eq_top.mpr hall
      have h1 : (⨆ i, (f i).genEigenrange 0 ⊤) = ⊥ := iSup_eq_bot.mpr fun i ↦ by
        have hc := (f i).isCompl_maxGenEigenspace_genEigenrange_top 0
        rw [hall i] at hc; exact eq_bot_iff.mpr (by simpa using hc.disjoint.le_bot)
      rw [h0, h1]; exact isCompl_top_bot
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      let E : Submodule F V := (f i₀).maxGenEigenspace 0
      let R : Submodule F V := (f i₀).genEigenrange 0 ⊤
      have hER : IsCompl E R := (f i₀).isCompl_maxGenEigenspace_genEigenrange_top 0
      have hcomm_all : ∀ j, Commute (f i₀) (f j) := fun j ↦
        (eq_or_ne i₀ j).elim (fun h ↦ h ▸ Commute.refl _) (fun hne ↦ hcomm hne)
      have hMapsE : ∀ j, Set.MapsTo (f j) E E := fun j ↦
        (f i₀).mapsTo_genEigenspace_of_comm (hcomm_all j) 0 ⊤
      have hMapsR : ∀ j, Set.MapsTo (f j) R R := fun j _ hx ↦
        Module.End.mapsTo_genEigenrange_of_comm (hcomm_all j) 0 ⊤ hx
      let fE : ι → Module.End F E := fun j ↦ (f j).restrict (hMapsE j)
      have hcommE : Pairwise fun j l ↦ Commute (fE j) (fE l) := fun j l hjl ↦
        LinearMap.restrict_commute (hcomm hjl) (hMapsE j) (hMapsE l)
      have hComplE := ih (Module.finrank F E) (hdim ▸ Submodule.finrank_lt hi₀) fE hcommE rfl
      let A_E : Submodule F E := ⨅ j, (fE j).maxGenEigenspace 0
      let B_E : Submodule F E := ⨆ j, (fE j).genEigenrange 0 ⊤
      let U₀ : Submodule F V := Submodule.map E.subtype A_E
      let U₁ : Submodule F V := Submodule.map E.subtype B_E
      have hU_sup : U₀ ⊔ U₁ = E := by rw [← Submodule.map_sup, hComplE.sup_eq_top]; simp
      have hU_disj : Disjoint U₀ U₁ :=
        Submodule.disjoint_def.mpr fun _ ⟨x, hxA, hxv⟩ ⟨y, hyB, hyv⟩ ↦ by
          have hxy : x = y := Subtype.ext (hxv.trans hyv.symm); subst hxy
          have hx0 : x = 0 := hComplE.disjoint.le_bot ⟨hxA, hyB⟩
          rw [← hxv, hx0, map_zero]
      have hU₀_eq : U₀ = ⨅ j, (f j).maxGenEigenspace 0 := by
        ext v; constructor
        · rintro ⟨w, hw, rfl⟩
          refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
          have hwj : w ∈ (fE j).maxGenEigenspace 0 := (Submodule.mem_iInf _).mp hw j
          rwa [show (fE j).maxGenEigenspace 0 = ((f j).maxGenEigenspace 0).comap E.subtype from
            maxGenEigenspace_restrict_eq_comap (hMapsE j)] at hwj
        · intro hv
          have hvall := (Submodule.mem_iInf _).mp hv
          refine ⟨⟨v, hvall i₀⟩, (Submodule.mem_iInf _).mpr fun j ↦ ?_, rfl⟩
          rw [show (fE j).maxGenEigenspace 0 = ((f j).maxGenEigenspace 0).comap E.subtype from
            maxGenEigenspace_restrict_eq_comap (hMapsE j)]
          exact hvall j
      have hU₁R_eq : U₁ ⊔ R = ⨆ j, (f j).genEigenrange 0 ⊤ := by
        apply le_antisymm
        · refine sup_le ?_ (le_iSup (fun j ↦ (f j).genEigenrange 0 ⊤) i₀)
          rw [show U₁ = ⨆ j, Submodule.map E.subtype ((fE j).genEigenrange 0 ⊤) from
            Submodule.map_iSup E.subtype _]
          exact iSup_le fun j ↦ (map_genEigenrange_restrict_le (hMapsE j)).trans
            (le_iSup (fun l ↦ (f l).genEigenrange 0 ⊤) j)
        · refine iSup_le fun j ↦ ?_
          obtain ⟨m₁, -, -, -, -⟩ := (f j).exists_stable_genEigenspace_genEigenrange 0
          obtain ⟨m₂, -, -, -, hm₂⟩ := (fE j).exists_stable_genEigenspace_genEigenrange 0
          let m := max m₁ m₂
          have htop₁ : (f j).genEigenrange 0 ⊤ ≤ LinearMap.range ((f j) ^ m) := by
            rw [← Module.End.genEigenrange_zero_nat]; exact (f j).genEigenrange_anti 0 le_top
          have htop₂ : LinearMap.range ((fE j) ^ m) ≤ (fE j).genEigenrange 0 ⊤ := by
            rw [hm₂, Module.End.genEigenrange_zero_nat]
            exact (fE j).iterateRange.monotone (le_max_right m₁ m₂)
          intro y hy; obtain ⟨x, rfl⟩ := htop₁ hy
          rcases Submodule.mem_sup.mp (hER.sup_eq_top ▸ Submodule.mem_top : x ∈ E ⊔ R) with
            ⟨xE, hxE, xR, hxR, rfl⟩
          rw [map_add]
          refine Submodule.add_mem_sup ?_ (end_mapsTo_pow (fun _ hr ↦ hMapsR j hr) m xR hxR)
          have hpowE : ∀ k : ℕ, (((fE j ^ k) ⟨xE, hxE⟩ : E) : V) = ((f j) ^ k) xE := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
              exact congrArg (f j) ihk
          rw [← hpowE m]
          exact ⟨(fE j ^ m) ⟨xE, hxE⟩,
            le_iSup (fun l ↦ (fE l).genEigenrange 0 ⊤) j (htop₂ ⟨⟨xE, hxE⟩, rfl⟩), rfl⟩
      rw [← hU₀_eq, ← hU₁R_eq]
      refine ⟨Submodule.disjoint_def.mpr fun x hx₀ hx₁R ↦ ?_,
        codisjoint_iff.mpr (by rw [← sup_assoc, hU_sup, hER.sup_eq_top])⟩
      rcases Submodule.mem_sup.mp hx₁R with ⟨u₁, hu₁, r, hr, hsum⟩
      have hrE : r ∈ E := by
        rw [eq_sub_of_add_eq' hsum]
        exact E.sub_mem (Submodule.map_subtype_le E A_E hx₀) (Submodule.map_subtype_le E B_E hu₁)
      have hr0 : r = 0 := hER.disjoint.le_bot ⟨hrE, hr⟩
      rw [hr0, add_zero] at hsum; subst hsum
      exact Submodule.disjoint_def.mp hU_disj u₁ hx₀ hu₁

end SimultaneousFittingAux

section CommuteQMap

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

/-- For elements `a, b` of a Lie-abelian subspace of a Poisson algebra, the adjoint operators
`QMap B a` and `QMap B b` commute. -/
theorem commute_QMap_QMap_of_isLieAbelian {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsLieAbelian B A) {a b : P} (ha : a ∈ A) (hb : b ∈ A) :
    Commute (QMap B a) (QMap B b) := by
  ext x; simp only [mul_apply_eq_comp, QMap_apply]
  rw [hB.leibniz_bracket a b x, hA a ha b hb, map_zero, LinearMap.zero_apply, zero_add]

end CommuteQMap

section FittingMA

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]

/-- For elements of an associatively abelian subspace, left-multiplication operators compose to
zero (`PMap F a * PMap F b = 0`). -/
theorem PMap_mul_PMap_eq_zero_of_isAssocAbelian {A : Submodule F P} (hA : IsAssocAbelian A)
    {a b : P} (ha : a ∈ A) (hb : b ∈ A) : PMap F a * PMap F b = 0 := by
  ext x; simp only [mul_apply_eq_comp, PMap_apply, ← mul_assoc, hA a ha b hb, zero_mul,
    LinearMap.zero_apply]

/-- For every element `a` of an associatively abelian subspace, `PMap F a ^ 2 = 0`. -/
theorem PMap_sq_eq_zero_of_isAssocAbelian {A : Submodule F P} (hA : IsAssocAbelian A)
    {a : P} (ha : a ∈ A) : PMap F a ^ 2 = 0 := by
  rw [sq, PMap_mul_PMap_eq_zero_of_isAssocAbelian hA ha ha]

/-- For elements `a, b` of an abelian subspace of a Poisson algebra, `PMap F a` and `QMap B b`
commute. -/
theorem commute_PMap_QMap_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) {a b : P} (ha : a ∈ A) (hb : b ∈ A) :
    Commute (PMap F a) (QMap B b) := by
  ext x; simp only [mul_apply_eq_comp, PMap_apply, QMap_apply]
  rw [hB.leibniz_right b a x, hA.isLieAbelian b hb a ha, zero_mul, zero_add]

/-- The Fitting null-space `V₀` of a Poisson algebra `P` with respect to the operator family
`M(A) = {PMap F a, QMap B a : a ∈ A}`. -/
noncomputable def fittingZero (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P) : Submodule F P :=
  ⨅ a ∈ A, (PMap F a).maxGenEigenspace 0 ⊓ (QMap B a).maxGenEigenspace 0

/-- The Fitting `1`-space `V₁` of a Poisson algebra `P` with respect to the operator family
`M(A) = {PMap F a, QMap B a : a ∈ A}`. -/
noncomputable def fittingOne (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P) : Submodule F P :=
  ⨆ a ∈ A, (PMap F a).genEigenrange 0 ⊤ ⊔ (QMap B a).genEigenrange 0 ⊤
lemma fittingZero_def (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P) :
    fittingZero B A = ⨅ a ∈ A, (PMap F a).maxGenEigenspace 0 ⊓ (QMap B a).maxGenEigenspace 0 := rfl
lemma fittingOne_def (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P) :
    fittingOne B A = ⨆ a ∈ A, (PMap F a).genEigenrange 0 ⊤ ⊔ (QMap B a).genEigenrange 0 ⊤ := rfl
@[simp] lemma mem_fittingZero_iff {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P} {x : P} :
    x ∈ fittingZero B A ↔
      ∀ a ∈ A, x ∈ (PMap F a).maxGenEigenspace 0 ∧ x ∈ (QMap B a).maxGenEigenspace 0 := by
  simp [fittingZero_def]

/-- Every abelian subspace `A` is contained in `fittingZero B A`. -/
theorem le_fittingZero_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P}
    (hA : IsAbelian B A) : A ≤ fittingZero B A := fun x hx ↦ by
  rw [mem_fittingZero_iff]; intro a ha
  rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
  exact ⟨⟨1, by simp [hA.isAssocAbelian a ha x hx]⟩, ⟨1, by simp [hA.isLieAbelian a ha x hx]⟩⟩

private lemma end_mem_fittingOne_of_comm {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P}
    {g : Module.End F P} (hP : ∀ b ∈ A, Commute (PMap F b) g) (hQ : ∀ b ∈ A, Commute (QMap B b) g)
    {x : P} (hx : x ∈ fittingOne B A) : g x ∈ fittingOne B A := by
  let cell : P → Submodule F P := fun c ↦
    (PMap F c).genEigenrange 0 ⊤ ⊔ (QMap B c).genEigenrange 0 ⊤
  have hle : Submodule.map g (fittingOne B A) ≤ fittingOne B A := by
    rw [fittingOne_def, Submodule.map_iSup]; refine iSup_le fun b ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hb ↦ ?_
    rw [Submodule.map_sup]; refine sup_le ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hsub : (PMap F b).genEigenrange 0 ⊤ ≤ fittingOne B A :=
        fittingOne_def B A ▸ le_iSup₂_of_le (f := fun c _ ↦ cell c) b hb le_sup_left
      exact hsub (Module.End.mapsTo_genEigenrange_of_comm (hP b hb) 0 ⊤ hz)
    · rintro _ ⟨z, hz, rfl⟩
      have hsub : (QMap B b).genEigenrange 0 ⊤ ≤ fittingOne B A :=
        fittingOne_def B A ▸ le_iSup₂_of_le (f := fun c _ ↦ cell c) b hb le_sup_right
      exact hsub (Module.End.mapsTo_genEigenrange_of_comm (hQ b hb) 0 ⊤ hz)
  exact hle ⟨x, hx, rfl⟩

/-- `fittingZero B A` is invariant under `PMap F a` for every `a ∈ A`. -/
theorem PMap_mem_fittingZero {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ fittingZero B A) : PMap F a x ∈ fittingZero B A := by
  rw [mem_fittingZero_iff] at hx ⊢
  exact fun b hb ↦ ⟨(PMap F b).mapsTo_genEigenspace_of_comm (commute_PMap_PMap b a) 0 ⊤ (hx b hb).1,
    (QMap B b).mapsTo_genEigenspace_of_comm (commute_PMap_QMap_of_isAbelian hB hA ha hb).symm 0 ⊤
      (hx b hb).2⟩

/-- `fittingZero B A` is invariant under `QMap B a` for every `a ∈ A`. -/
theorem QMap_mem_fittingZero {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ fittingZero B A) : QMap B a x ∈ fittingZero B A := by
  rw [mem_fittingZero_iff] at hx ⊢
  exact fun b hb ↦ ⟨(PMap F b).mapsTo_genEigenspace_of_comm
      (commute_PMap_QMap_of_isAbelian hB hA hb ha) 0 ⊤ (hx b hb).1,
    (QMap B b).mapsTo_genEigenspace_of_comm
      (commute_QMap_QMap_of_isLieAbelian hB hA.isLieAbelian hb ha) 0 ⊤ (hx b hb).2⟩

/-- `fittingOne B A` is invariant under `PMap F a` for every `a ∈ A`. -/
theorem PMap_mem_fittingOne {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ fittingOne B A) : PMap F a x ∈ fittingOne B A :=
  end_mem_fittingOne_of_comm (fun b _ ↦ commute_PMap_PMap b a)
    (fun _ hb ↦ (commute_PMap_QMap_of_isAbelian hB hA ha hb).symm) hx

/-- `fittingOne B A` is invariant under `QMap B a` for every `a ∈ A`. -/
theorem QMap_mem_fittingOne {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) {a : P} (ha : a ∈ A) {x : P}
    (hx : x ∈ fittingOne B A) : QMap B a x ∈ fittingOne B A :=
  end_mem_fittingOne_of_comm (fun _ hb ↦ commute_PMap_QMap_of_isAbelian hB hA hb ha)
    (fun _ hb ↦ commute_QMap_QMap_of_isLieAbelian hB hA.isLieAbelian hb ha) hx

private def fittingFamily (B : P →ₗ[F] P →ₗ[F] P) (A : Submodule F P) :
    A ⊕ A → Module.End F P
  | Sum.inl a => PMap F a.1
  | Sum.inr a => QMap B a.1
private lemma pairwise_commute_fittingFamily {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) :
    Pairwise fun i j ↦ Commute (fittingFamily B A i) (fittingFamily B A j) := by
  rintro (a | a) (b | b) _
  · exact commute_PMap_PMap a.1 b.1
  · exact commute_PMap_QMap_of_isAbelian hB hA a.2 b.2
  · exact (commute_PMap_QMap_of_isAbelian hB hA b.2 a.2).symm
  · exact commute_QMap_QMap_of_isLieAbelian hB hA.isLieAbelian a.2 b.2

variable [FiniteDimensional F P]

/-- Simultaneous Fitting decomposition `P = fittingZero B A ⊕ fittingOne B A` with respect to the
commuting family `M(A) = {PMap F a, QMap B a : a ∈ A}` of an abelian subalgebra `A`. -/
theorem isCompl_fittingZero_fittingOne {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) :
    IsCompl (fittingZero B A) (fittingOne B A) := by
  have hc := isCompl_iInf_maxGenEigenspace_iSup_genEigenrange (fittingFamily B A)
    (pairwise_commute_fittingFamily hB hA)
  have h0 : (⨅ i, (fittingFamily B A i).maxGenEigenspace 0) = fittingZero B A := by
    ext x
    simp only [Submodule.mem_iInf, Sum.forall, fittingFamily, mem_fittingZero_iff, Subtype.forall]
    exact ⟨fun h a ha ↦ ⟨h.1 a ha, h.2 a ha⟩,
      fun h ↦ ⟨fun a ha ↦ (h a ha).1, fun a ha ↦ (h a ha).2⟩⟩
  have h1 : (⨆ i, (fittingFamily B A i).genEigenrange 0 ⊤) = fittingOne B A := by
    apply le_antisymm
    · refine iSup_le ?_
      rintro (a | a) <;> rw [fittingOne_def]
      · exact le_iSup₂_of_le a.1 a.2 le_sup_left
      · exact le_iSup₂_of_le a.1 a.2 le_sup_right
    · rw [fittingOne_def]
      exact iSup₂_le fun a ha ↦ sup_le
        (le_iSup (fun i ↦ (fittingFamily B A i).genEigenrange 0 ⊤) (Sum.inl ⟨a, ha⟩))
        (le_iSup (fun i ↦ (fittingFamily B A i).genEigenrange 0 ⊤) (Sum.inr ⟨a, ha⟩))
  rwa [h0, h1] at hc

/-- For an abelian subalgebra `A`, `fittingZero B A = ⊤` if and only if `QMap B a` is nilpotent on
`P` for every `a ∈ A`. -/
theorem fittingZero_eq_top_iff {B : P →ₗ[F] P →ₗ[F] P} {A : Submodule F P}
    (hA : IsAbelian B A) :
    fittingZero B A = ⊤ ↔ ∀ a ∈ A, _root_.IsNilpotent (QMap B a) := by
  rw [Submodule.eq_top_iff']; simp only [mem_fittingZero_iff]
  refine ⟨fun h a ha ↦ ?_, fun h x a ha ↦ ?_⟩
  · obtain ⟨n, -, -, hmax, -⟩ := (QMap B a).exists_stable_genEigenspace_genEigenrange 0
    refine ⟨n, LinearMap.ext fun x ↦ ?_⟩
    have hx : x ∈ (QMap B a).genEigenspace 0 n := hmax ▸ (h x a ha).2
    rwa [Module.End.genEigenspace_nat, zero_smul, sub_zero, LinearMap.mem_ker] at hx
  · rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
    obtain ⟨m, hm⟩ := h a ha
    exact ⟨⟨2, by simp [PMap_sq_eq_zero_of_isAssocAbelian hA.isAssocAbelian ha]⟩,
      ⟨m, by simp [hm]⟩⟩

/-- If `U` is an `M(A)`-invariant submodule strictly contained in `fittingZero B A`, then there
exists `y ∈ fittingZero B A \ U` mapped into `U` by `PMap F a` and `QMap B a` for all `a ∈ A`. -/
theorem exists_mem_fittingZero_notMem_of_lt {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A U : Submodule F P} (hA : IsAbelian B A)
    (hU : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ U ∧ B a u ∈ U) (hlt : U < fittingZero B A) :
    ∃ y ∈ fittingZero B A, y ∉ U ∧ ∀ a ∈ A, a * y ∈ U ∧ B a y ∈ U := by
  classical
  obtain ⟨x, hxV₀, hxU⟩ := IsConcreteLE.exists_of_lt hlt
  let b := Module.finBasis F A
  let d := Module.finrank F A
  let L : List (Module.End F P) :=
    List.ofFn (fun i : Fin d ↦ PMap F (b i : P)) ++ List.ofFn (fun i : Fin d ↦ QMap B (b i : P))
  have hL_src : ∀ f ∈ L, ∃ a ∈ A, f = PMap F a ∨ f = QMap B a := fun f hf ↦ by
    rcases List.mem_append.mp hf with hfP | hfQ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hfP; exact ⟨(b i : P), (b i).2, Or.inl rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hfQ; exact ⟨(b i : P), (b i).2, Or.inr rfl⟩
  have hcomm : ∀ f ∈ L, ∀ g ∈ L, Commute f g := fun f hf g hg ↦ by
    obtain ⟨a₁, ha₁, rfl | rfl⟩ := hL_src f hf <;> obtain ⟨a₂, ha₂, rfl | rfl⟩ := hL_src g hg
    · exact commute_PMap_PMap a₁ a₂
    · exact commute_PMap_QMap_of_isAbelian hB hA ha₁ ha₂
    · exact (commute_PMap_QMap_of_isAbelian hB hA ha₂ ha₁).symm
    · exact commute_QMap_QMap_of_isLieAbelian hB hA.isLieAbelian ha₁ ha₂
  have hV₀_inv : ∀ f ∈ L, ∀ v ∈ fittingZero B A, f v ∈ fittingZero B A := fun f hf v hv ↦ by
    obtain ⟨a, ha, rfl | rfl⟩ := hL_src f hf
    · exact PMap_mem_fittingZero hB hA ha hv
    · exact QMap_mem_fittingZero hB hA ha hv
  have hU_inv : ∀ f ∈ L, ∀ u ∈ U, f u ∈ U := fun f hf u hu ↦ by
    obtain ⟨a, ha, rfl | rfl⟩ := hL_src f hf
    · exact (hU a ha u hu).1
    · exact (hU a ha u hu).2
  have hnil : ∀ f ∈ L, ∀ v ∈ fittingZero B A, ∃ k : ℕ, (f ^ k) v ∈ U := fun f hf v hv ↦ by
    obtain ⟨a, ha, rfl | rfl⟩ := hL_src f hf
    · have hmem := (mem_fittingZero_iff.mp hv a ha).1
      rw [Module.End.mem_maxGenEigenspace] at hmem
      obtain ⟨k, hk⟩ := hmem; simp only [zero_smul, sub_zero] at hk
      exact ⟨k, hk.symm ▸ U.zero_mem⟩
    · have hmem := (mem_fittingZero_iff.mp hv a ha).2
      rw [Module.End.mem_maxGenEigenspace] at hmem
      obtain ⟨k, hk⟩ := hmem; simp only [zero_smul, sub_zero] at hk
      exact ⟨k, hk.symm ▸ U.zero_mem⟩
  obtain ⟨y, hyV₀, hyU, hyL⟩ :=
    list_exists_notMem_mapsTo_of_nilpotent L hcomm hV₀_inv hU_inv hnil ⟨x, hxV₀, hxU⟩
  refine ⟨y, hyV₀, hyU, fun a ha ↦ ?_⟩
  have ha_eq : a = ∑ i : Fin d, b.repr ⟨a, ha⟩ i • (b i : P) := by
    have hrepr := congrArg A.subtype (b.sum_repr ⟨a, ha⟩).symm
    simp only [map_sum, map_smul, Submodule.coe_subtype] at hrepr; exact hrepr
  rw [ha_eq, Finset.sum_mul, map_sum, LinearMap.sum_apply]
  refine ⟨U.sum_mem fun i _ ↦ ?_, U.sum_mem fun i _ ↦ ?_⟩
  · rw [smul_mul_assoc]
    exact U.smul_mem _ (hyL _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  · rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem _ (hyL _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))

/-- If an abelian subalgebra `A` of a finite-dimensional Poisson algebra is self-normalizing, then
its Fitting null-space `fittingZero B A` equals `A`. -/
theorem fittingZero_eq_of_normalizer_eq_self {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} (hA : IsAbelian B A) (hnorm : normalizer B A = A) :
    fittingZero B A = A := by
  have hle : A ≤ fittingZero B A := le_fittingZero_of_isAbelian hA
  by_contra hne
  obtain ⟨y, -, hyA, hy_maps⟩ :=
    exists_mem_fittingZero_notMem_of_lt hB hA hA.isSubalgebra (lt_of_le_of_ne hle (Ne.symm hne))
  have hy_norm : y ∈ normalizer B A :=
    (mem_normalizer_iff_of_isPoissonBracket hB).mpr fun a ha ↦ by
      obtain ⟨hm, hb⟩ := hy_maps a ha
      exact ⟨by rwa [mul_comm], by rw [hB.skew y a]; exact A.neg_mem hb⟩
  exact hyA (hnorm ▸ hy_norm)

end FittingMA

section AlgClosedMaximal

variable {F P : Type*} [Field F] [IsAlgClosed F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [FiniteDimensional F P]

private lemma codim_one_and_mul_zero_of_isMaximalSubalgebra_of_normalizer_eq_self
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A) (hnorm : normalizer B A = A) :
    Module.finrank F A + 1 = Module.finrank F P ∧ ∀ x y : P, x * y = 0 := by
  have hV₀ : fittingZero B A = A := fittingZero_eq_of_normalizer_eq_self hB hA hnorm
  have hCompl : IsCompl A (fittingOne B A) := by
    have hc := isCompl_fittingZero_fittingOne hB hA; rwa [hV₀] at hc
  let V₁ : Submodule F P := fittingOne B A
  have hV₁_ne_bot : V₁ ≠ ⊥ := fun hbot ↦ hmax.2.1 <| by
    have hsup := hCompl.sup_eq_top
    rwa [show fittingOne B A = V₁ from rfl, hbot, sup_bot_eq] at hsup
  let _ : Nontrivial V₁ := Submodule.nontrivial_iff_ne_bot.mpr hV₁_ne_bot
  have hMapsV₁ : ∀ i : A ⊕ A, Set.MapsTo (fittingFamily B A i) V₁ V₁ := by
    rintro (a | a) _ hx
    · exact PMap_mem_fittingOne hB hA a.2 hx
    · exact QMap_mem_fittingOne hB hA a.2 hx
  let f₁ : A ⊕ A → Module.End F V₁ := fun i ↦ (fittingFamily B A i).restrict (hMapsV₁ i)
  have hcomm₁ : Pairwise fun i j ↦ Commute (f₁ i) (f₁ j) := fun i j hij ↦
    LinearMap.restrict_commute (pairwise_commute_fittingFamily hB hA hij) (hMapsV₁ i) (hMapsV₁ j)
  obtain ⟨χ, v, hv_ne, hv_eig⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed f₁ hcomm₁
  let x : P := v.1
  have hx_ne : x ≠ 0 := Submodule.coe_eq_zero.not.mpr hv_ne
  have hx_notMem : x ∉ A := fun hxA ↦ hx_ne (hCompl.disjoint.le_bot ⟨hxA, v.2⟩)
  have hPx : ∀ a : A, a.1 * x = χ (Sum.inl a) • x := fun a ↦
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hv_eig (Sum.inl a)))
  have hQx : ∀ a : A, B a.1 x = χ (Sum.inr a) • x := fun a ↦
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hv_eig (Sum.inr a)))
  have hax_zero : ∀ a ∈ A, a * x = 0 := fun a ha ↦ by
    have h1 : a * (a * x) = 0 := by rw [← mul_assoc, hA.isAssocAbelian a ha a ha, zero_mul]
    have h2 : a * (a * x) = (χ (Sum.inl ⟨a, ha⟩) * χ (Sum.inl ⟨a, ha⟩)) • x := by
      calc a * (a * x) = a * (χ (Sum.inl ⟨a, ha⟩) • x) := by rw [hPx ⟨a, ha⟩]
        _ = χ (Sum.inl ⟨a, ha⟩) • (a * x) := by rw [mul_comm, smul_mul_assoc, mul_comm]
        _ = (χ (Sum.inl ⟨a, ha⟩) * χ (Sum.inl ⟨a, ha⟩)) • x := by rw [hPx ⟨a, ha⟩, smul_smul]
    rw [h1] at h2
    have hlam : χ (Sum.inl ⟨a, ha⟩) = 0 :=
      mul_self_eq_zero.mp ((smul_eq_zero.mp h2.symm).resolve_right hx_ne)
    rw [hPx ⟨a, ha⟩, hlam, zero_smul]
  have hex_mu : ∃ a : A, χ (Sum.inr a) ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hx_norm : x ∈ normalizer B A :=
      (mem_normalizer_iff_of_isPoissonBracket hB).mpr fun a ha ↦
        ⟨by rw [mul_comm, hax_zero a ha]; exact A.zero_mem, by
          rw [hB.skew x a, hQx ⟨a, ha⟩, hall0 ⟨a, ha⟩, zero_smul, neg_zero]; exact A.zero_mem⟩
    exact hx_notMem (hnorm ▸ hx_norm)
  obtain ⟨a₀, hmu_ne⟩ := hex_mu
  let μ := χ (Sum.inr a₀)
  have hxx_zero : x * x = 0 := by
    have hx_eq : x = μ⁻¹ • B a₀.1 x := by
      rw [hQx a₀, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
    have hBax_mul : B a₀.1 x * x = 0 := by
      have hleib := hB.leibniz_left a₀.1 x x
      rw [hax_zero a₀.1 a₀.2, map_zero, LinearMap.zero_apply, hB.apply_self x, mul_zero,
        add_zero] at hleib
      exact hleib.symm
    rw [congrArg (· * x) hx_eq, smul_mul_assoc, hBax_mul, smul_zero]
  let S : Submodule F P := A ⊔ Submodule.span F {x}
  have hS_assocAb : IsAssocAbelian S :=
    isAssocAbelian_sup_span_of_zero hA.isAssocAbelian hax_zero hxx_zero
  have hAx_mem : ∀ b ∈ A, B b x ∈ S ∧ B x b ∈ S := fun b hb ↦ by
    have hbx : B b x ∈ S := by
      rw [hQx ⟨b, hb⟩]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    exact ⟨hbx, by rw [hB.skew x b]; exact S.neg_mem hbx⟩
  have hS_sub : IsSubalgebra B S := isSubalgebra_iff.mpr fun u hu w hw ↦
    ⟨(hS_assocAb u hu w hw) ▸ S.zero_mem, bilin_sup_span_mem B (U := S)
      (fun b₁ hb₁ b₂ hb₂ ↦ (hA.isLieAbelian b₁ hb₁ b₂ hb₂) ▸ S.zero_mem)
      hAx_mem ((hB.apply_self x) ▸ S.zero_mem) hu hw⟩
  have hS_ne_A : S ≠ A := fun heq ↦
    hx_notMem (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hS_top : S = ⊤ := (hmax.2.2 S hS_sub le_sup_left).resolve_left hS_ne_A
  refine ⟨?_, fun y z ↦ hS_assocAb y (hS_top ▸ Submodule.mem_top) z (hS_top ▸ Submodule.mem_top)⟩
  have hdisj : Disjoint A (Submodule.span F {x}) := disjoint_span_of_notMem hx_notMem
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {x})
  rw [show A ⊔ Submodule.span F {x} = S from rfl, hS_top, finrank_top, hdisj.eq_bot, finrank_bot,
    add_zero, finrank_span_singleton hx_ne] at hgrass
  exact hgrass.symm

/-- Over an algebraically closed field, if a maximal subalgebra `A` of a finite-dimensional Poisson
algebra is abelian and self-normalizing, then the associative multiplication of `P` is identically
zero. -/
theorem mul_eq_zero_of_isMaximalSubalgebra_of_isAbelian_of_normalizer_eq_self
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A) (hnorm : normalizer B A = A)
    (x y : P) : x * y = 0 :=
  (codim_one_and_mul_zero_of_isMaximalSubalgebra_of_normalizer_eq_self hB hmax hA hnorm).2 x y

/-- Over an algebraically closed field, every maximal subalgebra `A` of a finite-dimensional
Poisson algebra `P` that is abelian has codimension one (`Module.finrank F A + 1 = finrank F P`). -/
theorem finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hmax : IsMaximalSubalgebra B A)
    (hA : IsAbelian B A) :
    Module.finrank F A + 1 = Module.finrank F P := by
  rcases isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra hB hmax with hI | hnorm
  · exact finrank_add_one_eq_of_isMaximalSubalgebra_of_isIdeal hB hmax hI
  · exact (codim_one_and_mul_zero_of_isMaximalSubalgebra_of_normalizer_eq_self hB hmax hA hnorm).1

/-- Over an algebraically closed field, every maximal subalgebra `A` of a finite-dimensional
Poisson algebra `P` that is abelian satisfies `Module.finrank F A = Module.finrank F P - 1`. -/
theorem finrank_eq_sub_one_of_isMaximalSubalgebra_of_isAbelian {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hmax : IsMaximalSubalgebra B A)
    (hA : IsAbelian B A) :
    Module.finrank F A = Module.finrank F P - 1 := by
  have h := finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian hB hmax hA; omega

end AlgClosedMaximal

end PoissonAlgebra

end Papers.arxiv_2405_05859
