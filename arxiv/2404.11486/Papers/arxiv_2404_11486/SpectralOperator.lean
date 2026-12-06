module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "On the non-local problem for Boussinesq type fractional equation",
   arXiv:2404.11486 (v1), https://arxiv.org/abs/2404.11486. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Order.Northcott.Enumeration

/-!
# Spectral Operator Theory and the Domain Hilbert Space

Formalizes the abstract spectral operator theory of an unbounded strictly positive self-adjoint
operator $A : D(A) \subset H \to H$ with compact inverse, the bounded inverse $(I + A)^{-1}$, the
domain Hilbert space $(D(A), \|\cdot\|_1)$, and a concrete intended-domain operator witness on
$\ell^2(\mathbb{N}, \mathbb{C})$ under standard Lean axioms for R. Ashurov, Y. Fayziev, and
M. Khudoykulova, *On the non-local problem for Boussinesq type fractional equation*
(`arXiv:2404.11486v1`).

## Main declarations

- **Standing spectral operator and eigenbasis predicates**:
  `IsPositiveUnboundedCompactInvOp`, `isPositiveUnboundedCompactInvOp_iff`, `IsEigenbasisOf`,
  `isEigenbasisOf_iff`, `fourierCoeff`, `fourierCoeff_def`, `fourierCoeff_eq_inner`.
- **Totalized operator evaluation and $(I + A)^{-1}$**:
  `applyOp`, `applyOp_of_mem`, `applyOp_zero`, `applyOp_add`, `applyOp_smul`, `invOneAddOp`,
  `invOneAddOp_def`.
- **Spectral existence theorem**:
  `not_finiteDimensional_of_isPositiveUnboundedCompactInvOp` and
  `exists_eigenbasis_of_isPositiveUnboundedCompactInvOp`, showing that every unbounded strictly
  positive self-adjoint operator $A$ with compact inverse on a complex Hilbert space $H$ forces $H$
  to be infinite-dimensional and admits an orthonormal Hilbert basis $(v_k)_{k \in \mathbb{N}}$ of
  eigenfunctions with nondecreasing positive eigenvalues $0 < \lambda_0 \le \lambda_1 \le \cdots$
  diverging to $+\infty$.
- **Spectral domain characterization and $(I + A)^{-1}$ calculus**:
  `inner_apply_basis`, `inner_applyOp_basis`, `mem_domain_iff_summable_sq`,
  `hasSum_apply_of_mem_domain`, `hasSum_applyOp_of_mem_domain`, `norm_apply_sq_eq_tsum`,
  `inner_apply_eq_tsum`, `neg_one_mem_resolventSet`, `invOneAddOp_mem_domain`,
  `invOneAddOp_add_apply_eq`, `invOneAddOp_apply_add_apply`, `invOneAddOp_apply_basis`,
  `invOneAddOp_applyOp_eq`, `hasSum_invOneAddOp_applyOp`, `zero_mem_resolventSet_of_eigenbasis`.
- **Domain Hilbert space $(D(A), \|\cdot\|_1)$**:
  `DomainSpace`, `DomainSpace.norm_def`, `DomainSpace.inner_def`, `DomainSpace.domainSpaceEquiv`,
  `DomainSpace.domainSpaceLinearIsometryEquiv`, and the `NormedAddCommGroup`,
  `InnerProductSpace ℂ`, and `CompleteSpace` instances on `DomainSpace A`.
- **Intended-domain witness on $\ell^2(\mathbb{N}, \mathbb{C})$**:
  `SeqH`, `seqHilbertBasis`, `dirichletSeqEigval`, `dirichletSeqDomain`, `dirichletSeqOp`,
  `isEigenbasisOf_dirichletSeqOp`, `isPositiveUnboundedCompactInvOp_dirichletSeqOp`,
  `dirichletSeqPhi`, `dirichletSeqPhi_mem_domain`, `dirichletSeqPhi_ne_zero`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{Eigen}`, lines 98–101): `IsPositiveUnboundedCompactInvOp`, `IsEigenbasisOf`,
    `exists_eigenbasis_of_isPositiveUnboundedCompactInvOp`, `applyOp`.
  - Section 2 (lines 191–211): `fourierCoeff`, `inner_apply_basis`, `mem_domain_iff_summable_sq`,
    `hasSum_apply_of_mem_domain`, `norm_apply_sq_eq_tsum`, `inner_apply_eq_tsum`, `DomainSpace`.
  - Section 4 (line 428): `neg_one_mem_resolventSet`, `invOneAddOp`, `invOneAddOp_apply_basis`,
    `invOneAddOp_applyOp_eq`, `hasSum_invOneAddOp_applyOp`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal InnerProductSpace LinearPMap lp

namespace Papers.arxiv_2404_11486

section SpectralOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Standing hypothesis on the abstract operator $A : D(A) \subset H \to H$: $A$ is self-adjoint,
unbounded, strictly positive on nonzero domain vectors, invertible at $0$, and has compact inverse
$-R(0, A) = A^{-1}$. -/
def IsPositiveUnboundedCompactInvOp [CompleteSpace H] (A : H →ₗ.[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧
    (¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) ∧
    (∀ x : A.domain, (x : H) ≠ 0 → 0 < (⟪(x : H), A x⟫_ℂ).re) ∧
    (0 : ℂ) ∈ A.resolventSet ∧
    IsCompactOperator (A.resolvent 0)

/-- Unfolding equivalence for `IsPositiveUnboundedCompactInvOp`. -/
@[simp, grind =]
theorem isPositiveUnboundedCompactInvOp_iff [CompleteSpace H] {A : H →ₗ.[ℂ] H} :
    IsPositiveUnboundedCompactInvOp A ↔
      IsSelfAdjoint A ∧
        (¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) ∧
        (∀ x : A.domain, (x : H) ≠ 0 → 0 < (⟪(x : H), A x⟫_ℂ).re) ∧
        (0 : ℂ) ∈ A.resolventSet ∧
        IsCompactOperator (A.resolvent 0) :=
  Iff.rfl

/-- Predicate stating that `v : HilbertBasis ℕ ℂ H` is an orthonormal eigenbasis of `A` with
strictly positive real eigenvalues `lam : ℕ → ℝ`. -/
def IsEigenbasisOf (A : H →ₗ.[ℂ] H) (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < lam k ∧ ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k

/-- Unfolding equivalence for `IsEigenbasisOf`. -/
@[simp, grind =]
theorem isEigenbasisOf_iff {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} :
    IsEigenbasisOf A v lam ↔
      ∀ k : ℕ, 0 < lam k ∧ ∃ hk : v k ∈ A.domain, A ⟨v k, hk⟩ = (lam k : ℂ) • v k :=
  Iff.rfl

/-- Coordinate of `h : H` along the $k$-th basis vector of `v : HilbertBasis ℕ ℂ H`. -/
noncomputable def fourierCoeff (v : HilbertBasis ℕ ℂ H) (h : H) (k : ℕ) : ℂ :=
  v.repr h k

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def (v : HilbertBasis ℕ ℂ H) (h : H) (k : ℕ) :
    fourierCoeff v h k = v.repr h k :=
  rfl

/-- `fourierCoeff v h k` equals the inner product `⟪v k, h⟫_ℂ`. -/
@[simp, grind =]
theorem fourierCoeff_eq_inner (v : HilbertBasis ℕ ℂ H) (h : H) (k : ℕ) :
    fourierCoeff v h k = ⟪v k, h⟫_ℂ :=
  v.repr_apply_apply h k

/-- Totalized evaluation of a partial linear operator $A : D(A) \subset H \to H$, equal to
$A \langle x, hx \rangle$ when $x \in D(A)$ and $0$ outside $D(A)$ (always used alongside explicit
`x ∈ A.domain` membership guards). -/
noncomputable def applyOp (A : H →ₗ.[ℂ] H) (x : H) : H :=
  @dite H (x ∈ A.domain) (Classical.propDecidable (x ∈ A.domain)) (fun hx ↦ A ⟨x, hx⟩) (fun _ ↦ 0)

/-- On `A.domain`, `applyOp A x` coincides with `A ⟨x, hx⟩`. -/
@[simp, grind =]
theorem applyOp_of_mem {A : H →ₗ.[ℂ] H} {x : H} (hx : x ∈ A.domain) :
    applyOp A x = A ⟨x, hx⟩ := by
  dsimp only [applyOp]; split_ifs; rfl

/-- Outside `A.domain`, `applyOp A x` evaluates to `0`. -/
theorem applyOp_of_notMem {A : H →ₗ.[ℂ] H} {x : H} (hx : x ∉ A.domain) :
    applyOp A x = 0 := by
  dsimp only [applyOp]; split_ifs; rfl

/-- `applyOp A` maps `0` to `0`. -/
@[grind =]
theorem applyOp_zero (A : H →ₗ.[ℂ] H) : applyOp A 0 = 0 := by
  rw [applyOp_of_mem A.domain.zero_mem]; exact A.map_zero

/-- `applyOp A` commutes with negation on `A.domain`. -/
theorem applyOp_neg {A : H →ₗ.[ℂ] H} {x : H} (hx : x ∈ A.domain) :
    applyOp A (-x) = -applyOp A x := by
  rw [applyOp_of_mem (A.domain.neg_mem hx), applyOp_of_mem hx]; exact A.map_neg ⟨x, hx⟩

/-- `applyOp A` is additive on vectors in `A.domain`. -/
theorem applyOp_add {A : H →ₗ.[ℂ] H} {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    applyOp A (x + y) = applyOp A x + applyOp A y := by
  rw [applyOp_of_mem (A.domain.add_mem hx hy), applyOp_of_mem hx, applyOp_of_mem hy]
  exact A.map_add ⟨x, hx⟩ ⟨y, hy⟩

/-- `applyOp A` preserves subtraction on vectors in `A.domain`. -/
theorem applyOp_sub {A : H →ₗ.[ℂ] H} {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    applyOp A (x - y) = applyOp A x - applyOp A y := by
  rw [applyOp_of_mem (A.domain.sub_mem hx hy), applyOp_of_mem hx, applyOp_of_mem hy]
  exact A.map_sub ⟨x, hx⟩ ⟨y, hy⟩

/-- `applyOp A` commutes with complex scalar multiplication on `A.domain`. -/
theorem applyOp_smul {A : H →ₗ.[ℂ] H} (c : ℂ) {x : H} (hx : x ∈ A.domain) :
    applyOp A (c • x) = c • applyOp A x := by
  rw [applyOp_of_mem (A.domain.smul_mem c hx), applyOp_of_mem hx]; exact A.map_smul c ⟨x, hx⟩

/-- Bounded inverse operator $(I + A)^{-1} = -R(-1, A) : H \toL[\mathbb{C}] H$ for an operator
$A : D(A) \subset H \to H$. -/
noncomputable def invOneAddOp (A : H →ₗ.[ℂ] H) : H →L[ℂ] H :=
  -A.resolvent (-1)

/-- Definitional unfolding of `invOneAddOp`. -/
theorem invOneAddOp_def (A : H →ₗ.[ℂ] H) :
    invOneAddOp A = -A.resolvent (-1) :=
  rfl

private lemma neg_resolvent_zero_mem_domain {A : H →ₗ.[ℂ] H} (h0 : (0 : ℂ) ∈ A.resolventSet)
    (y : H) : -A.resolvent 0 y ∈ A.domain :=
  A.domain.neg_mem (A.resolvent_mem_domain h0 y)

private lemma apply_neg_resolvent_zero {A : H →ₗ.[ℂ] H} (h0 : (0 : ℂ) ∈ A.resolventSet) (y : H) :
    A ⟨-A.resolvent 0 y, neg_resolvent_zero_mem_domain h0 y⟩ = y := by
  have hmem := A.resolvent_mem_domain h0 y
  have h := A.apply_resolvent h0 y
  simp only [zero_smul, zero_sub] at h
  have hneg : (⟨-A.resolvent 0 y, neg_resolvent_zero_mem_domain h0 y⟩ : A.domain) =
      -⟨A.resolvent 0 y, hmem⟩ := Subtype.ext rfl
  rw [hneg, A.map_neg, h, neg_neg]

private lemma neg_resolvent_zero_apply {A : H →ₗ.[ℂ] H} (h0 : (0 : ℂ) ∈ A.resolventSet)
    (x : A.domain) : -A.resolvent 0 (A x) = (x : H) := by
  have h := A.resolvent_smul_sub_apply h0 x
  simpa only [zero_smul, zero_sub, map_neg] using h

section CompleteHilbert

variable [CompleteSpace H]

/-- An unbounded self-adjoint operator on a complex Hilbert space $H$ forces $H$ to be
infinite-dimensional. -/
theorem not_finiteDimensional_of_isPositiveUnboundedCompactInvOp {A : H →ₗ.[ℂ] H}
    (hA : IsPositiveUnboundedCompactInvOp A) : ¬ FiniteDimensional ℂ H := by
  rcases hA with ⟨-, hunb, -, -, -⟩
  intro hfin
  have : FiniteDimensional ℂ A.domain := inferInstance
  let T : A.domain →L[ℂ] H := A.toFun.toContinuousLinearMap
  exact hunb ⟨‖T‖, fun x ↦ T.le_opNorm x⟩

/-- Every unbounded positive self-adjoint operator $A$ with compact inverse on a complex Hilbert
space $H$ admits an $\mathbb{N}$-indexed orthonormal eigenbasis `v` and a nondecreasing sequence
`lam : ℕ → ℝ` of strictly positive eigenvalues diverging to $+\infty$. -/
theorem exists_eigenbasis_of_isPositiveUnboundedCompactInvOp {A : H →ₗ.[ℂ] H}
    (hA : IsPositiveUnboundedCompactInvOp A) :
    ∃ (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ),
      IsEigenbasisOf A v lam ∧
        Monotone lam ∧
        Tendsto lam atTop atTop ∧
        0 < lam 0 := by
  have hinf : ¬ FiniteDimensional ℂ H := not_finiteDimensional_of_isPositiveUnboundedCompactInvOp hA
  rcases hA with ⟨hsa, -, hpos, h0, hcomp⟩
  let K : H →L[ℂ] H := -A.resolvent 0
  have hK_comp : IsCompactOperator K := hcomp.neg
  have hK_sa : IsSelfAdjoint K := (hsa.isSelfAdjoint_resolvent h0 Complex.zero_im).neg
  have hK_sym : (K : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK_sa
  have hK_ker : LinearMap.ker (K : H →ₗ[ℂ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hAy := apply_neg_resolvent_zero h0 y
    have hzero : (⟨-A.resolvent 0 y, neg_resolvent_zero_mem_domain h0 y⟩ : A.domain) = 0 :=
      Subtype.ext hy
    rw [hzero, A.map_zero] at hAy
    exact hAy.symm
  obtain ⟨s, b, nu, hb, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hK_comp hK_sym hK_ker
  have hKb : ∀ g : s, K (b g) = nu g • b g := fun g ↦ by
    have hg : K (g : H) = nu g • (g : H) := Module.End.mem_eigenspace_iff.mp (hev g).1
    have hbg : b g = (g : H) := congrFun hb g
    simpa only [hbg] using hg
  have hnu_pos : ∀ g : s, 0 < (nu g).re ∧ (nu g).im = 0 := by
    intro g
    have hbg : b g ≠ 0 := by
      intro hz
      have hn := b.orthonormal.1 g
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    have hmem_g : b g ∈ A.domain := by
      have hKg : K (b g) ∈ A.domain := neg_resolvent_zero_mem_domain h0 (b g)
      rw [hKb g] at hKg
      exact (Submodule.smul_mem_iff A.domain (hnu_ne g)).mp hKg
    have hAK : A ⟨K (b g), neg_resolvent_zero_mem_domain h0 (b g)⟩ = b g :=
      apply_neg_resolvent_zero h0 (b g)
    have hsub : (⟨K (b g), neg_resolvent_zero_mem_domain h0 (b g)⟩ : A.domain) =
        nu g • ⟨b g, hmem_g⟩ := Subtype.ext (hKb g)
    rw [hsub, A.map_smul] at hAK
    have hAb : A ⟨b g, hmem_g⟩ = (nu g)⁻¹ • b g := by
      calc A ⟨b g, hmem_g⟩
          = ((nu g)⁻¹ * nu g) • A ⟨b g, hmem_g⟩ := by
            rw [inv_mul_cancel₀ (hnu_ne g), one_smul]
        _ = (nu g)⁻¹ • (nu g • A ⟨b g, hmem_g⟩) := mul_smul _ _ _
        _ = (nu g)⁻¹ • b g := by rw [hAK]
    have hinner : ⟪b g, A ⟨b g, hmem_g⟩⟫_ℂ = (nu g)⁻¹ := by
      rw [hAb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 g]
      simp
    have hre_pos : 0 < ((nu g)⁻¹).re := by
      rw [← hinner]
      exact hpos ⟨b g, hmem_g⟩ hbg
    have him_zero : ((nu g)⁻¹).im = 0 := by
      rw [← hinner]
      exact hsa.isFormalAdjoint.im_inner_self_apply ⟨b g, hmem_g⟩
    have hnu_im : (nu g).im = 0 := by
      have hconj : starRingEnd ℂ ((nu g)⁻¹) = (nu g)⁻¹ := Complex.conj_eq_iff_im.mpr him_zero
      rw [map_inv₀] at hconj
      exact Complex.conj_eq_iff_im.mp (inv_injective hconj)
    have hnu_eq : nu g = ((nu g).re : ℂ) := Complex.ext rfl hnu_im
    have hre_inv : ((nu g)⁻¹).re = ((nu g).re)⁻¹ := by
      conv_lhs => rw [hnu_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre_inv, inv_pos] at hre_pos
    exact ⟨hre_pos, hnu_im⟩
  let kappa : s → ℝ := fun g ↦ ((nu g).re)⁻¹
  have hkappa_pos : ∀ g : s, 0 < kappa g := fun g ↦ inv_pos.mpr (hnu_pos g).1
  have hfin (R : ℝ) : {g : s | kappa g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact Set.finite_empty.subset fun g hg ↦ absurd ((hkappa_pos g).trans_le hg) hR.not_gt
    · refine (b.orthonormal.finite_setOf_le_norm_apply hK_comp (inv_pos.mpr hR)).subset
        fun g (hg : kappa g ≤ R) ↦ ?_
      rw [Set.mem_ofPred_eq, hKb g, norm_smul, b.orthonormal.1 g, mul_one]
      have hnu_eq : nu g = ((nu g).re : ℂ) := Complex.ext rfl (hnu_pos g).2
      rw [hnu_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hnu_pos g).1]
      have hinv : R⁻¹ ≤ (kappa g)⁻¹ := inv_anti₀ (hkappa_pos g) hg
      simpa [kappa] using hinv
  have : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he_mono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  let v : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hv_apply (k : ℕ) : v k = b (e k) := by
    simp only [v, HilbertBasis.coe_mk, Function.comp_apply]
  let lam : ℕ → ℝ := kappa ∘ e
  have hlam_eig : IsEigenbasisOf A v lam := by
    intro k
    have hk_pos : 0 < lam k := hkappa_pos (e k)
    refine ⟨hk_pos, ?_⟩
    have hnu_eq : nu (e k) = ((nu (e k)).re : ℂ) := Complex.ext rfl (hnu_pos (e k)).2
    have hKv : K (v k) = ((nu (e k)).re : ℂ) • v k := by
      rw [hv_apply, hKb (e k)]
      exact congrArg (· • b (e k)) hnu_eq
    have hKv_mem : K (v k) ∈ A.domain := neg_resolvent_zero_mem_domain h0 (v k)
    have hv_mem : v k ∈ A.domain := by
      rw [hKv] at hKv_mem
      have hne : ((nu (e k)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnu_pos (e k)).1.ne'
      exact (Submodule.smul_mem_iff A.domain hne).mp hKv_mem
    refine ⟨hv_mem, ?_⟩
    have hAK : A ⟨K (v k), hKv_mem⟩ = v k := apply_neg_resolvent_zero h0 (v k)
    have hsub : (⟨K (v k), hKv_mem⟩ : A.domain) = ((nu (e k)).re : ℂ) • ⟨v k, hv_mem⟩ :=
      Subtype.ext hKv
    rw [hsub, A.map_smul] at hAK
    have hne : ((nu (e k)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnu_pos (e k)).1.ne'
    calc A ⟨v k, hv_mem⟩
        = ((lam k : ℂ) * ((nu (e k)).re : ℂ)) • A ⟨v k, hv_mem⟩ := by
          dsimp only [lam, Function.comp_apply, kappa]
          rw [Complex.ofReal_inv, inv_mul_cancel₀ hne, one_smul]
      _ = (lam k : ℂ) • v k := by rw [mul_smul, hAK]
  exact ⟨v, lam, hlam_eig, he_mono,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective, hkappa_pos (e 0)⟩

/-- For a self-adjoint operator $A$ with eigenbasis $(v_k, \lambda_k)$, the Fourier coefficients of
$A h$ satisfy $\langle v_k, A h \rangle = \lambda_k \langle v_k, h \rangle$ for every
$h \in D(A)$. -/
theorem inner_apply_basis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (h : A.domain) (k : ℕ) :
    ⟪v k, A h⟫_ℂ = (lam k : ℂ) * fourierCoeff v (h : H) k := by
  obtain ⟨-, hk, hvk⟩ := heig k
  have hsym := hsa.isFormalAdjoint ⟨v k, hk⟩ h
  rw [← hsym, hvk, inner_smul_left, Complex.conj_ofReal, fourierCoeff_eq_inner]

/-- `applyOp` version of `inner_apply_basis`: for $x \in D(A)$,
$\langle v_k, \mathrm{applyOp}\,A\,x \rangle = \lambda_k \langle v_k, x \rangle$. -/
theorem inner_applyOp_basis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {x : H} (hx : x ∈ A.domain)
    (k : ℕ) :
    ⟪v k, applyOp A x⟫_ℂ = (lam k : ℂ) * fourierCoeff v x k := by
  rw [applyOp_of_mem hx]
  exact inner_apply_basis hsa heig ⟨x, hx⟩ k

/-- Spectral characterization of the domain $D(A)$: for a self-adjoint operator $A$ with
orthonormal eigenbasis $(v_k, \lambda_k)$, a vector $h \in H$ belongs to $D(A)$ if and only if
$\sum_{k=0}^\infty \lambda_k^2 |\langle v_k, h \rangle|^2 < \infty$. -/
theorem mem_domain_iff_summable_sq {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (h : H) :
    h ∈ A.domain ↔ Summable fun k : ℕ ↦ (lam k) ^ 2 * ‖fourierCoeff v h k‖ ^ 2 := by
  constructor
  · intro hh
    have hsum := v.summable_norm_sq_inner (A ⟨h, hh⟩)
    refine hsum.congr fun k ↦ ?_
    rw [inner_apply_basis hsa heig ⟨h, hh⟩ k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  · intro hsum
    have hmem_lp : Memℓp (fun k : ℕ ↦ (lam k : ℂ) * fourierCoeff v h k) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine hsum.congr fun k ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    let c : ℓ²(ℕ, ℂ) := ⟨fun k : ℕ ↦ (lam k : ℂ) * fourierCoeff v h k, hmem_lp⟩
    let w : H := v.repr.symm c
    have hw_inner : ∀ x : A.domain, ⟪w, (x : H)⟫_ℂ = ⟪h, A x⟫_ℂ := by
      intro x
      rw [← v.repr.inner_map_map w (x : H), LinearIsometryEquiv.apply_symm_apply,
        ← v.repr.inner_map_map h (A x), lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      have hcx : v.repr (A x) k = (lam k : ℂ) * fourierCoeff v (x : H) k := by
        rw [v.repr_apply_apply, inner_apply_basis hsa heig x k]
      change ⟪(lam k : ℂ) * fourierCoeff v h k, v.repr (x : H) k⟫_ℂ =
        ⟪v.repr h k, v.repr (A x) k⟫_ℂ
      rw [hcx, fourierCoeff_def, fourierCoeff_def, RCLike.inner_apply, RCLike.inner_apply,
        map_mul, Complex.conj_ofReal]
      ring
    have hh_adj : h ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists h ⟨w, hw_inner⟩
    rwa [LinearPMap.isSelfAdjoint_def.mp hsa] at hh_adj

/-- Spectral series expansion $A h = \sum_{k=0}^\infty \lambda_k \langle v_k, h \rangle v_k$ for
every $h \in D(A)$. -/
theorem hasSum_apply_of_mem_domain {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {h : H} (hh : h ∈ A.domain) :
    HasSum (fun k : ℕ ↦ ((lam k : ℂ) * fourierCoeff v h k) • v k) (A ⟨h, hh⟩) := by
  refine (v.hasSum_repr (A ⟨h, hh⟩)).congr_fun fun k ↦ ?_
  rw [v.repr_apply_apply, inner_apply_basis hsa heig ⟨h, hh⟩ k]

/-- Spectral series expansion of `applyOp A x` for $x \in D(A)$. -/
theorem hasSum_applyOp_of_mem_domain {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {x : H} (hx : x ∈ A.domain) :
    HasSum (fun k : ℕ ↦ ((lam k : ℂ) * fourierCoeff v x k) • v k) (applyOp A x) := by
  rw [applyOp_of_mem hx]
  exact hasSum_apply_of_mem_domain hsa heig hx

/-- Parseval norm-square identity $\|A h\|^2 = \sum_{k=0}^\infty \lambda_k^2 |h_k|^2$ for
$h \in D(A)$. -/
theorem norm_apply_sq_eq_tsum {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {h : H} (hh : h ∈ A.domain) :
    ‖A ⟨h, hh⟩‖ ^ 2 = ∑' k : ℕ, (lam k) ^ 2 * ‖fourierCoeff v h k‖ ^ 2 := by
  rw [← v.tsum_norm_sq_inner (A ⟨h, hh⟩)]
  refine tsum_congr fun k ↦ ?_
  rw [inner_apply_basis hsa heig ⟨h, hh⟩ k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- Parseval inner-product identity
$\langle A g, A h \rangle = \sum_{k=0}^\infty \lambda_k^2 \overline{g_k} h_k$ for
$g, h \in D(A)$. -/
theorem inner_apply_eq_tsum {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {g h : H}
    (hg : g ∈ A.domain) (hh : h ∈ A.domain) :
    ⟪A ⟨g, hg⟩, A ⟨h, hh⟩⟫_ℂ =
      ∑' k : ℕ, ((lam k : ℂ) ^ 2) * star (fourierCoeff v g k) * fourierCoeff v h k := by
  rw [← v.repr.inner_map_map (A ⟨g, hg⟩) (A ⟨h, hh⟩), lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [v.repr_apply_apply, v.repr_apply_apply, inner_apply_basis hsa heig ⟨g, hg⟩ k,
    inner_apply_basis hsa heig ⟨h, hh⟩ k, RCLike.inner_apply, starRingEnd_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  ring

/-- For a self-adjoint operator $A$ with positive eigenbasis $(v_k, \lambda_k)$, $-1$ lies in the
resolvent set of $A$. -/
theorem neg_one_mem_resolventSet {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) :
    (-1 : ℂ) ∈ A.resolventSet := by
  refine hsa.mem_resolventSet_of_norm_le zero_lt_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := v.hasSum_norm_sq_inner (x : H)
  have h2 := v.hasSum_norm_sq_inner ((-1 : ℂ) • (x : H) - A x)
  refine hasSum_le (fun k ↦ ?_) h1 h2
  have hcoord : ⟪v k, (-1 : ℂ) • (x : H) - A x⟫_ℂ =
      -((1 + (lam k : ℂ)) * ⟪v k, (x : H)⟫_ℂ) := by
    rw [inner_sub_right, inner_smul_right, inner_apply_basis hsa heig x k, fourierCoeff_eq_inner]
    ring
  rw [hcoord, norm_neg, norm_mul, mul_pow]
  have hpos : 0 < lam k := (heig k).1
  have hge : 1 ≤ ‖(1 : ℂ) + (lam k : ℂ)‖ ^ 2 := by
    have hcast : (1 : ℂ) + (lam k : ℂ) = ((1 + lam k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [sq_nonneg ‖⟪v k, (x : H)⟫_ℂ‖]

/-- `invOneAddOp` maps every vector in $H$ into $D(A)$ when $A$ is self-adjoint with positive
eigenbasis $(v_k, \lambda_k)$. -/
theorem invOneAddOp_mem_domain {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (y : H) :
    invOneAddOp A y ∈ A.domain :=
  A.domain.neg_mem (A.resolvent_mem_domain (neg_one_mem_resolventSet hsa heig) y)

/-- Right-inverse identity $(I + A)(I + A)^{-1} y = y$ for every $y \in H$. -/
theorem invOneAddOp_add_apply_eq {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (y : H) :
    invOneAddOp A y +
      A ⟨invOneAddOp A y, invOneAddOp_mem_domain hsa heig y⟩ = y := by
  have hres := neg_one_mem_resolventSet hsa heig
  have h := A.smul_sub_apply_resolvent hres y
  have hsub : (⟨invOneAddOp A y, invOneAddOp_mem_domain hsa heig y⟩ : A.domain) =
      -⟨A.resolvent (-1) y, A.resolvent_mem_domain hres y⟩ := Subtype.ext rfl
  rw [hsub, A.map_neg, invOneAddOp_def]
  change -(A.resolvent (-1) y) + -A ⟨A.resolvent (-1) y, A.resolvent_mem_domain hres y⟩ = y
  calc -(A.resolvent (-1) y) + -A ⟨A.resolvent (-1) y, A.resolvent_mem_domain hres y⟩
      = (-1 : ℂ) • A.resolvent (-1) y - A ⟨A.resolvent (-1) y, A.resolvent_mem_domain hres y⟩ := by
        rw [neg_one_smul]; abel
    _ = y := h

/-- Left-inverse identity $(I + A)^{-1}(x + A x) = x$ for every $x \in D(A)$. -/
theorem invOneAddOp_apply_add_apply {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (x : A.domain) :
    invOneAddOp A ((x : H) + A x) = (x : H) := by
  have hres := neg_one_mem_resolventSet hsa heig
  have h := A.resolvent_smul_sub_apply hres x
  have heq : (x : H) + A x = -((-1 : ℂ) • (x : H) - A x) := by rw [neg_one_smul]; abel
  rw [invOneAddOp_def, heq]
  change -(A.resolvent (-1) (-((-1 : ℂ) • (x : H) - A x))) = (x : H)
  rw [map_neg, neg_neg, h]

/-- Eigenvalue action $(I + A)^{-1} v_k = (1 + \lambda_k)^{-1} v_k$ on each basis vector $v_k$. -/
theorem invOneAddOp_apply_basis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (k : ℕ) :
    invOneAddOp A (v k) = (((1 + lam k : ℝ)⁻¹ : ℝ) : ℂ) • v k := by
  obtain ⟨hk_pos, hk_dom, hAvk⟩ := heig k
  have hsum : v k + A ⟨v k, hk_dom⟩ = ((1 + lam k : ℝ) : ℂ) • v k := by
    rw [hAvk, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  have hne : ((1 + lam k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h := invOneAddOp_apply_add_apply hsa heig ⟨v k, hk_dom⟩
  dsimp only at h
  rw [hsum, map_smul] at h
  calc invOneAddOp A (v k)
      = ((((1 + lam k : ℝ)⁻¹ : ℝ) : ℂ) * ((1 + lam k : ℝ) : ℂ)) •
          invOneAddOp A (v k) := by
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hne, one_smul]
    _ = (((1 + lam k : ℝ)⁻¹ : ℝ) : ℂ) • v k := by rw [mul_smul, h]

/-- Fourier coefficients of $(I + A)^{-1} y$ satisfy
$\langle v_k, (I + A)^{-1} y \rangle = (1 + \lambda_k)^{-1} \langle v_k, y \rangle$. -/
theorem inner_invOneAddOp_basis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (y : H) (k : ℕ) :
    ⟪v k, invOneAddOp A y⟫_ℂ = (((1 + lam k : ℝ)⁻¹ : ℝ) : ℂ) * fourierCoeff v y k := by
  have hres := neg_one_mem_resolventSet hsa heig
  have hsa_inv : IsSelfAdjoint (invOneAddOp A) := by
    rw [invOneAddOp_def]; exact (hsa.isSelfAdjoint_resolvent hres (by simp)).neg
  have hsym : ⟪invOneAddOp A (v k), y⟫_ℂ = ⟪v k, invOneAddOp A y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa_inv (v k) y
  rw [← hsym, invOneAddOp_apply_basis hsa heig k, inner_smul_left,
    Complex.conj_ofReal, fourierCoeff_eq_inner]

/-- Resolvent identity $A (I + A)^{-1} y = y - (I + A)^{-1} y$ expressed via `applyOp`. -/
theorem applyOp_invOneAddOp {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) (y : H) :
    applyOp A (invOneAddOp A y) = y - invOneAddOp A y := by
  rw [applyOp_of_mem (invOneAddOp_mem_domain hsa heig y)]
  exact eq_sub_iff_add_eq'.mpr (invOneAddOp_add_apply_eq hsa heig y)

/-- Resolvent identity $(I + A)^{-1} (A x) = x - (I + A)^{-1} x$ for $x \in D(A)$. -/
theorem invOneAddOp_applyOp_sub {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {x : H} (hx : x ∈ A.domain) :
    invOneAddOp A (applyOp A x) = x - invOneAddOp A x := by
  rw [applyOp_of_mem hx]
  have h := invOneAddOp_apply_add_apply hsa heig ⟨x, hx⟩
  dsimp only at h
  rw [map_add] at h
  exact eq_sub_iff_add_eq'.mpr h

/-- Spectral multiplier identity
$\langle v_k, (I + A)^{-1}(A x) \rangle = \frac{\lambda_k}{1 + \lambda_k} \langle v_k, x \rangle$
for every $x \in D(A)$. -/
theorem invOneAddOp_applyOp_eq {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {x : H} (hx : x ∈ A.domain)
    (k : ℕ) :
    ⟪v k, invOneAddOp A (applyOp A x)⟫_ℂ =
      ((lam k / (1 + lam k) : ℝ) : ℂ) * fourierCoeff v x k := by
  rw [inner_invOneAddOp_basis hsa heig (applyOp A x) k, fourierCoeff_eq_inner,
    inner_applyOp_basis hsa heig hx k, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- Spectral series expansion
$(I + A)^{-1}(A x) = \sum_{k=0}^\infty \frac{\lambda_k}{1 + \lambda_k} \langle v_k, x \rangle v_k$
for every $x \in D(A)$. -/
theorem hasSum_invOneAddOp_applyOp {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam) {x : H} (hx : x ∈ A.domain) :
    HasSum (fun k : ℕ ↦ (((lam k / (1 + lam k) : ℝ) : ℂ) * fourierCoeff v x k) • v k)
      (invOneAddOp A (applyOp A x)) := by
  refine (v.hasSum_repr (invOneAddOp A (applyOp A x))).congr_fun fun k ↦ ?_
  rw [v.repr_apply_apply, invOneAddOp_applyOp_eq hsa heig hx k]

/-- If $A$ is self-adjoint with eigenbasis $(v_k, \lambda_k)$ bounded below by $c > 0$, then
$0 \in \rho(A)$. -/
theorem zero_mem_resolventSet_of_eigenbasis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {c : ℝ} (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hc : 0 < c) (hlow : ∀ k : ℕ, c ≤ lam k) :
    (0 : ℂ) ∈ A.resolventSet := by
  refine hsa.mem_resolventSet_of_norm_le hc fun x ↦ ?_
  rw [zero_smul, zero_sub, norm_neg]
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, norm_apply_sq_eq_tsum hsa heig x.2]
  refine hasSum_le (fun k ↦ ?_) ((v.hasSum_norm_sq_inner (x : H)).mul_left (c ^ 2))
    (((mem_domain_iff_summable_sq hsa heig (x : H)).mp x.2).hasSum)
  rw [fourierCoeff_eq_inner]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hlow k) 2) (sq_nonneg _)

end CompleteHilbert

/-! ### Domain Hilbert Space `DomainSpace A` Equipped with the Operator Norm $\|A \cdot\|$ -/

/-- Bundled carrier for the operator domain $D(A)$ equipped with the operator norm
$\|h\|_1 = \|A h\|$ and inner product $\langle g, h \rangle_1 = \langle A g, A h \rangle$. -/
@[ext]
structure DomainSpace (A : H →ₗ.[ℂ] H) where
  /-- Underlying vector in the ambient Hilbert space $H$. -/
  val : H
  /-- Proof that `val` belongs to `A.domain`. -/
  property : val ∈ A.domain := by assumption

namespace DomainSpace

section Algebraic

variable {A : H →ₗ.[ℂ] H}

/-- Coercion from `DomainSpace A` to `A.domain`. -/
def toDomain (x : DomainSpace A) : A.domain := ⟨x.val, x.property⟩

/-- Ambient coercion of `x.toDomain` coincides with `x.val`. -/
@[simp, grind =]
theorem coe_toDomain (x : DomainSpace A) : (x.toDomain : H) = x.val := rfl

instance : Zero (DomainSpace A) := ⟨⟨0, A.domain.zero_mem⟩⟩
instance : Add (DomainSpace A) :=
  ⟨fun x y ↦ ⟨x.val + y.val, A.domain.add_mem x.property y.property⟩⟩
instance : Neg (DomainSpace A) := ⟨fun x ↦ ⟨-x.val, A.domain.neg_mem x.property⟩⟩
instance : Sub (DomainSpace A) :=
  ⟨fun x y ↦ ⟨x.val - y.val, A.domain.sub_mem x.property y.property⟩⟩
instance : SMul ℕ (DomainSpace A) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.property⟩⟩
instance : SMul ℤ (DomainSpace A) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.property⟩⟩
noncomputable instance : SMul ℝ (DomainSpace A) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_of_tower_mem _ r x.property⟩⟩
instance : SMul ℂ (DomainSpace A) := ⟨fun c x ↦ ⟨c • x.val, A.domain.smul_mem c x.property⟩⟩

@[simp, grind =] theorem val_zero : (0 : DomainSpace A).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : DomainSpace A) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : DomainSpace A) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : DomainSpace A) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : DomainSpace A) : (n • x).val = n • x.val := rfl
@[simp, grind =] theorem val_zsmul (n : ℤ) (x : DomainSpace A) : (n • x).val = n • x.val := rfl
@[simp, grind =] theorem val_real_smul (r : ℝ) (x : DomainSpace A) : (r • x).val = r • x.val := rfl
@[simp, grind =] theorem val_smul (c : ℂ) (x : DomainSpace A) : (c • x).val = c • x.val := rfl

instance : AddCommGroup (DomainSpace A) :=
  Function.Injective.addCommGroup DomainSpace.val (fun _ _ h ↦ DomainSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (DomainSpace A) where
  one_smul x := DomainSpace.ext (one_smul ℂ x.val)
  mul_smul c d x := DomainSpace.ext (mul_smul c d x.val)
  smul_zero c := DomainSpace.ext (smul_zero c)
  smul_add c x y := DomainSpace.ext (smul_add c x.val y.val)
  add_smul c d x := DomainSpace.ext (add_smul c d x.val)
  zero_smul x := DomainSpace.ext (zero_smul ℂ x.val)

noncomputable instance : Module ℝ (DomainSpace A) where
  one_smul x := DomainSpace.ext (one_smul ℝ x.val)
  mul_smul c d x := DomainSpace.ext (mul_smul c d x.val)
  smul_zero c := DomainSpace.ext (smul_zero c)
  smul_add c x y := DomainSpace.ext (smul_add c x.val y.val)
  add_smul c d x := DomainSpace.ext (add_smul c d x.val)
  zero_smul x := DomainSpace.ext (zero_smul ℝ x.val)

instance : IsScalarTower ℝ ℂ (DomainSpace A) where
  smul_assoc r c x := DomainSpace.ext (smul_assoc r c x.val)

end Algebraic

section HilbertInstances

variable {A : H →ₗ.[ℂ] H}

/-- Inner-product core on `DomainSpace A` when `0 ∈ A.resolventSet`. -/
@[instance_reducible]
noncomputable def innerProductCore [h0 : Fact ((0 : ℂ) ∈ A.resolventSet)] :
    InnerProductSpace.Core ℂ (DomainSpace A) where
  inner x y := ⟪A x.toDomain, A y.toDomain⟫_ℂ
  conj_inner_symm x y := inner_conj_symm (A x.toDomain) (A y.toDomain)
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by
    change ⟪A (x.toDomain + y.toDomain), A z.toDomain⟫_ℂ = _
    rw [A.map_add, inner_add_left]
  smul_left x y c := by
    change ⟪A (c • x.toDomain), A y.toDomain⟫_ℂ = _
    rw [A.map_smul, inner_smul_left]
  definite x hx := by
    have hAx : A x.toDomain = 0 := inner_self_eq_zero.mp hx
    have hval := neg_resolvent_zero_apply h0.out x.toDomain
    rw [hAx, map_zero, neg_zero] at hval
    exact DomainSpace.ext hval.symm

noncomputable instance instNormedAddCommGroup [Fact ((0 : ℂ) ∈ A.resolventSet)] :
    NormedAddCommGroup (DomainSpace A) :=
  (innerProductCore (A := A)).toNormedAddCommGroup

/-- The norm on `DomainSpace A` equals `‖A ⟨x.val, x.property⟩‖`. -/
@[simp, grind =]
theorem norm_def [Fact ((0 : ℂ) ∈ A.resolventSet)] (x : DomainSpace A) :
    ‖x‖ = ‖A ⟨x.val, x.property⟩‖ := by
  change √(RCLike.re ⟪A x.toDomain, A x.toDomain⟫_ℂ) = ‖A x.toDomain‖
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

noncomputable instance instInnerProductSpace [Fact ((0 : ℂ) ∈ A.resolventSet)] :
    InnerProductSpace ℂ (DomainSpace A) :=
  InnerProductSpace.ofCore (innerProductCore (A := A)).toCore

/-- The inner product on `DomainSpace A` equals
`⟪A ⟨x.val, x.property⟩, A ⟨y.val, y.property⟩⟫_ℂ`. -/
@[simp, grind =]
theorem inner_def [Fact ((0 : ℂ) ∈ A.resolventSet)] (x y : DomainSpace A) :
    ⟪x, y⟫_ℂ = ⟪A ⟨x.val, x.property⟩, A ⟨y.val, y.property⟩⟫_ℂ := rfl

/-- Linear equivalence `DomainSpace A ≃ₗ[ℂ] H` given by `x ↦ A x` when `0 ∈ A.resolventSet`, with
inverse `y ↦ -A.resolvent 0 y`. -/
noncomputable def domainSpaceEquiv (A : H →ₗ.[ℂ] H) [h0 : Fact ((0 : ℂ) ∈ A.resolventSet)] :
    DomainSpace A ≃ₗ[ℂ] H where
  toFun x := A x.toDomain
  map_add' x y := A.map_add x.toDomain y.toDomain
  map_smul' c x := A.map_smul c x.toDomain
  invFun y := ⟨-A.resolvent 0 y, by exact neg_resolvent_zero_mem_domain h0.out y⟩
  left_inv x := by exact DomainSpace.ext (neg_resolvent_zero_apply h0.out x.toDomain)
  right_inv y := by exact apply_neg_resolvent_zero h0.out y

/-- Evaluation of `domainSpaceEquiv A` at `x`. -/
@[simp, grind =]
theorem domainSpaceEquiv_apply [Fact ((0 : ℂ) ∈ A.resolventSet)] (x : DomainSpace A) :
    domainSpaceEquiv A x = A ⟨x.val, x.property⟩ := rfl

/-- Underlying vector of `(domainSpaceEquiv A).symm y`. -/
@[simp, grind =]
theorem domainSpaceEquiv_symm_val [Fact ((0 : ℂ) ∈ A.resolventSet)] (y : H) :
    ((domainSpaceEquiv A).symm y).val = -A.resolvent 0 y := rfl

/-- Linear isometric equivalence `DomainSpace A ≃ₗᵢ[ℂ] H` induced by `A`. -/
noncomputable def domainSpaceLinearIsometryEquiv (A : H →ₗ.[ℂ] H)
    [Fact ((0 : ℂ) ∈ A.resolventSet)] :
    DomainSpace A ≃ₗᵢ[ℂ] H where
  toLinearEquiv := domainSpaceEquiv A
  norm_map' x := (norm_def x).symm

@[simp, grind =]
theorem domainSpaceLinearIsometryEquiv_apply [Fact ((0 : ℂ) ∈ A.resolventSet)]
    (x : DomainSpace A) :
    domainSpaceLinearIsometryEquiv A x = A ⟨x.val, x.property⟩ := rfl

@[simp, grind =]
theorem domainSpaceLinearIsometryEquiv_symm_val [Fact ((0 : ℂ) ∈ A.resolventSet)] (y : H) :
    ((domainSpaceLinearIsometryEquiv A).symm y).val = -A.resolvent 0 y := rfl

instance instCompleteSpace [CompleteSpace H] [Fact ((0 : ℂ) ∈ A.resolventSet)] :
    CompleteSpace (DomainSpace A) := by
  let e := domainSpaceLinearIsometryEquiv A
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

end HilbertInstances

end DomainSpace

end SpectralOperator

/-! ### Intended-Domain Witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section Witness

/-- Standard sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev SeqH : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Orthonormal coordinate basis of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def seqHilbertBasis : HilbertBasis ℕ ℂ SeqH :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SeqH)

/-- Coordinate basis vector `seqHilbertBasis k` equals `lp.single 2 k 1`. -/
@[simp, grind =]
theorem seqHilbertBasis_apply (k : ℕ) :
    seqHilbertBasis k = lp.single 2 k (1 : ℂ) := by
  rw [seqHilbertBasis, ← HilbertBasis.repr_symm_single]
  rfl

/-- Discrete Dirichlet-Laplacian eigenvalue sequence $\lambda_k = (k + 1)^2$ on $\mathbb{N}$. -/
def dirichletSeqEigval (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2

/-- Evaluation of `dirichletSeqEigval` at `k`. -/
@[simp, grind =]
theorem dirichletSeqEigval_apply (k : ℕ) :
    dirichletSeqEigval k = ((k + 1 : ℕ) : ℝ) ^ 2 := rfl

private lemma dirichletSeqEigval_pos (k : ℕ) : 0 < dirichletSeqEigval k := by
  rw [dirichletSeqEigval_apply]; positivity

private lemma one_le_dirichletSeqEigval (k : ℕ) : 1 ≤ dirichletSeqEigval k := by
  rw [dirichletSeqEigval_apply]
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith

/-- Domain submodule of `dirichletSeqOp` in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def dirichletSeqDomain : Submodule ℂ SeqH where
  carrier := {x : SeqH | Summable fun k : ℕ ↦ (dirichletSeqEigval k) ^ 2 * ‖x k‖ ^ 2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((hx.mul_left 2).add (hy.mul_left 2))
    simp only [lp.coeFn_add, Pi.add_apply]
    have hnorm : ‖x k + y k‖ ^ 2 ≤ 2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2 := by
      have h1 : ‖x k + y k‖ ≤ ‖x k‖ + ‖y k‖ := norm_add_le _ _
      nlinarith [norm_nonneg (x k + y k), sq_nonneg (‖x k‖ - ‖y k‖)]
    nlinarith [sq_nonneg (dirichletSeqEigval k)]
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    refine (hx.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring

private lemma memℓp_dirichletSeq_mul {x : SeqH} (hx : x ∈ dirichletSeqDomain) :
    Memℓp (fun k : ℕ ↦ (dirichletSeqEigval k : ℂ) * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine hx.congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- Unbounded positive self-adjoint discrete Dirichlet operator on $\ell^2(\mathbb{N}, \mathbb{C})$
with compact inverse and eigenvalues $\lambda_k = (k + 1)^2$. -/
noncomputable def dirichletSeqOp : SeqH →ₗ.[ℂ] SeqH where
  domain := dirichletSeqDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun k : ℕ ↦ (dirichletSeqEigval k : ℂ) * (x : SeqH) k,
        by exact memℓp_dirichletSeq_mul x.2⟩
      map_add' := fun x y ↦ by
        ext k
        change (dirichletSeqEigval k : ℂ) * ((x : SeqH) k + (y : SeqH) k) =
          (dirichletSeqEigval k : ℂ) * (x : SeqH) k + (dirichletSeqEigval k : ℂ) * (y : SeqH) k
        rw [mul_add]
      map_smul' := fun c x ↦ by
        ext k
        change (dirichletSeqEigval k : ℂ) * (c * (x : SeqH) k) =
          c * ((dirichletSeqEigval k : ℂ) * (x : SeqH) k)
        ring }

/-- Domain of `dirichletSeqOp` equals `dirichletSeqDomain`. -/
@[simp, grind =]
theorem dirichletSeqOp_domain : dirichletSeqOp.domain = dirichletSeqDomain := rfl

/-- Coordinatewise action of `dirichletSeqOp`. -/
@[simp, grind =]
theorem dirichletSeqOp_apply (x : dirichletSeqOp.domain) (k : ℕ) :
    dirichletSeqOp x k = (dirichletSeqEigval k : ℂ) * (x : SeqH) k := rfl

private lemma single_mem_dirichletSeqDomain (k : ℕ) (a : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 k a ∈ dirichletSeqDomain := by
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hjk : j ≠ k := Finset.mem_singleton.not.mp hj
  simp [lp.single_apply, Pi.single_eq_of_ne hjk]

private lemma dirichletSeqOp_single (k : ℕ) :
    dirichletSeqOp ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ),
      single_mem_dirichletSeqDomain k 1⟩ =
      (dirichletSeqEigval k : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by
  ext j
  rw [dirichletSeqOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp [lp.single_apply]
  · simp [lp.single_apply, Pi.single_eq_of_ne hjk]

/-- `seqHilbertBasis` is an orthonormal eigenbasis of `dirichletSeqOp` with eigenvalues
`dirichletSeqEigval k = (k + 1) ^ 2`. -/
theorem isEigenbasisOf_dirichletSeqOp :
    IsEigenbasisOf dirichletSeqOp seqHilbertBasis dirichletSeqEigval := by
  intro k
  refine ⟨dirichletSeqEigval_pos k, ?_⟩
  rw [seqHilbertBasis_apply]
  exact ⟨single_mem_dirichletSeqDomain k 1, dirichletSeqOp_single k⟩

private lemma dense_dirichletSeqDomain : Dense (dirichletSeqOp.domain : Set SeqH) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
    (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun k _ ↦ single_mem_dirichletSeqDomain k (x k)

private lemma isSelfAdjoint_dirichletSeqOp : IsSelfAdjoint dirichletSeqOp := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hsym : dirichletSeqOp.IsFormalAdjoint dirichletSeqOp := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [dirichletSeqOp_apply, dirichletSeqOp_apply, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    ring
  refine le_antisymm ?_ (hsym.le_adjoint dense_dirichletSeqDomain)
  refine LinearPMap.le_of_eqLocus_ge fun g hg ↦ ?_
  let w : SeqH := dirichletSeqOp.adjoint ⟨g, hg⟩
  have hcoord : ∀ k : ℕ, w k = (dirichletSeqEigval k : ℂ) * g k := by
    intro k
    have hpair := LinearPMap.adjoint_isFormalAdjoint dense_dirichletSeqDomain ⟨g, hg⟩
      ⟨lp.single 2 k 1, single_mem_dirichletSeqDomain k 1⟩
    rw [dirichletSeqOp_single k, inner_smul_right, lp.inner_single_right, lp.inner_single_right,
      RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul] at hpair
    have hconj := congrArg (starRingEnd ℂ) hpair
    simpa only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] using hconj
  have hg_dom : g ∈ dirichletSeqOp.domain := by
    change Summable fun k : ℕ ↦ (dirichletSeqEigval k) ^ 2 * ‖g k‖ ^ 2
    have hw_sum : Summable fun k : ℕ ↦ ‖w k‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine hw_sum.congr fun k ↦ ?_
    rw [hcoord k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hg, hg_dom, ?_⟩
  ext k
  exact hcoord k

/-- Non-vacuity witness: `dirichletSeqOp` on $\ell^2(\mathbb{N}, \mathbb{C})$ satisfies all
standing assumptions of `IsPositiveUnboundedCompactInvOp`. -/
theorem isPositiveUnboundedCompactInvOp_dirichletSeqOp :
    IsPositiveUnboundedCompactInvOp dirichletSeqOp := by
  have hsa := isSelfAdjoint_dirichletSeqOp
  have heig := isEigenbasisOf_dirichletSeqOp
  have h0 : (0 : ℂ) ∈ dirichletSeqOp.resolventSet :=
    zero_mem_resolventSet_of_eigenbasis hsa heig zero_lt_one one_le_dirichletSeqEigval
  refine ⟨hsa, ?_, ?_, h0, ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    let ek : dirichletSeqOp.domain := ⟨lp.single 2 k 1, single_mem_dirichletSeqDomain k 1⟩
    have hbound := hC ek
    have hnorm_ek : ‖(ek : SeqH)‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)‖ = 1
      rw [lp.norm_single (by norm_num), norm_one]
    have hAek : dirichletSeqOp ek = (dirichletSeqEigval k : ℂ) •
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := dirichletSeqOp_single k
    have hnorm_Aek : ‖dirichletSeqOp ek‖ = dirichletSeqEigval k := by
      rw [hAek, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dirichletSeqEigval_pos k)]
    rw [hnorm_Aek, hnorm_ek, mul_one] at hbound
    have hk1 : (k : ℝ) < dirichletSeqEigval k := by
      rw [dirichletSeqEigval_apply]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      nlinarith
    linarith [lt_of_le_of_lt (le_max_left C 0) hk]
  · intro x hx
    have hnorm_pos : 0 < ‖(x : SeqH)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hle : ‖(x : SeqH)‖ ^ 2 ≤ (⟪(x : SeqH), dirichletSeqOp x⟫_ℂ).re := by
      have hsum_inner : HasSum (fun k : ℕ ↦ (⟪(x : SeqH) k, dirichletSeqOp x k⟫_ℂ).re)
          (⟪(x : SeqH), dirichletSeqOp x⟫_ℂ).re := by
        simpa using (lp.hasSum_inner (x : SeqH) (dirichletSeqOp x)).mapL Complex.reCLM
      refine hasSum_le (fun k ↦ ?_) (seqHilbertBasis.hasSum_norm_sq_inner (x : SeqH)) hsum_inner
      rw [seqHilbertBasis_apply, lp.inner_single_left, RCLike.inner_apply, starRingEnd_apply,
        star_one, mul_one, dirichletSeqOp_apply, RCLike.inner_apply]
      have hterm : ((dirichletSeqEigval k : ℂ) * (x : SeqH) k *
          (starRingEnd ℂ) ((x : SeqH) k)).re = dirichletSeqEigval k * ‖(x : SeqH) k‖ ^ 2 := by
        rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      change ‖(x : SeqH) k‖ ^ 2 ≤
        ((dirichletSeqEigval k : ℂ) * (x : SeqH) k * (starRingEnd ℂ) ((x : SeqH) k)).re
      rw [hterm]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_dirichletSeqEigval k)
    exact hnorm_pos.trans_le hle
  · let d : ℓ^∞(ℕ, ℂ) :=
      ⟨fun k : ℕ ↦ -((dirichletSeqEigval k : ℂ)⁻¹), memℓp_infty ⟨1, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (dirichletSeqEigval_pos k)]
        exact inv_le_one_of_one_le₀ (one_le_dirichletSeqEigval k)⟩⟩
    have hd_eq : dirichletSeqOp.resolvent 0 = lp.diagonalCLM (p := 2) d := by
      ext y k
      have hinv := congrArg (fun u : SeqH ↦ u k)
        (dirichletSeqOp.smul_sub_apply_resolvent h0 y)
      simp only [zero_smul, zero_sub, lp.coeFn_neg, Pi.neg_apply, dirichletSeqOp_apply] at hinv
      have hne : (dirichletSeqEigval k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (dirichletSeqEigval_pos k).ne'
      rw [lp.diagonalCLM_apply]
      change _ = -((dirichletSeqEigval k : ℂ)⁻¹) * y k
      rw [← hinv]
      field_simp [hne]
    rw [hd_eq]
    refine lp.isCompactOperator_diagonalCLM (p := 2) d ?_
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    change ‖-((dirichletSeqEigval k : ℂ)⁻¹)‖ ≤ 1 / ((k : ℝ) + 1)
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (dirichletSeqEigval_pos k), one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [dirichletSeqEigval_apply]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Explicit nonzero domain vector witness $\varphi = e_0 \in D(A) \subset \ell^2(\mathbb{N},
\mathbb{C})$ for `dirichletSeqOp`. -/
noncomputable def dirichletSeqPhi : SeqH := seqHilbertBasis 0

/-- Definitional unfolding of `dirichletSeqPhi`. -/
theorem dirichletSeqPhi_def : dirichletSeqPhi = seqHilbertBasis 0 := rfl

/-- `dirichletSeqPhi` belongs to the domain of `dirichletSeqOp`. -/
theorem dirichletSeqPhi_mem_domain : dirichletSeqPhi ∈ dirichletSeqOp.domain := by
  rw [dirichletSeqPhi_def, seqHilbertBasis_apply, dirichletSeqOp_domain]
  exact single_mem_dirichletSeqDomain 0 1

/-- `dirichletSeqPhi` is nonzero in `SeqH`. -/
theorem dirichletSeqPhi_ne_zero : dirichletSeqPhi ≠ 0 := by
  intro hz
  have hn : ‖dirichletSeqPhi‖ = 1 := by
    rw [dirichletSeqPhi_def]
    exact seqHilbertBasis.orthonormal.1 0
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end Witness

end Papers.arxiv_2404_11486
