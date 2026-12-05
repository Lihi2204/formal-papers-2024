module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2409_09017.CentralSeries
public import Papers.arxiv_2409_09017.QuadraticNilpotent

/-!
# Realization of Nilpotent Quadratic Lie Algebras as Abelian Extensions

This module formalizes the second assertion of Proposition 2.1 of
R. García-Delgado, *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`): every
finite-dimensional nilpotent non-abelian quadratic Lie algebra `(L, B)` over a field `𝔽` of
characteristic `≠ 2` is isometrically isomorphic to a split abelian extension
`H(λ, μ, φ, ad_H^*)` on `H ⊕ A ⊕ H*` equipped with `extLieBilinForm hcoc B_A`, mapping the
canonical ideals `i(L)` and `J(L)` onto `H*` and `A ⊕ H*` respectively.

## Main declarations

* `Papers.arxiv_2409_09017.exists_isCompl_totallyIsotropic`: existence of a totally isotropic
  complement `H ≤ W` for a self-orthogonal totally isotropic subspace `I ≤ W` in a
  finite-dimensional non-degenerate symmetric bilinear space `(W, B_W)` over a field with `2 ≠ 0`.
* `Papers.arxiv_2409_09017.exists_abelianExt_isometric_of_isNilpotent`: Proposition 2.1
  (structure theorem for nilpotent quadratic Lie algebras).

## Source correspondence

* Section 2, equations `\eqref{definicion de phi}`, `\eqref{B1}`, `\eqref{B2}`, and
  Proposition 2.1: `exists_isCompl_totallyIsotropic`,
  `exists_abelianExt_isometric_of_isNilpotent`.

## Formalization Notes

* Uses the symmetric pairing `α(y) + β(x) + B_A(u, v)` from `\eqref{B2}` rather than the
  printed `α(x) + β(x) + B_𝔞(u, v)` in `\eqref{metrica X}`. See `Errata.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open LieAlgebra LieSubmodule
open Module (Dual)

section WittComplement

variable {𝔽 W : Type*} [Field 𝔽] [NeZero (2 : 𝔽)] [AddCommGroup W] [Module 𝔽 W]

/-- A subspace `U ≤ W` is totally isotropic for `B` if `B u v = 0` for all `u, v ∈ U`. -/
def IsTotallyIsotropic (B : LinearMap.BilinForm 𝔽 W) (U : Submodule 𝔽 W) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, B u v = 0

/-- In a finite-dimensional non-degenerate symmetric bilinear space `(W, B)` over a field of
characteristic `≠ 2`, any self-orthogonal totally isotropic subspace `I` (`B.orthogonal I = I`)
admits a totally isotropic complementary subspace `H` (`IsCompl H I`). -/
theorem exists_isCompl_totallyIsotropic [FiniteDimensional 𝔽 W]
    (B : LinearMap.BilinForm 𝔽 W) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (I : Submodule 𝔽 W) (hI_iso : IsTotallyIsotropic B I)
    (hI_orth : B.orthogonal I = I) :
    ∃ H : Submodule 𝔽 W, IsCompl H I ∧ IsTotallyIsotropic B H := by
  suffices h : ∀ (n : ℕ) (W₀ : Type _) [AddCommGroup W₀] [Module 𝔽 W₀] [FiniteDimensional 𝔽 W₀]
      (B₀ : LinearMap.BilinForm 𝔽 W₀), B₀.Nondegenerate → B₀.IsSymm →
      ∀ (I₀ : Submodule 𝔽 W₀), Module.finrank 𝔽 I₀ = n →
      IsTotallyIsotropic B₀ I₀ → B₀.orthogonal I₀ = I₀ →
      ∃ H₀ : Submodule 𝔽 W₀, IsCompl H₀ I₀ ∧ IsTotallyIsotropic B₀ H₀ from
    h (Module.finrank 𝔽 I) W B hB hsymm I rfl hI_iso hI_orth
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W₀ _ _ _ B₀ hB₀ hsymm₀ I₀ hn hI₀_iso hI₀_orth
    by_cases hI₀_bot : I₀ = ⊥
    · subst hI₀_bot
      have htop : (⊥ : Submodule 𝔽 W₀) = ⊤ := by
        rw [← hI₀_orth]
        ext x
        simp
      refine ⟨⊥, ?_, fun _ hx _ _ ↦ by rw [Submodule.mem_bot] at hx; simp [hx]⟩
      conv_rhs => rw [htop]
      exact isCompl_bot_top
    · obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_bot
      have hv_not_orth : ¬ ∀ w : W₀, B₀ v w = 0 := fun hall ↦ hv0 (hB₀.1 v hall)
      push Not at hv_not_orth
      obtain ⟨w₀, hvw₀⟩ := hv_not_orth
      let w₁ : W₀ := (B₀ v w₀)⁻¹ • w₀
      have hvw₁ : B₀ v w₁ = 1 := by
        simp [w₁, map_smul, inv_mul_cancel₀ hvw₀]
      let c : 𝔽 := (2 : 𝔽)⁻¹ * B₀ w₁ w₁
      let w : W₀ := w₁ - c • v
      have hvw : B₀ v w = 1 := by
        simp [w, map_sub, map_smul, hvw₁, hI₀_iso v hvI v hvI]
      have hwv : B₀ w v = 1 := (hsymm₀.eq w v).trans hvw
      have hww : B₀ w w = 0 := by
        have h1 : B₀ w w = B₀ w₁ w₁ - c * B₀ w₁ v - (c * B₀ v w₁ - c * (c * B₀ v v)) := by
          simp [w, map_smul, sub_eq_add_neg]; ring
        rw [h1, hvw₁, (hsymm₀.eq w₁ v).trans hvw₁, hI₀_iso v hvI v hvI]
        have h2 : (2 : 𝔽) ≠ 0 := NeZero.ne (2 : 𝔽)
        dsimp [c]
        field_simp
        ring
      let P : Submodule 𝔽 W₀ := Submodule.span 𝔽 ({v, w} : Set W₀)
      have hP_nd : (B₀.restrict P).Nondegenerate := by
        refine ⟨fun ⟨x, hx⟩ hxp ↦ ?_, fun ⟨y, hy⟩ hyp ↦ ?_⟩
        · rw [Submodule.mem_span_pair] at hx
          obtain ⟨a, b, rfl⟩ := hx
          have h1 : B₀ (a • v + b • w) v = 0 := hxp ⟨v, Submodule.subset_span (by simp)⟩
          have h2 : B₀ (a • v + b • w) w = 0 := hxp ⟨w, Submodule.subset_span (by simp)⟩
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hI₀_iso v hvI v hvI, hwv, hvw, hww, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          subst h1; subst h2
          simp
        · rw [Submodule.mem_span_pair] at hy
          obtain ⟨a, b, rfl⟩ := hy
          have h1 : B₀ v (a • v + b • w) = 0 := hyp ⟨v, Submodule.subset_span (by simp)⟩
          have h2 : B₀ w (a • v + b • w) = 0 := hyp ⟨w, Submodule.subset_span (by simp)⟩
          simp only [map_add, map_smul, smul_eq_mul,
            hI₀_iso v hvI v hvI, hwv, hvw, hww, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          subst h1; subst h2
          simp
      have hP_compl : IsCompl P (B₀.orthogonal P) :=
        LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hsymm₀.isRefl hP_nd
      let W' := B₀.orthogonal P
      let B' : LinearMap.BilinForm 𝔽 W' := B₀.restrict W'
      have hB'_nd : B'.Nondegenerate := by
        rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hsymm₀.isRefl]
        have horthP : B₀.orthogonal W' = P :=
          LinearMap.BilinForm.orthogonal_orthogonal hB₀ hsymm₀.isRefl (W := P)
        rw [horthP]
        exact hP_compl.symm
      have hB'_symm : B'.IsSymm := ⟨fun x y ↦ hsymm₀.eq x.1 y.1⟩
      let I' : Submodule 𝔽 W' := I₀.comap W'.subtype
      have hI'_iso : IsTotallyIsotropic B' I' := fun x hx y hy ↦ hI₀_iso x.1 hx y.1 hy
      have hI'_orth : B'.orthogonal I' = I' := by
        ext ⟨u, huW'⟩
        simp only [LinearMap.BilinForm.mem_orthogonal_iff,
          I', Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · intro hu
          have huI₀ : u ∈ B₀.orthogonal I₀ := by
            rw [LinearMap.BilinForm.mem_orthogonal_iff]
            intro z hz
            let z' : W₀ := z - B₀ w z • v
            have hz'I : z' ∈ I₀ := sub_mem hz (Submodule.smul_mem _ _ hvI)
            have hz'W' : z' ∈ W' := by
              rw [LinearMap.BilinForm.mem_orthogonal_iff]
              intro p hp
              rw [Submodule.mem_span_pair] at hp
              obtain ⟨a, b, rfl⟩ := hp
              have hvp : B₀ v z' = 0 := by
                simp [z', map_sub, map_smul, hI₀_iso v hvI z hz, hI₀_iso v hvI v hvI]
              have hwp : B₀ w z' = 0 := by
                simp [z', map_sub, map_smul, hwv]
              simp [map_add, map_smul, hvp, hwp]
            have h0 : B₀ z' u = 0 := hu ⟨z', hz'W'⟩ hz'I
            have huv : B₀ u v = 0 := by
              have h := LinearMap.BilinForm.mem_orthogonal_iff.mp huW' v
                (Submodule.subset_span (by simp))
              exact (hsymm₀.eq u v).trans h
            have hvu : B₀ v u = 0 := (hsymm₀.eq v u).trans huv
            simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, hvu, mul_zero, sub_zero] at h0
            exact h0
          rwa [hI₀_orth] at huI₀
        · intro huI y hyI
          exact hI₀_iso y.1 hyI u huI
      have hv_not_W' : v ∉ W' := by
        intro hvW'
        have h := LinearMap.BilinForm.mem_orthogonal_iff.mp hvW' w
          (Submodule.subset_span (by simp))
        rw [hwv] at h
        exact one_ne_zero h
      have hI'_map_lt : I'.map W'.subtype < I₀ := by
        rw [lt_iff_le_and_ne]
        refine ⟨Submodule.map_comap_le _ _, fun heq ↦ hv_not_W' ?_⟩
        have hv_mem : v ∈ I'.map W'.subtype := heq.symm ▸ hvI
        rw [Submodule.mem_map] at hv_mem
        rcases hv_mem with ⟨y, _, hy_eq⟩
        exact hy_eq ▸ y.2
      have hm_lt : Module.finrank 𝔽 I' < n := by
        rw [← hn]
        calc Module.finrank 𝔽 I'
            = Module.finrank 𝔽 (I'.map W'.subtype) :=
              (Submodule.equivMapOfInjective W'.subtype
                (Submodule.injective_subtype W') I').finrank_eq
          _ < Module.finrank 𝔽 I₀ := Submodule.finrank_lt_finrank_of_lt hI'_map_lt
      obtain ⟨H', hH'_compl, hH'_iso⟩ := ih (Module.finrank 𝔽 I') hm_lt W' B' hB'_nd hB'_symm
        I' rfl hI'_iso hI'_orth
      let H : Submodule 𝔽 W₀ := Submodule.span 𝔽 ({w} : Set W₀) ⊔ H'.map W'.subtype
      refine ⟨H, ?_, ?_⟩
      · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · intro x hxH hxI
          rw [Submodule.mem_sup] at hxH
          obtain ⟨_, hw_mem, _, ⟨⟨h', hh'H', rfl⟩, rfl⟩⟩ := hxH
          rw [Submodule.mem_span_singleton] at hw_mem
          obtain ⟨a, rfl⟩ := hw_mem
          have hvx : B₀ v (a • w + h') = 0 := hI₀_iso v hvI _ hxI
          have hvh' : B₀ v h' = 0 :=
            LinearMap.BilinForm.mem_orthogonal_iff.mp h'.2 v (Submodule.subset_span (by simp))
          simp only [map_add, map_smul, smul_eq_mul, hvw, mul_one, hvh', add_zero] at hvx
          subst hvx
          simp only [zero_smul, zero_add] at hxI ⊢
          have hh'I' : (⟨h', h'.2⟩ : W') ∈ I' := hxI
          have hh'0 : (⟨h', h'.2⟩ : W') = 0 :=
            Submodule.disjoint_def.mp hH'_compl.disjoint _ hh'H' hh'I'
          exact congrArg Subtype.val hh'0
        · rw [eq_top_iff]
          intro x _
          have hxP : x ∈ P ⊔ W' := by
            rw [hP_compl.codisjoint.eq_top]
            trivial
          rw [Submodule.mem_sup] at hxP
          obtain ⟨p, hpP, w', hw'W', rfl⟩ := hxP
          rw [Submodule.mem_span_pair] at hpP
          obtain ⟨a, b, rfl⟩ := hpP
          have hw'HW' : (⟨w', hw'W'⟩ : W') ∈ H' ⊔ I' := by
            rw [hH'_compl.codisjoint.eq_top]
            trivial
          rw [Submodule.mem_sup] at hw'HW'
          obtain ⟨h', hh'H', i', hi'I', hsum⟩ := hw'HW'
          have hw'_eq : w' = h'.1 + i'.1 := (congrArg Subtype.val hsum).symm
          rw [hw'_eq]
          have hmemH : b • w + h'.1 ∈ H :=
            Submodule.add_mem_sup (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self w))
              ⟨h', hh'H', rfl⟩
          have hmemI : a • v + i'.1 ∈ I₀ :=
            add_mem (Submodule.smul_mem _ a hvI) hi'I'
          have hrearr : a • v + b • w + (h'.1 + i'.1) = (b • w + h'.1) + (a • v + i'.1) := by
            abel
          rw [hrearr]
          exact Submodule.add_mem_sup hmemH hmemI
      · intro x hx y hy
        rw [Submodule.mem_sup] at hx hy
        obtain ⟨_, hx1, _, ⟨⟨h₁, _, rfl⟩, rfl⟩⟩ := hx
        obtain ⟨_, hy1, _, ⟨⟨h₂, _, rfl⟩, rfl⟩⟩ := hy
        rw [Submodule.mem_span_singleton] at hx1 hy1
        obtain ⟨a, rfl⟩ := hx1
        obtain ⟨b, rfl⟩ := hy1
        have hwh₂ : B₀ w h₂.1 = 0 :=
          LinearMap.BilinForm.mem_orthogonal_iff.mp h₂.2 w (Submodule.subset_span (by simp))
        have hh₁w : B₀ h₁.1 w = 0 :=
          (hsymm₀.eq h₁.1 w).trans
            (LinearMap.BilinForm.mem_orthogonal_iff.mp h₁.2 w (Submodule.subset_span (by simp)))
        have hh₁h₂ : B₀ h₁.1 h₂.1 = 0 := hH'_iso h₁ (by assumption) h₂ (by assumption)
        simp [map_add, map_smul, hww, hwh₂, hh₁w, hh₁h₂]

end WittComplement

section RealizationPropX

/-- Isometric split abelian extension realization `H(λ, μ, φ, ad_H^*)` of a Lie algebra `L`. -/
structure AbelianExtRealization (𝔽 L H₀ A₀ : Type*) [Field 𝔽]
    [LieRing L] [LieAlgebra 𝔽 L]
    [LieRing H₀] [LieAlgebra 𝔽 H₀]
    [AddCommGroup A₀] [Module 𝔽 A₀] where
  /-- Coadjoint-valued `1`-cocycle `φ : H₀ →ₗ[𝔽] (A₀ →ₗ[𝔽] H₀*)`. -/
  φ : H₀ →ₗ[𝔽] (A₀ →ₗ[𝔽] Dual 𝔽 H₀)
  /-- `A₀`-valued `2`-cocycle component `λ : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] A₀`. -/
  lam : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] A₀
  /-- `H₀*`-valued `2`-cocycle component `μ : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] H₀*`. -/
  mu : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] Dual 𝔽 H₀
  /-- Proof that `(φ, λ, μ)` satisfies the split abelian extension cocycle conditions. -/
  hcoc : IsExtCocycle φ lam mu
  /-- Lie algebra isomorphism `L ≃ₗ⁅𝔽⁆ H(λ, μ, φ, ad_H^*)`. -/
  Ψ : L ≃ₗ⁅𝔽⁆ AbelianExtLieAlgebra hcoc

/-- Canonical invariant metric on the split abelian extension attached to an
`AbelianExtRealization`. -/
def AbelianExtRealization.extMetric {𝔽 L H₀ A₀ : Type*} [Field 𝔽]
    [LieRing L] [LieAlgebra 𝔽 L] [LieRing H₀] [LieAlgebra 𝔽 H₀] [AddCommGroup A₀] [Module 𝔽 A₀]
    (D : AbelianExtRealization 𝔽 L H₀ A₀) (B_A : LinearMap.BilinForm 𝔽 A₀) :
    LinearMap.BilinForm 𝔽 (AbelianExtLieAlgebra D.hcoc) :=
  extLieBilinForm D.hcoc B_A

private theorem exists_abelianExt_of_subspaces
    {𝔽 L : Type*} [Field 𝔽]
    [LieRing L] [LieAlgebra 𝔽 L] [FiniteDimensional 𝔽 L] [LieModule.IsNilpotent L L]
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L)
    (H A : Submodule 𝔽 L)
    (hA_le_J : A ≤ (idealJ 𝔽 L).toSubmodule)
    (hIA_disj : Disjoint (idealI 𝔽 L).toSubmodule A)
    (hIA_sup : (idealI 𝔽 L).toSubmodule ⊔ A = (idealJ 𝔽 L).toSubmodule)
    (hH_le_W : H ≤ B.orthogonal A)
    (hH_iso : IsTotallyIsotropic B H)
    (hHJ_compl : IsCompl H (idealJ 𝔽 L).toSubmodule) :
    ∃ (D : AbelianExtRealization 𝔽 L (L ⧸ idealJ 𝔽 L) A),
      (B.restrict A).IsSymm ∧ (B.restrict A).Nondegenerate ∧
      (∀ x y : L, B x y = D.extMetric (B.restrict A) (D.Ψ x) (D.Ψ y)) ∧
      (∀ x : L, x ∈ idealI 𝔽 L ↔ (D.Ψ x).toExt.h = 0 ∧ (D.Ψ x).toExt.a = 0) ∧
      (∀ x : L, x ∈ idealJ 𝔽 L ↔ (D.Ψ x).toExt.h = 0) := by
  let I₀ : LieIdeal 𝔽 L := idealI 𝔽 L
  let J₀ : LieIdeal 𝔽 L := idealJ 𝔽 L
  let H₀ := L ⧸ J₀
  have hIJ : I₀ ≤ J₀ := idealI_le_idealJ
  have hJ_ab : IsLieAbelian J₀ := isLieAbelian_idealJ
  have hLJ : ⁅(⊤ : LieIdeal 𝔽 L), J₀⁆ ≤ I₀ := lie_idealJ_le_idealI
  have horthI : B.orthogonal I₀.toSubmodule = J₀.toSubmodule := by
    ext x
    have h := orthogonal_idealI_eq_idealJ B hB hsymm hinv
    have hmem : x ∈ LieAlgebra.InvariantForm.orthogonal B hinv I₀ ↔ x ∈ J₀ := by rw [h]
    simpa only [LinearMap.BilinForm.mem_orthogonal_iff, LieAlgebra.InvariantForm.mem_orthogonal,
      LieSubmodule.mem_toSubmodule] using hmem
  have horthJ : B.orthogonal J₀.toSubmodule = I₀.toSubmodule := by
    rw [← horthI]
    exact LinearMap.BilinForm.orthogonal_orthogonal hB hsymm.isRefl (W := I₀.toSubmodule)
  let I_in_J : Submodule 𝔽 J₀.toSubmodule := I₀.toSubmodule.comap J₀.toSubmodule.subtype
  let A_in_J : Submodule 𝔽 J₀.toSubmodule := A.comap J₀.toSubmodule.subtype
  have hAI_in_J : IsCompl I_in_J A_in_J := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · intro x hxI hxA
      have hx0 : x.1 = 0 := Submodule.disjoint_def.mp hIA_disj x.1 hxI hxA
      exact Subtype.ext hx0
    · rw [eq_top_iff]
      intro x _
      have hxJ : x.1 ∈ I₀.toSubmodule ⊔ A := hIA_sup.symm ▸ x.2
      rw [Submodule.mem_sup] at hxJ
      obtain ⟨z, hzI, a, haA, hza⟩ := hxJ
      have hzJ : z ∈ J₀.toSubmodule := hIJ hzI
      have haJ : a ∈ J₀.toSubmodule := hA_le_J haA
      have hx_eq : x = (⟨z, hzJ⟩ : J₀.toSubmodule) + ⟨a, haJ⟩ := Subtype.ext hza.symm
      rw [hx_eq]
      exact Submodule.add_mem_sup hzI haA
  let B_A : LinearMap.BilinForm 𝔽 A := B.restrict A
  have hBA_symm : B_A.IsSymm := ⟨fun u v ↦ hsymm.eq u.1 v.1⟩
  have hBA_nd : B_A.Nondegenerate := by
    have hleft : B_A.SeparatingLeft := by
      intro u hu
      have huJ : u.1 ∈ B.orthogonal J₀.toSubmodule := by
        rw [← hIA_sup, LinearMap.BilinForm.mem_orthogonal_iff]
        intro w hw
        rw [Submodule.mem_sup] at hw
        obtain ⟨z, hzI, a, haA, rfl⟩ := hw
        have hzu : B z u.1 = 0 := by
          have hz_orth : u.1 ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hA_le_J u.2
          exact LinearMap.BilinForm.mem_orthogonal_iff.mp hz_orth z hzI
        have hau : B a u.1 = 0 := (hsymm.eq a u.1).trans (hu ⟨a, haA⟩)
        rw [map_add, LinearMap.add_apply, hzu, hau, add_zero]
      rw [horthJ] at huJ
      have hu0 : u.1 = 0 := Submodule.disjoint_def.mp hIA_disj u.1 huJ u.2
      exact Subtype.ext hu0
    exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (hBA_symm.eq v u).trans (hv u)⟩
  let eHJ : H ≃ₗ[𝔽] H₀ :=
    (Submodule.quotientEquivOfIsCompl J₀.toSubmodule H hHJ_compl.symm).symm.trans
      (Submodule.Quotient.equiv _ _ (LinearEquiv.refl 𝔽 L) (Submodule.map_id _))
  have heHJ_mk : ∀ x : H, eHJ x = LieSubmodule.Quotient.mk x.1 := by
    intro x
    simp [eHJ]
    rfl
  have hmk_symm : ∀ x : H₀, (LieSubmodule.Quotient.mk (eHJ.symm x).1 : H₀) = x := by
    intro x
    rw [← heHJ_mk (eHJ.symm x), eHJ.apply_symm_apply]
  have hH_bracket_sub : ∀ x y : H₀,
      ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1 ∈ J₀ := by
    intro x y
    rw [← LieSubmodule.Quotient.mk_eq_zero]
    change (LieSubmodule.Quotient.mk
      (⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1) : H₀) = 0
    have hsub : (LieSubmodule.Quotient.mk
        (⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1) : H₀) =
        LieSubmodule.Quotient.mk ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ -
          LieSubmodule.Quotient.mk (eHJ.symm ⁅x, y⁆).1 := rfl
    rw [hsub, LieSubmodule.Quotient.mk_bracket, hmk_symm x, hmk_symm y, hmk_symm ⁅x, y⁆, sub_self]
  let ϕ : I₀.toSubmodule →ₗ[𝔽] Dual 𝔽 H₀ :=
    { toFun := fun α ↦
        { toFun := fun x ↦ B α.1 (eHJ.symm x).1
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
  let ψ : H₀ →ₗ[𝔽] Dual 𝔽 I₀.toSubmodule :=
    { toFun := fun x ↦
        { toFun := fun α ↦ B α.1 (eHJ.symm x).1
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext α; simp
      map_smul' := fun _ _ ↦ by ext α; simp }
  have hϕ_inj : Function.Injective ϕ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker] at hα
    apply Subtype.ext
    apply hB.1 α.1
    intro y
    have hyHJ : y ∈ H ⊔ J₀.toSubmodule := by
      rw [hHJ_compl.codisjoint.eq_top]; trivial
    rw [Submodule.mem_sup] at hyHJ
    obtain ⟨h, hhH, j, hjJ, rfl⟩ := hyHJ
    have hαh : B α.1 h = 0 := by
      have h1 := congrArg (fun f : Dual 𝔽 H₀ ↦ f (eHJ ⟨h, hhH⟩)) hα
      simpa [ϕ] using h1
    have hαj : B α.1 j = 0 := by
      have h1 : j ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hjJ
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp h1 α.1 α.2
    rw [map_add, hαh, hαj, add_zero]
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply eHJ.symm.injective
    apply Subtype.ext
    rw [eHJ.symm.map_zero, Submodule.coe_zero]
    apply hB.1 (eHJ.symm x).1
    intro y
    have hyHJ : y ∈ H ⊔ J₀.toSubmodule := by
      rw [hHJ_compl.codisjoint.eq_top]; trivial
    rw [Submodule.mem_sup] at hyHJ
    obtain ⟨h, hhH, j, hjJ, rfl⟩ := hyHJ
    have hxh : B (eHJ.symm x).1 h = 0 := hH_iso _ (eHJ.symm x).2 h hhH
    rw [← hIA_sup, Submodule.mem_sup] at hjJ
    obtain ⟨z, hzI, a, haA, rfl⟩ := hjJ
    have hxz : B (eHJ.symm x).1 z = 0 :=
      (hsymm.eq _ z).trans (congrArg (fun f : Dual 𝔽 I₀.toSubmodule ↦ f ⟨z, hzI⟩) hx)
    have hxa : B (eHJ.symm x).1 a = 0 :=
      (hsymm.eq _ a).trans
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (hH_le_W (eHJ.symm x).2) a haA)
    rw [map_add, map_add, hxh, hxz, hxa, add_zero, add_zero]
  have hfin_eq : Module.finrank 𝔽 I₀.toSubmodule = Module.finrank 𝔽 (Dual 𝔽 H₀) := by
    have h1 : Module.finrank 𝔽 I₀.toSubmodule ≤ Module.finrank 𝔽 (Dual 𝔽 H₀) :=
      LinearMap.finrank_le_finrank_of_injective hϕ_inj
    have h2 : Module.finrank 𝔽 H₀ ≤ Module.finrank 𝔽 (Dual 𝔽 I₀.toSubmodule) :=
      LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Subspace.dual_finrank_eq] at h1 h2 ⊢
    omega
  have hϕ_bij : Function.Bijective ϕ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hϕ_inj
    |> fun hsurj ↦ ⟨hϕ_inj, hsurj⟩
  let eI : I₀.toSubmodule ≃ₗ[𝔽] Dual 𝔽 H₀ := LinearEquiv.ofBijective ϕ hϕ_bij
  let pH : L →ₗ[𝔽] H := Submodule.projectionOnto H J₀.toSubmodule hHJ_compl
  let pH₀ : L →ₗ[𝔽] H₀ := eHJ.toLinearMap.comp pH
  let pJ : L →ₗ[𝔽] J₀.toSubmodule := Submodule.projectionOnto J₀.toSubmodule H hHJ_compl.symm
  let pA_in_J : J₀.toSubmodule →ₗ[𝔽] A_in_J :=
    Submodule.projectionOnto A_in_J I_in_J hAI_in_J.symm
  let pI_in_J : J₀.toSubmodule →ₗ[𝔽] I_in_J :=
    Submodule.projectionOnto I_in_J A_in_J hAI_in_J
  let eA_map : A_in_J ≃ₗ[𝔽] A :=
    (A_in_J.equivMapOfInjective J₀.toSubmodule.subtype (Submodule.injective_subtype _)).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])))
  let eI_map : I_in_J ≃ₗ[𝔽] I₀.toSubmodule :=
    (I_in_J.equivMapOfInjective J₀.toSubmodule.subtype (Submodule.injective_subtype _)).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])))
  let pA : L →ₗ[𝔽] A := eA_map.toLinearMap.comp (pA_in_J.comp pJ)
  let pI : L →ₗ[𝔽] I₀.toSubmodule := eI_map.toLinearMap.comp (pI_in_J.comp pJ)
  have hdecomp : ∀ y : L, y = (eHJ.symm (pH₀ y) : L) + (pA y : L) + (pI y : L) := by
    intro y
    have h1 := Submodule.projection_add_projection_eq_self hHJ_compl y
    have h2 := Submodule.projection_add_projection_eq_self hAI_in_J (pJ y)
    have h2' : (pJ y : L) = (pA y : L) + (pI y : L) := by
      have hv := congrArg Subtype.val h2
      dsimp [pA, pI, eA_map, eI_map]
      rw [add_comm]
      exact hv.symm
    have hpH_eq : (eHJ.symm (pH₀ y) : L) = (pH y : L) := by
      simp [pH₀]
    calc y = (pH y : L) + (pJ y : L) := h1.symm
      _ = (eHJ.symm (pH₀ y) : L) + ((pA y : L) + (pI y : L)) := by rw [hpH_eq, h2']
      _ = (eHJ.symm (pH₀ y) : L) + (pA y : L) + (pI y : L) := (add_assoc _ _ _).symm
  have hp_unique : ∀ (x : H₀) (u : A) (α : I₀.toSubmodule),
      pH₀ ((eHJ.symm x).1 + u.1 + α.1) = x ∧
      pA ((eHJ.symm x).1 + u.1 + α.1) = u ∧
      pI ((eHJ.symm x).1 + u.1 + α.1) = α := by
    intro x u α
    have huα_J : u.1 + α.1 ∈ J₀.toSubmodule := add_mem (hA_le_J u.2) (hIJ α.2)
    have hpH : pH₀ ((eHJ.symm x).1 + u.1 + α.1) = x := by
      dsimp [pH₀]
      rw [add_assoc, map_add, Submodule.projectionOnto_apply_left hHJ_compl (eHJ.symm x),
        Submodule.projectionOnto_apply_right hHJ_compl ⟨u.1 + α.1, huα_J⟩, add_zero,
        eHJ.apply_symm_apply]
    have hpI : pI ((eHJ.symm x).1 + u.1 + α.1) = α := by
      apply Subtype.ext
      have h1 := hdecomp ((eHJ.symm x).1 + u.1 + α.1)
      rw [hpH] at h1
      have hdiff : (pA ((eHJ.symm x).1 + u.1 + α.1) : L) - u.1 =
          α.1 - (pI ((eHJ.symm x).1 + u.1 + α.1) : L) := by
        have h1' : (eHJ.symm x).1 + (u.1 + α.1) =
            (eHJ.symm x).1 + ((pA ((eHJ.symm x).1 + u.1 + α.1) : L) +
              (pI ((eHJ.symm x).1 + u.1 + α.1) : L)) := by
          rw [← add_assoc, ← add_assoc]
          exact h1
        have h2 := add_left_cancel h1'
        exact sub_eq_sub_iff_add_eq_add.mpr
          (calc (pA ((eHJ.symm x).1 + u.1 + α.1) : L) + (pI ((eHJ.symm x).1 + u.1 + α.1) : L)
              = u.1 + α.1 := h2.symm
            _ = α.1 + u.1 := add_comm _ _)
      have hmem0 : (pI ((eHJ.symm x).1 + u.1 + α.1) : L) - α.1 ∈ I₀.toSubmodule ⊓ A := by
        refine ⟨sub_mem (pI _).2 α.2, ?_⟩
        have heq : (pI ((eHJ.symm x).1 + u.1 + α.1) : L) - α.1 =
            u.1 - (pA ((eHJ.symm x).1 + u.1 + α.1) : L) := by
          rw [← neg_sub (pA _ : L) u.1, hdiff, neg_sub]
        rw [heq]
        exact sub_mem u.2 (pA _).2
      rw [hIA_disj.eq_bot, Submodule.mem_bot] at hmem0
      exact sub_eq_zero.mp hmem0
    have hpA : pA ((eHJ.symm x).1 + u.1 + α.1) = u := by
      apply Subtype.ext
      have h1 := hdecomp ((eHJ.symm x).1 + u.1 + α.1)
      rw [hpH, hpI] at h1
      have h1' : ((eHJ.symm x).1 + u.1) + α.1 =
          ((eHJ.symm x).1 + (pA ((eHJ.symm x).1 + u.1 + α.1) : L)) + α.1 := h1
      exact add_left_cancel (add_right_cancel h1').symm
    exact ⟨hpH, hpA, hpI⟩
  have heI_lie : ∀ (x : H₀) (α : I₀.toSubmodule),
      eI ⟨⁅(eHJ.symm x).1, α.1⁆, I₀.lie_mem α.2⟩ = ⁅x, eI α⁆ := by
    intro x α
    ext y
    change B ⁅(eHJ.symm x).1, α.1⁆ (eHJ.symm y).1 = -B α.1 (eHJ.symm ⁅x, y⁆).1
    rw [hinv (eHJ.symm x).1 α.1 (eHJ.symm y).1, neg_inj]
    have hbrJ : ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1 ∈
        B.orthogonal I₀.toSubmodule := by
      rw [horthI]
      exact hH_bracket_sub x y
    have horth : B α.1 (⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp hbrJ α.1 α.2
    rw [map_sub, sub_eq_zero] at horth
    exact horth
  let φ : H₀ →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H₀) :=
    { toFun := fun x ↦
        { toFun := fun u ↦ eI ⟨⁅(eHJ.symm x).1, u.1⁆,
            hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (eHJ.symm x).1)
              (hA_le_J u.2))⟩
          map_add' := fun u₁ u₂ ↦ by
            rw [← map_add]
            congr 1
            ext
            simp [lie_add]
          map_smul' := fun r u ↦ by
            rw [RingHom.id_apply, ← map_smul]
            congr 1
            ext
            simp [lie_smul] }
      map_add' := fun x₁ x₂ ↦ by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        congr 1
        ext
        simp [map_add, add_lie]
      map_smul' := fun r x ↦ by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          ← map_smul]
        congr 1
        ext
        simp [map_smul, smul_lie] }
  let lam : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] A :=
    { toFun := fun x ↦
        { toFun := fun y ↦ pA ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆
          map_add' := fun _ _ ↦ by simp [map_add, lie_add]
          map_smul' := fun _ _ ↦ by simp [map_smul, lie_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [map_add, add_lie]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul, smul_lie] }
  let mu : H₀ →ₗ[𝔽] H₀ →ₗ[𝔽] Dual 𝔽 H₀ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ eI (pI ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆)
          map_add' := fun _ _ ↦ by simp [map_add, lie_add]
          map_smul' := fun _ _ ↦ by simp [map_smul, lie_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [map_add, add_lie]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul, smul_lie] }
  have hcoc_φ : IsCocycleOne φ := by
    intro x y u
    have hjac : ⁅⁅(eHJ.symm x).1, (eHJ.symm y).1⁆, u.1⁆ =
        ⁅(eHJ.symm x).1, ⁅(eHJ.symm y).1, u.1⁆⁆ - ⁅(eHJ.symm y).1, ⁅(eHJ.symm x).1, u.1⁆⁆ := by
      have h := leibniz_lie (eHJ.symm x).1 (eHJ.symm y).1 u.1
      exact eq_sub_of_add_eq h.symm
    have hbr_diff : ⁅⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1, u.1⁆ = 0 := by
      have hmem1 : ⁅(eHJ.symm x).1, (eHJ.symm y).1⁆ - (eHJ.symm ⁅x, y⁆).1 ∈ J₀ :=
        hH_bracket_sub x y
      have hmem2 : u.1 ∈ J₀ := hA_le_J u.2
      exact congrArg Subtype.val (hJ_ab.trivial ⟨_, hmem1⟩ ⟨_, hmem2⟩)
    have hbr_eq : ⁅(eHJ.symm ⁅x, y⁆).1, u.1⁆ =
        ⁅(eHJ.symm x).1, ⁅(eHJ.symm y).1, u.1⁆⁆ - ⁅(eHJ.symm y).1, ⁅(eHJ.symm x).1, u.1⁆⁆ := by
      rw [sub_lie, sub_eq_zero] at hbr_diff
      rw [← hbr_diff, hjac]
    have h1 : φ ⁅x, y⁆ u = eI ⟨⁅(eHJ.symm ⁅x, y⁆).1, u.1⁆,
        hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u.2))⟩ := rfl
    rw [h1]
    let yu : I₀.toSubmodule := ⟨⁅(eHJ.symm y).1, u.1⁆,
      hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u.2))⟩
    let xu : I₀.toSubmodule := ⟨⁅(eHJ.symm x).1, u.1⁆,
      hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u.2))⟩
    have h2 : (⟨⁅(eHJ.symm ⁅x, y⁆).1, u.1⁆,
        hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u.2))⟩ : I₀.toSubmodule) =
        ⟨⁅(eHJ.symm x).1, yu.1⁆, I₀.lie_mem yu.2⟩ -
          ⟨⁅(eHJ.symm y).1, xu.1⁆, I₀.lie_mem xu.2⟩ := by
      ext; exact hbr_eq
    rw [h2, map_sub]
    change eI ⟨⁅(eHJ.symm x).1, yu.1⁆, I₀.lie_mem yu.2⟩ -
      eI ⟨⁅(eHJ.symm y).1, xu.1⁆, I₀.lie_mem xu.2⟩ = ⁅x, eI yu⁆ - ⁅y, eI xu⁆
    rw [heI_lie x yu, heI_lie y xu]
  let fLin : L ≃ₗ[𝔽] AbelianExt H₀ A (Dual 𝔽 H₀) :=
    { toFun := fun y ↦ ⟨pH₀ y, pA y, eI (pI y)⟩
      invFun := fun q ↦ (eHJ.symm q.h : L) + (q.a : L) + (eI.symm q.i : L)
      left_inv := fun y ↦ by
        simp only [LinearEquiv.symm_apply_apply]
        exact (hdecomp y).symm
      right_inv := fun ⟨x, u, α⟩ ↦ by
        obtain ⟨h1, h2, h3⟩ := hp_unique x u (eI.symm α)
        ext <;> simp [h1, h2, h3]
      map_add' := fun y₁ y₂ ↦ by ext <;> simp
      map_smul' := fun r y ↦ by ext <;> simp }
  have hfLin_bracket : ∀ y₁ y₂ : L,
      fLin ⁅y₁, y₂⁆ = extBracket φ lam mu (fLin y₁) (fLin y₂) := by
    intro y₁ y₂
    have hy1 := hdecomp y₁
    have hy2 := hdecomp y₂
    set x₁ := pH₀ y₁; set u₁ := pA y₁; set α₁ := pI y₁
    set x₂ := pH₀ y₂; set u₂ := pA y₂; set α₂ := pI y₂
    have hJ_comm : ⁅u₁.1 + α₁.1, u₂.1 + α₂.1⁆ = 0 := by
      have hm1 : u₁.1 + α₁.1 ∈ J₀ := add_mem (hA_le_J u₁.2) (hIJ α₁.2)
      have hm2 : u₂.1 + α₂.1 ∈ J₀ := add_mem (hA_le_J u₂.2) (hIJ α₂.2)
      exact congrArg Subtype.val (hJ_ab.trivial ⟨_, hm1⟩ ⟨_, hm2⟩)
    have hbr_expand : ⁅y₁, y₂⁆ =
        ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ + ⁅(eHJ.symm x₁).1, u₂.1⁆ -
          ⁅(eHJ.symm x₂).1, u₁.1⁆ + ⁅(eHJ.symm x₁).1, α₂.1⁆ - ⁅(eHJ.symm x₂).1, α₁.1⁆ := by
      conv_lhs =>
        rw [hy1, hy2, add_assoc (eHJ.symm x₁).1 u₁.1 α₁.1, add_assoc (eHJ.symm x₂).1 u₂.1 α₂.1]
      simp only [lie_add, add_lie] at hJ_comm ⊢
      rw [← lie_skew u₁.1, ← lie_skew α₁.1]
      have hrearr :
          ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ +
            (-⁅(eHJ.symm x₂).1, u₁.1⁆ + -⁅(eHJ.symm x₂).1, α₁.1⁆) +
            (⁅(eHJ.symm x₁).1, u₂.1⁆ + (⁅u₁.1, u₂.1⁆ + ⁅α₁.1, u₂.1⁆) +
              (⁅(eHJ.symm x₁).1, α₂.1⁆ + (⁅u₁.1, α₂.1⁆ + ⁅α₁.1, α₂.1⁆))) =
          (⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ + ⁅(eHJ.symm x₁).1, u₂.1⁆ -
            ⁅(eHJ.symm x₂).1, u₁.1⁆ + ⁅(eHJ.symm x₁).1, α₂.1⁆ - ⁅(eHJ.symm x₂).1, α₁.1⁆) +
            (⁅u₁.1, u₂.1⁆ + ⁅α₁.1, u₂.1⁆ + (⁅u₁.1, α₂.1⁆ + ⁅α₁.1, α₂.1⁆)) := by abel
      rw [hrearr, hJ_comm, add_zero]
    have hpH_xx : pH₀ ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ = ⁅x₁, x₂⁆ := by
      have hdiff := hH_bracket_sub x₁ x₂
      have heq : ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ =
          (eHJ.symm ⁅x₁, x₂⁆).1 +
            (⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ - (eHJ.symm ⁅x₁, x₂⁆).1) := by abel
      dsimp [pH₀]
      rw [heq, map_add, Submodule.projectionOnto_apply_left hHJ_compl (eHJ.symm ⁅x₁, x₂⁆),
        Submodule.projectionOnto_apply_right hHJ_compl ⟨_, hdiff⟩, add_zero,
        eHJ.apply_symm_apply]
    have hpI_xx : eI (pI ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆) = mu x₁ x₂ := rfl
    have hpA_xx : pA ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆ = lam x₁ x₂ := rfl
    have hterm_zero : ∀ z : I₀.toSubmodule, pH₀ z.1 = 0 ∧ pA z.1 = 0 ∧ pI z.1 = z := by
      intro z
      have h := hp_unique 0 0 z
      simpa using h
    rw [hbr_expand]
    have hxu2 : ⁅(eHJ.symm x₁).1, u₂.1⁆ ∈ I₀ :=
      hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u₂.2))
    have hxu1 : ⁅(eHJ.symm x₂).1, u₁.1⁆ ∈ I₀ :=
      hLJ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hA_le_J u₁.2))
    have hxα2 : ⁅(eHJ.symm x₁).1, α₂.1⁆ ∈ I₀ := I₀.lie_mem α₂.2
    have hxα1 : ⁅(eHJ.symm x₂).1, α₁.1⁆ ∈ I₀ := I₀.lie_mem α₁.2
    obtain ⟨hH1, hA1, hI1⟩ := hterm_zero ⟨⁅(eHJ.symm x₁).1, u₂.1⁆, hxu2⟩
    obtain ⟨hH2, hA2, hI2⟩ := hterm_zero ⟨⁅(eHJ.symm x₂).1, u₁.1⁆, hxu1⟩
    obtain ⟨hH3, hA3, hI3⟩ := hterm_zero ⟨⁅(eHJ.symm x₁).1, α₂.1⁆, hxα2⟩
    obtain ⟨hH4, hA4, hI4⟩ := hterm_zero ⟨⁅(eHJ.symm x₂).1, α₁.1⁆, hxα1⟩
    ext
    · simp [fLin, hpH_xx, hH1, hH2, hH3, hH4, x₁, x₂]
    · simp [fLin, hpA_xx, hA1, hA2, hA3, hA4, x₁, x₂]
    · simp only [fLin, LinearEquiv.coe_mk, map_sub, map_add, extBracket_i]
      change (eI (pI ⁅(eHJ.symm x₁).1, (eHJ.symm x₂).1⁆) +
          eI (pI (⟨⁅(eHJ.symm x₁).1, u₂.1⁆, hxu2⟩ : I₀.toSubmodule).1) -
          eI (pI (⟨⁅(eHJ.symm x₂).1, u₁.1⁆, hxu1⟩ : I₀.toSubmodule).1) +
          eI (pI (⟨⁅(eHJ.symm x₁).1, α₂.1⁆, hxα2⟩ : I₀.toSubmodule).1) -
          eI (pI (⟨⁅(eHJ.symm x₂).1, α₁.1⁆, hxα1⟩ : I₀.toSubmodule).1)) _ =
        (mu x₁ x₂ + φ x₁ u₂ - φ x₂ u₁ + ⁅x₁, eI α₂⁆ - ⁅x₂, eI α₁⁆) _
      rw [hpI_xx, hI1, hI2, hI3, hI4, heI_lie x₁ α₂, heI_lie x₂ α₁]
      rfl
  have halt_lam : ∀ x : H₀, lam x x = 0 := fun x ↦ by
    ext; simp [lam]
  have halt_mu : ∀ x : H₀, mu x x = 0 := fun x ↦ by
    simp [mu]
  have hjac_ext : ∀ p q r : AbelianExt H₀ A (Dual 𝔽 H₀),
      extBracket φ lam mu p (extBracket φ lam mu q r) =
        extBracket φ lam mu (extBracket φ lam mu p q) r +
          extBracket φ lam mu q (extBracket φ lam mu p r) := by
    intro p q r
    have h := congrArg fLin (leibniz_lie (fLin.symm p) (fLin.symm q) (fLin.symm r))
    simp only [hfLin_bracket, fLin.apply_symm_apply, map_add] at h
    exact h
  obtain ⟨hcl_lam, hcl_mu⟩ :=
    (isJacobi_extBracket_iff hcoc_φ halt_lam halt_mu).mp hjac_ext
  let hcoc : IsExtCocycle φ lam mu :=
    { cocycle_φ := hcoc_φ
      alt_lam := halt_lam
      alt_mu := halt_mu
      closed_lam := hcl_lam
      closed_mu := hcl_mu }
  let Ψ : L ≃ₗ⁅𝔽⁆ AbelianExtLieAlgebra hcoc :=
    { toFun := fun y ↦ ⟨fLin y⟩
      invFun := fun q ↦ fLin.symm q.toExt
      left_inv := fun y ↦ fLin.symm_apply_apply y
      right_inv := fun q ↦ by apply AbelianExtLieAlgebra.ext; exact fLin.apply_symm_apply q.toExt
      map_add' := fun y₁ y₂ ↦ by apply AbelianExtLieAlgebra.ext; exact fLin.map_add y₁ y₂
      map_smul' := fun r y ↦ by apply AbelianExtLieAlgebra.ext; exact fLin.map_smul r y
      map_lie' := fun {y₁ y₂} ↦ by
        apply AbelianExtLieAlgebra.ext
        exact hfLin_bracket y₁ y₂ }
  refine ⟨⟨φ, lam, mu, hcoc, Ψ⟩, hBA_symm, hBA_nd, ?_, ?_, ?_⟩
  · intro y₁ y₂
    have hy1 := hdecomp y₁
    have hy2 := hdecomp y₂
    set x₁ := pH₀ y₁; set u₁ := pA y₁; set α₁ := pI y₁
    set x₂ := pH₀ y₂; set u₂ := pA y₂; set α₂ := pI y₂
    have hxx : B (eHJ.symm x₁).1 (eHJ.symm x₂).1 = 0 :=
      hH_iso _ (eHJ.symm x₁).2 _ (eHJ.symm x₂).2
    have hxu : B (eHJ.symm x₁).1 u₂.1 = 0 :=
      (hsymm.eq _ u₂.1).trans (LinearMap.BilinForm.mem_orthogonal_iff.mp
        (hH_le_W (eHJ.symm x₁).2) u₂.1 u₂.2)
    have hux : B u₁.1 (eHJ.symm x₂).1 = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp (hH_le_W (eHJ.symm x₂).2) u₁.1 u₁.2
    have hxα : B (eHJ.symm x₁).1 α₂.1 = B α₂.1 (eHJ.symm x₁).1 := hsymm.eq _ α₂.1
    have huα : B u₁.1 α₂.1 = 0 :=
      (hsymm.eq u₁.1 α₂.1).trans (LinearMap.BilinForm.mem_orthogonal_iff.mp
        (horthI.symm ▸ hA_le_J u₁.2) α₂.1 α₂.2)
    have hαu : B α₁.1 u₂.1 = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp (horthI.symm ▸ hA_le_J u₂.2) α₁.1 α₁.2
    have hαα : B α₁.1 α₂.1 = 0 := by
      have hα₁J : α₁.1 ∈ J₀.toSubmodule := hIJ α₁.2
      exact (hsymm.eq α₁.1 α₂.1).trans
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (horthI.symm ▸ hα₁J) α₂.1 α₂.2)
    conv_lhs => rw [hy1, hy2]
    simp only [map_add, LinearMap.add_apply, hxx, hxu, hux, hxα, huα, hαu, hαα]
    change 0 + 0 + (B α₁.1) (eHJ.symm x₂).1 + (0 + (B u₁.1) u₂.1 + 0) +
        ((B α₂.1) (eHJ.symm x₁).1 + 0 + 0) =
      (B α₁.1) (eHJ.symm x₂).1 + (B α₂.1) (eHJ.symm x₁).1 + (B u₁.1) u₂.1
    abel
  · intro y
    have hy := hdecomp y
    change y ∈ I₀.toSubmodule ↔ pH₀ y = 0 ∧ pA y = 0
    constructor
    · intro hyI
      have h := hp_unique 0 0 ⟨y, hyI⟩
      have heq : (eHJ.symm 0).1 + (0 : A).1 + (⟨y, hyI⟩ : I₀.toSubmodule).1 = y := by
        simp [map_zero]
      rw [heq] at h
      exact ⟨h.1, h.2.1⟩
    · rintro ⟨hx0, hu0⟩
      rw [hy, hx0, hu0, eHJ.symm.map_zero, Submodule.coe_zero, Submodule.coe_zero,
        zero_add, zero_add]
      exact (pI y).2
  · intro y
    have hy := hdecomp y
    change y ∈ J₀.toSubmodule ↔ pH₀ y = 0
    constructor
    · intro hyJ
      have h1 : (eHJ.symm (pH₀ y) : L) = y - ((pA y : L) + (pI y : L)) :=
        eq_sub_of_add_eq ((add_assoc _ _ _).symm.trans hy.symm)
      have hmem : (eHJ.symm (pH₀ y) : L) ∈ H ⊓ J₀.toSubmodule := by
        refine ⟨(eHJ.symm (pH₀ y)).2, ?_⟩
        rw [h1]
        exact sub_mem hyJ (add_mem (hA_le_J (pA y).2) (hIJ (pI y).2))
      rw [hHJ_compl.disjoint.eq_bot, Submodule.mem_bot] at hmem
      have hp0 : pH₀ y = 0 := by
        have h2 := congrArg eHJ (Subtype.ext hmem : eHJ.symm (pH₀ y) = 0)
        simpa using h2
      exact hp0
    · intro hx0
      rw [hy, hx0, eHJ.symm.map_zero, Submodule.coe_zero, zero_add]
      exact add_mem (hA_le_J (pA y).2) (hIJ (pI y).2)

/-- **Proposition 2.1 (`\label{proposicion X}`, realization of nilpotent quadratic Lie algebras)**:
Every finite-dimensional nilpotent quadratic Lie algebra `(L, B)` over a field `𝔽` of characteristic
`≠ 2` decomposes as `L = H ⊕ A ⊕ i(L)` (`J(L) = A ⊕ i(L)`) with `H` and `i(L)` totally isotropic
and `A` non-degenerate, and is isometrically Lie-isomorphic to a split abelian extension
`H(λ, μ, φ, ad_H^*)` with `H ≃ L / J(L)` and `extLieBilinForm hcoc (B.restrict A)` mapping `i(L)`
onto `H*` and `J(L)` onto `A ⊕ H*`. -/
theorem exists_abelianExt_isometric_of_isNilpotent
    {𝔽 L : Type*} [Field 𝔽] [NeZero (2 : 𝔽)]
    [LieRing L] [LieAlgebra 𝔽 L] [FiniteDimensional 𝔽 L] [LieModule.IsNilpotent L L]
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) :
    ∃ (H A : Submodule 𝔽 L) (D : AbelianExtRealization 𝔽 L (L ⧸ idealJ 𝔽 L) A),
      IsTotallyIsotropic B H ∧
      IsCompl H (idealJ 𝔽 L).toSubmodule ∧
      Disjoint (idealI 𝔽 L).toSubmodule A ∧
      (idealI 𝔽 L).toSubmodule ⊔ A = (idealJ 𝔽 L).toSubmodule ∧
      (B.restrict A).IsSymm ∧ (B.restrict A).Nondegenerate ∧
      (∀ x y : L, B x y = D.extMetric (B.restrict A) (D.Ψ x) (D.Ψ y)) ∧
      (∀ x : L, x ∈ idealI 𝔽 L ↔ (D.Ψ x).toExt.h = 0 ∧ (D.Ψ x).toExt.a = 0) ∧
      (∀ x : L, x ∈ idealJ 𝔽 L ↔ (D.Ψ x).toExt.h = 0) := by
  let I₀ : LieIdeal 𝔽 L := idealI 𝔽 L
  let J₀ : LieIdeal 𝔽 L := idealJ 𝔽 L
  have hIJ : I₀ ≤ J₀ := idealI_le_idealJ
  have horthI : B.orthogonal I₀.toSubmodule = J₀.toSubmodule := by
    ext x
    have h := orthogonal_idealI_eq_idealJ B hB hsymm hinv
    have hmem : x ∈ LieAlgebra.InvariantForm.orthogonal B hinv I₀ ↔ x ∈ J₀ := by rw [h]
    simpa only [LinearMap.BilinForm.mem_orthogonal_iff, LieAlgebra.InvariantForm.mem_orthogonal,
      LieSubmodule.mem_toSubmodule] using hmem
  have horthJ : B.orthogonal J₀.toSubmodule = I₀.toSubmodule := by
    rw [← horthI]
    exact LinearMap.BilinForm.orthogonal_orthogonal hB hsymm.isRefl (W := I₀.toSubmodule)
  let I_in_J : Submodule 𝔽 J₀.toSubmodule := I₀.toSubmodule.comap J₀.toSubmodule.subtype
  obtain ⟨A_in_J, hAI_in_J⟩ := Submodule.exists_isCompl I_in_J
  let A : Submodule 𝔽 L := A_in_J.map J₀.toSubmodule.subtype
  have hA_le_J : A ≤ J₀.toSubmodule := Submodule.map_subtype_le _ _
  have hIA_disj : Disjoint I₀.toSubmodule A := by
    rw [Submodule.disjoint_def]
    intro x hxI hxA
    obtain ⟨⟨y, hyJ⟩, hyA, rfl⟩ := hxA
    have hyI : (⟨y, hyJ⟩ : J₀.toSubmodule) ∈ I_in_J := hxI
    have hy0 : (⟨y, hyJ⟩ : J₀.toSubmodule) = 0 :=
      Submodule.disjoint_def.mp hAI_in_J.disjoint _ hyI hyA
    exact congrArg Subtype.val hy0
  have hIA_sup : I₀.toSubmodule ⊔ A = J₀.toSubmodule := by
    apply le_antisymm (sup_le (show I₀.toSubmodule ≤ J₀.toSubmodule from hIJ) hA_le_J)
    rintro x hxJ
    have hx_in : (⟨x, hxJ⟩ : J₀.toSubmodule) ∈ I_in_J ⊔ A_in_J := by
      rw [hAI_in_J.codisjoint.eq_top]; trivial
    rw [Submodule.mem_sup] at hx_in
    obtain ⟨u, huI, v, hvA, huv⟩ := hx_in
    have hx_eq : x = u.1 + v.1 := (congrArg Subtype.val huv).symm
    rw [hx_eq]
    exact Submodule.add_mem_sup huI ⟨v, hvA, rfl⟩
  let B_A : LinearMap.BilinForm 𝔽 A := B.restrict A
  have hBA_symm : B_A.IsSymm := ⟨fun u v ↦ hsymm.eq u.1 v.1⟩
  have hBA_nd : B_A.Nondegenerate := by
    have hleft : B_A.SeparatingLeft := by
      intro u hu
      have huJ : u.1 ∈ B.orthogonal J₀.toSubmodule := by
        rw [← hIA_sup, LinearMap.BilinForm.mem_orthogonal_iff]
        intro w hw
        rw [Submodule.mem_sup] at hw
        obtain ⟨z, hzI, a, haA, rfl⟩ := hw
        have hzu : B z u.1 = 0 := by
          have hz_orth : u.1 ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hA_le_J u.2
          exact LinearMap.BilinForm.mem_orthogonal_iff.mp hz_orth z hzI
        have hau : B a u.1 = 0 := (hsymm.eq a u.1).trans (hu ⟨a, haA⟩)
        rw [map_add, LinearMap.add_apply, hzu, hau, add_zero]
      rw [horthJ] at huJ
      have hu0 : u.1 = 0 := Submodule.disjoint_def.mp hIA_disj u.1 huJ u.2
      exact Subtype.ext hu0
    exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (hBA_symm.eq v u).trans (hv u)⟩
  have hAW_compl : IsCompl A (B.orthogonal A) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hsymm.isRefl hBA_nd
  let W : Submodule 𝔽 L := B.orthogonal A
  let B_W : LinearMap.BilinForm 𝔽 W := B.restrict W
  have hBW_symm : B_W.IsSymm := ⟨fun x y ↦ hsymm.eq x.1 y.1⟩
  have hBW_nd : B_W.Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hsymm.isRefl]
    have horthW : B.orthogonal W = A :=
      LinearMap.BilinForm.orthogonal_orthogonal hB hsymm.isRefl (W := A)
    rw [horthW]
    exact hAW_compl.symm
  have hI_le_W : I₀.toSubmodule ≤ W := by
    intro z hzI
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro a haA
    have haJ : a ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hA_le_J haA
    exact (hsymm.eq a z).trans (LinearMap.BilinForm.mem_orthogonal_iff.mp haJ z hzI)
  let I_W : Submodule 𝔽 W := I₀.toSubmodule.comap W.subtype
  have hIW_iso : IsTotallyIsotropic B_W I_W := by
    intro z hz w hw
    have hwJ : w.1 ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hIJ hw
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hwJ z.1 hz
  have hIW_orth : B_W.orthogonal I_W = I_W := by
    ext ⟨w, hwW⟩
    simp only [LinearMap.BilinForm.mem_orthogonal_iff,
      I_W, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hw
      have hwJ : w ∈ B.orthogonal I₀.toSubmodule := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro z hzI
        exact hw ⟨z, hI_le_W hzI⟩ hzI
      rw [horthI, ← hIA_sup, Submodule.mem_sup] at hwJ
      obtain ⟨z, hzI, a, haA, hza⟩ := hwJ
      have haW : a ∈ W := by
        have heq : a = w - z := eq_sub_of_add_eq' hza
        rw [heq]
        exact sub_mem hwW (hI_le_W hzI)
      have ha0 : a = 0 := Submodule.disjoint_def.mp hAW_compl.disjoint a haA haW
      rw [← hza, ha0, add_zero]
      exact hzI
    · intro hwI z hzI
      have hwJ : w ∈ B.orthogonal I₀.toSubmodule := horthI.symm ▸ hIJ hwI
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hwJ z.1 hzI
  obtain ⟨H_W, hHW_compl, hHW_iso⟩ :=
    exists_isCompl_totallyIsotropic B_W hBW_nd hBW_symm I_W hIW_iso hIW_orth
  let H : Submodule 𝔽 L := H_W.map W.subtype
  have hH_le_W : H ≤ W := Submodule.map_subtype_le _ _
  have hH_iso : IsTotallyIsotropic B H := by
    intro x hx y hy
    obtain ⟨⟨hxW, hxHW⟩, hxH_mem, rfl⟩ := hx
    obtain ⟨⟨hyW, hyHW⟩, hyH_mem, rfl⟩ := hy
    exact hHW_iso ⟨hxW, hxHW⟩ hxH_mem ⟨hyW, hyHW⟩ hyH_mem
  have hHJ_compl : IsCompl H J₀.toSubmodule := by
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · intro x hxH hxJ
      have hxW : x ∈ W := hH_le_W hxH
      rw [← hIA_sup, Submodule.mem_sup] at hxJ
      obtain ⟨z, hzI, a, haA, hza⟩ := hxJ
      have haW : a ∈ W := by
        have heq : a = x - z := eq_sub_of_add_eq' hza
        rw [heq]
        exact sub_mem hxW (hI_le_W hzI)
      have ha0 : a = 0 := Submodule.disjoint_def.mp hAW_compl.disjoint a haA haW
      have hxI : x ∈ I₀.toSubmodule := by rw [← hza, ha0, add_zero]; exact hzI
      obtain ⟨⟨x', hx'W⟩, hx'HW, rfl⟩ := hxH
      have hx'IW : (⟨x', hx'W⟩ : W) ∈ I_W := hxI
      have hx'0 : (⟨x', hx'W⟩ : W) = 0 := Submodule.disjoint_def.mp hHW_compl.disjoint _ hx'HW hx'IW
      exact congrArg Subtype.val hx'0
    · rw [eq_top_iff]
      intro y _
      have hyAW : y ∈ A ⊔ W := by
        rw [hAW_compl.codisjoint.eq_top]; trivial
      rw [Submodule.mem_sup] at hyAW
      obtain ⟨a, haA, w, hwW, rfl⟩ := hyAW
      have hwHI : (⟨w, hwW⟩ : W) ∈ H_W ⊔ I_W := by
        rw [hHW_compl.codisjoint.eq_top]; trivial
      rw [Submodule.mem_sup] at hwHI
      obtain ⟨h', hh'HW, i', hi'IW, hsum⟩ := hwHI
      have hw_eq : w = h'.1 + i'.1 := (congrArg Subtype.val hsum).symm
      rw [hw_eq]
      have hmemH : h'.1 ∈ H := ⟨h', hh'HW, rfl⟩
      have hmemJ : a + i'.1 ∈ J₀.toSubmodule := add_mem (hA_le_J haA) (hIJ hi'IW)
      have hrearr : a + (h'.1 + i'.1) = h'.1 + (a + i'.1) := by abel
      rw [hrearr]
      exact Submodule.add_mem_sup hmemH hmemJ
  obtain ⟨D, hBA_s, hBA_n, hisom, hI_iff, hJ_iff⟩ :=
    exists_abelianExt_of_subspaces B hB hsymm hinv H A
      hA_le_J hIA_disj hIA_sup hH_le_W hH_iso hHJ_compl
  exact ⟨H, A, D, hH_iso, hHJ_compl, hIA_disj, hIA_sup, hBA_s, hBA_n, hisom, hI_iff, hJ_iff⟩

end RealizationPropX

end Papers.arxiv_2409_09017
