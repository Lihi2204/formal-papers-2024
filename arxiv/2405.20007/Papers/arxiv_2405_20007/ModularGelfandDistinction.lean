module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Induction.GelfandPair
public import PaperLib.RepresentationTheory.Rep.DirectSum
public import Papers.arxiv_2405_20007.QuadraticDecomposition

import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining

/-!
# Modular Gelfand Pairs and Low-Weight $G_p$-Distinction (Section 3.2)

This module formalizes the foundational definitions and first main proposition from Section 3.2
("$V_{\vec{r}}(k)$ distinguished by characters of $G_p$", `\label{SS2}`) of Shubhanshi Gupta,
*"On the restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`):

* `IsModularGelfandPair`, `isModularGelfandPair_def`, `isModularGelfandPair_iff`,
  `isModularGelfandPair_iff_isGelfandSubgroup`: modular Gelfand pairs over an arbitrary field $k$,
  linked to `FDRep.IsGelfandSubgroup k H`.
* `IsDistinguished`, `isDistinguished_def`, `isDistinguished_iff_exists_ne_zero`,
  `isDistinguished_iff_finrank_pos`, `isDistinguished_one_iff_nontrivial_trivial`,
  `isDistinguished_of_equiv`: Definition `\label{Def}` of $(H, \chi)$-distinction
  $\mathrm{Hom}_H(\pi, \chi) \neq 0$.
* `finrank_intertwiningMap_trivial_resPiSymDetRepFinTwo`,
  `isDistinguished_resPiSymDetRepFinTwo_one_iff`: Proposition (Section 3.2, line 407)
  characterizing $G_p$-distinction and $\dim_k \mathrm{Hom}_{G_p}(V_{(r_1, r_2)}(k), \mathbf{1})$
  for $r_1 + r_2 < p$.
-/

public section

namespace Papers.arxiv_2405_20007

open CategoryTheory Matrix
open scoped MonoidAlgebra TensorProduct DirectSum

universe u v

/-! ### Modular Gelfand Pairs and Distinction -/

section GelfandAndDistinction

/-- A subgroup $H \le G$ forms a modular Gelfand pair $(G, H)$ over a field $k$ if
$\dim_k \mathrm{Hom}_H(\pi, \mathbf{1}) \le 1$ for every irreducible finite-dimensional
$k$-representation $\pi$ of $G$. -/
@[expose]
def IsModularGelfandPair (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k G V), Representation.IsIrreducible ρ →
      Module.finrank k
        (Representation.IntertwiningMap (ρ.comp H.subtype) (Representation.trivial k H k)) ≤ 1

theorem isModularGelfandPair_def (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) :
    IsModularGelfandPair k H =
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), Representation.IsIrreducible ρ →
          Module.finrank k
            (Representation.IntertwiningMap (ρ.comp H.subtype)
              (Representation.trivial k H k)) ≤ 1 :=
  rfl

@[simp]
theorem isModularGelfandPair_iff (k : Type u) {G : Type v} [Field k] [Group G] (H : Subgroup G) :
    IsModularGelfandPair k H ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), Representation.IsIrreducible ρ →
          Module.finrank k
            (Representation.IntertwiningMap (ρ.comp H.subtype)
              (Representation.trivial k H k)) ≤ 1 :=
  Iff.rfl

private noncomputable def fdRepHomEquivIntertwiningMap {k : Type u} {G : Type v}
    [Field k] [Group G] (X Y : FDRep k G) :
    (X ⟶ Y) ≃ₗ[k] Representation.IntertwiningMap X.ρ Y.ρ :=
  (FDRep.forget₂HomLinearEquiv X Y).symm.trans
    (Rep.homLinearEquiv ((forget₂ (FDRep k G) (Rep k G)).obj X)
      ((forget₂ (FDRep k G) (Rep k G)).obj Y))

/-- Over any field $k$, a finite-index subgroup $H \le G$ is a modular Gelfand pair if and only if
it is a Gelfand subgroup in `FDRep k G`. -/
theorem isModularGelfandPair_iff_isGelfandSubgroup (k : Type u) {G : Type v} [Field k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsModularGelfandPair k H ↔ FDRep.IsGelfandSubgroup k H := by
  rw [FDRep.isGelfandSubgroup_iff_finrank_hom_trivial, isModularGelfandPair_iff]
  constructor
  · intro h V hS
    have hIrr : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).mp hS
    have heq : Module.finrank k (Subgroup.resFDRep H V ⟶ FDRep.of (Representation.trivial k H k)) =
        Module.finrank k
          (Representation.IntertwiningMap (V.ρ.comp H.subtype)
            (Representation.trivial k H k)) :=
      (fdRepHomEquivIntertwiningMap (Subgroup.resFDRep H V)
        (FDRep.of (Representation.trivial k H k))).finrank_eq
    rw [heq]
    exact h V V.ρ hIrr
  · intro h V _ _ _ ρ hIrr
    let X : FDRep k G := FDRep.of ρ
    have hSimple : Simple X := (FDRep.simple_iff_isIrreducible X).mpr hIrr
    have heq : Module.finrank k (Subgroup.resFDRep H X ⟶ FDRep.of (Representation.trivial k H k)) =
        Module.finrank k
          (Representation.IntertwiningMap (ρ.comp H.subtype)
            (Representation.trivial k H k)) :=
      (fdRepHomEquivIntertwiningMap (Subgroup.resFDRep H X)
        (FDRep.of (Representation.trivial k H k))).finrank_eq
    rw [← heq]
    exact @h X hSimple

/-- Definition `\label{Def}`: a representation $\rho$ of $G$ is $(H, \chi)$-distinguished along
$\iota : H \to G$ if $\mathrm{Hom}_H(\rho|_H, \chi) \neq 0$. -/
@[expose]
def IsDistinguished {k G H V : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
    (ι : H →* G) (ρ : Representation k G V) (χ : H →* kˣ) : Prop :=
  Nontrivial (Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ))

theorem isDistinguished_def {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ι : H →* G) (ρ : Representation k G V) (χ : H →* kˣ) :
    IsDistinguished ι ρ χ =
      Nontrivial
        (Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ)) :=
  rfl

@[simp]
theorem isDistinguished_iff_exists_ne_zero {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ι : H →* G) (ρ : Representation k G V) (χ : H →* kˣ) :
    IsDistinguished ι ρ χ ↔
      ∃ f : Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ),
        f ≠ 0 := by
  rw [IsDistinguished, nontrivial_iff_exists_ne (0 : _)]

theorem isDistinguished_iff_finrank_pos {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ι : H →* G) (ρ : Representation k G V) (χ : H →* kˣ) :
    IsDistinguished ι ρ χ ↔
      0 < Module.finrank k
        (Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ)) := by
  have _ : FiniteDimensional k
      (Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ)) :=
    Module.Finite.of_injective
      ({ toFun := fun f ↦ f.toLinearMap
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ) →ₗ[k]
          (V →ₗ[k] k))
      (fun f g h ↦ Representation.IntertwiningMap.ext h)
  rw [isDistinguished_iff_exists_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

theorem isDistinguished_one_iff_nontrivial_trivial {k G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ι : H →* G) (ρ : Representation k G V) :
    IsDistinguished ι ρ 1 ↔
      Nontrivial (Representation.IntertwiningMap (ρ.comp ι) (Representation.trivial k H k)) := by
  rw [IsDistinguished, Representation.ofLinearCharacter_one]

/-- Transport of $(H, \chi)$-distinction across an equivalence of restricted representations. -/
theorem isDistinguished_of_equiv {k G H V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : H →* G} {ρ : Representation k G V} {σ : Representation k H W} {χ : H →* kˣ}
    (e : Representation.Equiv (ρ.comp ι) σ)
    (h : ∃ f : Representation.IntertwiningMap σ (Representation.ofLinearCharacter χ), f ≠ 0) :
    IsDistinguished ι ρ χ := by
  rw [isDistinguished_iff_exists_ne_zero]
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp e.toIntertwiningMap, fun h0 ↦ hf ?_⟩
  apply Representation.IntertwiningMap.ext
  ext w
  simpa using congr_arg
    (fun φ : Representation.IntertwiningMap (ρ.comp ι) (Representation.ofLinearCharacter χ) ↦
      φ (e.symm w)) h0

end GelfandAndDistinction

/-! ### Proposition (Section 3.2, line 407): $G_p$-Distinction of $V_{\vec{r}}(k)$ -/

section PropositionLowWeightDistinction

private theorem detPowChar_comp_resGLHom_eq_one_iff (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra (ZMod p) k] (m : ℤ) :
    (detPowChar k m).comp (resGLHom p k) = 1 ↔ ((p - 1 : ℕ) : ℤ) ∣ m := by
  have hinj : Function.Injective (algebraMap (ZMod p) k) := RingHom.injective _
  constructor
  · intro h
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let g : GL (Fin 2) (ZMod p) := TauCeti.diagGL ![u, 1]
    have hg := Units.ext_iff.mp (DFunLike.congr_fun h g)
    have hdet_g : Matrix.GeneralLinearGroup.det g = u := by
      simp [g, TauCeti.det_diagGL]
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, detPowChar_apply, resGLHom_apply,
      Matrix.GeneralLinearGroup.map_det, hdet_g, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_one] at hg
    have hu_zpow : u ^ m = 1 := Units.ext (hinj (hg.trans (map_one _).symm))
    rw [← orderOf_dvd_iff_zpow_eq_one] at hu_zpow
    rwa [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out] at hu_zpow
  · rintro ⟨q, rfl⟩
    ext g
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, detPowChar_apply, resGLHom_apply,
      Matrix.GeneralLinearGroup.map_det, Units.val_one]
    have hpow : (Matrix.GeneralLinearGroup.det g) ^ ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ZMod.units_pow_card_sub_one_eq_one p]
    rw [_root_.zpow_mul, ← map_zpow, hpow, map_one, _root_.one_zpow, Units.val_one]

private theorem symDetRep_zero_comp_equiv (k : Type) [Field k] {H : Type*} [Monoid H]
    (φ : H →* GL (Fin 2) k) (m : ℤ) :
    Nonempty (Representation.Equiv ((symDetRep k 0 m).comp φ)
      (Representation.ofLinearCharacter ((detPowChar k m).comp φ))) := by
  have heq : (symDetRep k 0 m).comp φ =
      Representation.charTwist ((detPowChar k m).comp φ) ((symDetRep k 0 0).comp φ) := by
    ext g v
    simp only [MonoidHom.comp_apply, symDetRep_zero, Representation.charTwist_apply_apply]
  rw [heq]
  have e0 : Representation.Equiv ((symDetRep k 0 0).comp φ) (Representation.trivial k H k) :=
    (symDetRepZeroEquivTrivial k).res φ
  refine ⟨(equivCharTwistOfEquiv _ e0).trans (Representation.Equiv.mk (LinearEquiv.refl k k) ?_)⟩
  intro g
  ext
  simp [Representation.ofLinearCharacter_apply]

private theorem symDetRep_resGL_hom_trivial_finrank (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [Algebra (ZMod p) k] {d : ℕ} (hd : d < p) (m : ℤ) :
    Module.finrank k
        (Representation.IntertwiningMap ((symDetRep k d m).comp (resGLHom p k))
          (Representation.trivial k (GL (Fin 2) (ZMod p)) k)) =
      if d = 0 ∧ ((p - 1 : ℕ) : ℤ) ∣ m then 1 else 0 := by
  let ρ : Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^d (Fin 2 → k)) :=
    (symDetRep k d m).comp (resGLHom p k)
  let τ : Representation k (GL (Fin 2) (ZMod p)) k :=
    Representation.trivial k (GL (Fin 2) (ZMod p)) k
  have hρ_irr : ρ.IsIrreducible := isIrreducible_symDetRep_resGL p k hd m
  have hτ_irr : τ.IsIrreducible := by
    change (Representation.trivial k (GL (Fin 2) (ZMod p)) k).IsIrreducible
    rw [← Representation.ofLinearCharacter_one]
    exact Representation.isIrreducible_ofLinearCharacter 1
  by_cases hcond : d = 0 ∧ ((p - 1 : ℕ) : ℤ) ∣ m
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨rfl, hm⟩
    obtain ⟨e0⟩ := symDetRep_zero_comp_equiv k (resGLHom p k) m
    rw [(detPowChar_comp_resGLHom_eq_one_iff p k m).mpr hm, Representation.ofLinearCharacter_one]
      at e0
    let eHom : Representation.IntertwiningMap ρ τ ≃ₗ[k] Representation.IntertwiningMap τ τ :=
      { toFun := fun f ↦ f.comp e0.symm.toIntertwiningMap
        invFun := fun g ↦ g.comp e0.toIntertwiningMap
        left_inv := fun f ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by simp
        right_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦ by simp
        map_add' := fun f₁ f₂ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ by ext; simp }
    rw [eHom.finrank_eq]
    have hsub : ∀ f : Representation.IntertwiningMap τ τ,
        f = (f (1 : k)) • Representation.IntertwiningMap.id τ := fun f ↦ by
      apply Representation.IntertwiningMap.ext
      refine LinearMap.ext fun x ↦ ?_
      change f x = f 1 * x
      have hmul : x = x • (1 : k) := by simp
      conv_lhs => rw [hmul, map_smul, smul_eq_mul, mul_comm]
    let eEnd : Representation.IntertwiningMap τ τ ≃ₗ[k] k :=
      { toFun := fun f ↦ f 1
        invFun := fun c ↦ c • Representation.IntertwiningMap.id τ
        left_inv := fun f ↦ (hsub f).symm
        right_inv := fun c ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eEnd.finrank_eq, Module.finrank_self]
  · rw [ite_eq_right hcond]
    have hempty : IsEmpty (Representation.Equiv ρ τ) := ⟨fun e ↦ by
      have hdim := e.toLinearEquiv.finrank_eq
      rw [finrank_symPowerFinTwo, Module.finrank_self] at hdim
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨e0⟩ := symDetRep_zero_comp_equiv k (resGLHom p k) m
      have hchar : Nonempty
          (Representation.Equiv
            (Representation.ofLinearCharacter ((detPowChar k m).comp (resGLHom p k)))
            (Representation.ofLinearCharacter 1)) := by
        rw [Representation.ofLinearCharacter_one]
        exact ⟨e0.symm.trans e⟩
      obtain ⟨e1⟩ := hchar
      have heq_char : (detPowChar k m).comp (resGLHom p k) = 1 := by
        ext g
        have h1 := Representation.IntertwiningMap.isIntertwining _ _ e1.toIntertwiningMap g 1
        rw [Representation.ofLinearCharacter_apply, Representation.ofLinearCharacter_apply,
          MonoidHom.one_apply, Units.val_one, one_mul, mul_one] at h1
        exact e1.injective h1
      exact hcond ⟨rfl, (detPowChar_comp_resGLHom_eq_one_iff p k m).mp heq_char⟩⟩
    have hzero : ∀ f : Representation.IntertwiningMap ρ τ, f = 0 := fun f ↦ by
      by_contra hf0
      have hinj : Function.Injective f := (hρ_irr.injective_or_eq_zero f).resolve_right hf0
      have hsurj : Function.Surjective f := (hτ_irr.surjective_or_eq_zero f).resolve_right hf0
      exact hempty.false (Representation.IntertwiningMap.ofBijective f ⟨hinj, hsurj⟩)
    have _ : Subsingleton (Representation.IntertwiningMap ρ τ) :=
      ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- **Proposition (Section 3.2, line 407), dimension formula.**
For $0 \le r_1, r_2 < p$ with $r_1 + r_2 < p$,
$\dim_k \mathrm{Hom}_{G_p}(V_{(r_1, r_2)}(k), \mathbf{1}) = 1$ if $r_1 = r_2$ and
$r_2 \equiv -k \pmod{p - 1}$, and $0$ otherwise. -/
theorem finrank_intertwiningMap_trivial_resPiSymDetRepFinTwo
    (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) (m : ℤ) :
    Module.finrank k
        (Representation.IntertwiningMap
          ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
          (Representation.trivial k (GL (Fin 2) (ZMod p)) k)) =
      if r₁ = r₂ ∧ ((r₂ : ℤ) ≡ -m [ZMOD ((p - 1 : ℕ) : ℤ)]) then 1 else 0 := by
  classical
  obtain ⟨e⟩ := equiv_resPiSymDetRepFinTwo_twist_symm Fq k p hr m
  let σ : ∀ i : Fin (min r₁ r₂ + 1),
      Representation k (GL (Fin 2) (ZMod p)) (Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) :=
    fun i ↦ (symDetRep k (r₁ + r₂ - 2 * i.1) ((i.1 : ℤ) + m)).comp (resGLHom p k)
  let eHom :
      Representation.IntertwiningMap
          ((piSymDetRep Fq k p ![r₁, r₂] m).comp (resGLHom p Fq))
          (Representation.trivial k (GL (Fin 2) (ZMod p)) k) ≃ₗ[k]
        Representation.IntertwiningMap (Representation.directSum σ)
          (Representation.trivial k (GL (Fin 2) (ZMod p)) k) :=
    { toFun := fun f ↦ f.comp e.symm.toIntertwiningMap
      invFun := fun g ↦ g.comp e.toIntertwiningMap
      left_inv := fun f ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ by simp
      right_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦ by simp
      map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [eHom.finrank_eq, (Representation.intertwiningMapFromDirectSumEquiv σ _).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ i : Fin (min r₁ r₂ + 1),
      Module.finrank k
          (Representation.IntertwiningMap (σ i)
            (Representation.trivial k (GL (Fin 2) (ZMod p)) k)) =
        if r₁ + r₂ - 2 * i.1 = 0 ∧ ((p - 1 : ℕ) : ℤ) ∣ (i.1 : ℤ) + m then 1 else 0 :=
    fun i ↦ symDetRep_resGL_hom_trivial_finrank p k (by omega) ((i.1 : ℤ) + m)
  simp_rw [hterm]
  by_cases hcond : r₁ = r₂ ∧ ((r₂ : ℤ) ≡ -m [ZMOD ((p - 1 : ℕ) : ℤ)])
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨rfl, hmod⟩
    have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) + m := by
      have hd := Int.modEq_iff_dvd.mp hmod
      have heq : ((r₁ : ℤ) + m) = -(-m - (r₁ : ℤ)) := by ring
      rw [heq]
      exact Int.dvd_neg.mpr hd
    let i₀ : Fin (min r₁ r₁ + 1) := ⟨r₁, by simp⟩
    rw [Finset.sum_eq_single i₀]
    · have h0 : r₁ + r₁ - 2 * i₀.1 = 0 := by dsimp [i₀]; omega
      simp only [h0, true_and, i₀]
      rw [ite_eq_left hdvd]
    · intro i _ hi
      have hne : r₁ + r₁ - 2 * i.1 ≠ 0 := by
        intro hz
        apply hi
        ext
        dsimp [i₀]
        have hi_le : i.1 ≤ r₁ := by have := Nat.le_of_lt_succ i.2; omega
        omega
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · exfalso
      rcases hi with ⟨h0, hdvd⟩
      have hi_le : i.1 ≤ r₁ ∧ i.1 ≤ r₂ := by
        have := Nat.le_of_lt_succ i.2
        omega
      have hr_eq : r₁ = r₂ := by omega
      subst hr_eq
      have hi_eq : i.1 = r₁ := by omega
      apply hcond
      refine ⟨rfl, Int.modEq_iff_dvd.mpr ?_⟩
      have heq : -m - (r₁ : ℤ) = -((r₁ : ℤ) + m) := by ring
      rw [heq]
      exact Int.dvd_neg.mpr (hi_eq ▸ hdvd)
    · rfl

/-- **Proposition (Section 3.2, line 407), distinction equivalence.**
For $0 \le r_1, r_2 < p$ with $r_1 + r_2 < p$, $V_{(r_1, r_2)}(k)$ is $G_p$-distinguished if and
only if $r_1 = r_2$ and $r_2 \equiv -k \pmod{p - 1}$. -/
theorem isDistinguished_resPiSymDetRepFinTwo_one_iff
    (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) (m : ℤ) :
    IsDistinguished (resGLHom p Fq) (piSymDetRep Fq k p ![r₁, r₂] m) 1 ↔
      r₁ = r₂ ∧ ((r₂ : ℤ) ≡ -m [ZMOD ((p - 1 : ℕ) : ℤ)]) := by
  have _ : FiniteDimensional k (⨂[k] i : Fin 2, Sym[k]^(![r₁, r₂] i) (Fin 2 → k)) :=
    inferInstance
  rw [isDistinguished_iff_finrank_pos, Representation.ofLinearCharacter_one,
    finrank_intertwiningMap_trivial_resPiSymDetRepFinTwo Fq k p hr m]
  split_ifs with h
  · simp [h]
  · simp [h]

end PropositionLowWeightDistinction

end Papers.arxiv_2405_20007

end
