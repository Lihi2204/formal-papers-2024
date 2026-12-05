module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.HasseWeilBombieri

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Ramification
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Galois-Twist Lower Bound on Place Trace Sums (`arXiv:2402.11915`)

This module proves the Bombieri–Weil Galois-twist lower bound on the degree-`m` place trace sums
$N_m(F / \mathbb{F}_q) = \sum_{\deg P \mid m} \deg P$ of an algebraic function field
$F / \mathbb{F}_q$ with exact constant field $\mathbb{F}_q$.

Passing to a finite Galois closure $E / \mathbb{F}_q(x)$ (with separating element $x$) and
extending constants to $\mathbb{F}_{q^{2 d t}}$ where $d = [k_E : \mathbb{F}_q]$, we construct a
single ambient constant extension $\widetilde{E} = E' \cdot \widetilde{k}$ of degree
$e = [E' : K']$ and twist $E'$ by every $\sigma \in \mathrm{Gal}(E' / K')$ via the fixed field
$E_\sigma = \widetilde{E}^{\langle \sigma \otimes \mathrm{Frob} \rangle}$. Applying Bombieri's
upper bound (`card_places_deg_one_le_bombieri`) to every twist $\sigma \notin H$ yields the
matching lower bound $N_{2 d t}(F) \ge q^{2 d t} - C q^{d t}$.

## Main results

* `exists_galois_twist_lower_bound`: existence of $d \ge 1$ and $C \ge 0$ such that
  $q^{2 d t} - C q^{d t} \le N_{2 d t}(F / \mathbb{F}_q)$ for all $t \ge 1$.
* `exists_trace_sum_two_sided_bound`: combined two-sided bound
  $|N_{2 d t}(F / \mathbb{F}_q) - (q^{2 d t} + 1)| \le C q^{d t}$ for all $t \ge 1$.
-/

public section

namespace Papers.arxiv_2402_11915

open TauCeti AlgebraicGeometry
open scoped IntermediateField TensorProduct

/-! ### 1. Rational Places of `k(x)` and Finite-Field Frobenius -/

/-- The rational function field `k⟮x⟯` (for `x` transcendental over a finite field `k`) has
exactly `Fintype.card k + 1` places of degree one. -/
private lemma numPlacesDegOne_adjoin_transcendental {k E : Type*} [Field k] [Fintype k] [Field E]
    [Algebra k E] {x : E} (hx : Transcendental k x) :
    numPlacesDegOne k k⟮x⟯ = Fintype.card k + 1 := by
  classical
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let τ : Place k (RatFunc k) ≃ Place k k⟮x⟯ :=
    Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv fun c ↦ e.commutes c
  have hdeg : ∀ P : Place k (RatFunc k), (τ P).degree = P.degree :=
    Place.degree_equivOfRingEquiv _ _ _
  let e1 : {P : Place k (RatFunc k) // P.degree = 1} ≃ {Q : Place k k⟮x⟯ // Q.degree = 1} :=
    { toFun := fun P ↦ ⟨τ P.1, (hdeg P.1).trans P.2⟩
      invFun := fun Q ↦ ⟨τ.symm Q.1, by
        have := hdeg (τ.symm Q.1); rw [τ.apply_symm_apply] at this; exact this.symm.trans Q.2⟩
      left_inv := fun P ↦ Subtype.ext (τ.symm_apply_apply P.1)
      right_inv := fun Q ↦ Subtype.ext (τ.apply_symm_apply Q.1) }
  have hfin : {Q : Place k k⟮x⟯ | Q.degree = 1}.Finite :=
    finite_places_deg_one hx.isFunctionField_adjoin
  rw [numPlacesDegOne_eq_ncard, ← Nat.card_coe_set_eq]
  change Nat.card {Q : Place k k⟮x⟯ // Q.degree = 1} = Fintype.card k + 1
  rw [Nat.card_congr ((Place.ratFuncDegreeOneEquiv k).trans e1).symm,
    Nat.card_eq_fintype_card, Fintype.card_option]

/-- For finite fields `k' / k` with `Nat.card k' = (Fintype.card k) ^ e` (`1 ≤ e`), the
`q`-Frobenius automorphism `φ : k' ≃ₐ[k] k'` (`x ↦ x ^ q`) has order `e` and fixes only `k`. -/
private lemma exists_frob_generator_of_card_eq_pow {k k' : Type*} [Field k] [Fintype k]
    [Field k'] [Fintype k'] [Algebra k k'] {e : ℕ} (he : 1 ≤ e)
    (hcard : Fintype.card k' = Fintype.card k ^ e) :
    ∃ φ : k' ≃ₐ[k] k',
      (∀ x : k', φ x = x ^ Fintype.card k) ∧
      orderOf φ = e ∧
      ∀ c : k', φ c = c → c ∈ Set.range (algebraMap k k') := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let p := ringChar k
  have hch_k : CharP k p := ringChar.charP k
  obtain ⟨s, hp, hps⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hch_k
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  let φ_hom : k' →ₐ[k] k' :=
    { toFun := fun x ↦ x ^ q
      map_one' := one_pow q
      map_mul' := fun a b ↦ mul_pow a b q
      map_zero' := zero_pow (by omega)
      map_add' := fun a b ↦ by
        rw [show q = p ^ (s : ℕ) from hps, add_pow_char_pow]
      commutes' := fun c ↦ by
        rw [← map_pow, FiniteField.pow_card] }
  have hφ_inj : Function.Injective φ_hom := φ_hom.toRingHom.injective
  let φ : k' ≃ₐ[k] k' :=
    AlgEquiv.ofBijective φ_hom ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
  have hφ_apply : ∀ x : k', φ x = x ^ q := fun _ ↦ rfl
  have hφ_pow : ∀ (j : ℕ) (x : k'), (φ ^ j) x = x ^ (q ^ j) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hφ_apply, ← pow_mul, ← pow_succ]
  have hφ_e : φ ^ e = 1 := by
    ext x
    rw [hφ_pow, AlgEquiv.one_apply, ← hcard, FiniteField.pow_card]
  have hord : orderOf φ = e := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hφ_e)
    by_contra hndvd
    have hlt : orderOf φ < e :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hφ_e))
        fun heq ↦ hndvd (heq ▸ dvd_rfl)
    have hpos : 0 < orderOf φ := orderOf_pos φ
    let P : Polynomial k' := Polynomial.X ^ (q ^ orderOf φ) - Polynomial.X
    have hP_deg : P.natDegree = q ^ orderOf φ := by
      have hgt : 1 < q ^ orderOf φ := one_lt_pow₀ (by omega) hpos.ne'
      simp only [P]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact hgt),
        Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg
      have : 0 < q ^ orderOf φ := pow_pos (by omega) _
      omega
    have hsub : (Finset.univ : Finset k') ⊆ P.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      have hx := congr_arg (fun f : k' ≃ₐ[k] k' ↦ f x) (pow_orderOf_eq_one φ)
      rw [hφ_pow, AlgEquiv.one_apply] at hx
      simp [P, hx]
    have hcard_le : Fintype.card k' ≤ q ^ orderOf φ := by
      calc Fintype.card k' = (Finset.univ : Finset k').card := (Finset.card_univ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q ^ orderOf φ := hP_deg
    have hlt_pow : q ^ orderOf φ < q ^ e := Nat.pow_lt_pow_right hq2 hlt
    have hcard_q : Fintype.card k' = q ^ e := hcard
    omega
  have hfix : ∀ c : k', φ c = c → c ∈ Set.range (algebraMap k k') := by
    let P : Polynomial k' := Polynomial.X ^ q - Polynomial.X
    have hP_deg : P.natDegree = q := by
      simp only [P]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          omega),
        Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    let img : Finset k' := Finset.univ.image (algebraMap k k')
    have himg_card : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap k k').injective, Finset.card_univ]
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      have ha_pow : a ^ q = a := FiniteField.pow_card a
      simp [P, ← map_pow, ha_pow]
    have hcard_roots : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have hroots_eq : P.roots.toFinset = img :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega) |>.symm
    intro c hc
    have hc_root : c ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hφ_apply c ▸ hc]
    rw [hroots_eq] at hc_root
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc_root
    exact ⟨a, rfl⟩
  exact ⟨φ, hφ_apply, hord, hfix⟩

/-- Tensor-product isomorphism `F ⊗[k] k' ≃ₐ[k] F'` for a finite separable constant extension
`F' = F · k'` with exact constant field `k` in `F`, yielding an automorphism lift of any pair
`(σ, φ)`. -/
private lemma exists_tensor_lift_algEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [Algebra.IsSeparable k k']
    (hex : IsIntegrallyClosedIn k F) (hcomp : constantCompositum F k' F' = ⊤)
    (σ : F ≃ₐ[k] F) (φ : k' ≃ₐ[k] k') :
    ∃ τ : F' ≃ₐ[k] F',
      (∀ z : F, τ (algebraMap F F' z) = algebraMap F F' (σ z)) ∧
      (∀ c : k', τ (algebraMap k' F' c) = algebraMap k' F' (φ c)) := by
  classical
  let b := Module.finBasis k k'
  let B := constantBasis hex hcomp b
  let prodMap : F ⊗[k] k' →ₐ[k] F' :=
    Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F')
      (IsScalarTower.toAlgHom k k' F')
  let toTens : F' → F ⊗[k] k' := fun z ↦ ∑ i, B.repr z i ⊗ₜ[k] b i
  have hleft : Function.LeftInverse toTens prodMap := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul x c =>
      dsimp only [toTens, prodMap]
      rw [Algebra.TensorProduct.productMap_apply_tmul, IsScalarTower.coe_toAlgHom',
        IsScalarTower.coe_toAlgHom']
      have hrepr : ∀ i, B.repr (algebraMap F F' x * algebraMap k' F' c) i =
          x * algebraMap k F (b.repr c i) := fun i ↦ by
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
          constantBasis_repr_algebraMap]
      calc ∑ i, B.repr (algebraMap F F' x * algebraMap k' F' c) i ⊗ₜ[k] b i
          = ∑ i, (x * algebraMap k F (b.repr c i)) ⊗ₜ[k] b i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]
        _ = ∑ i, x ⊗ₜ[k] (b.repr c i • b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
        _ = x ⊗ₜ[k] (∑ i, b.repr c i • b i) := (TensorProduct.tmul_sum _ _ _).symm
        _ = x ⊗ₜ[k] c := by rw [b.sum_repr]
    | add u v hu hv =>
      dsimp only [toTens] at hu hv ⊢
      rw [map_add, map_add]
      have hsum : ∀ i, (B.repr (prodMap u) + B.repr (prodMap v)) i ⊗ₜ[k] b i =
          B.repr (prodMap u) i ⊗ₜ[k] b i + B.repr (prodMap v) i ⊗ₜ[k] b i := fun i ↦ by
        rw [Finsupp.add_apply, TensorProduct.add_tmul]
      rw [Finset.sum_congr rfl fun i _ ↦ hsum i, Finset.sum_add_distrib, hu, hv]
  have hright : Function.RightInverse toTens prodMap := by
    intro z
    dsimp only [toTens]
    rw [map_sum]
    conv_rhs => rw [← B.sum_repr z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, IsScalarTower.coe_toAlgHom',
      IsScalarTower.coe_toAlgHom', constantBasis_apply, Algebra.smul_def]
  let e : F ⊗[k] k' ≃ₐ[k] F' :=
    AlgEquiv.ofBijective prodMap ⟨hleft.injective, hright.surjective⟩
  let τ : F' ≃ₐ[k] F' := e.symm.trans ((Algebra.TensorProduct.congr σ φ).trans e)
  refine ⟨τ, fun z ↦ ?_, fun c ↦ ?_⟩
  · have hz : e (z ⊗ₜ[k] (1 : k')) = algebraMap F F' z := by
      change prodMap (z ⊗ₜ[k] 1) = _
      simp [prodMap]
    change e (Algebra.TensorProduct.congr σ φ (e.symm (algebraMap F F' z))) = _
    rw [← hz, e.symm_apply_apply]
    change e (Algebra.TensorProduct.map σ.toAlgHom φ.toAlgHom (z ⊗ₜ[k] (1 : k'))) = _
    rw [Algebra.TensorProduct.map_tmul]
    change prodMap (σ z ⊗ₜ[k] φ 1) = _
    rw [map_one]
    simp [prodMap]
  · have hc : e ((1 : F) ⊗ₜ[k] c) = algebraMap k' F' c := by
      change prodMap (1 ⊗ₜ[k] c) = _
      simp [prodMap]
    change e (Algebra.TensorProduct.congr σ φ (e.symm (algebraMap k' F' c))) = _
    rw [← hc, e.symm_apply_apply]
    change e (Algebra.TensorProduct.map σ.toAlgHom φ.toAlgHom ((1 : F) ⊗ₜ[k] c)) = _
    rw [Algebra.TensorProduct.map_tmul]
    change prodMap (σ 1 ⊗ₜ[k] φ c) = _
    rw [map_one]
    simp [prodMap]

/-- Any two `k`-algebra homomorphisms from a constant compositum `F' = F · k'` that agree on `F`
and `k'` are equal. -/
private lemma algEquiv_ext_of_constantCompositum_eq_top {k k' F F' : Type*} [Field k] [Field k']
    [Field F] [Field F'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    (hcomp : constantCompositum F k' F' = ⊤) {τ₁ τ₂ : F' ≃ₐ[k] F'}
    (hF : ∀ z : F, τ₁ (algebraMap F F' z) = τ₂ (algebraMap F F' z))
    (hk' : ∀ c : k', τ₁ (algebraMap k' F' c) = τ₂ (algebraMap k' F' c)) :
    τ₁ = τ₂ := by
  let S : IntermediateField k F' :=
    { carrier := {x : F' | τ₁ x = τ₂ x}
      mul_mem' := fun {a b} ha hb ↦ by
        change τ₁ (a * b) = τ₂ (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change τ₁ 1 = τ₂ 1; rw [map_one, map_one]
      add_mem' := fun {a b} ha hb ↦ by
        change τ₁ (a + b) = τ₂ (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change τ₁ 0 = τ₂ 0; rw [map_zero, map_zero]
      algebraMap_mem' := fun c ↦ by
        change τ₁ (algebraMap k F' c) = τ₂ (algebraMap k F' c); rw [τ₁.commutes, τ₂.commutes]
      inv_mem' := fun {a} ha ↦ by
        change τ₁ a⁻¹ = τ₂ a⁻¹; rw [map_inv₀, map_inv₀, ha] }
  have hS_F : ∀ z : F, algebraMap F F' z ∈ S := fun z ↦ hF z
  let SF : IntermediateField F F' := S.toSubfield.toIntermediateField hS_F
  have hle : constantCompositum F k' F' ≤ SF :=
    (constantCompositum_le_iff F k' F').mpr fun c ↦ hk' c
  rw [hcomp] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x))

/-! ### 2. Single-Ambient-Extension Galois-Twist Lower Bound Over `|k'| = r ^ 2` -/

/-- Opaque fixed field of `⟨τ⟩` so `isDefEq` never unfolds `τ` inside `constantCompositum`. -/
private noncomputable def zpowersFixedField {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ : E ≃ₐ[K] E) : IntermediateField K E :=
  IntermediateField.fixedField (Subgroup.zpowers τ)

private lemma finrank_zpowersFixedField {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (τ : E ≃ₐ[K] E) :
    Module.finrank (zpowersFixedField τ) E = orderOf τ :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers τ)).trans (Nat.card_zpowers τ)

private lemma zpowersFixedField_apply {K E : Type*} [Field K] [Field E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (z : zpowersFixedField τ) : τ (z : E) = (z : E) :=
  z.2 ⟨τ, Subgroup.mem_zpowers τ⟩

private lemma fixingSubgroup_zpowersFixedField {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (τ : E ≃ₐ[K] E) :
    IntermediateField.fixingSubgroup (zpowersFixedField τ) = Subgroup.zpowers τ :=
  IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers τ)

private lemma intermediateField_eq_top_of_finrank_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (S : IntermediateField K L)
    (h : Module.finrank K S = Module.finrank K L) : S = ⊤ := by
  have htop : S.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq h
  exact eq_top_iff.mpr fun y _ ↦ (SetLike.ext_iff.mp htop y).mpr trivial

private lemma intermediateField_eq_bot_of_finrank_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (S : IntermediateField K L)
    (h : Module.finrank K S = 1) : S = ⊥ := by
  have hle : (⊥ : IntermediateField K L).toSubmodule ≤ S.toSubmodule :=
    fun _ hx ↦ (bot_le : (⊥ : IntermediateField K L) ≤ S) hx
  have hbot : (⊥ : IntermediateField K L).toSubmodule = S.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      change Module.finrank K (⊥ : IntermediateField K L) = Module.finrank K S
      rw [IntermediateField.finrank_bot, h])
  exact eq_bot_iff.mpr fun y hy ↦ (SetLike.ext_iff.mp hbot y).mpr hy

/-- For a twist fixed field `E_tw = fixedField ⟨τ⟩` inside `Et = E_tw · kt`, a place `Qt` of
`Et / k'` whose `kt`-place `cEq Qt` has degree `1` is fixed by `τ` iff its restriction to `E_tw`
has degree `1`. -/
private lemma twist_smul_eq_iff_deg_one
    {k' K' Et : Type*} [Field k'] [Field K'] [Field Et]
    [Algebra k' K'] [Algebra k' Et] [Algebra K' Et] [IsScalarTower k' K' Et]
    [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Normal k' kt]
    [Algebra.IsSeparable k' kt]
    (τ : Et ≃ₐ[K'] Et) (e : ℕ) (he_pos : 0 < e) (hτ_ord : orderOf τ = e)
    (hff_tw : IsFunctionField k' (zpowersFixedField τ))
    (hex_tw : IsIntegrallyClosedIn k' (zpowersFixedField τ))
    (hcomp_tw : constantCompositum (zpowersFixedField τ) kt Et = ⊤)
    (Qt : Place k' Et) (hQt_deg1 : (Place.constantsEquiv k' kt Et Qt).degree = 1) :
    τ • Qt = Qt ↔ (Qt.restrict k' (zpowersFixedField τ)).degree = 1 := by
  classical
  let E_tw := zpowersFixedField τ
  let C_grp : Subgroup (Et ≃ₐ[K'] Et) := Subgroup.zpowers τ
  let cEq : Place k' Et ≃ Place kt Et := Place.constantsEquiv k' kt Et
  let Q_tw := Qt.restrict k' E_tw
  constructor
  · intro hfix
    let e_res := Place.residueFieldEquivOfDegreeEqOne (cEq Qt) hQt_deg1
    have hres_eq : (cEq Qt).restrict k' E_tw = Q_tw :=
      (Place.restrict_eq_iff_integers_le k' E_tw (cEq Qt) Q_tw).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E_tw Qt f).mp hf
    let φ_tw' : ((cEq Qt).restrict k' E_tw).ResidueField →ₐ[k'] kt :=
      { toRingHom := e_res.symm.toRingHom.comp
          (algebraMap ((cEq Qt).restrict k' E_tw).ResidueField (cEq Qt).ResidueField)
        commutes' := fun c ↦ by
          change e_res.symm (algebraMap ((cEq Qt).restrict k' E_tw).ResidueField
            (cEq Qt).ResidueField (algebraMap k' _ c)) = algebraMap k' kt c
          rw [Place.algebraMap_residueField_algebraMap,
            ← Place.residueFieldEquivOfDegreeEqOne_apply (cEq Qt) hQt_deg1]
          exact e_res.symm_apply_apply _ }
    let φ_tw : Q_tw.ResidueField →ₐ[k'] kt := hres_eq ▸ φ_tw'
    have hfib_deg := Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
      hff_tw hex_tw hcomp_tw Q_tw φ_tw
    have hcard_le1 : {Rt' : Place kt Et | Rt'.restrict k' E_tw = Q_tw}.ncard ≤ 1 := by
      have hsub : {Rt' : Place kt Et | Rt'.restrict k' E_tw = Q_tw} ⊆ {cEq Qt} := by
        intro Rt' hRt'
        rw [Set.mem_singleton_iff]
        let Rt := cEq.symm Rt'
        have hRt_res : Rt.restrict k' E_tw = Q_tw := by
          have h1 : Rt'.restrict k' E_tw = Q_tw := hRt'
          rw [← h1]
          exact (Place.restrict_eq_iff_integers_le k' E_tw Rt _).mpr fun f hf ↦ by
            rw [Place.integers_constantsEquiv_symm]
            exact (Place.mem_integers_restrict_iff k' E_tw Rt' f).mp hf
        have hgal_tw : IsGalois E_tw Et := by
          refine IsGalois.of_fixedField_eq_bot (F := E_tw) (E := Et) ?_
          have hfin_ext : Module.finrank E_tw Et = e := by
            rw [finrank_zpowersFixedField τ, hτ_ord]
          let ιC : C_grp → (Et ≃ₐ[E_tw] Et) := fun g ↦ { g.1 with commutes' := fun a ↦ a.2 g }
          have hιC_inj : Function.Injective ιC := fun g₁ g₂ h ↦
            Subtype.ext (AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[E_tw] Et ↦ f x) h)
          have hcard_ge : e ≤ Nat.card (Et ≃ₐ[E_tw] Et) := by
            have : Fintype (Et ≃ₐ[E_tw] Et) := Fintype.ofFinite _
            have : Fintype C_grp := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card]
            calc e = Nat.card C_grp := (by rw [Nat.card_zpowers, hτ_ord])
              _ = Fintype.card C_grp := Nat.card_eq_fintype_card
              _ ≤ Fintype.card (Et ≃ₐ[E_tw] Et) := Fintype.card_le_of_injective ιC hιC_inj
          have hfix_top : Module.finrank
              (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[E_tw] Et))) Et =
              Nat.card (Et ≃ₐ[E_tw] Et) := by
            rw [IntermediateField.finrank_fixedField_eq_card]
            exact Nat.card_congr Subgroup.topEquiv.toEquiv
          have hmul := Module.finrank_mul_finrank E_tw
            (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[E_tw] Et))) Et
          rw [hfin_ext, hfix_top] at hmul
          have hpos : 0 < Module.finrank E_tw
              (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[E_tw] Et))) :=
            Module.finrank_pos
          have h1 : Module.finrank E_tw
              (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[E_tw] Et))) = 1 := by
            nlinarith
          exact intermediateField_eq_bot_of_finrank_eq_one _ h1
        obtain ⟨γ, hγ⟩ := Place.exists_smul_eq_of_restrict_eq (k := k') (F := E_tw) hRt_res.symm
        have hγ_mem : γ.restrictScalars K' ∈ C_grp := by
          have hfix_sub : IntermediateField.fixingSubgroup E_tw = C_grp :=
            fixingSubgroup_zpowersFixedField τ
          rw [← hfix_sub]
          intro ⟨x, hx⟩
          exact γ.commutes ⟨x, hx⟩
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hγ_mem
        have hτ_fix_zpow : ∀ n : ℤ, (τ ^ n) • Qt = Qt := by
          intro n
          have hinv : τ⁻¹ • Qt = Qt := by
            calc τ⁻¹ • Qt = τ⁻¹ • (τ • Qt) := by rw [hfix]
              _ = Qt := inv_smul_smul _ _
          cases n with
          | ofNat k =>
            rw [Int.ofNat_eq_natCast, zpow_natCast]
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, mul_smul, hfix, ih]
          | negSucc k =>
            rw [zpow_negSucc, ← inv_pow]
            induction (k + 1) with
            | zero => simp
            | succ k ih => rw [pow_succ, mul_smul, hinv, ih]
        have hγQ : γ • Qt = Qt := by
          rw [← Place.restrictScalars_smul (E := E_tw) γ Qt, ← hm]
          exact hτ_fix_zpow m
        have hReq : Rt = Qt := hγ.symm.trans hγQ
        simpa [Rt] using congr_arg cEq hReq
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    have hdeg_pos : 1 ≤ Q_tw.degree := by
      have := Place.finiteDimensional_residueField Q_tw hff_tw
      exact Place.one_le_degree Q_tw
    change {Rt' : Place kt Et | Rt'.restrict k' E_tw = Q_tw}.ncard = Q_tw.degree at hfib_deg
    change Q_tw.degree = 1
    omega
  · intro hdeg1
    have hu := Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hff_tw hcomp_tw hdeg1
    have h1 : (cEq Qt).restrict k' E_tw = Q_tw :=
      (Place.restrict_eq_iff_integers_le k' E_tw (cEq Qt) Q_tw).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E_tw Qt f).mp hf
    have h2 : (cEq (τ • Qt)).restrict k' E_tw = Q_tw := by
      have hτ_tw : (τ • Qt).restrict k' E_tw = Q_tw := by
        let τ_tw : Et ≃ₐ[E_tw] Et :=
          { τ with commutes' := fun a ↦ zpowersFixedField_apply τ a }
        have hsm : τ • Qt = τ_tw • Qt := by
          rw [← Place.restrictScalars_smul (E := E_tw) τ_tw Qt]; rfl
        rw [hsm, Place.restrict_smul]
      rw [← hτ_tw]
      exact (Place.restrict_eq_iff_integers_le k' E_tw (cEq (τ • Qt)) _).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E_tw (τ • Qt) f).mp hf
    exact cEq.injective (hu.unique h2 h1)

/-- Fiber structure over an unramified degree-1 place `P` of `K' / k'` in the constant extension
`Et = E' · kt`: cardinality `e = [E' : K']`, every `kt`-place above `P` has degree `1`, and every
`k'`-place `Qt` above `P` is fixed by a unique twist `ιG σ * Frob`. -/
private lemma fiber_props_of_unramified
    {k' K' E' Et : Type*} [Field k'] [Fintype k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' Et] [Algebra K' Et] [Algebra E' Et]
    [IsScalarTower k' K' Et] [IsScalarTower k' E' Et] [IsScalarTower K' E' Et]
    [FiniteDimensional K' E'] [IsGalois K' E'] [FiniteDimensional E' Et]
    [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Normal k' kt]
    [Algebra.IsSeparable k' kt] [Fintype kt]
    (hK' : IsFunctionField k' K') (hE' : IsFunctionField k' E')
    (hexE' : IsIntegrallyClosedIn k' E') (hcomp_Et : constantCompositum E' kt Et = ⊤)
    (e : ℕ) (he_pos : 1 ≤ e) (hcard_G : Fintype.card (E' ≃ₐ[K'] E') = e)
    (hcard_kt : Fintype.card kt = Fintype.card k' ^ e)
    (hgal_Kt : IsGalois (constantCompositum K' kt Et) Et)
    (ιG : (E' ≃ₐ[K'] E') → (Et ≃ₐ[K'] Et)) (Frob : Et ≃ₐ[K'] Et)
    (ιG_Kt : (E' ≃ₐ[K'] E') →* (Et ≃ₐ[constantCompositum K' kt Et] Et))
    (hιG_Kt_surj : Function.Surjective ιG_Kt)
    (hιG_Kt_eq : ∀ σ x, ιG_Kt σ x = ιG σ x)
    (P : Place k' K') (hP1 : P.degree = 1)
    (hPunram : ∀ Q : Place k' E', Q.restrict k' K' = P → Place.ramificationIdx K' Q = 1) :
    {Qt : Place k' Et | Qt.restrict k' K' = P}.ncard = e ∧
    (∀ Qt : Place k' Et, Qt.restrict k' K' = P → (Place.constantsEquiv k' kt Et Qt).degree = 1) ∧
    (∀ Qt : Place k' Et, Qt.restrict k' K' = P →
      ∃! σ : E' ≃ₐ[K'] E', (ιG σ * Frob) • Qt = Qt) := by
  classical
  let cEq : Place k' Et ≃ Place kt Et := Place.constantsEquiv k' kt Et
  let Kt := constantCompositum K' kt Et
  let : Algebra kt Kt := constantCompositumAlgebra K' kt Et
  have : IsScalarTower k' kt Kt := isScalarTower_base_constantCompositum k' K' kt Et
  have : IsScalarTower kt Kt Et := isScalarTower_constantCompositum K' kt Et
  have hcomp_Kt : constantCompositum K' kt Kt = ⊤ :=
    (constantCompositum_eq_top_iff K' kt Et Kt).mpr rfl
  have he_eq : Module.finrank K' E' = e := by
    rw [← IsGalois.card_aut_eq_finrank K' E', Nat.card_eq_fintype_card, hcard_G]
  have hQ_embed : ∀ Q : Place k' E', Q.restrict k' K' = P →
      Nonempty (Q.ResidueField →ₐ[k'] kt) := by
    intro Q hQ
    have : FiniteDimensional k' Q.ResidueField := Place.finiteDimensional_residueField Q hE'
    have hdeg_eq : Q.degree = Place.relativeDegree k' K' Q := by
      rw [Place.degree_eq_finrank, Place.relativeDegree_def]
      have hmul := Module.finrank_mul_finrank k' (Q.restrict k' K').ResidueField Q.ResidueField
      have hres_deg : (Q.restrict k' K').degree = 1 := hQ.symm ▸ hP1
      rw [← Place.degree_eq_finrank, hres_deg, one_mul] at hmul
      exact hmul.symm
    have hdvd : Module.finrank k' Q.ResidueField ∣ e := by
      rw [← Place.degree_eq_finrank, hdeg_eq, ← he_eq]
      have h2 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k') (F := K') Q
      rw [hQ] at h2
      exact ⟨{Q' : Place k' E' | Q'.restrict k' K' = P}.ncard * Place.ramificationIdx K' Q, by
        linarith [h2]⟩
    exact exists_algHom_of_finrank_dvd he_pos hcard_kt hdvd
  have hdeg1 : ∀ Qt : Place k' Et, Qt.restrict k' K' = P → (cEq Qt).degree = 1 := by
    intro Qt hQt
    have hres_eq : (cEq Qt).restrict k' E' = Qt.restrict k' E' :=
      (Place.restrict_eq_iff_integers_le k' E' (cEq Qt) _).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E' Qt f).mp hf
    obtain ⟨φQ⟩ := hQ_embed ((cEq Qt).restrict k' E')
      (by rw [hres_eq, Place.restrict_restrict]; exact hQt)
    exact Place.degree_eq_one_of_constantCompositum_eq_top hE' hexE' hcomp_Et (cEq Qt) φQ
  have hfin_fib : {Qt : Place k' Et | Qt.restrict k' K' = P}.Finite :=
    Place.finite_setOf_restrict_eq k' K' P
  have hfin_E' : {Q : Place k' E' | Q.restrict k' K' = P}.Finite :=
    Place.finite_setOf_restrict_eq k' K' P
  have hcard_fib : {Qt : Place k' Et | Qt.restrict k' K' = P}.ncard = e := by
    rw [Set.ncard_eq_toFinset_card _ hfin_fib]
    have hmap : ∀ Qt ∈ hfin_fib.toFinset, Qt.restrict k' E' ∈ hfin_E'.toFinset := by
      intro Qt hQt
      rw [hfin_E'.mem_toFinset]
      change (Qt.restrict k' E').restrict k' K' = P
      rw [Place.restrict_restrict]
      exact hfin_fib.mem_toFinset.mp hQt
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hterm : ∀ Q ∈ hfin_E'.toFinset,
        (hfin_fib.toFinset.filter fun Qt ↦ Qt.restrict k' E' = Q).card =
          Place.ramificationIdx K' Q * Place.relativeDegree k' K' Q := by
      intro Q hQ
      have hQP : Q.restrict k' K' = P := hfin_E'.mem_toFinset.mp hQ
      rw [hPunram Q hQP, one_mul]
      have hdeg_Q : Place.relativeDegree k' K' Q = Q.degree := by
        rw [Place.degree_eq_finrank, Place.relativeDegree_def]
        have hmul := Module.finrank_mul_finrank k' (Q.restrict k' K').ResidueField Q.ResidueField
        have hres_deg : (Q.restrict k' K').degree = 1 := hQP.symm ▸ hP1
        rw [← Place.degree_eq_finrank, hres_deg, one_mul] at hmul
        exact hmul
      rw [hdeg_Q]
      obtain ⟨φQ⟩ := hQ_embed Q hQP
      have hbij : (hfin_fib.toFinset.filter fun Qt ↦ Qt.restrict k' E' = Q).card =
          {Qt' : Place kt Et | Qt'.restrict k' E' = Q}.ncard := by
        have hfin_kt := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hE' hcomp_Et Q
        rw [Set.ncard_eq_toFinset_card _ hfin_kt]
        refine Finset.card_bij (fun Qt _ ↦ cEq Qt) ?_ ?_ ?_
        · intro Qt hQt
          rw [hfin_kt.mem_toFinset]
          have h1 : Qt.restrict k' E' = Q := (Finset.mem_filter.mp hQt).2
          rw [← h1]
          exact (Place.restrict_eq_iff_integers_le k' E' (cEq Qt) _).mpr fun f hf ↦ by
            rw [Place.integers_constantsEquiv]
            exact (Place.mem_integers_restrict_iff k' E' Qt f).mp hf
        · intro a _ b _ hab; exact cEq.injective hab
        · intro Qt' hQt'
          refine ⟨cEq.symm Qt', Finset.mem_filter.mpr ⟨hfin_fib.mem_toFinset.mpr ?_, ?_⟩,
            cEq.apply_symm_apply Qt'⟩
          · have hres : (cEq.symm Qt').restrict k' E' = Q := by
              have h1 : Qt'.restrict k' E' = Q := hfin_kt.mem_toFinset.mp hQt'
              rw [← h1]
              exact (Place.restrict_eq_iff_integers_le k' E' (cEq.symm Qt') _).mpr fun f hf ↦ by
                rw [Place.integers_constantsEquiv_symm]
                exact (Place.mem_integers_restrict_iff k' E' Qt' f).mp hf
            change (cEq.symm Qt').restrict k' K' = P
            rw [← Place.restrict_restrict (k₀ := k') (k₁ := k') (k₂ := k') (F₀ := K') (F₁ := E')
              (cEq.symm Qt'), hres, hQP]
          · have h1 : Qt'.restrict k' E' = Q := hfin_kt.mem_toFinset.mp hQt'
            rw [← h1]
            exact (Place.restrict_eq_iff_integers_le k' E' (cEq.symm Qt') _).mpr fun f hf ↦ by
              rw [Place.integers_constantsEquiv_symm]
              exact (Place.mem_integers_restrict_iff k' E' Qt' f).mp hf
      rw [hbij]
      exact Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top hE' hexE'
        hcomp_Et Q φQ
    rw [Finset.sum_congr rfl hterm, ← he_eq]
    exact Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k' K' P
      (fun Q ↦ hfin_E'.mem_toFinset)
  have huniq : ∀ Qt : Place k' Et, Qt.restrict k' K' = P →
      ∃! σ : E' ≃ₐ[K'] E', (ιG σ * Frob) • Qt = Qt := by
    intro Qt hQt
    have htrans : ∀ Qt₁ Qt₂ : Place k' Et, Qt₁.restrict k' K' = P → Qt₂.restrict k' K' = P →
        ∃ σ : E' ≃ₐ[K'] E', ιG σ • Qt₁ = Qt₂ := by
      intro Qt₁ Qt₂ h₁ h₂
      have hu := Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
        hK' hcomp_Kt hP1
      have hr1 : ((cEq Qt₁).restrict kt Kt).restrict k' K' = P := by
        rw [← h₁]
        exact (Place.restrict_eq_iff_integers_le k' K' ((cEq Qt₁).restrict kt Kt) _).mpr
          fun f hf ↦ by
            have h := (Place.mem_integers_restrict_iff k' K' Qt₁ f).mp hf
            rw [IsScalarTower.algebraMap_apply K' Kt Et f] at h
            refine (Place.mem_integers_restrict_iff kt Kt (cEq Qt₁) (algebraMap K' Kt f)).mpr ?_
            rw [Place.integers_constantsEquiv]
            exact h
      have hr2 : ((cEq Qt₂).restrict kt Kt).restrict k' K' = P := by
        rw [← h₂]
        exact (Place.restrict_eq_iff_integers_le k' K' ((cEq Qt₂).restrict kt Kt) _).mpr
          fun f hf ↦ by
            have h := (Place.mem_integers_restrict_iff k' K' Qt₂ f).mp hf
            rw [IsScalarTower.algebraMap_apply K' Kt Et f] at h
            refine (Place.mem_integers_restrict_iff kt Kt (cEq Qt₂) (algebraMap K' Kt f)).mpr ?_
            rw [Place.integers_constantsEquiv]
            exact h
      have hKt_eq : (cEq Qt₁).restrict kt Kt = (cEq Qt₂).restrict kt Kt := hu.unique hr1 hr2
      obtain ⟨ψ, hψ⟩ := Place.exists_smul_eq_of_restrict_eq (k := kt) (F := Kt) hKt_eq
      obtain ⟨σ, rfl⟩ := hιG_Kt_surj ψ
      refine ⟨σ, cEq.injective ?_⟩
      rw [← hψ]
      apply Place.ext; ext z
      rw [Place.valuation_constantsEquiv, Place.valuation_smul, Place.valuation_smul,
        Place.valuation_constantsEquiv]
      change Qt₁.valuation ((ιG σ).symm z) = Qt₁.valuation ((ιG_Kt σ).symm z)
      congr 1
      apply (ιG σ).injective
      rw [AlgEquiv.apply_symm_apply, ← hιG_Kt_eq σ, AlgEquiv.apply_symm_apply]
    have hcard_eq : Fintype.card (E' ≃ₐ[K'] E') = Fintype.card hfin_fib.toFinset := by
      rw [hcard_G, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hfin_fib, hcard_fib]
    let act' : (E' ≃ₐ[K'] E') → hfin_fib.toFinset := fun σ ↦
      ⟨ιG σ • (Frob • Qt),
        hfin_fib.mem_toFinset.mpr (by
          simp only [Set.mem_ofPred_eq, Place.restrict_smul, hQt])⟩
    have hact'_surj : Function.Surjective act' := fun ⟨Rt, hRt⟩ ↦ by
      obtain ⟨σ, hσ⟩ := htrans (Frob • Qt) Rt (by rw [Place.restrict_smul, hQt])
        (hfin_fib.mem_toFinset.mp hRt)
      exact ⟨σ, Subtype.ext hσ⟩
    have hact'_bij : Function.Bijective act' :=
      (Fintype.bijective_iff_surjective_and_card act').mpr ⟨hact'_surj, hcard_eq⟩
    obtain ⟨σ, hσ⟩ := hact'_bij.2 ⟨Qt, hfin_fib.mem_toFinset.mpr hQt⟩
    refine ⟨σ, ?_, fun σ' hσ' ↦ ?_⟩
    · have := congr_arg Subtype.val hσ
      simpa [act', mul_smul] using this
    · apply hact'_bij.1
      apply Subtype.ext
      have h1 : ιG σ • (Frob • Qt) = Qt := congr_arg Subtype.val hσ
      have h2 : ιG σ' • (Frob • Qt) = Qt := by simpa [mul_smul] using hσ'
      exact h2.trans h1.symm
  exact ⟨hcard_fib, hdeg1, huniq⟩

/-- A place of `Et` whose restriction to `E_tw = fixedField ⟨τ σ⟩` has degree `1` also has
degree `1` when restricted to `F' ≤ E'` whenever `σ ∈ F'.fixingSubgroup`. -/
private lemma degree_restrict_sub_eq_one_of_twist
    {k' K' E' Et : Type*} [Field k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' Et] [Algebra K' Et] [Algebra E' Et]
    [IsScalarTower k' K' Et] [IsScalarTower k' E' Et]
    [FiniteDimensional K' Et]
    (F' : IntermediateField K' E') (hfin_F' : IsFunctionField k' F')
    [IsScalarTower k' F' Et] [FiniteDimensional F' Et]
    (σ : E' ≃ₐ[K'] E') (τ : Et ≃ₐ[K'] Et)
    (hσ_mem : σ ∈ F'.fixingSubgroup)
    (hτ_E : ∀ z : E', τ (algebraMap E' Et z) = algebraMap E' Et (σ z))
    (hτ_pow_E : ∀ (j : ℕ) (z : E'), (τ ^ j) (algebraMap E' Et z) = algebraMap E' Et ((σ ^ j) z))
    (hff_tw : IsFunctionField k' (zpowersFixedField τ))
    (Qt : Place k' Et) (hdeg_tw : (Qt.restrict k' (zpowersFixedField τ)).degree = 1) :
    (Qt.restrict k' F').degree = 1 := by
  have hF_in_tw : ∀ y : F', algebraMap E' Et (y : E') ∈ zpowersFixedField τ := fun y ↦ by
    rintro ⟨_, ⟨m, rfl⟩⟩
    change (τ ^ m) (algebraMap E' Et (y : E')) = algebraMap E' Et (y : E')
    have hσy : σ (y : E') = (y : E') := hσ_mem y
    have hσ_fix : ∀ n : ℕ, (σ ^ n) (y : E') = (y : E') := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hσy, ih]
    cases m with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hτ_pow_E n, hσ_fix n]
    | negSucc n =>
      have hτ_inv : τ⁻¹ (algebraMap E' Et (y : E')) = algebraMap E' Et (y : E') := by
        apply τ.injective
        change τ (τ.symm (algebraMap E' Et (y : E'))) = τ (algebraMap E' Et (y : E'))
        rw [AlgEquiv.apply_symm_apply, hτ_E (y : E'), hσy]
      rw [zpow_negSucc, ← inv_pow]
      induction (n + 1) with
      | zero => simp
      | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hτ_inv, ih]
  let ιF : F' →ₐ[k'] zpowersFixedField τ :=
    { toFun := fun y ↦ ⟨algebraMap E' Et (y : E'), hF_in_tw y⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (by
        change algebraMap E' Et ((algebraMap k' F' c : E')) = algebraMap k' Et c
        rw [show ((algebraMap k' F' c : E')) = algebraMap F' E' (algebraMap k' F' c) from rfl,
          ← IsScalarTower.algebraMap_apply k' F' E',
          ← IsScalarTower.algebraMap_apply k' E' Et]) }
  let : Algebra F' (zpowersFixedField τ) := ιF.toRingHom.toAlgebra
  have : IsScalarTower k' F' (zpowersFixedField τ) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ιF.commutes c).symm
  have : IsScalarTower F' (zpowersFixedField τ) Et := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional F' (zpowersFixedField τ) :=
    FiniteDimensional.left F' (zpowersFixedField τ) Et
  have hres_F : (Qt.restrict k' (zpowersFixedField τ)).restrict k' F' = Qt.restrict k' F' :=
    Place.restrict_restrict (k₀ := k') (k₁ := k') (k₂ := k') (F₀ := F')
      (F₁ := zpowersFixedField τ) Qt
  have hdeg_le : (Qt.restrict k' F').degree ≤ (Qt.restrict k' (zpowersFixedField τ)).degree := by
    rw [← hres_F, Place.degree_eq_finrank, Place.degree_eq_finrank]
    have := Place.finiteDimensional_residueField (Qt.restrict k' (zpowersFixedField τ)) hff_tw
    have hmul := Module.finrank_mul_finrank k'
      ((Qt.restrict k' (zpowersFixedField τ)).restrict k' F').ResidueField
      (Qt.restrict k' (zpowersFixedField τ)).ResidueField
    have hpos : 0 < Module.finrank
        ((Qt.restrict k' (zpowersFixedField τ)).restrict k' F').ResidueField
        (Qt.restrict k' (zpowersFixedField τ)).ResidueField := Module.finrank_pos
    exact le_trans (Nat.le_mul_of_pos_right _ hpos) hmul.le
  have hdeg_ge : 1 ≤ (Qt.restrict k' F').degree := by
    have := Place.finiteDimensional_residueField (Qt.restrict k' F') hfin_F'
    exact Place.one_le_degree _
  exact le_antisymm (hdeg_le.trans hdeg_tw.le) hdeg_ge

/-- Upper bound on the sum of twist-fixed unramified places over the Galois subgroup
`H = F'.fixingSubgroup`: `∑_{σ ∈ H} |U_tw σ| ≤ |H| * numPlacesDegOne k' F'`. -/
private lemma sum_twist_subgroup_le
    {k' K' E' Et : Type*} [Field k'] [Finite k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' Et] [Algebra K' Et] [Algebra E' Et]
    [IsScalarTower k' K' Et] [IsScalarTower k' E' Et]
    [FiniteDimensional K' E'] [IsGalois K' E'] [FiniteDimensional E' Et]
    [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Algebra.IsSeparable k' kt]
    (hK' : IsFunctionField k' K') (hexE' : IsIntegrallyClosedIn k' E')
    (hcomp_Et : constantCompositum E' kt Et = ⊤)
    (e : ℕ) (he_pos : 1 ≤ e) (hfinrank_kt : Module.finrank k' kt = e)
    (F' : IntermediateField K' E')
    (τ : (E' ≃ₐ[K'] E') → (Et ≃ₐ[K'] Et))
    (hτ_E : ∀ (σ : E' ≃ₐ[K'] E') (z : E'), τ σ (algebraMap E' Et z) = algebraMap E' Et (σ z))
    (hτ_pow_E : ∀ (σ : E' ≃ₐ[K'] E') (j : ℕ) (z : E'),
      (τ σ ^ j) (algebraMap E' Et z) = algebraMap E' Et ((σ ^ j) z))
    (U : Finset (Place k' K'))
    (hff_tw : ∀ σ, IsFunctionField k' (zpowersFixedField (τ σ)))
    (huniq_U : ∀ P ∈ U, ∀ Qt : Place k' Et, Qt.restrict k' K' = P →
      ∃! σ : E' ≃ₐ[K'] E', τ σ • Qt = Qt)
    (hfix_iff : ∀ (σ : E' ≃ₐ[K'] E') (P : Place k' K'), P ∈ U →
      ∀ (Qt : Place k' Et), Qt.restrict k' K' = P →
        (τ σ • Qt = Qt ↔ (Qt.restrict k' (zpowersFixedField (τ σ))).degree = 1)) :
    let _ := Classical.decEq (Place k' Et)
    let _ := Classical.decPred (fun σ : E' ≃ₐ[K'] E' ↦ σ ∈ F'.fixingSubgroup)
    let H : Subgroup (E' ≃ₐ[K'] E') := F'.fixingSubgroup
    let U_tw : (E' ≃ₐ[K'] E') → Finset (Place k' Et) := fun σ ↦
      U.biUnion fun P ↦
        (Place.finite_setOf_restrict_eq k' K' P).toFinset.filter fun Qt ↦ τ σ • Qt = Qt
    ∑ σ ∈ (Finset.univ.filter fun σ : E' ≃ₐ[K'] E' ↦ σ ∈ H), (U_tw σ).card ≤
      Nat.card H * numPlacesDegOne k' F' := by
  classical
  intro _ _ H U_tw
  let cEq : Place k' Et ≃ Place kt Et := Place.constantsEquiv k' kt Et
  have hH_finrank : Module.finrank F' E' = Nat.card H := by
    have h1 := IntermediateField.finrank_fixedField_eq_card H
    rwa [IsGalois.fixedField_fixingSubgroup] at h1
  let Ft := constantCompositum F' kt Et
  have hfin_F' : IsFunctionField k' F' := by
    have : FiniteDimensional K' F' := IntermediateField.finiteDimensional_left F'
    exact hK'.finite_extension
  have hexF' : IsIntegrallyClosedIn k' F' := by
    refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
    have hz_E' : IsAlgebraic k' (z : E') :=
      (hz.isIntegral.map (IsScalarTower.toAlgHom k' F' E')).isAlgebraic
    obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexE' (z : E') hz_E'
    exact ⟨c, Subtype.ext hc⟩
  let HF : Finset (E' ≃ₐ[K'] E') := Finset.univ.filter fun σ ↦ σ ∈ H
  have hdisj_H : (HF : Set (E' ≃ₐ[K'] E')).PairwiseDisjoint U_tw := by
    intro σ₁ _ σ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro Qt h1 h2
    obtain ⟨P₁, hP₁, hQ₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨_, _, hQ₂⟩ := Finset.mem_biUnion.mp h2
    have hres₁ : Qt.restrict k' K' = P₁ :=
      (Place.finite_setOf_restrict_eq k' K' P₁).mem_toFinset.mp (Finset.mem_filter.mp hQ₁).1
    have hfix₁ : τ σ₁ • Qt = Qt := (Finset.mem_filter.mp hQ₁).2
    have hfix₂ : τ σ₂ • Qt = Qt := (Finset.mem_filter.mp hQ₂).2
    obtain ⟨_, _, huniq⟩ := huniq_U P₁ hP₁ Qt hres₁
    exact hne ((huniq σ₁ hfix₁).trans (huniq σ₂ hfix₂).symm)
  rw [← Finset.card_biUnion hdisj_H]
  have hfin_F1 := finite_places_deg_one hfin_F'
  have : IsScalarTower k' F' Et := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k' Et c = algebraMap E' Et ((algebraMap k' F' c : E'))
    rw [show ((algebraMap k' F' c : E')) = algebraMap F' E' (algebraMap k' F' c) from rfl,
      ← IsScalarTower.algebraMap_apply k' F' E', ← IsScalarTower.algebraMap_apply k' E' Et]
  have : FiniteDimensional F' Et := FiniteDimensional.trans F' E' Et
  have hmap_F : ∀ Qt ∈ HF.biUnion U_tw, Qt.restrict k' F' ∈ hfin_F1.toFinset := by
    intro Qt hQt
    obtain ⟨σ, hσH, hQtσ⟩ := Finset.mem_biUnion.mp hQt
    have hσ_mem : σ ∈ H := (Finset.mem_filter.mp hσH).2
    obtain ⟨P, hP, hQtP⟩ := Finset.mem_biUnion.mp hQtσ
    have hres : Qt.restrict k' K' = P :=
      (Place.finite_setOf_restrict_eq k' K' P).mem_toFinset.mp (Finset.mem_filter.mp hQtP).1
    have hdeg_tw : (Qt.restrict k' (zpowersFixedField (τ σ))).degree = 1 :=
      (hfix_iff σ P hP Qt hres).mp (Finset.mem_filter.mp hQtP).2
    exact hfin_F1.mem_toFinset.mpr
      (degree_restrict_sub_eq_one_of_twist F' hfin_F' σ (τ σ) hσ_mem
        (hτ_E σ) (hτ_pow_E σ) (hff_tw σ) Qt hdeg_tw)
  rw [Finset.card_eq_sum_card_fiberwise hmap_F]
  have : FiniteDimensional Ft Et := FiniteDimensional.right F' Ft Et
  have hfib_le : ∀ Q_F ∈ hfin_F1.toFinset,
      ((HF.biUnion U_tw).filter fun Qt ↦ Qt.restrict k' F' = Q_F).card ≤ Nat.card H := by
    intro Q_F hQF
    have hQF1 : Q_F.degree = 1 := hfin_F1.mem_toFinset.mp hQF
    let : Algebra kt Ft := constantCompositumAlgebra F' kt Et
    have : IsScalarTower k' kt Ft := isScalarTower_base_constantCompositum k' F' kt Et
    have : IsScalarTower kt Ft Et := isScalarTower_constantCompositum F' kt Et
    have hcomp_Ft : constantCompositum F' kt Ft = ⊤ :=
      (constantCompositum_eq_top_iff F' kt Et Ft).mpr rfl
    have hu := Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hfin_F' hcomp_Ft hQF1
    obtain ⟨Qt_F, _, hQt_F_uniq⟩ := hu
    have hfin_Ft_Et : Module.finrank Ft Et = Nat.card H := by
      have h1 := Module.finrank_mul_finrank F' E' Et
      have h2 := Module.finrank_mul_finrank F' Ft Et
      have hE'Et : Module.finrank E' Et = e := by
        have := finrank_constantCompositum_eq_finrank_of_isSeparable E' kt Et hexE'
        rwa [hcomp_Et, IntermediateField.finrank_top', hfinrank_kt] at this
      have hF'Ft : Module.finrank F' Ft = e := by
        have := finrank_constantCompositum_eq_finrank_of_isSeparable F' kt Et hexF'
        rwa [hfinrank_kt] at this
      rw [hH_finrank, hE'Et] at h1; rw [hF'Ft] at h2
      have hmul : e * Module.finrank Ft Et = e * Nat.card H := by linarith
      exact mul_left_cancel₀ (by omega) hmul
    have hfin_above := Place.finite_setOf_restrict_eq (k' := kt) (F' := Et) kt Ft Qt_F
    have hcard_le : ((HF.biUnion U_tw).filter fun Qt ↦ Qt.restrict k' F' = Q_F).card ≤
        {Qt' : Place kt Et | Qt'.restrict kt Ft = Qt_F}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_above]
      refine Finset.card_le_card_of_injOn (fun Qt ↦ cEq Qt) ?_ (fun a _ b _ h ↦ cEq.injective h)
      intro Qt hQt
      have hres : Qt.restrict k' F' = Q_F := (Finset.mem_filter.mp hQt).2
      change cEq Qt ∈ hfin_above.toFinset
      rw [hfin_above.mem_toFinset]
      apply hQt_F_uniq
      rw [← hres]
      exact (Place.restrict_eq_iff_integers_le k' F' ((cEq Qt).restrict kt Ft) _).mpr fun f hf ↦ by
        have h := (Place.mem_integers_restrict_iff k' F' Qt f).mp hf
        rw [IsScalarTower.algebraMap_apply F' Ft Et f] at h
        refine (Place.mem_integers_restrict_iff kt Ft (cEq Qt) (algebraMap F' Ft f)).mpr ?_
        rw [Place.integers_constantsEquiv]
        exact h
    exact hcard_le.trans ((Place.ncard_setOf_restrict_eq_le_finrank kt Ft Qt_F).trans hfin_Ft_Et.le)
  calc ∑ Q_F ∈ hfin_F1.toFinset, ((HF.biUnion U_tw).filter fun Qt ↦ Qt.restrict k' F' = Q_F).card
      ≤ ∑ _Q_F ∈ hfin_F1.toFinset, Nat.card H := Finset.sum_le_sum hfib_le
    _ = hfin_F1.toFinset.card * Nat.card H := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.card H * numPlacesDegOne k' F' := by
        rw [numPlacesDegOne_eq_ncard, Set.ncard_eq_toFinset_card _ hfin_F1, mul_comm]

/-- Properties of each twist fixed field `E_tw = fixedField ⟨τ⟩`: exact constant field `k'`,
compositum `E_tw · kt = Et`, genus equal to `genus k' E'`, and Bombieri upper bound on `N₁`. -/
private lemma twist_field_props
    {k' K' E' Et : Type*} [Field k'] [Fintype k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E']
    [Algebra k' Et] [Algebra K' Et] [IsScalarTower k' K' Et] [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Algebra.IsSeparable k' kt]
    (hK' : IsFunctionField k' K') (hexEt : IsIntegrallyClosedIn kt Et)
    (hgen_Et : genus kt Et = genus k' E')
    (e r : ℕ) (hfinrank_kt : Module.finrank k' kt = e)
    (hcard : Fintype.card k' = r ^ 2) (hr : genus k' E' ^ 2 + 3 * genus k' E' + 1 < r)
    (φ : kt ≃ₐ[k'] kt) (hφ_fix : ∀ c : kt, φ c = c → c ∈ Set.range (algebraMap k' kt))
    (τ : Et ≃ₐ[K'] Et) (hτ_ord : orderOf τ = e)
    (hτ_k : ∀ c : kt, τ (algebraMap kt Et c) = algebraMap kt Et (φ c)) :
    IsFunctionField k' (zpowersFixedField τ) ∧
    IsIntegrallyClosedIn k' (zpowersFixedField τ) ∧
    constantCompositum (zpowersFixedField τ) kt Et = ⊤ ∧
    genus k' (zpowersFixedField τ) = genus k' E' ∧
    numPlacesDegOne k' (zpowersFixedField τ) ≤ r ^ 2 + (2 * genus k' E' + 1) * r := by
  let E_tw := zpowersFixedField τ
  have hfin_tw : FiniteDimensional K' E_tw := IntermediateField.finiteDimensional_left E_tw
  have hfin_ext : Module.finrank E_tw Et = e := by rw [finrank_zpowersFixedField τ, hτ_ord]
  have hff_tw : IsFunctionField k' E_tw := hK'.finite_extension
  have hex_tw : IsIntegrallyClosedIn k' E_tw := by
    refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
    have hz_kt : IsAlgebraic kt (z : Et) :=
      (hz.isIntegral.map (IsScalarTower.toAlgHom k' E_tw Et)).tower_top.isAlgebraic
    obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexEt (z : Et) hz_kt
    have hτ_fix : τ (z : Et) = (z : Et) := zpowersFixedField_apply τ z
    have hφc : φ c = c := by
      apply (algebraMap kt Et).injective
      rw [← hτ_k c, hc, hτ_fix]
    obtain ⟨c₀, rfl⟩ := hφ_fix c hφc
    refine ⟨c₀, Subtype.ext ?_⟩
    change algebraMap k' Et c₀ = (z : Et)
    rw [IsScalarTower.algebraMap_apply k' kt Et, hc]
  have hcomp_tw : constantCompositum E_tw kt Et = ⊤ := by
    have hrank := finrank_constantCompositum_eq_finrank_of_isSeparable E_tw kt Et hex_tw
    rw [hfinrank_kt] at hrank
    exact intermediateField_eq_top_of_finrank_eq
      (constantCompositum E_tw kt Et) (hrank.trans hfin_ext.symm)
  have hgen_tw : genus k' E_tw = genus k' E' := by
    rw [← genus_eq_genus_of_constantCompositum_eq_top hff_tw hex_tw hcomp_tw, hgen_Et]
  have hbomb := card_places_deg_one_le_bombieri hff_tw hex_tw hcard (hgen_tw.symm ▸ hr)
  rw [hgen_tw] at hbomb
  exact ⟨hff_tw, hex_tw, hcomp_tw, hgen_tw, hbomb⟩

/-- Galois extension `Et / Kt` where `Kt = constantCompositum K' kt Et`, with surjective group
homomorphism `ιG_Kt : Gal(E'/K') →* Gal(Et/Kt)` agreeing with `ιG`. -/
private lemma exists_galois_constantCompositum
    {k' K' E' Et : Type*} [Field k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' Et] [Algebra K' Et] [Algebra E' Et]
    [IsScalarTower k' K' Et] [IsScalarTower k' E' Et] [IsScalarTower K' E' Et]
    [FiniteDimensional K' E'] [FiniteDimensional E' Et] [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Algebra.IsSeparable k' kt]
    (hexE' : IsIntegrallyClosedIn k' E') (hcomp_Et : constantCompositum E' kt Et = ⊤)
    (e : ℕ) (he_pos : 1 ≤ e) (hfinrank_E' : Module.finrank K' E' = e)
    (hfinrank_kt : Module.finrank k' kt = e)
    (hcard_G : Nat.card (E' ≃ₐ[K'] E') = e)
    (ιG : (E' ≃ₐ[K'] E') → (Et ≃ₐ[K'] Et))
    (hιG_mul : ∀ σ₁ σ₂, ιG (σ₁ * σ₂) = ιG σ₁ * ιG σ₂) (hιG_one : ιG 1 = 1)
    (hιG_inj : Function.Injective ιG)
    (hιG_k : ∀ (σ) (c : kt), ιG σ (algebraMap kt Et c) = algebraMap kt Et c) :
    let Kt := constantCompositum K' kt Et
    IsGalois Kt Et ∧
    ∃ ιG_Kt : (E' ≃ₐ[K'] E') →* (Et ≃ₐ[Kt] Et),
      Function.Surjective ιG_Kt ∧ ∀ σ x, ιG_Kt σ x = ιG σ x := by
  classical
  intro Kt
  have hexK' : IsIntegrallyClosedIn k' K' := by
    refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
    have hz_E' : IsAlgebraic k' (algebraMap K' E' z) :=
      (hz.isIntegral.map (IsScalarTower.toAlgHom k' K' E')).isAlgebraic
    obtain ⟨c, hc⟩ :=
      isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexE' (algebraMap K' E' z) hz_E'
    refine ⟨c, (algebraMap K' E').injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply k' K' E', hc]
  have hfinrank_Kt_Et : Module.finrank Kt Et = e := by
    have h1 := Module.finrank_mul_finrank K' E' Et
    have h2 := Module.finrank_mul_finrank K' Kt Et
    have hE'Et : Module.finrank E' Et = e := by
      have := finrank_constantCompositum_eq_finrank_of_isSeparable E' kt Et hexE'
      rwa [hcomp_Et, IntermediateField.finrank_top', hfinrank_kt] at this
    have hK'Kt : Module.finrank K' Kt = e := by
      have := finrank_constantCompositum_eq_finrank_of_isSeparable K' kt Et hexK'
      rwa [hfinrank_kt] at this
    rw [hfinrank_E', hE'Et] at h1; rw [hK'Kt] at h2
    exact mul_left_cancel₀ (by omega) (h2.trans h1.symm)
  let ιG_Kt : (E' ≃ₐ[K'] E') →* (Et ≃ₐ[Kt] Et) :=
    { toFun := fun σ ↦
        { ιG σ with
          commutes' := fun y ↦ by
            let Fix : IntermediateField K' Et :=
              { carrier := {x : Et | ιG σ x = x}
                mul_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
                one_mem' := map_one _
                add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
                zero_mem' := map_zero _
                inv_mem' := fun _ ha ↦ by rw [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
                algebraMap_mem' := fun a ↦ (ιG σ).commutes a }
            have hle : constantCompositum K' kt Et ≤ Fix :=
              (constantCompositum_le_iff K' kt Et).mpr fun c ↦ hιG_k σ c
            exact hle y.2 }
      map_one' := AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[K'] Et ↦ f x) hιG_one
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦
        congr_arg (fun f : Et ≃ₐ[K'] Et ↦ f x) (hιG_mul σ₁ σ₂) }
  have hιG_Kt_inj : Function.Injective ιG_Kt := fun σ₁ σ₂ h ↦
    hιG_inj (AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[Kt] Et ↦ f x) h)
  have : Fintype (E' ≃ₐ[K'] E') := Fintype.ofFinite _
  have : Fintype (Et ≃ₐ[Kt] Et) := Fintype.ofFinite _
  have hgal_Kt : IsGalois Kt Et := by
    refine IsGalois.of_fixedField_eq_bot (F := Kt) (E := Et) ?_
    have hcard_ge : e ≤ Nat.card (Et ≃ₐ[Kt] Et) := by
      rw [Nat.card_eq_fintype_card, ← hcard_G, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective ιG_Kt hιG_Kt_inj
    have hfix_top : Module.finrank (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[Kt] Et))) Et =
        Nat.card (Et ≃ₐ[Kt] Et) := by
      rw [IntermediateField.finrank_fixedField_eq_card]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    have hmul := Module.finrank_mul_finrank Kt
      (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[Kt] Et))) Et
    rw [hfinrank_Kt_Et, hfix_top] at hmul
    have hpos : 0 < Module.finrank Kt
        (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[Kt] Et))) := Module.finrank_pos
    have h1 : Module.finrank Kt
        (IntermediateField.fixedField (⊤ : Subgroup (Et ≃ₐ[Kt] Et))) = 1 := by nlinarith
    exact intermediateField_eq_bot_of_finrank_eq_one _ h1
  have hιG_Kt_surj : Function.Surjective ιG_Kt := by
    have hcard_eq : Fintype.card (E' ≃ₐ[K'] E') = Fintype.card (Et ≃ₐ[Kt] Et) := by
      rw [← Nat.card_eq_fintype_card, hcard_G, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank Kt Et, hfinrank_Kt_Et]
    exact (Fintype.bijective_iff_injective_and_card ιG_Kt).mpr ⟨hιG_Kt_inj, hcard_eq⟩ |>.2
  exact ⟨hgal_Kt, ιG_Kt, hιG_Kt_surj, fun _ _ ↦ rfl⟩

/-- Injectivity bound `(U_tw τ).card ≤ numPlacesDegOne k' (zpowersFixedField τ)`
with opaque `Et`. -/
private lemma card_twist_places_le
    {k' K' Et : Type*} [Field k'] [Finite k'] [Field K'] [Field Et]
    [Algebra k' K'] [Algebra k' Et] [Algebra K' Et] [IsScalarTower k' K' Et]
    [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Algebra.IsSeparable k' kt]
    (τ : Et ≃ₐ[K'] Et) (U : Finset (Place k' K'))
    (hff_tw : IsFunctionField k' (zpowersFixedField τ))
    (hcomp_tw : constantCompositum (zpowersFixedField τ) kt Et = ⊤)
    (hfix_iff : ∀ P ∈ U, ∀ Qt : Place k' Et, Qt.restrict k' K' = P →
      (τ • Qt = Qt ↔ (Qt.restrict k' (zpowersFixedField τ)).degree = 1)) :
    let _ := Classical.decEq (Place k' Et)
    (U.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P).toFinset.filter
        fun Qt : Place k' Et ↦ τ • Qt = Qt).card ≤
      numPlacesDegOne k' (zpowersFixedField τ) := by
  classical
  intro _
  let E_tw := zpowersFixedField τ
  let cEq : Place k' Et ≃ Place kt Et := Place.constantsEquiv k' kt Et
  have hfin_tw := finite_places_deg_one hff_tw
  rw [numPlacesDegOne_eq_ncard, Set.ncard_eq_toFinset_card _ hfin_tw]
  refine Finset.card_le_card_of_injOn (fun Qt : Place k' Et ↦ Qt.restrict k' E_tw) ?_ ?_
  · intro Qt hQt
    obtain ⟨P, hP, hQtP⟩ := Finset.mem_biUnion.mp hQt
    have hres : Qt.restrict k' K' = P :=
      (Place.finite_setOf_restrict_eq k' K' P).mem_toFinset.mp (Finset.mem_filter.mp hQtP).1
    have hfix : τ • Qt = Qt := (Finset.mem_filter.mp hQtP).2
    exact hfin_tw.mem_toFinset.mpr ((hfix_iff P hP Qt hres).mp hfix)
  · intro Qt₁ h1 Qt₂ h2 heq
    obtain ⟨P₁, hP₁, hQ₁⟩ := Finset.mem_biUnion.mp h1
    have hres₁ : Qt₁.restrict k' K' = P₁ :=
      (Place.finite_setOf_restrict_eq k' K' P₁).mem_toFinset.mp (Finset.mem_filter.mp hQ₁).1
    have hdeg₁ : (Qt₁.restrict k' E_tw).degree = 1 :=
      (hfix_iff P₁ hP₁ Qt₁ hres₁).mp (Finset.mem_filter.mp hQ₁).2
    have hu := Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hff_tw hcomp_tw hdeg₁
    have hr1 : (cEq Qt₁).restrict k' E_tw = Qt₁.restrict k' E_tw :=
      (Place.restrict_eq_iff_integers_le k' E_tw (cEq Qt₁) _).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E_tw Qt₁ f).mp hf
    have hr2 : (cEq Qt₂).restrict k' E_tw = Qt₁.restrict k' E_tw := by
      dsimp only at heq
      rw [heq]
      exact (Place.restrict_eq_iff_integers_le k' E_tw (cEq Qt₂) _).mpr fun f hf ↦ by
        rw [Place.integers_constantsEquiv]
        exact (Place.mem_integers_restrict_iff k' E_tw Qt₂ f).mp hf
    exact cEq.injective (hu.unique hr1 hr2)

/-- Pure arithmetic deduction for the Galois-twist place-counting bound (isolated from field
towers to avoid unnecessary `whnf` unfolding). -/
private lemma twist_count_arith {e r g R H_card Hc_card N₁ : ℕ}
    (hH_pos : 1 ≤ H_card) (hr_pos : 1 ≤ r) (hsum : H_card + Hc_card = e)
    (hineq : e * (r ^ 2 + 1) ≤ H_card * N₁ + Hc_card * (r ^ 2 + (2 * g + 1) * r) + e * R) :
    (r ^ 2 : ℝ) - (e * (2 * g + 1 + R) : ℝ) * r ≤ (N₁ : ℝ) := by
  have hnat_r : (e : ℝ) * ((r : ℝ) ^ 2 + 1) ≤
      (H_card : ℝ) * (N₁ : ℝ) +
        (Hc_card : ℝ) * ((r : ℝ) ^ 2 + (2 * (g : ℝ) + 1) * (r : ℝ)) +
        (e : ℝ) * (R : ℝ) := by exact_mod_cast hineq
  have hHc_r : (H_card : ℝ) + (Hc_card : ℝ) = (e : ℝ) := by exact_mod_cast hsum
  have hH_ge1 : (1 : ℝ) ≤ (H_card : ℝ) := by exact_mod_cast hH_pos
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  have hH_pos_r : (0 : ℝ) < (H_card : ℝ) := by linarith
  have hHc_le_e : (Hc_card : ℝ) ≤ (e : ℝ) := by linarith
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hreal_ineq : (H_card : ℝ) * ((r : ℝ) ^ 2 - (e * (2 * g + 1 + R) : ℝ) * r) ≤
      (H_card : ℝ) * (N₁ : ℝ) := by
    have h1 : (Hc_card : ℝ) * ((2 * (g : ℝ) + 1) * (r : ℝ)) ≤
        (e : ℝ) * ((2 * (g : ℝ) + 1) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hHc_le_e (by positivity)
    have h2 : (e : ℝ) * (R : ℝ) ≤ (e : ℝ) * (R : ℝ) * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left hr_ge1 (mul_nonneg he_nn hR_nn)
      linarith
    have h3 : (e : ℝ) * (2 * (g : ℝ) + 1 + (R : ℝ)) * (r : ℝ) ≤
        (H_card : ℝ) * ((e : ℝ) * (2 * (g : ℝ) + 1 + (R : ℝ)) * (r : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hH_ge1
        (show (0 : ℝ) ≤ (e : ℝ) * (2 * (g : ℝ) + 1 + (R : ℝ)) * (r : ℝ) by positivity)
      linarith
    have h4 : (e : ℝ) * ((r : ℝ) ^ 2 + 1) =
        (H_card : ℝ) * (r : ℝ) ^ 2 + (Hc_card : ℝ) * (r : ℝ) ^ 2 + (e : ℝ) := by
      rw [← hHc_r]; ring
    linarith
  nlinarith

/-- Counting step of the Galois-twist lower bound given an abstract ambient constant extension
`Et = E' · kt` of degree `e = |Gal(E'/K')|` (keeping `Et` opaque avoids `whnf` blowup). -/
private lemma galois_twist_count_from_constExt
    {k' K' E' Et : Type*} [Field k'] [Fintype k'] [Field K'] [Field E'] [Field Et]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' Et] [Algebra K' Et] [Algebra E' Et]
    [IsScalarTower k' K' Et] [IsScalarTower k' E' Et] [IsScalarTower K' E' Et]
    [FiniteDimensional K' E'] [IsGalois K' E'] [FiniteDimensional E' Et]
    [FiniteDimensional K' Et]
    (kt : IntermediateField k' Et) [Normal k' kt]
    [Algebra.IsSeparable k' kt] [Fintype kt]
    (hK' : IsFunctionField k' K') (hE' : IsFunctionField k' E')
    (hexE' : IsIntegrallyClosedIn k' E')
    (hcomp_Et : constantCompositum E' kt Et = ⊤)
    (F' : IntermediateField K' E')
    {e r R : ℕ} (he_pos : 1 ≤ e) (he_eq : e = Module.finrank K' E') (hr_pos : 1 ≤ r)
    (hfinrank_kt : Module.finrank k' kt = e) (hcard_kt : Fintype.card kt = Fintype.card k' ^ e)
    (hnumK' : numPlacesDegOne k' K' = r ^ 2 + 1)
    (hR : {P : Place k' K' | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1}.ncard ≤ R)
    (ιG : (E' ≃ₐ[K'] E') → (Et ≃ₐ[K'] Et)) (Frob : Et ≃ₐ[K'] Et)
    (hιG_E : ∀ (σ : E' ≃ₐ[K'] E') (z : E'),
      ιG σ (algebraMap E' Et z) = algebraMap E' Et (σ z))
    (hFrob_E : ∀ z : E', Frob (algebraMap E' Et z) = algebraMap E' Et z)
    (hτ_pow_E : ∀ (σ : E' ≃ₐ[K'] E') (j : ℕ) (z : E'),
      ((ιG σ * Frob) ^ j) (algebraMap E' Et z) = algebraMap E' Et ((σ ^ j) z))
    (hτ_ord : ∀ σ : E' ≃ₐ[K'] E', orderOf (ιG σ * Frob) = e)
    (hE_tw_props : ∀ σ : E' ≃ₐ[K'] E',
      IsFunctionField k' (zpowersFixedField (ιG σ * Frob)) ∧
      IsIntegrallyClosedIn k' (zpowersFixedField (ιG σ * Frob)) ∧
      constantCompositum (zpowersFixedField (ιG σ * Frob)) kt Et = ⊤ ∧
      genus k' (zpowersFixedField (ιG σ * Frob)) = genus k' E' ∧
      numPlacesDegOne k' (zpowersFixedField (ιG σ * Frob)) ≤
        r ^ 2 + (2 * genus k' E' + 1) * r)
    (hgal_Kt : IsGalois (constantCompositum K' kt Et) Et)
    (ιG_Kt : (E' ≃ₐ[K'] E') →* (Et ≃ₐ[constantCompositum K' kt Et] Et))
    (hιG_Kt_surj : Function.Surjective ιG_Kt)
    (hιG_Kt_eq : ∀ (σ : E' ≃ₐ[K'] E') (x : Et), ιG_Kt σ x = ιG σ x) :
    (r ^ 2 : ℝ) - (Module.finrank K' E' * (2 * genus k' E' + 1 + R) : ℝ) * r ≤
      (numPlacesDegOne k' F' : ℝ) := by
  classical
  let G := E' ≃ₐ[K'] E'
  have hcard_G : Fintype.card G = e := by
    rw [he_eq, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K' E'
  let τ : G → (Et ≃ₐ[K'] Et) := fun σ ↦ ιG σ * Frob
  let E_tw : G → IntermediateField K' Et := fun σ ↦ zpowersFixedField (τ σ)
  -- Unramified degree-one places `U` of `K' / k'`.
  have hfin_K' : {P : Place k' K' | P.degree = 1}.Finite := finite_places_deg_one hK'
  let U : Finset (Place k' K') := hfin_K'.toFinset.filter fun P ↦
    ∀ Q : Place k' E', Q.restrict k' K' = P → Place.ramificationIdx K' Q = 1
  have hU_card : r ^ 2 + 1 - R ≤ U.card := by
    have htot : hfin_K'.toFinset.card = r ^ 2 + 1 := by
      have h1 := hnumK'
      unfold numPlacesDegOne at h1
      rw [Set.ncard_eq_toFinset_card _ hfin_K'] at h1
      exact h1
    let Bad := hfin_K'.toFinset.filter fun P ↦
      ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1
    have hBad_le : Bad.card ≤ R := by
      have hEq : (Bad : Set (Place k' K')) = {P : Place k' K' | P.degree = 1 ∧
          ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1} := by
        ext P; simp [Bad, hfin_K'.mem_toFinset]
      rw [← Set.ncard_coe_finset, hEq]
      exact hR
    have hdisj : Disjoint U Bad := by
      rw [Finset.disjoint_left]; intro P hPU hPB
      obtain ⟨Q, hQ, hne⟩ := (Finset.mem_filter.mp hPB).2
      exact hne ((Finset.mem_filter.mp hPU).2 Q hQ)
    have hunion : U ∪ Bad = hfin_K'.toFinset := by
      ext P; simp only [Finset.mem_union, U, Bad, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hP; by_cases h :
          ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1
        · exact Or.inr ⟨hP, h⟩
        · push Not at h; exact Or.inl ⟨hP, h⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, htot] at hsum
    omega
  -- Equivalence `Place k' Et ≃ Place kt Et`.
  let cEq : Place k' Et ≃ Place kt Et := Place.constantsEquiv k' kt Et
  -- For each `P ∈ U`, analyze the fiber `Fib P = {Qt : Place k' Et | Qt.restrict k' K' = P}`.
  have hfib_prop : ∀ P ∈ U,
      {Qt : Place k' Et | Qt.restrict k' K' = P}.ncard = e ∧
      (∀ Qt : Place k' Et, Qt.restrict k' K' = P → (cEq Qt).degree = 1) ∧
      (∀ Qt : Place k' Et, Qt.restrict k' K' = P → ∃! σ : G, τ σ • Qt = Qt) := fun P hP ↦
    fiber_props_of_unramified kt hK' hE' hexE' hcomp_Et e he_pos hcard_G hcard_kt hgal_Kt
      ιG Frob ιG_Kt hιG_Kt_surj hιG_Kt_eq P
      (hfin_K'.mem_toFinset.mp (Finset.mem_filter.mp hP).1) (Finset.mem_filter.mp hP).2
  -- For `P ∈ U`, `Qt ∈ Fib P`, `σ ∈ G`: `τ σ • Qt = Qt ↔ (Qt.restrict k' (E_tw σ)).degree = 1`.
  have hfix_iff : ∀ (σ : G) (P : Place k' K'), P ∈ U →
      ∀ (Qt : Place k' Et), Qt.restrict k' K' = P →
        (τ σ • Qt = Qt ↔ (Qt.restrict k' (E_tw σ)).degree = 1) := by
    intro σ P hP Qt hQt
    obtain ⟨hff_tw, hex_tw, hcomp_tw, _, _⟩ := hE_tw_props σ
    exact twist_smul_eq_iff_deg_one kt (τ σ) e he_pos (hτ_ord σ) hff_tw hex_tw hcomp_tw Qt
      ((hfib_prop P hP).2.1 Qt hQt)
  -- Define `N₁^unram(E_tw σ)` and prove `∑_{σ ∈ G} N₁^unram(E_tw σ) = e * U.card`.
  let U_tw : G → Finset (Place k' Et) := fun σ ↦
    U.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq k' K' P).toFinset.filter fun Qt ↦ τ σ • Qt = Qt
  have hsum_G : ∑ σ : G, (U_tw σ).card = e * U.card := by
    have hdisj_P : ∀ σ : G, (U : Set (Place k' K')).PairwiseDisjoint
        fun P ↦ (Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P).toFinset.filter
          fun Qt : Place k' Et ↦ τ σ • Qt = Qt := by
      intro σ P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro Qt h1 h2
      have e1 : Qt.restrict k' K' = P₁ :=
        (Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P₁).mem_toFinset.mp
          (Finset.mem_filter.mp h1).1
      have e2 : Qt.restrict k' K' = P₂ :=
        (Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P₂).mem_toFinset.mp
          (Finset.mem_filter.mp h2).1
      exact hne (e1.symm.trans e2)
    have h1 : ∀ σ : G, (U_tw σ).card = ∑ P ∈ U,
        ((Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P).toFinset.filter
          fun Qt : Place k' Et ↦ τ σ • Qt = Qt).card :=
      fun σ ↦ Finset.card_biUnion (hdisj_P σ)
    rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, Finset.sum_comm]
    have h2 : ∀ P ∈ U, ∑ σ : G,
        ((Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P).toFinset.filter
          fun Qt : Place k' Et ↦ τ σ • Qt = Qt).card = e := by
      intro P hP
      have hfin_P := Place.finite_setOf_restrict_eq (k' := k') (F' := Et) k' K' P
      have hsum_eq : ∑ σ : G,
          (hfin_P.toFinset.filter fun Qt : Place k' Et ↦ τ σ • Qt = Qt).card =
          hfin_P.toFinset.card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ Qt ∈ hfin_P.toFinset, (∑ σ : G, if τ σ • Qt = Qt then 1 else 0) = 1 := by
          intro Qt hQt
          obtain ⟨σ₀, hσ₀, huniq⟩ := (hfib_prop P hP).2.2 Qt (hfin_P.mem_toFinset.mp hQt)
          rw [Finset.sum_eq_single σ₀]
          · simp [hσ₀]
          · intro σ _ hne; simp [show τ σ • Qt ≠ Qt from fun h ↦ hne (huniq σ h)]
          · intro h; exact absurd (Finset.mem_univ σ₀) h
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsum_eq, ← Set.ncard_eq_toFinset_card _ hfin_P]
      exact (hfib_prop P hP).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Bound `(U_tw σ).card ≤ numPlacesDegOne k' (E_tw σ)` for every `σ ∈ G`.
  have hU_tw_le : ∀ σ : G, (U_tw σ).card ≤ numPlacesDegOne k' (E_tw σ) := fun σ ↦
    card_twist_places_le kt (τ σ) U (hE_tw_props σ).1 (hE_tw_props σ).2.2.1 (hfix_iff σ)
  -- For `H = F'.fixingSubgroup`, prove `∑_{σ ∈ H} (U_tw σ).card ≤ |H| * numPlacesDegOne k' F'`.
  let H : Subgroup G := F'.fixingSubgroup
  have hH_card_pos : 1 ≤ Fintype.card H := Fintype.card_pos
  have hsum_H : ∑ σ ∈ (Finset.univ.filter fun σ : G ↦ σ ∈ H), (U_tw σ).card ≤
      Fintype.card H * numPlacesDegOne k' F' := by
    rw [← Nat.card_eq_fintype_card]
    exact sum_twist_subgroup_le kt hK' hexE' hcomp_Et e he_pos hfinrank_kt F' τ
      (fun σ z ↦ by
        change ιG σ (Frob (algebraMap E' Et z)) = algebraMap E' Et (σ z)
        rw [hFrob_E z, hιG_E])
      hτ_pow_E U (fun σ ↦ (hE_tw_props σ).1) (fun P hP ↦ (hfib_prop P hP).2.2) hfix_iff
  -- Combine `hsum_G`, `hsum_H`, and `hU_tw_le` + Bombieri on `G \ H`!
  let HF : Finset G := Finset.univ.filter fun σ : G ↦ σ ∈ H
  let Hc : Finset G := Finset.univ.filter fun σ : G ↦ σ ∉ H
  have hHF_card : HF.card = Fintype.card H := by
    rw [Fintype.card_subtype]
  have hsplit_G : ∑ σ : G, (U_tw σ).card =
      (∑ σ ∈ HF, (U_tw σ).card) + (∑ σ ∈ Hc, (U_tw σ).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : G ↦ σ ∈ H)]
  have hHc_card : HF.card + Hc.card = e := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := fun σ : G ↦ σ ∈ H)
    rw [Finset.card_univ, hcard_G] at h
    exact h
  have hHc_le : ∑ σ ∈ Hc, (U_tw σ).card ≤ Hc.card * (r ^ 2 + (2 * genus k' E' + 1) * r) := by
    calc ∑ σ ∈ Hc, (U_tw σ).card
        ≤ ∑ _σ ∈ Hc, (r ^ 2 + (2 * genus k' E' + 1) * r) :=
          Finset.sum_le_sum fun σ _ ↦ (hU_tw_le σ).trans (hE_tw_props σ).2.2.2.2
      _ = Hc.card * (r ^ 2 + (2 * genus k' E' + 1) * r) := by rw [Finset.sum_const, smul_eq_mul]
  have hnat_ineq : e * (r ^ 2 + 1) ≤
      Fintype.card H * numPlacesDegOne k' F' +
        Hc.card * (r ^ 2 + (2 * genus k' E' + 1) * r) + e * R := by
    have h1 : e * (r ^ 2 + 1) ≤ e * U.card + e * R := by
      have : r ^ 2 + 1 ≤ U.card + R := by omega
      calc e * (r ^ 2 + 1) ≤ e * (U.card + R) := Nat.mul_le_mul_left e this
        _ = e * U.card + e * R := Nat.mul_add _ _ _
    have h2 : e * U.card ≤ Fintype.card H * numPlacesDegOne k' F' +
        Hc.card * (r ^ 2 + (2 * genus k' E' + 1) * r) := by
      rw [← hsum_G, hsplit_G]
      exact Nat.add_le_add hsum_H hHc_le
    exact h1.trans (Nat.add_le_add_right h2 _)
  rw [← he_eq]
  exact twist_count_arith hH_card_pos hr_pos (hHF_card ▸ hHc_card) hnat_ineq

/-- Core Galois-twist counting lower bound with an abstract base field `K'` (avoiding `whnf`
unfolding of `IntermediateField.adjoin k' {x}`). -/
private lemma galois_twist_lower_bound_of_galois_aux
    {k' K' E' : Type*} [Field k'] [Fintype k'] [Field K'] [Field E']
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [FiniteDimensional K' E'] [IsGalois K' E']
    (hK' : IsFunctionField k' K') (hE' : IsFunctionField k' E')
    (hexE' : IsIntegrallyClosedIn k' E')
    (F' : IntermediateField K' E')
    {r R : ℕ} (hcard : Fintype.card k' = r ^ 2)
    (hnumK' : numPlacesDegOne k' K' = r ^ 2 + 1)
    (hr : genus k' E' ^ 2 + 3 * genus k' E' + 1 < r)
    (hR : {P : Place k' K' | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1}.ncard ≤ R) :
    (r ^ 2 : ℝ) - (Module.finrank K' E' * (2 * genus k' E' + 1 + R) : ℝ) * r ≤
      (numPlacesDegOne k' F' : ℝ) := by
  classical
  let G := E' ≃ₐ[K'] E'
  let e : ℕ := Module.finrank K' E'
  have he_pos : 1 ≤ e := Module.finrank_pos
  have hcard_G : Fintype.card G = e := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K' E'
  have hr_pos : 1 ≤ r := by omega
  -- Construct a single ambient constant extension `Et = E' · kt` of degree `e = |G|`.
  obtain ⟨Et, kt, hfd_kt, hnorm_kt, hcomp_Et, hexEt, hgen_Et, hcard_kt_nat, _⟩ :=
    exists_constExt_card_eq_pow hE' hexE' he_pos
  have : FiniteDimensional k' kt := hfd_kt
  have : Normal k' kt := hnorm_kt
  have : Algebra.IsSeparable k' kt := inferInstance
  have : Finite kt := Module.finite_of_finite k'
  let : Fintype kt := Fintype.ofFinite kt
  have hcard_kt : Fintype.card kt = Fintype.card k' ^ e := by
    simpa [Nat.card_eq_fintype_card] using hcard_kt_nat
  have hfinrank_kt : Module.finrank k' kt = e := by
    have h1 := Module.card_eq_pow_finrank (K := k') (V := kt)
    rw [hcard_kt] at h1
    exact Nat.pow_right_injective Fintype.one_lt_card h1.symm
  have : FiniteDimensional E' Et :=
    finiteDimensional_of_constantCompositum_eq_top (k := k') hcomp_Et
  have : Algebra.IsSeparable E' Et :=
    isSeparable_of_constantCompositum_eq_top (k := k') hcomp_Et
  have : IsScalarTower k' K' Et := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' E' Et, IsScalarTower.algebraMap_apply k' K' E',
      ← IsScalarTower.algebraMap_apply K' E' Et]
  have : FiniteDimensional K' Et := FiniteDimensional.trans K' E' Et
  have hEt_kt : IsFunctionField kt Et := hE'.of_constantCompositum_eq_top hcomp_Et
  have hEt_k' : IsFunctionField k' Et := hE'.finite_extension
  -- Frobenius generator `φ : kt ≃ₐ[k'] kt` of order `e`.
  obtain ⟨φ, hφ_apply, hφ_ord, hφ_fix⟩ := exists_frob_generator_of_card_eq_pow he_pos hcard_kt
  -- Lift `σ ⊗ 1` and `1 ⊗ φ` to `Et ≃ₐ[K'] Et`.
  have hlift_G : ∀ σ : G, ∃ ισ : Et ≃ₐ[K'] Et,
      (∀ z : E', ισ (algebraMap E' Et z) = algebraMap E' Et (σ z)) ∧
      (∀ c : kt, ισ (algebraMap kt Et c) = algebraMap kt Et c) := by
    intro σ
    obtain ⟨τ, hτE, hτk⟩ := exists_tensor_lift_algEquiv hexE' hcomp_Et (σ.restrictScalars k')
      (AlgEquiv.refl (R := k') (A₁ := kt))
    refine ⟨{ τ with
      commutes' := fun a ↦ by
        change τ (algebraMap E' Et (algebraMap K' E' a)) = algebraMap E' Et (algebraMap K' E' a)
        rw [hτE, AlgEquiv.restrictScalars_apply, σ.commutes] }, hτE, hτk⟩
  choose ιG hιG_E hιG_k using hlift_G
  obtain ⟨Frob_k, hFrob_E, hFrob_k⟩ := exists_tensor_lift_algEquiv hexE' hcomp_Et
    (AlgEquiv.refl (R := k') (A₁ := E')) φ
  let Frob : Et ≃ₐ[K'] Et :=
    { Frob_k with
      commutes' := fun a ↦ by
        change Frob_k (algebraMap E' Et (algebraMap K' E' a)) =
          algebraMap E' Et (algebraMap K' E' a)
        rw [hFrob_E]; rfl }
  -- Group-homomorphism and commutation properties of `ιG` and `Frob`.
  have hιG_mul : ∀ σ₁ σ₂ : G, ιG (σ₁ * σ₂) = ιG σ₁ * ιG σ₂ := fun σ₁ σ₂ ↦ by
    have h := algEquiv_ext_of_constantCompositum_eq_top (k := k') (k' := kt) (F := E') hcomp_Et
      (τ₁ := (ιG (σ₁ * σ₂)).restrictScalars k') (τ₂ := (ιG σ₁ * ιG σ₂).restrictScalars k')
      (fun z ↦ by
        change ιG (σ₁ * σ₂) (algebraMap E' Et z) = ιG σ₁ (ιG σ₂ (algebraMap E' Et z))
        rw [hιG_E, hιG_E, hιG_E]; rfl)
      (fun c ↦ by
        change ιG (σ₁ * σ₂) (algebraMap kt Et c) = ιG σ₁ (ιG σ₂ (algebraMap kt Et c))
        rw [hιG_k, hιG_k, hιG_k])
    exact AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[k'] Et ↦ f x) h
  have hιG_one : ιG 1 = 1 := by
    have h := algEquiv_ext_of_constantCompositum_eq_top (k := k') (k' := kt) (F := E') hcomp_Et
      (τ₁ := (ιG 1).restrictScalars k') (τ₂ := (1 : Et ≃ₐ[K'] Et).restrictScalars k')
      (fun z ↦ by
        change ιG 1 (algebraMap E' Et z) = algebraMap E' Et z
        rw [hιG_E]; rfl)
      (fun c ↦ by
        change ιG 1 (algebraMap kt Et c) = algebraMap kt Et c
        rw [hιG_k])
    exact AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[k'] Et ↦ f x) h
  have hιG_inj : Function.Injective ιG := fun σ₁ σ₂ heq ↦ by
    ext z
    apply (algebraMap E' Et).injective
    have h := congr_arg (fun f : Et ≃ₐ[K'] Et ↦ f (algebraMap E' Et z)) heq
    rwa [hιG_E, hιG_E] at h
  have hcomm : ∀ σ : G, ιG σ * Frob = Frob * ιG σ := fun σ ↦ by
    have h := algEquiv_ext_of_constantCompositum_eq_top (k := k') (k' := kt) (F := E') hcomp_Et
      (τ₁ := (ιG σ * Frob).restrictScalars k') (τ₂ := (Frob * ιG σ).restrictScalars k')
      (fun z ↦ by
        change ιG σ (Frob_k (algebraMap E' Et z)) = Frob_k (ιG σ (algebraMap E' Et z))
        rw [hFrob_E, show AlgEquiv.refl z = z from rfl, hιG_E, hFrob_E]; rfl)
      (fun c ↦ by
        change ιG σ (Frob_k (algebraMap kt Et c)) = Frob_k (ιG σ (algebraMap kt Et c))
        rw [hFrob_k, hιG_k, hιG_k, hFrob_k])
    exact AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[k'] Et ↦ f x) h
  -- For each `σ ∈ G`, define twist `τ σ = ιG σ * Frob` and fixed field `E_σ = fixedField ⟨τ σ⟩`.
  let τ : G → (Et ≃ₐ[K'] Et) := fun σ ↦ ιG σ * Frob
  have hτ_pow : ∀ (σ : G) (j : ℕ),
      (∀ z : E', (τ σ ^ j) (algebraMap E' Et z) = algebraMap E' Et ((σ ^ j) z)) ∧
      (∀ c : kt, (τ σ ^ j) (algebraMap kt Et c) = algebraMap kt Et ((φ ^ j) c)) := by
    intro σ j
    induction j with
    | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ j ih =>
      refine ⟨fun z ↦ ?_, fun c ↦ ?_⟩
      · rw [pow_succ, AlgEquiv.mul_apply, show τ σ = ιG σ * Frob from rfl, AlgEquiv.mul_apply,
          show Frob (algebraMap E' Et z) = algebraMap E' Et z from hFrob_E z,
          hιG_E, ih.1, pow_succ, AlgEquiv.mul_apply]
      · rw [pow_succ, AlgEquiv.mul_apply, show τ σ = ιG σ * Frob from rfl, AlgEquiv.mul_apply,
          show Frob (algebraMap kt Et c) = algebraMap kt Et (φ c) from hFrob_k c,
          hιG_k, ih.2, pow_succ, AlgEquiv.mul_apply]
  have hτ_ord : ∀ σ : G, orderOf (τ σ) = e := by
    intro σ
    have hpow_e : τ σ ^ e = 1 := by
      have hσe : σ ^ e = 1 := by rw [← hcard_G]; exact pow_card_eq_one
      have hφe : φ ^ e = 1 := by rw [← hφ_ord]; exact pow_orderOf_eq_one φ
      have h := algEquiv_ext_of_constantCompositum_eq_top (k := k') (k' := kt) (F := E') hcomp_Et
        (τ₁ := (τ σ ^ e).restrictScalars k') (τ₂ := (1 : Et ≃ₐ[K'] Et).restrictScalars k')
        (fun z ↦ by
          change (τ σ ^ e) (algebraMap E' Et z) = algebraMap E' Et z
          rw [(hτ_pow σ e).1, hσe]; rfl)
        (fun c ↦ by
          change (τ σ ^ e) (algebraMap kt Et c) = algebraMap kt Et c
          rw [(hτ_pow σ e).2, hφe]; rfl)
      exact AlgEquiv.ext fun x ↦ congr_arg (fun f : Et ≃ₐ[k'] Et ↦ f x) h
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow_e)
    rw [← hφ_ord]
    refine orderOf_dvd_of_pow_eq_one (AlgEquiv.ext fun c ↦ (algebraMap kt Et).injective ?_)
    have h1 := congr_arg (fun f : Et ≃ₐ[K'] Et ↦ f (algebraMap kt Et c)) (pow_orderOf_eq_one (τ σ))
    rw [(hτ_pow σ _).2] at h1
    exact h1
  let E_tw : G → IntermediateField K' Et := fun σ ↦ zpowersFixedField (τ σ)
  have hE_tw_props : ∀ σ : G,
      IsFunctionField k' (E_tw σ) ∧
      IsIntegrallyClosedIn k' (E_tw σ) ∧
      constantCompositum (E_tw σ) kt Et = ⊤ ∧
      genus k' (E_tw σ) = genus k' E' ∧
      numPlacesDegOne k' (E_tw σ) ≤ r ^ 2 + (2 * genus k' E' + 1) * r := fun σ ↦
    twist_field_props kt hK' hexEt hgen_Et e r hfinrank_kt hcard hr φ hφ_fix (τ σ) (hτ_ord σ)
      (fun c ↦ by simpa using (hτ_pow σ 1).2 c)
  obtain ⟨hgal_Kt, ιG_Kt, hιG_Kt_surj, hιG_Kt_eq⟩ :=
    exists_galois_constantCompositum kt hexE' hcomp_Et e he_pos rfl hfinrank_kt
      (by rw [Nat.card_eq_fintype_card, hcard_G]) ιG hιG_mul hιG_one hιG_inj hιG_k
  exact galois_twist_count_from_constExt kt hK' hE' hexE' hcomp_Et F' he_pos rfl hr_pos
    hfinrank_kt hcard_kt hnumK' hR ιG Frob hιG_E
    (fun z ↦ hFrob_E z) (fun σ j z ↦ (hτ_pow σ j).1 z) hτ_ord hE_tw_props
    hgal_Kt ιG_Kt hιG_Kt_surj hιG_Kt_eq

/-- Core Galois-twist counting lower bound over a square-order finite field `k'` (`|k'| = r ^ 2`):
for a finite Galois extension `E' / k'⟮x⟯` with exact constant field `k'` and intermediate field
`k'⟮x⟯ ≤ F' ≤ E'`, if `r > g_E ^ 2 + 3 * g_E + 1` and at most `R` degree-one places of `k'⟮x⟯`
ramify in `E'`, then `r ^ 2 - [E' : k'⟮x⟯] * (2 * g_E + 1 + R) * r ≤ N₁(F' / k')`. -/
theorem galois_twist_lower_bound_of_galois {k' E' : Type*} [Field k'] [Fintype k'] [Field E']
    [Algebra k' E'] {x : E'} (hx : Transcendental k' x)
    [FiniteDimensional k'⟮x⟯ E'] [IsGalois k'⟮x⟯ E']
    (hexE' : IsIntegrallyClosedIn k' E')
    (F' : IntermediateField k'⟮x⟯ E')
    {r R : ℕ} (hcard : Fintype.card k' = r ^ 2)
    (hr : genus k' E' ^ 2 + 3 * genus k' E' + 1 < r)
    (hR : {P : Place k' k'⟮x⟯ | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' k'⟮x⟯ = P ∧ Place.ramificationIdx k'⟮x⟯ Q ≠ 1}.ncard ≤ R) :
    (r ^ 2 : ℝ) - (Module.finrank k'⟮x⟯ E' * (2 * genus k' E' + 1 + R) : ℝ) * r ≤
      (numPlacesDegOne k' F' : ℝ) :=
  galois_twist_lower_bound_of_galois_aux hx.isFunctionField_adjoin
    (IsFunctionField.of_finiteDimensional_adjoin hx) hexE' F' hcard
    (by rw [numPlacesDegOne_adjoin_transcendental hx, hcard]) hr hR

end Papers.arxiv_2402_11915
