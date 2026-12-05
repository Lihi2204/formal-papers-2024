module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_02751.CategoryA
public import Papers.arxiv_2401_02751.ExtendedReesDim

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Papers.arxiv_2401_02751.QuasiFinite

/-!
# Trivial Extension Step of Amao's Construction (Section 5, Construction 5.3 Steps 1–3)

This module formalizes the first half of **Construction 5.3 (`\label{const}`)** in Section 5 of
Tony J. Puthenpurakal, *"A convenient category to study asymptotic primes and related questions"*
(`arXiv:2401.02751`), under standard Lean axioms:

* `TrivialExt S W`: the commutative trivial extension ring `S ⋉ W` with multiplication
  `(s₁, w₁) * (s₂, w₂) = (s₁ * s₂, s₁ • w₂ + s₂ • w₁)` and Krull dimension equality
  `ringKrullDim (TrivialExt S W) = ringKrullDim S`.
* `trivialExtGrade 𝒮 𝒩'`: the shifted `ℕ`-grading `(Stil)_0 = S_0 ⊕ 0`,
  `(Stil)_{k+1} = S_{k+1} ⊕ N'_k` on `Stil = S ⋉ N'`.
* `amao_trivialExt_step`: given a graded morphism `φ : ℛ → 𝒮` of standard graded `A`-algebras,
  `M ∈ gmod(ℛ)`, `N ∈ gmod(𝒮)`, and a graded `R`-linear map `ι : M →ₗ[R] N`, constructs the degree
  cutoff `r₀ : ℕ`, truncated `S`-submodule `N' = N_{≥ r₀}`, standard graded trivial extension
  `(Stil, 𝒮til)`, and homogeneous degree-`1`-generated ideal `I = R̃_+ Stil` whose powers cut out
  the image of `M_{r₀ + k}` inside `N'_{k}`
  (`(N ⧸ range ι)_{r₀ + k} ≃ₗ[A] N'_k ⧸ (N'_k ∩ I^{k+1})`).

## Source correspondence

* `main.tex`:
  * Construction 5.3 (`\label{const}`, lines 553–577): `TrivialExt`, `trivialExtGrade`,
    `amao_trivialExt_step`.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Commutative trivial extension `S ⋉ W` -/

section TrivialExt

/-- Commutative trivial extension `S ⋉ W` with `(s₁, w₁) * (s₂, w₂) = (s₁ * s₂, s₁ • w₂ + s₂ • w₁)`.
-/
@[ext]
structure TrivialExt (S W : Type u) where
  /-- First (`S`-)component of an element of `S ⋉ W`. -/
  fst : S
  /-- Second (`W`-)component of an element of `S ⋉ W`. -/
  snd : W

section TrivialExtInstances

variable {A S W : Type u} [CommRing A] [CommRing S] [Algebra A S]
  [AddCommGroup W] [Module S W] [Module A W] [IsScalarTower A S W]

instance : CommRing (TrivialExt S W) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul k x := ⟨k • x.fst, k • x.snd⟩
  zsmul k x := ⟨k • x.fst, k • x.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  natCast k := ⟨k, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc _ _ _ := TrivialExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TrivialExt.ext (zero_add _) (zero_add _)
  add_zero _ := TrivialExt.ext (add_zero _) (add_zero _)
  nsmul_zero _ := TrivialExt.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := TrivialExt.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TrivialExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := TrivialExt.ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' _ _ := TrivialExt.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TrivialExt.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TrivialExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := TrivialExt.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := TrivialExt.ext (mul_add x.fst y.fst z.fst) (by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    rw [smul_add, add_smul]; abel)
  right_distrib x y z := TrivialExt.ext (add_mul x.fst y.fst z.fst) (by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    rw [add_smul, smul_add]; abel)
  zero_mul x := TrivialExt.ext (zero_mul x.fst) (by
    change (0 : S) • x.snd + x.fst • (0 : W) = 0
    rw [zero_smul, smul_zero, add_zero])
  mul_zero x := TrivialExt.ext (mul_zero x.fst) (by
    change x.fst • (0 : W) + (0 : S) • x.snd = 0
    rw [smul_zero, zero_smul, add_zero])
  mul_assoc x y z := TrivialExt.ext (mul_assoc x.fst y.fst z.fst) (by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
      mul_comm z.fst x.fst, mul_comm z.fst y.fst]
    abel)
  one_mul x := TrivialExt.ext (one_mul x.fst) (by
    change (1 : S) • x.snd + x.fst • (0 : W) = x.snd
    rw [one_smul, smul_zero, add_zero])
  mul_one x := TrivialExt.ext (mul_one x.fst) (by
    change x.fst • (0 : W) + (1 : S) • x.snd = x.snd
    rw [smul_zero, one_smul, zero_add])
  natCast_zero := TrivialExt.ext Nat.cast_zero rfl
  natCast_succ n := TrivialExt.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := TrivialExt.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := TrivialExt.ext (Int.cast_negSucc n) neg_zero.symm
  mul_comm x y := TrivialExt.ext (mul_comm x.fst y.fst) (add_comm _ _)

instance : Algebra A (TrivialExt S W) where
  smul a x := ⟨a • x.fst, a • x.snd⟩
  algebraMap :=
    { toFun a := ⟨algebraMap A S a, 0⟩
      map_one' := TrivialExt.ext (map_one _) rfl
      map_mul' a b := TrivialExt.ext (map_mul _ a b) (by
        change (0 : W) = algebraMap A S a • (0 : W) + algebraMap A S b • (0 : W)
        simp)
      map_zero' := TrivialExt.ext (map_zero _) rfl
      map_add' a b := TrivialExt.ext (map_add _ a b) (add_zero 0).symm }
  commutes' _ _ := mul_comm _ _
  smul_def' a x := TrivialExt.ext (Algebra.smul_def a x.fst) (by
    change a • x.snd = algebraMap A S a • x.snd + x.fst • (0 : W)
    rw [algebraMap_smul, smul_zero, add_zero])

@[simp]
lemma TrivialExt.fst_zero : (0 : TrivialExt S W).fst = 0 := rfl

@[simp]
lemma TrivialExt.snd_zero : (0 : TrivialExt S W).snd = 0 := rfl

@[simp]
lemma TrivialExt.fst_one : (1 : TrivialExt S W).fst = 1 := rfl

@[simp]
lemma TrivialExt.snd_one : (1 : TrivialExt S W).snd = 0 := rfl

@[simp]
lemma TrivialExt.fst_add (x y : TrivialExt S W) : (x + y).fst = x.fst + y.fst := rfl

@[simp]
lemma TrivialExt.snd_add (x y : TrivialExt S W) : (x + y).snd = x.snd + y.snd := rfl

@[simp]
lemma TrivialExt.fst_mul (x y : TrivialExt S W) : (x * y).fst = x.fst * y.fst := rfl

@[simp]
lemma TrivialExt.snd_mul (x y : TrivialExt S W) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

@[simp]
lemma TrivialExt.fst_smul (a : A) (x : TrivialExt S W) : (a • x).fst = a • x.fst := rfl

@[simp]
lemma TrivialExt.snd_smul (a : A) (x : TrivialExt S W) : (a • x).snd = a • x.snd := rfl

@[simp]
lemma TrivialExt.fst_algebraMap (a : A) :
    (algebraMap A (TrivialExt S W) a).fst = algebraMap A S a := rfl

@[simp]
lemma TrivialExt.snd_algebraMap (a : A) :
    (algebraMap A (TrivialExt S W) a).snd = 0 := rfl

/-- First-projection ring homomorphism `S ⋉ W →+* S`. -/
def trivialExtFstHom : TrivialExt S W →+* S where
  toFun := TrivialExt.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical `A`-algebra inclusion `S →ₐ[A] S ⋉ W`. -/
def trivialExtInlAlgHom : S →ₐ[A] TrivialExt S W where
  toFun s := ⟨s, 0⟩
  map_one' := rfl
  map_mul' s₁ s₂ := TrivialExt.ext rfl (by
    change (0 : W) = s₁ • (0 : W) + s₂ • (0 : W); simp)
  map_zero' := rfl
  map_add' _ _ := TrivialExt.ext rfl (add_zero 0).symm
  commutes' _ := rfl

/-- The square-zero ideal `0 ⊕ W` does not change Krull dimension: `dim(S ⋉ W) = dim S`. -/
theorem ringKrullDim_trivialExt :
    ringKrullDim (TrivialExt S W) = ringKrullDim S := by
  refine (ringKrullDim_eq_of_surjective_of_nilpotent_ker trivialExtFstHom
    (fun s ↦ ⟨⟨s, 0⟩, rfl⟩) fun x hx ↦ ⟨2, ?_⟩).symm
  have hx0 : x.fst = 0 := hx
  rw [pow_two]
  exact TrivialExt.ext (by simp [hx0]) (by simp [hx0])

@[simp]
lemma trivialExt_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TrivialExt S W) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum trivialExtFstHom f s

@[simp]
lemma trivialExt_snd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TrivialExt S W) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum ({ toFun := TrivialExt.snd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    TrivialExt S W →+ W) f s

/-- Shifted `ℕ`-grading on `S ⋉ W`: degree `0` is `𝒮 0 ⊕ 0`, degree `k + 1` is `𝒮 (k + 1) ⊕ 𝒩' k`.
-/
def trivialExtGrade (𝒮 : ℕ → Submodule A S) (𝒩' : ℕ → Submodule A W) :
    ℕ → Submodule A (TrivialExt S W)
  | 0 =>
    { carrier := { x : TrivialExt S W | x.fst ∈ 𝒮 0 ∧ x.snd = 0 }
      add_mem' := fun ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ ↦
        ⟨(𝒮 0).add_mem h₁ h₂, by simp [z₁, z₂]⟩
      zero_mem' := ⟨(𝒮 0).zero_mem, rfl⟩
      smul_mem' := fun a {_} ⟨h₁, z₁⟩ ↦
        ⟨(𝒮 0).smul_mem a h₁, by simp [z₁]⟩ }
  | k + 1 =>
    { carrier := { x : TrivialExt S W | x.fst ∈ 𝒮 (k + 1) ∧ x.snd ∈ 𝒩' k }
      add_mem' := fun ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ ↦ ⟨(𝒮 (k + 1)).add_mem h₁ h₂, (𝒩' k).add_mem z₁ z₂⟩
      zero_mem' := ⟨(𝒮 (k + 1)).zero_mem, (𝒩' k).zero_mem⟩
      smul_mem' := fun a {_} ⟨h₁, z₁⟩ ↦ ⟨(𝒮 (k + 1)).smul_mem a h₁, (𝒩' k).smul_mem a z₁⟩ }

@[simp]
lemma mem_trivialExtGrade_zero (𝒮 : ℕ → Submodule A S) (𝒩' : ℕ → Submodule A W)
    (x : TrivialExt S W) :
    x ∈ trivialExtGrade 𝒮 𝒩' 0 ↔ x.fst ∈ 𝒮 0 ∧ x.snd = 0 := Iff.rfl

@[simp]
lemma mem_trivialExtGrade_succ (𝒮 : ℕ → Submodule A S) (𝒩' : ℕ → Submodule A W) (k : ℕ)
    (x : TrivialExt S W) :
    x ∈ trivialExtGrade 𝒮 𝒩' (k + 1) ↔ x.fst ∈ 𝒮 (k + 1) ∧ x.snd ∈ 𝒩' k := Iff.rfl

end TrivialExtInstances

end TrivialExt

/-! ### Construction 5.3 Steps 1–3 (`amao_trivialExt_step`) -/

section AmaoTrivialExtStep

/-- Output of Steps 1–3 of Construction 5.3 (`\label{const}`): truncation at degree `r₀`, standard
graded trivial extension `Stil = TrivialExt S N'`, and degree-`1`-generated homogeneous ideal
`I ◁ Stil` cutting out `M_{r₀ + k}` in `N'_k`. -/
theorem amao_trivialExt_step {A R S M N : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [hRG : IsStandardGraded A ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮] [hSG : IsStandardGraded A 𝒮]
    (φ : R →ₐ[A] S) (hφ_gr : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N}
    (hM : InGMod ℛ ℳ) (hN : InGMod 𝒮 𝒩)
    (ι : let _ : Module R N := Module.compHom N φ.toRingHom; M →ₗ[R] N)
    (hι_gr : let _ : Module R N := Module.compHom N φ.toRingHom; IsGradedHom ℳ 𝒩 ι) :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N :=
      ⟨fun a r y ↦ by
        change φ (a • r) • y = a • (φ r • y)
        rw [map_smul, smul_assoc]⟩
    ∃ (r₀ : ℕ) (N' : Type u) (_ : AddCommGroup N') (_ : Module S N') (_ : Module A N')
      (_ : IsScalarTower A S N') (𝒩' : ℕ → Submodule A N') (_ : SetLike.GradedSMul 𝒮 𝒩')
      (_ : GradedAlgebra (trivialExtGrade 𝒮 𝒩'))
      (_ : IsStandardGraded A (trivialExtGrade 𝒮 𝒩'))
      (M'_sub : ℕ → Submodule A N')
      (Gen₁ : Set (TrivialExt S N')),
      Gen₁ ⊆ (trivialExtGrade 𝒮 𝒩' 1 : Set (TrivialExt S N')) ∧
      (∀ (i : ℕ) {z : TrivialExt S N'}, z ∈ (Ideal.span Gen₁) ^ i →
        ∀ j < i, (DirectSum.decompose (trivialExtGrade 𝒮 𝒩') z j : TrivialExt S N') = 0) ∧
      (∀ (k : ℕ) (n : 𝒩' k),
        (⟨0, n.1⟩ : TrivialExt S N') ∈ (Ideal.span Gen₁) ^ (k + 1) ↔ n.1 ∈ M'_sub k) ∧
      (∀ k : ℕ, Nonempty (quotientGrade 𝒩 (LinearMap.range ι) ((r₀ : ℤ) + (k : ℤ)) ≃ₗ[A]
        (↥(𝒩' k) ⧸ (M'_sub k).comap (𝒩' k).subtype))) := by
  classical
  let _ : Module R N := Module.compHom N φ.toRingHom
  have : IsScalarTower A R N :=
    ⟨fun a r y ↦ by
      change φ (a • r) • y = a • (φ r • y)
      rw [map_smul, smul_assoc]⟩
  let _ := hM.isGradedMod
  let _ := hM.isGradedMod.decomposition
  let _ := hN.isGradedMod
  let _ := hN.isGradedMod.decomposition
  have hModN_R : IsGradedMod ℛ 𝒩 :=
    ⟨hN.isGradedMod.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m n
        (φ r) x (hφ_gr m r hr) hx⟩⟩
  have : IsNoetherianRing S := IsStandardGraded.isNoetherianRing 𝒮
  -- Step 1: Choose truncation degree `r₀ : ℕ` above all homogeneous generator degrees of `M` & `N`
  have := hM.finite
  have := hN.finite
  obtain ⟨sM, hsM⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨sN, hsN⟩ := Module.Finite.fg_top (R := S) (M := N)
  let degM : Finset ℤ := sM.biUnion fun g ↦ (DirectSum.decompose ℳ g).support
  let degN : Finset ℤ := sN.biUnion fun g ↦ (DirectSum.decompose 𝒩 g).support
  let maxM : ℤ := (insert 0 degM).max' (Finset.insert_nonempty 0 degM)
  let maxN : ℤ := (insert 0 degN).max' (Finset.insert_nonempty 0 degN)
  let r_int : ℤ := max maxM maxN
  have hr_nonneg : 0 ≤ r_int :=
    le_trans (Finset.le_max' _ 0 (Finset.mem_insert_self 0 degM)) (le_max_left _ _)
  let r₀ : ℕ := r_int.toNat
  have hr₀_eq : (r₀ : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
  have hdegM_le : ∀ g ∈ sM, ∀ d ∈ (DirectSum.decompose ℳ g).support, d ≤ (r₀ : ℤ) := by
    intro g hg d hd
    rw [hr₀_eq]
    refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_max' _ d (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, hd⟩))
  have hdegN_le : ∀ g ∈ sN, ∀ d ∈ (DirectSum.decompose 𝒩 g).support, d ≤ (r₀ : ℤ) := by
    intro g hg d hd
    rw [hr₀_eq]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_max' _ d (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, hd⟩))
  -- Degree-generation above `r₀`: `ℳ (r₀ + k) ≤ ℛ k • ℳ r₀` and `𝒩 (r₀ + k) ≤ 𝒮 k • 𝒩 r₀`
  have hM_gen_r₀ : ∀ (k : ℕ) (x : M), x ∈ ℳ ((r₀ : ℤ) + (k : ℤ)) →
      x ∈ Submodule.span A { z : M | ∃ r ∈ ℛ k, ∃ m₀ ∈ ℳ (r₀ : ℤ), r • m₀ = z } := by
    intro k x hx
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp (hsM ▸ Submodule.mem_top : x ∈ _)
    rw [← DirectSum.decompose_of_mem_same ℳ hx, ← hc, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hsm : c g • g = ∑ m ∈ (DirectSum.decompose ℛ (c g)).support,
        ∑ d ∈ (DirectSum.decompose ℳ g).support,
          (DirectSum.decompose ℛ (c g) m : R) • (DirectSum.decompose ℳ g d : M) := by
      conv_lhs =>
        arg 1
        rw [← DirectSum.sum_support_decompose ℛ (c g)]
      conv_lhs =>
        arg 2
        rw [← DirectSum.sum_support_decompose ℳ g]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
    rw [hsm, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hmem_md : (DirectSum.decompose ℛ (c g) m : R) • (DirectSum.decompose ℳ g d : M) ∈
        ℳ ((m : ℤ) + d) :=
      (nat_vadd_int m d) ▸ hM.isGradedMod.graded_smul.smul_mem (SetLike.coe_mem _)
        (SetLike.coe_mem _)
    by_cases hmd : (m : ℤ) + d = (r₀ : ℤ) + (k : ℤ)
    · rw [DirectSum.decompose_of_mem_same ℳ (hmd ▸ hmem_md)]
      have hd_le : d ≤ (r₀ : ℤ) := hdegM_le g hg d hd
      let t : ℕ := ((r₀ : ℤ) - d).toNat
      have hm_eq : m = k + t := by omega
      have hrm : (DirectSum.decompose ℛ (c g) m : R) ∈ ℛ k * ℛ t := by
        rw [← IsStandardGraded.grade_add_eq_mul ℛ k t, ← hm_eq]
        exact SetLike.coe_mem _
      refine Submodule.mul_induction_on hrm ?_ ?_
      · intro u hu v hv
        rw [mul_smul]
        refine Submodule.subset_span ⟨u, hu, v • (DirectSum.decompose ℳ g d : M), ?_, rfl⟩
        have htd : (t : ℤ) + d = (r₀ : ℤ) := by omega
        exact htd ▸
          (nat_vadd_int t d ▸ hM.isGradedMod.graded_smul.smul_mem hv (SetLike.coe_mem _))
      · intro r₁ r₂ h₁ h₂; rw [add_smul]; exact Submodule.add_mem _ h₁ h₂
    · rw [DirectSum.decompose_of_mem_ne ℳ hmem_md hmd]
      exact Submodule.zero_mem _
  have hN_gen_r₀ : ∀ (k : ℕ) (y : N), y ∈ 𝒩 ((r₀ : ℤ) + (k : ℤ)) →
      y ∈ Submodule.span A { z : N | ∃ s ∈ 𝒮 k, ∃ y₀ ∈ 𝒩 (r₀ : ℤ), s • y₀ = z } := by
    intro k y hy
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp (hsN ▸ Submodule.mem_top : y ∈ _)
    rw [← DirectSum.decompose_of_mem_same 𝒩 hy, ← hc, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hsm : c g • g = ∑ m ∈ (DirectSum.decompose 𝒮 (c g)).support,
        ∑ d ∈ (DirectSum.decompose 𝒩 g).support,
          (DirectSum.decompose 𝒮 (c g) m : S) • (DirectSum.decompose 𝒩 g d : N) := by
      conv_lhs =>
        arg 1
        rw [← DirectSum.sum_support_decompose 𝒮 (c g)]
      conv_lhs =>
        arg 2
        rw [← DirectSum.sum_support_decompose 𝒩 g]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
    rw [hsm, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hmem_md : (DirectSum.decompose 𝒮 (c g) m : S) • (DirectSum.decompose 𝒩 g d : N) ∈
        𝒩 ((m : ℤ) + d) :=
      (nat_vadd_int m d) ▸ hN.isGradedMod.graded_smul.smul_mem (SetLike.coe_mem _)
        (SetLike.coe_mem _)
    by_cases hmd : (m : ℤ) + d = (r₀ : ℤ) + (k : ℤ)
    · rw [DirectSum.decompose_of_mem_same 𝒩 (hmd ▸ hmem_md)]
      have hd_le : d ≤ (r₀ : ℤ) := hdegN_le g hg d hd
      let t : ℕ := ((r₀ : ℤ) - d).toNat
      have hm_eq : m = k + t := by omega
      have hsm_mem : (DirectSum.decompose 𝒮 (c g) m : S) ∈ 𝒮 k * 𝒮 t := by
        rw [← IsStandardGraded.grade_add_eq_mul 𝒮 k t, ← hm_eq]
        exact SetLike.coe_mem _
      refine Submodule.mul_induction_on hsm_mem ?_ ?_
      · intro u hu v hv
        rw [mul_smul]
        refine Submodule.subset_span ⟨u, hu, v • (DirectSum.decompose 𝒩 g d : N), ?_, rfl⟩
        have htd : (t : ℤ) + d = (r₀ : ℤ) := by omega
        exact htd ▸
          (nat_vadd_int t d ▸ hN.isGradedMod.graded_smul.smul_mem hv (SetLike.coe_mem _))
      · intro s₁ s₂ h₁ h₂; rw [add_smul]; exact Submodule.add_mem _ h₁ h₂
    · rw [DirectSum.decompose_of_mem_ne 𝒩 hmem_md hmd]
      exact Submodule.zero_mem _
  -- Truncated `S`-submodule `N' = N_{≥ r₀}` and shifted `ℕ`-grading `𝒩'`
  let N'_sub : Submodule S N :=
    { carrier := { x : N | ∀ d < (r₀ : ℤ), (DirectSum.decompose 𝒩 x d : N) = 0 }
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {x y} hx hy d hd ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx d hd, hy d hd,
          add_zero]
      smul_mem' := fun s {x} hx d hd ↦ by
        have hsx : s • x = ∑ m ∈ (DirectSum.decompose 𝒮 s).support,
            ∑ n ∈ (DirectSum.decompose 𝒩 x).support,
              (DirectSum.decompose 𝒮 s m : S) • (DirectSum.decompose 𝒩 x n : N) := by
          conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮 s,
            ← DirectSum.sum_support_decompose 𝒩 x, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
        rw [hsx, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn_ge : (r₀ : ℤ) ≤ n := by
          by_contra hlt
          exact (DFinsupp.mem_support_toFun _ _).mp hn (Subtype.ext (hx n (not_le.mp hlt)))
        have hmem : (DirectSum.decompose 𝒮 s m : S) • (DirectSum.decompose 𝒩 x n : N) ∈
            𝒩 ((m : ℤ) + n) :=
          (nat_vadd_int m n) ▸ hN.isGradedMod.graded_smul.smul_mem (SetLike.coe_mem _)
            (SetLike.coe_mem _)
        exact DirectSum.decompose_of_mem_ne 𝒩 hmem (by omega) }
  let N' := ↥N'_sub
  have hmem_N'_of_grade : ∀ (k : ℕ) {y : N}, y ∈ 𝒩 ((r₀ : ℤ) + (k : ℤ)) → y ∈ N'_sub :=
    fun _ {_} hy _ hd ↦ DirectSum.decompose_of_mem_ne 𝒩 hy (by omega)
  let 𝒩' : ℕ → Submodule A N' := fun k ↦
    { carrier := { x : N' | x.1 ∈ 𝒩 ((r₀ : ℤ) + (k : ℤ)) }
      add_mem' := fun hx hy ↦ (𝒩 ((r₀ : ℤ) + (k : ℤ))).add_mem hx hy
      zero_mem' := (𝒩 ((r₀ : ℤ) + (k : ℤ))).zero_mem
      smul_mem' := fun a {_} hx ↦ (𝒩 ((r₀ : ℤ) + (k : ℤ))).smul_mem a hx }
  have hSMul_𝒩' : SetLike.GradedSMul 𝒮 𝒩' :=
    { smul_mem := fun m k s x hs hx ↦ by
        have h1 : s • x.1 ∈ 𝒩 ((m : ℤ) + ((r₀ : ℤ) + (k : ℤ))) :=
          (nat_vadd_int m _) ▸ hN.isGradedMod.graded_smul.smul_mem hs hx
        have hdeg : (m : ℤ) + ((r₀ : ℤ) + (k : ℤ)) = (r₀ : ℤ) + ((m + k : ℕ) : ℤ) := by omega
        rwa [hdeg] at h1 }
  let proj𝒩' : ∀ k : ℕ, N' →ₗ[A] 𝒩' k := fun k ↦
    { toFun x := ⟨⟨(DirectSum.decompose 𝒩 x.1 ((r₀ : ℤ) + (k : ℤ)) : N),
        hmem_N'_of_grade k (SetLike.coe_mem _)⟩, SetLike.coe_mem _⟩
      map_add' x y := Subtype.ext (Subtype.ext (by
        change (DirectSum.decompose 𝒩 (x.1 + y.1) _ : N) =
          (DirectSum.decompose 𝒩 x.1 _ : N) + (DirectSum.decompose 𝒩 y.1 _ : N)
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]))
      map_smul' a x := Subtype.ext (Subtype.ext (by
        change (DirectSum.decompose 𝒩 (a • x.1) _ : N) = a • _
        have hlin : (DirectSum.decomposeLinearEquiv 𝒩 : N ≃ₗ[A] ⨁ d, 𝒩 d) (a • x.1) =
            a • (DirectSum.decomposeLinearEquiv 𝒩 : N ≃ₗ[A] ⨁ d, 𝒩 d) x.1 := map_smul _ _ _
        exact congrArg (fun w : ⨁ d, 𝒩 d ↦ (w ((r₀ : ℤ) + (k : ℤ)) : N)) hlin)) }
  have hproj𝒩'_of_mem : ∀ (k m : ℕ) (z : 𝒩' m),
      ((proj𝒩' k z.1 : 𝒩' k) : N').1 = if m = k then z.1.1 else 0 := by
    intro k m z
    change (DirectSum.decompose 𝒩 z.1.1 ((r₀ : ℤ) + (k : ℤ)) : N) = _
    by_cases hmk : m = k
    · subst hmk; rw [ite_eq_left rfl]; exact DirectSum.decompose_of_mem_same 𝒩 z.2
    · rw [ite_eq_right hmk]; exact DirectSum.decompose_of_mem_ne 𝒩 z.2 (by omega)
  have hInt_𝒩' : DirectSum.IsInternal 𝒩' := by
    refine ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩
    · ext k
      have hk := congrArg (fun z : N' ↦ ((proj𝒩' k z : 𝒩' k) : N').1) huv
      have heval : ∀ w : ⨁ m, 𝒩' m,
          ((proj𝒩' k (DirectSum.coeAddMonoidHom 𝒩' w) : 𝒩' k) : N').1 =
            ((w k : 𝒩' k) : N').1 := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => simp
        | of m z =>
          rw [DirectSum.coeAddMonoidHom_of, hproj𝒩'_of_mem]
          by_cases hmk : m = k
          · subst hmk; simp
          · simp [hmk, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmk)]
        | add w₁ w₂ h₁ h₂ =>
          rw [map_add, map_add]
          change ((proj𝒩' k _ : 𝒩' k) : N').1 + ((proj𝒩' k _ : 𝒩' k) : N').1 =
            ((w₁ k : 𝒩' k) : N').1 + ((w₂ k : 𝒩' k) : N').1
          exact congrArg₂ (· + ·) h₁ h₂
      rwa [heval, heval] at hk
    · let supp_nat : Finset ℕ :=
        (DirectSum.decompose 𝒩 x.1).support.image fun d ↦ (d - (r₀ : ℤ)).toNat
      refine ⟨∑ k ∈ supp_nat, DirectSum.lof A ℕ (fun j ↦ 𝒩' j) k (proj𝒩' k x), Subtype.ext ?_⟩
      rw [map_sum, Submodule.coe_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
      conv_rhs => rw [← DirectSum.sum_support_decompose 𝒩 x.1]
      have hsub : (DirectSum.decompose 𝒩 x.1).support =
          supp_nat.image fun k : ℕ ↦ (r₀ : ℤ) + (k : ℤ) := by
        ext d
        simp only [supp_nat, Finset.mem_image]
        refine ⟨fun hd ↦ ?_, fun ⟨k, ⟨d', hd', hkd⟩, hdk⟩ ↦ ?_⟩
        · have hd_ge : (r₀ : ℤ) ≤ d := by
            by_contra hlt
            exact (DFinsupp.mem_support_toFun _ _).mp hd (Subtype.ext (x.2 d (not_le.mp hlt)))
          exact ⟨(d - (r₀ : ℤ)).toNat, ⟨d, hd, rfl⟩, by omega⟩
        · have hd'_ge : (r₀ : ℤ) ≤ d' := by
            by_contra hlt
            exact (DFinsupp.mem_support_toFun _ _).mp hd' (Subtype.ext (x.2 d' (not_le.mp hlt)))
          have heq : d = d' := by omega
          rwa [heq]
      conv_rhs => rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      rfl
  let _ : DirectSum.Decomposition 𝒩' := hInt_𝒩'.chooseDecomposition
  let M'_sub : ∀ k : ℕ, Submodule A N' := fun k ↦
    { carrier := { x : N' | ∃ m ∈ ℳ ((r₀ : ℤ) + (k : ℤ)), ι m = x.1 }
      zero_mem' := ⟨0, (ℳ _).zero_mem, map_zero ι⟩
      add_mem' := fun ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩ ↦
        ⟨m₁ + m₂, (ℳ _).add_mem hm₁ hm₂, by rw [map_add, h₁, h₂]; rfl⟩
      smul_mem' := fun a {_} ⟨m, hm, hm_eq⟩ ↦
        ⟨a • m, (ℳ _).smul_mem a hm, by
          change ι (a • m) = a • _
          rw [← algebraMap_smul R a m, map_smul, algebraMap_smul, hm_eq]⟩ }
  have hquot_equiv : ∀ k : ℕ,
      Nonempty (quotientGrade 𝒩 (LinearMap.range ι) ((r₀ : ℤ) + (k : ℤ)) ≃ₗ[A]
        (↥(𝒩' k) ⧸ (M'_sub k).comap (𝒩' k).subtype)) := by
    intro k
    let _ := hModN_R
    let _ := hModN_R.decomposition
    have hrange_hom : IsHomogeneousSubmodule 𝒩 (LinearMap.range ι) :=
      IsHomogeneousSubmodule.range (ℛ := ℛ) hι_gr
    let _ := isGradedMod_quotientGrade (ℛ := ℛ) hrange_hom
    let toN'k : 𝒩 ((r₀ : ℤ) + (k : ℤ)) →ₗ[A] 𝒩' k :=
      { toFun y := ⟨⟨y.1, hmem_N'_of_grade k y.2⟩, y.2⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    let f_fwd : 𝒩 ((r₀ : ℤ) + (k : ℤ)) →ₗ[A] (↥(𝒩' k) ⧸ (M'_sub k).comap (𝒩' k).subtype) :=
      ((M'_sub k).comap (𝒩' k).subtype).mkQ.comp toN'k
    let f_tgt : 𝒩 ((r₀ : ℤ) + (k : ℤ)) →ₗ[A]
        quotientGrade 𝒩 (LinearMap.range ι) ((r₀ : ℤ) + (k : ℤ)) :=
      gradedPieceLinearMap (isGradedHom_mkQ 𝒩 (LinearMap.range ι)) ((r₀ : ℤ) + (k : ℤ))
    have hker_eq : LinearMap.ker f_tgt = LinearMap.ker f_fwd := by
      ext y
      constructor
      · intro hy
        have hy0 : (f_tgt y : N ⧸ LinearMap.range ι) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp hy)
        rw [coe_gradedPieceLinearMap_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hy0
        rcases hy0 with ⟨m, hm⟩
        rw [LinearMap.mem_ker]
        change ((M'_sub k).comap (𝒩' k).subtype).mkQ (toN'k y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨(DirectSum.decompose ℳ m ((r₀ : ℤ) + (k : ℤ)) : M), SetLike.coe_mem _, ?_⟩
        change ι (DirectSum.decompose ℳ m ((r₀ : ℤ) + (k : ℤ)) : M) = y.1
        have hm_sum : ι m = ∑ d ∈ (DirectSum.decompose ℳ m).support,
            ι (DirectSum.decompose ℳ m d : M) :=
          (congrArg ι (DirectSum.sum_support_decompose ℳ m).symm).trans (map_sum ι _ _)
        have hy_dec : (DirectSum.decompose 𝒩 y.1 ((r₀ : ℤ) + (k : ℤ)) : N) = y.1 :=
          DirectSum.decompose_of_mem_same 𝒩 y.2
        rw [← hy_dec, ← hm, hm_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
          Submodule.coe_sum]
        by_cases hsupp : ((r₀ : ℤ) + (k : ℤ)) ∈ (DirectSum.decompose ℳ m).support
        · rw [Finset.sum_eq_single ((r₀ : ℤ) + (k : ℤ))]
          · exact (DirectSum.decompose_of_mem_same 𝒩
              ((isGradedHom_iff ℳ 𝒩 ι).mp hι_gr _ _ (SetLike.coe_mem _))).symm
          · intro d _ hne
            exact DirectSum.decompose_of_mem_ne 𝒩
              ((isGradedHom_iff ℳ 𝒩 ι).mp hι_gr d _ (SetLike.coe_mem _)) hne
          · intro hnot; exact absurd hsupp hnot
        · rw [DFinsupp.notMem_support_iff.mp hsupp, Submodule.coe_zero, map_zero]
          refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
          have hne : d ≠ (r₀ : ℤ) + (k : ℤ) := fun h ↦ hsupp (h ▸ hd)
          exact DirectSum.decompose_of_mem_ne 𝒩
            ((isGradedHom_iff ℳ 𝒩 ι).mp hι_gr d _ (SetLike.coe_mem _)) hne
      · intro hy
        rw [LinearMap.mem_ker] at hy
        change ((M'_sub k).comap (𝒩' k).subtype).mkQ (toN'k y) = 0 at hy
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
        rcases hy with ⟨m, _, hm⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        rw [coe_gradedPieceLinearMap_apply, ZeroMemClass.coe_zero, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨m, hm⟩
    have hf_tgt_surj : Function.Surjective f_tgt :=
      surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
        (Submodule.mkQ_surjective _) _
    have hf_fwd_surj : Function.Surjective f_fwd := by
      intro q
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨⟨z.1.1, z.2⟩, rfl⟩
    exact ⟨(LinearMap.quotKerEquivOfSurjective f_tgt hf_tgt_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker_eq).trans
        (LinearMap.quotKerEquivOfSurjective f_fwd hf_fwd_surj))⟩
  -- Step 2: Standard graded trivial extension `Stil = TrivialExt S N'` (`𝒮til = trivialExtGrade`)
  let Stil := TrivialExt S N'
  let 𝒮til : ℕ → Submodule A Stil := trivialExtGrade 𝒮 𝒩'
  let _ : SetLike.GradedMonoid 𝒮til :=
    { one_mem := ⟨SetLike.GradedOne.one_mem, rfl⟩
      mul_mem := fun i j x y hx hy ↦ by
        cases i with
        | zero =>
          cases j with
          | zero =>
            refine ⟨SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
            change x.fst • y.snd + y.fst • x.snd = 0
            rw [hx.2, hy.2, smul_zero, smul_zero, add_zero]
          | succ k =>
            rw [Nat.zero_add]
            refine ⟨(Nat.zero_add (k + 1)) ▸ SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
            change x.fst • y.snd + y.fst • x.snd ∈ 𝒩' k
            rw [hx.2, smul_zero, add_zero]
            exact (Nat.zero_add k) ▸ @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩'
              hSMul_𝒩' 0 k x.fst y.snd hx.1 hy.2
        | succ m =>
          cases j with
          | zero =>
            rw [Nat.add_zero]
            refine ⟨(Nat.add_zero (m + 1)) ▸ SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
            change x.fst • y.snd + y.fst • x.snd ∈ 𝒩' m
            rw [hy.2, smul_zero, zero_add]
            exact (Nat.zero_add m) ▸ @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩'
              hSMul_𝒩' 0 m y.fst x.snd hy.1 hx.2
          | succ k =>
            have hadd : (m + 1) + (k + 1) = (m + 1 + k) + 1 := by omega
            rw [hadd]
            refine ⟨hadd ▸ SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
            change x.fst • y.snd + y.fst • x.snd ∈ 𝒩' (m + 1 + k)
            have h1 := @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩'
              hSMul_𝒩' (m + 1) k x.fst y.snd hx.1 hy.2
            have h2 := @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩'
              hSMul_𝒩' (k + 1) m y.fst x.snd hy.1 hx.2
            have h2' : y.fst • x.snd ∈ 𝒩' (m + 1 + k) :=
              (by omega : k + 1 + m = m + 1 + k) ▸ h2
            exact (𝒩' (m + 1 + k)).add_mem h1 h2' }
  let proj𝒮til : ∀ m : ℕ, Stil →ₗ[A] 𝒮til m := fun m ↦
    match m with
    | 0 =>
      { toFun x := ⟨⟨(DirectSum.decompose 𝒮 x.fst 0 : S), 0⟩, ⟨SetLike.coe_mem _, rfl⟩⟩
        map_add' x y := Subtype.ext (TrivialExt.ext (by
          change (DirectSum.decompose 𝒮 (x.fst + y.fst) 0 : S) = _
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; rfl)
          (add_zero 0).symm)
        map_smul' a x := Subtype.ext (TrivialExt.ext (by
          change (DirectSum.decompose 𝒮 (a • x.fst) 0 : S) = a • _
          have hlin := map_smul (DirectSum.decomposeLinearEquiv 𝒮 : S ≃ₗ[A] ⨁ k, 𝒮 k) a x.fst
          exact congrArg (fun w : ⨁ k, 𝒮 k ↦ (w 0 : S)) hlin) (smul_zero a).symm) }
    | k + 1 =>
      { toFun x := ⟨⟨(DirectSum.decompose 𝒮 x.fst (k + 1) : S), (proj𝒩' k x.snd : N')⟩,
          ⟨SetLike.coe_mem _, (proj𝒩' k x.snd).2⟩⟩
        map_add' x y := Subtype.ext (TrivialExt.ext (by
          change (DirectSum.decompose 𝒮 (x.fst + y.fst) (k + 1) : S) = _
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; rfl)
          (congrArg Subtype.val (map_add (proj𝒩' k) x.snd y.snd)))
        map_smul' a x := Subtype.ext (TrivialExt.ext (by
          change (DirectSum.decompose 𝒮 (a • x.fst) (k + 1) : S) = a • _
          have hlin := map_smul (DirectSum.decomposeLinearEquiv 𝒮 : S ≃ₗ[A] ⨁ j, 𝒮 j) a x.fst
          exact congrArg (fun w : ⨁ j, 𝒮 j ↦ (w (k + 1) : S)) hlin)
          (congrArg Subtype.val (map_smul (proj𝒩' k) a x.snd))) }
  have hproj𝒮til_mem : ∀ (m n : ℕ) (z : 𝒮til n),
      (proj𝒮til m z.1 : Stil) = if n = m then z.1 else 0 := by
    intro m n z
    cases m with
    | zero =>
      cases n with
      | zero =>
        rw [ite_eq_left rfl]
        exact TrivialExt.ext (DirectSum.decompose_of_mem_same 𝒮 z.2.1) z.2.2.symm
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j)]
        exact TrivialExt.ext (DirectSum.decompose_of_mem_ne 𝒮 z.2.1 (by omega)) rfl
    | succ k =>
      cases n with
      | zero =>
        rw [ite_eq_right (Nat.zero_ne_add_one k)]
        refine TrivialExt.ext (DirectSum.decompose_of_mem_ne 𝒮 z.2.1 (by omega)) ?_
        change (proj𝒩' k z.1.snd : N') = 0
        rw [z.2.2, map_zero, Submodule.coe_zero]
      | succ j =>
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl]
          refine TrivialExt.ext (DirectSum.decompose_of_mem_same 𝒮 z.2.1) (Subtype.ext ?_)
          have h1 := hproj𝒩'_of_mem j j ⟨z.1.snd, z.2.2⟩
          rwa [ite_eq_left rfl] at h1
        · have hne : j + 1 ≠ k + 1 := by omega
          rw [ite_eq_right hne]
          refine TrivialExt.ext (DirectSum.decompose_of_mem_ne 𝒮 z.2.1 hne) (Subtype.ext ?_)
          have h1 := hproj𝒩'_of_mem k j ⟨z.1.snd, z.2.2⟩
          rwa [ite_eq_right hjk] at h1
  have hInt_𝒮til : DirectSum.IsInternal 𝒮til := by
    refine ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩
    · refine DFinsupp.ext fun m ↦ Subtype.ext ?_
      have hm := congrArg (fun z : Stil ↦ (proj𝒮til m z : Stil)) huv
      have heval : ∀ w : ⨁ n, 𝒮til n,
          (proj𝒮til m (DirectSum.coeAddMonoidHom 𝒮til w) : Stil) = (w m : Stil) := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => simp
        | of n z =>
          rw [DirectSum.coeAddMonoidHom_of, hproj𝒮til_mem]
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnm)]
        | add w₁ w₂ h₁ h₂ =>
          rw [map_add, map_add, Submodule.coe_add, h₁, h₂, DirectSum.add_apply, Submodule.coe_add]
      rwa [heval, heval] at hm
    · let supp_Stil : Finset ℕ :=
        insert 0 ((DirectSum.decompose 𝒮 x.fst).support ∪
          ((DirectSum.decompose 𝒩 x.snd.1).support.image fun d ↦ (d - (r₀ : ℤ)).toNat + 1))
      refine ⟨∑ m ∈ supp_Stil, DirectSum.lof A ℕ (fun n ↦ 𝒮til n) m (proj𝒮til m x), ?_⟩
      rw [map_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
      refine TrivialExt.ext ?_ (Subtype.ext ?_)
      · rw [trivialExt_fst_finset_sum]
        have hproj_fst : ∀ m : ℕ,
            (proj𝒮til m x : Stil).fst = (DirectSum.decompose 𝒮 x.fst m : S) := by
          intro m; cases m <;> rfl
        simp_rw [hproj_fst]
        conv_rhs => rw [← DirectSum.sum_support_decompose 𝒮 x.fst]
        dsimp only [supp_Stil]
        refine (Finset.sum_subset
          (fun m hm ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
          fun m _ hnot ↦ ?_).symm
        rw [DFinsupp.notMem_support_iff.mp hnot, Submodule.coe_zero]
      · rw [trivialExt_snd_finset_sum]
        change ((∑ m ∈ supp_Stil, (proj𝒮til m x : Stil).snd : N') : N) = x.snd.1
        rw [Submodule.coe_sum]
        have h0_mem : (0 : ℕ) ∈ supp_Stil := Finset.mem_insert_self 0 _
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have h0_snd : ((proj𝒮til 0 x : Stil).snd : N) = 0 := rfl
        rw [h0_snd, zero_add]
        conv_rhs => rw [← DirectSum.sum_support_decompose 𝒩 x.snd.1]
        let f_deg : ℕ → ℤ := fun m ↦ (r₀ : ℤ) + ((m - 1 : ℕ) : ℤ)
        have hinj_on : Set.InjOn f_deg (supp_Stil.erase 0 : Set ℕ) := by
          intro m₁ hm₁ m₂ hm₂ hfeq
          have hm₁_ne : m₁ ≠ 0 := (Finset.mem_erase.mp hm₁).1
          have hm₂_ne : m₂ ≠ 0 := (Finset.mem_erase.mp hm₂).1
          dsimp only [f_deg] at hfeq
          omega
        have hsupp_sub : (DirectSum.decompose 𝒩 x.snd.1).support ⊆
            (supp_Stil.erase 0).image f_deg := by
          intro d hd
          have hd_ge : (r₀ : ℤ) ≤ d := by
            by_contra hlt
            exact (DFinsupp.mem_support_toFun _ _).mp hd (Subtype.ext (x.snd.2 d (not_le.mp hlt)))
          let m := (d - (r₀ : ℤ)).toNat + 1
          refine Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨by omega, ?_⟩, by
            dsimp only [f_deg, m]; omega⟩
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
        have hterm : ∀ m ∈ supp_Stil.erase 0,
            ((proj𝒮til m x : Stil).snd : N) = (DirectSum.decompose 𝒩 x.snd.1 (f_deg m) : N) := by
          intro m hm
          rcases Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hm).1 with ⟨k, rfl⟩
          rfl
        rw [Finset.sum_congr rfl hterm,
          ← Finset.sum_image (f := fun d : ℤ ↦ (DirectSum.decompose 𝒩 x.snd.1 d : N)) hinj_on]
        refine (Finset.sum_subset hsupp_sub fun d _ hnot ↦ ?_).symm
        rw [DFinsupp.notMem_support_iff.mp hnot, Submodule.coe_zero]
  let _ : GradedAlgebra 𝒮til := DirectSum.IsInternal.gradedAlgebra hInt_𝒮til
  have hSG_𝒮til : IsStandardGraded A 𝒮til := by
    refine (isStandardGraded_iff 𝒮til).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro x ⟨hx0, hxs⟩
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG.grade_zero_le x.fst hx0)
      exact Algebra.mem_bot.mpr ⟨a, TrivialExt.ext ha hxs.symm⟩
    · intro a b hab
      exact hSG.injective_algebraMap (congrArg TrivialExt.fst hab)
    · rw [eq_top_iff]
      have hinl_mem : ∀ s : S,
          trivialExtInlAlgHom (A := A) (W := N') s ∈ Algebra.adjoin A (𝒮til 1 : Set Stil) := by
        intro s
        have hs_top : s ∈ Algebra.adjoin A (𝒮 1 : Set S) :=
          hSG.adjoin_grade_one ▸ Algebra.mem_top
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs_top
        · intro y hy; exact Algebra.subset_adjoin ⟨hy, (𝒩' 0).zero_mem⟩
        · intro a; exact Subalgebra.algebraMap_mem _ a
        · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact add_mem h₁ h₂
        · intro y₁ y₂ _ _ h₁ h₂; rw [map_mul]; exact mul_mem h₁ h₂
      have hsnd_mem : ∀ (k : ℕ) (z : 𝒩' k),
          (⟨0, z.1⟩ : Stil) ∈ Algebra.adjoin A (𝒮til 1 : Set Stil) := by
        intro k z
        have hz_span := hN_gen_r₀ k z.1.1 z.2
        have hmem_N'_span :
            ∀ u ∈ Submodule.span A { w : N | ∃ s ∈ 𝒮 k, ∃ y₀ ∈ 𝒩 (r₀ : ℤ), s • y₀ = w },
              ∃ hu : u ∈ N'_sub, (⟨0, ⟨u, hu⟩⟩ : Stil) ∈ Algebra.adjoin A (𝒮til 1 : Set Stil) := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨s, hs, y₀, hy₀, rfl⟩
            have hy₀' : y₀ ∈ 𝒩 ((r₀ : ℤ) + (0 : ℤ)) := (add_zero (r₀ : ℤ)).symm ▸ hy₀
            have hy₀_N' : y₀ ∈ N'_sub := hmem_N'_of_grade 0 hy₀'
            have hsw_N' : s • y₀ ∈ N'_sub := N'_sub.smul_mem s hy₀_N'
            refine ⟨hsw_N', ?_⟩
            have hprod : (⟨0, ⟨s • y₀, hsw_N'⟩⟩ : Stil) =
                trivialExtInlAlgHom (A := A) (W := N') s * ⟨0, ⟨y₀, hy₀_N'⟩⟩ :=
              TrivialExt.ext (mul_zero s).symm (Subtype.ext (by
                change s • y₀ = s • y₀ + (0 : S) • (0 : N)
                rw [zero_smul, add_zero]))
            rw [hprod]
            exact mul_mem (hinl_mem s)
              (Algebra.subset_adjoin ⟨(𝒮 1).zero_mem, hy₀'⟩)
          | zero => exact ⟨N'_sub.zero_mem, zero_mem _⟩
          | add u₁ u₂ _ _ ih₁ ih₂ =>
            obtain ⟨h₁, m₁⟩ := ih₁
            obtain ⟨h₂, m₂⟩ := ih₂
            refine ⟨N'_sub.add_mem h₁ h₂, ?_⟩
            have hadd : (⟨0, ⟨u₁ + u₂, N'_sub.add_mem h₁ h₂⟩⟩ : Stil) =
                ⟨0, ⟨u₁, h₁⟩⟩ + ⟨0, ⟨u₂, h₂⟩⟩ :=
              TrivialExt.ext (add_zero 0).symm rfl
            rw [hadd]
            exact add_mem m₁ m₂
          | smul a u' _ ih' =>
            obtain ⟨hu', mu'⟩ := ih'
            have hau' : a • u' ∈ N'_sub := by
              rw [← algebraMap_smul S a u']
              exact N'_sub.smul_mem (algebraMap A S a) hu'
            refine ⟨hau', ?_⟩
            have hsm : (⟨0, ⟨a • u', hau'⟩⟩ : Stil) = a • ⟨0, ⟨u', hu'⟩⟩ :=
              TrivialExt.ext (smul_zero a).symm rfl
            rw [hsm]
            exact Subalgebra.smul_mem _ mu' a
        obtain ⟨_, hm⟩ := hmem_N'_span z.1.1 hz_span
        exact hm
      rintro x _
      have hx_split : x = trivialExtInlAlgHom (A := A) (W := N') x.fst + ⟨0, x.snd⟩ :=
        TrivialExt.ext (add_zero x.fst).symm (zero_add x.snd).symm
      rw [hx_split]
      refine add_mem (hinl_mem x.fst) ?_
      have hx_snd : (⟨0, x.snd⟩ : Stil) =
          ∑ k ∈ (DirectSum.decompose 𝒩' x.snd).support,
            (⟨0, (DirectSum.decompose 𝒩' x.snd k : N')⟩ : Stil) := by
        refine TrivialExt.ext ?_ ?_
        · rw [trivialExt_fst_finset_sum]; simp
        · rw [trivialExt_snd_finset_sum]
          exact (DirectSum.sum_support_decompose 𝒩' x.snd).symm
      rw [hx_snd]
      exact sum_mem fun k _ ↦ hsnd_mem k (DirectSum.decompose 𝒩' x.snd k)
    · have := hSG.finite_grade_one
      have := hN.moduleFinite_grade (r₀ : ℤ)
      let eqv₁ : (𝒮 1 × 𝒩 (r₀ : ℤ)) ≃ₗ[A] 𝒮til 1 :=
        { toFun p := ⟨⟨p.1.1, ⟨p.2.1, hmem_N'_of_grade 0 (by simp)⟩⟩,
            ⟨p.1.2, by simp [𝒩']⟩⟩
          invFun z := (⟨z.1.fst, z.2.1⟩, ⟨z.1.snd.1, by simpa [𝒩'] using z.2.2⟩)
          left_inv _ := rfl
          right_inv _ := rfl
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      exact Module.Finite.equiv eqv₁
  -- Step 3: Homogeneous ideal `I ◁ Stil` generated in degree `1` and degree-`i` power structure
  let Gen₁ : Set Stil :=
    { x : Stil | (∃ r ∈ ℛ 1, x = ⟨φ r, 0⟩) ∨ (∃ m₀ ∈ M'_sub 0, x = ⟨0, m₀⟩) }
  let I : Ideal Stil := Ideal.span Gen₁
  have hGen₁_deg1 : Gen₁ ⊆ (𝒮til 1 : Set Stil) := by
    rintro x (⟨r, hr, rfl⟩ | ⟨m₀, ⟨m, hm, hm_eq⟩, rfl⟩)
    · exact ⟨hφ_gr 1 r hr, (𝒩' 0).zero_mem⟩
    · refine ⟨(𝒮 1).zero_mem, ?_⟩
      change m₀.1 ∈ 𝒩 ((r₀ : ℤ) + (0 : ℤ))
      rw [← hm_eq]
      exact (isGradedHom_iff ℳ 𝒩 ι).mp hι_gr (r₀ : ℤ) m hm
  let goodPow : ℕ → Submodule A Stil := fun i ↦
    match i with
    | 0 => 𝒮til 0
    | k + 1 =>
      { carrier := { x : Stil | x.fst ∈ (ℛ (k + 1)).map φ.toLinearMap ∧ x.snd ∈ M'_sub k }
        add_mem' := fun ⟨h₁, z₁⟩ ⟨h₂, z₂⟩ ↦
          ⟨Submodule.add_mem _ h₁ h₂, (M'_sub k).add_mem z₁ z₂⟩
        zero_mem' := ⟨Submodule.zero_mem _, (M'_sub k).zero_mem⟩
        smul_mem' := fun a {_} ⟨h₁, z₁⟩ ↦
          ⟨Submodule.smul_mem _ a h₁, (M'_sub k).smul_mem a z₁⟩ }
  have hgoodPow_le : ∀ i : ℕ, goodPow i ≤ 𝒮til i := by
    intro i
    cases i with
    | zero => exact le_rfl
    | succ k =>
      rintro x ⟨⟨r, hr, hrx⟩, ⟨m, hm, hmx⟩⟩
      refine ⟨?_, ?_⟩
      · rw [← hrx]; exact hφ_gr (k + 1) r hr
      · change x.snd.1 ∈ 𝒩 ((r₀ : ℤ) + (k : ℤ))
        rw [← hmx]
        exact (isGradedHom_iff ℳ 𝒩 ι).mp hι_gr _ m hm
  have hGen₁_mul_good : ∀ (i : ℕ) {g : Stil}, g ∈ Gen₁ → ∀ {u : Stil}, u ∈ goodPow i →
      g * u ∈ goodPow (i + 1) := by
    intro i g hg u hu
    cases i with
    | zero =>
      obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG.grade_zero_le u.fst hu.1)
      have hu_eq : u = algebraMap A Stil a := TrivialExt.ext ha.symm hu.2
      rw [hu_eq, ← Algebra.commutes, ← Algebra.smul_def]
      refine Submodule.smul_mem (goodPow 1) a ?_
      rcases hg with ⟨r, hr, rfl⟩ | ⟨m₀, hm₀, rfl⟩
      · exact ⟨⟨r, hr, rfl⟩, (M'_sub 0).zero_mem⟩
      · exact ⟨Submodule.zero_mem _, hm₀⟩
    | succ k =>
      rcases hu with ⟨⟨r, hr, hru⟩, ⟨m, hm, hmu⟩⟩
      rcases hg with ⟨r₁, hr₁, rfl⟩ | ⟨m₀, ⟨x₀, hx₀, hx₀_eq⟩, rfl⟩
      · refine ⟨⟨r₁ * r, (Nat.add_comm 1 (k + 1)) ▸ SetLike.GradedMul.mul_mem hr₁ hr, ?_⟩, ?_⟩
        · change φ (r₁ * r) = φ r₁ * u.fst
          rw [map_mul]
          exact congrArg (φ r₁ * ·) hru
        · refine ⟨r₁ • m, ?_, ?_⟩
          · have h1 : r₁ • m ∈ ℳ ((1 : ℤ) + ((r₀ : ℤ) + (k : ℤ))) :=
              (nat_vadd_int 1 _) ▸ hM.isGradedMod.graded_smul.smul_mem hr₁ hm
            have hdeg : (1 : ℤ) + ((r₀ : ℤ) + (k : ℤ)) = (r₀ : ℤ) + ((k + 1 : ℕ) : ℤ) := by omega
            rwa [hdeg] at h1
          · change ι (r₁ • m) = (φ r₁ • u.snd + u.fst • (0 : N')).1
            rw [smul_zero, add_zero]
            change ι (r₁ • m) = φ r₁ • u.snd.1
            rw [← hmu, map_smul]; rfl
      · refine ⟨⟨0, (ℛ (k + 2)).zero_mem, by
            change φ 0 = (0 : S) * u.fst; rw [map_zero, zero_mul]⟩, ?_⟩
        refine ⟨r • x₀, ?_, ?_⟩
        · have h1 : r • x₀ ∈ ℳ (((k + 1 : ℕ) : ℤ) + (r₀ : ℤ)) :=
            (nat_vadd_int (k + 1) _) ▸ hM.isGradedMod.graded_smul.smul_mem hr hx₀
          rwa [Int.add_comm ((k + 1 : ℕ) : ℤ) (r₀ : ℤ)] at h1
        · change ι (r • x₀) = ((0 : S) • u.snd + u.fst • m₀).1
          rw [zero_smul, zero_add, ← hru]
          change ι (r • x₀) = φ r • m₀.1
          rw [← hx₀_eq, map_smul]; rfl
  have hpow_decomp : ∀ (i : ℕ) {z : Stil}, z ∈ I ^ i →
      (∀ j < i, (DirectSum.decompose 𝒮til z j : Stil) = 0) ∧
        (DirectSum.decompose 𝒮til z i : Stil) ∈ goodPow i := by
    intro i
    induction i with
    | zero =>
      intro z _
      exact ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, SetLike.coe_mem _⟩
    | succ i ih =>
      intro z hz
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨hy_lt, hy_eq⟩ := ih hy
        change x ∈ Ideal.span Gen₁ at hx
        induction hx using Submodule.span_induction with
        | mem g hg =>
          have hgy_sum : g * y = ∑ d ∈ (DirectSum.decompose 𝒮til y).support,
              g * (DirectSum.decompose 𝒮til y d : Stil) := by
            conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮til y, Finset.mul_sum]
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · rw [hgy_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            rcases lt_or_ge d i with hd_lt | hd_ge
            · rw [hy_lt d hd_lt, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
                Submodule.coe_zero]
            · have hmem : g * (DirectSum.decompose 𝒮til y d : Stil) ∈ 𝒮til (1 + d) :=
                SetLike.GradedMul.mul_mem (hGen₁_deg1 hg) (SetLike.coe_mem _)
              exact DirectSum.decompose_of_mem_ne 𝒮til hmem (by omega)
          · rw [hgy_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            by_cases hi_supp : i ∈ (DirectSum.decompose 𝒮til y).support
            · rw [Finset.sum_eq_single i]
              · have hgood := hGen₁_mul_good i hg hy_eq
                have hmem : g * (DirectSum.decompose 𝒮til y i : Stil) ∈ 𝒮til (i + 1) :=
                  hgoodPow_le (i + 1) hgood
                rwa [DirectSum.decompose_of_mem_same 𝒮til hmem]
              · intro d _ hdi
                rcases lt_trichotomy d i with hd_lt | rfl | hd_gt
                · rw [hy_lt d hd_lt, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
                    Submodule.coe_zero]
                · exact (hdi rfl).elim
                · have hmem : g * (DirectSum.decompose 𝒮til y d : Stil) ∈ 𝒮til (1 + d) :=
                    SetLike.GradedMul.mul_mem (hGen₁_deg1 hg) (SetLike.coe_mem _)
                  exact DirectSum.decompose_of_mem_ne 𝒮til hmem (by omega)
              · intro hnot; exact absurd hi_supp hnot
            · have hzero : ∑ d ∈ (DirectSum.decompose 𝒮til y).support,
                  (DirectSum.decompose 𝒮til
                    (g * (DirectSum.decompose 𝒮til y d : Stil)) (i + 1) : Stil) = 0 := by
                refine Finset.sum_eq_zero fun d hd ↦ ?_
                have hdi : d ≠ i := fun h ↦ hi_supp (h ▸ hd)
                rcases lt_or_gt_of_ne hdi with hd_lt | hd_gt
                · rw [hy_lt d hd_lt, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
                    Submodule.coe_zero]
                · have hmem : g * (DirectSum.decompose 𝒮til y d : Stil) ∈ 𝒮til (1 + d) :=
                    SetLike.GradedMul.mul_mem (hGen₁_deg1 hg) (SetLike.coe_mem _)
                  exact DirectSum.decompose_of_mem_ne 𝒮til hmem (by omega)
              rw [hzero]
              exact (goodPow (i + 1)).zero_mem
        | zero =>
          simp [(goodPow (i + 1)).zero_mem]
        | add x₁ x₂ _ _ ih₁ ih₂ =>
          rw [add_mul]
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
              ih₁.1 j hj, ih₂.1 j hj, add_zero]
          · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
            exact (goodPow (i + 1)).add_mem ih₁.2 ih₂.2
        | smul s x' _ ih' =>
          rw [smul_eq_mul, mul_assoc]
          have hmul_sum : s * (x' * y) =
              ∑ d ∈ (DirectSum.decompose 𝒮til s).support,
                ∑ m ∈ (DirectSum.decompose 𝒮til (x' * y)).support,
                  (DirectSum.decompose 𝒮til s d : Stil) *
                    (DirectSum.decompose 𝒮til (x' * y) m : Stil) := by
            conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮til s,
              ← DirectSum.sum_support_decompose 𝒮til (x' * y), Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · rw [hmul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm_ge : i + 1 ≤ m := by
              by_contra hlt
              exact (DFinsupp.mem_support_toFun _ _).mp hm
                (Subtype.ext (ih'.1 m (not_le.mp hlt)))
            have hmem : (DirectSum.decompose 𝒮til s d : Stil) *
                (DirectSum.decompose 𝒮til (x' * y) m : Stil) ∈ 𝒮til (d + m) :=
              SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
            exact DirectSum.decompose_of_mem_ne 𝒮til hmem (by omega)
          · rw [hmul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine (goodPow (i + 1)).sum_mem fun d _ ↦ ?_
            rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
            refine (goodPow (i + 1)).sum_mem fun m hm ↦ ?_
            have hm_ge : i + 1 ≤ m := by
              by_contra hlt
              exact (DFinsupp.mem_support_toFun _ _).mp hm
                (Subtype.ext (ih'.1 m (not_le.mp hlt)))
            by_cases hdm : d + m = i + 1
            · have hd0 : d = 0 := by omega
              have hm_eq : m = i + 1 := by omega
              subst hd0; subst hm_eq
              have hs0 := (DirectSum.decompose 𝒮til s 0).2
              obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hSG.grade_zero_le _ hs0.1)
              have hs_alg : (DirectSum.decompose 𝒮til s 0 : Stil) = algebraMap A Stil a :=
                TrivialExt.ext ha.symm hs0.2
              rw [hs_alg, ← Algebra.smul_def]
              have hsm_mem :
                  a • (DirectSum.decompose 𝒮til (x' * y) (i + 1) : Stil) ∈ 𝒮til (i + 1) :=
                (𝒮til (i + 1)).smul_mem a (SetLike.coe_mem _)
              rw [DirectSum.decompose_of_mem_same 𝒮til hsm_mem]
              exact (goodPow (i + 1)).smul_mem a ih'.2
            · have hmem : (DirectSum.decompose 𝒮til s d : Stil) *
                  (DirectSum.decompose 𝒮til (x' * y) m : Stil) ∈ 𝒮til (d + m) :=
                SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
              rw [DirectSum.decompose_of_mem_ne 𝒮til hmem hdm]
              exact (goodPow (i + 1)).zero_mem
      · intro z₁ z₂ h₁ h₂
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
            h₁.1 j hj, h₂.1 j hj, add_zero]
        · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
          exact (goodPow (i + 1)).add_mem h₁.2 h₂.2
  have hφR_pow : ∀ (k : ℕ) {r : R}, r ∈ ℛ k → (⟨φ r, 0⟩ : Stil) ∈ I ^ k := by
    intro k
    induction k with
    | zero =>
      intro r _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      intro r hr
      rw [IsStandardGraded.grade_succ_eq_mul ℛ k] at hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro r₁ hr₁ r₂ hr₂
        have hmul : (⟨φ (r₁ * r₂), 0⟩ : Stil) = ⟨φ r₁, 0⟩ * ⟨φ r₂, 0⟩ :=
          TrivialExt.ext (map_mul φ r₁ r₂) (by simp)
        rw [hmul, pow_succ']
        exact Submodule.mul_mem_mul (Ideal.subset_span (Or.inl ⟨r₁, hr₁, rfl⟩)) (ih hr₂)
      · intro x y hx hy
        have hadd : (⟨φ (x + y), 0⟩ : Stil) = ⟨φ x, 0⟩ + ⟨φ y, 0⟩ :=
          TrivialExt.ext (map_add φ x y) (add_zero 0).symm
        rw [hadd]
        exact (I ^ (k + 1)).add_mem hx hy
  have hM'_le_pow : ∀ (k : ℕ) {w : N'}, w ∈ M'_sub k → (⟨0, w⟩ : Stil) ∈ I ^ (k + 1) := by
    intro k w ⟨m, hm, hmw⟩
    have hm_span := hM_gen_r₀ k m hm
    have hspan_mem :
        ∀ u ∈ Submodule.span A { z : M | ∃ r ∈ ℛ k, ∃ m₀ ∈ ℳ (r₀ : ℤ), r • m₀ = z },
          ∃ hu : ι u ∈ N'_sub, (⟨0, ⟨ι u, hu⟩⟩ : Stil) ∈ I ^ (k + 1) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨r, hr, m₀, hm₀, rfl⟩
        have hm₀' : m₀ ∈ ℳ ((r₀ : ℤ) + (0 : ℤ)) := (add_zero (r₀ : ℤ)).symm ▸ hm₀
        have hm₀_N' : ι m₀ ∈ N'_sub :=
          hmem_N'_of_grade 0 ((isGradedHom_iff ℳ 𝒩 ι).mp hι_gr _ m₀ hm₀')
        have hrm_N' : ι (r • m₀) ∈ N'_sub := by
          rw [map_smul]; exact N'_sub.smul_mem (φ r) hm₀_N'
        refine ⟨hrm_N', ?_⟩
        have hprod : (⟨0, ⟨ι (r • m₀), hrm_N'⟩⟩ : Stil) =
            (⟨φ r, 0⟩ : Stil) * ⟨0, ⟨ι m₀, hm₀_N'⟩⟩ :=
          TrivialExt.ext (mul_zero (φ r)).symm (Subtype.ext (by
            change ι (r • m₀) = φ r • ι m₀ + (0 : S) • (0 : N)
            rw [zero_smul, add_zero, map_smul]; rfl))
        rw [hprod, pow_succ]
        exact Submodule.mul_mem_mul (hφR_pow k hr)
          (Ideal.subset_span (Or.inr ⟨⟨ι m₀, hm₀_N'⟩, ⟨m₀, hm₀', rfl⟩, rfl⟩))
      | zero =>
        have hz0 : ι 0 ∈ N'_sub := by rw [map_zero]; exact N'_sub.zero_mem
        refine ⟨hz0, ?_⟩
        have h0 : (⟨0, ⟨ι 0, hz0⟩⟩ : Stil) = 0 := TrivialExt.ext rfl (Subtype.ext (map_zero ι))
        rw [h0]; exact (I ^ (k + 1)).zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨h₁, p₁⟩ := ih₁
        obtain ⟨h₂, p₂⟩ := ih₂
        have h12 : ι (u₁ + u₂) ∈ N'_sub := by rw [map_add]; exact N'_sub.add_mem h₁ h₂
        refine ⟨h12, ?_⟩
        have hadd : (⟨0, ⟨ι (u₁ + u₂), h12⟩⟩ : Stil) = ⟨0, ⟨ι u₁, h₁⟩⟩ + ⟨0, ⟨ι u₂, h₂⟩⟩ :=
          TrivialExt.ext (add_zero 0).symm (Subtype.ext (map_add ι u₁ u₂))
        rw [hadd]; exact (I ^ (k + 1)).add_mem p₁ p₂
      | smul a u' _ ih' =>
        obtain ⟨hu', pu'⟩ := ih'
        have hau' : ι (a • u') ∈ N'_sub := by
          rw [← algebraMap_smul R a u', map_smul]
          exact N'_sub.smul_mem _ hu'
        refine ⟨hau', ?_⟩
        have hsm : (⟨0, ⟨ι (a • u'), hau'⟩⟩ : Stil) = algebraMap A Stil a * ⟨0, ⟨ι u', hu'⟩⟩ :=
          TrivialExt.ext (mul_zero _).symm (Subtype.ext (by
            change ι (a • u') = algebraMap A S a • ι u' + (0 : S) • (0 : N)
            rw [zero_smul, add_zero, ← algebraMap_smul R a u', map_smul]
            change φ (algebraMap A R a) • ι u' = algebraMap A S a • ι u'
            rw [φ.commutes]))
        rw [hsm]; exact (I ^ (k + 1)).mul_mem_left _ pu'
    obtain ⟨hw_N', hp⟩ := hspan_mem m hm_span
    have hw_eq : (⟨ι m, hw_N'⟩ : N') = w := Subtype.ext hmw
    rwa [hw_eq] at hp
  refine ⟨r₀, N', inferInstance, inferInstance, inferInstance, inferInstance,
    𝒩', hSMul_𝒩', inferInstance, hSG_𝒮til, M'_sub, Gen₁, hGen₁_deg1,
    fun i _ hz ↦ (hpow_decomp i hz).1, ?_, hquot_equiv⟩
  intro k n
  refine ⟨fun hn ↦ ?_, fun hn ↦ hM'_le_pow k hn⟩
  have hn_deg : (⟨0, n.1⟩ : Stil) ∈ 𝒮til (k + 1) := ⟨(𝒮 (k + 1)).zero_mem, n.2⟩
  have hgood := (hpow_decomp (k + 1) hn).2
  rw [DirectSum.decompose_of_mem_same 𝒮til hn_deg] at hgood
  exact hgood.2

end AmaoTrivialExtStep

end Papers.arxiv_2401_02751
