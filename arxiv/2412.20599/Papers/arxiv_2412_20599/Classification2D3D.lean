module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20599.LowDimModels
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Two- and Three-Dimensional Complex Zinbiel Algebras

This module proves, unconditionally under standard Lean axioms, the complete isomorphism
classifications of two- and three-dimensional complex Zinbiel algebras:

- **Dimension 2** (sharp repair of Theorem 4.1): every two-dimensional complex Zinbiel algebra
  is isomorphic to either the abelian algebra `A2_0` or the non-abelian algebra `A2_1`, and
  these two classes are non-isomorphic. Every non-abelian two-dimensional complex Zinbiel
  algebra is isomorphic to `A2_1`.
- **Dimension 3** (Theorem 4.3): every three-dimensional complex Zinbiel algebra is isomorphic
  to one of `A3_1`, `A3_2`, `A3_3`, `A3_4`, `A3_5`, `A3_6 lam` (for some `lam ≠ 0`), or `A3_7`.
  Moreover, all seven classes are pairwise non-isomorphic, and `A3_6 lam₁ ≅ A3_6 lam₂` holds
  if and only if `lam₁ = lam₂`.
-/

public section

namespace Papers.arxiv_2412_20599

section Helpers

private theorem exists_sq_eq_complex (z : ℂ) : ∃ t : ℂ, t * t = z := by
  set r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_le : |z.re| ≤ r := by
    have h1 : |z.re| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs, hr_sq]
      linarith [sq_nonneg z.im]
    nlinarith [abs_nonneg z.re]
  have hp : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.1 hre_le).1]
  have hm : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.1 hre_le).2]
  set u : ℝ := Real.sqrt ((r + z.re) / 2)
  set v : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hp
  have hv : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hm
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by
    calc
      (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu, hv]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith [hr_sq]
  have huv_nonneg : 0 ≤ 2 * u * v := by positivity
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    have huv : 2 * u * v = z.im := by nlinarith
    apply Complex.ext
    · simp only [Complex.mul_re]
      nlinarith
    · simp only [Complex.mul_im]
      nlinarith
  · refine ⟨⟨u, -v⟩, ?_⟩
    have huv : 2 * u * v = -z.im := by nlinarith
    apply Complex.ext
    · simp only [Complex.mul_re]
      nlinarith
    · simp only [Complex.mul_im]
      nlinarith

private theorem exists_not_mem_span_singleton {A : Type*} [AddCommGroup A] [Module ℂ A]
    (hdim : 1 < Module.finrank ℂ A) (v : A) :
    ∃ w : A, w ∉ Submodule.span ℂ ({v} : Set A) := by
  by_contra h
  push Not at h
  have htop : Submodule.span ℂ ({v} : Set A) = ⊤ := eq_top_iff.2 fun x _ ↦ h x
  have hle : Module.finrank ℂ (Submodule.span ℂ ({v} : Set A)) ≤ 1 := finrank_span_le_card _
  rw [htop, finrank_top] at hle
  omega

private theorem exists_not_mem_span_pair {A : Type*} [AddCommGroup A] [Module ℂ A]
    (hdim : 2 < Module.finrank ℂ A) (v₁ v₂ : A) :
    ∃ w : A, w ∉ Submodule.span ℂ ({v₁, v₂} : Set A) := by
  classical
  by_contra h
  push Not at h
  have htop : Submodule.span ℂ ({v₁, v₂} : Set A) = ⊤ := eq_top_iff.2 fun x _ ↦ h x
  have hle : Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂} : Set A)) ≤ 2 := by
    have h1 := finrank_span_le_card (R := ℂ) ({v₁, v₂} : Set A)
    have h2 : ({v₁, v₂} : Set A).toFinset.card ≤ 2 := by
      have : ({v₁, v₂} : Set A).toFinset = {v₁, v₂} := by ext x; simp
      rw [this]
      exact Finset.card_le_two
    exact h1.trans (by simpa [Set.toFinset_card] using h2)
  rw [htop, finrank_top] at hle
  omega

private noncomputable def scaleFin2 (c : ℂ) (hc : c ≠ 0) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 0, c * v 1]
  invFun v := ![v 0, c⁻¹ * v 1]
  map_add' x y := by ext i; fin_cases i <;> dsimp; ring
  map_smul' r x := by ext i; fin_cases i <;> dsimp; ring
  left_inv x := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hc]
  right_inv x := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hc]

private noncomputable def scaleFin3Last (c : ℂ) (hc : c ≠ 0) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 0, v 1, c * v 2]
  invFun v := ![v 0, v 1, c⁻¹ * v 2]
  map_add' x y := by ext i; fin_cases i <;> dsimp; ring
  map_smul' r x := by ext i; fin_cases i <;> dsimp; ring
  left_inv x := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hc]
  right_inv x := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hc]

private noncomputable def linearEquivMatrix3 (a b d f c : ℂ) (hdet : a * f - b * d ≠ 0)
    (hc : c ≠ 0) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![a * x 0 + b * x 1, d * x 0 + f * x 1, c * x 2]
  invFun y :=
    ![(f * y 0 - b * y 1) / (a * f - b * d),
      (-d * y 0 + a * y 1) / (a * f - b * d),
      c⁻¹ * y 2]
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · dsimp
      rw [show f * (a * x 0 + b * x 1) - b * (d * x 0 + f * x 1) = (a * f - b * d) * x 0 by ring]
      exact mul_div_cancel_left₀ (x 0) hdet
    · dsimp
      rw [show -d * (a * x 0 + b * x 1) + a * (d * x 0 + f * x 1) = (a * f - b * d) * x 1 by ring]
      exact mul_div_cancel_left₀ (x 1) hdet
    · dsimp; simp [inv_mul_cancel_left₀ hc]
  right_inv y := by
    ext i
    fin_cases i
    · dsimp
      have h : a * ((f * y 0 - b * y 1) / (a * f - b * d)) +
          b * ((-d * y 0 + a * y 1) / (a * f - b * d)) =
          ((a * f - b * d) * y 0) / (a * f - b * d) := by ring
      rw [h]
      exact mul_div_cancel_left₀ (y 0) hdet
    · dsimp
      have h : d * ((f * y 0 - b * y 1) / (a * f - b * d)) +
          f * ((-d * y 0 + a * y 1) / (a * f - b * d)) =
          ((a * f - b * d) * y 1) / (a * f - b * d) := by ring
      rw [h]
      exact mul_div_cancel_left₀ (y 1) hdet
    · dsimp; simp [mul_inv_cancel_left₀ hc]

private def mkBilin3 (p q r s : ℂ) : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, p * x 0 * y 0 + q * x 0 * y 1 + r * x 1 * y 0 + s * x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

private theorem mkBilin3_prec (p q r s : ℂ) (x y : Fin 3 → ℂ) :
    (mkBilin3 p q r s).prec x y =
      ![0, 0, p * x 0 * y 0 + q * x 0 * y 1 + r * x 1 * y 0 + s * x 1 * y 1] := by
  simp [mkBilin3]

private noncomputable def equiv_A3_5_A3_6_zero : ZinbielEquiv A3_5 (A3_6 0) where
  toLinearEquiv := linearEquivMatrix3 0 1 1 (-1) 1 (by norm_num) one_ne_zero
  map_prec' x y := by
    ext i
    fin_cases i <;> simp [linearEquivMatrix3]; ring

private def quotientZinbiel {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Z : ZinbielAlgebra ℂ A) (I : Submodule ℂ A) (hI : I ≤ twoSidedAnnihilator Z) :
    ZinbielAlgebra ℂ (A ⧸ I) :=
  let prec1 : A →ₗ[ℂ] (A ⧸ I →ₗ[ℂ] A ⧸ I) :=
    { toFun := fun x ↦
        I.liftQ (I.mkQ.comp (Z.prec x)) fun y hy ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply,
            (mem_twoSidedAnnihilator.1 (hI hy)).2 x, map_zero]
      map_add' := fun x₁ x₂ ↦ by
        apply LinearMap.ext
        intro q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change I.mkQ (Z.prec (x₁ + x₂) y) = I.mkQ (Z.prec x₁ y) + I.mkQ (Z.prec x₂ y)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c x ↦ by
        apply LinearMap.ext
        intro q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change I.mkQ (Z.prec (c • x) y) = c • I.mkQ (Z.prec x y)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
  let precQ : (A ⧸ I) →ₗ[ℂ] (A ⧸ I) →ₗ[ℂ] (A ⧸ I) :=
    I.liftQ prec1 fun x hx ↦ by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I q
      change I.mkQ (Z.prec x y) = 0
      rw [(mem_twoSidedAnnihilator.1 (hI hx)).1 y, map_zero]
  ZinbielAlgebra.ofIsZinbielOp precQ fun q₁ q₂ q₃ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I q₂
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I q₃
    change I.mkQ (Z.prec (Z.prec x y) z) = I.mkQ (Z.prec x (Z.prec y z + Z.prec z y))
    rw [Z.prec_prec x y z]

private theorem quotientZinbiel_prec {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Z : ZinbielAlgebra ℂ A) (I : Submodule ℂ A) (hI : I ≤ twoSidedAnnihilator Z) (x y : A) :
    (quotientZinbiel Z I hI).prec (I.mkQ x) (I.mkQ y) = I.mkQ (Z.prec x y) := rfl

private theorem map_derivedSubspace_mkQ {A : Type*} [AddCommGroup A] [Module ℂ A]
    (Z : ZinbielAlgebra ℂ A) (I : Submodule ℂ A) (hI : I ≤ twoSidedAnnihilator Z) :
    (derivedSubspace Z).map I.mkQ = derivedSubspace (quotientZinbiel Z I hI) := by
  rw [derivedSubspace_def, derivedSubspace_def, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨I.mkQ x, I.mkQ y, quotientZinbiel_prec Z I hI x y⟩
  · rintro ⟨u, v, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I v
    exact ⟨Z.prec x y, ⟨x, y, rfl⟩, (quotientZinbiel_prec Z I hI x y).symm⟩

private theorem finrank_derivedSubspace_le_quotient_add {A : Type*} [AddCommGroup A]
    [Module ℂ A] [FiniteDimensional ℂ A] (Z : ZinbielAlgebra ℂ A) (I : Submodule ℂ A)
    (hI : I ≤ twoSidedAnnihilator Z) :
    Module.finrank ℂ (derivedSubspace Z) ≤
      Module.finrank ℂ (derivedSubspace (quotientZinbiel Z I hI)) + Module.finrank ℂ I := by
  let f : derivedSubspace Z →ₗ[ℂ] A ⧸ I := I.mkQ.domRestrict (derivedSubspace Z)
  have hrr := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = derivedSubspace (quotientZinbiel Z I hI) := by
    rw [← map_derivedSubspace_mkQ Z I hI]
    ext w
    simp [f, Submodule.mem_map]
  have hker_le : Module.finrank ℂ (LinearMap.ker f) ≤ Module.finrank ℂ I := by
    let g : LinearMap.ker f →ₗ[ℂ] I :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx : I.mkQ x.1.1 = 0 := x.2
          exact (Submodule.Quotient.mk_eq_zero I).1 hx⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congr_arg (fun z : I ↦ (z : A)) hxy
    exact LinearMap.finrank_le_finrank_of_injective hginj
  rw [hrange] at hrr
  omega

end Helpers

section Dim2Classification

/-- Every two-dimensional complex Zinbiel algebra is isomorphic to either the abelian algebra
$A_2^0$ or the non-abelian algebra $A_2^1$. -/
theorem classification_dim2 {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 2) :
    Nonempty (ZinbielEquiv Z A2_0) ∨ Nonempty (ZinbielEquiv Z A2_1) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨e₂, he₂_mem, he₂_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (twoSidedAnnihilator_ne_bot Z)
  have he₂_r := (mem_twoSidedAnnihilator.1 he₂_mem).1
  have he₂_l := (mem_twoSidedAnnihilator.1 he₂_mem).2
  obtain ⟨e₁, he₁_not⟩ := exists_not_mem_span_singleton (by omega) e₂
  have hli : LinearIndependent ℂ ![e₁, e₂] := by
    rw [linearIndependent_fin2]
    refine ⟨he₂_ne, fun a ha ↦ he₁_not ?_⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨a, by simpa using ha⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![e₁, e₂]) := by
    have htop : Submodule.span ℂ (Set.range ![e₁, e₂]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    rw [htop]
  let b : Module.Basis (Fin 2) ℂ A := Module.Basis.mk hli hspan
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hdecomp : ∀ x : A, x = b.repr x 0 • e₁ + b.repr x 1 • e₂ := by
    intro x
    have h := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, hb0, hb1] at h
    exact h
  let α : ℂ := b.repr (Z.prec e₁ e₁) 0
  let β : ℂ := b.repr (Z.prec e₁ e₁) 1
  have he11 : Z.prec e₁ e₁ = α • e₁ + β • e₂ := hdecomp (Z.prec e₁ e₁)
  have hzz := Z.prec_prec e₁ e₁ e₁
  have hlhs : Z.prec (Z.prec e₁ e₁) e₁ = (α * α) • e₁ + (α * β) • e₂ := by
    rw [he11, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, he₂_r, smul_zero, add_zero, he11, smul_add, smul_smul, smul_smul]
  have hrhs : Z.prec e₁ (Z.prec e₁ e₁ + Z.prec e₁ e₁) =
      (2 * α * α) • e₁ + (2 * α * β) • e₂ := by
    rw [he11, map_add, map_add, map_smul, map_smul, he₂_l, smul_zero, add_zero, he11]
    simp only [smul_add, smul_smul]
    module
  rw [hlhs, hrhs] at hzz
  have hα_sq : α * α = 2 * α * α := by
    have h0 := congr_arg (fun v ↦ b.repr v 0) hzz
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ← hb0, ← hb1, b.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0).symm, mul_one, mul_zero,
      add_zero] at h0
    exact h0
  have hα : α = 0 := by
    have : α * α = 0 := by linear_combination -hα_sq
    exact mul_self_eq_zero.1 this
  have he11' : Z.prec e₁ e₁ = β • e₂ := by
    rw [he11, hα, zero_smul, zero_add]
  have hprec : ∀ x y : A, Z.prec x y = (b.repr x 0 * b.repr y 0 * β) • e₂ := by
    intro x y
    conv_lhs => rw [hdecomp x, hdecomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      he₂_r, he₂_l, smul_zero, add_zero, he11', smul_smul]
    congr 1
    ring
  by_cases hβ : β = 0
  · left
    refine ⟨⟨b.equivFun, fun x y ↦ ?_⟩⟩
    ext i
    change b.equivFun (Z.prec x y) i = A2_0.prec (b.equivFun x) (b.equivFun y) i
    rw [A2_0_prec, hprec x y, hβ, mul_zero, zero_smul, map_zero]
  · right
    let φ : A ≃ₗ[ℂ] (Fin 2 → ℂ) := b.equivFun.trans (scaleFin2 β⁻¹ (inv_ne_zero hβ))
    refine ⟨⟨φ, fun x y ↦ ?_⟩⟩
    ext i
    change (scaleFin2 β⁻¹ (inv_ne_zero hβ)) (b.equivFun (Z.prec x y)) i =
      (A2_1.prec (φ x) (φ y)) i
    rw [hprec x y, map_smul, ← hb1]
    fin_cases i
    · simp [φ, scaleFin2]
    · simp [φ, scaleFin2]
      field_simp [hβ]

/-- Every non-abelian two-dimensional complex Zinbiel algebra is isomorphic to $A_2^1$. -/
theorem classification_dim2_nonabelian {A : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 2)
    (hne : Z.prec ≠ 0) :
    Nonempty (ZinbielEquiv Z A2_1) := by
  rcases classification_dim2 Z hdim with h0 | h1
  · exfalso
    obtain ⟨e⟩ := h0
    apply hne
    exact e.prec_eq_zero_iff.2 A2_0_prec_eq_zero
  · exact h1

/-- The two-dimensional complex Zinbiel algebras $A_2^0$ and $A_2^1$ are not isomorphic. -/
theorem not_nonempty_zinbielEquiv_A2_0_A2_1 : IsEmpty (ZinbielEquiv A2_0 A2_1) := by
  refine ⟨fun e ↦ ?_⟩
  have hzero : A2_1.prec = 0 := (e.prec_eq_zero_iff).1 A2_0_prec_eq_zero
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hzero ![1, 0]) ![1, 0]) 1
  simp at h1

private theorem finrank_derivedSubspace_le_one_of_finrank_eq_two {A : Type*} [AddCommGroup A]
    [Module ℂ A] [FiniteDimensional ℂ A] (Z : ZinbielAlgebra ℂ A)
    (hdim : Module.finrank ℂ A = 2) :
    Module.finrank ℂ (derivedSubspace Z) ≤ 1 := by
  rcases classification_dim2 Z hdim with h0 | h1
  · obtain ⟨e⟩ := h0
    rw [e.finrank_derivedSubspace_eq]
    have hbot : derivedSubspace A2_0 = ⊥ := by
      rw [eq_bot_iff, derivedSubspace_def]
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, y, rfl⟩
      simp
    rw [hbot, finrank_bot]
    omega
  · obtain ⟨e⟩ := h1
    rw [e.finrank_derivedSubspace_eq]
    have hle : derivedSubspace A2_1 ≤ Submodule.span ℂ ({![(0 : ℂ), 1]} : Set (Fin 2 → ℂ)) := by
      rw [derivedSubspace_def]
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨x 0 * y 0, ?_⟩
      ext i
      fin_cases i <;> simp
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℂ (Submodule.span ℂ ({![(0 : ℂ), 1]} : Set (Fin 2 → ℂ))) ≤ 1 :=
      finrank_span_le_card _
    omega

end Dim2Classification

section Dim3Exhaustiveness

private theorem classify_mkBilin3_symm (p q s : ℂ) (hne : p ≠ 0 ∨ q ≠ 0 ∨ s ≠ 0) :
    Nonempty (ZinbielEquiv (mkBilin3 p q q s) A3_2) ∨
      Nonempty (ZinbielEquiv (mkBilin3 p q q s) A3_3) := by
  by_cases hdet : p * s - q ^ 2 = 0
  · left
    by_cases hp : p = 0
    · have hq : q = 0 := by
        have : q * q = 0 := by linear_combination -hdet + s * hp
        exact mul_self_eq_zero.1 this
      have hs : s ≠ 0 := by
        rcases hne with h | h | h
        · exact absurd hp h
        · exact absurd hq h
        · exact h
      refine ⟨⟨linearEquivMatrix3 0 1 1 0 s⁻¹ (by norm_num) (inv_ne_zero hs), fun x y ↦ ?_⟩⟩
      ext i
      fin_cases i
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp only [linearEquivMatrix3, mkBilin3_prec, A3_2_prec, hp, hq]
        dsimp
        field_simp [hs]
        ring
    · refine ⟨⟨linearEquivMatrix3 p q 0 1 p (by simpa using hp) hp, fun x y ↦ ?_⟩⟩
      ext i
      fin_cases i
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp only [linearEquivMatrix3, mkBilin3_prec, A3_2_prec]
        dsimp
        linear_combination (x 1 * y 1) * hdet
  · right
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        intro hq0
        apply hdet
        rw [hp, hq0]
        ring
      by_cases hs : s = 0
      · have h2q : (2 : ℂ) / q ≠ 0 := div_ne_zero two_ne_zero hq
        have hdetM : (1 : ℂ) * (-Complex.I) - 1 * Complex.I ≠ 0 := by
          have : (1 : ℂ) * (-Complex.I) - 1 * Complex.I = -(2 * Complex.I) := by ring
          rw [this]
          exact neg_ne_zero.2 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        refine ⟨⟨linearEquivMatrix3 1 1 Complex.I (-Complex.I) (2 / q) hdetM h2q,
          fun x y ↦ ?_⟩⟩
        ext i
        fin_cases i
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp only [linearEquivMatrix3, mkBilin3_prec, A3_3_prec, hp, hs]
          dsimp
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          field_simp [hq]
          linear_combination -(x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + x 1 * y 1) * q * hI
      · have hdetM : q * 0 - s * (Complex.I * q) ≠ 0 := by
          have : q * 0 - s * (Complex.I * q) = -(s * Complex.I * q) := by ring
          rw [this]
          exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs Complex.I_ne_zero) hq)
        refine ⟨⟨linearEquivMatrix3 q s (Complex.I * q) 0 s hdetM hs, fun x y ↦ ?_⟩⟩
        ext i
        fin_cases i
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp only [linearEquivMatrix3, mkBilin3_prec, A3_3_prec, hp]
          dsimp
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -(q ^ 2 * x 0 * y 0) * hI
    · obtain ⟨t, ht⟩ := exists_sq_eq_complex (p * s - q ^ 2)
      have ht_ne : t ≠ 0 := by
        intro ht0
        apply hdet
        rw [← ht, ht0, mul_zero]
      have hdetM : p * t - q * 0 ≠ 0 := by
        simpa using mul_ne_zero hp ht_ne
      refine ⟨⟨linearEquivMatrix3 p q 0 t p hdetM hp, fun x y ↦ ?_⟩⟩
      ext i
      fin_cases i
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp only [linearEquivMatrix3, mkBilin3_prec, A3_3_prec]
        dsimp
        linear_combination -(x 1 * y 1) * ht

private theorem classify_mkBilin3_nonsymm_of_p_ne_zero (p q r s : ℂ) (hp : p ≠ 0) (hqr : q ≠ r) :
    Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_5) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv (mkBilin3 p q r s) (A3_6 lam))) := by
  have hδ : q - r ≠ 0 := sub_ne_zero.2 hqr
  let lam : ℂ := (p * s - q * r) / (q - r) ^ 2
  have hdetM : p * (q - r) - r * 0 ≠ 0 := by simpa using mul_ne_zero hp hδ
  have heq : ZinbielEquiv (mkBilin3 p q r s) (A3_6 lam) :=
    { toLinearEquiv := linearEquivMatrix3 p r 0 (q - r) p hdetM hp
      map_prec' := fun x y ↦ by
        ext i
        fin_cases i
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp [linearEquivMatrix3, mkBilin3_prec]
        · simp only [linearEquivMatrix3, mkBilin3_prec, A3_6_prec, lam]
          dsimp
          field_simp [hδ]
          ring }
  by_cases hlam : lam = 0
  · left
    rw [hlam] at heq
    exact ⟨heq.trans equiv_A3_5_A3_6_zero.symm⟩
  · right
    exact ⟨lam, hlam, ⟨heq⟩⟩

private theorem classify_mkBilin3 (p q r s : ℂ) (hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) :
    Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_2) ∨
      Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_3) ∨
      Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_4) ∨
      Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_5) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv (mkBilin3 p q r s) (A3_6 lam))) := by
  by_cases hqr : q = r
  · subst hqr
    have hne' : p ≠ 0 ∨ q ≠ 0 ∨ s ≠ 0 := by tauto
    rcases classify_mkBilin3_symm p q s hne' with h2 | h3
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  · by_cases hskew : p = 0 ∧ s = 0 ∧ q + r = 0
    · rcases hskew with ⟨hp0, hs0, hqr0⟩
      have hq : q ≠ 0 := by
        intro hq0
        apply hqr
        linear_combination 2 * hq0 - hqr0
      have hc : (1 : ℂ) / (2 * q) ≠ 0 :=
        div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hq)
      refine Or.inr (Or.inr (Or.inl ⟨⟨linearEquivMatrix3 1 0 0 1 (1 / (2 * q))
        (by norm_num) hc, fun x y ↦ ?_⟩⟩))
      ext i
      fin_cases i
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp [linearEquivMatrix3, mkBilin3_prec]
      · simp only [linearEquivMatrix3, mkBilin3_prec, A3_4_prec, hp0, hs0]
        dsimp
        have hr : r = -q := by linear_combination hqr0
        rw [hr]
        field_simp [hq]
        ring
    · have hcase :
        Nonempty (ZinbielEquiv (mkBilin3 p q r s) A3_5) ∨
          (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv (mkBilin3 p q r s) (A3_6 lam))) := by
        by_cases hp : p ≠ 0
        · exact classify_mkBilin3_nonsymm_of_p_ne_zero p q r s hp hqr
        · push Not at hp
          by_cases hs : s ≠ 0
          · have hswap : ZinbielEquiv (mkBilin3 p q r s) (mkBilin3 s r q p) :=
              { toLinearEquiv := linearEquivMatrix3 0 1 1 0 1 (by norm_num) one_ne_zero
                map_prec' := fun x y ↦ by
                  ext i
                  fin_cases i <;> simp [linearEquivMatrix3, mkBilin3_prec]; ring }
            rcases classify_mkBilin3_nonsymm_of_p_ne_zero s r q p hs (Ne.symm hqr) with
              h5 | ⟨lam, hlam, h6⟩
            · obtain ⟨e⟩ := h5
              exact Or.inl ⟨hswap.trans e⟩
            · obtain ⟨e⟩ := h6
              exact Or.inr ⟨lam, hlam, ⟨hswap.trans e⟩⟩
          · push Not at hs
            have hqpr : q + r ≠ 0 := fun h0 ↦ hskew ⟨hp, hs, h0⟩
            have hshear : ZinbielEquiv (mkBilin3 p q r s) (mkBilin3 (q + r) q r 0) :=
              { toLinearEquiv := linearEquivMatrix3 1 0 (-1) 1 1 (by norm_num) one_ne_zero
                map_prec' := fun x y ↦ by
                  ext i
                  fin_cases i <;> simp [linearEquivMatrix3, mkBilin3_prec, hp, hs]; ring }
            rcases classify_mkBilin3_nonsymm_of_p_ne_zero (q + r) q r 0 hqpr hqr with
              h5 | ⟨lam, hlam, h6⟩
            · obtain ⟨e⟩ := h5
              exact Or.inl ⟨hshear.trans e⟩
            · obtain ⟨e⟩ := h6
              exact Or.inr ⟨lam, hlam, ⟨hshear.trans e⟩⟩
      rcases hcase with h5 | h6
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))

private theorem classification_dim3_of_derived_eq_one {A : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 3)
    (hd : Module.finrank ℂ (derivedSubspace Z) = 1) :
    Nonempty (ZinbielEquiv Z A3_2) ∨ Nonempty (ZinbielEquiv Z A3_3) ∨
      Nonempty (ZinbielEquiv Z A3_4) ∨ Nonempty (ZinbielEquiv Z A3_5) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv Z (A3_6 lam))) := by
  have hd_ne : derivedSubspace Z ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hd
    omega
  obtain ⟨e₃, he₃_mem, he₃_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd_ne
  have hspan_d : Submodule.span ℂ ({e₃} : Set A) = derivedSubspace Z := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 he₃_mem)
    · rw [finrank_span_singleton he₃_ne, hd]
  have hmem_span : ∀ u v : A, ∃ c : ℂ, Z.prec u v = c • e₃ := by
    intro u v
    have h : Z.prec u v ∈ Submodule.span ℂ ({e₃} : Set A) := by
      rw [hspan_d]
      exact prec_mem_derivedSubspace Z u v
    rcases Submodule.mem_span_singleton.1 h with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  have he₃_self : Z.prec e₃ e₃ = 0 := by
    obtain ⟨r, hr⟩ := hmem_span e₃ e₃
    have hzz := Z.prec_prec e₃ e₃ e₃
    rw [hr, map_smul, LinearMap.smul_apply, map_add, map_smul, hr, smul_smul] at hzz
    have h2 : (r * r) • e₃ = (r * r + r * r) • e₃ := by
      simpa [add_smul] using hzz
    have hreq : r * r = r * r + r * r := smul_left_injective ℂ he₃_ne h2
    have hr0 : r = 0 := mul_self_eq_zero.1 (by linear_combination -hreq)
    rw [hr, hr0, zero_smul]
  have he₃_r : ∀ x : A, Z.prec e₃ x = 0 := by
    intro x
    obtain ⟨c, hc⟩ := hmem_span e₃ x
    obtain ⟨f, hf⟩ := hmem_span x x
    have hzz := Z.prec_prec e₃ x x
    rw [hc, hf, map_smul, LinearMap.smul_apply, hc, smul_smul, map_add, map_smul, he₃_self,
      smul_zero, add_zero] at hzz
    have hc0 : c = 0 := mul_self_eq_zero.1 (smul_left_injective ℂ he₃_ne (by simpa using hzz))
    rw [hc, hc0, zero_smul]
  have he₃_l : ∀ x : A, Z.prec x e₃ = 0 := by
    intro x
    obtain ⟨d, hd'⟩ := hmem_span x e₃
    obtain ⟨f, hf⟩ := hmem_span x x
    have hzz := Z.prec_prec x x e₃
    rw [hf, hd', he₃_r x, add_zero, map_smul, LinearMap.smul_apply, he₃_self, smul_zero,
      map_smul, hd', smul_smul] at hzz
    have hd0 : d = 0 :=
      mul_self_eq_zero.1 (smul_left_injective ℂ he₃_ne (by simpa using hzz.symm))
    rw [hd', hd0, zero_smul]
  obtain ⟨e₁, he₁_not⟩ := exists_not_mem_span_singleton (by omega) e₃
  obtain ⟨e₂, he₂_not⟩ := exists_not_mem_span_pair (by omega) e₁ e₃
  have hli : LinearIndependent ℂ ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • e₁ + g 1 • e₂ + g 2 • e₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply he₂_not
      rw [Submodule.mem_span_pair]
      refine ⟨-(g 1)⁻¹ * g 0, -(g 1)⁻¹ * g 2, ?_⟩
      have hsub : g 1 • e₂ = (-g 0) • e₁ + (-g 2) • e₃ := by
        calc
          g 1 • e₂ = (g 0 • e₁ + g 1 • e₂ + g 2 • e₃) - g 0 • e₁ - g 2 • e₃ := by abel
          _ = 0 - g 0 • e₁ - g 2 • e₃ := by rw [hg']
          _ = (-g 0) • e₁ + (-g 2) • e₃ := by module
      have hmul := congr_arg (fun t ↦ (g 1)⁻¹ • t) hsub
      simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_add] at hmul
      simpa [mul_neg, neg_mul] using hmul.symm
    have hg0 : g 0 = 0 := by
      by_contra h0
      apply he₁_not
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 0)⁻¹ * g 2, ?_⟩
      rw [hg1, zero_smul, add_zero] at hg'
      have hsub : g 0 • e₁ = (-g 2) • e₃ := by
        rw [neg_smul]
        have := congr_arg (fun t ↦ t - g 2 • e₃) hg'
        simpa using this
      have hmul := congr_arg (fun t ↦ (g 0)⁻¹ • t) hsub
      simp only [smul_smul, inv_mul_cancel₀ h0, one_smul] at hmul
      simpa [mul_neg, neg_mul] using hmul.symm
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hg'
      exact (smul_eq_zero.1 hg').resolve_right he₃_ne
    intro i
    fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![e₁, e₂, e₃]) := by
    have htop : Submodule.span ℂ (Set.range ![e₁, e₂, e₃]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    rw [htop]
  let b : Module.Basis (Fin 3) ℂ A := Module.Basis.mk hli hspan
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb2 : b 2 = e₃ := by simp [b]
  have hdecomp : ∀ x : A, x = b.repr x 0 • e₁ + b.repr x 1 • e₂ + b.repr x 2 • e₃ := by
    intro x
    have h := (b.sum_repr x).symm
    rw [Fin.sum_univ_three, hb0, hb1, hb2] at h
    exact h
  obtain ⟨p, hp⟩ := hmem_span e₁ e₁
  obtain ⟨q, hq⟩ := hmem_span e₁ e₂
  obtain ⟨r, hr⟩ := hmem_span e₂ e₁
  obtain ⟨s, hs⟩ := hmem_span e₂ e₂
  have hprec : ∀ x y : A,
      Z.prec x y =
        (p * b.repr x 0 * b.repr y 0 + q * b.repr x 0 * b.repr y 1 +
          r * b.repr x 1 * b.repr y 0 + s * b.repr x 1 * b.repr y 1) • e₃ := by
    intro x y
    conv_lhs => rw [hdecomp x, hdecomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      he₃_r, he₃_l, smul_zero, add_zero, hp, hq, hr, hs]
    module
  have heq : ZinbielEquiv Z (mkBilin3 p q r s) :=
    { toLinearEquiv := b.equivFun
      map_prec' := fun x y ↦ by
        ext i
        change b.equivFun (Z.prec x y) i =
          (mkBilin3 p q r s).prec (b.equivFun x) (b.equivFun y) i
        rw [hprec x y, map_smul, ← hb2]
        fin_cases i <;> simp [mkBilin3_prec] }
  have hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hp0, hq0, hr0, hs0⟩
    have hbot : derivedSubspace Z = ⊥ := by
      rw [eq_bot_iff, derivedSubspace_def]
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, y, rfl⟩
      rw [hprec x y, hp0, hq0, hr0, hs0]
      simp
    exact hd_ne hbot
  rcases classify_mkBilin3 p q r s hne with
    h2 | h3 | h4 | h5 | ⟨lam, hlam, h6⟩
  · obtain ⟨e⟩ := h2
    exact Or.inl ⟨heq.trans e⟩
  · obtain ⟨e⟩ := h3
    exact Or.inr (Or.inl ⟨heq.trans e⟩)
  · obtain ⟨e⟩ := h4
    exact Or.inr (Or.inr (Or.inl ⟨heq.trans e⟩))
  · obtain ⟨e⟩ := h5
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heq.trans e⟩)))
  · obtain ⟨e⟩ := h6
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lam, hlam, ⟨heq.trans e⟩⟩)))

private theorem classification_dim3_of_derived_eq_two {A : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 3)
    (hd : Module.finrank ℂ (derivedSubspace Z) = 2) :
    Nonempty (ZinbielEquiv Z A3_7) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨e₃, he₃_mem, he₃_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (twoSidedAnnihilator_ne_bot Z)
  have he₃_r := (mem_twoSidedAnnihilator.1 he₃_mem).1
  have he₃_l := (mem_twoSidedAnnihilator.1 he₃_mem).2
  let I : Submodule ℂ A := Submodule.span ℂ ({e₃} : Set A)
  have hI : I ≤ twoSidedAnnihilator Z :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 he₃_mem)
  have hI_dim : Module.finrank ℂ I = 1 := finrank_span_singleton he₃_ne
  let ZQ := quotientZinbiel Z I hI
  have hQ_dim : Module.finrank ℂ (A ⧸ I) = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank I
    omega
  have hZQ_ne : ZQ.prec ≠ 0 := by
    intro hzero
    have hbot : derivedSubspace ZQ = ⊥ := by
      rw [eq_bot_iff, derivedSubspace_def]
      refine Submodule.span_le.2 ?_
      rintro w ⟨u, v, rfl⟩
      simp [hzero]
    have hle := finrank_derivedSubspace_le_quotient_add Z I hI
    change Module.finrank ℂ (derivedSubspace Z) ≤
      Module.finrank ℂ (derivedSubspace ZQ) + Module.finrank ℂ I at hle
    rw [hbot, finrank_bot, hI_dim, hd] at hle
    omega
  obtain ⟨eQ⟩ := classification_dim2_nonabelian ZQ hQ_dim hZQ_ne
  let q₁ : A ⧸ I := eQ.symm ![1, 0]
  let q₂ : A ⧸ I := eQ.symm ![0, 1]
  have hq11 : ZQ.prec q₁ q₁ = q₂ := by
    apply eQ.toLinearEquiv.injective
    change eQ (ZQ.prec (eQ.symm ![1, 0]) (eQ.symm ![1, 0])) = eQ (eQ.symm ![0, 1])
    rw [eQ.map_prec, eQ.apply_symm_apply, eQ.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  have hq12 : ZQ.prec q₁ q₂ = 0 := by
    apply eQ.toLinearEquiv.injective
    change eQ (ZQ.prec (eQ.symm ![1, 0]) (eQ.symm ![0, 1])) = eQ 0
    rw [eQ.map_prec, eQ.apply_symm_apply, eQ.apply_symm_apply, map_zero]
    ext i
    fin_cases i <;> simp
  have hq21 : ZQ.prec q₂ q₁ = 0 := by
    apply eQ.toLinearEquiv.injective
    change eQ (ZQ.prec (eQ.symm ![0, 1]) (eQ.symm ![1, 0])) = eQ 0
    rw [eQ.map_prec, eQ.apply_symm_apply, eQ.apply_symm_apply, map_zero]
    ext i
    fin_cases i <;> simp
  have hq22 : ZQ.prec q₂ q₂ = 0 := by
    apply eQ.toLinearEquiv.injective
    change eQ (ZQ.prec (eQ.symm ![0, 1]) (eQ.symm ![0, 1])) = eQ 0
    rw [eQ.map_prec, eQ.apply_symm_apply, map_zero]
    ext i
    fin_cases i <;> simp
  obtain ⟨e₁, he₁_mk⟩ := Submodule.Quotient.mk_surjective I q₁
  let e₂ : A := Z.prec e₁ e₁
  have he₂_mk : I.mkQ e₂ = q₂ := by
    change I.mkQ (Z.prec e₁ e₁) = q₂
    rw [← quotientZinbiel_prec Z I hI e₁ e₁]
    change ZQ.prec (I.mkQ e₁) (I.mkQ e₁) = q₂
    rw [show I.mkQ e₁ = q₁ from he₁_mk, hq11]
  have hli : LinearIndependent ℂ ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • e₁ + g 1 • e₂ + g 2 • e₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hq0 : g 0 • q₁ + g 1 • q₂ = 0 := by
      have hmk := congr_arg I.mkQ hg'
      have he₃_mk : I.mkQ e₃ = 0 :=
        (Submodule.Quotient.mk_eq_zero I).2 (Submodule.subset_span rfl)
      simp only [map_add, map_smul, map_zero, he₃_mk, smul_zero, add_zero] at hmk
      rw [show I.mkQ e₁ = q₁ from he₁_mk, he₂_mk] at hmk
      exact hmk
    have hvec : g 0 • ![(1 : ℂ), 0] + g 1 • ![0, 1] = 0 := by
      have := congr_arg eQ hq0
      simpa [q₁, q₂, map_add, map_smul] using this
    have hg0 : g 0 = 0 := by simpa using congr_fun hvec 0
    have hg1 : g 1 = 0 := by simpa using congr_fun hvec 1
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hg'
      exact (smul_eq_zero.1 hg').resolve_right he₃_ne
    intro i
    fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range ![e₁, e₂, e₃]) := by
    have htop : Submodule.span ℂ (Set.range ![e₁, e₂, e₃]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    rw [htop]
  let b : Module.Basis (Fin 3) ℂ A := Module.Basis.mk hli hspan
  have hb0 : b 0 = e₁ := by simp [b]
  have hb1 : b 1 = e₂ := by simp [b]
  have hb2 : b 2 = e₃ := by simp [b]
  have hdecomp : ∀ x : A, x = b.repr x 0 • e₁ + b.repr x 1 • e₂ + b.repr x 2 • e₃ := by
    intro x
    have h := (b.sum_repr x).symm
    rw [Fin.sum_univ_three, hb0, hb1, hb2] at h
    exact h
  have hmemI : ∀ u : A, I.mkQ u = 0 → ∃ c : ℂ, u = c • e₃ := by
    intro u hu
    have h : u ∈ Submodule.span ℂ ({e₃} : Set A) := (Submodule.Quotient.mk_eq_zero I).1 hu
    rcases Submodule.mem_span_singleton.1 h with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  obtain ⟨α, hα⟩ := hmemI (Z.prec e₁ e₂) (by
    rw [← quotientZinbiel_prec Z I hI e₁ e₂]
    change ZQ.prec (I.mkQ e₁) (I.mkQ e₂) = 0
    rw [show I.mkQ e₁ = q₁ from he₁_mk, he₂_mk, hq12])
  obtain ⟨β, hβ⟩ := hmemI (Z.prec e₂ e₁) (by
    rw [← quotientZinbiel_prec Z I hI e₂ e₁]
    change ZQ.prec (I.mkQ e₂) (I.mkQ e₁) = 0
    rw [he₂_mk, show I.mkQ e₁ = q₁ from he₁_mk, hq21])
  obtain ⟨γ, hγ⟩ := hmemI (Z.prec e₂ e₂) (by
    rw [← quotientZinbiel_prec Z I hI e₂ e₂]
    change ZQ.prec (I.mkQ e₂) (I.mkQ e₂) = 0
    rw [he₂_mk, hq22])
  have hβα : β = 2 * α := by
    have hzz := Z.prec_prec e₁ e₁ e₁
    change Z.prec e₂ e₁ = Z.prec e₁ (e₂ + e₂) at hzz
    rw [hβ, map_add, hα] at hzz
    have h2 : β • e₃ = (2 * α) • e₃ := by simpa [two_mul, add_smul] using hzz
    exact smul_left_injective ℂ he₃_ne h2
  have hγ0 : γ = 0 := by
    have hzz := Z.prec_prec e₁ e₁ e₂
    change Z.prec e₂ e₂ = Z.prec e₁ (Z.prec e₁ e₂ + Z.prec e₂ e₁) at hzz
    rw [hγ, hα, hβ, map_add, map_smul, map_smul, he₃_l, smul_zero, smul_zero, add_zero] at hzz
    exact (smul_eq_zero.1 hzz).resolve_right he₃_ne
  have hprec : ∀ x y : A,
      Z.prec x y =
        (b.repr x 0 * b.repr y 0) • e₂ +
          (α * b.repr x 0 * b.repr y 1 + 2 * α * b.repr x 1 * b.repr y 0) • e₃ := by
    intro x y
    conv_lhs => rw [hdecomp x, hdecomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      he₃_r, he₃_l, smul_zero, add_zero, hα, hβ, hγ, hβα, hγ0, zero_smul,
      show Z.prec e₁ e₁ = e₂ from rfl]
    module
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hle : derivedSubspace Z ≤ Submodule.span ℂ ({e₂} : Set A) := by
      rw [derivedSubspace_def]
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, y, rfl⟩
      rw [hprec x y, hα0]
      simp only [zero_mul, mul_zero, add_zero, zero_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℂ (Submodule.span ℂ ({e₂} : Set A)) ≤ 1 := finrank_span_le_card _
    omega
  have h2α_ne : (2 * α)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hα_ne)
  let φ : A ≃ₗ[ℂ] (Fin 3 → ℂ) := b.equivFun.trans (scaleFin3Last (2 * α)⁻¹ h2α_ne)
  refine ⟨⟨φ, fun x y ↦ ?_⟩⟩
  ext i
  change (scaleFin3Last (2 * α)⁻¹ h2α_ne) (b.equivFun (Z.prec x y)) i =
    (A3_7.prec (φ x) (φ y)) i
  rw [hprec x y, map_add, map_smul, map_smul, ← hb1, ← hb2]
  fin_cases i
  · simp [φ, scaleFin3Last]
  · simp [φ, scaleFin3Last]
  · simp only [φ, scaleFin3Last, A3_7_prec, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, b.repr_self,
      Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2).symm, mul_zero, mul_one]
    dsimp
    field_simp [hα_ne]
    ring

/-- Every three-dimensional complex Zinbiel algebra is isomorphic to one of the seven classes
$A_3^1, A_3^2, A_3^3, A_3^4, A_3^5, A_3^6(\lambda)$ ($\lambda \ne 0$), or $A_3^7$. -/
theorem classification_dim3 {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (Z : ZinbielAlgebra ℂ A) (hdim : Module.finrank ℂ A = 3) :
    Nonempty (ZinbielEquiv Z A3_1) ∨ Nonempty (ZinbielEquiv Z A3_2) ∨
      Nonempty (ZinbielEquiv Z A3_3) ∨ Nonempty (ZinbielEquiv Z A3_4) ∨
      Nonempty (ZinbielEquiv Z A3_5) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Nonempty (ZinbielEquiv Z (A3_6 lam))) ∨
      Nonempty (ZinbielEquiv Z A3_7) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hd_le : Module.finrank ℂ (derivedSubspace Z) ≤ 2 := by
    obtain ⟨e₃, he₃_mem, he₃_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (twoSidedAnnihilator_ne_bot Z)
    let I : Submodule ℂ A := Submodule.span ℂ ({e₃} : Set A)
    have hI : I ≤ twoSidedAnnihilator Z :=
      Submodule.span_le.2 (Set.singleton_subset_iff.2 he₃_mem)
    have hI_dim : Module.finrank ℂ I = 1 := finrank_span_singleton he₃_ne
    have hQ_dim : Module.finrank ℂ (A ⧸ I) = 2 := by
      have hadd := Submodule.finrank_quotient_add_finrank I
      omega
    have h1 := finrank_derivedSubspace_le_quotient_add Z I hI
    have h2 := finrank_derivedSubspace_le_one_of_finrank_eq_two (quotientZinbiel Z I hI) hQ_dim
    omega
  match hd : Module.finrank ℂ (derivedSubspace Z) with
  | 0 =>
    left
    have hbot : derivedSubspace Z = ⊥ := Submodule.finrank_eq_zero.1 hd
    let b : Module.Basis (Fin 3) ℂ A :=
      (Module.finBasis ℂ A).reindex (finCongr hdim)
    refine ⟨⟨b.equivFun, fun x y ↦ ?_⟩⟩
    have hxy : Z.prec x y = 0 := by
      have hmem := prec_mem_derivedSubspace Z x y
      rwa [hbot, Submodule.mem_bot] at hmem
    change b.equivFun (Z.prec x y) = A3_1.prec (b.equivFun x) (b.equivFun y)
    rw [hxy, map_zero, A3_1_prec]
  | 1 =>
    rcases classification_dim3_of_derived_eq_one Z hdim hd with
      h2 | h3 | h4 | h5 | h6
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  | 2 =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (classification_dim3_of_derived_eq_two Z hdim hd))))))
  | _ + 3 => omega

end Dim3Exhaustiveness

section Dim3NonIsomorphism

private theorem A3_2_prec_ne_zero : A3_2.prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![1, 0, 0]) 2
  simp at h1

private theorem A3_3_prec_ne_zero : A3_3.prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![1, 0, 0]) 2
  simp at h1

private theorem A3_4_prec_ne_zero : A3_4.prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![0, 1, 0]) 2
  simp at h1

private theorem A3_5_prec_ne_zero : A3_5.prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![0, 1, 0]) ![1, 0, 0]) 2
  simp at h1

private theorem A3_6_prec_ne_zero (lam : ℂ) : (A3_6 lam).prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![1, 0, 0]) 2
  simp at h1

private theorem A3_7_prec_ne_zero : A3_7.prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![1, 0, 0]) 1
  simp at h1

private theorem not_isTwoStepNilpotent_A3_7 : ¬ IsTwoStepNilpotent A3_7 := by
  intro h
  have h1 := (isTwoStepNilpotent_iff.1 h).1 ![1, 0, 0] ![1, 0, 0] ![1, 0, 0]
  have h2 := congr_fun h1 2
  simp at h2

private theorem commBracket_A3_2 : ∀ x y : Fin 3 → ℂ, commBracket A3_2 x y = 0 := by
  intro x y
  ext i
  fin_cases i <;> simp [commBracket_apply]; ring

private theorem commBracket_A3_3 : ∀ x y : Fin 3 → ℂ, commBracket A3_3 x y = 0 := by
  intro x y
  ext i
  fin_cases i <;> simp [commBracket_apply]; ring

private theorem not_commBracket_A3_4 : ¬ ∀ x y : Fin 3 → ℂ, commBracket A3_4 x y = 0 := by
  intro h
  have h1 := congr_fun (h ![1, 0, 0] ![0, 1, 0]) 2
  simp only [commBracket_apply, A3_4_prec, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_two,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  norm_num at h1

private theorem not_commBracket_A3_5 : ¬ ∀ x y : Fin 3 → ℂ, commBracket A3_5 x y = 0 := by
  intro h
  have h1 := congr_fun (h ![0, 1, 0] ![1, 0, 0]) 2
  simp [commBracket_apply] at h1

private theorem not_commBracket_A3_6 (lam : ℂ) :
    ¬ ∀ x y : Fin 3 → ℂ, commBracket (A3_6 lam) x y = 0 := by
  intro h
  have h1 := congr_fun (h ![1, 0, 0] ![0, 1, 0]) 2
  simp [commBracket_apply] at h1

private theorem totalMul_A3_4 : A3_4.totalMul = 0 := by
  ext x y i
  fin_cases i <;> simp [ZinbielAlgebra.totalMul_apply]; ring

private theorem totalMul_A3_5_ne_zero : A3_5.totalMul ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![0, 1, 0]) 2
  simp [ZinbielAlgebra.totalMul_apply] at h1

private theorem totalMul_A3_6_ne_zero (lam : ℂ) : (A3_6 lam).totalMul ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ![1, 0, 0]) ![1, 0, 0]) 2
  simp only [ZinbielAlgebra.totalMul_apply, A3_6_prec, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  norm_num at h1

private theorem two_le_finrank_ann_A3_2 : 2 ≤ Module.finrank ℂ (twoSidedAnnihilator A3_2) := by
  let v₁ : Fin 3 → ℂ := ![0, 1, 0]
  let v₂ : Fin 3 → ℂ := ![0, 0, 1]
  have hv1 : v₁ ∈ twoSidedAnnihilator A3_2 :=
    mem_twoSidedAnnihilator.2
      ⟨fun w ↦ by ext i; fin_cases i <;> simp [v₁],
       fun w ↦ by ext i; fin_cases i <;> simp [v₁]⟩
  have hv2 : v₂ ∈ twoSidedAnnihilator A3_2 :=
    mem_twoSidedAnnihilator.2
      ⟨fun w ↦ by ext i; fin_cases i <;> simp [v₂],
       fun w ↦ by ext i; fin_cases i <;> simp [v₂]⟩
  have hli : LinearIndependent ℂ ![v₁, v₂] := by
    rw [linearIndependent_fin2]
    refine ⟨fun h ↦ by simpa [v₂] using congr_fun h 2, fun a ha ↦ ?_⟩
    have := congr_fun ha 1
    simp [v₁, v₂] at this
  have hle : Submodule.span ℂ (Set.range ![v₁, v₂]) ≤ twoSidedAnnihilator A3_2 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hv1
    · exact hv2
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
  exact h1

private theorem finrank_ann_A3_3_le_one : Module.finrank ℂ (twoSidedAnnihilator A3_3) ≤ 1 := by
  have hle : twoSidedAnnihilator A3_3 ≤
      Submodule.span ℂ ({![(0 : ℂ), 0, 1]} : Set (Fin 3 → ℂ)) := by
    intro v hv
    have h0 := congr_fun ((mem_twoSidedAnnihilator.1 hv).1 ![1, 0, 0]) 2
    have h1 := congr_fun ((mem_twoSidedAnnihilator.1 hv).1 ![0, 1, 0]) 2
    simp at h0 h1
    rw [Submodule.mem_span_singleton]
    refine ⟨v 2, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _)

private theorem mem_twoSidedAnnihilator_A3_6 (lam : ℂ) {v : Fin 3 → ℂ}
    (hv : v ∈ twoSidedAnnihilator (A3_6 lam)) : v 0 = 0 ∧ v 1 = 0 := by
  have h0 : v 0 = 0 := by
    simpa using congr_fun ((mem_twoSidedAnnihilator.1 hv).1 ![1, 0, 0]) 2
  have h1 : v 0 + v 1 = 0 := by
    simpa using congr_fun ((mem_twoSidedAnnihilator.1 hv).2 ![1, 0, 0]) 2
  exact ⟨h0, by linear_combination h1 - h0⟩

/-- Two algebras in the family $A_3^6(\lambda)$ are isomorphic if and only if their parameters
coincide. -/
theorem A3_6_equiv_iff (lam₁ lam₂ : ℂ) :
    Nonempty (ZinbielEquiv (A3_6 lam₁) (A3_6 lam₂)) ↔ lam₁ = lam₂ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨ZinbielEquiv.refl _⟩⟩
  rintro ⟨e⟩
  let e₁ : Fin 3 → ℂ := ![1, 0, 0]
  let e₂ : Fin 3 → ℂ := ![0, 1, 0]
  let e₃ : Fin 3 → ℂ := ![0, 0, 1]
  have he₃_ann : e₃ ∈ twoSidedAnnihilator (A3_6 lam₁) :=
    mem_twoSidedAnnihilator.2
      ⟨fun w ↦ by ext i; fin_cases i <;> simp [e₃],
       fun w ↦ by ext i; fin_cases i <;> simp [e₃]⟩
  have hee₃_ann : e e₃ ∈ twoSidedAnnihilator (A3_6 lam₂) := by
    rw [← e.map_twoSidedAnnihilator]
    exact ⟨e₃, he₃_ann, rfl⟩
  have ⟨hc0, hc1⟩ := mem_twoSidedAnnihilator_A3_6 lam₂ hee₃_ann
  let c : ℂ := (e e₃) 2
  have hc_ne : c ≠ 0 := by
    intro hc2
    have he₃0 : e e₃ = 0 := by
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have : e₃ = 0 := e.toLinearEquiv.injective (by simpa using he₃0)
    have h1 := congr_fun this 2
    simp [e₃] at h1
  let a : ℂ := (e e₁) 0
  let b : ℂ := (e e₁) 1
  let d : ℂ := (e e₂) 0
  let f : ℂ := (e e₂) 1
  have h11 : c = a * a + a * b + lam₂ * b * b := by
    have h := congr_fun (e.map_prec e₁ e₁) 2
    have hp : (A3_6 lam₁).prec e₁ e₁ = e₃ := by ext i; fin_cases i <;> simp [e₁, e₃]
    rw [hp] at h
    simpa [c, a, b] using h
  have h12 : c = a * d + a * f + lam₂ * b * f := by
    have h := congr_fun (e.map_prec e₁ e₂) 2
    have hp : (A3_6 lam₁).prec e₁ e₂ = e₃ := by ext i; fin_cases i <;> simp [e₁, e₂, e₃]
    rw [hp] at h
    simpa [c, a, b, d, f] using h
  have h21 : (0 : ℂ) = d * a + d * b + lam₂ * f * b := by
    have h := congr_fun (e.map_prec e₂ e₁) 2
    have hp : (A3_6 lam₁).prec e₂ e₁ = 0 := by ext i; fin_cases i <;> simp [e₁, e₂]
    rw [hp, map_zero] at h
    simpa [a, b, d, f] using h
  have h22 : lam₁ * c = d * d + d * f + lam₂ * f * f := by
    have h := congr_fun (e.map_prec e₂ e₂) 2
    have hp : (A3_6 lam₁).prec e₂ e₂ = lam₁ • e₃ := by ext i; fin_cases i <;> simp [e₂, e₃]
    rw [hp, map_smul] at h
    simpa [c, d, f] using h
  have hskew : a * f - b * d = c := by
    linear_combination h21 - h12
  have hsym :
      (2 * (a * a + a * b + lam₂ * b * b)) * (2 * (d * d + d * f + lam₂ * f * f)) -
        ((a * d + a * f + lam₂ * b * f) + (d * a + d * b + lam₂ * f * b)) ^ 2 =
      (4 * lam₂ - 1) * (a * f - b * d) ^ 2 := by ring
  rw [← h11, ← h22, ← h12, ← h21, hskew] at hsym
  have hdiff : c ^ 2 * (4 * (lam₁ - lam₂)) = 0 := by linear_combination hsym
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hsub : lam₁ - lam₂ = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left (pow_ne_zero 2 hc_ne))).resolve_left h4
  exact sub_eq_zero.1 hsub

/-- $A_3^1$ and $A_3^2$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_2 : IsEmpty (ZinbielEquiv A3_1 A3_2) :=
  ⟨fun e ↦ A3_2_prec_ne_zero ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^1$ and $A_3^3$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_3 : IsEmpty (ZinbielEquiv A3_1 A3_3) :=
  ⟨fun e ↦ A3_3_prec_ne_zero ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^1$ and $A_3^4$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_4 : IsEmpty (ZinbielEquiv A3_1 A3_4) :=
  ⟨fun e ↦ A3_4_prec_ne_zero ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^1$ and $A_3^5$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_5 : IsEmpty (ZinbielEquiv A3_1 A3_5) :=
  ⟨fun e ↦ A3_5_prec_ne_zero ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^1$ and $A_3^6(\lambda)$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_6 (lam : ℂ) : IsEmpty (ZinbielEquiv A3_1 (A3_6 lam)) :=
  ⟨fun e ↦ A3_6_prec_ne_zero lam ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^1$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_1_A3_7 : IsEmpty (ZinbielEquiv A3_1 A3_7) :=
  ⟨fun e ↦ A3_7_prec_ne_zero ((e.prec_eq_zero_iff).1 A3_1_prec_eq_zero)⟩

/-- $A_3^2$ and $A_3^3$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_2_A3_3 : IsEmpty (ZinbielEquiv A3_2 A3_3) := by
  refine ⟨fun e ↦ ?_⟩
  have heq := e.finrank_twoSidedAnnihilator_eq
  have h2 := two_le_finrank_ann_A3_2
  have h3 := finrank_ann_A3_3_le_one
  omega

/-- $A_3^2$ and $A_3^4$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_2_A3_4 : IsEmpty (ZinbielEquiv A3_2 A3_4) :=
  ⟨fun e ↦ not_commBracket_A3_4 ((e.commBracket_eq_zero_iff).1 commBracket_A3_2)⟩

/-- $A_3^2$ and $A_3^5$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_2_A3_5 : IsEmpty (ZinbielEquiv A3_2 A3_5) :=
  ⟨fun e ↦ not_commBracket_A3_5 ((e.commBracket_eq_zero_iff).1 commBracket_A3_2)⟩

/-- $A_3^2$ and $A_3^6(\lambda)$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_2_A3_6 (lam : ℂ) : IsEmpty (ZinbielEquiv A3_2 (A3_6 lam)) :=
  ⟨fun e ↦ not_commBracket_A3_6 lam ((e.commBracket_eq_zero_iff).1 commBracket_A3_2)⟩

/-- $A_3^2$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_2_A3_7 : IsEmpty (ZinbielEquiv A3_2 A3_7) :=
  ⟨fun e ↦ not_isTwoStepNilpotent_A3_7 ((e.isTwoStepNilpotent_iff).1 isTwoStepNilpotent_A3_2)⟩

/-- $A_3^3$ and $A_3^4$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_3_A3_4 : IsEmpty (ZinbielEquiv A3_3 A3_4) :=
  ⟨fun e ↦ not_commBracket_A3_4 ((e.commBracket_eq_zero_iff).1 commBracket_A3_3)⟩

/-- $A_3^3$ and $A_3^5$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_3_A3_5 : IsEmpty (ZinbielEquiv A3_3 A3_5) :=
  ⟨fun e ↦ not_commBracket_A3_5 ((e.commBracket_eq_zero_iff).1 commBracket_A3_3)⟩

/-- $A_3^3$ and $A_3^6(\lambda)$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_3_A3_6 (lam : ℂ) : IsEmpty (ZinbielEquiv A3_3 (A3_6 lam)) :=
  ⟨fun e ↦ not_commBracket_A3_6 lam ((e.commBracket_eq_zero_iff).1 commBracket_A3_3)⟩

/-- $A_3^3$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_3_A3_7 : IsEmpty (ZinbielEquiv A3_3 A3_7) :=
  ⟨fun e ↦ not_isTwoStepNilpotent_A3_7 ((e.isTwoStepNilpotent_iff).1 isTwoStepNilpotent_A3_3)⟩

/-- $A_3^4$ and $A_3^5$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_4_A3_5 : IsEmpty (ZinbielEquiv A3_4 A3_5) :=
  ⟨fun e ↦ totalMul_A3_5_ne_zero ((e.totalMul_eq_zero_iff).1 totalMul_A3_4)⟩

/-- $A_3^4$ and $A_3^6(\lambda)$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_4_A3_6 (lam : ℂ) : IsEmpty (ZinbielEquiv A3_4 (A3_6 lam)) :=
  ⟨fun e ↦ totalMul_A3_6_ne_zero lam ((e.totalMul_eq_zero_iff).1 totalMul_A3_4)⟩

/-- $A_3^4$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_4_A3_7 : IsEmpty (ZinbielEquiv A3_4 A3_7) :=
  ⟨fun e ↦ not_isTwoStepNilpotent_A3_7 ((e.isTwoStepNilpotent_iff).1 isTwoStepNilpotent_A3_4)⟩

/-- $A_3^5$ and $A_3^6(\lambda)$ are not isomorphic for $\lambda \ne 0$. -/
theorem isEmpty_zinbielEquiv_A3_5_A3_6 {lam : ℂ} (hlam : lam ≠ 0) :
    IsEmpty (ZinbielEquiv A3_5 (A3_6 lam)) := by
  refine ⟨fun e ↦ hlam ?_⟩
  exact ((A3_6_equiv_iff 0 lam).1 ⟨equiv_A3_5_A3_6_zero.symm.trans e⟩).symm

/-- $A_3^5$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_5_A3_7 : IsEmpty (ZinbielEquiv A3_5 A3_7) :=
  ⟨fun e ↦ not_isTwoStepNilpotent_A3_7 ((e.isTwoStepNilpotent_iff).1 isTwoStepNilpotent_A3_5)⟩

/-- $A_3^6(\lambda)$ and $A_3^7$ are not isomorphic. -/
theorem isEmpty_zinbielEquiv_A3_6_A3_7 (lam : ℂ) : IsEmpty (ZinbielEquiv (A3_6 lam) A3_7) :=
  ⟨fun e ↦ not_isTwoStepNilpotent_A3_7
    ((e.isTwoStepNilpotent_iff).1 (isTwoStepNilpotent_A3_6 lam))⟩

end Dim3NonIsomorphism

end Papers.arxiv_2412_20599
