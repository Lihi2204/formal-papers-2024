module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.Completed
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completed Anti-Leibniz Bialgebras and Affine Bialgebra Characterization

This module continues Section 4 of Bo Hou and Zhanpeng Cui, *Quasi-triangular,
triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation*
(`arXiv:2412.20028`), under standard Lean axioms, formalizing completed anti-Leibniz bialgebras and
their degree-zero specialization together with quadratic-graded affinization of finite-dimensional
anti-Leibniz bialgebras and the bidirectional Laurent-polynomial characterization.

## Main declarations

- `completedBialgExpr₁`, `completedBialgExpr₂`, `IsCompletedAntiLeibnizBialgebra`,
  `CompletedAntiLeibnizBialgebra`, `isCompletedAntiLeibnizCoalgebra_degreeZero_iff`,
  `isCompletedAntiLeibnizBialgebra_degreeZero_iff`.
- `completedMap_leftMul_dualComul`, `completedMap_rightMul_dualComul`,
  `completedMap_id_leftMul_dualComul`, `completedMap_id_rightMul_dualComul`,
  `completedBialgExpr₂_affineTmul`, `completedBialgExpr₁_affineTmul`,
  `isCompletedAntiLeibnizBialgebra_affine`, `affineCompletedAntiLeibnizBialgebra`,
  `laurentAffineCompletedAntiLeibnizBialgebra`,
  `isCompletedAntiLeibnizBialgebra_affine_laurent_iff`.

## Source correspondence

- `\label{def:com-dipoi}` (`antLeib.tex`, lines 2707–2726): `completedBialgExpr₁`,
  `completedBialgExpr₂`, `IsCompletedAntiLeibnizBialgebra`, `CompletedAntiLeibnizBialgebra`,
  `isCompletedAntiLeibnizCoalgebra_degreeZero_iff`,
  `isCompletedAntiLeibnizBialgebra_degreeZero_iff`.
- `\label{thm:aff-antLei}` (`antLeib.tex`, lines 2728–2825): `completedMap_leftMul_dualComul`,
  `completedMap_rightMul_dualComul`, `completedBialgExpr₂_affineTmul`,
  `completedBialgExpr₁_affineTmul`, `isCompletedAntiLeibnizBialgebra_affine`,
  `affineCompletedAntiLeibnizBialgebra`, `isCompletedAntiLeibnizBialgebra_affine_laurent_iff`.
-/

public section

open scoped TensorProduct DirectSum

namespace Papers.arxiv_2412_20028

/-! ### Completed anti-Leibniz bialgebras -/

section CompletedBialgebraDef

/-- First compatibility expression for a completed anti-Leibniz bialgebra:
$\hat{\Delta}(a_1 a_2) + \big((\mathrm{id}\,\hat{\otimes}\,\mathfrak{r}_A(a_2) +
(\mathfrak{l}_A - \mathfrak{r}_A)(a_2)\,\hat{\otimes}\,\mathrm{id})
(\mathrm{id}\,\hat{\otimes}\,\mathrm{id} - \hat{\tau})\big)\hat{\Delta}(a_1) +
(\mathrm{id}\,\hat{\otimes}\,\mathfrak{l}_A(a_1) + \mathfrak{l}_A(a_1)\,\hat{\otimes}\,\mathrm{id})
\hat{\Delta}(a_2)$. -/
noncomputable def completedBialgExpr₁ {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (a₁ a₂ : A) : CompletedTensor2 GA GA :=
  Δ (a₁ * a₂) +
    (completedMap LinearMap.id (HasDegreeFinitePreimage.id GA)
        (rightMul k A a₂) (hGA.hasDegreeFinitePreimage_rightMul a₂)
        (Δ a₁ - completedSwap GA (Δ a₁)) +
      completedMap (leftMul k A a₂ - rightMul k A a₂)
        ((hGA.hasDegreeFinitePreimage_leftMul a₂).sub (hGA.hasDegreeFinitePreimage_rightMul a₂))
        LinearMap.id (HasDegreeFinitePreimage.id GA) (Δ a₁ - completedSwap GA (Δ a₁))) +
    (completedMap LinearMap.id (HasDegreeFinitePreimage.id GA)
        (leftMul k A a₁) (hGA.hasDegreeFinitePreimage_leftMul a₁) (Δ a₂) +
      completedMap (leftMul k A a₁) (hGA.hasDegreeFinitePreimage_leftMul a₁)
        LinearMap.id (HasDegreeFinitePreimage.id GA) (Δ a₂))

/-- Second compatibility expression for a completed anti-Leibniz bialgebra:
$(\mathfrak{r}_A(a_1)\,\hat{\otimes}\,\mathrm{id})\hat{\Delta}(a_2) -
\hat{\tau}\big((\mathfrak{r}_A(a_2)\,\hat{\otimes}\,\mathrm{id})\hat{\Delta}(a_1)\big)$. -/
noncomputable def completedBialgExpr₂ {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (a₁ a₂ : A) : CompletedTensor2 GA GA :=
  completedMap (rightMul k A a₁) (hGA.hasDegreeFinitePreimage_rightMul a₁)
      LinearMap.id (HasDegreeFinitePreimage.id GA) (Δ a₂) -
    completedSwap GA (completedMap (rightMul k A a₂) (hGA.hasDegreeFinitePreimage_rightMul a₂)
      LinearMap.id (HasDegreeFinitePreimage.id GA) (Δ a₁))

/-- Predicate that a $\mathbb{Z}$-graded algebra $(A, \cdot)$ equipped with
$\hat{\Delta} : A \to_k A\,\hat{\otimes}\,A$ is a completed anti-Leibniz bialgebra. -/
def IsCompletedAntiLeibnizBialgebra {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) : Prop :=
  IsAntiLeibniz A ∧ IsCompletedAntiLeibnizCoalgebra GA Δ ∧
    (∀ a₁ a₂ : A, completedBialgExpr₁ GA hGA Δ a₁ a₂ = 0) ∧
    (∀ a₁ a₂ : A, completedBialgExpr₂ GA hGA Δ a₁ a₂ = 0)

/-- Equational characterization of `IsCompletedAntiLeibnizBialgebra`. -/
@[simp, grind =] theorem isCompletedAntiLeibnizBialgebra_iff {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) :
    IsCompletedAntiLeibnizBialgebra GA hGA Δ ↔
      IsAntiLeibniz A ∧ IsCompletedAntiLeibnizCoalgebra GA Δ ∧
        (∀ a₁ a₂ : A, completedBialgExpr₁ GA hGA Δ a₁ a₂ = 0) ∧
        (∀ a₁ a₂ : A, completedBialgExpr₂ GA hGA Δ a₁ a₂ = 0) := Iff.rfl

/-- Bundled completed anti-Leibniz bialgebra $(A = \bigoplus_{i \in \mathbb{Z}} A_i, \cdot,
\hat{\Delta})$. -/
structure CompletedAntiLeibnizBialgebra (k A : Type*) [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    extends ZGradedAntiLeibnizAlgebra k A where
  /-- Completed comultiplication $\hat{\Delta} : A \to_k A\,\hat{\otimes}\,A$. -/
  comul : A →ₗ[k] CompletedTensor2 toZGradedSpace toZGradedSpace
  /-- Degree-finiteness of `comul`. -/
  degree_finite : IsDegreeFiniteComul toZGradedSpace comul
  /-- Completed anti-Leibniz coassociativity. -/
  coanti_leibniz : ∀ a : A,
    completedCoassocLeft toZGradedSpace comul degree_finite a +
      completedCoassocRight toZGradedSpace comul degree_finite a +
      completedSwap12 toZGradedSpace
        (completedCoassocRight toZGradedSpace comul degree_finite a) = 0
  /-- First bialgebra compatibility equation. -/
  compat₁ : ∀ a₁ a₂ : A, completedBialgExpr₁ toZGradedSpace mul_mem comul a₁ a₂ = 0
  /-- Second bialgebra compatibility equation. -/
  compat₂ : ∀ a₁ a₂ : A, completedBialgExpr₂ toZGradedSpace mul_mem comul a₁ a₂ = 0

private theorem completedMap_eq_add_left {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {GA : ZGradedSpace k A} {GB : ZGradedSpace k B}
    {f f₁ f₂ : A →ₗ[k] A} {g : B →ₗ[k] B} (hf : f = f₁ + f₂)
    (hff : HasDegreeFinitePreimage GA GA f) (hf₁ : HasDegreeFinitePreimage GA GA f₁)
    (hf₂ : HasDegreeFinitePreimage GA GA f₂) (hg : HasDegreeFinitePreimage GB GB g)
    (X : CompletedTensor2 GA GB) :
    completedMap f hff g hg X = completedMap f₁ hf₁ g hg X + completedMap f₂ hf₂ g hg X := by
  rw [LinearMap.congr_fun (completedMap_congr hf hff (hf₁.add hf₂) rfl hg hg) X,
    completedMap_add_left f₁ f₂ hf₁ hf₂ (hf₁.add hf₂) g hg X]

private theorem completedMap_eq_add_right {k A B : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {GA : ZGradedSpace k A} {GB : ZGradedSpace k B}
    {f : A →ₗ[k] A} {g g₁ g₂ : B →ₗ[k] B} (hg : g = g₁ + g₂)
    (hf : HasDegreeFinitePreimage GA GA f) (hgg : HasDegreeFinitePreimage GB GB g)
    (hg₁ : HasDegreeFinitePreimage GB GB g₁) (hg₂ : HasDegreeFinitePreimage GB GB g₂)
    (X : CompletedTensor2 GA GB) :
    completedMap f hf g hgg X = completedMap f hf g₁ hg₁ X + completedMap f hf g₂ hg₂ X := by
  rw [LinearMap.congr_fun (completedMap_congr rfl hf hf hg hgg (hg₁.add hg₂)) X,
    completedMap_add_right f hf g₁ g₂ hg₁ hg₂ (hg₁.add hg₂) X]

private theorem completedBialgExpr₂_add_left {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (u v a₂ : A) :
    completedBialgExpr₂ GA hGA Δ (u + v) a₂ =
      completedBialgExpr₂ GA hGA Δ u a₂ + completedBialgExpr₂ GA hGA Δ v a₂ := by
  unfold completedBialgExpr₂
  rw [completedMap_eq_add_left (map_add (rightMul k A) u v)
    (hGA.hasDegreeFinitePreimage_rightMul (u + v)) (hGA.hasDegreeFinitePreimage_rightMul u)
    (hGA.hasDegreeFinitePreimage_rightMul v) (HasDegreeFinitePreimage.id GA) (Δ a₂),
    map_add, map_add, map_add]; abel

private theorem completedBialgExpr₂_add_right {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (a₁ u v : A) :
    completedBialgExpr₂ GA hGA Δ a₁ (u + v) =
      completedBialgExpr₂ GA hGA Δ a₁ u + completedBialgExpr₂ GA hGA Δ a₁ v := by
  unfold completedBialgExpr₂
  rw [map_add, map_add, completedMap_eq_add_left (map_add (rightMul k A) u v)
    (hGA.hasDegreeFinitePreimage_rightMul (u + v)) (hGA.hasDegreeFinitePreimage_rightMul u)
    (hGA.hasDegreeFinitePreimage_rightMul v) (HasDegreeFinitePreimage.id GA) (Δ a₁), map_add]; abel

private theorem completedBialgExpr₁_add_left {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (u v a₂ : A) :
    completedBialgExpr₁ GA hGA Δ (u + v) a₂ =
      completedBialgExpr₁ GA hGA Δ u a₂ + completedBialgExpr₁ GA hGA Δ v a₂ := by
  unfold completedBialgExpr₁
  have hd : Δ (u + v) - completedSwap GA (Δ (u + v)) =
      (Δ u - completedSwap GA (Δ u)) + (Δ v - completedSwap GA (Δ v)) := by
    rw [map_add, map_add]; abel
  rw [hd, add_mul, map_add, map_add, map_add,
    completedMap_eq_add_right (map_add (leftMul k A) u v) (HasDegreeFinitePreimage.id GA)
      (hGA.hasDegreeFinitePreimage_leftMul (u + v)) (hGA.hasDegreeFinitePreimage_leftMul u)
      (hGA.hasDegreeFinitePreimage_leftMul v) (Δ a₂),
    completedMap_eq_add_left (map_add (leftMul k A) u v)
      (hGA.hasDegreeFinitePreimage_leftMul (u + v)) (hGA.hasDegreeFinitePreimage_leftMul u)
      (hGA.hasDegreeFinitePreimage_leftMul v) (HasDegreeFinitePreimage.id GA) (Δ a₂)]; abel

private theorem completedBialgExpr₁_add_right {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (GA : ZGradedSpace k A) (hGA : IsGradedMul GA)
    (Δ : A →ₗ[k] CompletedTensor2 GA GA) (a₁ u v : A) :
    completedBialgExpr₁ GA hGA Δ a₁ (u + v) =
      completedBialgExpr₁ GA hGA Δ a₁ u + completedBialgExpr₁ GA hGA Δ a₁ v := by
  unfold completedBialgExpr₁
  let d₁ := Δ a₁ - completedSwap GA (Δ a₁)
  have hsub : leftMul k A (u + v) - rightMul k A (u + v) =
      (leftMul k A u - rightMul k A u) + (leftMul k A v - rightMul k A v) := by
    rw [map_add, map_add]; abel
  rw [mul_add, map_add,
    completedMap_eq_add_right (map_add (rightMul k A) u v) (HasDegreeFinitePreimage.id GA)
      (hGA.hasDegreeFinitePreimage_rightMul (u + v)) (hGA.hasDegreeFinitePreimage_rightMul u)
      (hGA.hasDegreeFinitePreimage_rightMul v) d₁,
    completedMap_eq_add_left hsub
      ((hGA.hasDegreeFinitePreimage_leftMul (u + v)).sub
        (hGA.hasDegreeFinitePreimage_rightMul (u + v)))
      ((hGA.hasDegreeFinitePreimage_leftMul u).sub (hGA.hasDegreeFinitePreimage_rightMul u))
      ((hGA.hasDegreeFinitePreimage_leftMul v).sub (hGA.hasDegreeFinitePreimage_rightMul v))
      (HasDegreeFinitePreimage.id GA) d₁,
    map_add Δ u v, map_add, map_add]; abel

end CompletedBialgebraDef

/-! ### Degree-zero specialization (`antLeib.tex`, lines 2725–2726) -/

section DegreeZeroBialgebra
variable {k A : Type*} [Field k]

private def degZeroEquiv [AddCommGroup A] [Module k A] [FiniteDimensional k A] :
    A ≃ₗ[k] (degreeZeroGrading k A).piece 0 where
  toFun a := (degreeZeroGrading k A).proj 0 a
  invFun x := x.1
  left_inv a := degreeZeroGrading_proj_zero_coe k A a
  right_inv x := (degreeZeroGrading k A).proj_coe_same 0 x
  map_add' := map_add _
  map_smul' := map_smul _

private theorem degreeZero_subsingleton_of_ne [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] {i : ℤ} (hi : i ≠ 0) (x : (degreeZeroGrading k A).piece i) :
    x = 0 := Subtype.ext <| by
  have h0 := congrArg Subtype.val ((degreeZeroGrading k A).proj_coe_ne (j := 0) hi x)
  rwa [degreeZeroGrading_proj_zero_coe] at h0

private theorem tmul_zero_of_left {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (hM : ∀ m : M, m = 0) (w : M ⊗[k] N) : w = 0 :=
  TensorProduct.inductionOn w (fun m n ↦ by rw [hM m, TensorProduct.zero_tmul])
    fun u v hu hv ↦ by rw [hu, hv, add_zero]

private theorem tmul_zero_of_right {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (hN : ∀ n : N, n = 0) (w : M ⊗[k] N) : w = 0 :=
  TensorProduct.inductionOn w (fun m n ↦ by rw [hN n, TensorProduct.tmul_zero])
    fun u v hu hv ↦ by rw [hu, hv, add_zero]

private theorem completedTensor2_degreeZero_ext [AddCommGroup A] [Module k A]
    [FiniteDimensional k A]
    {X Y : CompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)}
    (h00 : X 0 0 = Y 0 0) : X = Y := by
  funext i j
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi; subst hj; exact h00
    · rw [tmul_zero_of_right (degreeZero_subsingleton_of_ne hj) (X i j),
        tmul_zero_of_right (degreeZero_subsingleton_of_ne hj) (Y i j)]
  · rw [tmul_zero_of_left (degreeZero_subsingleton_of_ne hi) (X i j),
      tmul_zero_of_left (degreeZero_subsingleton_of_ne hi) (Y i j)]

private theorem completedTensor3_degreeZero_ext [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] {U V : CompletedTensor3 (degreeZeroGrading k A)}
    (h000 : U 0 0 0 = V 0 0 0) : U = V := by
  funext p q r
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · by_cases hr : r = 0
      · subst hp; subst hq; subst hr; exact h000
      · rw [tmul_zero_of_right (degreeZero_subsingleton_of_ne hr) (U p q r),
          tmul_zero_of_right (degreeZero_subsingleton_of_ne hr) (V p q r)]
    · rw [tmul_zero_of_left (tmul_zero_of_right (degreeZero_subsingleton_of_ne hq)) (U p q r),
        tmul_zero_of_left (tmul_zero_of_right (degreeZero_subsingleton_of_ne hq)) (V p q r)]
  · rw [tmul_zero_of_left (tmul_zero_of_left (degreeZero_subsingleton_of_ne hp)) (U p q r),
      tmul_zero_of_left (tmul_zero_of_left (degreeZero_subsingleton_of_ne hp)) (V p q r)]

private theorem embedCompletedTensor2_degreeZero_00 [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] (t : A ⊗[k] A) :
    embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A) t 0 0 =
      TensorProduct.congr (degZeroEquiv (k := k) (A := A)) (degZeroEquiv (k := k) (A := A)) t :=
  TensorProduct.inductionOn t
    (fun a b ↦ by rw [embedCompletedTensor2_tmul, TensorProduct.congr_tmul]; rfl)
    fun u v hu hv ↦ by simp only [map_add, Pi.add_apply, hu, hv]

private theorem embedCompletedTensor2_degreeZero_injective [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] :
    Function.Injective
      (embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)) := fun t₁ t₂ h ↦ by
  apply (TensorProduct.congr (degZeroEquiv (k := k) (A := A))
    (degZeroEquiv (k := k) (A := A))).injective
  rw [← embedCompletedTensor2_degreeZero_00, ← embedCompletedTensor2_degreeZero_00]
  exact congrFun (congrFun h 0) 0

private theorem completedMap_embed_degreeZero [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] (f g : A →ₗ[k] A)
    (hf : HasDegreeFinitePreimage (degreeZeroGrading k A) (degreeZeroGrading k A) f)
    (hg : HasDegreeFinitePreimage (degreeZeroGrading k A) (degreeZeroGrading k A) g)
    (t : A ⊗[k] A) :
    completedMap f hf g hg
        (embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A) t) =
      embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)
        (TensorProduct.map f g t) := by
  refine completedTensor2_degreeZero_ext ?_
  have hS : ∀ (φ : A →ₗ[k] A) (i : ℤ),
      mapSlice (degreeZeroGrading k A) (degreeZeroGrading k A) φ i 0 ≠ 0 →
        i ∈ ({0} : Finset ℤ) := fun φ i hi ↦ Finset.mem_singleton.mpr <| by
    by_contra hne; exact hi <| LinearMap.ext fun x ↦ by
      rw [degreeZero_subsingleton_of_ne hne x, map_zero, LinearMap.zero_apply]
  rw [completedMap_apply_eq_sum f hf g hg _ 0 0 (hS f) (hS g), Finset.sum_singleton,
    Finset.sum_singleton, embedCompletedTensor2_degreeZero_00, embedCompletedTensor2_degreeZero_00]
  refine TensorProduct.inductionOn t (fun a b ↦ ?_)
    fun u v hu hv ↦ by simp only [map_add, hu, hv]
  rw [TensorProduct.congr_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.congr_tmul, mapSlice_apply, mapSlice_apply]
  change (degreeZeroGrading k A).proj 0 (f ((degreeZeroGrading k A).proj 0 a).1) ⊗ₜ[k]
    (degreeZeroGrading k A).proj 0 (g ((degreeZeroGrading k A).proj 0 b).1) =
    (degreeZeroGrading k A).proj 0 (f a) ⊗ₜ[k] (degreeZeroGrading k A).proj 0 (g b)
  rw [degreeZeroGrading_proj_zero_coe, degreeZeroGrading_proj_zero_coe]

private theorem completedSwap_embed_degreeZero [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] (t : A ⊗[k] A) :
    completedSwap (degreeZeroGrading k A)
        (embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A) t) =
      embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)
        (TensorProduct.comm k A A t) := by
  refine completedTensor2_degreeZero_ext ?_
  rw [completedSwap_apply, embedCompletedTensor2_degreeZero_00, embedCompletedTensor2_degreeZero_00]
  exact TensorProduct.inductionOn t
    (fun a b ↦ by rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      TensorProduct.congr_tmul])
    fun u v hu hv ↦ by simp only [map_add, hu, hv]

/-- When $A = A_0$ is finite-dimensional and concentrated in degree $0$, $(A, \Delta)$ forms a
completed anti-Leibniz coalgebra under `embedCompletedTensor2` if and only if $(A, \Delta)$ is an
ordinary anti-Leibniz coalgebra. -/
theorem isCompletedAntiLeibnizCoalgebra_degreeZero_iff [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] (Δ : A →ₗ[k] A ⊗[k] A) :
    IsCompletedAntiLeibnizCoalgebra (degreeZeroGrading k A)
      ((embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)).comp Δ) ↔
      IsAntiLeibnizCoalgebra Δ := by
  let G := degreeZeroGrading k A
  let Δhat := (embedCompletedTensor2 G G).comp Δ
  let e₀ := degZeroEquiv (k := k) (A := A)
  let e₃ : (A ⊗[k] A) ⊗[k] A ≃ₗ[k] (G.piece 0 ⊗[k] G.piece 0) ⊗[k] G.piece 0 :=
    TensorProduct.congr (TensorProduct.congr e₀ e₀) e₀
  have hS : ∀ i : ℤ, comulSlice G Δhat i 0 0 ≠ 0 → i ∈ ({0} : Finset ℤ) :=
    fun i hi ↦ Finset.mem_singleton.mpr <| by
      by_contra hne; exact hi <| LinearMap.ext fun x ↦ by
        rw [degreeZero_subsingleton_of_ne hne x, map_zero, LinearMap.zero_apply]
  have hslice0 : ∀ x : G.piece 0, comulSlice G Δhat 0 0 0 x = TensorProduct.congr e₀ e₀ (Δ x.1) :=
    fun x ↦ by rw [comulSlice_apply]; exact embedCompletedTensor2_degreeZero_00 (Δ x.1)
  have hL : ∀ (hfin : IsDegreeFiniteComul G Δhat) (a : A),
      completedCoassocLeft G Δhat hfin a 0 0 0 = e₃ (Δ.rTensor A (Δ a)) := fun hfin a ↦ by
    rw [completedCoassocLeft_apply,
      completedComulLeft_apply_eq_sum G Δhat hfin (Δhat a) 0 0 0 hS, Finset.sum_singleton]
    change (comulSlice G Δhat 0 0 0).rTensor (G.piece 0)
      (embedCompletedTensor2 G G (Δ a) 0 0) = e₃ (Δ.rTensor A (Δ a))
    rw [embedCompletedTensor2_degreeZero_00]
    refine TensorProduct.inductionOn (Δ a) (fun b₁ b₂ ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]
    rw [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, hslice0, LinearMap.rTensor_tmul]
    change TensorProduct.congr e₀ e₀ (Δ (G.proj 0 b₁).1) ⊗ₜ[k] e₀ b₂ =
      TensorProduct.congr e₀ e₀ (Δ b₁) ⊗ₜ[k] e₀ b₂
    rw [degreeZeroGrading_proj_zero_coe]
  have hR : ∀ (hfin : IsDegreeFiniteComul G Δhat) (a : A),
      completedCoassocRight G Δhat hfin a 0 0 0 =
        e₃ ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a))) := fun hfin a ↦ by
    rw [completedCoassocRight_apply,
      completedComulRight_apply_eq_sum G Δhat hfin (Δhat a) 0 0 0 hS, Finset.sum_singleton]
    change (TensorProduct.assoc k (G.piece 0) (G.piece 0) (G.piece 0)).symm
      ((comulSlice G Δhat 0 0 0).lTensor (G.piece 0) (embedCompletedTensor2 G G (Δ a) 0 0)) = _
    rw [embedCompletedTensor2_degreeZero_00]
    refine TensorProduct.inductionOn (Δ a) (fun b₁ b₂ ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]
    rw [TensorProduct.congr_tmul, LinearMap.lTensor_tmul, hslice0, LinearMap.lTensor_tmul]
    have hb₂ : (e₀ b₂).1 = b₂ := degreeZeroGrading_proj_zero_coe k A b₂
    rw [hb₂]
    exact TensorProduct.inductionOn (Δ b₂)
      (fun d₁ d₂ ↦ by rw [TensorProduct.congr_tmul, TensorProduct.assoc_symm_tmul,
        TensorProduct.assoc_symm_tmul]; rfl)
      fun u v hu hv ↦ by simp only [map_add, TensorProduct.tmul_add, hu, hv]
  have hS12 : ∀ (hfin : IsDegreeFiniteComul G Δhat) (a : A),
      completedSwap12 G (completedCoassocRight G Δhat hfin a) 0 0 0 =
        e₃ ((TensorProduct.comm k A A).rTensor A
          ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)))) := fun hfin a ↦ by
    rw [completedSwap12_apply, hR hfin a]
    refine TensorProduct.inductionOn ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)))
      (fun ab c ↦ TensorProduct.inductionOn ab
        (fun b₁ b₂ ↦ by
          rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, LinearEquiv.rTensor_tmul,
            TensorProduct.comm_tmul, LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul,
            TensorProduct.congr_tmul, TensorProduct.congr_tmul])
        fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv])
      fun u v hu hv ↦ by simp only [map_add, hu, hv]
  refine ⟨fun ⟨hfin, hco⟩ a ↦ e₃.injective ?_, fun hA ↦ ?_⟩
  · have h0 := congrFun (congrFun (congrFun (hco a) 0) 0) 0
    change completedCoassocLeft G Δhat hfin a 0 0 0 + completedCoassocRight G Δhat hfin a 0 0 0 +
      completedSwap12 G (completedCoassocRight G Δhat hfin a) 0 0 0 = 0 at h0
    rw [hL hfin a, hR hfin a, hS12 hfin a, ← map_add, ← map_add] at h0; rwa [map_zero]
  · refine ⟨IsDegreeFiniteComul.of_finiteDimensional G Δhat, fun a ↦
      completedTensor3_degreeZero_ext ?_⟩
    let hfin := IsDegreeFiniteComul.of_finiteDimensional G Δhat
    change completedCoassocLeft G Δhat hfin a 0 0 0 + completedCoassocRight G Δhat hfin a 0 0 0 +
      completedSwap12 G (completedCoassocRight G Δhat hfin a) 0 0 0 = 0
    rw [hL hfin a, hR hfin a, hS12 hfin a, ← map_add, ← map_add, hA a, map_zero]

private theorem bialgExpr₁_map_eq {R B : Type*} [CommRing R] [AntiLeibnizRing B]
    [AntiLeibnizAlgebra R B] (Δ : B →ₗ[R] B ⊗[R] B) (a₁ a₂ : B) :
    Δ (a₁ * a₂) +
      (TensorProduct.map LinearMap.id (rightMul R B a₂) (Δ a₁ - TensorProduct.comm R B B (Δ a₁)) +
        TensorProduct.map (leftMul R B a₂ - rightMul R B a₂) LinearMap.id
          (Δ a₁ - TensorProduct.comm R B B (Δ a₁))) +
      (TensorProduct.map LinearMap.id (leftMul R B a₁) (Δ a₂) +
        TensorProduct.map (leftMul R B a₁) LinearMap.id (Δ a₂)) =
      bialgExpr₁ Δ a₁ a₂ := by
  have h₁ : TensorProduct.map LinearMap.id (rightMul R B a₂) +
      TensorProduct.map (leftMul R B a₂ - rightMul R B a₂) LinearMap.id =
      (rightMul R B a₂).lTensor B - (rightMul R B a₂).rTensor B +
        (leftMul R B a₂).rTensor B := TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.sub_tmul]
    abel
  have h₂ : TensorProduct.map LinearMap.id (leftMul R B a₁) +
      TensorProduct.map (leftMul R B a₁) LinearMap.id =
      (leftMul R B a₁).lTensor B + (leftMul R B a₁).rTensor B := rfl
  rw [← LinearMap.add_apply, h₁, ← LinearMap.add_apply, h₂]; rfl

/-- When $A = A_0$ is finite-dimensional and concentrated in degree $0$, $(A, \cdot, \Delta)$
forms a completed anti-Leibniz bialgebra under `embedCompletedTensor2` if and only if
$(A, \cdot, \Delta)$ is an ordinary anti-Leibniz bialgebra. -/
theorem isCompletedAntiLeibnizBialgebra_degreeZero_iff [AntiLeibnizRing A]
    [AntiLeibnizAlgebra k A] [FiniteDimensional k A] (Δ : A →ₗ[k] A ⊗[k] A) :
    IsCompletedAntiLeibnizBialgebra (degreeZeroGrading k A)
      (isGradedMul_degreeZeroGrading k A)
      ((embedCompletedTensor2 (degreeZeroGrading k A) (degreeZeroGrading k A)).comp Δ) ↔
      IsAntiLeibnizBialgebra Δ := by
  let G := degreeZeroGrading k A; let hG := isGradedMul_degreeZeroGrading k A
  let E := embedCompletedTensor2 G G
  have hexpr₂ : ∀ a₁ a₂ : A,
      completedBialgExpr₂ G hG (E.comp Δ) a₁ a₂ = E (bialgExpr₂ Δ a₁ a₂) := fun a₁ a₂ ↦ by
    unfold completedBialgExpr₂; dsimp only [LinearMap.comp_apply]
    rw [completedMap_embed_degreeZero, completedMap_embed_degreeZero,
      completedSwap_embed_degreeZero, ← map_sub]; rfl
  have hexpr₁ : ∀ a₁ a₂ : A,
      completedBialgExpr₁ G hG (E.comp Δ) a₁ a₂ = E (bialgExpr₁ Δ a₁ a₂) := fun a₁ a₂ ↦ by
    unfold completedBialgExpr₁; dsimp only [LinearMap.comp_apply]
    rw [completedSwap_embed_degreeZero, ← map_sub,
      completedMap_embed_degreeZero, completedMap_embed_degreeZero,
      completedMap_embed_degreeZero, completedMap_embed_degreeZero,
      ← map_add, ← map_add, ← map_add, ← map_add, bialgExpr₁_map_eq]
  rw [isCompletedAntiLeibnizBialgebra_iff, isCompletedAntiLeibnizCoalgebra_degreeZero_iff]
  refine ⟨fun ⟨_, hco, h1, h2⟩ ↦ ⟨hco, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩,
    fun ⟨hco, h1, h2⟩ ↦ ⟨inferInstance, hco, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩⟩
  · exact embedCompletedTensor2_degreeZero_injective
      ((hexpr₁ a₁ a₂).symm.trans (h1 a₁ a₂) |>.trans E.map_zero.symm)
  · exact embedCompletedTensor2_degreeZero_injective
      ((hexpr₂ a₁ a₂).symm.trans (h2 a₁ a₂) |>.trans E.map_zero.symm)
  · rw [hexpr₁, h1, map_zero]
  · rw [hexpr₂, h2, map_zero]

end DegreeZeroBialgebra

/-! ### Dual quadratic compatibility and affinization of anti-Leibniz bialgebras -/

section AffineBialgebra
variable {k : Type*} [Field k]

section DualCompatibility
variable {C : Type*} [NonUnitalCommRing C] [Module k C] [IsScalarTower k C C] [SMulCommClass k C C]

private theorem rightMul_eq_leftMul_comm (c : C) :
    rightMul k C c = leftMul k C c :=
  LinearMap.ext fun d ↦ mul_comm d c

private theorem completedPair2_tmul_of_mem' (Q : QuadraticZGradedCommAlgebra k C)
    (X : CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace) {i j p q : ℤ}
    (hi : -p - Q.shift = i) (hj : -q - Q.shift = j) {c₁ c₂ : C}
    (hc₁ : c₁ ∈ Q.piece p) (hc₂ : c₂ ∈ Q.piece q) :
    completedPair2 Q X (c₁ ⊗ₜ[k] c₂) =
      dualPair2Form (pieceForm Q i p) (pieceForm Q j q) (X i j) (⟨c₁, hc₁⟩ ⊗ₜ[k] ⟨c₂, hc₂⟩) := by
  subst hi; subst hj; exact completedPair2_tmul_of_mem Q X hc₁ hc₂

private theorem completedSwap_quadraticDualComul (Q : QuadraticZGradedCommAlgebra k C) (c : C) :
    completedSwap Q.toZGradedSpace (quadraticDualComul Q c) = quadraticDualComul Q c := by
  obtain ⟨_, hcocomm, _⟩ := (isCompletedCocommCoalgebra_iff Q.toZGradedSpace
    (quadraticDualComul Q)).mp (isCompletedCocommCoalgebra_of_completedPair2 Q
      (quadraticDualComul Q) (completedPair2_quadraticDualComul Q))
  exact hcocomm c

/-- Dual compatibility $(\mathfrak{l}_C(c)\,\hat{\otimes}\,\mathrm{id})\bar{\Delta}(c') =
\bar{\Delta}(c c')$ for the canonical dual completed coproduct of a quadratic $\mathbb{Z}$-graded
commutative algebra. -/
theorem completedMap_leftMul_dualComul (Q : QuadraticZGradedCommAlgebra k C) (c c' : C)
    (hc : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace (leftMul k C c))
    (hid : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace LinearMap.id) :
    completedMap (leftMul k C c) hc LinearMap.id hid (quadraticDualComul Q c') =
      quadraticDualComul Q (c * c') := by
  have hSv : ∀ (q' j : ℤ),
      mapSlice Q.toZGradedSpace Q.toZGradedSpace LinearMap.id j q' ≠ 0 →
        j ∈ ({q'} : Finset ℤ) := fun q' j hj ↦ Finset.mem_singleton.mpr <| by
    by_contra hne
    exact hj <| LinearMap.ext fun z ↦ by
      rw [mapSlice_apply, LinearMap.id_apply, LinearMap.zero_apply]
      exact Q.proj_coe_ne hne z
  induction c using Q.induction_on with
  | h0 =>
    rw [zero_mul, map_zero (quadraticDualComul Q)]
    funext i' j'
    have hSu : ∀ i : ℤ,
        mapSlice Q.toZGradedSpace Q.toZGradedSpace (leftMul k C 0) i i' ≠ 0 →
          i ∈ (∅ : Finset ℤ) := fun i hi ↦ False.elim <| hi <| LinearMap.ext fun z ↦ by
      rw [mapSlice_apply, leftMul_apply, zero_mul, map_zero, LinearMap.zero_apply]
    rw [completedMap_apply_eq_sum _ hc _ hid _ i' j' hSu (hSv j'), Finset.sum_empty]
    rfl
  | hadd u v hu hv =>
    let hu_fin := Q.mul_mem.hasDegreeFinitePreimage_leftMul u
    let hv_fin := Q.mul_mem.hasDegreeFinitePreimage_leftMul v
    rw [completedMap_eq_add_left (map_add (leftMul k C) u v) hc hu_fin hv_fin hid
      (quadraticDualComul Q c'), hu hu_fin, hv hv_fin, add_mul, map_add]
  | hhom d c₀ =>
    refine sub_eq_zero.mp <| eq_zero_of_completedPair2_eq_zero Q fun x y ↦ ?_
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    induction x using Q.induction_on with
    | h0 => simp
    | hadd x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
    | hhom p x₀ =>
      induction y using Q.induction_on with
      | h0 => simp
      | hadd y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hy₁, hy₂]
      | hhom q y₀ =>
        let p' : ℤ := -p - Q.shift
        let q' : ℤ := -q - Q.shift
        have hSu : ∀ i : ℤ,
            mapSlice Q.toZGradedSpace Q.toZGradedSpace (leftMul k C c₀.1) i p' ≠ 0 →
              i ∈ ({p' - d} : Finset ℤ) := fun i hi ↦ Finset.mem_singleton.mpr <| by
          by_contra hne
          exact hi <| LinearMap.ext fun z ↦ by
            rw [mapSlice_apply, leftMul_apply, LinearMap.zero_apply]
            exact Q.proj_coe_ne (by omega) ⟨c₀.1 * z.1, Q.mul_mem c₀.2 z.2⟩
        have hid_q : mapSlice Q.toZGradedSpace Q.toZGradedSpace LinearMap.id q' q' =
            LinearMap.id := LinearMap.ext fun z ↦ by
          rw [mapSlice_apply, LinearMap.id_apply, LinearMap.id_apply]
          exact Q.proj_coe_same q' z
        rw [completedPair2_tmul_of_mem' Q _ rfl rfl x₀.2 y₀.2,
          completedMap_apply_eq_sum _ hc _ hid _ p' q' hSu (hSv q'),
          Finset.sum_singleton, Finset.sum_singleton, hid_q]
        have hstep : ∀ w : Q.piece (p' - d) ⊗[k] Q.piece q',
            dualPair2Form (pieceForm Q p' p) (pieceForm Q q' q)
              (TensorProduct.map
                (mapSlice Q.toZGradedSpace Q.toZGradedSpace (leftMul k C c₀.1) (p' - d) p')
                LinearMap.id w) (x₀ ⊗ₜ[k] y₀) =
              dualPair2Form (pieceForm Q (p' - d) (d + p)) (pieceForm Q q' q) w
                (⟨c₀.1 * x₀.1, Q.mul_mem c₀.2 x₀.2⟩ ⊗ₜ[k] y₀) := fun w ↦
          TensorProduct.inductionOn w
            (fun u v ↦ by
              have hm : c₀.1 * u.1 ∈ Q.piece p' := by
                have h1 := Q.mul_mem c₀.2 u.2
                rwa [show d + (p' - d) = p' by omega] at h1
              have hproj : (Q.proj p' (c₀.1 * u.1)).1 = c₀.1 * u.1 :=
                congrArg Subtype.val (Q.proj_coe_same p' ⟨c₀.1 * u.1, hm⟩)
              rw [TensorProduct.map_tmul, LinearMap.id_apply, dualPair2Form_tmul,
                dualPair2Form_tmul, pieceForm_apply, pieceForm_apply, pieceForm_apply,
                mapSlice_apply, leftMul_apply, hproj, mul_comm c₀.1 u.1, Q.form_inv])
            fun u₁ u₂ hu₁ hu₂ ↦ by simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
        rw [hstep,
          ← completedPair2_tmul_of_mem' Q (quadraticDualComul Q c') (by dsimp [p']; omega) rfl
            (Q.mul_mem c₀.2 x₀.2) y₀.2,
          completedPair2_quadraticDualComul, completedPair2_quadraticDualComul, mul_assoc,
          ← Q.form_inv, mul_comm c' c₀.1]

/-- Dual compatibility $(\mathfrak{r}_C(c)\,\hat{\otimes}\,\mathrm{id})\bar{\Delta}(c') =
\bar{\Delta}(c' c)$. -/
theorem completedMap_rightMul_dualComul (Q : QuadraticZGradedCommAlgebra k C) (c c' : C)
    (hc : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace (rightMul k C c))
    (hid : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace LinearMap.id) :
    completedMap (rightMul k C c) hc LinearMap.id hid (quadraticDualComul Q c') =
      quadraticDualComul Q (c' * c) := by
  let hc' := Q.mul_mem.hasDegreeFinitePreimage_leftMul c
  rw [LinearMap.congr_fun (completedMap_congr (rightMul_eq_leftMul_comm c) hc hc' rfl hid hid)
    (quadraticDualComul Q c'), completedMap_leftMul_dualComul Q c c' hc' hid, mul_comm]

/-- Dual compatibility $(\mathrm{id}\,\hat{\otimes}\,\mathfrak{l}_C(c))\bar{\Delta}(c') =
\bar{\Delta}(c c')$. -/
theorem completedMap_id_leftMul_dualComul (Q : QuadraticZGradedCommAlgebra k C) (c c' : C)
    (hid : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace LinearMap.id)
    (hc : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace (leftMul k C c)) :
    completedMap LinearMap.id hid (leftMul k C c) hc (quadraticDualComul Q c') =
      quadraticDualComul Q (c * c') := by
  apply (completedSwap Q.toZGradedSpace).injective
  rw [completedSwap_completedMap, completedSwap_quadraticDualComul Q c',
    completedMap_leftMul_dualComul Q c c' hc hid, completedSwap_quadraticDualComul Q (c * c')]

/-- Dual compatibility $(\mathrm{id}\,\hat{\otimes}\,\mathfrak{r}_C(c))\bar{\Delta}(c') =
\bar{\Delta}(c' c)$. -/
theorem completedMap_id_rightMul_dualComul (Q : QuadraticZGradedCommAlgebra k C) (c c' : C)
    (hid : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace LinearMap.id)
    (hc : HasDegreeFinitePreimage Q.toZGradedSpace Q.toZGradedSpace (rightMul k C c)) :
    completedMap LinearMap.id hid (rightMul k C c) hc (quadraticDualComul Q c') =
      quadraticDualComul Q (c' * c) := by
  let hc' := Q.mul_mem.hasDegreeFinitePreimage_leftMul c
  rw [LinearMap.congr_fun (completedMap_congr rfl hid hid (rightMul_eq_leftMul_comm c) hc hc')
    (quadraticDualComul Q c'), completedMap_id_leftMul_dualComul Q c c' hid hc', mul_comm]

end DualCompatibility

section AffineTheorem
variable {A C : Type*} [AntiLeibnizRing A] [AntiLeibnizAlgebra k A] [FiniteDimensional k A]
  [NonUnitalCommRing C] [Module k C] [IsScalarTower k C C] [SMulCommClass k C C]

omit [FiniteDimensional k A] in
private theorem affineMap_id_eq :
    affineMap (LinearMap.id : A →ₗ[k] A) (LinearMap.id : C →ₗ[k] C) = LinearMap.id :=
  LinearMap.ext fun z ↦
    affineAlg_inductionOn (P := fun z ↦ affineMap (LinearMap.id : A →ₗ[k] A)
      (LinearMap.id : C →ₗ[k] C) z = LinearMap.id z) z (fun _ _ ↦ rfl)
      fun _ _ hx hy ↦ by rw [map_add, hx, hy]; rfl

omit [FiniteDimensional k A] in
private theorem affineMap_sub_left (φ₁ φ₂ : A →ₗ[k] A) (ψ : C →ₗ[k] C) :
    affineMap (φ₁ - φ₂) ψ = affineMap φ₁ ψ - affineMap φ₂ ψ :=
  LinearMap.ext fun z ↦
    affineAlg_inductionOn (P := fun z ↦ affineMap (φ₁ - φ₂) ψ z =
      (affineMap φ₁ ψ - affineMap φ₂ ψ) z) z
      (fun a c ↦ by
        rw [affineMap_affineTmul, LinearMap.sub_apply, LinearMap.sub_apply, affineMap_affineTmul,
          affineMap_affineTmul, sub_eq_add_neg, sub_eq_add_neg, affineTmul_add_left,
          ← neg_one_smul k (φ₂ a), affineTmul_smul_left, neg_one_smul])
      fun u v hu hv ↦ by rw [map_add, map_add, hu, hv, LinearMap.sub_apply]

private theorem completedBullet2_sub_left (GC : ZGradedSpace k C) (t₁ t₂ : A ⊗[k] A)
    (X : CompletedTensor2 GC GC) :
    completedBullet2 A GC (t₁ - t₂) X = completedBullet2 A GC t₁ X - completedBullet2 A GC t₂ X :=
  by rw [map_sub, LinearMap.sub_apply]

private theorem completedBullet2_add_left (GC : ZGradedSpace k C) (t₁ t₂ : A ⊗[k] A)
    (X : CompletedTensor2 GC GC) :
    completedBullet2 A GC (t₁ + t₂) X = completedBullet2 A GC t₁ X + completedBullet2 A GC t₂ X :=
  by rw [map_add, LinearMap.add_apply]

private theorem completedMap_eq_affineMap_bullet2 {GC : ZGradedSpace k C}
    {f g : AffineAlg k A C →ₗ[k] AffineAlg k A C} {φ₁ φ₂ : A →ₗ[k] A} {ψ₁ ψ₂ : C →ₗ[k] C}
    (hf : f = affineMap φ₁ ψ₁) (hg : g = affineMap φ₂ ψ₂)
    (hff : HasDegreeFinitePreimage (affineGrading A GC) (affineGrading A GC) f)
    (hgg : HasDegreeFinitePreimage (affineGrading A GC) (affineGrading A GC) g)
    (hψ₁ : HasDegreeFinitePreimage GC GC ψ₁) (hψ₂ : HasDegreeFinitePreimage GC GC ψ₂)
    (u : A ⊗[k] A) (X : CompletedTensor2 GC GC) :
    completedMap f hff g hgg (completedBullet2 A GC u X) =
      completedBullet2 A GC (TensorProduct.map φ₁ φ₂ u) (completedMap ψ₁ hψ₁ ψ₂ hψ₂ X) := by
  rw [LinearMap.congr_fun (completedMap_congr hf hff (hasDegreeFinitePreimage_affineMap φ₁ hψ₁)
    hg hgg (hasDegreeFinitePreimage_affineMap φ₂ hψ₂)) _,
    completedMap_affineMap_bullet2 φ₁ φ₂ hψ₁ hψ₂]

/-- Factorization of `completedBialgExpr₂` on pure affine tensors:
$\mathrm{expr}_2(a \otimes c, a' \otimes c') =
\mathrm{expr}_2(a, a') \bullet \bar{\Delta}(c c')$. -/
theorem completedBialgExpr₂_affineTmul (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C) :
    completedBialgExpr₂ (affineGrading A Q.toZGradedSpace)
        (isGradedMul_affineGrading A Q.toZGradedSpace Q.mul_mem)
        (affineCompletedComul Δ (quadraticDualComul Q))
        (affineTmul k a c) (affineTmul k a' c') =
      completedBullet2 A Q.toZGradedSpace (bialgExpr₂ Δ a a')
        (quadraticDualComul Q (c * c')) := by
  let GC := Q.toZGradedSpace; let hGA := isGradedMul_affineGrading A GC Q.mul_mem
  let hidGA := HasDegreeFinitePreimage.id (affineGrading A GC)
  let hrGA := hGA.hasDegreeFinitePreimage_rightMul (affineTmul k a c)
  let hrGA' := hGA.hasDegreeFinitePreimage_rightMul (affineTmul k a' c')
  let hidC := HasDegreeFinitePreimage.id GC
  let hrC := Q.mul_mem.hasDegreeFinitePreimage_rightMul c
  let hrC' := Q.mul_mem.hasDegreeFinitePreimage_rightMul c'
  have t1 : completedMap (rightMul k (AffineAlg k A C) (affineTmul k a c)) hrGA
      LinearMap.id hidGA (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a' c')) =
      completedBullet2 A GC (TensorProduct.map (rightMul k A a) LinearMap.id (Δ a'))
        (quadraticDualComul Q (c * c')) := by
    rw [affineCompletedComul_affineTmul,
      completedMap_eq_affineMap_bullet2 (rightMul_affineTmul_eq a c) affineMap_id_eq.symm
        hrGA hidGA hrC hidC,
      completedMap_rightMul_dualComul Q c c' hrC hidC, mul_comm c' c]
  have t2 : completedSwap (affineGrading A GC)
      (completedMap (rightMul k (AffineAlg k A C) (affineTmul k a' c')) hrGA'
        LinearMap.id hidGA (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c))) =
      completedBullet2 A GC
        (TensorProduct.comm k A A (TensorProduct.map (rightMul k A a') LinearMap.id (Δ a)))
        (quadraticDualComul Q (c * c')) := by
    rw [affineCompletedComul_affineTmul,
      completedMap_eq_affineMap_bullet2 (rightMul_affineTmul_eq a' c') affineMap_id_eq.symm
        hrGA' hidGA hrC' hidC,
      completedMap_rightMul_dualComul Q c' c hrC' hidC,
      completedSwap_bullet2, completedSwap_quadraticDualComul Q (c * c')]
  exact (congrArg₂ (· - ·) t1 t2).trans (completedBullet2_sub_left GC _ _ _).symm

private theorem completedBialgExpr₁_term2 (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C)
    (hid : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) LinearMap.id)
    (hr : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) (rightMul k (AffineAlg k A C) (affineTmul k a' c'))) :
    completedMap LinearMap.id hid (rightMul k (AffineAlg k A C) (affineTmul k a' c')) hr
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c) -
          completedSwap (affineGrading A Q.toZGradedSpace)
            (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c))) =
      completedBullet2 A Q.toZGradedSpace
        (TensorProduct.map LinearMap.id (rightMul k A a') (Δ a - TensorProduct.comm k A A (Δ a)))
        (quadraticDualComul Q (c * c')) := by
  let GC := Q.toZGradedSpace
  have hd₁ : affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c) -
      completedSwap (affineGrading A GC)
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c)) =
      completedBullet2 A GC (Δ a - TensorProduct.comm k A A (Δ a)) (quadraticDualComul Q c) := by
    rw [affineCompletedComul_affineTmul, completedSwap_bullet2,
      completedSwap_quadraticDualComul Q c, ← completedBullet2_sub_left]
  let hidC := HasDegreeFinitePreimage.id GC
  let hrC' := Q.mul_mem.hasDegreeFinitePreimage_rightMul c'
  rw [hd₁, completedMap_eq_affineMap_bullet2 affineMap_id_eq.symm (rightMul_affineTmul_eq a' c')
    hid hr hidC hrC', completedMap_id_rightMul_dualComul Q c' c hidC hrC']

private theorem completedBialgExpr₁_term3 (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C)
    (hlr : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace)
      (leftMul k (AffineAlg k A C) (affineTmul k a' c') -
        rightMul k (AffineAlg k A C) (affineTmul k a' c')))
    (hid : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) LinearMap.id) :
    completedMap
        (leftMul k (AffineAlg k A C) (affineTmul k a' c') -
          rightMul k (AffineAlg k A C) (affineTmul k a' c'))
        hlr LinearMap.id hid
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c) -
          completedSwap (affineGrading A Q.toZGradedSpace)
            (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c))) =
      completedBullet2 A Q.toZGradedSpace
        (TensorProduct.map (leftMul k A a' - rightMul k A a') LinearMap.id
          (Δ a - TensorProduct.comm k A A (Δ a)))
        (quadraticDualComul Q (c * c')) := by
  let GC := Q.toZGradedSpace
  have hd₁ : affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c) -
      completedSwap (affineGrading A GC)
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a c)) =
      completedBullet2 A GC (Δ a - TensorProduct.comm k A A (Δ a)) (quadraticDualComul Q c) := by
    rw [affineCompletedComul_affineTmul, completedSwap_bullet2,
      completedSwap_quadraticDualComul Q c, ← completedBullet2_sub_left]
  have hlr_eq : leftMul k (AffineAlg k A C) (affineTmul k a' c') -
      rightMul k (AffineAlg k A C) (affineTmul k a' c') =
      affineMap (leftMul k A a' - rightMul k A a') (leftMul k C c') := by
    rw [leftMul_affineTmul_eq, rightMul_affineTmul_eq, rightMul_eq_leftMul_comm c',
      affineMap_sub_left]
  let hidC := HasDegreeFinitePreimage.id GC
  let hlC' := Q.mul_mem.hasDegreeFinitePreimage_leftMul c'
  rw [hd₁, completedMap_eq_affineMap_bullet2 hlr_eq affineMap_id_eq.symm
    hlr hid hlC' hidC, completedMap_leftMul_dualComul Q c' c hlC' hidC, mul_comm c' c]

private theorem completedBialgExpr₁_term4 (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C)
    (hid : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) LinearMap.id)
    (hl : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) (leftMul k (AffineAlg k A C) (affineTmul k a c))) :
    completedMap LinearMap.id hid (leftMul k (AffineAlg k A C) (affineTmul k a c)) hl
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a' c')) =
      completedBullet2 A Q.toZGradedSpace (TensorProduct.map LinearMap.id (leftMul k A a) (Δ a'))
        (quadraticDualComul Q (c * c')) := by
  let hidC := HasDegreeFinitePreimage.id Q.toZGradedSpace
  let hlC := Q.mul_mem.hasDegreeFinitePreimage_leftMul c
  rw [affineCompletedComul_affineTmul,
    completedMap_eq_affineMap_bullet2 affineMap_id_eq.symm (leftMul_affineTmul_eq a c)
      hid hl hidC hlC, completedMap_id_leftMul_dualComul Q c c' hidC hlC]

private theorem completedBialgExpr₁_term5 (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C)
    (hl : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) (leftMul k (AffineAlg k A C) (affineTmul k a c)))
    (hid : HasDegreeFinitePreimage (affineGrading A Q.toZGradedSpace)
      (affineGrading A Q.toZGradedSpace) LinearMap.id) :
    completedMap (leftMul k (AffineAlg k A C) (affineTmul k a c)) hl LinearMap.id hid
        (affineCompletedComul Δ (quadraticDualComul Q) (affineTmul k a' c')) =
      completedBullet2 A Q.toZGradedSpace (TensorProduct.map (leftMul k A a) LinearMap.id (Δ a'))
        (quadraticDualComul Q (c * c')) := by
  let hidC := HasDegreeFinitePreimage.id Q.toZGradedSpace
  let hlC := Q.mul_mem.hasDegreeFinitePreimage_leftMul c
  rw [affineCompletedComul_affineTmul,
    completedMap_eq_affineMap_bullet2 (leftMul_affineTmul_eq a c) affineMap_id_eq.symm
      hl hid hlC hidC, completedMap_leftMul_dualComul Q c c' hlC hidC]

/-- Factorization of `completedBialgExpr₁` on pure affine tensors:
$\mathrm{expr}_1(a \otimes c, a' \otimes c') =
\mathrm{expr}_1(a, a') \bullet \bar{\Delta}(c c')$. -/
theorem completedBialgExpr₁_affineTmul (Δ : A →ₗ[k] A ⊗[k] A)
    (Q : QuadraticZGradedCommAlgebra k C) (a a' : A) (c c' : C) :
    completedBialgExpr₁ (affineGrading A Q.toZGradedSpace)
        (isGradedMul_affineGrading A Q.toZGradedSpace Q.mul_mem)
        (affineCompletedComul Δ (quadraticDualComul Q))
        (affineTmul k a c) (affineTmul k a' c') =
      completedBullet2 A Q.toZGradedSpace (bialgExpr₁ Δ a a')
        (quadraticDualComul Q (c * c')) := by
  unfold completedBialgExpr₁
  rw [affineTmul_mul, affineCompletedComul_affineTmul,
    completedBialgExpr₁_term2 Δ Q a a' c c', completedBialgExpr₁_term3 Δ Q a a' c c',
    completedBialgExpr₁_term4 Δ Q a a' c c', completedBialgExpr₁_term5 Δ Q a a' c c']
  simp only [← completedBullet2_add_left]
  rw [← bialgExpr₁_map_eq]

/-- Affinization of a finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$ by a
quadratic $\mathbb{Z}$-graded commutative algebra $(C, \varpi)$ yields a completed anti-Leibniz
bialgebra $(A \otimes_k C, \diamond, \hat{\Delta})$. -/
theorem isCompletedAntiLeibnizBialgebra_affine {Δ : A →ₗ[k] A ⊗[k] A}
    (hA : IsAntiLeibnizBialgebra Δ) (Q : QuadraticZGradedCommAlgebra k C) :
    IsCompletedAntiLeibnizBialgebra (affineGrading A Q.toZGradedSpace)
      (isGradedMul_affineGrading A Q.toZGradedSpace Q.mul_mem)
      (affineCompletedComul Δ (quadraticDualComul Q)) := by
  rcases hA with ⟨hco, h1, h2⟩
  have hC : IsCompletedCocommCoalgebra Q.toZGradedSpace (quadraticDualComul Q) :=
    isCompletedCocommCoalgebra_of_completedPair2 Q (quadraticDualComul Q)
      (completedPair2_quadraticDualComul Q)
  refine ⟨inferInstance, isCompletedAntiLeibnizCoalgebra_affine hco hC, fun z₁ z₂ ↦ ?_,
    fun z₁ z₂ ↦ ?_⟩
  · induction z₁ using affineAlg_inductionOn with
    | hadd u v hu hv => rw [completedBialgExpr₁_add_left, hu, hv, add_zero]
    | htmul a c =>
      induction z₂ using affineAlg_inductionOn with
      | hadd u v hu hv => rw [completedBialgExpr₁_add_right, hu, hv, add_zero]
      | htmul a' c' => rw [completedBialgExpr₁_affineTmul, h1, map_zero, LinearMap.zero_apply]
  · induction z₁ using affineAlg_inductionOn with
    | hadd u v hu hv => rw [completedBialgExpr₂_add_left, hu, hv, add_zero]
    | htmul a c =>
      induction z₂ using affineAlg_inductionOn with
      | hadd u v hu hv => rw [completedBialgExpr₂_add_right, hu, hv, add_zero]
      | htmul a' c' => rw [completedBialgExpr₂_affineTmul, h2, map_zero, LinearMap.zero_apply]

/-- Canonical bundled affine completed anti-Leibniz bialgebra obtained from $(A, \cdot, \Delta)$
and a quadratic $\mathbb{Z}$-graded commutative algebra $(C, \varpi)$. -/
@[expose] noncomputable def affineCompletedAntiLeibnizBialgebra {Δ : A →ₗ[k] A ⊗[k] A}
    (hA : IsAntiLeibnizBialgebra Δ) (Q : QuadraticZGradedCommAlgebra k C) :
    CompletedAntiLeibnizBialgebra k (AffineAlg k A C) where
  toZGradedAntiLeibnizAlgebra := affineZGradedAntiLeibnizAlgebra Q.toZGradedCommAlgebra
  comul := affineCompletedComul Δ (quadraticDualComul Q)
  degree_finite := ((isCompletedAntiLeibnizCoalgebra_iff _ _).mp
    ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
      (isCompletedAntiLeibnizBialgebra_affine hA Q)).2.1).choose
  coanti_leibniz := ((isCompletedAntiLeibnizCoalgebra_iff _ _).mp
    ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
      (isCompletedAntiLeibnizBialgebra_affine hA Q)).2.1).choose_spec
  compat₁ := ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
    (isCompletedAntiLeibnizBialgebra_affine hA Q)).2.2.1
  compat₂ := ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
    (isCompletedAntiLeibnizBialgebra_affine hA Q)).2.2.2

/-- Over the quadratic $\mathbb{Z}$-graded Laurent polynomial algebra
$(k[\mathbb{t}, \mathbb{t}^{-1}], \varpi)$, the affine triple
$(A \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}], \diamond, \hat{\Delta})$ is a completed anti-Leibniz
bialgebra if and only if $(A, \cdot, \Delta)$ is an anti-Leibniz bialgebra. -/
theorem isCompletedAntiLeibnizBialgebra_affine_laurent_iff (Δ : A →ₗ[k] A ⊗[k] A) :
    IsCompletedAntiLeibnizBialgebra (affineGrading A (laurentGrading k))
      (isGradedMul_affineGrading A (laurentGrading k) (laurentZGradedCommAlgebra k).mul_mem)
      (affineCompletedComul Δ (laurentComul k)) ↔ IsAntiLeibnizBialgebra Δ := by
  let Q := laurentQuadraticZGradedCommAlgebra k
  have hQ_eq : laurentComul k = quadraticDualComul Q := laurentComul_eq_quadraticDualComul k
  refine ⟨fun ⟨_, hco, h1, h2⟩ ↦ ⟨(isCompletedAntiLeibnizCoalgebra_affine_laurent_iff Δ).mp hco,
    fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_⟩, fun hA ↦ ?_⟩
  · apply eq_zero_of_completedBullet2_laurent_zero
    have hfac := completedBialgExpr₁_affineTmul (A := A) Δ Q a₁ a₂ 1 1
    rw [mul_one, ← hQ_eq] at hfac
    exact hfac.symm.trans (h1 (affineTmul k a₁ 1) (affineTmul k a₂ 1))
  · apply eq_zero_of_completedBullet2_laurent_zero
    have hfac := completedBialgExpr₂_affineTmul (A := A) Δ Q a₁ a₂ 1 1
    rw [mul_one, ← hQ_eq] at hfac
    exact hfac.symm.trans (h2 (affineTmul k a₁ 1) (affineTmul k a₂ 1))
  · have h := isCompletedAntiLeibnizBialgebra_affine hA Q; rwa [← hQ_eq] at h

/-- Canonical bundled Laurent-polynomial affine completed anti-Leibniz bialgebra
$(A \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}], \diamond, \hat{\Delta})$ with `laurentComul`. -/
@[expose] noncomputable def laurentAffineCompletedAntiLeibnizBialgebra {Δ : A →ₗ[k] A ⊗[k] A}
    (hA : IsAntiLeibnizBialgebra Δ) :
    CompletedAntiLeibnizBialgebra k (AffineAlg k A (LaurentPolynomial k)) where
  toZGradedAntiLeibnizAlgebra := affineZGradedAntiLeibnizAlgebra (laurentZGradedCommAlgebra k)
  comul := affineCompletedComul Δ (laurentComul k)
  degree_finite := ((isCompletedAntiLeibnizCoalgebra_iff _ _).mp
    ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
      ((isCompletedAntiLeibnizBialgebra_affine_laurent_iff Δ).mpr hA)).2.1).choose
  coanti_leibniz := ((isCompletedAntiLeibnizCoalgebra_iff _ _).mp
    ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
      ((isCompletedAntiLeibnizBialgebra_affine_laurent_iff Δ).mpr hA)).2.1).choose_spec
  compat₁ := ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
    ((isCompletedAntiLeibnizBialgebra_affine_laurent_iff Δ).mpr hA)).2.2.1
  compat₂ := ((isCompletedAntiLeibnizBialgebra_iff _ _ _).mp
    ((isCompletedAntiLeibnizBialgebra_affine_laurent_iff Δ).mpr hA)).2.2.2

end AffineTheorem

end AffineBialgebra

end Papers.arxiv_2412_20028
