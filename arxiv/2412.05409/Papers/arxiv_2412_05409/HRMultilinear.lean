module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Xavier Luciani, Sebastian
   Miron, Yassine Zniyed, "Multilinear Analysis of Quaternion Arrays: Theory and Computation",
   arXiv:2412.05409, https://arxiv.org/abs/2412.05409, DOI: https://doi.org/10.1137/24m1715532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2412_05409.Preliminaries

/-!
# $\mathbb{H}\mathbb{R}$-Multilinear Forms and Coordinate Quaternion Arrays

Formalization of Sections 3.1–3.2 ("The quaternion multilinearity issue" and "Quaternion tensors as
$\mathbb{H}\mathbb{R}$-multilinear forms") of J. Flamant, X. Luciani, S. Miron, and Y. Zniyed,
*"Multilinear Analysis of Quaternion Arrays: Theory and Computation"* (`arXiv:2412.05409`).

## Main declarations

* **Quaternion multilinearity obstruction**: `eq_zero_of_two_leftLinear`,
  `eq_zero_of_two_rightLinear`, `multilinearMap_quat_eq_zero`, `left_right_linear_compat`.
* **$\mathbb{H}\mathbb{R}$-multilinear forms and coordinate arrays**: `HRMultilinearForm`,
  `HRModeFamily`, `HRMultilinearForm.toRealMultilinearMap`, `QuatArray`, `rightStdBasis`,
  `HRMultilinearForm.toArray`, `HRMultilinearForm.ofArray`,
  `HRMultilinearForm.toArray_ofArray_stdBasis`, `HRMultilinearForm.equivQuatArray`,
  `HRMultilinearForm.toArray_changeOfBasis`, `HRMultilinearForm.toArray_basisChange`.

## Source correspondence

* `main.tex` (`\label{sec:quaternion_tensor_def}`):
  - `\label{sub:quaternion_multilinearity}`, `\label{eq:linearity1}`–`\label{eq:linearity3}`:
    `eq_zero_of_two_leftLinear`, `eq_zero_of_two_rightLinear`, `multilinearMap_quat_eq_zero`,
    `left_right_linear_compat`.
  - `\label{sub:HRmultilinearFunctionals}`, `\label{def:HRmultilinerity}`,
    `\label{eq:HRealMultiLin1}`–`\label{eq:HRealMultiLin3}`: `HRMultilinearForm`,
    `HRMultilinearForm.real_mul_comm`, `HRMultilinearForm.toRealMultilinearMap`.
  - `\label{def:quaternionTensor}`, `\label{eq:quaternionTensorDefcoeff}`,
    `\label{eq:changeBasisFirstMode}`–`\label{eq:basischangeExplicit}`: `QuatArray`,
    `HRMultilinearForm.toArray`, `HRMultilinearForm.ofArray`,
    `HRMultilinearForm.toArray_ofArray_stdBasis`, `HRMultilinearForm.equivQuatArray`,
    `HRMultilinearForm.toArray_changeOfBasis`, `HRMultilinearForm.toArray_basisChange`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2412_05409

/-! ### 1. The quaternion multilinearity obstruction -/

section MultilinearityObstruction

private lemma quat_commutator_ij_ne_zero :
    (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ - (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ ≠ 0 := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  norm_num at hk

/-- Any `ℍ[ℝ]`-valued tri-map that is left `ℍ[ℝ]`-linear in its first two arguments vanishes
identically, because left scalar extraction in the two orders forces `(i * j - j * i) * v = 0`
in the division ring `ℍ[ℝ]`. -/
theorem eq_zero_of_two_leftLinear {S₁ S₂ S₃ : Type*}
    [AddCommGroup S₁] [Module ℍ[ℝ] S₁] [AddCommGroup S₂] [Module ℍ[ℝ] S₂]
    (f : S₁ → S₂ → S₃ → ℍ[ℝ])
    (h₁ : ∀ (a b : ℍ[ℝ]) (x₁ y₁ : S₁) (x₂ : S₂) (x₃ : S₃),
      f (a • x₁ + b • y₁) x₂ x₃ = a * f x₁ x₂ x₃ + b * f y₁ x₂ x₃)
    (h₂ : ∀ (a b : ℍ[ℝ]) (x₁ : S₁) (x₂ y₂ : S₂) (x₃ : S₃),
      f x₁ (a • x₂ + b • y₂) x₃ = a * f x₁ x₂ x₃ + b * f x₁ y₂ x₃) :
    ∀ (x₁ : S₁) (x₂ : S₂) (x₃ : S₃), f x₁ x₂ x₃ = 0 := by
  intro x₁ x₂ x₃
  have hsmul₁ : ∀ (a : ℍ[ℝ]) (u₁ : S₁) (u₂ : S₂), f (a • u₁) u₂ x₃ = a * f u₁ u₂ x₃ := by
    intro a u₁ u₂; simpa using h₁ a 0 u₁ 0 u₂ x₃
  have hsmul₂ : ∀ (b : ℍ[ℝ]) (u₁ : S₁) (u₂ : S₂), f u₁ (b • u₂) x₃ = b * f u₁ u₂ x₃ := by
    intro b u₁ u₂; simpa using h₂ b 0 u₁ u₂ 0 x₃
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have heq : (qi * qj) * f x₁ x₂ x₃ = (qj * qi) * f x₁ x₂ x₃ := by
    calc (qi * qj) * f x₁ x₂ x₃
        = qi * (qj * f x₁ x₂ x₃) := mul_assoc qi qj _
      _ = f (qi • x₁) (qj • x₂) x₃ := by rw [← hsmul₂, ← hsmul₁]
      _ = qj * (qi * f x₁ x₂ x₃) := by rw [hsmul₂, hsmul₁]
      _ = (qj * qi) * f x₁ x₂ x₃ := (mul_assoc qj qi _).symm
  have hsub : (qi * qj - qj * qi) * f x₁ x₂ x₃ = 0 := by
    rw [sub_mul, sub_eq_zero]; exact heq
  exact (mul_eq_zero.mp hsub).resolve_left quat_commutator_ij_ne_zero

/-- Any `ℍ[ℝ]`-valued tri-map that is right `ℍ[ℝ]`-linear in its first two arguments vanishes
identically, by non-commutativity of `ℍ[ℝ]`. -/
theorem eq_zero_of_two_rightLinear {S₁ S₂ S₃ : Type*}
    [AddCommGroup S₁] [Module ℍ[ℝ]ᵐᵒᵖ S₁] [AddCommGroup S₂] [Module ℍ[ℝ]ᵐᵒᵖ S₂]
    (f : S₁ → S₂ → S₃ → ℍ[ℝ])
    (h₁ : ∀ (a b : ℍ[ℝ]) (x₁ y₁ : S₁) (x₂ : S₂) (x₃ : S₃),
      f (MulOpposite.op a • x₁ + MulOpposite.op b • y₁) x₂ x₃ =
        f x₁ x₂ x₃ * a + f y₁ x₂ x₃ * b)
    (h₂ : ∀ (a b : ℍ[ℝ]) (x₁ : S₁) (x₂ y₂ : S₂) (x₃ : S₃),
      f x₁ (MulOpposite.op a • x₂ + MulOpposite.op b • y₂) x₃ =
        f x₁ x₂ x₃ * a + f x₁ y₂ x₃ * b) :
    ∀ (x₁ : S₁) (x₂ : S₂) (x₃ : S₃), f x₁ x₂ x₃ = 0 := by
  intro x₁ x₂ x₃
  have hsmul₁ : ∀ (a : ℍ[ℝ]) (u₁ : S₁) (u₂ : S₂),
      f (MulOpposite.op a • u₁) u₂ x₃ = f u₁ u₂ x₃ * a := by
    intro a u₁ u₂; simpa using h₁ a 0 u₁ 0 u₂ x₃
  have hsmul₂ : ∀ (b : ℍ[ℝ]) (u₁ : S₁) (u₂ : S₂),
      f u₁ (MulOpposite.op b • u₂) x₃ = f u₁ u₂ x₃ * b := by
    intro b u₁ u₂; simpa using h₂ b 0 u₁ u₂ 0 x₃
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have heq : f x₁ x₂ x₃ * (qi * qj) = f x₁ x₂ x₃ * (qj * qi) := by
    calc f x₁ x₂ x₃ * (qi * qj)
        = f x₁ x₂ x₃ * qi * qj := (mul_assoc _ qi qj).symm
      _ = f (MulOpposite.op qi • x₁) (MulOpposite.op qj • x₂) x₃ := by rw [← hsmul₁, ← hsmul₂]
      _ = f x₁ x₂ x₃ * qj * qi := by rw [hsmul₁, hsmul₂]
      _ = f x₁ x₂ x₃ * (qj * qi) := mul_assoc _ qj qi
  have hsub : f x₁ x₂ x₃ * (qi * qj - qj * qi) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact heq
  exact (mul_eq_zero.mp hsub).resolve_right quat_commutator_ij_ne_zero

/-- Every left `ℍ[ℝ]`-multilinear map on an index type admitting two distinct modes `i ≠ j` is
identically zero. -/
theorem multilinearMap_quat_eq_zero {ι : Type*} {M : ι → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module ℍ[ℝ] (M k)]
    {i j : ι} (hij : i ≠ j) (f : MultilinearMap (RingHom.id ℍ[ℝ]) M ℍ[ℝ]) : f = 0 := by
  classical
  refine MultilinearMap.ext fun m ↦ ?_
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let m₁ := Function.update m i (qi • m i)
  let m₂ := Function.update m j (qj • m j)
  have heq₁ : f (Function.update m₁ j (qj • m j)) = (qj * qi) * f m := by
    have hj : m j = m₁ j := (Function.update_of_ne hij.symm (qi • m i) m).symm
    rw [hj, f.map_update_smul, Function.update_eq_self, f.map_update_smul, Function.update_eq_self,
      smul_eq_mul, smul_eq_mul, mul_assoc]
    simp only [RingHom.id_apply]
  have heq₂ : f (Function.update m₂ i (qi • m i)) = (qi * qj) * f m := by
    have hi : m i = m₂ i := (Function.update_of_ne hij (qj • m j) m).symm
    rw [hi, f.map_update_smul, Function.update_eq_self, f.map_update_smul, Function.update_eq_self,
      smul_eq_mul, smul_eq_mul, mul_assoc]
    simp only [RingHom.id_apply]
  have hswap : Function.update m₁ j (qj • m j) = Function.update m₂ i (qi • m i) :=
    Function.update_comm hij (qi • m i) (qj • m j) m
  have hsub : (qi * qj - qj * qi) * f m = 0 := by
    rw [sub_mul, sub_eq_zero, ← heq₂, ← heq₁, hswap]
  exact (mul_eq_zero.mp hsub).resolve_left quat_commutator_ij_ne_zero

/-- Positive compatibility between a left-`ℍ[ℝ]`-homogeneous first mode and a
right-`ℍ[ℝ]`-homogeneous last mode: extracting scalars in either order produces the same result
by associativity of quaternion multiplication. -/
theorem left_right_linear_compat {S₁ S₂ S₃ : Type*} [SMul ℍ[ℝ] S₁] [SMul ℍ[ℝ]ᵐᵒᵖ S₃]
    (f : S₁ → S₂ → S₃ → ℍ[ℝ])
    (h₁ : ∀ (a : ℍ[ℝ]) (x₁ : S₁) (x₂ : S₂) (x₃ : S₃), f (a • x₁) x₂ x₃ = a * f x₁ x₂ x₃)
    (h₃ : ∀ (b : ℍ[ℝ]) (x₁ : S₁) (x₂ : S₂) (x₃ : S₃),
      f x₁ x₂ (MulOpposite.op b • x₃) = f x₁ x₂ x₃ * b)
    (a b : ℍ[ℝ]) (x₁ : S₁) (x₂ : S₂) (x₃ : S₃) :
    f (a • x₁) x₂ (MulOpposite.op b • x₃) = a * f x₁ x₂ x₃ * b ∧
      a * f x₁ x₂ (MulOpposite.op b • x₃) = f (a • x₁) x₂ x₃ * b :=
  ⟨by rw [h₁, h₃, mul_assoc], by rw [h₃, h₁, mul_assoc]⟩

end MultilinearityObstruction

/-! ### 2. $\mathbb{H}\mathbb{R}$-multilinear forms and coordinate representations -/

/-- An $\mathbb{H}\mathbb{R}$-multilinear form of order $D = d + 2$ on a left quaternion vector
space `S₁`, a family of $d$ real vector spaces `S_mid`, and a right quaternion vector space
`S_last`. -/
structure HRMultilinearForm (S₁ : Type*) {d : ℕ} (S_mid : Fin d → Type*) (S_last : Type*)
    [AddCommGroup S₁] [Module ℍ[ℝ] S₁]
    [∀ k, AddCommGroup (S_mid k)] [∀ k, Module ℝ (S_mid k)]
    [AddCommGroup S_last] [Module ℍ[ℝ]ᵐᵒᵖ S_last] where
  /-- The underlying map `S₁ → (∀ k : Fin d, S_mid k) → S_last → ℍ[ℝ]`. -/
  toFun : S₁ → (∀ k : Fin d, S_mid k) → S_last → ℍ[ℝ]
  /-- Additivity in the first (left-quaternionic) mode. -/
  map_add_first' : ∀ (x₁ y₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last),
    toFun (x₁ + y₁) xm xD = toFun x₁ xm xD + toFun y₁ xm xD
  /-- Left `ℍ[ℝ]`-homogeneity in the first mode. -/
  map_smul_first' : ∀ (q : ℍ[ℝ]) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last),
    toFun (q • x₁) xm xD = q * toFun x₁ xm xD
  /-- Additivity in each middle (real) mode `k : Fin d`. -/
  map_update_add_mid' : ∀ (xm : ∀ k, S_mid k) (k : Fin d) (x y : S_mid k)
    (x₁ : S₁) (xD : S_last),
    toFun x₁ (Function.update xm k (x + y)) xD =
      toFun x₁ (Function.update xm k x) xD + toFun x₁ (Function.update xm k y) xD
  /-- Real scalar homogeneity in each middle mode `k : Fin d`. -/
  map_update_smul_mid' : ∀ (xm : ∀ k, S_mid k) (k : Fin d) (r : ℝ) (x : S_mid k)
    (x₁ : S₁) (xD : S_last),
    toFun x₁ (Function.update xm k (r • x)) xD = r • toFun x₁ (Function.update xm k x) xD
  /-- Additivity in the last (right-quaternionic) mode. -/
  map_add_last' : ∀ (x₁ : S₁) (xm : ∀ k, S_mid k) (xD yD : S_last),
    toFun x₁ xm (xD + yD) = toFun x₁ xm xD + toFun x₁ xm yD
  /-- Right `ℍ[ℝ]`-homogeneity in the last mode. -/
  map_smul_last' : ∀ (q : ℍ[ℝ]) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last),
    toFun x₁ xm (MulOpposite.op q • xD) = toFun x₁ xm xD * q

universe u in
/-- Mode-indexed carrier family `Unit ⊕ Fin d ⊕ Unit → Type u` packaging `(S₁, S_mid, S_last)`
for viewing an `HRMultilinearForm` as an `ℝ`-multilinear map. -/
abbrev HRModeFamily (S₁ : Type u) {d : ℕ} (S_mid : Fin d → Type u) (S_last : Type u) :
    Unit ⊕ Fin d ⊕ Unit → Type u
  | Sum.inl _ => S₁
  | Sum.inr (Sum.inl k) => S_mid k
  | Sum.inr (Sum.inr _) => S_last

/-- A $D$-dimensional quaternion array of order $D = d + 2$ with mode index types `ι₁`, `ιm`, and
`ιD`. -/
abbrev QuatArray (ι₁ : Type*) {d : ℕ} (ιm : Fin d → Type*) (ιD : Type*) : Type _ :=
  ι₁ → (∀ k : Fin d, ιm k) → ιD → ℍ[ℝ]

/-- Canonical right-`ℍ[ℝ]` linear equivalence identifying `ιD → ℍ[ℝ]ᵐᵒᵖ` with `ιD → ℍ[ℝ]`. -/
def piUnopEquiv (ιD : Type*) : (ιD → ℍ[ℝ]ᵐᵒᵖ) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (ιD → ℍ[ℝ]) where
  toFun w i := MulOpposite.unop (w i)
  invFun x i := MulOpposite.op (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q w := by funext i; simp [MulOpposite.smul_eq_mul_unop]

@[simp] theorem piUnopEquiv_apply {ιD : Type*} (w : ιD → ℍ[ℝ]ᵐᵒᵖ) (i : ιD) :
    piUnopEquiv ιD w i = MulOpposite.unop (w i) := rfl

@[simp] theorem piUnopEquiv_symm_apply {ιD : Type*} (x : ιD → ℍ[ℝ]) (i : ιD) :
    (piUnopEquiv ιD).symm x i = MulOpposite.op (x i) := rfl

/-- Standard right-`ℍ[ℝ]` basis of the coordinate space `ιD → ℍ[ℝ]`, whose `i`-th basis vector is
`Pi.single i 1` and whose `i`-th right coordinate of `x` is `MulOpposite.op (x i)`. -/
noncomputable def rightStdBasis (ιD : Type*) [Finite ιD] :
    Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ (ιD → ℍ[ℝ]) :=
  (Pi.basisFun ℍ[ℝ]ᵐᵒᵖ ιD).map (piUnopEquiv ιD)

theorem rightStdBasis_def (ιD : Type*) [Finite ιD] :
    rightStdBasis ιD = (Pi.basisFun ℍ[ℝ]ᵐᵒᵖ ιD).map (piUnopEquiv ιD) := rfl

@[simp] theorem rightStdBasis_apply {ιD : Type*} [Finite ιD] [DecidableEq ιD] (i : ιD) :
    rightStdBasis ιD i = Pi.single i (1 : ℍ[ℝ]) := by
  funext j; by_cases h : j = i <;> simp [rightStdBasis, h]

@[simp] theorem rightStdBasis_repr {ιD : Type*} [Finite ιD] (x : ιD → ℍ[ℝ]) (i : ιD) :
    (rightStdBasis ιD).repr x i = MulOpposite.op (x i) := by
  simp [rightStdBasis]

namespace HRMultilinearForm

section BasicAPI

variable {S₁ : Type*} {d : ℕ} {S_mid : Fin d → Type*} {S_last : Type*}
  [AddCommGroup S₁] [Module ℍ[ℝ] S₁]
  [∀ k, AddCommGroup (S_mid k)] [∀ k, Module ℝ (S_mid k)]
  [AddCommGroup S_last] [Module ℍ[ℝ]ᵐᵒᵖ S_last]

/-- `FunLike` coercion evaluating an `HRMultilinearForm` on `(x₁, xm, xD)`. -/
instance instFunLike :
    FunLike (HRMultilinearForm S₁ S_mid S_last) S₁
      ((∀ k : Fin d, S_mid k) → S_last → ℍ[ℝ]) where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : S₁ → (∀ k : Fin d, S_mid k) → S_last → ℍ[ℝ])
    (h₁ h₂ h₃ h₄ h₅ h₆) :
    ⇑(mk f h₁ h₂ h₃ h₄ h₅ h₆) = f := rfl

@[ext] theorem ext {f g : HRMultilinearForm S₁ S_mid S_last}
    (h : ∀ x₁ xm xD, f x₁ xm xD = g x₁ xm xD) : f = g :=
  DFunLike.coe_injective (funext fun x₁ ↦ funext fun xm ↦ funext fun xD ↦ h x₁ xm xD)

@[simp] theorem map_add_first (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ y₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    f (x₁ + y₁) xm xD = f x₁ xm xD + f y₁ xm xD :=
  f.map_add_first' x₁ y₁ xm xD

@[simp] theorem map_smul_first (f : HRMultilinearForm S₁ S_mid S_last)
    (q : ℍ[ℝ]) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    f (q • x₁) xm xD = q * f x₁ xm xD :=
  f.map_smul_first' q x₁ xm xD

@[simp] theorem map_zero_first (f : HRMultilinearForm S₁ S_mid S_last)
    (xm : ∀ k, S_mid k) (xD : S_last) : f 0 xm xD = 0 := by
  simpa using f.map_smul_first 0 0 xm xD

/-- Left-quaternion linearity in the first argument:
`f (a • x₁ + b • y₁) xm xD = a * f x₁ xm xD + b * f y₁ xm xD`. -/
theorem map_linear_first (f : HRMultilinearForm S₁ S_mid S_last)
    (a b : ℍ[ℝ]) (x₁ y₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    f (a • x₁ + b • y₁) xm xD = a * f x₁ xm xD + b * f y₁ xm xD := by
  rw [f.map_add_first, f.map_smul_first, f.map_smul_first]

@[simp] theorem map_update_add_mid (f : HRMultilinearForm S₁ S_mid S_last)
    (xm : ∀ k, S_mid k) (k : Fin d) (x y : S_mid k) (x₁ : S₁) (xD : S_last) :
    f x₁ (Function.update xm k (x + y)) xD =
      f x₁ (Function.update xm k x) xD + f x₁ (Function.update xm k y) xD :=
  f.map_update_add_mid' xm k x y x₁ xD

@[simp] theorem map_update_smul_mid (f : HRMultilinearForm S₁ S_mid S_last)
    (xm : ∀ k, S_mid k) (k : Fin d) (r : ℝ) (x : S_mid k) (x₁ : S₁) (xD : S_last) :
    f x₁ (Function.update xm k (r • x)) xD = r • f x₁ (Function.update xm k x) xD :=
  f.map_update_smul_mid' xm k r x x₁ xD

@[simp] theorem map_update_zero_mid (f : HRMultilinearForm S₁ S_mid S_last)
    (xm : ∀ k, S_mid k) (k : Fin d) (x₁ : S₁) (xD : S_last) :
    f x₁ (Function.update xm k 0) xD = 0 := by
  simpa using f.map_update_smul_mid xm k 0 0 x₁ xD

@[simp] theorem map_add_last (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (xD yD : S_last) :
    f x₁ xm (xD + yD) = f x₁ xm xD + f x₁ xm yD :=
  f.map_add_last' x₁ xm xD yD

@[simp] theorem map_smul_last (f : HRMultilinearForm S₁ S_mid S_last)
    (q : ℍ[ℝ]) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    f x₁ xm (MulOpposite.op q • xD) = f x₁ xm xD * q :=
  f.map_smul_last' q x₁ xm xD

@[simp] theorem map_zero_last (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) : f x₁ xm 0 = 0 := by
  simpa using f.map_smul_last 0 x₁ xm 0

/-- Right-quaternion linearity in the last argument:
`f x₁ xm (op a • xD + op b • yD) = f x₁ xm xD * a + f x₁ xm yD * b`. -/
theorem map_linear_last (f : HRMultilinearForm S₁ S_mid S_last)
    (a b : ℍ[ℝ]) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD yD : S_last) :
    f x₁ xm (MulOpposite.op a • xD + MulOpposite.op b • yD) =
      f x₁ xm xD * a + f x₁ xm yD * b := by
  rw [f.map_add_last, f.map_smul_last, f.map_smul_last]

/-- Real scalars commute with values of an `HRMultilinearForm` in `ℍ[ℝ]`, so central-mode real
scalars can be written equivalently on the left or on the right. -/
theorem real_mul_comm (f : HRMultilinearForm S₁ S_mid S_last)
    (r : ℝ) (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (r : ℍ[ℝ]) * f x₁ xm xD = f x₁ xm xD * (r : ℍ[ℝ]) :=
  Algebra.commutes r (f x₁ xm xD)

/-- Left and right scalar actions on central real modes agree:
`f x₁ (update xm k (a • x + b • y)) xD` equals both left- and right-multiplied combinations. -/
theorem map_update_linear_mid (f : HRMultilinearForm S₁ S_mid S_last)
    (xm : ∀ k, S_mid k) (k : Fin d) (a b : ℝ) (x y : S_mid k) (x₁ : S₁) (xD : S_last) :
    f x₁ (Function.update xm k (a • x + b • y)) xD =
      (a : ℍ[ℝ]) * f x₁ (Function.update xm k x) xD +
        (b : ℍ[ℝ]) * f x₁ (Function.update xm k y) xD ∧
    f x₁ (Function.update xm k (a • x + b • y)) xD =
      f x₁ (Function.update xm k x) xD * (a : ℍ[ℝ]) +
        f x₁ (Function.update xm k y) xD * (b : ℍ[ℝ]) := by
  have hl : f x₁ (Function.update xm k (a • x + b • y)) xD =
      (a : ℍ[ℝ]) * f x₁ (Function.update xm k x) xD +
        (b : ℍ[ℝ]) * f x₁ (Function.update xm k y) xD := by
    rw [f.map_update_add_mid, f.map_update_smul_mid, f.map_update_smul_mid,
      Algebra.smul_def, Algebra.smul_def]
    rfl
  exact ⟨hl, hl.trans (by rw [f.real_mul_comm, f.real_mul_comm])⟩

/-- Finite-sum expansion in the first mode. -/
theorem map_sum_first {α : Type*} (f : HRMultilinearForm S₁ S_mid S_last)
    (s : Finset α) (g : α → S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    f (∑ a ∈ s, g a) xm xD = ∑ a ∈ s, f (g a) xm xD := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, f.map_add_first, ih, Finset.sum_insert ha]

/-- Finite-sum expansion in the last mode. -/
theorem map_sum_last {α : Type*} (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (s : Finset α) (g : α → S_last) :
    f x₁ xm (∑ a ∈ s, g a) = ∑ a ∈ s, f x₁ xm (g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, f.map_add_last, ih, Finset.sum_insert ha]

/-- Fixing the first and last arguments of an `HRMultilinearForm` yields an `ℝ`-multilinear map
on the $d$ middle real vector spaces. -/
def midMultilinearMap (f : HRMultilinearForm S₁ S_mid S_last) (x₁ : S₁) (xD : S_last) :
    MultilinearMap (RingHom.id ℝ) S_mid ℍ[ℝ] where
  toFun xm := f x₁ xm xD
  map_update_add' := by
    intro _ xm k x y
    convert f.map_update_add_mid xm k x y x₁ xD
  map_update_smul' := by
    intro _ xm k r x
    convert f.map_update_smul_mid xm k r x x₁ xD

@[simp] theorem midMultilinearMap_apply (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xD : S_last) (xm : ∀ k, S_mid k) :
    f.midMultilinearMap x₁ xD xm = f x₁ xm xD := rfl

/-- Zero `HRMultilinearForm`. -/
instance instZero : Zero (HRMultilinearForm S₁ S_mid S_last) where
  zero :=
    { toFun := fun _ _ _ ↦ 0
      map_add_first' := by simp
      map_smul_first' := by simp
      map_update_add_mid' := by simp
      map_update_smul_mid' := by simp
      map_add_last' := by simp
      map_smul_last' := by simp }

/-- Pointwise addition of `HRMultilinearForm`s. -/
instance instAdd : Add (HRMultilinearForm S₁ S_mid S_last) where
  add f g :=
    { toFun := fun x₁ xm xD ↦ f x₁ xm xD + g x₁ xm xD
      map_add_first' := fun x₁ y₁ xm xD ↦ by simp [add_add_add_comm]
      map_smul_first' := fun q x₁ xm xD ↦ by simp [mul_add]
      map_update_add_mid' := fun xm k x y x₁ xD ↦ by simp [add_add_add_comm]
      map_update_smul_mid' := fun xm k r x x₁ xD ↦ by simp [smul_add]
      map_add_last' := fun x₁ xm xD yD ↦ by simp [add_add_add_comm]
      map_smul_last' := fun q x₁ xm xD ↦ by simp [add_mul] }

/-- Pointwise negation of `HRMultilinearForm`s. -/
instance instNeg : Neg (HRMultilinearForm S₁ S_mid S_last) where
  neg f :=
    { toFun := fun x₁ xm xD ↦ -f x₁ xm xD
      map_add_first' := fun x₁ y₁ xm xD ↦ by simp [add_comm]
      map_smul_first' := fun q x₁ xm xD ↦ by simp
      map_update_add_mid' := fun xm k x y x₁ xD ↦ by simp [add_comm]
      map_update_smul_mid' := fun xm k r x x₁ xD ↦ by simp
      map_add_last' := fun x₁ xm xD yD ↦ by simp [add_comm]
      map_smul_last' := fun q x₁ xm xD ↦ by simp }

/-- Pointwise subtraction of `HRMultilinearForm`s. -/
instance instSub : Sub (HRMultilinearForm S₁ S_mid S_last) where
  sub f g := f + -g

/-- Real scalar multiplication on `HRMultilinearForm`s (well-defined because `ℝ` is central in
`ℍ[ℝ]`). -/
instance instSMulReal : SMul ℝ (HRMultilinearForm S₁ S_mid S_last) where
  smul r f :=
    { toFun := fun x₁ xm xD ↦ r • f x₁ xm xD
      map_add_first' := fun x₁ y₁ xm xD ↦ by rw [f.map_add_first, smul_add]
      map_smul_first' := fun q x₁ xm xD ↦ by rw [f.map_smul_first, mul_smul_comm]
      map_update_add_mid' := fun xm k x y x₁ xD ↦ by rw [f.map_update_add_mid, smul_add]
      map_update_smul_mid' := fun xm k s x x₁ xD ↦ by rw [f.map_update_smul_mid, smul_comm r s]
      map_add_last' := fun x₁ xm xD yD ↦ by rw [f.map_add_last, smul_add]
      map_smul_last' := fun q x₁ xm xD ↦ by rw [f.map_smul_last, smul_mul_assoc] }

@[simp] theorem zero_apply (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (0 : HRMultilinearForm S₁ S_mid S_last) x₁ xm xD = 0 := rfl

@[simp] theorem add_apply (f g : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (f + g) x₁ xm xD = f x₁ xm xD + g x₁ xm xD := rfl

@[simp] theorem neg_apply (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (-f) x₁ xm xD = -f x₁ xm xD := rfl

@[simp] theorem sub_apply (f g : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (f - g) x₁ xm xD = f x₁ xm xD - g x₁ xm xD :=
  (sub_eq_add_neg _ _).symm

@[simp] theorem smul_apply (r : ℝ) (f : HRMultilinearForm S₁ S_mid S_last)
    (x₁ : S₁) (xm : ∀ k, S_mid k) (xD : S_last) :
    (r • f) x₁ xm xD = r • f x₁ xm xD := rfl

/-- Additive commutative group structure on `HRMultilinearForm S₁ S_mid S_last`. -/
instance instAddCommGroup : AddCommGroup (HRMultilinearForm S₁ S_mid S_last) where
  add_assoc _ _ _ := HRMultilinearForm.ext fun _ _ _ ↦ add_assoc _ _ _
  zero_add _ := HRMultilinearForm.ext fun _ _ _ ↦ zero_add _
  add_zero _ := HRMultilinearForm.ext fun _ _ _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := HRMultilinearForm.ext fun _ _ _ ↦ neg_add_cancel _
  add_comm _ _ := HRMultilinearForm.ext fun _ _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := rfl

/-- Real vector space structure on `HRMultilinearForm S₁ S_mid S_last`. -/
instance instModuleReal : Module ℝ (HRMultilinearForm S₁ S_mid S_last) where
  one_smul _ := HRMultilinearForm.ext fun _ _ _ ↦ one_smul ℝ _
  mul_smul _ _ _ := HRMultilinearForm.ext fun _ _ _ ↦ mul_smul _ _ _
  smul_zero _ := HRMultilinearForm.ext fun _ _ _ ↦ smul_zero _
  smul_add _ _ _ := HRMultilinearForm.ext fun _ _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := HRMultilinearForm.ext fun _ _ _ ↦ add_smul _ _ _
  zero_smul _ := HRMultilinearForm.ext fun _ _ _ ↦ zero_smul ℝ _

end BasicAPI

section RealMultilinear

universe u

variable {S₁ : Type u} {d : ℕ} {S_mid : Fin d → Type u} {S_last : Type u}
  [AddCommGroup S₁] [Module ℝ S₁] [Module ℍ[ℝ] S₁] [IsScalarTower ℝ ℍ[ℝ] S₁]
  [∀ k, AddCommGroup (S_mid k)] [∀ k, Module ℝ (S_mid k)]
  [AddCommGroup S_last] [Module ℝ S_last] [Module ℍ[ℝ]ᵐᵒᵖ S_last]
  [IsScalarTower ℝ ℍ[ℝ]ᵐᵒᵖ S_last]

/-- Additive commutative group structure on each component of `HRModeFamily`. -/
instance instAddCommGroupHRModeFamily (idx : Unit ⊕ Fin d ⊕ Unit) :
    AddCommGroup (HRModeFamily S₁ S_mid S_last idx) := by
  rcases idx with ⟨⟩ | (k | ⟨⟩)
  · exact ‹AddCommGroup S₁›
  · exact ‹∀ k, AddCommGroup (S_mid k)› k
  · exact ‹AddCommGroup S_last›

/-- Real module structure on each component of `HRModeFamily`. -/
instance instModuleRealHRModeFamily (idx : Unit ⊕ Fin d ⊕ Unit) :
    Module ℝ (HRModeFamily S₁ S_mid S_last idx) := by
  rcases idx with ⟨⟩ | (k | ⟨⟩)
  · exact ‹Module ℝ S₁›
  · exact ‹∀ k, Module ℝ (S_mid k)› k
  · exact ‹Module ℝ S_last›

theorem update_inl_mid {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (z : S₁) (j : Fin d) :
    Function.update m (Sum.inl ()) z (Sum.inr (Sum.inl j)) = m (Sum.inr (Sum.inl j)) := by
  simp [Function.update]

theorem update_inl_last {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (z : S₁) :
    Function.update m (Sum.inl ()) z (Sum.inr (Sum.inr ())) = m (Sum.inr (Sum.inr ())) := by
  simp [Function.update]

theorem update_mid_inl {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (k : Fin d) (z : S_mid k) :
    Function.update m (Sum.inr (Sum.inl k)) z (Sum.inl ()) = m (Sum.inl ()) := by
  simp [Function.update]

theorem update_mid_last {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (k : Fin d) (z : S_mid k) :
    Function.update m (Sum.inr (Sum.inl k)) z (Sum.inr (Sum.inr ())) =
      m (Sum.inr (Sum.inr ())) := by
  simp [Function.update]

theorem update_mid_mid {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (k : Fin d) (z : S_mid k) :
    (fun j ↦ Function.update m (Sum.inr (Sum.inl k)) z (Sum.inr (Sum.inl j))) =
      Function.update (fun j ↦ m (Sum.inr (Sum.inl j))) k z := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update, hj]

theorem update_last_inl {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (z : S_last) :
    Function.update m (Sum.inr (Sum.inr ())) z (Sum.inl ()) = m (Sum.inl ()) := by
  simp [Function.update]

theorem update_last_mid {d : ℕ} {S₁ : Type u} {S_mid : Fin d → Type u} {S_last : Type u}
    [DecidableEq (Unit ⊕ Fin d ⊕ Unit)]
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) (z : S_last) (j : Fin d) :
    Function.update m (Sum.inr (Sum.inr ())) z (Sum.inr (Sum.inl j)) =
      m (Sum.inr (Sum.inl j)) := by
  simp [Function.update]

/-- Every `HRMultilinearForm` restricts to an `ℝ`-multilinear map on the `(d + 2)`-argument
family `HRModeFamily S₁ S_mid S_last`. -/
def toRealMultilinearMap (f : HRMultilinearForm S₁ S_mid S_last) :
    MultilinearMap (RingHom.id ℝ) (HRModeFamily S₁ S_mid S_last) ℍ[ℝ] where
  toFun m := f (m (Sum.inl ())) (fun k ↦ m (Sum.inr (Sum.inl k))) (m (Sum.inr (Sum.inr ())))
  map_update_add' := by
    intro _ m idx x y
    rcases idx with u | (k | u)
    · cases u; simp only [Function.update_self, update_inl_mid, update_inl_last, map_add_first]
    · simp only [update_mid_inl, update_mid_last, update_mid_mid, map_update_add_mid]
    · cases u; simp only [Function.update_self, update_last_inl, update_last_mid, map_add_last]
  map_update_smul' := by
    intro _ m idx r x
    rcases idx with u | (k | u)
    · cases u
      simp only [Function.update_self, update_inl_mid, update_inl_last]
      change f (r • x) _ _ = r • f x _ _
      rw [← algebraMap_smul ℍ[ℝ] r x, f.map_smul_first, ← Algebra.smul_def]
    · simp only [update_mid_inl, update_mid_last, update_mid_mid]
      exact f.map_update_smul_mid _ k r x _ _
    · cases u
      simp only [Function.update_self, update_last_inl, update_last_mid]
      change f _ _ (r • x) = r • f _ _ x
      have hop : r • (1 : ℍ[ℝ]ᵐᵒᵖ) = MulOpposite.op (r : ℍ[ℝ]) := by
        apply MulOpposite.unop_injective
        simp [Algebra.smul_def]
      have hx : r • x = MulOpposite.op (r : ℍ[ℝ]) • x := by
        rw [← hop, smul_assoc, one_smul]
      rw [hx, f.map_smul_last, ← f.real_mul_comm, Quaternion.coe_mul_eq_smul]

@[simp] theorem toRealMultilinearMap_apply (f : HRMultilinearForm S₁ S_mid S_last)
    (m : ∀ idx, HRModeFamily S₁ S_mid S_last idx) :
    f.toRealMultilinearMap m =
      f (m (Sum.inl ())) (fun k ↦ m (Sum.inr (Sum.inl k))) (m (Sum.inr (Sum.inr ()))) := rfl

end RealMultilinear

section ArrayRepresentation

variable {S₁ : Type*} {d : ℕ} {S_mid : Fin d → Type*} {S_last : Type*}
  [AddCommGroup S₁] [Module ℍ[ℝ] S₁]
  [∀ k, AddCommGroup (S_mid k)] [∀ k, Module ℝ (S_mid k)]
  [AddCommGroup S_last] [Module ℍ[ℝ]ᵐᵒᵖ S_last]

/-- Coordinate array representation `T` of an `HRMultilinearForm` `f` in a product basis
`(b₁, bm, bD)`, given entrywise by `T i₁ im iD = f (b₁ i₁) (fun k ↦ bm k (im k)) (bD iD)`. -/
noncomputable def toArray {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁)
    (bm : ∀ k : Fin d, Module.Basis (ιm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) : QuatArray ι₁ ιm ιD :=
  fun i₁ im iD ↦ f (b₁ i₁) (fun k ↦ bm k (im k)) (bD iD)

theorem toArray_def {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁)
    (bm : ∀ k : Fin d, Module.Basis (ιm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) :
    f.toArray b₁ bm bD = fun i₁ im iD ↦ f (b₁ i₁) (fun k ↦ bm k (im k)) (bD iD) := rfl

@[simp] theorem toArray_apply {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁)
    (bm : ∀ k : Fin d, Module.Basis (ιm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last)
    (i₁ : ι₁) (im : ∀ k, ιm k) (iD : ιD) :
    f.toArray b₁ bm bD i₁ im iD = f (b₁ i₁) (fun k ↦ bm k (im k)) (bD iD) := rfl

/-- Canonical `HRMultilinearForm` on the coordinate vector spaces `(ι₁ → ℍ[ℝ])`,
`(∀ k, ιm k → ℝ)`, and `(ιD → ℍ[ℝ])` associated with a finite quaternion array `T`. -/
noncomputable def ofArray {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) :
    HRMultilinearForm (ι₁ → ℍ[ℝ]) (fun k ↦ ιm k → ℝ) (ιD → ℍ[ℝ]) where
  toFun x₁ xm xD :=
    ∑ i₁ : ι₁, ∑ im : (∀ k, ιm k), ∑ iD : ιD,
      x₁ i₁ * ((∏ k : Fin d, xm k (im k) : ℝ) : ℍ[ℝ]) * T i₁ im iD * xD iD
  map_add_first' x₁ y₁ xm xD := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul_first' q x₁ xm xD := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  map_update_add_mid' xm k u v x₁ xD := by
    classical
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun im _ ↦
      Finset.sum_congr rfl fun iD _ ↦ ?_
    have hprod :
        (∏ j : Fin d, Function.update xm k (u + v) j (im j)) =
          (∏ j : Fin d, Function.update xm k u j (im j)) +
            (∏ j : Fin d, Function.update xm k v j (im j)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have heq : ∀ w : ιm k → ℝ,
          (∏ j ∈ Finset.univ.erase k, Function.update xm k w j (im j)) =
            ∏ j ∈ Finset.univ.erase k, xm j (im j) :=
        fun w ↦ Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [heq, heq, heq]
      simp [Pi.add_apply, add_mul]
    rw [hprod, Quaternion.coe_add, mul_add, add_mul, add_mul]
  map_update_smul_mid' xm k r u x₁ xD := by
    classical
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun im _ ↦
      Finset.sum_congr rfl fun iD _ ↦ ?_
    have hprod :
        (∏ j : Fin d, Function.update xm k (r • u) j (im j)) =
          r * ∏ j : Fin d, Function.update xm k u j (im j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have heq : ∀ w : ιm k → ℝ,
          (∏ j ∈ Finset.univ.erase k, Function.update xm k w j (im j)) =
            ∏ j ∈ Finset.univ.erase k, xm j (im j) :=
        fun w ↦ Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [heq, heq]
      simp [Pi.smul_apply, mul_assoc]
    have hcomm : x₁ i₁ * (r : ℍ[ℝ]) = (r : ℍ[ℝ]) * x₁ i₁ :=
      (Algebra.commutes r (x₁ i₁)).symm
    rw [hprod, Quaternion.coe_mul, ← mul_assoc (x₁ i₁), hcomm]
    simp only [Quaternion.coe_mul_eq_smul, smul_mul_assoc, mul_assoc]
  map_add_last' x₁ xm xD yD := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul_last' q x₁ xm xD := by
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      ← mul_assoc, Finset.sum_mul]

theorem ofArray_def {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) (x₁ : ι₁ → ℍ[ℝ]) (xm : ∀ k, ιm k → ℝ) (xD : ιD → ℍ[ℝ]) :
    ofArray T x₁ xm xD =
      ∑ i₁ : ι₁, ∑ im : (∀ k, ιm k), ∑ iD : ιD,
        x₁ i₁ * ((∏ k : Fin d, xm k (im k) : ℝ) : ℍ[ℝ]) * T i₁ im iD * xD iD := rfl

@[simp] theorem ofArray_apply {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) (x₁ : ι₁ → ℍ[ℝ]) (xm : ∀ k, ιm k → ℝ) (xD : ιD → ℍ[ℝ]) :
    ofArray T x₁ xm xD =
      ∑ i₁ : ι₁, ∑ im : (∀ k, ιm k), ∑ iD : ιD,
        x₁ i₁ * ((∏ k : Fin d, xm k (im k) : ℝ) : ℍ[ℝ]) * T i₁ im iD * xD iD := rfl

/-- Evaluating `ofArray T` in the standard coordinate bases `(Pi.basisFun ℍ[ℝ] ι₁,
fun k ↦ Pi.basisFun ℝ (ιm k), rightStdBasis ιD)` recovers `T` identically. -/
@[simp] theorem toArray_ofArray_stdBasis {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) :
    (ofArray T).toArray (Pi.basisFun ℍ[ℝ] ι₁) (fun k ↦ Pi.basisFun ℝ (ιm k))
      (rightStdBasis ιD) = T := by
  classical
  funext j₁ jm jD
  rw [toArray_apply, ofArray_apply]
  rw [Finset.sum_eq_single j₁]
  · rw [Finset.sum_eq_single jm]
    · rw [Finset.sum_eq_single jD]
      · have hprod : (∏ k : Fin d, Pi.basisFun ℝ (ιm k) (jm k) (jm k)) = 1 :=
          Finset.prod_eq_one fun k _ ↦ by simp
        rw [hprod]
        simp
      · intro iD _ hiD
        simp [rightStdBasis_apply, hiD.symm]
      · intro h; exact absurd (Finset.mem_univ jD) h
    · intro im _ him
      rcases Function.ne_iff.mp him with ⟨k, hk⟩
      have hp0 : (∏ l : Fin d, Pi.basisFun ℝ (ιm l) (jm l) (im l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk])
      rw [hp0]; simp
    · intro h; exact absurd (Finset.mem_univ jm) h
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun im _ ↦ Finset.sum_eq_zero fun iD _ ↦ ?_
    simp [hi₁.symm]
  · intro h; exact absurd (Finset.mem_univ j₁) h

/-- Every `HRMultilinearForm` on standard coordinate spaces is reconstructed from its standard
basis array via `ofArray`. -/
@[simp] theorem ofArray_toArray_stdBasis {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (f : HRMultilinearForm (ι₁ → ℍ[ℝ]) (fun k ↦ ιm k → ℝ) (ιD → ℍ[ℝ])) :
    ofArray (f.toArray (Pi.basisFun ℍ[ℝ] ι₁) (fun k ↦ Pi.basisFun ℝ (ιm k))
      (rightStdBasis ιD)) = f := by
  classical
  refine HRMultilinearForm.ext fun x₁ xm xD ↦ ?_
  have hx₁ : x₁ = ∑ i₁ : ι₁, x₁ i₁ • Pi.basisFun ℍ[ℝ] ι₁ i₁ := by
    simpa using ((Pi.basisFun ℍ[ℝ] ι₁).sum_repr x₁).symm
  have hxm : xm = fun k ↦ ∑ ik : ιm k, xm k ik • Pi.basisFun ℝ (ιm k) ik := by
    funext k; simpa using ((Pi.basisFun ℝ (ιm k)).sum_repr (xm k)).symm
  have hxD : xD = ∑ iD : ιD, MulOpposite.op (xD iD) • rightStdBasis ιD iD := by
    simpa using ((rightStdBasis ιD).sum_repr xD).symm
  conv_rhs => rw [hx₁, hxm, hxD]
  rw [ofArray_apply, f.map_sum_first]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [f.map_smul_first]
  have hmid :
      f (Pi.basisFun ℍ[ℝ] ι₁ i₁) (fun k ↦ ∑ ik : ιm k, xm k ik • Pi.basisFun ℝ (ιm k) ik)
        (∑ iD : ιD, MulOpposite.op (xD iD) • rightStdBasis ιD iD) =
      ∑ im : (∀ k, ιm k), (∏ k : Fin d, xm k (im k)) •
        f (Pi.basisFun ℍ[ℝ] ι₁ i₁) (fun k ↦ Pi.basisFun ℝ (ιm k) (im k))
          (∑ iD : ιD, MulOpposite.op (xD iD) • rightStdBasis ιD iD) := by
    rw [← f.midMultilinearMap_apply, (f.midMultilinearMap _ _).map_sum]
    refine Finset.sum_congr rfl fun im _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, f.midMultilinearMap_apply]
    simp only [RingHom.id_apply]
  rw [hmid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun im _ ↦ ?_
  rw [f.map_sum_last, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun iD _ ↦ ?_
  rw [f.map_smul_last, Algebra.smul_def]
  change _ = x₁ i₁ * ((↑(∏ k : Fin d, xm k (im k)) : ℍ[ℝ]) *
    (f.toArray (Pi.basisFun ℍ[ℝ] ι₁) (fun k ↦ Pi.basisFun ℝ (ιm k)) (rightStdBasis ιD) i₁ im iD *
      xD iD))
  simp only [mul_assoc]

/-- Real-linear isomorphism between `HRMultilinearForm`s on coordinate spaces and finite
quaternion arrays `QuatArray ι₁ ιm ιD`. -/
noncomputable def equivQuatArray (ι₁ : Type*) {d : ℕ} (ιm : Fin d → Type*) (ιD : Type*)
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD] :
    HRMultilinearForm (ι₁ → ℍ[ℝ]) (fun k ↦ ιm k → ℝ) (ιD → ℍ[ℝ]) ≃ₗ[ℝ] QuatArray ι₁ ιm ιD where
  toFun f := f.toArray (Pi.basisFun ℍ[ℝ] ι₁) (fun k ↦ Pi.basisFun ℝ (ιm k)) (rightStdBasis ιD)
  invFun := ofArray
  left_inv := ofArray_toArray_stdBasis
  right_inv := toArray_ofArray_stdBasis
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivQuatArray_apply {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (f : HRMultilinearForm (ι₁ → ℍ[ℝ]) (fun k ↦ ιm k → ℝ) (ιD → ℍ[ℝ])) :
    equivQuatArray ι₁ ιm ιD f =
      f.toArray (Pi.basisFun ℍ[ℝ] ι₁) (fun k ↦ Pi.basisFun ℝ (ιm k)) (rightStdBasis ιD) := rfl

@[simp] theorem equivQuatArray_symm_apply {ι₁ : Type*} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) :
    (equivQuatArray ι₁ ιm ιD).symm T = ofArray T := rfl

/-- Fundamental change-of-basis formula for an `HRMultilinearForm`: when new basis vectors
`(b₁', bm', bD')` are expressed in terms of old basis vectors `(b₁, bm, bD)` via matrices
`A₁`, `Am`, and `AD`, the left-mode matrix multiplies on the left, the right-mode matrix
multiplies on the right, and the real middle-mode coefficients multiply centrally. -/
theorem toArray_changeOfBasis
    {ι₁ κ₁ : Type*} {ιm κm : Fin d → Type*} {ιD κD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁) (b₁' : Module.Basis κ₁ ℍ[ℝ] S₁)
    (bm : ∀ k, Module.Basis (ιm k) ℝ (S_mid k)) (bm' : ∀ k, Module.Basis (κm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) (bD' : Module.Basis κD ℍ[ℝ]ᵐᵒᵖ S_last)
    (A₁ : Matrix κ₁ ι₁ ℍ[ℝ]) (Am : ∀ k, Matrix (κm k) (ιm k) ℝ) (AD : Matrix κD ιD ℍ[ℝ])
    (hb₁ : ∀ i₁, b₁' i₁ = ∑ j₁ : ι₁, A₁ i₁ j₁ • b₁ j₁)
    (hbm : ∀ k ik, bm' k ik = ∑ jk : ιm k, Am k ik jk • bm k jk)
    (hbD : ∀ iD, bD' iD = ∑ jD : ιD, MulOpposite.op (AD iD jD) • bD jD)
    (i₁ : κ₁) (im : ∀ k, κm k) (iD : κD) :
    f.toArray b₁' bm' bD' i₁ im iD =
      ∑ j₁ : ι₁, ∑ jm : (∀ k, ιm k), ∑ jD : ιD,
        A₁ i₁ j₁ * ((∏ k : Fin d, Am k (im k) (jm k) : ℝ) : ℍ[ℝ]) *
          f.toArray b₁ bm bD j₁ jm jD * AD iD jD := by
  classical
  rw [toArray_apply, hb₁ i₁, hbD iD]
  have hbm_fun : (fun k ↦ bm' k (im k)) = fun k ↦ ∑ jk : ιm k, Am k (im k) jk • bm k jk :=
    funext fun k ↦ hbm k (im k)
  rw [hbm_fun, f.map_sum_first]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [f.map_smul_first]
  have hmid :
      f (b₁ j₁) (fun k ↦ ∑ jk : ιm k, Am k (im k) jk • bm k jk)
        (∑ jD : ιD, MulOpposite.op (AD iD jD) • bD jD) =
      ∑ jm : (∀ k, ιm k), (∏ k : Fin d, Am k (im k) (jm k)) •
        f (b₁ j₁) (fun k ↦ bm k (jm k))
          (∑ jD : ιD, MulOpposite.op (AD iD jD) • bD jD) := by
    rw [← f.midMultilinearMap_apply, (f.midMultilinearMap _ _).map_sum]
    refine Finset.sum_congr rfl fun jm _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, f.midMultilinearMap_apply]
    simp only [RingHom.id_apply]
  rw [hmid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jm _ ↦ ?_
  rw [f.map_sum_last, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jD _ ↦ ?_
  rw [f.map_smul_last, Algebra.smul_def]
  change A₁ i₁ j₁ * ((↑(∏ k : Fin d, Am k (im k) (jm k)) : ℍ[ℝ]) *
    (f.toArray b₁ bm bD j₁ jm jD * AD iD jD)) = _
  simp only [mul_assoc]

/-- Canonical left-mode transition matrix expressing `b₁'` in terms of `b₁`. -/
noncomputable def basisChangeLeft {ι₁ κ₁ : Type*}
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁) (b₁' : Module.Basis κ₁ ℍ[ℝ] S₁) : Matrix κ₁ ι₁ ℍ[ℝ] :=
  Matrix.of fun i₁ j₁ ↦ b₁.repr (b₁' i₁) j₁

/-- Canonical real middle-mode transition matrix expressing `b'` in terms of `b`. -/
noncomputable def basisChangeMid {S ι κ : Type*} [AddCommGroup S] [Module ℝ S]
    (b : Module.Basis ι ℝ S) (b' : Module.Basis κ ℝ S) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ b.repr (b' i) j

/-- Canonical right-mode transition matrix expressing `bD'` in terms of `bD`. -/
noncomputable def basisChangeRight {ιD κD : Type*}
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) (bD' : Module.Basis κD ℍ[ℝ]ᵐᵒᵖ S_last) :
    Matrix κD ιD ℍ[ℝ] :=
  Matrix.of fun iD jD ↦ MulOpposite.unop (bD.repr (bD' iD) jD)

@[simp] theorem basisChangeLeft_apply {ι₁ κ₁ : Type*}
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁) (b₁' : Module.Basis κ₁ ℍ[ℝ] S₁) (i₁ : κ₁) (j₁ : ι₁) :
    basisChangeLeft b₁ b₁' i₁ j₁ = b₁.repr (b₁' i₁) j₁ := rfl

@[simp] theorem basisChangeMid_apply {S ι κ : Type*} [AddCommGroup S] [Module ℝ S]
    (b : Module.Basis ι ℝ S) (b' : Module.Basis κ ℝ S) (i : κ) (j : ι) :
    basisChangeMid b b' i j = b.repr (b' i) j := rfl

@[simp] theorem basisChangeRight_apply {ιD κD : Type*}
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) (bD' : Module.Basis κD ℍ[ℝ]ᵐᵒᵖ S_last)
    (iD : κD) (jD : ιD) :
    basisChangeRight bD bD' iD jD = MulOpposite.unop (bD.repr (bD' iD) jD) := rfl

/-- Unconditional change-of-basis formula for arbitrary finite bases `(b₁, bm, bD)` and
`(b₁', bm', bD')` in terms of `basisChangeLeft`, `basisChangeMid`, and `basisChangeRight`. -/
theorem toArray_basisChange
    {ι₁ κ₁ : Type*} {ιm κm : Fin d → Type*} {ιD κD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁) (b₁' : Module.Basis κ₁ ℍ[ℝ] S₁)
    (bm : ∀ k, Module.Basis (ιm k) ℝ (S_mid k)) (bm' : ∀ k, Module.Basis (κm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) (bD' : Module.Basis κD ℍ[ℝ]ᵐᵒᵖ S_last)
    (i₁ : κ₁) (im : ∀ k, κm k) (iD : κD) :
    f.toArray b₁' bm' bD' i₁ im iD =
      ∑ j₁ : ι₁, ∑ jm : (∀ k, ιm k), ∑ jD : ιD,
        basisChangeLeft b₁ b₁' i₁ j₁ *
          ((∏ k : Fin d, basisChangeMid (bm k) (bm' k) (im k) (jm k) : ℝ) : ℍ[ℝ]) *
          f.toArray b₁ bm bD j₁ jm jD * basisChangeRight bD bD' iD jD :=
  f.toArray_changeOfBasis b₁ b₁' bm bm' bD bD'
    (basisChangeLeft b₁ b₁') (fun k ↦ basisChangeMid (bm k) (bm' k)) (basisChangeRight bD bD')
    (fun i ↦ (b₁.sum_repr (b₁' i)).symm)
    (fun k ik ↦ ((bm k).sum_repr (bm' k ik)).symm)
    (fun i ↦ by simp)
    i₁ im iD

end ArrayRepresentation

end HRMultilinearForm

end Papers.arxiv_2412_05409

end
