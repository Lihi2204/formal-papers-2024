module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Moving Frame and Spin Field Representations in $\mathbb{R}^{1,9}$

This module sets up the Minkowski space $\mathbb{R}^{1,9}$, its Clifford algebra $Cl_{1,9}$,
the index splitting between tangent ($\{0,1,2,3\}$) and normal ($\{4,\dots,9\}$) directions,
Cartan's moving frame system, the Gauss–Codazzi–Ricci curvature expressions, and the Killing
spin field equation.

## Main declarations

- `eta`, `minkowskiForm`, `minkowskiInner`: Minkowski metric
  $\eta_{IJ} = \mathrm{diag}(-1,1,\dots,1)$ on $\mathbb{R}^{1,9}$ and its associated forms.
- `tangentIdx`, `normalIdx`: embeddings of tangent indices `Fin 4` and normal indices `Fin 6`
  into ambient indices `Fin 10`.
- `Cl19`, `eHat`, `multivectorCoords`, `partialCl`: the real Clifford algebra $Cl_{1,9}$, its
  fixed orthonormal generators $\hat{e}_I$, multivector coordinates, and coordinate partial
  derivatives.
- `IsMovingFrame`, `intrinsicCurvature`, `normalCurvature`, `gaussResidual`, `codazziResidual`,
  `ricciResidual`: Cartan moving frame equations and Gauss–Codazzi–Ricci curvature residuals.
- `IsSpinField`, `deformedFrame`, `killingBivector`, `SatisfiesKillingSpinEq`: even-grade
  normalized vector-preserving spin fields $\psi$, deformed frame
  $\mathbf{e}_I = \tilde{\psi}\hat{e}_I\psi$, and the Killing spin field PDE
  $\partial_\alpha \psi = \Omega_\alpha \psi$.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 2 (`eq:moving_frame_equation`, Gauss/Codazzi/Ricci equations, and
  `eq:killing_spin_field_equation`), `arXiv:2406.12855v1`.

## Formalization notes

None in the foundational definitions of Section 2.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-- Diagonal signature $\eta_{II}$ of 10-dimensional Minkowski space $\mathbb{R}^{1,9}$ with
signature $(-, +, +, \dots, +)$. -/
def eta (I : Fin 10) : ℝ :=
  if I = 0 then -1 else 1

theorem eta_def (I : Fin 10) : eta I = if I = 0 then -1 else 1 := by
  unfold eta; rfl

@[simp]
theorem eta_zero : eta 0 = -1 := by
  unfold eta
  rfl

@[simp]
theorem eta_of_ne_zero {I : Fin 10} (hI : I ≠ 0) : eta I = 1 := by
  simp [eta, hI]

@[simp]
theorem eta_mul_eta (I : Fin 10) : eta I * eta I = 1 := by
  by_cases h : I = 0
  · subst h; simp [eta]
  · simp [h]

@[simp]
theorem eta_ne_zero (I : Fin 10) : eta I ≠ 0 := by
  by_cases h : I = 0
  · subst h; norm_num [eta]
  · simp [h]

/-- Embedding of tangent indices $\mu \in \{0, 1, 2, 3\}$ into ambient indices $\{0, \dots, 9\}$. -/
def tangentIdx (mu : Fin 4) : Fin 10 :=
  Fin.castAdd 6 mu

theorem tangentIdx_def (mu : Fin 4) : tangentIdx mu = Fin.castAdd 6 mu := by
  unfold tangentIdx; rfl

/-- Embedding of normal indices $i \in \{4, 5, 6, 7, 8, 9\}$ into ambient indices
$\{0, \dots, 9\}$. -/
def normalIdx (i : Fin 6) : Fin 10 :=
  Fin.natAdd 4 i

theorem normalIdx_def (i : Fin 6) : normalIdx i = Fin.natAdd 4 i := by
  unfold normalIdx; rfl

@[simp]
theorem tangentIdx_val (mu : Fin 4) : (tangentIdx mu : ℕ) = mu := by
  unfold tangentIdx
  rfl

@[simp]
theorem normalIdx_val (i : Fin 6) : (normalIdx i : ℕ) = 4 + i := by
  simp [normalIdx, Nat.add_comm]

theorem tangentIdx_injective : Function.Injective tangentIdx :=
  Fin.castAdd_injective 4 6

theorem normalIdx_injective : Function.Injective normalIdx :=
  Fin.natAdd_injective 6 4

@[simp]
theorem tangentIdx_inj {mu nu : Fin 4} : tangentIdx mu = tangentIdx nu ↔ mu = nu :=
  tangentIdx_injective.eq_iff

@[simp]
theorem normalIdx_inj {i j : Fin 6} : normalIdx i = normalIdx j ↔ i = j :=
  normalIdx_injective.eq_iff

@[simp]
theorem tangentIdx_ne_normalIdx (mu : Fin 4) (i : Fin 6) : tangentIdx mu ≠ normalIdx i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [tangentIdx_val, normalIdx_val] at hval
  omega

@[simp]
theorem normalIdx_ne_tangentIdx (i : Fin 6) (mu : Fin 4) : normalIdx i ≠ tangentIdx mu :=
  (tangentIdx_ne_normalIdx mu i).symm

@[simp]
theorem eta_normalIdx (i : Fin 6) : eta (normalIdx i) = 1 := by
  apply eta_of_ne_zero
  intro h
  have hval := congrArg Fin.val h
  simp only [normalIdx_val, Fin.val_zero] at hval
  omega

@[simp]
theorem eta_tangentIdx_zero : eta (tangentIdx 0) = -1 := by
  unfold eta tangentIdx
  rfl

@[simp]
theorem eta_tangentIdx_succ (a : Fin 3) : eta (tangentIdx a.succ) = 1 := by
  apply eta_of_ne_zero
  intro h
  have hval := congrArg Fin.val h
  simp only [tangentIdx_val, Fin.val_succ, Fin.val_zero] at hval
  omega

/-- Every ambient index in `Fin 10` is either a tangent index or a normal index. -/
theorem eq_tangentIdx_or_normalIdx (I : Fin 10) :
    (∃ mu : Fin 4, I = tangentIdx mu) ∨ (∃ i : Fin 6, I = normalIdx i) := by
  by_cases h : (I : ℕ) < 4
  · left
    refine ⟨⟨I, h⟩, ?_⟩
    ext
    rfl
  · right
    have hge : 4 ≤ (I : ℕ) := Nat.not_lt.mp h
    refine ⟨⟨I - 4, by omega⟩, ?_⟩
    ext
    simp only [normalIdx_val]
    omega

/-- Minkowski quadratic form $Q_{1,9}(v) = \sum_{I=0}^9 \eta_{II} v_I^2$ on $\mathbb{R}^{1,9}$. -/
noncomputable def minkowskiForm : QuadraticForm ℝ (Fin 10 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ eta

theorem minkowskiForm_apply (v : Fin 10 → ℝ) :
    minkowskiForm v = ∑ I : Fin 10, eta I * (v I * v I) := by
  simp [minkowskiForm, QuadraticMap.weightedSumSquares_apply]

/-- Minkowski inner product $v \cdot w = \sum_{I=0}^9 \eta_{II} v_I w_I$ on $\mathbb{R}^{1,9}$. -/
def minkowskiInner (v w : Fin 10 → ℝ) : ℝ :=
  ∑ I : Fin 10, eta I * (v I * w I)

theorem minkowskiInner_def (v w : Fin 10 → ℝ) :
    minkowskiInner v w = ∑ I : Fin 10, eta I * (v I * w I) := by
  unfold minkowskiInner
  rfl

theorem minkowskiInner_symm (v w : Fin 10 → ℝ) :
    minkowskiInner v w = minkowskiInner w v := by
  simp only [minkowskiInner, mul_comm (v _) (w _)]

theorem minkowskiInner_self (v : Fin 10 → ℝ) :
    minkowskiInner v v = minkowskiForm v := by
  rw [minkowskiInner_def, minkowskiForm_apply]

theorem minkowskiForm_single (I : Fin 10) (c : ℝ) :
    minkowskiForm (Pi.single I c) = eta I * (c * c) := by
  rw [minkowskiForm_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJI
    simp [Pi.single_eq_of_ne hJI]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

theorem minkowskiInner_single_single (I J : Fin 10) (a b : ℝ) :
    minkowskiInner (Pi.single I a) (Pi.single J b) =
      if I = J then eta I * (a * b) else 0 := by
  rw [minkowskiInner_def]
  split_ifs with hIJ
  · subst hIJ
    rw [Finset.sum_eq_single I]
    · simp
    · intro K _ hKI
      simp [Pi.single_eq_of_ne hKI]
    · intro hI
      exact absurd (Finset.mem_univ I) hI
  · apply Finset.sum_eq_zero
    intro K _
    by_cases hKI : K = I
    · subst hKI
      simp [Pi.single_eq_of_ne hIJ]
    · simp [Pi.single_eq_of_ne hKI]

theorem minkowskiForm_isOrtho_single {I J : Fin 10} (hIJ : I ≠ J) :
    minkowskiForm.IsOrtho (Pi.single I 1) (Pi.single J 1) := by
  rw [QuadraticMap.isOrtho_def]
  have h1 : minkowskiForm (Pi.single I (1 : ℝ) + Pi.single J (1 : ℝ)) =
      minkowskiInner (Pi.single I (1 : ℝ) + Pi.single J (1 : ℝ))
        (Pi.single I (1 : ℝ) + Pi.single J (1 : ℝ)) :=
    (minkowskiInner_self _).symm
  rw [h1, minkowskiForm_single (I := I) (c := 1), minkowskiForm_single (I := J) (c := 1)]
  simp only [minkowskiInner_def, Pi.add_apply]
  have hsum : ∑ K : Fin 10,
      eta K * (((Pi.single (M := fun _ ↦ ℝ) I (1 : ℝ)) K +
        (Pi.single (M := fun _ ↦ ℝ) J (1 : ℝ)) K) *
        ((Pi.single (M := fun _ ↦ ℝ) I (1 : ℝ)) K +
          (Pi.single (M := fun _ ↦ ℝ) J (1 : ℝ)) K)) =
      eta I * (1 * 1) + eta J * (1 * 1) := by
    let f : Fin 10 → ℝ := fun K ↦
      eta K * (((Pi.single (M := fun _ ↦ ℝ) I (1 : ℝ)) K +
        (Pi.single (M := fun _ ↦ ℝ) J (1 : ℝ)) K) *
        ((Pi.single (M := fun _ ↦ ℝ) I (1 : ℝ)) K +
          (Pi.single (M := fun _ ↦ ℝ) J (1 : ℝ)) K))
    change ∑ K : Fin 10, f K = eta I * (1 * 1) + eta J * (1 * 1)
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ I)]
    have hJmem : J ∈ Finset.univ.erase I := Finset.mem_erase.mpr ⟨hIJ.symm, Finset.mem_univ J⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase I) f hJmem]
    have hrest : ∑ K ∈ (Finset.univ.erase I).erase J, f K = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      have hKJ : K ≠ J := (Finset.mem_erase.mp hK).1
      have hKI : K ≠ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).1
      simp [f, Pi.single_eq_of_ne hKI, Pi.single_eq_of_ne hKJ]
    rw [hrest, add_zero]
    simp [f, Pi.single_eq_of_ne hIJ, Pi.single_eq_of_ne hIJ.symm]
  linarith

/-- The real Clifford algebra $Cl_{1,9}$ associated with `minkowskiForm`. -/
abbrev Cl19 := CliffordAlgebra minkowskiForm

/-- Fixed orthonormal Clifford frame generators $\hat{e}_I$ ($I \in \{0,\dots,9\}$)
in $Cl_{1,9}$. -/
noncomputable def eHat (I : Fin 10) : Cl19 :=
  ι minkowskiForm (Pi.single I 1)

theorem eHat_def (I : Fin 10) :
    eHat I = ι minkowskiForm (Pi.single I 1) := by
  unfold eHat
  rfl

@[simp]
theorem eHat_mul_self (I : Fin 10) :
    eHat I * eHat I = algebraMap ℝ Cl19 (eta I) := by
  rw [eHat_def, ι_sq_scalar, minkowskiForm_single, mul_one, mul_one]

theorem eHat_mul_eHat_add_swap_of_ne {I J : Fin 10} (hIJ : I ≠ J) :
    eHat I * eHat J + eHat J * eHat I = 0 :=
  ι_mul_ι_add_swap_of_isOrtho (minkowskiForm_isOrtho_single hIJ)

theorem eHat_mul_eHat_of_ne {I J : Fin 10} (hIJ : I ≠ J) :
    eHat I * eHat J = -(eHat J * eHat I) :=
  eq_neg_of_add_eq_zero_left (eHat_mul_eHat_add_swap_of_ne hIJ)

@[simp]
theorem reverse_eHat (I : Fin 10) :
    reverse (eHat I) = eHat I :=
  reverse_ι (Pi.single I 1)

theorem reverse_eHat_mul_eHat_of_ne {I J : Fin 10} (hIJ : I ≠ J) :
    reverse (eHat I * eHat J) = -(eHat I * eHat J) := by
  rw [reverse.map_mul, reverse_eHat, reverse_eHat, eHat_mul_eHat_of_ne hIJ.symm]

@[simp]
theorem eHat_mul_eHat_sq_of_ne {I J : Fin 10} (hIJ : I ≠ J) :
    (eHat I * eHat J) * (eHat I * eHat J) = -algebraMap ℝ Cl19 (eta I * eta J) := by
  rw [eHat_def, eHat_def,
    ι_mul_ι_mul_self_of_isOrtho (minkowskiForm_isOrtho_single hIJ),
    minkowskiForm_single, minkowskiForm_single]
  simp

/-- Canonical multivector basis coordinates `Cl19 ≃ₗ[ℝ] (Finset (Fin 10) → ℝ)` obtained via the
exterior-algebra isomorphism and standard multivector basis. -/
noncomputable def multivectorCoords : Cl19 ≃ₗ[ℝ] (Finset (Fin 10) → ℝ) :=
  have : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  (equivExterior minkowskiForm).trans
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℝ (Fin 10))).equivFun

theorem multivectorCoords_def :
    multivectorCoords =
      let _ : Invertible (2 : ℝ) := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
      (equivExterior minkowskiForm).trans
        (Module.Basis.ExteriorAlgebra (Pi.basisFun ℝ (Fin 10))).equivFun := by
  unfold multivectorCoords
  rfl

/-- Differentiability of a Clifford multivector field $\psi : \mathbb{R}^4 \to Cl_{1,9}$ at $x$
in its canonical multivector coordinates. -/
def DifferentiableClAt (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ multivectorCoords (ψ y)) x

theorem differentiableClAt_iff (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) :
    DifferentiableClAt ψ x ↔ DifferentiableAt ℝ (fun y ↦ multivectorCoords (ψ y)) x := by
  unfold DifferentiableClAt
  rfl

/-- Coordinate partial derivative $\partial_\alpha \psi(x) \in Cl_{1,9}$ along coordinate direction
$\alpha \in \{0,1,2,3\}$. -/
noncomputable def partialCl (alpha : Fin 4) (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) : Cl19 :=
  multivectorCoords.symm (fderiv ℝ (fun y ↦ multivectorCoords (ψ y)) x (Pi.single alpha 1))

theorem partialCl_def (alpha : Fin 4) (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) :
    partialCl alpha ψ x =
      multivectorCoords.symm
        (fderiv ℝ (fun y ↦ multivectorCoords (ψ y)) x (Pi.single alpha 1)) := by
  unfold partialCl
  rfl

/-- Assemble the $10 \times 10$ connection coefficients $\omega_{\alpha I}{}^{J}$ from tangent
connection $\omega_{\alpha}{}^{\mu\nu}$, extrinsic curvature $H_{\alpha}{}^{\mu i}$, and
normal bundle gauge field $A_{\alpha}{}^{ij}$, lowering the first upper index with $\eta$. -/
def fullConnection
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (I J : Fin 10) : ℝ :=
  if hI : (I : ℕ) < 4 then
    if hJ : (J : ℕ) < 4 then
      eta I * omega x alpha ⟨I, hI⟩ ⟨J, hJ⟩
    else
      eta I * H x alpha ⟨I, hI⟩ ⟨J - 4, by omega⟩
  else
    if hJ : (J : ℕ) < 4 then
      -(H x alpha ⟨J, hJ⟩ ⟨I - 4, by omega⟩)
    else
      A x alpha ⟨I - 4, by omega⟩ ⟨J - 4, by omega⟩

theorem fullConnection_tangent_tangent
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu nu : Fin 4) :
    fullConnection omega H A x alpha (tangentIdx mu) (tangentIdx nu) =
      eta (tangentIdx mu) * omega x alpha mu nu := by
  simp [fullConnection, tangentIdx, mu.isLt, nu.isLt]

theorem fullConnection_tangent_normal
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) (j : Fin 6) :
    fullConnection omega H A x alpha (tangentIdx mu) (normalIdx j) =
      eta (tangentIdx mu) * H x alpha mu j := by
  simp [fullConnection, tangentIdx, normalIdx, mu.isLt]

theorem fullConnection_normal_tangent
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i : Fin 6) (nu : Fin 4) :
    fullConnection omega H A x alpha (normalIdx i) (tangentIdx nu) =
      -(H x alpha nu i) := by
  simp [fullConnection, tangentIdx, normalIdx, nu.isLt]

theorem fullConnection_normal_normal
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i j : Fin 6) :
    fullConnection omega H A x alpha (normalIdx i) (normalIdx j) =
      A x alpha i j := by
  simp [fullConnection, normalIdx]

/-- Antisymmetry $\omega_{\alpha IJ} = -\omega_{\alpha JI}$ of the lowered connection 1-form
$\omega_{\alpha IJ} = \omega_{\alpha I}{}^{K} \eta_{KJ}$ when $\omega$ and $A$ are antisymmetric. -/
theorem fullConnection_lowered_antisymm
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (I J : Fin 10) :
    fullConnection omega H A x alpha I J * eta J =
      -(fullConnection omega H A x alpha J I * eta I) := by
  rcases eq_tangentIdx_or_normalIdx I with ⟨mu, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases eq_tangentIdx_or_normalIdx J with ⟨nu, rfl⟩ | ⟨j, rfl⟩
  · simp only [fullConnection_tangent_tangent, homega x alpha mu nu]
    ring
  · simp only [fullConnection_tangent_normal, fullConnection_normal_tangent, eta_normalIdx]
    ring
  · simp only [fullConnection_normal_tangent, fullConnection_tangent_normal, eta_normalIdx]
    ring
  · simp only [fullConnection_normal_normal, eta_normalIdx, hA x alpha i j]
    ring

/-- Cartan moving frame differential system on an open coordinate domain $U \subseteq \mathbb{R}^4$:
$\partial_\alpha \mathbf{q} = \sum_{\mu=0}^3 \vartheta_\alpha{}^\mu \mathbf{e}_\mu$ and
$\partial_\alpha \mathbf{e}_I = \sum_{J=0}^9 \omega_{\alpha I}{}^J \mathbf{e}_J$, together with
orthonormality $\mathbf{e}_I \cdot \mathbf{e}_J = \eta_{IJ}$. -/
def IsMovingFrame
    (U : Set (Fin 4 → ℝ))
    (q : (Fin 4 → ℝ) → (Fin 10 → ℝ))
    (e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ))
    (theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) : Prop :=
  (∀ x ∈ U, ∀ I J : Fin 10,
    minkowskiInner (e x I) (e x J) = if I = J then eta I else 0) ∧
  (∀ x ∈ U, DifferentiableAt ℝ q x) ∧
  (∀ x ∈ U, ∀ alpha : Fin 4, ∀ K : Fin 10,
    fderiv ℝ (fun y ↦ q y K) x (Pi.single alpha 1) =
      ∑ mu : Fin 4, theta x alpha mu * e x (tangentIdx mu) K) ∧
  (∀ x ∈ U, ∀ I : Fin 10, DifferentiableAt ℝ (fun y ↦ e y I) x) ∧
  (∀ x ∈ U, ∀ alpha : Fin 4, ∀ I : Fin 10,
    fderiv ℝ (fun y ↦ e y I) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection omega H A x alpha I J • e x J)

theorem isMovingFrame_iff
    (U : Set (Fin 4 → ℝ))
    (q : (Fin 4 → ℝ) → (Fin 10 → ℝ))
    (e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ))
    (theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) :
    IsMovingFrame U q e theta omega H A ↔
      (∀ x ∈ U, ∀ I J : Fin 10,
        minkowskiInner (e x I) (e x J) = if I = J then eta I else 0) ∧
      (∀ x ∈ U, DifferentiableAt ℝ q x) ∧
      (∀ x ∈ U, ∀ alpha : Fin 4, ∀ K : Fin 10,
        fderiv ℝ (fun y ↦ q y K) x (Pi.single alpha 1) =
          ∑ mu : Fin 4, theta x alpha mu * e x (tangentIdx mu) K) ∧
      (∀ x ∈ U, ∀ I : Fin 10, DifferentiableAt ℝ (fun y ↦ e y I) x) ∧
      (∀ x ∈ U, ∀ alpha : Fin 4, ∀ I : Fin 10,
        fderiv ℝ (fun y ↦ e y I) x (Pi.single alpha 1) =
          ∑ J : Fin 10, fullConnection omega H A x alpha I J • e x J) := by
  unfold IsMovingFrame
  rfl

/-- Intrinsic curvature 2-form components
$R_{\alpha\beta}{}^{\mu\nu} = \partial_\alpha \omega_\beta{}^{\mu\nu} -
\partial_\beta \omega_\alpha{}^{\mu\nu} -
\sum_\sigma \eta_{\sigma\sigma}(\omega_\alpha{}^{\mu\sigma}\omega_\beta{}^{\sigma\nu} -
\omega_\beta{}^{\mu\sigma}\omega_\alpha{}^{\sigma\nu})$. -/
noncomputable def intrinsicCurvature
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ omega y beta mu nu) x (Pi.single alpha 1) -
  fderiv ℝ (fun y ↦ omega y alpha mu nu) x (Pi.single beta 1) -
  ∑ sigma : Fin 4, eta (tangentIdx sigma) *
    (omega x alpha mu sigma * omega x beta sigma nu -
     omega x beta mu sigma * omega x alpha sigma nu)

theorem intrinsicCurvature_def
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    intrinsicCurvature omega x alpha beta mu nu =
      fderiv ℝ (fun y ↦ omega y beta mu nu) x (Pi.single alpha 1) -
      fderiv ℝ (fun y ↦ omega y alpha mu nu) x (Pi.single beta 1) -
      ∑ sigma : Fin 4, eta (tangentIdx sigma) *
        (omega x alpha mu sigma * omega x beta sigma nu -
         omega x beta mu sigma * omega x alpha sigma nu) := by
  unfold intrinsicCurvature
  rfl

/-- Normal bundle curvature 2-form components
$F_{\alpha\beta}{}^{ij} = \partial_\alpha A_\beta{}^{ij} -
\partial_\beta A_\alpha{}^{ij} -
\sum_k (A_\alpha{}^{ik} A_\beta{}^{kj} - A_\beta{}^{ik} A_\alpha{}^{kj})$. -/
noncomputable def normalCurvature
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) : ℝ :=
  fderiv ℝ (fun y ↦ A y beta i j) x (Pi.single alpha 1) -
  fderiv ℝ (fun y ↦ A y alpha i j) x (Pi.single beta 1) -
  ∑ k : Fin 6, (A x alpha i k * A x beta k j - A x beta i k * A x alpha k j)

theorem normalCurvature_def
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) :
    normalCurvature A x alpha beta i j =
      fderiv ℝ (fun y ↦ A y beta i j) x (Pi.single alpha 1) -
      fderiv ℝ (fun y ↦ A y alpha i j) x (Pi.single beta 1) -
      ∑ k : Fin 6, (A x alpha i k * A x beta k j - A x beta i k * A x alpha k j) := by
  unfold normalCurvature
  rfl

/-- Gauss equation residual:
$R_{\alpha\beta}{}^{\mu\nu} +
\sum_i (H_\alpha{}^{\mu i} H_\beta{}^{\nu i} - H_\beta{}^{\mu i} H_\alpha{}^{\nu i})$. -/
noncomputable def gaussResidual
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) : ℝ :=
  intrinsicCurvature omega x alpha beta mu nu +
  ∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)

theorem gaussResidual_def
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    gaussResidual omega H x alpha beta mu nu =
      intrinsicCurvature omega x alpha beta mu nu +
      ∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i) := by
  unfold gaussResidual
  rfl

/-- Codazzi equation residual:
$\partial_\alpha H_\beta{}^{\mu j} - \partial_\beta H_\alpha{}^{\mu j} -
\sum_\sigma \eta_{\sigma\sigma}(\omega_\alpha{}^{\mu\sigma} H_\beta{}^{\sigma j} -
\omega_\beta{}^{\mu\sigma} H_\alpha{}^{\sigma j}) -
\sum_k (H_\alpha{}^{\mu k} A_\beta{}^{kj} - H_\beta{}^{\mu k} A_\alpha{}^{kj})$. -/
noncomputable def codazziResidual
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu : Fin 4) (j : Fin 6) : ℝ :=
  fderiv ℝ (fun y ↦ H y beta mu j) x (Pi.single alpha 1) -
  fderiv ℝ (fun y ↦ H y alpha mu j) x (Pi.single beta 1) -
  ∑ sigma : Fin 4, eta (tangentIdx sigma) *
    (omega x alpha mu sigma * H x beta sigma j -
     omega x beta mu sigma * H x alpha sigma j) -
  ∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j)

theorem codazziResidual_def
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta mu : Fin 4) (j : Fin 6) :
    codazziResidual omega H A x alpha beta mu j =
      fderiv ℝ (fun y ↦ H y beta mu j) x (Pi.single alpha 1) -
      fderiv ℝ (fun y ↦ H y alpha mu j) x (Pi.single beta 1) -
      ∑ sigma : Fin 4, eta (tangentIdx sigma) *
        (omega x alpha mu sigma * H x beta sigma j -
         omega x beta mu sigma * H x alpha sigma j) -
      ∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j) := by
  unfold codazziResidual
  rfl

/-- Ricci equation residual:
$F_{\alpha\beta}{}^{ij} +
\sum_\mu \eta_{\mu\mu}(H_\alpha{}^{\mu i} H_\beta{}^{\mu j} -
H_\beta{}^{\mu i} H_\alpha{}^{\mu j})$. -/
noncomputable def ricciResidual
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) : ℝ :=
  normalCurvature A x alpha beta i j +
  ∑ mu : Fin 4, eta (tangentIdx mu) *
    (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j)

theorem ricciResidual_def
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) :
    ricciResidual H A x alpha beta i j =
      normalCurvature A x alpha beta i j +
      ∑ mu : Fin 4, eta (tangentIdx mu) *
        (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j) := by
  unfold ricciResidual
  rfl

/-- A spin field $\psi : \mathbb{R}^4 \to Cl_{1,9}$ on $U$ is an even-grade Clifford
multivector field satisfying $\tilde{\psi}\psi = 1$ and $\tilde{\psi}\hat{e}_I\psi \in Cl_{1,9}^1$
for every ambient index $I \in \{0,\dots,9\}$. -/
def IsSpinField (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → Cl19) : Prop :=
  (∀ x ∈ U, ψ x ∈ evenOdd minkowskiForm 0) ∧
  (∀ x ∈ U, reverse (ψ x) * ψ x = 1) ∧
  (∀ x ∈ U, ∀ I : Fin 10,
    reverse (ψ x) * eHat I * ψ x ∈ LinearMap.range (ι minkowskiForm))

theorem isSpinField_iff (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → Cl19) :
    IsSpinField U ψ ↔
      (∀ x ∈ U, ψ x ∈ evenOdd minkowskiForm 0) ∧
      (∀ x ∈ U, reverse (ψ x) * ψ x = 1) ∧
      (∀ x ∈ U, ∀ I : Fin 10,
        reverse (ψ x) * eHat I * ψ x ∈ LinearMap.range (ι minkowskiForm)) := by
  unfold IsSpinField
  rfl

/-- The deformed orthonormal moving frame $\mathbf{e}_I(x) = \tilde{\psi}(x)\hat{e}_I\psi(x)$
extracted as a vector in $\mathbb{R}^{1,9}$ via `CliffordAlgebra.ιInv`. -/
noncomputable def deformedFrame
    (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) (I : Fin 10) : Fin 10 → ℝ :=
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ιInv minkowskiForm (reverse (ψ x) * eHat I * ψ x)

theorem deformedFrame_def
    (ψ : (Fin 4 → ℝ) → Cl19) (x : Fin 4 → ℝ) (I : Fin 10) :
    deformedFrame ψ x I =
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
      ιInv minkowskiForm (reverse (ψ x) * eHat I * ψ x) := by
  unfold deformedFrame
  rfl

theorem ι_deformedFrame
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    (hψ : IsSpinField U ψ) {x : Fin 4 → ℝ} (hx : x ∈ U) (I : Fin 10) :
    ι minkowskiForm (deformedFrame ψ x I) = reverse (ψ x) * eHat I * ψ x := by
  rw [deformedFrame_def]
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact ι_ιInv_of_mem minkowskiForm (hψ.2.2 x hx I)

/-- Bivector connection generator $\Omega_\alpha(x)$ appearing on the right-hand side of the
Killing spin field equation:
$\Omega_\alpha = \frac{1}{4}\sum_{\nu,\sigma} \omega_\alpha{}^{\nu\sigma}\hat{e}_\nu\hat{e}_\sigma
+ \frac{1}{2}\sum_{\nu,i} H_\alpha{}^{\nu i}\hat{e}_\nu\hat{e}_i
+ \frac{1}{4}\sum_{i,j} A_\alpha{}^{ij}\hat{e}_i\hat{e}_j$. -/
noncomputable def killingBivector
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) : Cl19 :=
  ((1 / 4 : ℝ) • ∑ nu : Fin 4, ∑ sigma : Fin 4,
      omega x alpha nu sigma • (eHat (tangentIdx nu) * eHat (tangentIdx sigma))) +
  ((1 / 2 : ℝ) • ∑ nu : Fin 4, ∑ i : Fin 6,
      H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) +
  ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
      A x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j)))

theorem killingBivector_def
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha : Fin 4) :
    killingBivector omega H A x alpha =
      ((1 / 4 : ℝ) • ∑ nu : Fin 4, ∑ sigma : Fin 4,
          omega x alpha nu sigma • (eHat (tangentIdx nu) * eHat (tangentIdx sigma))) +
      ((1 / 2 : ℝ) • ∑ nu : Fin 4, ∑ i : Fin 6,
          H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
          A x alpha i j • (eHat (normalIdx i) * eHat (normalIdx j))) := by
  unfold killingBivector
  rfl

/-- The Killing spin field equation $\partial_\alpha \psi(x) = \Omega_\alpha(x) \psi(x)$ on an
open coordinate domain $U \subseteq \mathbb{R}^4$. -/
def SatisfiesKillingSpinEq
    (U : Set (Fin 4 → ℝ))
    (ψ : (Fin 4 → ℝ) → Cl19)
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableClAt ψ x) ∧
  (∀ x ∈ U, ∀ alpha : Fin 4,
    partialCl alpha ψ x = killingBivector omega H A x alpha * ψ x)

theorem satisfiesKillingSpinEq_iff
    (U : Set (Fin 4 → ℝ))
    (ψ : (Fin 4 → ℝ) → Cl19)
    (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) :
    SatisfiesKillingSpinEq U ψ omega H A ↔
      (∀ x ∈ U, DifferentiableClAt ψ x) ∧
      (∀ x ∈ U, ∀ alpha : Fin 4,
        partialCl alpha ψ x = killingBivector omega H A x alpha * ψ x) := by
  unfold SatisfiesKillingSpinEq
  rfl

end

end Papers.arxiv_2406_12855
