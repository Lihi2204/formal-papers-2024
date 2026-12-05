module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.Lie.Nilpotent
public import Papers.arxiv_2410_04791.AbelianKahler

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Counterexamples and Sharp Repairs for Source Discrepancies

Constructive finite-dimensional Lie algebra witnesses demonstrating the two computational errata in
Section 4 of Kexiang Cao and Fangyang Zheng, *"Streets-Tian Conjecture on Lie algebras with
codimension $2$ abelian ideals"* (`arXiv:2410.04791v1`), together with their sharp repaired forms
and joint intended-domain non-vacuity check for
`exists_isKahlerMetric_of_isHermitianSymplecticMetric`.

## Main declarations

- **Erratum 1 (`main.tex:468`, Subcase 2 exponent $\delta'^3$ vs. $\delta'^4$)**:
  `Papers.arxiv_2410_04791.Witness4` carries a $4$-dimensional unimodular real Lie algebra with
  codimension-$2$ abelian ideal, abelian quotient, integrable complex structure $J$, Hermitian
  metric $g$ with $\delta = 1/2$ and $\delta' = \sqrt{3}/2$, admissible frame $e$, and Subcase 2
  constants ($c' = 0$, $b = 1 \neq 0$). Under the unitary head change $U_2$,
  `Papers.arxiv_2410_04791.erratum1_subcase2_exponent_counterexample` proves that
  $\tilde{E}_1 = (\kappa / \delta'^3) \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ and
  $\tilde{D}^1_{21} = \kappa / \delta'^3 \neq \kappa / \delta'^4$.
- **Erratum 2 (`main.tex:513–517`, frame perturbation sign $+a$ vs. $-a$)**:
  `Papers.arxiv_2410_04791.Witness6` carries a $6$-dimensional non-nilpotent, unimodular
  Hermitian-symplectic Lie algebra with codimension-$2$ abelian ideal, abelian quotient, rank
  $r_0 = 0$, and admissible frame $e$ satisfying $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$ for
  $a_1 = 1$, $a_2 = 0$.
  `Papers.arxiv_2410_04791.erratum2_plus_sign_not_kahler` proves that the paper's `+a`
  perturbation $\tilde{e}_\alpha = e_\alpha + \sum_r a_{\alpha r} e_r$ yields
  $\tilde{v}^1_1 = 2/\sqrt{2} \neq 0$ and non-vanishing Chern torsion, hence **not** a Kähler
  metric, whereas `Papers.arxiv_2410_04791.erratum2_minus_sign_kahler` proves that the
  repaired `-a` perturbation yields a Kähler metric.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 4):
- Line 468 (Subcase 2 $\tilde{E}_1$ formula): `erratum1_subcase2_exponent_counterexample`.
- Lines 513–517 ($r_0 = 0$ Kähler perturbation): `erratum2_plus_sign_not_kahler`,
  `erratum2_minus_sign_kahler`, and `witness6_joint_nonvacuity`.

## Formalization Notes

Documents and refutes on genuine unimodular Lie-algebraic witnesses the $\delta'^{-4}$ exponent at
`main.tex:468` (sharp value $\delta'^{-3}$) and the `+a` perturbation sign at `main.tex:515`
(sharp sign `-a`).
-/

@[expose] public section

namespace Papers.arxiv_2410_04791

noncomputable section

open scoped ComplexConjugate Matrix TensorProduct

private lemma fin2_cases (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

/-- Index embedding `Fin 3 → Fin 6` for the admissible frame vectors on `Witness6`. -/
def w6Idx (k : Fin 3) : Fin 6 := ⟨k.1, by omega⟩

@[simp] private lemma w6Idx_zero : w6Idx 0 = 0 := rfl
@[simp] private lemma w6Idx_one : w6Idx 1 = 1 := rfl
@[simp] private lemma w6Idx_two : w6Idx 2 = 2 := rfl

private lemma sqrt_two_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_two_ne' : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr sqrt_two_pos'.ne'

private lemma sqrt_two_sq' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-! ### 1. Erratum 1: $4$-Dimensional Witness for the Subcase 2 Exponent (`main.tex:468`) -/

section Erratum1Witness

/-- Explicit $4$-dimensional real vector space carrying the witness Lie algebra for Erratum 1. -/
@[ext]
structure Witness4 where
  /-- Coordinate vector in `Fin 4 → ℝ`. -/
  val : Fin 4 → ℝ

instance : Zero Witness4 := ⟨⟨0⟩⟩
instance : Add Witness4 := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance : Neg Witness4 := ⟨fun u ↦ ⟨-u.val⟩⟩
instance : Sub Witness4 := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance : SMul ℕ Witness4 := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance : SMul ℤ Witness4 := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance : SMul ℝ Witness4 := ⟨fun r u ↦ ⟨r • u.val⟩⟩

@[simp] private lemma witness4_zero (i : Fin 4) : (0 : Witness4).val i = 0 := rfl
@[simp] private lemma witness4_add (u v : Witness4) (i : Fin 4) :
    (u + v).val i = u.val i + v.val i := rfl
@[simp] private lemma witness4_neg (u : Witness4) (i : Fin 4) : (-u).val i = -u.val i := rfl
@[simp] private lemma witness4_sub (u v : Witness4) (i : Fin 4) :
    (u - v).val i = u.val i - v.val i := rfl
@[simp] private lemma witness4_nsmul (n : ℕ) (u : Witness4) (i : Fin 4) :
    (n • u).val i = n * u.val i := by change (n • u.val) i = _; simp
@[simp] private lemma witness4_zsmul (n : ℤ) (u : Witness4) (i : Fin 4) :
    (n • u).val i = n * u.val i := by change (n • u.val) i = _; simp
@[simp] private lemma witness4_smul (r : ℝ) (u : Witness4) (i : Fin 4) :
    (r • u).val i = r * u.val i := rfl

instance instAddCommGroupWitness4 : AddCommGroup Witness4 where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero _ := by ext i; simp
  nsmul_succ _ _ := by ext i; simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext i; simp
  zsmul_succ' _ _ := by ext i; simp [add_mul]
  zsmul_neg' _ _ := by ext i; simp [add_mul]

instance instModuleWitness4 : Module ℝ Witness4 where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

/-- Coordinate equivalence `Witness4 ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def witness4Equiv : Witness4 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := Witness4.val
  invFun := Witness4.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalWitness4 : FiniteDimensional ℝ Witness4 :=
  Module.Finite.equiv witness4Equiv.symm

/-- Bilinear Lie bracket on `Witness4`: $[J x, x] = y$, $2$-step nilpotent. -/
def bracket4 : Witness4 →ₗ[ℝ] Witness4 →ₗ[ℝ] Witness4 :=
  LinearMap.mk₂ ℝ (fun u w ↦ ⟨![0, u.val 2 * w.val 0 - w.val 2 * u.val 0, 0, 0]⟩)
    (fun u₁ u₂ w ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r u w ↦ by ext i; fin_cases i <;> simp; ring)
    (fun u w₁ w₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r u w ↦ by ext i; fin_cases i <;> simp; ring)

instance instLieRingWitness4 : LieRing Witness4 :=
  LinearMap.lieRingOfBracket bracket4
    (fun u ↦ by ext i; fin_cases i <;> simp [bracket4])
    (fun u v w ↦ by ext i; fin_cases i <;> simp [bracket4])

instance instLieAlgebraWitness4 : LieAlgebra ℝ Witness4 :=
  LinearMap.lieAlgebraOfBracket bracket4
    (fun u ↦ by ext i; fin_cases i <;> simp [bracket4])
    (fun u v w ↦ by ext i; fin_cases i <;> simp [bracket4])

private lemma witness4_lie_val (u w : Witness4) :
    ⁅u, w⁆.val = ![0, u.val 2 * w.val 0 - w.val 2 * u.val 0, 0, 0] := rfl

/-- Standard basis vector $e_k$ of `Witness4`. -/
def w4Basis (k : Fin 4) : Witness4 := ⟨Pi.single k 1⟩

/-- Standard complex structure on `Witness4`: $J e_0 = e_2$, $J e_1 = e_3$. -/
def J4 : Module.End ℝ Witness4 where
  toFun u := ⟨![-u.val 2, -u.val 3, u.val 0, u.val 1]⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private lemma J4_val (u : Witness4) :
    (J4 u).val = ![-u.val 2, -u.val 3, u.val 0, u.val 1] := rfl

/-- Integrability of `J4` on `Witness4`. -/
theorem isComplexLieStructure_J4 :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ Witness4) J4 := by
  rw [isComplexLieStructure_iff_integrability]
  refine ⟨?_, fun u w ↦ ?_⟩
  · ext u i; fin_cases i <;> simp [J4]
  · ext i; fin_cases i <;> simp [witness4_lie_val, J4_val] <;> ring

/-- `Witness4` is unimodular. -/
theorem isUnimodular_witness4 : LieAlgebra.IsUnimodular ℝ Witness4 := by
  refine ⟨fun u ↦ ?_⟩
  let b : Module.Basis (Fin 4) ℝ Witness4 := (Pi.basisFun ℝ (Fin 4)).map witness4Equiv.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  have hdiag : ∀ i : Fin 4, b.repr ⁅u, b i⁆ i = 0 := fun i ↦ by
    have hbi : b i = ⟨Pi.single i 1⟩ := by simp [b, witness4Equiv]
    have hrepr : ∀ z : Witness4, b.repr z i = z.val i := fun z ↦ by
      simp [b, witness4Equiv]
    rw [hrepr, hbi]
    fin_cases i <;> simp [witness4_lie_val]
  simp [hdiag]

/-- Codimension-$2$ abelian ideal $\mathfrak{a}_4 = \mathrm{span}\{e_0, e_1\}$ on `Witness4`. -/
def ideal4 : LieIdeal ℝ Witness4 where
  carrier := {v | v.val 2 = 0 ∧ v.val 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem {u v} _ := by simp [witness4_lie_val]

theorem isLieAbelian_ideal4 : IsLieAbelian ideal4 := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  ext i; fin_cases i <;> simp [witness4_lie_val, hu.1, hv.1]

theorem isLieAbelian_quotient_ideal4 : IsLieAbelian (Witness4 ⧸ ideal4) := by
  refine ⟨fun u' v' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := ideal4.surjective_mkQ u'
  obtain ⟨v, rfl⟩ := ideal4.surjective_mkQ v'
  rw [← LieHom.map_lie, ideal4.mkQ_eq_zero]
  simp [ideal4, witness4_lie_val]

theorem finrank_quotient_ideal4 : Module.finrank ℝ (Witness4 ⧸ ideal4) = 2 := by
  let q : Witness4 →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![u.val 2, u.val 3]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker q = ideal4.toSubmodule := by
    ext u
    simp only [LinearMap.mem_ker, funext_iff, Fin.forall_fin_two, q, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hsurj : Function.Surjective q := fun f ↦ ⟨⟨![0, 0, f 0, f 1]⟩, by
    ext i; fin_cases i <;> simp [q]⟩
  have e : (Witness4 ⧸ ideal4) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective q hsurj)
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem map_J4_ideal4_ne : Submodule.map J4 ideal4.toSubmodule ≠ ideal4.toSubmodule := by
  intro heq
  have hmem : J4 (w4Basis 0) ∈ ideal4.toSubmodule := by
    rw [← heq]; exact ⟨w4Basis 0, ⟨rfl, rfl⟩, rfl⟩
  have h0 : (J4 (w4Basis 0)).val 2 = 0 := hmem.1
  simp [J4, w4Basis] at h0

/-- Hermitian metric on `(Witness4, J4)` with $\delta = g(J x, y) = 1/2$, $\delta' = \sqrt{3}/2$. -/
def g4 : LinearMap.BilinForm ℝ Witness4 :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ (∑ i : Fin 4, u.val i * w.val i) -
      (1 / 2 : ℝ) * (u.val 0 * w.val 3 - u.val 2 * w.val 1 +
        u.val 3 * w.val 0 - u.val 1 * w.val 2))
    (fun u₁ u₂ w ↦ by simp only [witness4_add, Fin.sum_univ_four]; ring)
    (fun r u w ↦ by simp only [witness4_smul, Fin.sum_univ_four]; ring)
    (fun u w₁ w₂ ↦ by simp only [witness4_add, Fin.sum_univ_four]; ring)
    (fun r u w ↦ by simp only [witness4_smul, Fin.sum_univ_four]; ring)

theorem isHermitianMetric_g4 : IsHermitianMetric J4 g4 := by
  refine ⟨⟨fun u w ↦ by simp [g4, Fin.sum_univ_four]; ring⟩, fun u hu ↦ ?_,
    fun u w ↦ by simp [g4, J4_val, Fin.sum_univ_four]; ring⟩
  have hsq : g4 u u = (u.val 0 - u.val 3 / 2) ^ 2 + (3 / 4 : ℝ) * u.val 3 ^ 2 +
      (u.val 1 + u.val 2 / 2) ^ 2 + (3 / 4 : ℝ) * u.val 2 ^ 2 := by
    simp [g4, Fin.sum_univ_four]; ring
  rw [hsq]
  by_contra hle
  push Not at hle
  have h0 : (u.val 0 - u.val 3 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u.val 3), sq_nonneg (u.val 1 + u.val 2 / 2), sq_nonneg (u.val 2)]
  have h3 : u.val 3 ^ 2 = 0 := by
    nlinarith [sq_nonneg (u.val 0 - u.val 3 / 2), sq_nonneg (u.val 1 + u.val 2 / 2),
      sq_nonneg (u.val 2)]
  have h1 : (u.val 1 + u.val 2 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u.val 0 - u.val 3 / 2), sq_nonneg (u.val 3), sq_nonneg (u.val 2)]
  have h2 : u.val 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (u.val 0 - u.val 3 / 2), sq_nonneg (u.val 3),
      sq_nonneg (u.val 1 + u.val 2 / 2)]
  have hv2 : u.val 2 = 0 := sq_eq_zero_iff.mp h2
  have hv3 : u.val 3 = 0 := sq_eq_zero_iff.mp h3
  have hv0 : u.val 0 = 0 := by linarith [sq_eq_zero_iff.mp h0]
  have hv1 : u.val 1 = 0 := by linarith [sq_eq_zero_iff.mp h1]
  exact hu (by ext i; fin_cases i <;> assumption)

private lemma idealAJ_witness4_eq_bot : idealAJ J4 ideal4 = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hu, hJu⟩
  rcases Submodule.mem_map.mp hJu with ⟨w, hw, rfl⟩
  ext i; fin_cases i
  · simpa [J4] using hw.1
  · simpa [J4] using hw.2
  · exact hu.1
  · exact hu.2

/-- **Erratum 1 counterexample (`main.tex:468`)**: on the $4$-dimensional unimodular witness
`Witness4` in Case 2, Subcase 2 ($c' = 0$, $b = 1 \neq 0$, $\delta = 1/2$, $\delta' = \sqrt{3}/2$),
the unitary head frame change $U_2 = \delta' \begin{bmatrix} 1 & t \\ t & 1 \end{bmatrix}$ yields
$\tilde{E}_1 = \frac{\kappa}{\delta'^3} \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ and
$\tilde{E}_2 = 0$, so $\tilde{D}^1_{21} = \kappa / \delta'^3 \neq \kappa / \delta'^4$ (refuting
the $\delta'^{-4}$ exponent printed at `main.tex:468`). -/
theorem erratum1_subcase2_exponent_counterexample :
    let _ := isUnimodular_witness4
    let _ := isLieAbelian_ideal4
    let _ := isLieAbelian_quotient_ideal4
    have hJ := isComplexLieStructure_J4
    have hn : 2 ≤ 2 := le_rfl
    let x := w4Basis 0
    let y := w4Basis 1
    ∃ (e : Fin 2 → ℂ ⊗[ℝ] Witness4) (hadm : IsAdmissibleFrame J4 g4 ideal4 hn e x y),
      HasBracketConstants J4 ideal4 x y 0 1 0 0 0 0 ∧
      paramDelta J4 g4 x y = 1 / 2 ∧
      paramDeltaPrime J4 g4 x y = Real.sqrt 3 / 2 ∧
      let δ'C : ℂ := (paramDeltaPrime J4 g4 x y : ℂ)
      let t : ℂ := paramT J4 g4 x y
      let κ : ℂ := Complex.I * δ'C / (Real.sqrt 2 : ℂ)
      let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![δ'C, δ'C * t], ![δ'C * t, δ'C]]
      ∃ (hU₂ : U₂ * U₂ᴴ = 1) (hU₂' : U₂ᴴ * U₂ = 1),
        let he' := isUnitaryFrame_transformFrame hadm.isUnitaryFrame hU₂ hU₂'
        blockE hn hJ.1 he'.isFrame 0 = (κ / δ'C ^ 3) • Matrix.of ![![0, 0], ![1, 0]] ∧
        blockE hn hJ.1 he'.isFrame 1 = 0 ∧
        (∑ γ : Fin 2, U₂ 0 γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) =
          (κ / δ'C ^ 3) • Matrix.of ![![0, 0], ![1, 0]] ∧
        (∑ γ : Fin 2, U₂ 1 γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) = 0 ∧
        blockE hn hJ.1 he'.isFrame 0 1 0 ≠ κ / δ'C ^ 4 := by
  let _ := isUnimodular_witness4
  let _ := isLieAbelian_ideal4
  let _ := isLieAbelian_quotient_ideal4
  have hJ := isComplexLieStructure_J4
  have hg := isHermitianMetric_g4
  have hn : 2 ≤ 2 := le_rfl
  let x := w4Basis 0
  let y := w4Basis 1
  have hdim : 2 * 2 = Module.finrank ℝ Witness4 := by
    rw [witness4Equiv.finrank_eq, Module.finrank_fin_fun]
  have hx_mem : x ∈ ideal4 := ⟨rfl, rfl⟩
  have hy_mem : y ∈ ideal4 := ⟨rfl, rfl⟩
  have hx_orth : ∀ z ∈ idealAJ J4 ideal4, g4 x z = 0 := fun z hz ↦ by
    rw [idealAJ_witness4_eq_bot, Submodule.mem_bot] at hz; simp [hz]
  have hy_orth : ∀ z ∈ idealAJ J4 ideal4, g4 y z = 0 := fun z hz ↦ by
    rw [idealAJ_witness4_eq_bot, Submodule.mem_bot] at hz; simp [hz]
  have hx_norm : g4 x x = 1 := by simp [g4, x, w4Basis, Fin.sum_univ_four]
  have hy_norm : g4 y y = 1 := by simp [g4, y, w4Basis, Fin.sum_univ_four]
  have hxy_orth : g4 x y = 0 := by simp [g4, x, y, w4Basis, Fin.sum_univ_four]
  obtain ⟨e, hadm⟩ := exists_isAdmissibleFrame hJ.1 hg finrank_quotient_ideal4
    map_J4_ideal4_ne hdim hn hx_mem hy_mem hx_orth hy_orth hx_norm hy_norm hxy_orth
  have hδ : paramDelta J4 g4 x y = 1 / 2 := by
    rw [paramDelta_def]
    simp [g4, J4_val, x, y, w4Basis, Fin.sum_univ_four]
  have hδ' : paramDeltaPrime J4 g4 x y = Real.sqrt 3 / 2 := by
    rw [paramDeltaPrime_def, hδ]
    have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 := by norm_num
    rw [h34, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hbc : HasBracketConstants J4 ideal4 x y 0 1 0 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [idealAJ_witness4_eq_bot, Submodule.mem_bot]
      ext i; fin_cases i <;> simp [witness4_lie_val, J4_val, x, y, w4Basis]
    · rw [idealAJ_witness4_eq_bot, Submodule.mem_bot]
      ext i; fin_cases i <;> simp [witness4_lie_val, J4_val, x, y, w4Basis]
    · rw [idealAJ_witness4_eq_bot, Submodule.mem_bot]
      ext i; fin_cases i <;> simp [witness4_lie_val, J4_val, x, y, w4Basis]
    · rw [idealAJ_witness4_eq_bot, Submodule.mem_bot]
      ext i; fin_cases i <;> simp [witness4_lie_val, J4_val, x, y, w4Basis]
    · refine ⟨by simp [witness4_lie_val, J4_val, x, y, w4Basis],
        by simp [witness4_lie_val, J4_val, x, y, w4Basis]⟩
  let δC : ℂ := (paramDelta J4 g4 x y : ℂ)
  let δ'C : ℂ := (paramDeltaPrime J4 g4 x y : ℂ)
  let t : ℂ := paramT J4 g4 x y
  let κ : ℂ := Complex.I * δ'C / (Real.sqrt 2 : ℂ)
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![δ'C, δ'C * t], ![δ'C * t, δ'C]]
  have hδ'_pos : 0 < paramDeltaPrime J4 g4 x y := hadm.paramDeltaPrime_pos hJ.1 hg
  have hδ'C_ne : δ'C ≠ 0 := Complex.ofReal_ne_zero.mpr hδ'_pos.ne'
  have hδsq : δ'C ^ 2 = 1 - δC ^ 2 := by
    change ((paramDeltaPrime J4 g4 x y : ℝ) : ℂ) ^ 2 = 1 - ((paramDelta J4 g4 x y : ℝ) : ℂ) ^ 2
    exact_mod_cast hadm.sq_paramDeltaPrime hJ.1 hg
  have ht_eq : t = Complex.I * δC / δ'C := rfl
  have hδ'C_star : star δ'C = δ'C := Complex.conj_ofReal _
  have ht_star : star t = -t := star_paramT J4 g4 x y
  have h1mt2 : δ'C ^ 2 * (1 - t ^ 2) = 1 := by
    rw [ht_eq]; field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
  have hU₂ : U₂ * U₂ᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp [U₂, star_mul', hδ'C_star, ht_star]; linear_combination h1mt2
    · simp [U₂, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, star_mul', hδ'C_star, ht_star]; linear_combination h1mt2
  have hU₂' : U₂ᴴ * U₂ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp [U₂, star_mul', hδ'C_star, ht_star]; linear_combination h1mt2
    · simp [U₂, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, star_mul', hδ'C_star, ht_star]; linear_combination h1mt2
  have hδ'C_ne' : (paramDeltaPrime J4 g4 x y : ℂ) ≠ 0 := hδ'C_ne
  have hE0_mat : blockE hn hJ.1 hadm.isFrame 0 =
      Matrix.of ![![-κ * t, -κ * t ^ 2], ![κ, κ * t]] := by
    ext row col
    rcases fin2_cases row with rfl | rfl <;> rcases fin2_cases col with rfl | rfl
    · rw [blockE_apply, hadm.structD_head0_head0_head0 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']; rw [Complex.I_sq]; ring
    · rw [blockE_apply, hadm.structD_head1_head0_head0 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']; rw [Complex.I_sq]; ring
    · rw [blockE_apply, hadm.structD_head0_head1_head0 hJ hg hbc]
      simp [κ, δ'C]
    · rw [blockE_apply, hadm.structD_head1_head1_head0 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']; rw [Complex.I_sq]; ring
  have hE1_mat : blockE hn hJ.1 hadm.isFrame 1 = (-t) • blockE hn hJ.1 hadm.isFrame 0 := by
    ext row col
    rw [Matrix.smul_apply, smul_eq_mul, hE0_mat]
    rcases fin2_cases row with rfl | rfl <;> rcases fin2_cases col with rfl | rfl
    · rw [blockE_apply, hadm.structD_head0_head0_head1 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']; rw [Complex.I_sq]; ring
    · rw [blockE_apply, hadm.structD_head1_head0_head1 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']
      ring_nf; rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
    · rw [blockE_apply, hadm.structD_head0_head1_head1 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']; rw [Complex.I_sq]; ring
    · rw [blockE_apply, hadm.structD_head1_head1_head1 hJ hg hbc]
      simp [κ, ht_eq, δC, δ'C]; field_simp [sqrt_two_ne', hδ'C_ne']
      ring_nf; rw [Complex.I_sq]; ring
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
  have hU₂E₀ : U₂ * blockE hn hJ.1 hadm.isFrame 0 * U₂ᴴ = (κ / δ'C ^ 2) • P := by
    ext row col
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hE0_mat]
    rcases fin2_cases row with rfl | rfl <;> rcases fin2_cases col with rfl | rfl
    · simp [U₂, P, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, P, star_mul', hδ'C_star, ht_star]; ring
    · simp [U₂, P, star_mul', hδ'C_star, ht_star]
      field_simp [hδ'C_ne]
      linear_combination (κ * (δ'C ^ 2 * (1 - t ^ 2) + 1)) * h1mt2
    · simp [U₂, P, star_mul', hδ'C_star, ht_star]; ring
  have hsum_eq : ∀ γ' : Fin 2,
      (∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) =
        (U₂ γ' 0 + U₂ γ' 1 * (-t)) • ((κ / δ'C ^ 2) • P) := fun γ' ↦ by
    rw [Fin.sum_univ_two, hE1_mat, Matrix.mul_smul, Matrix.smul_mul, hU₂E₀,
      smul_smul (U₂ γ' 1) (-t), ← add_smul]
  have hsum0 : (∑ γ : Fin 2, U₂ 0 γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) =
      (κ / δ'C ^ 3) • P := by
    rw [hsum_eq 0, smul_smul]
    have hc0 : U₂ 0 0 + U₂ 0 1 * (-t) = δ'C⁻¹ := by
      simp [U₂]; field_simp [hδ'C_ne]; linear_combination h1mt2
    rw [hc0]; congr 1; field_simp [hδ'C_ne]
  have hsum1 : (∑ γ : Fin 2, U₂ 1 γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) = 0 := by
    rw [hsum_eq 1]
    have hc1 : U₂ 1 0 + U₂ 1 1 * (-t) = 0 := by simp [U₂]
    rw [hc1, zero_smul]
  let e' := transformFrame U₂ e
  let he' := isUnitaryFrame_transformFrame hadm.isUnitaryFrame hU₂ hU₂'
  have hE'_eq : ∀ γ' : Fin 2, blockE hn hJ.1 he'.isFrame γ' =
      ∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ) := fun γ' ↦ by
    ext row col
    have hhead : ∀ α : Fin 2, headIdx hn α = α := fun α ↦ Fin.ext (val_headIdx hn α)
    rw [blockE_apply, hhead col, hhead row, hhead γ',
      structD_transformFrame_unitary hJ.1 hg hadm.isUnitaryFrame hU₂ hU₂']
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, blockE_apply, hhead, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          star (U₂ col a) * U₂ row b * U₂ γ' c * structD hJ.1 hadm.isFrame a b c
        = ∑ a : Fin 2, ∑ c : Fin 2, ∑ b : Fin 2,
            U₂ γ' c * (U₂ row b * structD hJ.1 hadm.isFrame a b c * star (U₂ col a)) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ c : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
            U₂ γ' c * (U₂ row b * structD hJ.1 hadm.isFrame a b c * star (U₂ col a)) :=
          Finset.sum_comm
  have hne4 : blockE hn hJ.1 he'.isFrame 0 1 0 ≠ κ / δ'C ^ 4 := by
    rw [hE'_eq 0, hsum0]
    simp only [Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one]
    intro heq
    have hκ_ne : κ ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hδ'C_ne) sqrt_two_ne'
    have hδ'1 : δ'C = 1 := by
      calc
        δ'C = (κ / δ'C ^ 3) * (δ'C ^ 4 / κ) := by field_simp [hδ'C_ne, hκ_ne]
        _ = (κ / δ'C ^ 4) * (δ'C ^ 4 / κ) := by rw [heq]
        _ = 1 := by field_simp [hδ'C_ne, hκ_ne]
    have hre : Real.sqrt 3 / 2 = 1 := by
      have := congrArg Complex.re hδ'1
      simpa [δ'C, hδ'] using this
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact ⟨e, hadm, hbc, hδ, hδ', hU₂, hU₂', (hE'_eq 0).trans hsum0, (hE'_eq 1).trans hsum1,
    hsum0, hsum1, hne4⟩

end Erratum1Witness

/-! ### 2. Erratum 2: $6$-Dimensional Witness for the Perturbation Sign (`main.tex:513–517`) -/

section Erratum2Witness

/-- Explicit $6$-dimensional real vector space carrying the non-nilpotent, unimodular
Hermitian-symplectic witness Lie algebra for Erratum 2 (`main.tex:513–517`). -/
@[ext]
structure Witness6 where
  /-- Coordinate vector in `Fin 6 → ℝ`. -/
  val : Fin 6 → ℝ

instance : Zero Witness6 := ⟨⟨0⟩⟩
instance : Add Witness6 := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance : Neg Witness6 := ⟨fun u ↦ ⟨-u.val⟩⟩
instance : Sub Witness6 := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance : SMul ℕ Witness6 := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance : SMul ℤ Witness6 := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance : SMul ℝ Witness6 := ⟨fun r u ↦ ⟨r • u.val⟩⟩

@[simp] private lemma witness6_zero (i : Fin 6) : (0 : Witness6).val i = 0 := rfl
@[simp] private lemma witness6_add (u v : Witness6) (i : Fin 6) :
    (u + v).val i = u.val i + v.val i := rfl
@[simp] private lemma witness6_neg (u : Witness6) (i : Fin 6) : (-u).val i = -u.val i := rfl
@[simp] private lemma witness6_sub (u v : Witness6) (i : Fin 6) :
    (u - v).val i = u.val i - v.val i := rfl
@[simp] private lemma witness6_nsmul (n : ℕ) (u : Witness6) (i : Fin 6) :
    (n • u).val i = n * u.val i := by change (n • u.val) i = _; simp
@[simp] private lemma witness6_zsmul (n : ℤ) (u : Witness6) (i : Fin 6) :
    (n • u).val i = n * u.val i := by change (n • u.val) i = _; simp
@[simp] private lemma witness6_smul (r : ℝ) (u : Witness6) (i : Fin 6) :
    (r • u).val i = r * u.val i := rfl

instance instAddCommGroupWitness6 : AddCommGroup Witness6 where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero _ := by ext i; simp
  nsmul_succ _ _ := by ext i; simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext i; simp
  zsmul_succ' _ _ := by ext i; simp [add_mul]
  zsmul_neg' _ _ := by ext i; simp [add_mul]

instance instModuleWitness6 : Module ℝ Witness6 where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

/-- Coordinate equivalence `Witness6 ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def witness6Equiv : Witness6 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := Witness6.val
  invFun := Witness6.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalWitness6 : FiniteDimensional ℝ Witness6 :=
  Module.Finite.equiv witness6Equiv.symm

/-- Bilinear Lie bracket on `Witness6` ($0=x, 1=y, 2=u, 3=Jx, 4=Jy, 5=Ju$):
$[Jx, x] = Ju$, $[Jx, u] = Ju$, $[Jx, Ju] = -u$. -/
def bracket6 : Witness6 →ₗ[ℝ] Witness6 →ₗ[ℝ] Witness6 :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ ⟨![0, 0, -(v.val 3 * w.val 5 - w.val 3 * v.val 5), 0, 0,
      v.val 3 * (w.val 0 + w.val 2) - w.val 3 * (v.val 0 + v.val 2)]⟩)
    (fun v₁ v₂ w ↦ by ext i; fin_cases i <;> simp; all_goals ring)
    (fun r v w ↦ by ext i; fin_cases i <;> simp; all_goals ring)
    (fun v w₁ w₂ ↦ by ext i; fin_cases i <;> simp; all_goals ring)
    (fun r v w ↦ by ext i; fin_cases i <;> simp; all_goals ring)

instance instLieRingWitness6 : LieRing Witness6 :=
  LinearMap.lieRingOfBracket bracket6
    (fun v ↦ by ext i; fin_cases i <;> simp [bracket6])
    (fun v₁ v₂ v₃ ↦ by ext i; fin_cases i <;> simp [bracket6]; all_goals ring)

instance instLieAlgebraWitness6 : LieAlgebra ℝ Witness6 :=
  LinearMap.lieAlgebraOfBracket bracket6
    (fun v ↦ by ext i; fin_cases i <;> simp [bracket6])
    (fun v₁ v₂ v₃ ↦ by ext i; fin_cases i <;> simp [bracket6]; all_goals ring)

private lemma witness6_lie_val (v w : Witness6) :
    ⁅v, w⁆.val = ![0, 0, -(v.val 3 * w.val 5 - w.val 3 * v.val 5), 0, 0,
      v.val 3 * (w.val 0 + w.val 2) - w.val 3 * (v.val 0 + v.val 2)] := rfl

/-- Standard basis vector $e_k$ of `Witness6`. -/
def w6Basis (k : Fin 6) : Witness6 := ⟨Pi.single k 1⟩

/-- `Witness6` is not nilpotent (`[Jx, [Jx, u]] = -u`). -/
theorem not_isNilpotent_witness6 : ¬ LieRing.IsNilpotent Witness6 := by
  intro hnil
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ Witness6
  have hstep : ∀ m : ℕ,
      ((LieAlgebra.ad ℝ Witness6 (w6Basis 3)) ^ (2 * m)) (w6Basis 2) =
        ((-1 : ℝ) ^ m) • w6Basis 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, add_comm (2 * m) 2, pow_add, pow_two, mul_apply_eq_comp,
        mul_apply_eq_comp, ih, map_smul, map_smul]
      have h1 : LieAlgebra.ad ℝ Witness6 (w6Basis 3) (w6Basis 2) = w6Basis 5 := by
        ext i; fin_cases i <;> simp [witness6_lie_val, w6Basis]
      have h2 : LieAlgebra.ad ℝ Witness6 (w6Basis 3) (w6Basis 5) = -w6Basis 2 := by
        ext i; fin_cases i <;> simp [witness6_lie_val, w6Basis]
      rw [h1, h2, smul_neg, pow_succ, mul_neg_one, neg_smul]
  have hk_eq := hstep k
  have hzero : ((LieAlgebra.ad ℝ Witness6 (w6Basis 3)) ^ (2 * k)) (w6Basis 2) = 0 := by
    rw [two_mul, pow_add, mul_apply_eq_comp, hk (w6Basis 3)]
    simp
  rw [hzero] at hk_eq
  have hv := congrArg (fun z : Witness6 ↦ z.val 2) hk_eq
  simp [w6Basis] at hv
  exact pow_ne_zero k (by norm_num) hv.symm

/-- Standard complex structure on `Witness6`: $J e_0 = e_3$, $J e_1 = e_4$, $J e_2 = e_5$. -/
def J6 : Module.End ℝ Witness6 where
  toFun v := ⟨![-v.val 3, -v.val 4, -v.val 5, v.val 0, v.val 1, v.val 2]⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private lemma J6_val (v : Witness6) :
    (J6 v).val = ![-v.val 3, -v.val 4, -v.val 5, v.val 0, v.val 1, v.val 2] := rfl

/-- Integrability of `J6` on `Witness6`. -/
theorem isComplexLieStructure_J6 :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ Witness6) J6 := by
  rw [isComplexLieStructure_iff_integrability]
  refine ⟨?_, fun u w ↦ ?_⟩
  · ext u i; fin_cases i <;> simp [J6]
  · ext i; fin_cases i <;> simp [witness6_lie_val, J6_val] <;> ring

private lemma witness6_isUnimodular_helper : LieAlgebra.IsUnimodular ℝ Witness6 := by
  refine ⟨fun u ↦ ?_⟩
  let b : Module.Basis (Fin 6) ℝ Witness6 := (Pi.basisFun ℝ (Fin 6)).map witness6Equiv.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  have hdiag : ∀ i : Fin 6, b.repr ⁅u, b i⁆ i = 0 := fun i ↦ by
    have hbi : b i = ⟨Pi.single i 1⟩ := by simp [b, witness6Equiv]
    have hrepr : ∀ z : Witness6, b.repr z i = z.val i := fun z ↦ by
      simp [b, witness6Equiv]
    rw [hrepr, hbi]
    fin_cases i <;> simp [witness6_lie_val]
  simp [hdiag]

/-- `Witness6` is unimodular. -/
theorem isUnimodular_witness6 : LieAlgebra.IsUnimodular ℝ Witness6 := witness6_isUnimodular_helper

/-- Codimension-$2$ abelian ideal $\mathfrak{a}_6 = \mathrm{span}\{e_0, e_1, e_2, e_5\}$ on
`Witness6`. -/
def ideal6 : LieIdeal ℝ Witness6 where
  carrier := {v | v.val 3 = 0 ∧ v.val 4 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem {u v} _ := by simp [witness6_lie_val]

theorem isLieAbelian_ideal6 : IsLieAbelian ideal6 := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  ext i; fin_cases i <;> simp [witness6_lie_val, hu.1, hv.1]

theorem isLieAbelian_quotient_ideal6 : IsLieAbelian (Witness6 ⧸ ideal6) := by
  refine ⟨fun u' v' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := ideal6.surjective_mkQ u'
  obtain ⟨v, rfl⟩ := ideal6.surjective_mkQ v'
  rw [← LieHom.map_lie, ideal6.mkQ_eq_zero]
  simp [ideal6, witness6_lie_val]

theorem finrank_quotient_ideal6 : Module.finrank ℝ (Witness6 ⧸ ideal6) = 2 := by
  let q : Witness6 →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v.val 3, v.val 4]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker q = ideal6.toSubmodule := by
    ext v
    simp only [LinearMap.mem_ker, funext_iff, Fin.forall_fin_two, q, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hsurj : Function.Surjective q := fun f ↦ ⟨⟨![0, 0, 0, f 0, f 1, 0]⟩, by
    ext i; fin_cases i <;> simp [q]⟩
  have e : (Witness6 ⧸ ideal6) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective q hsurj)
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem map_J6_ideal6_ne : Submodule.map J6 ideal6.toSubmodule ≠ ideal6.toSubmodule := by
  intro heq
  have hmem : J6 (w6Basis 0) ∈ ideal6.toSubmodule := by
    rw [← heq]; exact ⟨w6Basis 0, ⟨rfl, rfl⟩, rfl⟩
  have h0 : (J6 (w6Basis 0)).val 3 = 0 := hmem.1
  simp [J6, w6Basis] at h0

/-- Euclidean Hermitian metric on `(Witness6, J6)`. -/
def g6 : LinearMap.BilinForm ℝ Witness6 :=
  LinearMap.mk₂ ℝ (fun u w ↦ ∑ i : Fin 6, u.val i * w.val i)
    (fun _ _ _ ↦ by simp only [witness6_add, Fin.sum_univ_six]; ring)
    (fun _ _ _ ↦ by simp only [witness6_smul, Fin.sum_univ_six]; ring)
    (fun _ _ _ ↦ by simp only [witness6_add, Fin.sum_univ_six]; ring)
    (fun _ _ _ ↦ by simp only [witness6_smul, Fin.sum_univ_six]; ring)

theorem isHermitianMetric_g6 : IsHermitianMetric J6 g6 := by
  refine ⟨⟨fun u w ↦ by simp [g6, Fin.sum_univ_six]; ring⟩, fun u hu ↦ ?_,
    fun u w ↦ by simp [g6, J6_val, Fin.sum_univ_six]; ring⟩
  have hsum : 0 < ∑ i : Fin 6, u.val i * u.val i := by
    have hne : ∃ i : Fin 6, u.val i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u.val i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  exact hsum

private lemma mem_idealAJ_witness6_iff (v : Witness6) :
    v ∈ idealAJ J6 ideal6 ↔ v.val 0 = 0 ∧ v.val 1 = 0 ∧ v.val 3 = 0 ∧ v.val 4 = 0 := by
  constructor
  · rintro ⟨hv, hJv⟩
    rcases Submodule.mem_map.mp hJv with ⟨w, hw, rfl⟩
    refine ⟨?_, ?_, hv.1, hv.2⟩
    · simpa [J6] using hw.1
    · simpa [J6] using hw.2
  · rintro ⟨h0, h1, h3, h4⟩
    refine ⟨⟨h3, h4⟩, Submodule.mem_map.mpr ⟨-J6 v, ⟨by simp [J6, h0], by simp [J6, h1]⟩, ?_⟩⟩
    ext i; fin_cases i <;> simp [J6]

/-- Standard admissible frame `e 0 = (1/√2)(e₀ - i e₃)`, `e 1 = (1/√2)(e₁ - i e₄)`,
`e 2 = (1/√2)(e₂ - i e₅)` on `Witness6`. -/
def frame6 : Fin 3 → ℂ ⊗[ℝ] Witness6 := fun k ↦
  (Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J6 (w6Basis (w6Idx k))

lemma isAdmissibleFrame_frame6 :
    IsAdmissibleFrame J6 g6 ideal6 (by omega : 2 ≤ 3) frame6 (w6Basis 0) (w6Basis 1) := by
  have hJ := isComplexLieStructure_J6
  have hg := isHermitianMetric_g6
  have hdim : 2 * 3 = Module.finrank ℝ Witness6 := by
    rw [witness6Equiv.finrank_eq, Module.finrank_fin_fun]
  have hmem : ∀ i : Fin 3,
      frame6 i ∈ Module.End.eigenspace (J6.baseChange ℂ) Complex.I := fun i ↦
    Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ.1 _)
  have hpair : ∀ a b : Witness6,
      gComplex g6 ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J6 a)
        (TauCeti.tmulConj Witness6 ((Real.sqrt 2 : ℂ)⁻¹ • iotaOneZero J6 b)) =
      (g6 a b : ℂ) - Complex.I * (g6 (J6 a) b : ℂ) := fun a b ↦ by
    rw [map_smul, LinearMap.smul_apply, map_smulₛₗ (TauCeti.tmulConj Witness6), map_inv₀,
      Complex.conj_ofReal, tmulConj_iotaOneZero, map_smul, smul_eq_mul, smul_eq_mul,
      gComplex_iotaOneZero_iotaZeroOne hJ.1 hg]
    field_simp [sqrt_two_ne']
    linear_combination -((g6 a b : ℂ) - Complex.I * (g6 (J6 a) b : ℂ)) * sqrt_two_sq'
  have horth : ∀ i j : Fin 3,
      gComplex g6 (frame6 i) (TauCeti.tmulConj Witness6 (frame6 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [frame6, frame6, hpair]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [g6, J6_val, w6Basis, Fin.sum_univ_six]
  have he_unit := isUnitaryFrame_of_orthonormal hJ.1 hdim hmem horth
  have hδ : paramDelta J6 g6 (w6Basis 0) (w6Basis 1) = 0 := by
    rw [paramDelta_def]
    simp [g6, J6_val, w6Basis, Fin.sum_univ_six]
  have hδ' : paramDeltaPrime J6 g6 (w6Basis 0) (w6Basis 1) = 1 := by
    rw [paramDeltaPrime_def, hδ]
    norm_num
  have hhead0 : headIdx (by omega : 2 ≤ 3) 0 = 0 := Fin.ext (val_headIdx _ 0)
  have hhead1 : headIdx (by omega : 2 ≤ 3) 1 = 1 := Fin.ext (val_headIdx _ 1)
  have htail0 : tailIdx (by omega : 2 ≤ 3) 0 = 2 := Fin.ext (by simp [val_tailIdx])
  refine ⟨he_unit, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ ?_,
    by simp [g6, w6Basis, Fin.sum_univ_six], by simp [g6, w6Basis, Fin.sum_univ_six],
    by simp [g6, w6Basis, Fin.sum_univ_six], fun r ↦ ?_, ?_, ?_⟩
  · rcases (mem_idealAJ_witness6_iff z).mp hz with ⟨h0, _, _⟩
    simp [g6, w6Basis, Fin.sum_univ_six, h0]
  · rcases (mem_idealAJ_witness6_iff z).mp hz with ⟨_, h1, _⟩
    simp [g6, w6Basis, Fin.sum_univ_six, h1]
  · rcases Fin.eq_zero r with rfl
    rw [htail0]
    have hsmul : ((Real.sqrt 2 : ℂ)⁻¹ : ℂ) • iotaOneZero J6 (w6Basis 2) =
        ((Real.sqrt 2)⁻¹ : ℝ) • iotaOneZero J6 (w6Basis 2) := by
      rw [← Complex.ofReal_inv, Complex.coe_smul]; rfl
    rw [frame6, w6Idx_two, hsmul, ← map_smul (iotaOneZero J6), realPart_iotaOneZero,
      mem_idealAJ_witness6_iff]
    simp [w6Basis]
  · rw [hhead0]; rfl
  · rw [hhead0, hhead1, hδ, hδ', Complex.ofReal_zero, mul_zero, zero_smul, Complex.ofReal_one,
      one_smul, zero_add]
    rfl

private lemma w6Basis_lie_02 :
    ⁅w6Basis 0, w6Basis 2⁆ = 0 ∧ ⁅J6 (w6Basis 0), w6Basis 2⁆ = J6 (w6Basis 2) ∧
      ⁅w6Basis 0, J6 (w6Basis 2)⁆ = 0 ∧ ⁅J6 (w6Basis 0), J6 (w6Basis 2)⁆ = -w6Basis 2 ∧
      ⁅w6Basis 0, w6Basis 0⁆ = 0 ∧ ⁅J6 (w6Basis 0), w6Basis 0⁆ = J6 (w6Basis 2) ∧
      ⁅w6Basis 0, J6 (w6Basis 0)⁆ = -J6 (w6Basis 2) := by
  refine ⟨?_, ?_, ?_, ?_, lie_self _, ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [witness6_lie_val, J6_val, w6Basis]

private lemma w6Basis_lie_one_eq_zero (k : Fin 6) :
    ⁅w6Basis 1, w6Basis k⁆ = 0 ∧ ⁅J6 (w6Basis 1), w6Basis k⁆ = 0 := by
  refine ⟨?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> fin_cases k <;> simp [witness6_lie_val, J6_val, w6Basis]

private lemma lie_iotaOneZero_iotaOneZero (x y : Witness6) :
    ⁅iotaOneZero J6 x, iotaOneZero J6 y⁆ =
      (1 : ℂ) ⊗ₜ[ℝ] (⁅x, y⁆ - ⁅J6 x, J6 y⁆) -
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (⁅J6 x, y⁆ + ⁅x, J6 y⁆)) := by
  rw [iotaOneZero_apply, iotaOneZero_apply]
  simp only [sub_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
    Complex.I_mul_I, TensorProduct.neg_tmul, smul_add, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add]
  abel

private lemma lie_iotaZeroOne_iotaOneZero (x y : Witness6) :
    ⁅iotaZeroOne J6 x, iotaOneZero J6 y⁆ =
      (1 : ℂ) ⊗ₜ[ℝ] (⁅x, y⁆ + ⁅J6 x, J6 y⁆) +
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (⁅J6 x, y⁆ - ⁅x, J6 y⁆)) := by
  rw [iotaZeroOne_apply, iotaOneZero_apply]
  simp only [add_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
    Complex.I_mul_I, TensorProduct.neg_tmul, smul_sub, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add]
  abel

private lemma conj_frame6 (j : Fin 3) :
    TauCeti.tmulConj Witness6 (frame6 j) =
      (Real.sqrt 2 : ℂ)⁻¹ • iotaZeroOne J6 (w6Basis (w6Idx j)) := by
  rw [frame6, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, tmulConj_iotaOneZero]

private lemma frame6_brackets :
    (⁅frame6 0, frame6 1⁆ = 0 ∧ ⁅frame6 0, frame6 2⁆ = (Real.sqrt 2 : ℂ)⁻¹ • frame6 2 ∧
      ⁅frame6 1, frame6 2⁆ = 0) ∧
    (⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 0⁆ =
      -(Real.sqrt 2 : ℂ)⁻¹ • frame6 2 +
        (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2)) ∧
    (⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 2⁆ = -(Real.sqrt 2 : ℂ)⁻¹ • frame6 2) ∧
    (⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 0⁆ =
      (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2)) ∧
    (⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 1⁆ = 0) ∧
    (∀ k : Fin 3, ⁅TauCeti.tmulConj Witness6 (frame6 1), frame6 k⁆ = 0) ∧
    (∀ j : Fin 3, ⁅TauCeti.tmulConj Witness6 (frame6 j), frame6 1⁆ = 0) ∧
    (⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 2⁆ = 0) := by
  have h1 : ∀ a b : Fin 3, ⁅frame6 a, frame6 b⁆ =
      ((2 : ℂ)⁻¹) •
        ⁅iotaOneZero J6 (w6Basis (w6Idx a)), iotaOneZero J6 (w6Basis (w6Idx b))⁆ :=
    fun a b ↦ by
      rw [frame6, frame6, smul_lie, lie_smul, smul_smul]
      congr 1; field_simp [sqrt_two_ne']; rw [sqrt_two_sq']
  have h2 : ∀ a b : Fin 3, ⁅TauCeti.tmulConj Witness6 (frame6 a), frame6 b⁆ =
      ((2 : ℂ)⁻¹) •
        ⁅iotaZeroOne J6 (w6Basis (w6Idx a)), iotaOneZero J6 (w6Basis (w6Idx b))⁆ :=
    fun a b ↦ by
      rw [conj_frame6, frame6, smul_lie, lie_smul, smul_smul]
      congr 1; field_simp [sqrt_two_ne']; rw [sqrt_two_sq']
  have htmul2 : (1 : ℂ) ⊗ₜ[ℝ] w6Basis 2 =
      (2 : ℂ)⁻¹ • (iotaOneZero J6 (w6Basis 2) + iotaZeroOne J6 (w6Basis 2)) :=
    one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J6 (w6Basis 2)
  have htmulJ2 : (1 : ℂ) ⊗ₜ[ℝ] J6 (w6Basis 2) =
      ((2 : ℂ)⁻¹ * Complex.I) • iotaOneZero J6 (w6Basis 2) -
        ((2 : ℂ)⁻¹ * Complex.I) • iotaZeroOne J6 (w6Basis 2) :=
    one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne isComplexLieStructure_J6.1 (w6Basis 2)
  have hI_tmulJ2 : Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] J6 (w6Basis 2)) =
      (-(2 : ℂ)⁻¹) • (iotaOneZero J6 (w6Basis 2) - iotaZeroOne J6 (w6Basis 2)) := by
    rw [htmulJ2, smul_sub, smul_smul, smul_smul, smul_sub]
    have hc : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
      rw [mul_left_comm, Complex.I_mul_I]; ring
    rw [hc]
  have h2_01 : ⁅w6Basis 0, w6Basis 1⁆ = 0 ∧ ⁅J6 (w6Basis 0), w6Basis 1⁆ = 0 ∧
      ⁅w6Basis 0, J6 (w6Basis 1)⁆ = 0 ∧ ⁅J6 (w6Basis 0), J6 (w6Basis 1)⁆ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [witness6_lie_val, J6_val, w6Basis]
  have h2_12 : ⁅w6Basis 1, w6Basis 2⁆ = 0 ∧ ⁅J6 (w6Basis 1), w6Basis 2⁆ = 0 ∧
      ⁅w6Basis 1, J6 (w6Basis 2)⁆ = 0 ∧ ⁅J6 (w6Basis 1), J6 (w6Basis 2)⁆ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [witness6_lie_val, J6_val, w6Basis]
  have h2_22 : ⁅w6Basis 2, w6Basis 2⁆ = 0 ∧ ⁅J6 (w6Basis 2), w6Basis 2⁆ = 0 ∧
      ⁅w6Basis 2, J6 (w6Basis 2)⁆ = 0 ∧ ⁅J6 (w6Basis 2), J6 (w6Basis 2)⁆ = 0 := by
    refine ⟨lie_self _, ?_, ?_, lie_self _⟩ <;> ext i <;> fin_cases i <;>
      simp [witness6_lie_val, J6_val, w6Basis]
  have h01 : ⁅frame6 0, frame6 1⁆ = 0 := by
    rw [h1 0 1, lie_iotaOneZero_iotaOneZero, w6Idx_zero, w6Idx_one,
      h2_01.1, h2_01.2.1, h2_01.2.2.1, h2_01.2.2.2]
    simp
  have h12 : ⁅frame6 1, frame6 2⁆ = 0 := by
    rw [h1 1 2, lie_iotaOneZero_iotaOneZero, w6Idx_one, w6Idx_two,
      h2_12.1, h2_12.2.1, h2_12.2.2.1, h2_12.2.2.2]
    simp
  have h02 : ⁅frame6 0, frame6 2⁆ = (Real.sqrt 2 : ℂ)⁻¹ • frame6 2 := by
    rw [h1 0 2, lie_iotaOneZero_iotaOneZero, w6Idx_zero, w6Idx_two]
    rw [w6Basis_lie_02.1, w6Basis_lie_02.2.1, w6Basis_lie_02.2.2.1, w6Basis_lie_02.2.2.2.1,
      zero_sub, neg_neg, add_zero, htmul2, hI_tmulJ2, frame6, w6Idx_two, smul_smul]
    have hcoeff : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [sqrt_two_ne']; rw [sqrt_two_sq']
    rw [hcoeff]; module
  have hc00 : ⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 0⁆ =
      -(Real.sqrt 2 : ℂ)⁻¹ • frame6 2 +
        (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2) := by
    rw [h2 0 0, lie_iotaZeroOne_iotaOneZero, w6Idx_zero]
    rw [lie_self, lie_self, add_zero, w6Basis_lie_02.2.2.2.2.2.1, w6Basis_lie_02.2.2.2.2.2.2,
      sub_neg_eq_add, TensorProduct.tmul_zero, zero_add, TensorProduct.tmul_add, smul_add,
      smul_add, hI_tmulJ2, conj_frame6, frame6, w6Idx_two, smul_smul, smul_smul, smul_smul,
      neg_mul]
    have hsqrt : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [sqrt_two_ne']; rw [sqrt_two_sq']
    rw [hsqrt]; module
  have hc02 : ⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 2⁆ =
      -(Real.sqrt 2 : ℂ)⁻¹ • frame6 2 := by
    rw [h2 0 2, lie_iotaZeroOne_iotaOneZero, w6Idx_zero, w6Idx_two]
    rw [w6Basis_lie_02.1, w6Basis_lie_02.2.1, w6Basis_lie_02.2.2.1, w6Basis_lie_02.2.2.2.1,
      zero_add, sub_zero, TensorProduct.tmul_neg, htmul2, hI_tmulJ2, neg_smul, frame6, w6Idx_two,
      smul_smul, neg_mul]
    have hsqrt : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [sqrt_two_ne']; rw [sqrt_two_sq']
    rw [hsqrt]; module
  have hc20 : ⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 0⁆ =
      (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2) := by
    have hconj := congrArg (TauCeti.tmulConj Witness6) hc02
    rw [LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj, ← lie_skew,
      map_smulₛₗ, map_neg, map_inv₀, Complex.conj_ofReal, neg_smul, neg_inj] at hconj
    exact hconj
  have hc01 : ⁅TauCeti.tmulConj Witness6 (frame6 0), frame6 1⁆ = 0 := by
    rw [h2 0 1, lie_iotaZeroOne_iotaOneZero, w6Idx_zero, w6Idx_one,
      h2_01.1, h2_01.2.1, h2_01.2.2.1, h2_01.2.2.2]
    simp
  have hc1k : ∀ k : Fin 3, ⁅TauCeti.tmulConj Witness6 (frame6 1), frame6 k⁆ = 0 := fun k ↦ by
    rw [h2 1 k, lie_iotaZeroOne_iotaOneZero, w6Idx_one]
    have ha : ⁅w6Basis 1, w6Basis (w6Idx k)⁆ = 0 := (w6Basis_lie_one_eq_zero (w6Idx k)).1
    have hb : ⁅J6 (w6Basis 1), w6Basis (w6Idx k)⁆ = 0 := (w6Basis_lie_one_eq_zero (w6Idx k)).2
    have hc : ⁅w6Basis 1, J6 (w6Basis (w6Idx k))⁆ = 0 := by
      ext i; fin_cases i <;> fin_cases k <;> simp [witness6_lie_val, J6_val, w6Basis, w6Idx]
    have hd : ⁅J6 (w6Basis 1), J6 (w6Basis (w6Idx k))⁆ = 0 := by
      ext i; fin_cases i <;> fin_cases k <;> simp [witness6_lie_val, J6_val, w6Basis, w6Idx]
    rw [ha, hb, hc, hd]; simp
  have hcj1 : ∀ j : Fin 3, ⁅TauCeti.tmulConj Witness6 (frame6 j), frame6 1⁆ = 0 := fun j ↦ by
    rcases fin3_cases j with rfl | rfl | rfl
    · exact hc01
    · exact hc1k 1
    · rw [h2 2 1, lie_iotaZeroOne_iotaOneZero, w6Idx_two, w6Idx_one]
      rw [← lie_skew (w6Basis 2) (w6Basis 1), ← lie_skew (J6 (w6Basis 2)) (J6 (w6Basis 1)),
        ← lie_skew (w6Basis 2) (J6 (w6Basis 1)), ← lie_skew (J6 (w6Basis 2)) (w6Basis 1),
        h2_12.1, h2_12.2.1, h2_12.2.2.1, h2_12.2.2.2]
      simp
  have hc22 : ⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 2⁆ = 0 := by
    rw [h2 2 2, lie_iotaZeroOne_iotaOneZero, w6Idx_two,
      h2_22.1, h2_22.2.1, h2_22.2.2.1, h2_22.2.2.2]
    simp
  exact ⟨⟨h01, h02, h12⟩, hc00, hc02, hc20, hc01, hc1k, hcj1, hc22⟩

private lemma frame6_structC (j i k : Fin 3) :
    structC isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame j i k =
      if j = 2 ∧ i = 0 ∧ k = 2 then (Real.sqrt 2 : ℂ)⁻¹
      else if j = 2 ∧ i = 2 ∧ k = 0 then -(Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  have hb := frame6_brackets.1
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
  · simp [structC_self]
  · rw [structC_def, hb.1, map_zero]; simp
  · rw [structC_def, hb.2.1, map_smul, coframe_apply_frame]
    rcases fin3_cases j with rfl | rfl | rfl <;> simp
  · rw [structC_skew, structC_def, hb.1, map_zero]; simp
  · simp [structC_self]
  · rw [structC_def, hb.2.2, map_zero]; simp
  · rw [structC_skew, structC_def, hb.2.1, map_smul, coframe_apply_frame]
    rcases fin3_cases j with rfl | rfl | rfl <;> simp
  · rw [structC_skew, structC_def, hb.2.2, map_zero]; simp
  · simp [structC_self]

private lemma frame6_structD (j i k : Fin 3) :
    structD isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame j i k =
      if (j = 0 ∨ j = 2) ∧ i = 2 ∧ k = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rcases frame6_brackets with ⟨_, hc00, hc02, hc20, hc01, hc1k, hcj1, hc22⟩
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
  · rw [structD_def, hc00, map_add, map_smul, map_smul, conjCoframe_apply_frame,
      conjCoframe_apply_conjFrame]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  · rw [structD_def, hc01, map_zero]; simp
  · rw [structD_def, hc02, map_smul, conjCoframe_apply_frame]; simp
  · rw [structD_def, hc1k 0, map_zero]; simp
  · rw [structD_def, hc1k 1, map_zero]; simp
  · rw [structD_def, hc1k 2, map_zero]; simp
  · rw [structD_def, hc20, map_smul, conjCoframe_apply_conjFrame]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  · rw [structD_def, hcj1 2, map_zero]; simp
  · rw [structD_def, hc22, map_zero]; simp

private lemma frame6_chernTorsion (j i k : Fin 3) :
    chernTorsion isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame j i k =
      if j = 0 ∧ i = 0 ∧ k = 2 then (Real.sqrt 2 : ℂ)⁻¹
      else if j = 0 ∧ i = 2 ∧ k = 0 then -(Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  rw [chernTorsion_def, frame6_structC, frame6_structD, frame6_structD]
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp

/-- `g6` is Hermitian-symplectic on `(Witness6, J6)`. -/
theorem isHermitianSymplecticMetric_g6 : IsHermitianSymplecticMetric J6 g6 := by
  rw [isHermitianSymplecticMetric_iff_exists_skewMatrix isComplexLieStructure_J6
    isHermitianMetric_g6 isAdmissibleFrame_frame6.isUnitaryFrame]
  let S : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 0, -Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
  refine ⟨S, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · intro i j k
    simp only [Fin.sum_univ_three, frame6_structC]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [S]
  · intro i j k
    simp only [Fin.sum_univ_three, frame6_structD, frame6_chernTorsion]
    have hst : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [S, hst]

/-- Explicit frame perturbation `e_0 + s • e_2, e_1, e_2` on `Witness6` (`s = 1` gives the
paper's `+a` perturbation; `s = -1` gives the repaired `-a` perturbation). -/
def perturbFrame6 (s : ℂ) : Fin 3 → ℂ ⊗[ℝ] Witness6 := fun k ↦
  match k with
  | 0 => frame6 0 + s • frame6 2
  | 1 => frame6 1
  | 2 => frame6 2

lemma isFrame_perturbFrame6 (s : ℂ) : IsFrame J6 (perturbFrame6 s) := by
  have he := isAdmissibleFrame_frame6.isFrame
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rcases fin3_cases k with rfl | rfl | rfl
    · exact Submodule.add_mem _ (he.mem_oneZero 0) (Submodule.smul_mem _ _ (he.mem_oneZero 2))
    · exact he.mem_oneZero 1
    · exact he.mem_oneZero 2
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hsum' : ∑ j : Fin 3, ![c 0, c 1, c 0 * s + c 2] j • frame6 j = 0 := by
      rw [← hc]
      simp [Fin.sum_univ_three, perturbFrame6, smul_add, add_smul, smul_smul]
      module
    have h0 := Fintype.linearIndependent_iff.mp he.linearIndependent _ hsum' 0
    have h1 := Fintype.linearIndependent_iff.mp he.linearIndependent _ hsum' 1
    have h2 := Fintype.linearIndependent_iff.mp he.linearIndependent _ hsum' 2
    rcases fin3_cases k with rfl | rfl | rfl
    · exact h0
    · exact h1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_two] at h0 h2
      rw [h0, zero_mul, zero_add] at h2
      exact h2
  · intro v hv
    refine Submodule.span_le.mpr ?_ (he.2.2 hv)
    rintro _ ⟨k, rfl⟩
    rcases fin3_cases k with rfl | rfl | rfl
    · have h0 : frame6 0 = perturbFrame6 s 0 - s • perturbFrame6 s 2 := by
        simp [perturbFrame6]
      rw [h0]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩

private lemma coframe_perturbFrame6 (s : ℂ) (u : ℂ ⊗[ℝ] Witness6) :
    coframe isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) 0 u =
      coframe isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame 0 u ∧
    coframe isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) 1 u =
      coframe isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame 1 u ∧
    coframe isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) 2 u =
      coframe isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame 2 u -
        s * coframe isComplexLieStructure_J6.1 isAdmissibleFrame_frame6.isFrame 0 u := by
  have hJ2 := isComplexLieStructure_J6.1
  have he := isAdmissibleFrame_frame6.isFrame
  have hes := isFrame_perturbFrame6 s
  have h0 : coframe hJ2 hes 0 = coframe hJ2 he 0 := by
    refine (hes.fullBasis hJ2).ext fun i ↦ ?_
    rcases i with k | k
    · rw [IsFrame.fullBasis_inl, coframe_apply_frame]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6]
    · rw [IsFrame.fullBasis_inr, coframe_apply_conjFrame]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6, map_add, map_smulₛₗ]
  have h1 : coframe hJ2 hes 1 = coframe hJ2 he 1 := by
    refine (hes.fullBasis hJ2).ext fun i ↦ ?_
    rcases i with k | k
    · rw [IsFrame.fullBasis_inl, coframe_apply_frame]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6]
    · rw [IsFrame.fullBasis_inr, coframe_apply_conjFrame]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6, map_add, map_smulₛₗ]
  have h2 : coframe hJ2 hes 2 = coframe hJ2 he 2 - s • coframe hJ2 he 0 := by
    refine (hes.fullBasis hJ2).ext fun i ↦ ?_
    rcases i with k | k
    · rw [IsFrame.fullBasis_inl, coframe_apply_frame]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6]
    · rw [IsFrame.fullBasis_inr, coframe_apply_conjFrame]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp [perturbFrame6, map_add, map_smulₛₗ]
  exact ⟨LinearMap.congr_fun h0 u, LinearMap.congr_fun h1 u, by
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun h2 u⟩

private lemma conjCoframe_perturbFrame6 (s : ℂ) (k : Fin 3) (u : ℂ ⊗[ℝ] Witness6) :
    conjCoframe isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) k u =
      star (coframe isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) k
        (TauCeti.tmulConj Witness6 u)) :=
  conjCoframe_apply isComplexLieStructure_J6.1 (isFrame_perturbFrame6 s) k u

private lemma perturbFrame6_brackets (s : ℂ) :
    ⁅TauCeti.tmulConj Witness6 (perturbFrame6 s 0), perturbFrame6 s 0⁆ =
      (-1 - s) • ((Real.sqrt 2 : ℂ)⁻¹ • frame6 2) +
        (1 + star s) • ((Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2)) := by
  rcases frame6_brackets with ⟨_, hc00, hc02, hc20, _, _, _, hc22⟩
  have hconj : TauCeti.tmulConj Witness6 (perturbFrame6 s 0) =
      TauCeti.tmulConj Witness6 (frame6 0) + star s • TauCeti.tmulConj Witness6 (frame6 2) := by
    simp [perturbFrame6, map_add, map_smulₛₗ]
  rw [hconj, perturbFrame6]
  simp only [add_lie, lie_add, smul_lie, lie_smul, hc00, hc02, hc20, hc22, smul_zero, add_zero]
  module

/-- **Erratum 2 counterexample (`main.tex:513–517`)**: on the $6$-dimensional non-nilpotent,
unimodular Hermitian-symplectic witness `Witness6` in Case 2 ($r_0 = 0$), `aVec := ![![1], ![0]]`
solves $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$ (`main.tex:513`). Under the `+a` perturbation
`perturbFrame6 1` printed at `main.tex:515`
($\tilde{e}_\alpha = e_\alpha + \sum_i a_{\alpha i} e_i$),
$\tilde{v}^1_1(0) = 2 / \sqrt{2} \neq 0$ and the Chern torsion component $\tilde{T}^0_{02} =
2 / \sqrt{2} \neq 0$, so the resulting metric is **not** Kähler. -/
theorem erratum2_plus_sign_not_kahler :
    let _ := isUnimodular_witness6
    let _ := isLieAbelian_ideal6
    let _ := isLieAbelian_quotient_ideal6
    let hJ := isComplexLieStructure_J6
    let hadm := isAdmissibleFrame_frame6
    let hn : 2 ≤ 3 := by omega
    let aVec : Fin 2 → Fin 1 → ℂ := fun α _ ↦ if α = 0 then 1 else 0
    (∀ α β : Fin 2, ∀ r : Fin 1,
      colV hn hJ.1 hadm.isFrame α β r = blockY hn hJ.1 hadm.isFrame α r r * star (aVec β r)) ∧
    colV hn hJ.1 (isFrame_perturbFrame6 1) 0 0 0 = 2 / (Real.sqrt 2 : ℂ) ∧
    chernTorsion hJ.1 (isFrame_perturbFrame6 1) 0 0 2 = 2 / (Real.sqrt 2 : ℂ) ∧
    ¬ IsKahlerMetric J6 (metricOfFrame hJ.1 (isFrame_perturbFrame6 1)) := by
  let _ := isUnimodular_witness6
  let _ := isLieAbelian_ideal6
  let _ := isLieAbelian_quotient_ideal6
  have hJ := isComplexLieStructure_J6
  have hadm := isAdmissibleFrame_frame6
  have hn : 2 ≤ 3 := by omega
  let aVec : Fin 2 → Fin 1 → ℂ := fun α _ ↦ if α = 0 then 1 else 0
  have haVec : ∀ α β : Fin 2, ∀ r : Fin 1,
      colV hn hJ.1 hadm.isFrame α β r = blockY hn hJ.1 hadm.isFrame α r r * star (aVec β r) := by
    intro α β r
    rcases Fin.eq_zero r with rfl
    rw [colV_apply, blockY_apply]
    have hhead : ∀ γ : Fin 2, headIdx hn γ = γ.castSucc := fun γ ↦ Fin.ext (val_headIdx hn γ)
    have htail : tailIdx hn 0 = 2 := Fin.ext (by simp [val_tailIdx])
    rw [hhead α, hhead β, htail, frame6_structD, frame6_structD]
    rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl <;> simp [aVec]
  have hD_plus : structD hJ.1 (isFrame_perturbFrame6 1) 0 2 0 = 2 / (Real.sqrt 2 : ℂ) := by
    rw [structD_def, conjCoframe_perturbFrame6, perturbFrame6_brackets 1, map_add,
      (coframe_perturbFrame6 1 _).2.2]
    have hc22 : coframe hJ.1 hadm.isFrame 2 (TauCeti.tmulConj Witness6 (frame6 2)) = 0 :=
      coframe_apply_conjFrame _ _ _ _
    have hc02 : coframe hJ.1 hadm.isFrame 0 (TauCeti.tmulConj Witness6 (frame6 2)) = 0 :=
      coframe_apply_conjFrame _ _ _ _
    have hc22' : coframe hJ.1 hadm.isFrame 2 (frame6 2) = 1 := coframe_apply_frame _ _ _ _
    have hc02' : coframe hJ.1 hadm.isFrame 0 (frame6 2) = 0 := by
      rw [coframe_apply_frame]; simp
    simp only [map_add, map_smul, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, star_one,
      star_add, star_sub, TauCeti.tmulConj_tmulConj, hc22, hc02, hc22', hc02',
      mul_zero, smul_eq_mul]
    norm_num; ring
  have hcolV_plus : colV hn hJ.1 (isFrame_perturbFrame6 1) 0 0 0 = 2 / (Real.sqrt 2 : ℂ) := by
    rw [colV_apply]
    change structD hJ.1 (isFrame_perturbFrame6 1) 0 2 0 = _
    exact hD_plus
  have hC_plus : structC hJ.1 (isFrame_perturbFrame6 1) 0 0 2 = 0 := by
    rw [structC_def, (coframe_perturbFrame6 1 _).1]
    change coframe hJ.1 hadm.isFrame 0 ⁅frame6 0 + (1 : ℂ) • frame6 2, frame6 2⁆ = 0
    rw [one_smul, add_lie, lie_self, add_zero, frame6_brackets.1.2.1, map_smul,
      coframe_apply_frame]
    simp
  have hD002_plus : structD hJ.1 (isFrame_perturbFrame6 1) 0 0 2 = 0 := by
    rcases frame6_brackets with ⟨_, _, hc02, _, _, _, _, hc22⟩
    rw [structD_def, conjCoframe_perturbFrame6, (coframe_perturbFrame6 1 _).1]
    have hconj : TauCeti.tmulConj Witness6 (perturbFrame6 1 0) =
        TauCeti.tmulConj Witness6 (frame6 0) + TauCeti.tmulConj Witness6 (frame6 2) := by
      simp [perturbFrame6, map_add]
    change star (coframe hJ.1 hadm.isFrame 0
      (TauCeti.tmulConj Witness6 ⁅TauCeti.tmulConj Witness6 (perturbFrame6 1 0), frame6 2⁆)) = 0
    rw [hconj, add_lie, hc02, hc22, add_zero,
      map_smulₛₗ, map_smul, coframe_apply_conjFrame, smul_zero, star_zero]
  have hT_plus : chernTorsion hJ.1 (isFrame_perturbFrame6 1) 0 0 2 = 2 / (Real.sqrt 2 : ℂ) := by
    rw [chernTorsion_def, hC_plus, hD002_plus, hD_plus]; ring
  have hnot_kahler : ¬ IsKahlerMetric J6 (metricOfFrame hJ.1 (isFrame_perturbFrame6 1)) := by
    intro hK
    have hg_plus := (isHermitianMetric_metricOfFrame hJ.1 (isFrame_perturbFrame6 1)).1
    have hu_plus := (isHermitianMetric_metricOfFrame hJ.1 (isFrame_perturbFrame6 1)).2
    have hT0 := (isKahlerMetric_iff_chernTorsion_eq_zero hJ hg_plus hu_plus).mp hK 0 0 2
    rw [hT_plus] at hT0
    exact div_ne_zero (by norm_num) sqrt_two_ne' hT0
  exact ⟨haVec, hcolV_plus, hT_plus, hnot_kahler⟩

/-- **Erratum 2 sharp repair (`main.tex:513–517`)**: using the minus-sign perturbation
$\tilde{e}_\alpha = e_\alpha - \sum_i a_{\alpha i} e_i$ (`perturbFrame6 (-1)`), all $\tilde{v}$
entries and Chern torsion components vanish, yielding a genuine Kähler metric on `Witness6`. -/
theorem erratum2_minus_sign_kahler :
    let hJ := isComplexLieStructure_J6
    let hn : 2 ≤ 3 := by omega
    (∀ α β : Fin 2, ∀ r : Fin 1, colV hn hJ.1 (isFrame_perturbFrame6 (-1)) α β r = 0) ∧
    (∀ j i k : Fin 3, chernTorsion hJ.1 (isFrame_perturbFrame6 (-1)) j i k = 0) ∧
    IsKahlerMetric J6 (metricOfFrame hJ.1 (isFrame_perturbFrame6 (-1))) := by
  have hJ := isComplexLieStructure_J6
  have hadm := isAdmissibleFrame_frame6
  have hn : 2 ≤ 3 := by omega
  rcases frame6_brackets with ⟨⟨h01, h02, h12⟩, _, hc02, hc20, hc01, hc1k, hcj1, hc22⟩
  have hc0 : TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 0) =
      TauCeti.tmulConj Witness6 (frame6 0) - TauCeti.tmulConj Witness6 (frame6 2) := by
    simp [perturbFrame6, map_add, map_neg, one_smul, sub_eq_add_neg]
  have hb00 : ⁅TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 0), perturbFrame6 (-1) 0⁆ = 0 := by
    rw [perturbFrame6_brackets (-1)]; simp [star_neg]
  have hb02 : ⁅TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 0), perturbFrame6 (-1) 2⁆ =
      -(Real.sqrt 2 : ℂ)⁻¹ • frame6 2 := by
    change ⁅TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 0), frame6 2⁆ = _
    rw [hc0, sub_lie, hc02, hc22, sub_zero]
  have hb20 : ⁅TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 2), perturbFrame6 (-1) 0⁆ =
      (Real.sqrt 2 : ℂ)⁻¹ • TauCeti.tmulConj Witness6 (frame6 2) := by
    change ⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 0 + (-1 : ℂ) • frame6 2⁆ = _
    rw [lie_add, lie_smul, hc20, hc22, smul_zero, add_zero]
  have hD_m : ∀ j i k : Fin 3,
      structD hJ.1 (isFrame_perturbFrame6 (-1)) j i k =
        if j = 2 ∧ i = 2 ∧ k = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
    intro j i k
    have hf2 : frame6 2 = perturbFrame6 (-1) 2 := rfl
    have hconj2 : TauCeti.tmulConj Witness6 (frame6 2) =
        TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 2) := rfl
    rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
    · rw [structD_def, hb00, map_zero]; simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (perturbFrame6 (-1) 0), frame6 1⁆ = _
      rw [hc0, sub_lie, hc01, hcj1 2, sub_self, map_zero]; simp
    · rw [structD_def, hb02, hf2, map_smul, conjCoframe_apply_frame]; simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (frame6 1), frame6 0 + (-1 : ℂ) • frame6 2⁆ = _
      rw [lie_add, lie_smul, hc1k 0, hc1k 2, smul_zero, add_zero, map_zero]; simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (frame6 1), frame6 1⁆ = _
      rw [hc1k 1, map_zero]; simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (frame6 1), frame6 2⁆ = _
      rw [hc1k 2, map_zero]; simp
    · rw [structD_def, hb20, map_smul, hconj2, conjCoframe_apply_conjFrame]
      fin_cases i <;> simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 1⁆ = _
      rw [hcj1 2, map_zero]; simp
    · change conjCoframe hJ.1 (isFrame_perturbFrame6 (-1)) i
          ⁅TauCeti.tmulConj Witness6 (frame6 2), frame6 2⁆ = _
      rw [hc22, map_zero]; simp
  have hC_m : ∀ j i k : Fin 3,
      structC hJ.1 (isFrame_perturbFrame6 (-1)) j i k =
        if j = 2 ∧ i = 0 ∧ k = 2 then (Real.sqrt 2 : ℂ)⁻¹
        else if j = 2 ∧ i = 2 ∧ k = 0 then -(Real.sqrt 2 : ℂ)⁻¹
        else 0 := by
    intro j i k
    have h01' : ⁅perturbFrame6 (-1) 0, perturbFrame6 (-1) 1⁆ = 0 := by
      change ⁅frame6 0 + (-1 : ℂ) • frame6 2, frame6 1⁆ = 0
      rw [add_lie, smul_lie, h01, ← lie_skew (frame6 2) (frame6 1),
        h12, neg_zero, smul_zero, add_zero]
    have h02' : ⁅perturbFrame6 (-1) 0, perturbFrame6 (-1) 2⁆ =
        (Real.sqrt 2 : ℂ)⁻¹ • perturbFrame6 (-1) 2 := by
      change ⁅frame6 0 + (-1 : ℂ) • frame6 2, frame6 2⁆ = (Real.sqrt 2 : ℂ)⁻¹ • frame6 2
      rw [add_lie, smul_lie, lie_self, smul_zero, add_zero, h02]
    have h12' : ⁅perturbFrame6 (-1) 1, perturbFrame6 (-1) 2⁆ = 0 := h12
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
    · simp [structC_self]
    · rw [structC_def, h01', map_zero]; simp
    · rw [structC_def, h02', map_smul, coframe_apply_frame]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp
    · rw [structC_skew, structC_def, h01', map_zero]; simp
    · simp [structC_self]
    · rw [structC_def, h12', map_zero]; simp
    · rw [structC_skew, structC_def, h02', map_smul, coframe_apply_frame]
      rcases fin3_cases j with rfl | rfl | rfl <;> simp
    · rw [structC_skew, structC_def, h12', map_zero]; simp
    · simp [structC_self]
  have hcolV_m :
      ∀ α β : Fin 2, ∀ r : Fin 1, colV hn hJ.1 (isFrame_perturbFrame6 (-1)) α β r = 0 := by
    intro α β r
    rcases Fin.eq_zero r with rfl
    rw [colV_apply]
    have hhead : ∀ γ : Fin 2, headIdx hn γ = γ.castSucc := fun γ ↦ Fin.ext (val_headIdx hn γ)
    have htail : tailIdx hn 0 = 2 := Fin.ext (by simp [val_tailIdx])
    rw [hhead α, hhead β, htail, hD_m]
    rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl <;> simp
  have hT_m : ∀ j i k : Fin 3, chernTorsion hJ.1 (isFrame_perturbFrame6 (-1)) j i k = 0 := by
    intro j i k
    rw [chernTorsion_def, hC_m, hD_m, hD_m]
    fin_cases j <;> fin_cases i <;> fin_cases k <;> simp
  have hK : IsKahlerMetric J6 (metricOfFrame hJ.1 (isFrame_perturbFrame6 (-1))) := by
    have hg_m := (isHermitianMetric_metricOfFrame hJ.1 (isFrame_perturbFrame6 (-1))).1
    have hu_m := (isHermitianMetric_metricOfFrame hJ.1 (isFrame_perturbFrame6 (-1))).2
    exact (isKahlerMetric_iff_chernTorsion_eq_zero hJ hg_m hu_m).mpr hT_m
  exact ⟨hcolV_m, hT_m, hK⟩

/-- Joint intended-domain non-vacuity check: `Witness6` satisfies every hypothesis of
`exists_isKahlerMetric_of_isHermitianSymplecticMetric`, is non-nilpotent, and yields a Kähler
metric matching `erratum2_minus_sign_kahler`. -/
theorem witness6_joint_nonvacuity :
    let _ := isUnimodular_witness6
    let _ := isLieAbelian_ideal6
    let _ := isLieAbelian_quotient_ideal6
    ¬ LieRing.IsNilpotent Witness6 ∧
    (∃ g' : LinearMap.BilinForm ℝ Witness6, IsKahlerMetric J6 g') := by
  let _ := isUnimodular_witness6
  let _ := isLieAbelian_ideal6
  exact ⟨not_isNilpotent_witness6, exists_isKahlerMetric_of_isHermitianSymplecticMetric
    isComplexLieStructure_J6 finrank_quotient_ideal6 map_J6_ideal6_ne
    ⟨g6, isHermitianSymplecticMetric_g6⟩⟩

end Erratum2Witness

end

end Papers.arxiv_2410_04791
