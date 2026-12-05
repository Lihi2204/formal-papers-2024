module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.TableRepBasis
public import Papers.arxiv_2412_14677.Cl22Construction

/-!
# Real Spinor Data Tables in Dimension Four (Table VI)

This module formalizes all five real Clifford geometric algebras of vector-space dimension
$n = 4$ in Table VI of A. Acus and A. Dargys, *"Clifford geometric algebra:
Real and complex spinor data tables"*, `arXiv:2412.14677v1`, under standard Lean axioms:

* $Cl_{4,0} \cong M_2(\mathbb{H})$
* $Cl_{3,1} \cong M_4(\mathbb{R})$
* $Cl_{2,2} \cong M_4(\mathbb{R})$ (assembled from `Cl22Construction.lean`)
* $Cl_{1,3} \cong M_2(\mathbb{H})$
* $Cl_{0,4} \cong M_2(\mathbb{H})$

## Main declarations

* `Papers.arxiv_2412_14677.cl40P`, `cl40P₁`, `cl40P₂`, `cl40GenMat`, `cl40AlgEquiv`,
  `cl40CornerRingEquiv`, `cl40S`, `cl40Spinor`, `cl40AlgEquiv_spinor`, `cl40Spinor_normSq`:
  Rows 1–7 for $Cl_{4,0}[\mathbb{H}(2)]$.
* `Papers.arxiv_2412_14677.cl31P`, `cl31P₁`, `cl31GenMat`, `cl31AlgEquiv`,
  `cl31CornerRingEquiv`, `cl31S`, `cl31Spinor`, `cl31AlgEquiv_spinor`, `cl31Spinor_normSq`:
  Rows 1–7 for $Cl_{3,1}[\mathbb{R}(4)]$.
* `Papers.arxiv_2412_14677.cl22P_table`, `cl22P_table_true`,
  `completeOrthogonalIdempotents_cl22P_table`, `cl22_table_summary`:
  Table VI summary theorem for $Cl_{2,2}[\mathbb{R}(4)]$.
* `Papers.arxiv_2412_14677.cl13P`, `cl13P₁`, `cl13P₂`, `cl13GenMat`, `cl13AlgEquiv`,
  `cl13CornerRingEquiv`, `cl13S`, `cl13Spinor`, `cl13AlgEquiv_spinor`, `cl13Spinor_normSq`:
  Rows 1–7 for $Cl_{1,3}[\mathbb{H}(2)]$.
* `Papers.arxiv_2412_14677.cl04P`, `cl04P₁`, `cl04P₂`, `cl04GenMat`, `cl04AlgEquiv`,
  `cl04CornerRingEquiv`, `cl04S`, `cl04Spinor`, `cl04AlgEquiv_spinor`, `cl04Spinor_normSq`:
  Rows 1–7 for $Cl_{0,4}[\mathbb{H}(2)]$.

## Source correspondence

* `spinorTables.tex` Table VI (`\label{spt4}`, lines 371–622): real spinor tables for
  $Cl_{4,0}$, $Cl_{3,1}$, $Cl_{2,2}$, $Cl_{1,3}$, and $Cl_{0,4}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix Quaternion
open scoped Papers.arxiv_2412_14677

/-! ### Private local helpers for row-monomial equivalences -/

private lemma involutionCube_one_true {p q : ℕ} (u : RealCl p q) :
    involutionCube ![u] (fun _ ↦ true) = (2⁻¹ : ℝ) • (1 + u) := by
  rw [involutionCube_def]
  change involutionFactor u true * 1 = _
  rw [mul_one, involutionFactor_true, invOf_two_realCl, Algebra.smul_def]

private lemma involutionCube_one_false {p q : ℕ} (u : RealCl p q) :
    involutionCube ![u] (fun _ ↦ false) = (2⁻¹ : ℝ) • (1 - u) := by
  rw [involutionCube_def]
  change involutionFactor u false * 1 = _
  rw [mul_one, involutionFactor_false, invOf_two_realCl, Algebra.smul_def]

private lemma completeOrthogonalIdempotents_one {p q : ℕ} {u : RealCl p q} (hu : u * u = 1) :
    CompleteOrthogonalIdempotents (involutionCube ![u]) :=
  completeOrthogonalIdempotents_involutionCube
    (fun i ↦ by fin_cases i; exact hu)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij)

private lemma linearIndependent_and_span_quat2 {p q : ℕ}
    (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {S : Fin 8 → RealCl p q}
    {P₁ : RealCl p q} (hP₁ : IsIdempotentElem P₁)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P₁ = (2 : ℝ)⁻¹ ^ 1)
    (hmem : ∀ i : Fin 8, S i ∈ (Ideal.span {P₁} : Ideal (RealCl p q)))
    {w : (Fin 8 → ℝ) → Fin 2 → ℍ[ℝ]}
    (hspin : ∀ s : Fin 8 → ℝ, ρ (∑ i : Fin 8, s i • S i) = colMat 0 (w s))
    (hinj : ∀ s : Fin 8 → ℝ, w s 0 = 0 → w s 1 = 0 → ∀ i : Fin 8, s i = 0) :
    LinearIndependent ℝ S ∧
      Submodule.span ℝ (Set.range S) =
        (Ideal.span {P₁} : Ideal (RealCl p q)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : ρ (∑ i : Fin 8, g i • S i) = 0 := by rw [hg, map_zero]
    rw [hspin g] at h0
    have h00 := congrFun (congrFun h0 0) 0
    have h10 := congrFun (congrFun h0 1) 0
    simp only [colMat_apply, ↓reduceIte, Matrix.zero_apply] at h00 h10
    exact hinj g h00 h10
  have hdim : Module.finrank ℝ (Ideal.span {P₁} : Ideal (RealCl p q)) = 8 := by
    have hpq : p + q = 4 := by
      have hfr := LinearEquiv.finrank_eq ρ.toLinearEquiv
      rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over,
        finrank_quaternion_real] at hfr
      have hpow : 2 ^ (p + q) = 2 ^ 4 := by omega
      exact Nat.pow_right_injective (by norm_num) hpow
    simpa [hpq] using finrank_span_realCl_of_scalarTrace (p := p) (q := q) (k := 1) (by omega)
      hP₁ htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P₁ S hmem hli hdim⟩

private lemma colMat_single_quat (j r : Fin 2) (q : ℍ[ℝ]) :
    colMat j (Pi.single r q) = q • (matE r j : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  apply Matrix.ext; intro a b
  fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases j <;> simp [colMat_apply, matE_apply]

private lemma quat2_col_close (f g : Fin 2 → ℍ[ℝ])
    (h : ∀ r : Fin 2,
      (f r).re = (g r).re ∧ (f r).imI = (g r).imI ∧
        (f r).imJ = (g r).imJ ∧ (f r).imK = (g r).imK) :
    colMat 0 f = colMat 0 g :=
  congrArg (colMat 0) (funext fun r ↦ QuaternionAlgebra.ext (h r).1 (h r).2.1 (h r).2.2.1
    (h r).2.2.2)

private lemma quat2_spinor_eq {p q : ℕ} (ρ : RealCl p q ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (S : Fin 8 → RealCl p q) (s : Fin 8 → ℝ) (qcols : Fin 8 → Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hcol : ∀ i : Fin 8, ρ (S i) = qcols i) (v : Fin 2 → ℍ[ℝ])
    (m : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hm₁ : ∑ i : Fin 8, s i • qcols i = colMat 0 v) (hm₂ : colMat 0 v = m) :
    ρ (∑ i : Fin 8, s i • S i) = colMat 0 v ∧ colMat 0 v = m := by
  refine ⟨?_, hm₂⟩
  rw [map_sum]
  simp only [map_smul, hcol]
  exact hm₁

/-! ### $Cl_{4,0}[\mathbb{H}(2)]$ (Table VI) -/

/-- Row 1 idempotent cube $\{P_1, P_2\}$ of $Cl_{4,0}$ generated by $\mathbf{e}_1$. -/
noncomputable def cl40P (ε : Fin 1 → Bool) : RealCl 4 0 :=
  involutionCube ![realGen 4 0 0] ε

theorem cl40P_def (ε : Fin 1 → Bool) :
    cl40P ε = involutionCube ![realGen 4 0 0] ε := by rfl

/-- Primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ of $Cl_{4,0}$. -/
noncomputable def cl40P₁ : RealCl 4 0 := cl40P (fun _ ↦ true)

/-- Complementary orthogonal idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ of $Cl_{4,0}$. -/
noncomputable def cl40P₂ : RealCl 4 0 := cl40P (fun _ ↦ false)

theorem cl40P₁_def : cl40P₁ = cl40P (fun _ ↦ true) := by rfl
theorem cl40P₂_def : cl40P₂ = cl40P (fun _ ↦ false) := by rfl

theorem cl40P₁_expansion : cl40P₁ = (2⁻¹ : ℝ) • (1 + realGen 4 0 0) :=
  involutionCube_one_true (realGen 4 0 0)

theorem cl40P₂_expansion : cl40P₂ = (2⁻¹ : ℝ) • (1 - realGen 4 0 0) :=
  involutionCube_one_false (realGen 4 0 0)

/-- `cl40P` forms a complete family of 2 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl40P : CompleteOrthogonalIdempotents cl40P :=
  completeOrthogonalIdempotents_one (by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one])

private def cl40Sigma : Fin 4 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0], ![1, 0], ![1, 0]]

private def cl40Coeff : Fin 4 → Fin 2 → ℍ[ℝ] :=
  ![![1, -1], ![1, 1], ![-quatQ1, quatQ1], ![-quatQ2, quatQ2]]

/-- Row 4 quaternionic $2 \times 2$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of $Cl_{4,0}$.
-/
def cl40GenMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  fun i ↦ monoMat (cl40Sigma i) (cl40Coeff i)

theorem cl40GenMat_def :
    cl40GenMat = ![monoMat ![0, 1] ![1, -1], monoMat ![1, 0] ![1, 1],
      monoMat ![1, 0] ![-quatQ1, quatQ1], monoMat ![1, 0] ![-quatQ2, quatQ2]] := by
  funext i; fin_cases i <;> rfl

/-- Standard matrix-unit expansion of the four $Cl_{4,0}$ generator matrices (Table VI Row 4). -/
theorem cl40GenMat_matE_expansions :
    cl40GenMat 0 = matE 0 0 - matE 1 1 ∧
      cl40GenMat 1 = matE 0 1 + matE 1 0 ∧
      cl40GenMat 2 = quatQ1 • (-matE 0 1 + matE 1 0) ∧
      cl40GenMat 3 = quatQ2 • (-matE 0 1 + matE 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      apply QuaternionAlgebra.ext <;>
      simp [cl40GenMat_def, monoMat_apply, matE_apply, quatQ1_def, quatQ2_def])

private lemma cl40_hinv : ∀ i r, cl40Sigma i (cl40Sigma i r) = r := by
  intro i r; fin_cases i <;> fin_cases r <;> rfl

private lemma cl40_hsq : ∀ i r, cl40Coeff i r * cl40Coeff i (cl40Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 4 0 i) := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl40Sigma, cl40Coeff, TauCeti.realCliffordWeight_of_lt]

private lemma cl40_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl40Sigma j (cl40Sigma i r) = cl40Sigma i (cl40Sigma j r) := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl40_hanti : ∀ i j, i ≠ j → ∀ r,
    cl40Coeff i r * cl40Coeff j (cl40Sigma i r) +
      cl40Coeff j r * cl40Coeff i (cl40Sigma j r) = 0 := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl40Sigma, cl40Coeff]

private lemma cl40_hadj : ∀ i r,
    star (cl40Coeff i (cl40Sigma i r)) = TauCeti.realCliffordWeight 4 0 i • cl40Coeff i r := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl40Sigma, cl40Coeff, TauCeti.realCliffordWeight_of_lt]

private noncomputable def cl40Lift : RealCl 4 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl40Sigma cl40Coeff cl40_hinv cl40_hsq cl40_hcomm cl40_hanti

private lemma cl40Lift_gen (i : Fin 4) : cl40Lift (realGen 4 0 i) = cl40GenMat i :=
  monoGenLiftReal_gen (p := 4) (q := 0)
    cl40Sigma cl40Coeff cl40_hinv cl40_hsq cl40_hcomm cl40_hanti i

private lemma cl40Lift_cl40P₁ : cl40Lift cl40P₁ = matE 0 0 := by
  rw [cl40P₁_expansion, map_smul, map_add, map_one, cl40Lift_gen 0, cl40GenMat_matE_expansions.1]
  apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
    apply QuaternionAlgebra.ext <;> simp [matE_apply]; norm_num

private lemma cl40Lift_colBasis :
    (∀ i : Fin 2, cl40Lift (![cl40P₁, realGen 4 0 1 * cl40P₁] i) = colMat 0 (Pi.single i 1)) ∧
    (∀ i : Fin 2, cl40Lift (![realBlade 4 0 {1, 2} * cl40P₁, realGen 4 0 2 * cl40P₁] i) =
      colMat 0 (Pi.single i quatQ1)) ∧
    (∀ i : Fin 2, cl40Lift (![realBlade 4 0 {1, 3} * cl40P₁, realGen 4 0 3 * cl40P₁] i) =
      colMat 0 (Pi.single i quatQ2)) ∧
    (∀ i : Fin 2, cl40Lift
      (![-(realBlade 4 0 {2, 3} * cl40P₁), -(realBlade 4 0 {1, 2, 3} * cl40P₁)] i) =
      colMat 0 (Pi.single i quatQ3)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> dsimp
    · exact cl40Lift_cl40P₁.trans (matE_eq_colMat 0 0)
    · rw [map_mul, cl40Lift_cl40P₁, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl40Sigma, cl40Coeff]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (1 : Fin 4) < 2), map_mul, map_mul,
        cl40Lift_cl40P₁, cl40Lift_gen, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ1_def]
    · rw [map_mul, cl40Lift_cl40P₁, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ1_def]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (1 : Fin 4) < 3), map_mul, map_mul,
        cl40Lift_cl40P₁, cl40Lift_gen, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ2_def]
    · rw [map_mul, cl40Lift_cl40P₁, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ2_def]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (2 : Fin 4) < 3), map_neg, map_mul, map_mul,
        cl40Lift_cl40P₁, cl40Lift_gen, cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, mul_assoc, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ1_def, quatQ2_def, quatQ3_def]
    · rw [realBlade_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
        map_neg, map_mul, map_mul, map_mul, cl40Lift_cl40P₁, cl40Lift_gen, cl40Lift_gen,
        cl40Lift_gen, matE_eq_colMat]
      simp only [cl40GenMat, mul_assoc, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl40Sigma, cl40Coeff, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{4,0} \simeq_{\mathbb{R}} M_2(\mathbb{H})$. -/
noncomputable def cl40AlgEquiv : RealCl 4 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenEquivReal (p := 4) (q := 0) (d := 2) (D := ℍ[ℝ]) 0 cl40Sigma cl40Coeff cl40_hinv
    cl40_hsq cl40_hcomm cl40_hanti cl40_hadj (by rw [finrank_quaternion_real]; norm_num)
    (colSpan_of_basis_quat 0 cl40Lift _ _ _ _ cl40Lift_colBasis.1 cl40Lift_colBasis.2.1
      cl40Lift_colBasis.2.2.1 cl40Lift_colBasis.2.2.2)

private lemma cl40AlgEquiv_apply_eq (x : RealCl 4 0) : cl40AlgEquiv x = cl40Lift x :=
  monoGenEquivReal_apply (p := 4) (q := 0) (d := 2) (D := ℍ[ℝ]) 0 cl40Sigma cl40Coeff cl40_hinv
    cl40_hsq cl40_hcomm cl40_hanti cl40_hadj _ _ x

@[simp]
theorem cl40AlgEquiv_gen (i : Fin 4) : cl40AlgEquiv (realGen 4 0 i) = cl40GenMat i := by
  rw [cl40AlgEquiv_apply_eq, cl40Lift_gen]

@[simp]
theorem cl40AlgEquiv_cl40P₁ : cl40AlgEquiv cl40P₁ = matE 0 0 := by
  rw [cl40AlgEquiv_apply_eq, cl40Lift_cl40P₁]

theorem isIdempotentElem_cl40P₁ : IsIdempotentElem cl40P₁ :=
  completeOrthogonalIdempotents_cl40P.idem (fun _ ↦ true)

/-- `cl40P₁` is a primitive idempotent in $Cl_{4,0}$. -/
theorem isPrimitiveIdempotent_cl40P₁ : TauCeti.IsPrimitiveIdempotent cl40P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl40AlgEquiv cl40AlgEquiv_cl40P₁

/-- Row 2 two-sided ideal basis $\{P_1, P_1 \mathbf{e}_{23} P_1, P_1 \mathbf{e}_{24} P_1,
P_1 \mathbf{e}_{34} P_1\}$ mapping to $\{1, q_1, q_2, -q_3\} E_{11}$. -/
theorem cl40_corner_images :
    cl40AlgEquiv (cl40P₁ * 1 * cl40P₁) = (1 : ℍ[ℝ]) • matE 0 0 ∧
      cl40AlgEquiv (cl40P₁ * realBlade 4 0 {1, 2} * cl40P₁) = quatQ1 • matE 0 0 ∧
      cl40AlgEquiv (cl40P₁ * realBlade 4 0 {1, 3} * cl40P₁) = quatQ2 • matE 0 0 ∧
      cl40AlgEquiv (cl40P₁ * realBlade 4 0 {2, 3} * cl40P₁) = (-quatQ3) • matE 0 0 := by
  have hb12 : realBlade 4 0 {1, 2} = realGen 4 0 1 * realGen 4 0 2 := realBlade_pair (by decide)
  have hb13 : realBlade 4 0 {1, 3} = realGen 4 0 1 * realGen 4 0 3 := realBlade_pair (by decide)
  have hb23 : realBlade 4 0 {2, 3} = realGen 4 0 2 * realGen 4 0 3 := realBlade_pair (by decide)
  simp only [mul_one, hb12, hb13, hb23, map_mul, cl40AlgEquiv_cl40P₁, cl40AlgEquiv_gen,
    cl40GenMat_def, monoMat_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [Matrix.mul_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def])

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{4,0} P_1$ with $\mathbb{H}$.
-/
noncomputable def cl40CornerRingEquiv : isIdempotentElem_cl40P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE (0 : Fin 2) cl40AlgEquiv.toRingEquiv isIdempotentElem_cl40P₁
    cl40AlgEquiv_cl40P₁

@[simp]
theorem cl40CornerRingEquiv_apply (x : isIdempotentElem_cl40P₁.Corner) :
    cl40CornerRingEquiv x = cl40AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply (0 : Fin 2) cl40AlgEquiv.toRingEquiv isIdempotentElem_cl40P₁
    cl40AlgEquiv_cl40P₁ x

/-- Real 8-element spinor basis of the minimal left ideal $Cl_{4,0} P_1$ matching Row 3 and Row 5.
-/
noncomputable def cl40S : Fin 8 → RealCl 4 0 :=
  ![cl40P₁, realBlade 4 0 {1, 2} * cl40P₁, realBlade 4 0 {1, 3} * cl40P₁,
    realBlade 4 0 {2, 3} * cl40P₁, realGen 4 0 1 * cl40P₁, -(realGen 4 0 2 * cl40P₁),
    -(realGen 4 0 3 * cl40P₁), realBlade 4 0 {1, 2, 3} * cl40P₁]

theorem cl40S_def :
    cl40S = ![cl40P₁, realBlade 4 0 {1, 2} * cl40P₁, realBlade 4 0 {1, 3} * cl40P₁,
      realBlade 4 0 {2, 3} * cl40P₁, realGen 4 0 1 * cl40P₁, -(realGen 4 0 2 * cl40P₁),
      -(realGen 4 0 3 * cl40P₁), realBlade 4 0 {1, 2, 3} * cl40P₁] := by rfl

/-- General algebraic spinor $\Psi(s) = \sum_{i=0}^7 s_i S_i$ in $Cl_{4,0} P_1$ (Row 5). -/
noncomputable def cl40Spinor (s : Fin 8 → ℝ) : RealCl 4 0 := ∑ i : Fin 8, s i • cl40S i

theorem cl40Spinor_def (s : Fin 8 → ℝ) : cl40Spinor s = ∑ i : Fin 8, s i • cl40S i := by rfl

/-- Factored presentation of `cl40Spinor s` matching Row 5 of Table VI. -/
theorem cl40Spinor_factored (s : Fin 8 → ℝ) :
    cl40Spinor s =
      (s 0 • 1 + s 1 • realBlade 4 0 {1, 2} + s 2 • realBlade 4 0 {1, 3} +
          s 3 • realBlade 4 0 {2, 3} + s 4 • realGen 4 0 1 - s 5 • realGen 4 0 2 -
          s 6 • realGen 4 0 3 + s 7 • realBlade 4 0 {1, 2, 3}) * cl40P₁ := by
  rw [cl40Spinor_def, Fin.sum_univ_eight]
  simp only [cl40S_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

/-- Quaternionic $2 \times 2$ matrix representation $\hat{\Psi}$ of `cl40Spinor s` (Row 6). -/
theorem cl40AlgEquiv_spinor (s : Fin 8 → ℝ) :
    let v : Fin 2 → ℍ[ℝ] := ![⟨s 0, s 1, s 2, -s 3⟩, ⟨s 4, -s 5, -s 6, -s 7⟩]
    cl40AlgEquiv (cl40Spinor s) = colMat 0 v ∧
      colMat 0 v =
        (algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 + s 2 • quatQ2 - s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) - s 5 • quatQ1 - s 6 • quatQ2 - s 7 • quatQ3) • matE 1 0 := by
  have hcol : ∀ i : Fin 8, cl40AlgEquiv (cl40S i) =
      ![matE 0 0, quatQ1 • matE 0 0, quatQ2 • matE 0 0, (-quatQ3) • matE 0 0,
        matE 1 0, (-quatQ1) • matE 1 0, (-quatQ2) • matE 1 0, (-quatQ3) • matE 1 0] i := by
    intro i
    fin_cases i <;> dsimp [cl40S_def]
    · exact cl40AlgEquiv_cl40P₁
    · have h := cl40Lift_colBasis.2.1 0
      dsimp at h; rw [← cl40AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
    · have h := cl40Lift_colBasis.2.2.1 0
      dsimp at h; rw [← cl40AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
    · have h := congrArg Neg.neg (cl40Lift_colBasis.2.2.2 0)
      dsimp at h; rw [map_neg, neg_neg, ← cl40AlgEquiv_apply_eq, colMat_single_quat,
        ← neg_smul] at h
      exact h
    · have h := cl40Lift_colBasis.1 1
      dsimp at h; rw [← cl40AlgEquiv_apply_eq, ← matE_eq_colMat] at h; exact h
    · have h := congrArg Neg.neg (cl40Lift_colBasis.2.1 1)
      dsimp at h; rw [← map_neg, ← cl40AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
      exact h
    · have h := congrArg Neg.neg (cl40Lift_colBasis.2.2.1 1)
      dsimp at h; rw [← map_neg, ← cl40AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
      exact h
    · have h := congrArg Neg.neg (cl40Lift_colBasis.2.2.2 1)
      dsimp at h; rw [map_neg, neg_neg, ← cl40AlgEquiv_apply_eq, colMat_single_quat,
        ← neg_smul] at h
      exact h
  refine quat2_spinor_eq cl40AlgEquiv cl40S s _ hcol _ _ ?_ ?_
  · rw [Fin.sum_univ_eight]
    apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl40_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 0) cl40P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl40P₁_def, cl40P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace _ (involutionFactor (realGen 4 0 0) true * 1) = _
  rw [mul_one, ← realBlade_singleton, pow_one]
  exact scalarTrace_involutionFactor_real (by decide) true

/-- `cl40S` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{4,0} P_1$ of dimension $8$
(Row 3). -/
theorem linearIndependent_and_span_cl40S :
    LinearIndependent ℝ cl40S ∧
      Submodule.span ℝ (Set.range cl40S) =
        (Ideal.span {cl40P₁} : Ideal (RealCl 4 0)).restrictScalars ℝ ∧
      (Ideal.span {cl40P₁, realGen 4 0 1 * cl40P₁} : Ideal (RealCl 4 0)) =
        Ideal.span {cl40P₁} := by
  have hmem : ∀ i : Fin 8, cl40S i ∈ (Ideal.span {cl40P₁} : Ideal (RealCl 4 0)) := fun i ↦ by
    fin_cases i <;> dsimp [cl40S_def]
    · exact Ideal.subset_span rfl
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat2 cl40AlgEquiv isIdempotentElem_cl40P₁
    cl40_scalarTrace_P₁ hmem (fun g ↦ (cl40AlgEquiv_spinor g).1) fun g h00 h10 ↦ by
      intro i; fin_cases i
      · exact congrArg QuaternionAlgebra.re h00
      · exact congrArg QuaternionAlgebra.imI h00
      · exact congrArg QuaternionAlgebra.imJ h00
      · simpa using congrArg QuaternionAlgebra.imK h00
      · exact congrArg QuaternionAlgebra.re h10
      · simpa using congrArg QuaternionAlgebra.imI h10
      · simpa using congrArg QuaternionAlgebra.imJ h10
      · simpa using congrArg QuaternionAlgebra.imK h10
  refine ⟨hli, hsp, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · exact Ideal.subset_span rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl
    exact Ideal.subset_span (Set.mem_insert _ _)

/-- Row 7 squared spinor norm in $Cl_{4,0}$:
$\langle \widetilde{\Psi} \Psi \rangle_0 = \frac{1}{2}\sum_{i=0}^7 s_i^2$. -/
theorem cl40Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 4 0 (cl40Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 4 0)
          (CliffordAlgebra.reverse (cl40Spinor s) * cl40Spinor s) ∧
      realSpinorNormSq 4 0 (cl40Spinor s) = (2⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨realSpinorNormSq_zero_right 4 (cl40Spinor s), ?_⟩
  have hadj : ∀ i : Fin 4,
      (cl40AlgEquiv.toAlgHom (realGen 4 0 i))ᴴ =
        TauCeti.realCliffordWeight 4 0 i • cl40AlgEquiv.toAlgHom (realGen 4 0 i) := fun i ↦ by
    change (cl40AlgEquiv (realGen 4 0 i))ᴴ =
      TauCeti.realCliffordWeight 4 0 i • cl40AlgEquiv (realGen 4 0 i)
    rw [cl40AlgEquiv_apply_eq, cl40Lift_gen, cl40GenMat]
    exact monoMat_conjTranspose_eq (cl40_hinv i) (cl40_hadj i)
  have hv : ∑ r : Fin 2,
      star ((![⟨s 0, s 1, s 2, -s 3⟩, ⟨s 4, -s 5, -s 6, -s 7⟩] : Fin 2 → ℍ[ℝ]) r) *
        (![⟨s 0, s 1, s 2, -s 3⟩, ⟨s 4, -s 5, -s 6, -s 7⟩] : Fin 2 → ℍ[ℝ]) r =
      algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, s i ^ 2) := by
    rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
    dsimp; congr 1; ring
  have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl40AlgEquiv.toAlgHom
    cl40AlgEquiv.injective hadj cl40AlgEquiv_cl40P₁ cl40_scalarTrace_P₁
    (cl40AlgEquiv_spinor s).1 hv).1
  simpa using hn

/-! ### $Cl_{3,1}[\mathbb{R}(4)]$ (Table VI) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{3,1}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{24})$. -/
noncomputable def cl31P (ε : Fin 2 → Bool) : RealCl 3 1 :=
  involutionCube ![realGen 3 1 0, realBlade 3 1 {1, 3}] ε

theorem cl31P_def (ε : Fin 2 → Bool) :
    cl31P ε = involutionCube ![realGen 3 1 0, realBlade 3 1 {1, 3}] ε := by rfl

/-- Primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{24})$ of
$Cl_{3,1}$. -/
noncomputable def cl31P₁ : RealCl 3 1 := cl31P (fun _ ↦ true)

theorem cl31P₁_def : cl31P₁ = cl31P (fun _ ↦ true) := by rfl

/-- `cl31P` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl31P : CompleteOrthogonalIdempotents cl31P := by
  have he0 : realGen 3 1 0 * realGen 3 1 0 = 1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have he1 : realGen 3 1 1 * realGen 3 1 1 = 1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have he3 : realGen 3 1 3 * realGen 3 1 3 = -1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide), map_neg, map_one]
  have h13sq : realBlade 3 1 {1, 3} * realBlade 3 1 {1, 3} = 1 := by
    rw [realBlade_pair (by decide : (1 : Fin 4) < 3)]
    calc realGen 3 1 1 * realGen 3 1 3 * (realGen 3 1 1 * realGen 3 1 3)
        = realGen 3 1 1 * (realGen 3 1 3 * realGen 3 1 1) * realGen 3 1 3 := by noncomm_ring
      _ = realGen 3 1 1 * -(realGen 3 1 1 * realGen 3 1 3) * realGen 3 1 3 := by
          rw [realGen_mul_realGen_of_ne (by decide : (3 : Fin 4) ≠ 1)]
      _ = -((realGen 3 1 1 * realGen 3 1 1) * (realGen 3 1 3 * realGen 3 1 3)) := by noncomm_ring
      _ = -(1 * -1) := by rw [he1, he3]
      _ = 1 := by norm_num
  have hcomm : Commute (realGen 3 1 0) (realBlade 3 1 {1, 3}) := by
    rw [Commute, SemiconjBy, realBlade_pair (by decide : (1 : Fin 4) < 3)]
    calc realGen 3 1 0 * (realGen 3 1 1 * realGen 3 1 3)
        = (realGen 3 1 0 * realGen 3 1 1) * realGen 3 1 3 := by noncomm_ring
      _ = -(realGen 3 1 1 * realGen 3 1 0) * realGen 3 1 3 := by
          rw [realGen_mul_realGen_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      _ = -(realGen 3 1 1 * (realGen 3 1 0 * realGen 3 1 3)) := by noncomm_ring
      _ = -(realGen 3 1 1 * -(realGen 3 1 3 * realGen 3 1 0)) := by
          rw [realGen_mul_realGen_of_ne (by decide : (0 : Fin 4) ≠ 3)]
      _ = realGen 3 1 1 * realGen 3 1 3 * realGen 3 1 0 := by noncomm_ring
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption) ?_
  intro i j hij; fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

private lemma cl31P₁_eq_mul :
    cl31P₁ = involutionFactor (realBlade 3 1 {0}) true *
      involutionFactor (realBlade 3 1 {1, 3}) true := by
  rw [cl31P₁_def, cl31P_def, involutionCube_def]
  change involutionFactor (realGen 3 1 0) true *
    (involutionFactor (realBlade 3 1 {1, 3}) true * 1) = _
  rw [mul_one, realBlade_singleton]

private def cl31Sigma : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![1, 0, 3, 2]]

private def cl31Coeff : Fin 4 → Fin 4 → ℝ :=
  ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1], ![-1, 1, -1, 1]]

/-- Row 4 real $4 \times 4$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of $Cl_{3,1}$. -/
def cl31GenMat : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun i ↦ monoMat (cl31Sigma i) (cl31Coeff i)

theorem cl31GenMat_def :
    cl31GenMat = ![monoMat ![0, 1, 2, 3] ![1, -1, -1, 1], monoMat ![1, 0, 3, 2] ![1, 1, 1, 1],
      monoMat ![2, 3, 0, 1] ![1, -1, 1, -1], monoMat ![1, 0, 3, 2] ![-1, 1, -1, 1]] := by
  funext i; fin_cases i <;> rfl

/-- Standard matrix-unit expansion of the four $Cl_{3,1}$ generator matrices (Table VI Row 4). -/
theorem cl31GenMat_matE_expansions :
    cl31GenMat 0 = matE 0 0 - matE 1 1 - matE 2 2 + matE 3 3 ∧
      cl31GenMat 1 = matE 0 1 + matE 1 0 + matE 2 3 + matE 3 2 ∧
      cl31GenMat 2 = matE 0 2 - matE 1 3 + matE 2 0 - matE 3 1 ∧
      cl31GenMat 3 = -matE 0 1 + matE 1 0 - matE 2 3 + matE 3 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext r c; fin_cases r <;> fin_cases c <;> simp [cl31GenMat_def, monoMat_apply, matE_apply])

private lemma cl31_hinv : ∀ i r, cl31Sigma i (cl31Sigma i r) = r := by
  intro i r; fin_cases i <;> fin_cases r <;> rfl

private lemma cl31_hsq : ∀ i r, cl31Coeff i r * cl31Coeff i (cl31Sigma i r) =
    algebraMap ℝ ℝ (TauCeti.realCliffordWeight 3 1 i) := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl31Sigma, cl31Coeff, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private lemma cl31_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl31Sigma j (cl31Sigma i r) = cl31Sigma i (cl31Sigma j r) := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl31_hanti : ∀ i j, i ≠ j → ∀ r,
    cl31Coeff i r * cl31Coeff j (cl31Sigma i r) +
      cl31Coeff j r * cl31Coeff i (cl31Sigma j r) = 0 := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl31Sigma, cl31Coeff]

private lemma cl31_hadj : ∀ i r,
    star (cl31Coeff i (cl31Sigma i r)) = TauCeti.realCliffordWeight 3 1 i • cl31Coeff i r := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl31Sigma, cl31Coeff, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl31Lift : RealCl 3 1 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  monoGenLiftReal cl31Sigma cl31Coeff cl31_hinv cl31_hsq cl31_hcomm cl31_hanti

private lemma cl31Lift_gen (i : Fin 4) : cl31Lift (realGen 3 1 i) = cl31GenMat i :=
  monoGenLiftReal_gen (p := 3) (q := 1)
    cl31Sigma cl31Coeff cl31_hinv cl31_hsq cl31_hcomm cl31_hanti i

private lemma cl31Lift_cl31P₁ : cl31Lift cl31P₁ = matE 0 0 := by
  rw [cl31P₁_eq_mul, involutionFactor_true, involutionFactor_true]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  rw [map_mul, map_smul, map_smul, map_add, map_add, map_one, realBlade_singleton,
    realBlade_pair (by decide : (1 : Fin 4) < 3), map_mul, cl31Lift_gen 0, cl31Lift_gen 1,
    cl31Lift_gen 3, cl31GenMat_matE_expansions.1, cl31GenMat_matE_expansions.2.1,
    cl31GenMat_matE_expansions.2.2.2]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.one_apply, matE_apply, Fin.sum_univ_four]; norm_num

private lemma cl31Lift_colBasis :
    ∀ i : Fin 4,
      cl31Lift (![cl31P₁, realGen 3 1 1 * cl31P₁, realGen 3 1 2 * cl31P₁,
        realBlade 3 1 {1, 2} * cl31P₁] i) = colMat 0 (Pi.single i 1) := by
  intro i
  fin_cases i <;> dsimp
  · exact cl31Lift_cl31P₁.trans (matE_eq_colMat 0 0)
  · rw [map_mul, cl31Lift_cl31P₁, cl31Lift_gen, matE_eq_colMat]
    simp only [cl31GenMat, monoMat_mul_colMat]
    congr 1; ext r; fin_cases r <;> simp [cl31Sigma, cl31Coeff]
  · rw [map_mul, cl31Lift_cl31P₁, cl31Lift_gen, matE_eq_colMat]
    simp only [cl31GenMat, monoMat_mul_colMat]
    congr 1; ext r; fin_cases r <;> simp [cl31Sigma, cl31Coeff]
  · rw [realBlade_pair (by decide : (1 : Fin 4) < 2), map_mul, map_mul, cl31Lift_cl31P₁,
      cl31Lift_gen, cl31Lift_gen, matE_eq_colMat]
    simp only [cl31GenMat, mul_assoc, monoMat_mul_colMat]
    congr 1; ext r; fin_cases r <;> simp [cl31Sigma, cl31Coeff]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{3,1} \simeq_{\mathbb{R}} M_4(\mathbb{R})$. -/
noncomputable def cl31AlgEquiv : RealCl 3 1 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  monoGenEquivReal (p := 3) (q := 1) (d := 4) (D := ℝ) 0 cl31Sigma cl31Coeff cl31_hinv
    cl31_hsq cl31_hcomm cl31_hanti cl31_hadj (by simp)
    (colSpan_of_basis_real 0 cl31Lift _ cl31Lift_colBasis)

private lemma cl31AlgEquiv_apply_eq (x : RealCl 3 1) : cl31AlgEquiv x = cl31Lift x :=
  monoGenEquivReal_apply (p := 3) (q := 1) (d := 4) (D := ℝ) 0 cl31Sigma cl31Coeff cl31_hinv
    cl31_hsq cl31_hcomm cl31_hanti cl31_hadj _ _ x

@[simp]
theorem cl31AlgEquiv_gen (i : Fin 4) : cl31AlgEquiv (realGen 3 1 i) = cl31GenMat i := by
  rw [cl31AlgEquiv_apply_eq, cl31Lift_gen]

@[simp]
theorem cl31AlgEquiv_cl31P₁ : cl31AlgEquiv cl31P₁ = matE 0 0 := by
  rw [cl31AlgEquiv_apply_eq, cl31Lift_cl31P₁]

theorem isIdempotentElem_cl31P₁ : IsIdempotentElem cl31P₁ :=
  completeOrthogonalIdempotents_cl31P.idem (fun _ ↦ true)

/-- `cl31P₁` is a primitive idempotent in $Cl_{3,1}$. -/
theorem isPrimitiveIdempotent_cl31P₁ : TauCeti.IsPrimitiveIdempotent cl31P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl31AlgEquiv cl31AlgEquiv_cl31P₁

/-- Row 2 two-sided ideal generator $P_1 \cdot 1 \cdot P_1 = P_1$ of $Cl_{3,1}$. -/
theorem cl31_corner_one : cl31P₁ * 1 * cl31P₁ = cl31P₁ := by
  rw [mul_one, isIdempotentElem_cl31P₁.eq]

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{3,1} P_1$ with $\mathbb{R}$.
-/
noncomputable def cl31CornerRingEquiv : isIdempotentElem_cl31P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE (0 : Fin 4) cl31AlgEquiv.toRingEquiv isIdempotentElem_cl31P₁
    cl31AlgEquiv_cl31P₁

@[simp]
theorem cl31CornerRingEquiv_apply (x : isIdempotentElem_cl31P₁.Corner) :
    cl31CornerRingEquiv x = cl31AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply (0 : Fin 4) cl31AlgEquiv.toRingEquiv isIdempotentElem_cl31P₁
    cl31AlgEquiv_cl31P₁ x

/-- Spinor basis $\{P_1, \mathbf{e}_2 P_1, \mathbf{e}_3 P_1, \mathbf{e}_{23} P_1\}$ of
$Cl_{3,1} P_1$ (Row 3). -/
noncomputable def cl31S : Fin 4 → RealCl 3 1 :=
  ![cl31P₁, realGen 3 1 1 * cl31P₁, realGen 3 1 2 * cl31P₁, realBlade 3 1 {1, 2} * cl31P₁]

theorem cl31S_def :
    cl31S =
      ![cl31P₁, realGen 3 1 1 * cl31P₁, realGen 3 1 2 * cl31P₁,
        realBlade 3 1 {1, 2} * cl31P₁] := by rfl

/-- General algebraic spinor $\Psi(s) = \sum_{i=0}^3 s_i S_i$ in $Cl_{3,1} P_1$ (Row 5). -/
noncomputable def cl31Spinor (s : Fin 4 → ℝ) : RealCl 3 1 := ∑ i : Fin 4, s i • cl31S i

theorem cl31Spinor_def (s : Fin 4 → ℝ) : cl31Spinor s = ∑ i : Fin 4, s i • cl31S i := by rfl

/-- Factored presentation of `cl31Spinor s` matching Row 5 of Table VI. -/
theorem cl31Spinor_factored (s : Fin 4 → ℝ) :
    cl31Spinor s =
      (s 0 • 1 + s 1 • realGen 3 1 1 + s 2 • realGen 3 1 2 +
          s 3 • realBlade 3 1 {1, 2}) * cl31P₁ := by
  rw [cl31Spinor_def, Fin.sum_univ_four]
  simp only [cl31S_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Real $4 \times 4$ column-matrix representation $\hat{\Psi}$ of `cl31Spinor s` (Row 6). -/
theorem cl31AlgEquiv_spinor (s : Fin 4 → ℝ) :
    cl31AlgEquiv (cl31Spinor s) = colMat 0 s ∧
      colMat 0 s = s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) + s 1 • matE 1 0 +
        s 2 • matE 2 0 + s 3 • matE 3 0 := by
  have hS : ∀ i : Fin 4, cl31AlgEquiv (cl31S i) = matE i 0 := fun i ↦ by
    have h := cl31Lift_colBasis i
    rw [← cl31AlgEquiv_apply_eq] at h
    simpa [cl31S_def, matE_eq_colMat] using h
  refine ⟨?_, ?_⟩
  · rw [cl31Spinor_def, map_sum]
    ext r c
    simp only [Matrix.sum_apply, map_smul, hS, Matrix.smul_apply, matE_apply, colMat_apply,
      smul_eq_mul, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;> simp
  · ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]

/-- `cl31S` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{3,1} P_1$ of dimension $4$
(Row 3). -/
theorem linearIndependent_and_span_cl31S :
    LinearIndependent ℝ cl31S ∧
      Submodule.span ℝ (Set.range cl31S) =
        (Ideal.span {cl31P₁} : Ideal (RealCl 3 1)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ cl31S := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hmat : colMat (0 : Fin 4) g = colMat 0 0 := by
      rw [← (cl31AlgEquiv_spinor g).1, cl31Spinor_def, hg, map_zero, colMat_zero]
    exact fun i ↦ congrFun (colMat_injective 0 hmat) i
  have htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 1) cl31P₁ = (2 : ℝ)⁻¹ ^ 2 := by
    rw [cl31P₁_eq_mul]
    exact scalarTrace_involutionFactor_mul2_real (by decide) (by decide) (by decide)
  have hdim : Module.finrank ℝ (Ideal.span {cl31P₁} : Ideal (RealCl 3 1)) = 4 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 3) (q := 1) (k := 2) (by omega)
      isIdempotentElem_cl31P₁ htr
  have hmem : ∀ i : Fin 4, cl31S i ∈ (Ideal.span {cl31P₁} : Ideal (RealCl 3 1)) := fun i ↦ by
    fin_cases i <;> dsimp [cl31S_def]
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact ⟨hli, ideal_span_eq_of_linearIndependent cl31P₁ cl31S hmem hli hdim⟩

/-- Row 7 squared spinor norm in $Cl_{3,1}$:
$-\langle \mathbf{e}_{123} \widetilde{\Psi} \mathbf{e}_{123} \Psi \rangle_0 =
\frac{1}{4}\sum_{i=0}^3 s_i^2$. -/
theorem cl31Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 3 1 (cl31Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 1)
          (realBlade 3 1 {0, 1, 2} * CliffordAlgebra.reverse (cl31Spinor s) *
            realBlade 3 1 {0, 1, 2} * cl31Spinor s) ∧
      realSpinorNormSq 3 1 (cl31Spinor s) = (4⁻¹ : ℝ) * ∑ i : Fin 4, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 3) (q := 1) (by decide) (cl31Spinor s)
    have hpow : (-1 : ℝ) ^ (3 * (3 - 1) / 2) = -1 := by norm_num
    rw [posIndexFinset_three, hpow, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hadj : ∀ i : Fin 4,
        (cl31AlgEquiv.toAlgHom (realGen 3 1 i))ᴴ =
          TauCeti.realCliffordWeight 3 1 i • cl31AlgEquiv.toAlgHom (realGen 3 1 i) := fun i ↦ by
      change (cl31AlgEquiv (realGen 3 1 i))ᴴ =
        TauCeti.realCliffordWeight 3 1 i • cl31AlgEquiv (realGen 3 1 i)
      rw [cl31AlgEquiv_apply_eq, cl31Lift_gen, cl31GenMat]
      exact monoMat_conjTranspose_eq (cl31_hinv i) (cl31_hadj i)
    have htr :
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 1) cl31P₁ = (2 : ℝ)⁻¹ ^ 2 := by
      rw [cl31P₁_eq_mul]
      exact scalarTrace_involutionFactor_mul2_real (by decide) (by decide) (by decide)
    have hv : ∑ r : Fin 4, star (s r) * s r = algebraMap ℝ ℝ (∑ i : Fin 4, s i ^ 2) := by
      simp [pow_two]
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl31AlgEquiv.toAlgHom
      cl31AlgEquiv.injective hadj cl31AlgEquiv_cl31P₁ htr (cl31AlgEquiv_spinor s).1 hv).1
    rw [hn, show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num]

/-! ### $Cl_{2,2}[\mathbb{R}(4)]$ (Table VI Summary) -/

/-- Row 1 idempotent cube $\{P_1, P_2, P_3, P_4\}$ of $Cl_{2,2}$ generated by
$(\mathbf{e}_1, \mathbf{e}_{23})$. -/
noncomputable def cl22P_table (ε : Fin 2 → Bool) : RealCl 2 2 :=
  involutionCube ![realGen 2 2 0, realBlade 2 2 {1, 2}] ε

theorem cl22P_table_def (ε : Fin 2 → Bool) :
    cl22P_table ε = involutionCube ![realGen 2 2 0, realBlade 2 2 {1, 2}] ε := by rfl

theorem cl22P_table_true : cl22P_table (fun _ ↦ true) = cl22P := by
  rw [cl22P_table_def, cl22P_def]
  congr 1; funext i; fin_cases i <;> rfl

/-- `cl22P_table` forms a complete family of 4 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl22P_table :
    CompleteOrthogonalIdempotents cl22P_table := by
  have he0 : realGen 2 2 0 * realGen 2 2 0 = 1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  have h12 : realBlade 2 2 {1, 2} * realBlade 2 2 {1, 2} = 1 := by
    rw [realBlade_mul_realBlade, symmDiff_self, Finset.bot_eq_empty, realBlade_empty,
      bladeMulSign_def, Finset.inter_self,
      show (∑ i ∈ ({1, 2} : Finset (Fin 4)), (({1, 2} : Finset (Fin 4)).filter (· < i)).card) = 1
        by decide,
      Finset.prod_pair (by decide), TauCeti.realCliffordWeight_of_lt (by decide),
      TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  have hcomm : Commute (realGen 2 2 0) (realBlade 2 2 {1, 2}) := by
    rw [Commute, SemiconjBy, ← realBlade_singleton, realBlade_mul_realBlade,
      realBlade_mul_realBlade, symmDiff_comm]
    congr 1
    simp [bladeMulSign_def, show ({0} : Finset (Fin 4)) ∩ {1, 2} = ∅ by decide,
      show ({1, 2} : Finset (Fin 4)) ∩ {0} = ∅ by decide,
      show (∑ i ∈ ({0} : Finset (Fin 4)), (({1, 2} : Finset (Fin 4)).filter (· < i)).card) = 0
        by decide,
      show (∑ i ∈ ({1, 2} : Finset (Fin 4)), (({0} : Finset (Fin 4)).filter (· < i)).card) = 2
        by decide]
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;>
    [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

/-- Complete Table VI summary for $Cl_{2,2}[\mathbb{R}(4)]$ assembling Rows 1–7 from
`Cl22Construction.lean`. -/
theorem cl22_table_summary :
    cl22P_table (fun _ ↦ true) = cl22P ∧
      CompleteOrthogonalIdempotents cl22P_table ∧
      TauCeti.IsPrimitiveIdempotent cl22P ∧
      (cl22AlgEquiv cl22P = matE 0 0 ∧ ∀ i : Fin 4, cl22AlgEquiv (realGen 2 2 i) = cl22GenMat i) ∧
      (∀ x : isIdempotentElem_cl22P.Corner, cl22CornerRingEquiv x = cl22AlgEquiv x.1 0 0) ∧
      (LinearIndependent ℝ cl22S ∧
        Submodule.span ℝ (Set.range cl22S) =
          (Ideal.span {cl22P} : Ideal (RealCl 2 2)).restrictScalars ℝ) ∧
      (∀ s : Fin 4 → ℝ,
        cl22AlgEquiv (cl22Spinor s) = colMat 0 s ∧
          colMat 0 s = s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) + s 1 • matE 1 0 +
            s 2 • matE 2 0 + s 3 • matE 3 0) ∧
      (∀ s : Fin 4 → ℝ,
        realSpinorNormSq 2 2 (cl22Spinor s) =
            -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 2)
              (realBlade 2 2 {2, 3} * CliffordAlgebra.reverse (cl22Spinor s) *
                realBlade 2 2 {2, 3} * cl22Spinor s) ∧
          realSpinorNormSq 2 2 (cl22Spinor s) =
            (4⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2)) :=
  ⟨cl22P_table_true, completeOrthogonalIdempotents_cl22P_table, isPrimitiveIdempotent_cl22P,
    ⟨cl22AlgEquiv_cl22P, cl22AlgEquiv_gen⟩, cl22CornerRingEquiv_apply,
    linearIndependent_and_span_cl22S, cl22AlgEquiv_spinor, cl22Spinor_normSq⟩

/-! ### $Cl_{1,3}[\mathbb{H}(2)]$ (Table VI) -/

/-- Row 1 idempotent cube $\{P_1, P_2\}$ of $Cl_{1,3}$ generated by $\mathbf{e}_1$. -/
noncomputable def cl13P (ε : Fin 1 → Bool) : RealCl 1 3 :=
  involutionCube ![realGen 1 3 0] ε

theorem cl13P_def (ε : Fin 1 → Bool) :
    cl13P ε = involutionCube ![realGen 1 3 0] ε := by rfl

/-- Primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ of $Cl_{1,3}$. -/
noncomputable def cl13P₁ : RealCl 1 3 := cl13P (fun _ ↦ true)

/-- Complementary orthogonal idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ of $Cl_{1,3}$. -/
noncomputable def cl13P₂ : RealCl 1 3 := cl13P (fun _ ↦ false)

theorem cl13P₁_def : cl13P₁ = cl13P (fun _ ↦ true) := by rfl
theorem cl13P₂_def : cl13P₂ = cl13P (fun _ ↦ false) := by rfl

theorem cl13P₁_expansion : cl13P₁ = (2⁻¹ : ℝ) • (1 + realGen 1 3 0) :=
  involutionCube_one_true (realGen 1 3 0)

theorem cl13P₂_expansion : cl13P₂ = (2⁻¹ : ℝ) • (1 - realGen 1 3 0) :=
  involutionCube_one_false (realGen 1 3 0)

/-- `cl13P` forms a complete family of 2 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl13P : CompleteOrthogonalIdempotents cl13P :=
  completeOrthogonalIdempotents_one (by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one])

private def cl13Sigma : Fin 4 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0], ![1, 0], ![1, 0]]

private def cl13Coeff : Fin 4 → Fin 2 → ℍ[ℝ] :=
  ![![1, -1], ![-1, 1], ![-quatQ1, -quatQ1], ![-quatQ2, -quatQ2]]

/-- Row 4 quaternionic $2 \times 2$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of $Cl_{1,3}$.
-/
def cl13GenMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  fun i ↦ monoMat (cl13Sigma i) (cl13Coeff i)

theorem cl13GenMat_def :
    cl13GenMat = ![monoMat ![0, 1] ![1, -1], monoMat ![1, 0] ![-1, 1],
      monoMat ![1, 0] ![-quatQ1, -quatQ1], monoMat ![1, 0] ![-quatQ2, -quatQ2]] := by
  funext i; fin_cases i <;> rfl

/-- Standard matrix-unit expansion of the four $Cl_{1,3}$ generator matrices (Table VI Row 4). -/
theorem cl13GenMat_matE_expansions :
    cl13GenMat 0 = matE 0 0 - matE 1 1 ∧
      cl13GenMat 1 = -matE 0 1 + matE 1 0 ∧
      cl13GenMat 2 = (-quatQ1) • (matE 0 1 + matE 1 0) ∧
      cl13GenMat 3 = (-quatQ2) • (matE 0 1 + matE 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      apply QuaternionAlgebra.ext <;>
      simp [cl13GenMat_def, monoMat_apply, matE_apply, quatQ1_def, quatQ2_def])

private lemma cl13_hinv : ∀ i r, cl13Sigma i (cl13Sigma i r) = r := by
  intro i r; fin_cases i <;> fin_cases r <;> rfl

private lemma cl13_hsq : ∀ i r, cl13Coeff i r * cl13Coeff i (cl13Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 1 3 i) := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl13Sigma, cl13Coeff, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private lemma cl13_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl13Sigma j (cl13Sigma i r) = cl13Sigma i (cl13Sigma j r) := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl13_hanti : ∀ i j, i ≠ j → ∀ r,
    cl13Coeff i r * cl13Coeff j (cl13Sigma i r) +
      cl13Coeff j r * cl13Coeff i (cl13Sigma j r) = 0 := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl13Sigma, cl13Coeff]

private lemma cl13_hadj : ∀ i r,
    star (cl13Coeff i (cl13Sigma i r)) = TauCeti.realCliffordWeight 1 3 i • cl13Coeff i r := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl13Sigma, cl13Coeff, TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl13Lift : RealCl 1 3 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl13Sigma cl13Coeff cl13_hinv cl13_hsq cl13_hcomm cl13_hanti

private lemma cl13Lift_gen (i : Fin 4) : cl13Lift (realGen 1 3 i) = cl13GenMat i :=
  monoGenLiftReal_gen (p := 1) (q := 3)
    cl13Sigma cl13Coeff cl13_hinv cl13_hsq cl13_hcomm cl13_hanti i

private lemma cl13Lift_cl13P₁ : cl13Lift cl13P₁ = matE 0 0 := by
  rw [cl13P₁_expansion, map_smul, map_add, map_one, cl13Lift_gen 0, cl13GenMat_matE_expansions.1]
  apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
    apply QuaternionAlgebra.ext <;> simp [matE_apply]; norm_num

private lemma cl13Lift_colBasis :
    (∀ i : Fin 2, cl13Lift (![cl13P₁, realGen 1 3 1 * cl13P₁] i) = colMat 0 (Pi.single i 1)) ∧
    (∀ i : Fin 2, cl13Lift (![realBlade 1 3 {1, 2} * cl13P₁, -(realGen 1 3 2 * cl13P₁)] i) =
      colMat 0 (Pi.single i quatQ1)) ∧
    (∀ i : Fin 2, cl13Lift (![realBlade 1 3 {1, 3} * cl13P₁, -(realGen 1 3 3 * cl13P₁)] i) =
      colMat 0 (Pi.single i quatQ2)) ∧
    (∀ i : Fin 2, cl13Lift
      (![realBlade 1 3 {2, 3} * cl13P₁, realBlade 1 3 {1, 2, 3} * cl13P₁] i) =
      colMat 0 (Pi.single i quatQ3)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> dsimp
    · exact cl13Lift_cl13P₁.trans (matE_eq_colMat 0 0)
    · rw [map_mul, cl13Lift_cl13P₁, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl13Sigma, cl13Coeff]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (1 : Fin 4) < 2), map_mul, map_mul,
        cl13Lift_cl13P₁, cl13Lift_gen, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ1_def]
    · rw [map_neg, map_mul, cl13Lift_cl13P₁, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ1_def]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (1 : Fin 4) < 3), map_mul, map_mul,
        cl13Lift_cl13P₁, cl13Lift_gen, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ2_def]
    · rw [map_neg, map_mul, cl13Lift_cl13P₁, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ2_def]
  · fin_cases i <;> dsimp
    · rw [realBlade_pair (by decide : (2 : Fin 4) < 3), map_mul, map_mul,
        cl13Lift_cl13P₁, cl13Lift_gen, cl13Lift_gen, matE_eq_colMat]
      simp only [cl13GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ1_def, quatQ2_def, quatQ3_def]
    · rw [realBlade_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
        map_mul, map_mul, map_mul, cl13Lift_cl13P₁, cl13Lift_gen, cl13Lift_gen, cl13Lift_gen,
        matE_eq_colMat]
      simp only [cl13GenMat, mul_assoc, monoMat_mul_colMat]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl13Sigma, cl13Coeff, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{1,3} \simeq_{\mathbb{R}} M_2(\mathbb{H})$. -/
noncomputable def cl13AlgEquiv : RealCl 1 3 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenEquivReal (p := 1) (q := 3) (d := 2) (D := ℍ[ℝ]) 0 cl13Sigma cl13Coeff cl13_hinv
    cl13_hsq cl13_hcomm cl13_hanti cl13_hadj (by rw [finrank_quaternion_real]; norm_num)
    (colSpan_of_basis_quat 0 cl13Lift _ _ _ _ cl13Lift_colBasis.1 cl13Lift_colBasis.2.1
      cl13Lift_colBasis.2.2.1 cl13Lift_colBasis.2.2.2)

private lemma cl13AlgEquiv_apply_eq (x : RealCl 1 3) : cl13AlgEquiv x = cl13Lift x :=
  monoGenEquivReal_apply (p := 1) (q := 3) (d := 2) (D := ℍ[ℝ]) 0 cl13Sigma cl13Coeff cl13_hinv
    cl13_hsq cl13_hcomm cl13_hanti cl13_hadj _ _ x

@[simp]
theorem cl13AlgEquiv_gen (i : Fin 4) : cl13AlgEquiv (realGen 1 3 i) = cl13GenMat i := by
  rw [cl13AlgEquiv_apply_eq, cl13Lift_gen]

@[simp]
theorem cl13AlgEquiv_cl13P₁ : cl13AlgEquiv cl13P₁ = matE 0 0 := by
  rw [cl13AlgEquiv_apply_eq, cl13Lift_cl13P₁]

theorem isIdempotentElem_cl13P₁ : IsIdempotentElem cl13P₁ :=
  completeOrthogonalIdempotents_cl13P.idem (fun _ ↦ true)

/-- `cl13P₁` is a primitive idempotent in $Cl_{1,3}$. -/
theorem isPrimitiveIdempotent_cl13P₁ : TauCeti.IsPrimitiveIdempotent cl13P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl13AlgEquiv cl13AlgEquiv_cl13P₁

/-- Row 2 two-sided ideal basis $\{P_1, P_1 \mathbf{e}_{23} P_1, P_1 \mathbf{e}_{24} P_1,
P_1 \mathbf{e}_{34} P_1\}$ mapping to $\{1, q_1, q_2, q_3\} E_{11}$. -/
theorem cl13_corner_images :
    cl13AlgEquiv (cl13P₁ * 1 * cl13P₁) = (1 : ℍ[ℝ]) • matE 0 0 ∧
      cl13AlgEquiv (cl13P₁ * realBlade 1 3 {1, 2} * cl13P₁) = quatQ1 • matE 0 0 ∧
      cl13AlgEquiv (cl13P₁ * realBlade 1 3 {1, 3} * cl13P₁) = quatQ2 • matE 0 0 ∧
      cl13AlgEquiv (cl13P₁ * realBlade 1 3 {2, 3} * cl13P₁) = quatQ3 • matE 0 0 := by
  have hb12 : realBlade 1 3 {1, 2} = realGen 1 3 1 * realGen 1 3 2 := realBlade_pair (by decide)
  have hb13 : realBlade 1 3 {1, 3} = realGen 1 3 1 * realGen 1 3 3 := realBlade_pair (by decide)
  have hb23 : realBlade 1 3 {2, 3} = realGen 1 3 2 * realGen 1 3 3 := realBlade_pair (by decide)
  simp only [mul_one, hb12, hb13, hb23, map_mul, cl13AlgEquiv_cl13P₁, cl13AlgEquiv_gen,
    cl13GenMat_def, monoMat_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [Matrix.mul_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def])

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{1,3} P_1$ with $\mathbb{H}$.
-/
noncomputable def cl13CornerRingEquiv : isIdempotentElem_cl13P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE (0 : Fin 2) cl13AlgEquiv.toRingEquiv isIdempotentElem_cl13P₁
    cl13AlgEquiv_cl13P₁

@[simp]
theorem cl13CornerRingEquiv_apply (x : isIdempotentElem_cl13P₁.Corner) :
    cl13CornerRingEquiv x = cl13AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply (0 : Fin 2) cl13AlgEquiv.toRingEquiv isIdempotentElem_cl13P₁
    cl13AlgEquiv_cl13P₁ x

/-- Real 8-element spinor basis of the minimal left ideal $Cl_{1,3} P_1$ matching Row 3 and Row 5.
-/
noncomputable def cl13S : Fin 8 → RealCl 1 3 :=
  ![cl13P₁, realBlade 1 3 {1, 2} * cl13P₁, realBlade 1 3 {1, 3} * cl13P₁,
    realBlade 1 3 {2, 3} * cl13P₁, realGen 1 3 1 * cl13P₁, realGen 1 3 2 * cl13P₁,
    realGen 1 3 3 * cl13P₁, realBlade 1 3 {1, 2, 3} * cl13P₁]

theorem cl13S_def :
    cl13S = ![cl13P₁, realBlade 1 3 {1, 2} * cl13P₁, realBlade 1 3 {1, 3} * cl13P₁,
      realBlade 1 3 {2, 3} * cl13P₁, realGen 1 3 1 * cl13P₁, realGen 1 3 2 * cl13P₁,
      realGen 1 3 3 * cl13P₁, realBlade 1 3 {1, 2, 3} * cl13P₁] := by rfl

/-- General algebraic spinor $\Psi(s) = \sum_{i=0}^7 s_i S_i$ in $Cl_{1,3} P_1$ (Row 5). -/
noncomputable def cl13Spinor (s : Fin 8 → ℝ) : RealCl 1 3 := ∑ i : Fin 8, s i • cl13S i

theorem cl13Spinor_def (s : Fin 8 → ℝ) : cl13Spinor s = ∑ i : Fin 8, s i • cl13S i := by rfl

/-- Factored presentation of `cl13Spinor s` matching Row 5 of Table VI. -/
theorem cl13Spinor_factored (s : Fin 8 → ℝ) :
    cl13Spinor s =
      (s 0 • 1 + s 1 • realBlade 1 3 {1, 2} + s 2 • realBlade 1 3 {1, 3} +
          s 3 • realBlade 1 3 {2, 3} + s 4 • realGen 1 3 1 + s 5 • realGen 1 3 2 +
          s 6 • realGen 1 3 3 + s 7 • realBlade 1 3 {1, 2, 3}) * cl13P₁ := by
  rw [cl13Spinor_def, Fin.sum_univ_eight]
  simp only [cl13S_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_mul, smul_mul_assoc, one_mul, add_assoc]

/-- Quaternionic $2 \times 2$ matrix representation $\hat{\Psi}$ of `cl13Spinor s` (Row 6). -/
theorem cl13AlgEquiv_spinor (s : Fin 8 → ℝ) :
    let v : Fin 2 → ℍ[ℝ] := ![⟨s 0, s 1, s 2, s 3⟩, ⟨s 4, -s 5, -s 6, s 7⟩]
    cl13AlgEquiv (cl13Spinor s) = colMat 0 v ∧
      colMat 0 v =
        (algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) - s 5 • quatQ1 - s 6 • quatQ2 + s 7 • quatQ3) • matE 1 0 := by
  have hcol : ∀ i : Fin 8, cl13AlgEquiv (cl13S i) =
      ![matE 0 0, quatQ1 • matE 0 0, quatQ2 • matE 0 0, quatQ3 • matE 0 0,
        matE 1 0, (-quatQ1) • matE 1 0, (-quatQ2) • matE 1 0, quatQ3 • matE 1 0] i := by
    intro i
    fin_cases i <;> dsimp [cl13S_def]
    · exact cl13AlgEquiv_cl13P₁
    · have h := cl13Lift_colBasis.2.1 0
      dsimp at h; rw [← cl13AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
    · have h := cl13Lift_colBasis.2.2.1 0
      dsimp at h; rw [← cl13AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
    · have h := cl13Lift_colBasis.2.2.2 0
      dsimp at h; rw [← cl13AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
    · have h := cl13Lift_colBasis.1 1
      dsimp at h; rw [← cl13AlgEquiv_apply_eq, ← matE_eq_colMat] at h; exact h
    · have h := congrArg Neg.neg (cl13Lift_colBasis.2.1 1)
      dsimp at h; rw [map_neg, neg_neg, ← cl13AlgEquiv_apply_eq, colMat_single_quat,
        ← neg_smul] at h
      exact h
    · have h := congrArg Neg.neg (cl13Lift_colBasis.2.2.1 1)
      dsimp at h; rw [map_neg, neg_neg, ← cl13AlgEquiv_apply_eq, colMat_single_quat,
        ← neg_smul] at h
      exact h
    · have h := cl13Lift_colBasis.2.2.2 1
      dsimp at h; rw [← cl13AlgEquiv_apply_eq, colMat_single_quat] at h; exact h
  refine quat2_spinor_eq cl13AlgEquiv cl13S s _ hcol _ _ ?_ ?_
  · rw [Fin.sum_univ_eight]
    apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl13_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 3) cl13P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl13P₁_def, cl13P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace _ (involutionFactor (realGen 1 3 0) true * 1) = _
  rw [mul_one, ← realBlade_singleton, pow_one]
  exact scalarTrace_involutionFactor_real (by decide) true

/-- `cl13S` is an $\mathbb{R}$-basis of the minimal left ideal $Cl_{1,3} P_1$ of dimension $8$
(Row 3). -/
theorem linearIndependent_and_span_cl13S :
    LinearIndependent ℝ cl13S ∧
      Submodule.span ℝ (Set.range cl13S) =
        (Ideal.span {cl13P₁} : Ideal (RealCl 1 3)).restrictScalars ℝ ∧
      (Ideal.span {cl13P₁, realGen 1 3 1 * cl13P₁} : Ideal (RealCl 1 3)) =
        Ideal.span {cl13P₁} := by
  have hmem : ∀ i : Fin 8, cl13S i ∈ (Ideal.span {cl13P₁} : Ideal (RealCl 1 3)) := fun i ↦ by
    fin_cases i <;> dsimp [cl13S_def]
    · exact Ideal.subset_span rfl
    all_goals exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat2 cl13AlgEquiv isIdempotentElem_cl13P₁
    cl13_scalarTrace_P₁ hmem (fun g ↦ (cl13AlgEquiv_spinor g).1) fun g h00 h10 ↦ by
      intro i; fin_cases i
      · exact congrArg QuaternionAlgebra.re h00
      · exact congrArg QuaternionAlgebra.imI h00
      · exact congrArg QuaternionAlgebra.imJ h00
      · exact congrArg QuaternionAlgebra.imK h00
      · exact congrArg QuaternionAlgebra.re h10
      · simpa using congrArg QuaternionAlgebra.imI h10
      · simpa using congrArg QuaternionAlgebra.imJ h10
      · exact congrArg QuaternionAlgebra.imK h10
  refine ⟨hli, hsp, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · exact Ideal.subset_span rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl
    exact Ideal.subset_span (Set.mem_insert _ _)

/-- Row 7 squared spinor norm in $Cl_{1,3}$:
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{2}\sum_{i=0}^7 s_i^2$. -/
theorem cl13Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 1 3 (cl13Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 3)
          (realGen 1 3 0 * CliffordAlgebra.reverse (cl13Spinor s) *
            realGen 1 3 0 * cl13Spinor s) ∧
      realSpinorNormSq 1 3 (cl13Spinor s) = (2⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 1) (q := 3) (by decide) (cl13Spinor s)
    rw [posIndexFinset_one, realBlade_singleton, show 1 * (1 - 1) / 2 = 0 by norm_num, pow_zero,
      one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin 4,
        (cl13AlgEquiv.toAlgHom (realGen 1 3 i))ᴴ =
          TauCeti.realCliffordWeight 1 3 i • cl13AlgEquiv.toAlgHom (realGen 1 3 i) := fun i ↦ by
      change (cl13AlgEquiv (realGen 1 3 i))ᴴ =
        TauCeti.realCliffordWeight 1 3 i • cl13AlgEquiv (realGen 1 3 i)
      rw [cl13AlgEquiv_apply_eq, cl13Lift_gen, cl13GenMat]
      exact monoMat_conjTranspose_eq (cl13_hinv i) (cl13_hadj i)
    have hv : ∑ r : Fin 2,
        star ((![⟨s 0, s 1, s 2, s 3⟩, ⟨s 4, -s 5, -s 6, s 7⟩] : Fin 2 → ℍ[ℝ]) r) *
          (![⟨s 0, s 1, s 2, s 3⟩, ⟨s 4, -s 5, -s 6, s 7⟩] : Fin 2 → ℍ[ℝ]) r =
        algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, s i ^ 2) := by
      rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
      dsimp; congr 1; ring
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl13AlgEquiv.toAlgHom
      cl13AlgEquiv.injective hadj cl13AlgEquiv_cl13P₁ cl13_scalarTrace_P₁
      (cl13AlgEquiv_spinor s).1 hv).1
    simpa using hn

/-! ### $Cl_{0,4}[\mathbb{H}(2)]$ (Table VI) -/

/-- Row 1 idempotent cube $\{P_1, P_2\}$ of $Cl_{0,4}$ generated by $\mathbf{e}_{123}$. -/
noncomputable def cl04P (ε : Fin 1 → Bool) : RealCl 0 4 :=
  involutionCube ![realBlade 0 4 {0, 1, 2}] ε

theorem cl04P_def (ε : Fin 1 → Bool) :
    cl04P ε = involutionCube ![realBlade 0 4 {0, 1, 2}] ε := by rfl

/-- Primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_{123})$ of $Cl_{0,4}$. -/
noncomputable def cl04P₁ : RealCl 0 4 := cl04P (fun _ ↦ true)

/-- Complementary orthogonal idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_{123})$ of $Cl_{0,4}$.
-/
noncomputable def cl04P₂ : RealCl 0 4 := cl04P (fun _ ↦ false)

theorem cl04P₁_def : cl04P₁ = cl04P (fun _ ↦ true) := by rfl
theorem cl04P₂_def : cl04P₂ = cl04P (fun _ ↦ false) := by rfl

theorem cl04P₁_expansion : cl04P₁ = (2⁻¹ : ℝ) • (1 + realBlade 0 4 {0, 1, 2}) :=
  involutionCube_one_true (realBlade 0 4 {0, 1, 2})

theorem cl04P₂_expansion : cl04P₂ = (2⁻¹ : ℝ) • (1 - realBlade 0 4 {0, 1, 2}) :=
  involutionCube_one_false (realBlade 0 4 {0, 1, 2})

/-- `cl04P` forms a complete family of 2 mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_cl04P : CompleteOrthogonalIdempotents cl04P := by
  refine completeOrthogonalIdempotents_one ?_
  rw [realBlade_mul_realBlade, symmDiff_self, Finset.bot_eq_empty, realBlade_empty,
    bladeMulSign_def, Finset.inter_self]
  have hinv : (∑ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      (({0, 1, 2} : Finset (Fin 4)).filter (· < i)).card) = 3 := by decide
  have hw : (∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), TauCeti.realCliffordWeight 0 4 i) = -1 := by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      TauCeti.realCliffordWeight_of_le (by decide), TauCeti.realCliffordWeight_of_le (by decide),
      TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  rw [hinv, hw, show (-1 : ℝ) ^ 3 * -1 = 1 by norm_num, one_smul]

private def cl04Sigma : Fin 4 → Fin 2 → Fin 2 :=
  ![![0, 1], ![0, 1], ![0, 1], ![1, 0]]

private def cl04Coeff : Fin 4 → Fin 2 → ℍ[ℝ] :=
  ![![-quatQ1, quatQ1], ![-quatQ2, quatQ2], ![-quatQ3, quatQ3], ![1, -1]]

/-- Row 4 quaternionic $2 \times 2$ generator matrices $\hat{e}_1, \dots, \hat{e}_4$ of $Cl_{0,4}$.
-/
def cl04GenMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  fun i ↦ monoMat (cl04Sigma i) (cl04Coeff i)

theorem cl04GenMat_def :
    cl04GenMat = ![monoMat ![0, 1] ![-quatQ1, quatQ1], monoMat ![0, 1] ![-quatQ2, quatQ2],
      monoMat ![0, 1] ![-quatQ3, quatQ3], monoMat ![1, 0] ![1, -1]] := by
  funext i; fin_cases i <;> rfl

/-- Standard matrix-unit expansion of the four $Cl_{0,4}$ generator matrices (Table VI Row 4). -/
theorem cl04GenMat_matE_expansions :
    cl04GenMat 0 = (-quatQ1) • matE 0 0 + quatQ1 • matE 1 1 ∧
      cl04GenMat 1 = (-quatQ2) • matE 0 0 + quatQ2 • matE 1 1 ∧
      cl04GenMat 2 = (-quatQ3) • matE 0 0 + quatQ3 • matE 1 1 ∧
      cl04GenMat 3 = matE 0 1 - matE 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
      apply QuaternionAlgebra.ext <;>
      simp [cl04GenMat_def, monoMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def])

private lemma cl04_hinv : ∀ i r, cl04Sigma i (cl04Sigma i r) = r := by
  intro i r; fin_cases i <;> fin_cases r <;> rfl

private lemma cl04_hsq : ∀ i r, cl04Coeff i r * cl04Coeff i (cl04Sigma i r) =
    algebraMap ℝ ℍ[ℝ] (TauCeti.realCliffordWeight 0 4 i) := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl04Sigma, cl04Coeff, TauCeti.realCliffordWeight_of_le]

private lemma cl04_hcomm : ∀ i j, i ≠ j → ∀ r,
    cl04Sigma j (cl04Sigma i r) = cl04Sigma i (cl04Sigma j r) := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma cl04_hanti : ∀ i j, i ≠ j → ∀ r,
    cl04Coeff i r * cl04Coeff j (cl04Sigma i r) +
      cl04Coeff j r * cl04Coeff i (cl04Sigma j r) = 0 := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    first | exact absurd rfl hij | simp [cl04Sigma, cl04Coeff]

private lemma cl04_hadj : ∀ i r,
    star (cl04Coeff i (cl04Sigma i r)) = TauCeti.realCliffordWeight 0 4 i • cl04Coeff i r := by
  intro i r
  fin_cases i <;> fin_cases r <;>
    simp [cl04Sigma, cl04Coeff, TauCeti.realCliffordWeight_of_le]

private noncomputable def cl04Lift : RealCl 0 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenLiftReal cl04Sigma cl04Coeff cl04_hinv cl04_hsq cl04_hcomm cl04_hanti

private lemma cl04Lift_gen (i : Fin 4) : cl04Lift (realGen 0 4 i) = cl04GenMat i :=
  monoGenLiftReal_gen (p := 0) (q := 4)
    cl04Sigma cl04Coeff cl04_hinv cl04_hsq cl04_hcomm cl04_hanti i

private lemma cl04Lift_cl04P₁ : cl04Lift cl04P₁ = matE 0 0 := by
  rw [cl04P₁_expansion, map_smul, map_add, map_one,
    realBlade_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
    map_mul, map_mul, cl04Lift_gen 0, cl04Lift_gen 1, cl04Lift_gen 2,
    cl04GenMat_matE_expansions.1, cl04GenMat_matE_expansions.2.1,
    cl04GenMat_matE_expansions.2.2.1]
  apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;>
    apply QuaternionAlgebra.ext <;>
    simp [Matrix.mul_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def];
    norm_num

private lemma cl04Lift_colBasis :
    (∀ i : Fin 2, cl04Lift (![cl04P₁, -(realGen 0 4 3 * cl04P₁)] i) = colMat 0 (Pi.single i 1)) ∧
    (∀ i : Fin 2, cl04Lift (![-(realGen 0 4 0 * cl04P₁), -(realBlade 0 4 {0, 3} * cl04P₁)] i) =
      colMat 0 (Pi.single i quatQ1)) ∧
    (∀ i : Fin 2, cl04Lift (![-(realGen 0 4 1 * cl04P₁), -(realBlade 0 4 {1, 3} * cl04P₁)] i) =
      colMat 0 (Pi.single i quatQ2)) ∧
    (∀ i : Fin 2, cl04Lift (![-(realGen 0 4 2 * cl04P₁), -(realBlade 0 4 {2, 3} * cl04P₁)] i) =
      colMat 0 (Pi.single i quatQ3)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> dsimp
    · exact cl04Lift_cl04P₁.trans (matE_eq_colMat 0 0)
    · rw [map_neg, map_mul, cl04Lift_cl04P₁, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff]
  · fin_cases i <;> dsimp
    · rw [map_neg, map_mul, cl04Lift_cl04P₁, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ1_def]
    · rw [realBlade_pair (by decide : (0 : Fin 4) < 3), map_neg, map_mul, map_mul,
        cl04Lift_cl04P₁, cl04Lift_gen, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, mul_assoc, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ1_def]
  · fin_cases i <;> dsimp
    · rw [map_neg, map_mul, cl04Lift_cl04P₁, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ2_def]
    · rw [realBlade_pair (by decide : (1 : Fin 4) < 3), map_neg, map_mul, map_mul,
        cl04Lift_cl04P₁, cl04Lift_gen, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, mul_assoc, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ2_def]
  · fin_cases i <;> dsimp
    · rw [map_neg, map_mul, cl04Lift_cl04P₁, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ3_def]
    · rw [realBlade_pair (by decide : (2 : Fin 4) < 3), map_neg, map_mul, map_mul,
        cl04Lift_cl04P₁, cl04Lift_gen, cl04Lift_gen, matE_eq_colMat]
      simp only [cl04GenMat, mul_assoc, monoMat_mul_colMat, colMat_neg]
      exact quat2_col_close _ _ fun r ↦ by
        fin_cases r <;> simp [cl04Sigma, cl04Coeff, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Canonical $\mathbb{R}$-algebra isomorphism $Cl_{0,4} \simeq_{\mathbb{R}} M_2(\mathbb{H})$. -/
noncomputable def cl04AlgEquiv : RealCl 0 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  monoGenEquivReal (p := 0) (q := 4) (d := 2) (D := ℍ[ℝ]) 0 cl04Sigma cl04Coeff cl04_hinv
    cl04_hsq cl04_hcomm cl04_hanti cl04_hadj (by rw [finrank_quaternion_real]; norm_num)
    (colSpan_of_basis_quat 0 cl04Lift _ _ _ _ cl04Lift_colBasis.1 cl04Lift_colBasis.2.1
      cl04Lift_colBasis.2.2.1 cl04Lift_colBasis.2.2.2)

private lemma cl04AlgEquiv_apply_eq (x : RealCl 0 4) : cl04AlgEquiv x = cl04Lift x :=
  monoGenEquivReal_apply (p := 0) (q := 4) (d := 2) (D := ℍ[ℝ]) 0 cl04Sigma cl04Coeff cl04_hinv
    cl04_hsq cl04_hcomm cl04_hanti cl04_hadj _ _ x

@[simp]
theorem cl04AlgEquiv_gen (i : Fin 4) : cl04AlgEquiv (realGen 0 4 i) = cl04GenMat i := by
  rw [cl04AlgEquiv_apply_eq, cl04Lift_gen]

@[simp]
theorem cl04AlgEquiv_cl04P₁ : cl04AlgEquiv cl04P₁ = matE 0 0 := by
  rw [cl04AlgEquiv_apply_eq, cl04Lift_cl04P₁]

theorem isIdempotentElem_cl04P₁ : IsIdempotentElem cl04P₁ :=
  completeOrthogonalIdempotents_cl04P.idem (fun _ ↦ true)

/-- `cl04P₁` is a primitive idempotent in $Cl_{0,4}$. -/
theorem isPrimitiveIdempotent_cl04P₁ : TauCeti.IsPrimitiveIdempotent cl04P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl04AlgEquiv cl04AlgEquiv_cl04P₁

/-- Row 2 two-sided ideal basis $\{P_1, P_1 \mathbf{e}_1 P_1, P_1 \mathbf{e}_2 P_1,
P_1 \mathbf{e}_3 P_1\}$ mapping to $\{1, -q_1, -q_2, -q_3\} E_{11}$. -/
theorem cl04_corner_images :
    cl04AlgEquiv (cl04P₁ * 1 * cl04P₁) = (1 : ℍ[ℝ]) • matE 0 0 ∧
      cl04AlgEquiv (cl04P₁ * realGen 0 4 0 * cl04P₁) = (-quatQ1) • matE 0 0 ∧
      cl04AlgEquiv (cl04P₁ * realGen 0 4 1 * cl04P₁) = (-quatQ2) • matE 0 0 ∧
      cl04AlgEquiv (cl04P₁ * realGen 0 4 2 * cl04P₁) = (-quatQ3) • matE 0 0 := by
  simp only [mul_one, map_mul, cl04AlgEquiv_cl04P₁, cl04AlgEquiv_gen, cl04GenMat_def, monoMat_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [Matrix.mul_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def])

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{0,4} P_1$ with $\mathbb{H}$.
-/
noncomputable def cl04CornerRingEquiv : isIdempotentElem_cl04P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE (0 : Fin 2) cl04AlgEquiv.toRingEquiv isIdempotentElem_cl04P₁
    cl04AlgEquiv_cl04P₁

@[simp]
theorem cl04CornerRingEquiv_apply (x : isIdempotentElem_cl04P₁.Corner) :
    cl04CornerRingEquiv x = cl04AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply (0 : Fin 2) cl04AlgEquiv.toRingEquiv isIdempotentElem_cl04P₁
    cl04AlgEquiv_cl04P₁ x

/-- Real 8-element spinor basis of the minimal left ideal $Cl_{0,4} P_1$ matching Row 5. -/
noncomputable def cl04S : Fin 8 → RealCl 0 4 :=
  ![-cl04P₁, -(realGen 0 4 0 * cl04P₁), realGen 0 4 1 * cl04P₁, realGen 0 4 2 * cl04P₁,
    -(realGen 0 4 3 * cl04P₁), realBlade 0 4 {0, 3} * cl04P₁, -(realBlade 0 4 {1, 3} * cl04P₁),
    realBlade 0 4 {2, 3} * cl04P₁]

theorem cl04S_def :
    cl04S = ![-cl04P₁, -(realGen 0 4 0 * cl04P₁), realGen 0 4 1 * cl04P₁,
      realGen 0 4 2 * cl04P₁, -(realGen 0 4 3 * cl04P₁), realBlade 0 4 {0, 3} * cl04P₁,
      -(realBlade 0 4 {1, 3} * cl04P₁), realBlade 0 4 {2, 3} * cl04P₁] := by rfl

/-- General algebraic spinor $\Psi(s) = \sum_{i=0}^7 s_i S_i$ in $Cl_{0,4} P_1$ (Row 5). -/
noncomputable def cl04Spinor (s : Fin 8 → ℝ) : RealCl 0 4 := ∑ i : Fin 8, s i • cl04S i

theorem cl04Spinor_def (s : Fin 8 → ℝ) : cl04Spinor s = ∑ i : Fin 8, s i • cl04S i := by rfl

/-- Factored presentation of `cl04Spinor s` matching Row 5 of Table VI. -/
theorem cl04Spinor_factored (s : Fin 8 → ℝ) :
    cl04Spinor s =
      (-(s 0 • 1) - s 1 • realGen 0 4 0 + s 2 • realGen 0 4 1 + s 3 • realGen 0 4 2 -
          s 4 • realGen 0 4 3 + s 5 • realBlade 0 4 {0, 3} - s 6 • realBlade 0 4 {1, 3} +
          s 7 • realBlade 0 4 {2, 3}) * cl04P₁ := by
  rw [cl04Spinor_def, Fin.sum_univ_eight]
  simp only [cl04S_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, smul_neg, add_assoc]

/-- Quaternionic $2 \times 2$ matrix representation $\hat{\Psi}$ of `cl04Spinor s` (Row 6). -/
theorem cl04AlgEquiv_spinor (s : Fin 8 → ℝ) :
    let v : Fin 2 → ℍ[ℝ] := ![⟨-s 0, s 1, -s 2, -s 3⟩, ⟨s 4, -s 5, s 6, -s 7⟩]
    cl04AlgEquiv (cl04Spinor s) = colMat 0 v ∧
      colMat 0 v =
        (-algebraMap ℝ ℍ[ℝ] (s 0) + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3) •
            (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
          (algebraMap ℝ ℍ[ℝ] (s 4) - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) • matE 1 0 := by
  have hcol : ∀ i : Fin 8, cl04AlgEquiv (cl04S i) =
      ![-matE 0 0, quatQ1 • matE 0 0, (-quatQ2) • matE 0 0, (-quatQ3) • matE 0 0,
        matE 1 0, (-quatQ1) • matE 1 0, quatQ2 • matE 1 0, (-quatQ3) • matE 1 0] i := by
    intro i; fin_cases i <;> dsimp [cl04S_def]
    · simp [cl04S_def, cl04AlgEquiv_cl04P₁]
    · have h := cl04Lift_colBasis.2.1 0; dsimp at h
      rwa [← cl04AlgEquiv_apply_eq, colMat_single_quat] at h
    · have h := congrArg Neg.neg (cl04Lift_colBasis.2.2.1 0); dsimp at h
      rwa [map_neg, neg_neg, ← cl04AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
    · have h := congrArg Neg.neg (cl04Lift_colBasis.2.2.2 0); dsimp at h
      rwa [map_neg, neg_neg, ← cl04AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
    · have h := cl04Lift_colBasis.1 1; dsimp at h
      rwa [← cl04AlgEquiv_apply_eq, ← matE_eq_colMat] at h
    · have h := congrArg Neg.neg (cl04Lift_colBasis.2.1 1); dsimp at h
      rwa [map_neg, neg_neg, ← cl04AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
    · have h := cl04Lift_colBasis.2.2.1 1; dsimp at h
      rwa [← cl04AlgEquiv_apply_eq, colMat_single_quat] at h
    · have h := congrArg Neg.neg (cl04Lift_colBasis.2.2.2 1); dsimp at h
      rwa [map_neg, neg_neg, ← cl04AlgEquiv_apply_eq, colMat_single_quat, ← neg_smul] at h
  refine quat2_spinor_eq cl04AlgEquiv cl04S s _ hcol _ _ ?_ ?_
  · rw [Fin.sum_univ_eight]
    apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]
  · apply Matrix.ext; intro r c; fin_cases r <;> fin_cases c <;> apply QuaternionAlgebra.ext <;>
      simp [colMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

private lemma cl04_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 4) cl04P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl04P₁_def, cl04P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace _ (involutionFactor (realBlade 0 4 {0, 1, 2}) true * 1) = _
  rw [mul_one, pow_one]
  exact scalarTrace_involutionFactor_real (by decide) true

/-- `cl04S` is an $\mathbb{R}$-basis spanning both $Cl_{0,4} P_1$ and the Row 3 ideal generated by
$\{\mathbf{e}_3 P_1, \mathbf{e}_{34} P_1\}$. -/
theorem linearIndependent_and_span_cl04S :
    LinearIndependent ℝ cl04S ∧
      Submodule.span ℝ (Set.range cl04S) =
        (Ideal.span {cl04P₁} : Ideal (RealCl 0 4)).restrictScalars ℝ ∧
      (Ideal.span {realGen 0 4 2 * cl04P₁, realBlade 0 4 {2, 3} * cl04P₁} :
        Ideal (RealCl 0 4)) = Ideal.span {cl04P₁} := by
  have hmem : ∀ i : Fin 8, cl04S i ∈ (Ideal.span {cl04P₁} : Ideal (RealCl 0 4)) := fun i ↦ by
    fin_cases i <;> dsimp [cl04S_def]
    · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
    all_goals first
      | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      | exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_quat2 cl04AlgEquiv isIdempotentElem_cl04P₁
    cl04_scalarTrace_P₁ hmem (fun g ↦ (cl04AlgEquiv_spinor g).1) fun g h00 h10 ↦ by
      intro i; fin_cases i
      · simpa using congrArg QuaternionAlgebra.re h00
      · exact congrArg QuaternionAlgebra.imI h00
      · simpa using congrArg QuaternionAlgebra.imJ h00
      · simpa using congrArg QuaternionAlgebra.imK h00
      · exact congrArg QuaternionAlgebra.re h10
      · simpa using congrArg QuaternionAlgebra.imI h10
      · exact congrArg QuaternionAlgebra.imJ h10
      · simpa using congrArg QuaternionAlgebra.imK h10
  refine ⟨hli, hsp, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]; rintro _ (rfl | rfl) <;>
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le]; rintro _ rfl
    have he3 : (-realGen 0 4 2) * (realGen 0 4 2 * cl04P₁) = cl04P₁ := by
      rw [neg_mul, ← mul_assoc, realGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide),
        map_neg, map_one, neg_one_mul, neg_neg]
    simpa [he3] using (Ideal.mul_mem_left _ (-realGen 0 4 2)
      (Ideal.subset_span (Set.mem_insert _ _)) :
      (-realGen 0 4 2) * (realGen 0 4 2 * cl04P₁) ∈
        (Ideal.span {realGen 0 4 2 * cl04P₁, realBlade 0 4 {2, 3} * cl04P₁} :
          Ideal (RealCl 0 4)))

/-- Row 7 squared spinor norm in $Cl_{0,4}$:
$\langle \cliffordconjugate{\Psi} \Psi \rangle_0 = \frac{1}{2}\sum_{i=0}^7 s_i^2$. -/
theorem cl04Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 0 4 (cl04Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 4)
          (star (cl04Spinor s) * cl04Spinor s) ∧
      realSpinorNormSq 0 4 (cl04Spinor s) = (2⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 0) (q := 4) (by decide) (cl04Spinor s)
    rw [posIndexFinset_zero, realBlade_empty, one_mul, mul_one,
      show 0 * (0 - 1) / 2 = 0 by norm_num, pow_zero, one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin 4,
        (cl04AlgEquiv.toAlgHom (realGen 0 4 i))ᴴ =
          TauCeti.realCliffordWeight 0 4 i • cl04AlgEquiv.toAlgHom (realGen 0 4 i) := fun i ↦ by
      change (cl04AlgEquiv (realGen 0 4 i))ᴴ =
        TauCeti.realCliffordWeight 0 4 i • cl04AlgEquiv (realGen 0 4 i)
      rw [cl04AlgEquiv_apply_eq, cl04Lift_gen, cl04GenMat]
      exact monoMat_conjTranspose_eq (cl04_hinv i) (cl04_hadj i)
    have hv : ∑ r : Fin 2,
        star ((![⟨-s 0, s 1, -s 2, -s 3⟩, ⟨s 4, -s 5, s 6, -s 7⟩] : Fin 2 → ℍ[ℝ]) r) *
          (![⟨-s 0, s 1, -s 2, -s 3⟩, ⟨s 4, -s 5, s 6, -s 7⟩] : Fin 2 → ℍ[ℝ]) r =
        algebraMap ℝ ℍ[ℝ] (∑ i : Fin 8, s i ^ 2) := by
      rw [Fin.sum_univ_two, star_mul_self_quat, star_mul_self_quat, ← map_add, Fin.sum_univ_eight]
      dsimp; congr 1; ring
    have hn := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl04AlgEquiv.toAlgHom
      cl04AlgEquiv.injective hadj cl04AlgEquiv_cl04P₁ cl04_scalarTrace_P₁
      (cl04AlgEquiv_spinor s).1 hv).1
    simpa using hn

end Papers.arxiv_2412_14677
