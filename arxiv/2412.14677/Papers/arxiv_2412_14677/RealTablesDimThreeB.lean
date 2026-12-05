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

/-!
# Real Spinor Data Table for Vector Space Dimension $n = 3$, Part B ($Cl_{1,2}, Cl_{0,3}$)

Formalizes every row (Items 1–7) of columns 3 and 4 of Table V (`spinorTables.tex`, lines 275–366)
in A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering $Cl_{1,2} \cong M_2(\mathbb{C})$ and
$Cl_{0,3} \cong \mathbb{H}(1) \times \mathbb{H}(1)$, plus the counterexample `cl03_not_mat2_quat`
for the $Cl_{0,3}[\mathbb{H}(2)]$ header (`spinorTables.tex` line 275), under standard Lean axioms.

## Main declarations

* $Cl_{1,2}$: `cl12P`, `cl12P₁`, `cl12P₂`, `cl12Sigma`, `cl12Coeff`, `cl12AlgEquiv`,
  `cl12AlgEquiv_gen`, `cl12CornerRingEquiv`, `cl12_corner_basis`, `cl12IdealBasis`,
  `cl12_ideal_span`, `cl12Spinor`, `cl12AlgEquiv_spinor`, `cl12Spinor_normSq`.
* $Cl_{0,3}$: `cl03P`, `cl03P₁`, `cl03P₂`, `cl03Coeff₁`, `cl03Coeff₂`, `cl03AlgEquiv`,
  `cl03_blockDiag_gen`, `cl03_not_mat2_quat`, `cl03CornerRingEquiv`, `cl03_corner_basis`,
  `cl03IdealBasis₁`, `cl03IdealBasis₂`, `cl03_ideal_span₁`, `cl03_ideal_span₂`, `cl03Spinor`,
  `cl03_blockDiag_spinor`, `cl03Spinor_normSq`.

## Source correspondence & errata

* `spinorTables.tex` lines 275–366 (`Table V`).
* `cl03_not_mat2_quat` (`spinorTables.tex` line 275): header prints
  $Cl_{0,3}[\mathbb{H}(2)]$, whereas $\dim_{\mathbb{R}} Cl_{0,3} = 8 \ne 16 =
  \dim_{\mathbb{R}} M_2(\mathbb{H})$ and $Cl_{0,3} \cong \mathbb{H}(1) \times \mathbb{H}(1)$.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff
open scoped Papers.arxiv_2412_14677

/-! ### $Cl_{1,2} [\mathbb{C}(2)]$ (Table V, column 3) -/

/-- Row-monomial column permutation indices for the $M_2(\mathbb{C})$ representation of
$Cl_{1,2}$. -/
def cl12Sigma : Fin 3 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0], ![1, 0]]
theorem cl12Sigma_def : cl12Sigma = ![![0, 1], ![1, 0], ![1, 0]] := by rfl

/-- Row-monomial nonzero complex entries for the $M_2(\mathbb{C})$ representation of $Cl_{1,2}$. -/
noncomputable def cl12Coeff : Fin 3 → Fin 2 → ℂ :=
  ![![1, -1], ![-1, 1], ![-Complex.I, -Complex.I]]
theorem cl12Coeff_def :
    cl12Coeff = ![![1, -1], ![-1, 1], ![-Complex.I, -Complex.I]] := by rfl

private lemma cl12Sigma_inv (i : Fin 3) (r : Fin 2) : cl12Sigma i (cl12Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> decide

private lemma cl12Sigma_comm (i j : Fin 3) (_hij : i ≠ j) (r : Fin 2) :
    cl12Sigma j (cl12Sigma i r) = cl12Sigma i (cl12Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private lemma cl12Coeff_sq (i : Fin 3) (r : Fin 2) :
    cl12Coeff i r * cl12Coeff i (cl12Sigma i r) =
      algebraMap ℝ ℂ (TauCeti.realCliffordWeight 1 2 i) := by
  fin_cases i <;> (try rw [TauCeti.realCliffordWeight_of_lt (by decide), map_one]) <;>
    (try rw [TauCeti.realCliffordWeight_of_le (by decide), map_neg, map_one]) <;>
    fin_cases r <;> simp [cl12Sigma, cl12Coeff, Complex.I_mul_I]

private lemma cl12Coeff_anti (i j : Fin 3) (hij : i ≠ j) (r : Fin 2) :
    cl12Coeff i r * cl12Coeff j (cl12Sigma i r) +
      cl12Coeff j r * cl12Coeff i (cl12Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [cl12Sigma, cl12Coeff])

private lemma cl12Coeff_adj (i : Fin 3) (r : Fin 2) :
    star (cl12Coeff i (cl12Sigma i r)) = TauCeti.realCliffordWeight 1 2 i • cl12Coeff i r := by
  fin_cases i <;> (try rw [TauCeti.realCliffordWeight_of_lt (by decide), one_smul]) <;>
    (try rw [TauCeti.realCliffordWeight_of_le (by decide), neg_one_smul]) <;>
    fin_cases r <;> simp [cl12Sigma, cl12Coeff]

/-- Row 1: mutually annihilating idempotent pair `P₁ = ½(1 + e₁)`, `P₂ = ½(1 - e₁)` in
$Cl_{1,2}$. -/
noncomputable def cl12P (ε : Fin 1 → Bool) : RealCl 1 2 := involutionCube ![realGen 1 2 0] ε
theorem cl12P_def (ε : Fin 1 → Bool) : cl12P ε = involutionCube ![realGen 1 2 0] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{1,2}$. -/
theorem completeOrthogonalIdempotents_cl12P : CompleteOrthogonalIdempotents cl12P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [Matrix.cons_val_fin_one, realGen_mul_self,
    TauCeti.realCliffordWeight_of_lt (by decide : ((0 : Fin 3) : ℕ) < 1), map_one]

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,2}$. -/
noncomputable def cl12P₁ : RealCl 1 2 := cl12P ![true]
/-- Complementary primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{1,2}$. -/
noncomputable def cl12P₂ : RealCl 1 2 := cl12P ![false]
theorem cl12P₁_def : cl12P₁ = cl12P ![true] := by rfl
theorem cl12P₂_def : cl12P₂ = cl12P ![false] := by rfl

theorem cl12P₁_eq : cl12P₁ = involutionFactor (realGen 1 2 0) true := by
  rw [cl12P₁_def, cl12P_def, involutionCube_def]; exact mul_one _
theorem cl12P₂_eq : cl12P₂ = involutionFactor (realGen 1 2 0) false := by
  rw [cl12P₂_def, cl12P_def, involutionCube_def]; exact mul_one _

private noncomputable def cl12Lift : RealCl 1 2 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenLiftReal cl12Sigma cl12Coeff cl12Sigma_inv cl12Coeff_sq cl12Sigma_comm cl12Coeff_anti

private lemma cl12Lift_gen (i : Fin 3) :
    cl12Lift (realGen 1 2 i) = monoMat (cl12Sigma i) (cl12Coeff i) :=
  monoGenLiftReal_gen (p := 1) (q := 2) _ _ _ _ _ _ i
private lemma cl12Lift_adj (i : Fin 3) :
    (cl12Lift (realGen 1 2 i))ᴴ = TauCeti.realCliffordWeight 1 2 i • cl12Lift (realGen 1 2 i) :=
  monoGenLiftReal_adj (p := 1) (q := 2) _ _ _ _ _ _ cl12Coeff_adj i

private lemma cl12Lift_cl12P₁ : cl12Lift cl12P₁ = matE 0 0 := by
  rw [cl12P₁_eq, involutionFactor_true, invOf_two_realCl, ← Algebra.smul_def, map_smul, map_add,
    map_one, cl12Lift_gen]
  ext r c; fin_cases r <;> fin_cases c <;> simp [cl12Sigma, cl12Coeff, matE_apply]; norm_num

private lemma cl12Lift_e12_P₁ :
    cl12Lift (realBlade 1 2 {1, 2} * cl12P₁) =
      Complex.I • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [realBlade_pair (by decide : (1 : Fin 3) < 2), mul_assoc, map_mul, map_mul, cl12Lift_gen,
    cl12Lift_gen, cl12Lift_cl12P₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl12Sigma, cl12Coeff, matE_apply]

private lemma cl12Lift_e1_P₁ : cl12Lift (realGen 1 2 1 * cl12P₁) = matE 1 0 := by
  rw [map_mul, cl12Lift_gen, cl12Lift_cl12P₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl12Sigma, cl12Coeff, matE_apply]

private lemma cl12Lift_e2_P₁ :
    cl12Lift (realGen 1 2 2 * cl12P₁) = (-Complex.I) • (matE 1 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_mul, cl12Lift_gen, cl12Lift_cl12P₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl12Sigma, cl12Coeff, matE_apply]

private lemma cl12_col_smul {x : RealCl 1 2} {i₀ : Fin 2}
    (hx : cl12Lift x = Complex.I • (matE i₀ 0 : Matrix (Fin 2) (Fin 2) ℂ)) :
    cl12Lift x = colMat 0 (Pi.single i₀ Complex.I) := by
  rw [hx, matE_eq_colMat, smul_colMat]; congr 1; ext j; fin_cases i₀ <;> fin_cases j <;> simp

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{1,2} \simeq_{\mathbb{R}} M_2(\mathbb{C})$. -/
noncomputable def cl12AlgEquiv : RealCl 1 2 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenEquivReal (p := 1) (q := 2) (d := 2) (D := ℂ) 0 cl12Sigma cl12Coeff cl12Sigma_inv
    cl12Coeff_sq cl12Sigma_comm cl12Coeff_anti cl12Coeff_adj
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    (colSpan_of_basis_real_complex 0 cl12Lift ![cl12P₁, realGen 1 2 1 * cl12P₁]
      ![realBlade 1 2 {1, 2} * cl12P₁, -(realGen 1 2 2 * cl12P₁)]
      (fun i ↦ by fin_cases i <;>
        [exact cl12Lift_cl12P₁.trans (matE_eq_colMat 0 0);
         exact cl12Lift_e1_P₁.trans (matE_eq_colMat 1 0)])
      (fun i ↦ by fin_cases i <;> dsimp <;>
        [exact cl12_col_smul cl12Lift_e12_P₁;
         exact cl12_col_smul (by rw [map_neg, cl12Lift_e2_P₁, neg_smul, neg_neg])]))

private lemma cl12AlgEquiv_apply_eq (x : RealCl 1 2) : cl12AlgEquiv x = cl12Lift x :=
  monoGenEquivReal_apply (p := 1) (q := 2) (d := 2) (D := ℂ) 0 cl12Sigma cl12Coeff _ _ _ _ _ _ _ x

/-- Row 4 generator matrices for $Cl_{1,2}$:
`e₁ ↦ E₁₁ - E₂₂`, `e₂ ↦ -E₁₂ + E₂₁`, `e₃ ↦ -i E₁₂ - i E₂₁`. -/
theorem cl12AlgEquiv_gen :
    cl12AlgEquiv (realGen 1 2 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) - matE 1 1 ∧
      cl12AlgEquiv (realGen 1 2 1) = -(matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0 ∧
      cl12AlgEquiv (realGen 1 2 2) =
        (-Complex.I) • (matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • matE 1 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [cl12AlgEquiv_apply_eq, cl12Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;> simp [cl12Sigma, cl12Coeff, matE_apply]

@[simp] theorem cl12AlgEquiv_cl12P₁ : cl12AlgEquiv cl12P₁ = matE 0 0 := by
  rw [cl12AlgEquiv_apply_eq, cl12Lift_cl12P₁]

theorem isIdempotentElem_cl12P₁ : IsIdempotentElem cl12P₁ :=
  completeOrthogonalIdempotents_cl12P.idem ![true]

/-- Row 1: `cl12P₁` is a primitive idempotent in $Cl_{1,2}$. -/
theorem isPrimitiveIdempotent_cl12P₁ : TauCeti.IsPrimitiveIdempotent cl12P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl12AlgEquiv cl12AlgEquiv_cl12P₁

/-- Row 2: ring isomorphism $P_1 Cl_{1,2} P_1 \simeq \mathbb{C}$. -/
noncomputable def cl12CornerRingEquiv : isIdempotentElem_cl12P₁.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl12AlgEquiv.toRingEquiv isIdempotentElem_cl12P₁ cl12AlgEquiv_cl12P₁

/-- Row 2: two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1\} = \{P_1,
\mathbf{e}_{23} P_1\}$ mapping to $\{E_{11}, \mathrm{i} E_{11}\}$. -/
theorem cl12_corner_basis :
    cl12P₁ * 1 * cl12P₁ = cl12P₁ ∧
      cl12P₁ * realBlade 1 2 {1, 2} * cl12P₁ = realBlade 1 2 {1, 2} * cl12P₁ ∧
      cl12AlgEquiv (cl12P₁ * 1 * cl12P₁) = matE 0 0 ∧
      cl12AlgEquiv (cl12P₁ * realBlade 1 2 {1, 2} * cl12P₁) =
        Complex.I • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : cl12P₁ * 1 * cl12P₁ = cl12P₁ := by rw [mul_one]; exact isIdempotentElem_cl12P₁.eq
  have h2 : cl12P₁ * realBlade 1 2 {1, 2} * cl12P₁ = realBlade 1 2 {1, 2} * cl12P₁ := by
    apply cl12AlgEquiv.injective
    rw [mul_assoc, map_mul, cl12AlgEquiv_apply_eq, cl12AlgEquiv_apply_eq, cl12Lift_cl12P₁,
      cl12Lift_e12_P₁]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  exact ⟨h1, h2, by rw [h1, cl12AlgEquiv_cl12P₁],
    by rw [h2, cl12AlgEquiv_apply_eq, cl12Lift_e12_P₁]⟩

/-- Row 3: 4-element real basis `![P₁, e₂₃ P₁, e₂ P₁, e₃ P₁]` of the 4-dimensional minimal left
ideal $Cl_{1,2} P_1$, generated over the corner $\mathbb{C} \cong \{P_1, \mathbf{e}_{23} P_1\}$
by $\{P_1, \mathbf{e}_2 P_1\}$. -/
noncomputable def cl12IdealBasis : Fin 4 → RealCl 1 2 :=
  ![cl12P₁, realBlade 1 2 {1, 2} * cl12P₁, realGen 1 2 1 * cl12P₁, realGen 1 2 2 * cl12P₁]
theorem cl12IdealBasis_def : cl12IdealBasis =
    ![cl12P₁, realBlade 1 2 {1, 2} * cl12P₁, realGen 1 2 1 * cl12P₁, realGen 1 2 2 * cl12P₁] :=
  by rfl

private lemma scalarTrace_cl12P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 2) cl12P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl12P₁_eq, ← realBlade_singleton,
    scalarTrace_involutionFactor_real (by decide) true, pow_one]

theorem cl12_ideal_span :
    LinearIndependent ℝ cl12IdealBasis ∧
      Submodule.span ℝ (Set.range cl12IdealBasis) =
        (Ideal.span {cl12P₁} : Ideal (RealCl 1 2)).restrictScalars ℝ ∧
      (realGen 1 2 1 * cl12P₁) * (-(cl12P₁ * realBlade 1 2 {1, 2} * cl12P₁)) =
        realGen 1 2 2 * cl12P₁ := by
  have hli : LinearIndependent ℝ cl12IdealBasis := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hmat := congrArg cl12AlgEquiv hg
    rw [map_sum, map_zero, Fin.sum_univ_four] at hmat
    simp only [map_smul, cl12IdealBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, cl12AlgEquiv_apply_eq, cl12Lift_cl12P₁, cl12Lift_e12_P₁,
      cl12Lift_e1_P₁, cl12Lift_e2_P₁] at hmat
    have h00 := congrFun (congrFun hmat 0) 0; have h10 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, matE_apply, Matrix.zero_apply,
      Complex.real_smul] at h00 h10
    intro i; fin_cases i <;>
      [simpa using congrArg Complex.re h00; simpa using congrArg Complex.im h00;
       simpa using congrArg Complex.re h10; simpa using congrArg Complex.im h10]
  have hdim : Module.finrank ℝ (Ideal.span {cl12P₁} : Ideal (RealCl 1 2)) = 4 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 1) (q := 2) (k := 1) (by omega)
      isIdempotentElem_cl12P₁ scalarTrace_cl12P₁
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl12P₁ cl12IdealBasis (fun i ↦ by fin_cases i <;>
    first | exact Ideal.subset_span rfl | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    hli hdim, ?_⟩
  apply cl12AlgEquiv.injective
  rw [cl12_corner_basis.2.1, mul_neg, map_neg, map_mul, cl12AlgEquiv_apply_eq,
    cl12AlgEquiv_apply_eq, cl12AlgEquiv_apply_eq, cl12Lift_e1_P₁, cl12Lift_e12_P₁, cl12Lift_e2_P₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]

/-- Row 5: general spinor $\Psi = (s_1 + s_2 \mathbf{e}_{23} + s_3 \mathbf{e}_2 +
s_4 \mathbf{e}_3) P_1$ in $Cl_{1,2}$. -/
noncomputable def cl12Spinor (s : Fin 4 → ℝ) : RealCl 1 2 :=
  (s 0 • 1 + s 1 • realBlade 1 2 {1, 2} + s 2 • realGen 1 2 1 + s 3 • realGen 1 2 2) * cl12P₁
theorem cl12Spinor_def (s : Fin 4 → ℝ) : cl12Spinor s =
    (s 0 • 1 + s 1 • realBlade 1 2 {1, 2} + s 2 • realGen 1 2 1 + s 3 • realGen 1 2 2) *
      cl12P₁ := by rfl

/-- Row 6: matrix representation
$\hat{\Psi} = (s_1 + \mathrm{i} s_2) E_{11} + (s_3 - \mathrm{i} s_4) E_{21}$ in $Cl_{1,2}$. -/
theorem cl12AlgEquiv_spinor (s : Fin 4 → ℝ) :
    cl12AlgEquiv (cl12Spinor s) =
      ((s 0 : ℂ) + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((s 2 : ℂ) - Complex.I * s 3) • matE 1 0 := by
  rw [cl12Spinor_def]
  simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, cl12AlgEquiv_apply_eq,
    cl12Lift_cl12P₁, cl12Lift_e12_P₁, cl12Lift_e1_P₁, cl12Lift_e2_P₁]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [matE_apply, Complex.real_smul, mul_comm, sub_eq_add_neg]

/-- Row 7: squared Hermitian spinor norm
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{2}(s_1^2 + s_2^2 + s_3^2 + s_4^2)$ in $Cl_{1,2}$. -/
theorem cl12Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 1 2 (cl12Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 2)
          (realGen 1 2 0 * CliffordAlgebra.reverse (cl12Spinor s) *
            realGen 1 2 0 * cl12Spinor s) ∧
      realSpinorNormSq 1 2 (cl12Spinor s) =
        (2⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 1) (q := 2) odd_one (cl12Spinor s)
    rw [posIndexFinset_one, realBlade_singleton, pow_zero, one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · let v : Fin 2 → ℂ := ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) - Complex.I * s 3]
    have hΨ : cl12AlgEquiv (cl12Spinor s) = colMat 0 v := by
      rw [cl12AlgEquiv_spinor]; ext r c; fin_cases r <;> fin_cases c <;> simp [v, matE_apply]
    have hv : ∑ r : Fin 2, star (v r) * v r =
        algebraMap ℝ ℂ (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
      rw [Fin.sum_univ_two]; apply Complex.ext <;> simp [v, pow_two] <;> ring
    simpa using (realSpinorNormSq_eq_two_inv_pow_mul_trace cl12AlgEquiv.toAlgHom
      cl12AlgEquiv.injective (fun i ↦ by
        change (cl12AlgEquiv (realGen 1 2 i))ᴴ =
          TauCeti.realCliffordWeight 1 2 i • cl12AlgEquiv (realGen 1 2 i)
        rw [cl12AlgEquiv_apply_eq]; exact cl12Lift_adj i)
      cl12AlgEquiv_cl12P₁ scalarTrace_cl12P₁ hΨ hv).1

/-! ### $Cl_{0,3} [{}^2\mathbb{H}(1)]$ (Table V, column 4 + Header Erratum) -/

/-- Row 1: mutually annihilating idempotent pair `P₁ = ½(1 + e₁₂₃)`, `P₂ = ½(1 - e₁₂₃)` in
$Cl_{0,3}$. -/
noncomputable def cl03P (ε : Fin 1 → Bool) : RealCl 0 3 :=
  involutionCube ![realBlade 0 3 {0, 1, 2}] ε
theorem cl03P_def (ε : Fin 1 → Bool) :
    cl03P ε = involutionCube ![realBlade 0 3 {0, 1, 2}] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{0,3}$. -/
theorem completeOrthogonalIdempotents_cl03P : CompleteOrthogonalIdempotents cl03P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [Matrix.cons_val_fin_one, realBlade_mul_realBlade, symmDiff_self, Finset.bot_eq_empty,
    realBlade_empty, bladeMulSign_def, Finset.inter_self,
    show (∑ x ∈ ({0, 1, 2} : Finset (Fin 3)),
      (({0, 1, 2} : Finset (Fin 3)).filter (· < x)).card) = 3 by decide,
    show (∏ x ∈ ({0, 1, 2} : Finset (Fin 3)), TauCeti.realCliffordWeight 0 3 x) = -1 by
      simp [TauCeti.realCliffordWeight_of_le]; norm_num]
  norm_num

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_{123})$ in $Cl_{0,3}$. -/
noncomputable def cl03P₁ : RealCl 0 3 := cl03P ![true]
/-- Complementary primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_{123})$ in $Cl_{0,3}$. -/
noncomputable def cl03P₂ : RealCl 0 3 := cl03P ![false]
theorem cl03P₁_def : cl03P₁ = cl03P ![true] := by rfl
theorem cl03P₂_def : cl03P₂ = cl03P ![false] := by rfl

theorem cl03P₁_eq : cl03P₁ = involutionFactor (realBlade 0 3 {0, 1, 2}) true := by
  rw [cl03P₁_def, cl03P_def, involutionCube_def]; exact mul_one _
theorem cl03P₂_eq : cl03P₂ = involutionFactor (realBlade 0 3 {0, 1, 2}) false := by
  rw [cl03P₂_def, cl03P_def, involutionCube_def]; exact mul_one _

/-- Grade inversion exchanges $P_1$ and $P_2$ in $Cl_{0,3}$: $\widehat{P_1} = P_2$. -/
@[simp] theorem involute_cl03P₁ : CliffordAlgebra.involute cl03P₁ = cl03P₂ := by
  rw [cl03P₁_eq, cl03P₂_eq, involutionFactor_true, involutionFactor_false, map_mul,
    invOf_two_realCl, AlgHom.commutes, map_add, map_one, involute_realBlade,
    show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
  norm_num [sub_eq_add_neg]

theorem isIdempotentElem_cl03P₁ : IsIdempotentElem cl03P₁ :=
  completeOrthogonalIdempotents_cl03P.idem ![true]
theorem isIdempotentElem_cl03P₂ : IsIdempotentElem cl03P₂ :=
  completeOrthogonalIdempotents_cl03P.idem ![false]

private def cl03Q : Fin 3 → ℍ[ℝ] := ![quatQ1, quatQ2, quatQ3]

/-- Row-monomial quaternion entries for the first $\mathbb{H}(1)$ factor of $Cl_{0,3}$. -/
def cl03Coeff₁ : Fin 3 → Fin 1 → ℍ[ℝ] := ![![-quatQ1], ![-quatQ2], ![-quatQ3]]
theorem cl03Coeff₁_def : cl03Coeff₁ = ![![-quatQ1], ![-quatQ2], ![-quatQ3]] := by rfl
/-- Row-monomial quaternion entries for the second $\mathbb{H}(1)$ factor of $Cl_{0,3}$. -/
def cl03Coeff₂ : Fin 3 → Fin 1 → ℍ[ℝ] := ![![quatQ1], ![quatQ2], ![quatQ3]]
theorem cl03Coeff₂_def : cl03Coeff₂ = ![![quatQ1], ![quatQ2], ![quatQ3]] := by rfl

private noncomputable def cl03LiftOf (s : ℝ) (hs : s * s = 1) :
    RealCl 0 3 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  realClLiftAlgHom (fun i ↦ Matrix.of fun _ _ ↦ s • cl03Q i)
    (fun i ↦ by
      rw [TauCeti.realCliffordWeight_of_le (Nat.zero_le i), map_neg, map_one]
      apply Matrix.ext; intro r c; fin_cases r; fin_cases c
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, smul_mul_smul_comm, hs,
        one_smul, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte]
      fin_cases i <;> simp [cl03Q])
    (fun i j hij ↦ by
      apply Matrix.ext; intro r c; fin_cases r; fin_cases c
      have h0 : cl03Q i * cl03Q j + cl03Q j * cl03Q i = 0 := by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | ext <;> simp [cl03Q, quatQ1_def, quatQ2_def, quatQ3_def]
      simp [Matrix.mul_apply, ← smul_add, h0])

private noncomputable def cl03Lift₁ : RealCl 0 3 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  cl03LiftOf (-1) (by norm_num)
private noncomputable def cl03Lift₂ : RealCl 0 3 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  cl03LiftOf 1 (by norm_num)

private lemma cl03LiftOf_gen {s : ℝ} (hs : s * s = 1) (i : Fin 3) :
    cl03LiftOf s hs (realGen 0 3 i) = colMat 0 (fun _ ↦ s • cl03Q i) := by
  rw [cl03LiftOf, realClLiftAlgHom_gen (p := 0) (q := 3)]
  apply Matrix.ext; intro r c; fin_cases r; fin_cases c; simp

private lemma cl03LiftOf_adj {s : ℝ} (hs : s * s = 1) (i : Fin 3) :
    (cl03LiftOf s hs (realGen 0 3 i))ᴴ =
      TauCeti.realCliffordWeight 0 3 i • cl03LiftOf s hs (realGen 0 3 i) := by
  rw [cl03LiftOf_gen, TauCeti.realCliffordWeight_of_le (Nat.zero_le i), neg_one_smul]
  apply Matrix.ext; intro r c; fin_cases r; fin_cases c
  have hq : star (cl03Q i) = -cl03Q i := by fin_cases i <;> simp [cl03Q]
  simp [colMat_apply, hq, smul_neg]

private lemma cl03LiftOf_P {s : ℝ} (hs : s * s = 1) (b : Bool) :
    cl03LiftOf s hs (involutionFactor (realBlade 0 3 {0, 1, 2}) b) =
      (if b then (2⁻¹ * (1 - s)) else (2⁻¹ * (1 + s))) •
        (matE 0 0 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := by
  have he123 : cl03LiftOf s hs (realBlade 0 3 {0, 1, 2}) =
      (-s) • (matE 0 0 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := by
    rw [realBlade_triple (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2),
      map_mul, map_mul, cl03LiftOf_gen, cl03LiftOf_gen, cl03LiftOf_gen]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.isValue, Fin.zero_eta, colMat_apply,
      ↓reduceIte, cl03Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.smul_apply, matE_apply, and_self]
    apply QuaternionAlgebra.ext <;>
      simp [quatQ1_def, quatQ2_def, quatQ3_def, hs]
  cases b <;> [rw [involutionFactor_false, sub_eq_add_neg]; rw [involutionFactor_true]] <;>
  · rw [invOf_two_realCl, ← Algebra.smul_def, map_smul, map_add, map_one]
    try rw [map_neg]
    rw [he123]; apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [matE_apply]; ring

private lemma cl03Lift_cl03P₁ : cl03Lift₁ cl03P₁ = matE 0 0 ∧ cl03Lift₂ cl03P₁ = 0 := by
  rw [cl03P₁_eq, cl03Lift₁, cl03Lift₂, cl03LiftOf_P, cl03LiftOf_P]; norm_num
private lemma cl03Lift_cl03P₂ : cl03Lift₁ cl03P₂ = 0 ∧ cl03Lift₂ cl03P₂ = matE 0 0 := by
  rw [cl03P₂_eq, cl03Lift₁, cl03Lift₂, cl03LiftOf_P, cl03LiftOf_P]; norm_num

private lemma cl03LiftOf_gen_mul {s : ℝ} {hs : s * s = 1} {P : RealCl 0 3}
    (hP : cl03LiftOf s hs P = matE 0 0) (i : Fin 3) :
    cl03LiftOf s hs (realGen 0 3 i * P) = colMat 0 (Pi.single 0 (s • cl03Q i)) := by
  rw [map_mul, hP, cl03LiftOf_gen]
  apply Matrix.ext; intro r c; fin_cases r; fin_cases c; simp [Matrix.mul_apply, matE_apply]

private lemma cl03Lift₁_gen_P₁ (i : Fin 3) :
    cl03Lift₁ (realGen 0 3 i * cl03P₁) = colMat 0 (Pi.single 0 ((-1 : ℝ) • cl03Q i)) ∧
      cl03Lift₂ (realGen 0 3 i * cl03P₁) = 0 :=
  ⟨cl03LiftOf_gen_mul cl03Lift_cl03P₁.1 i, by rw [map_mul, cl03Lift_cl03P₁.2, mul_zero]⟩
private lemma cl03Lift₂_gen_P₂ (i : Fin 3) :
    cl03Lift₁ (realGen 0 3 i * cl03P₂) = 0 ∧
      cl03Lift₂ (realGen 0 3 i * cl03P₂) = colMat 0 (Pi.single 0 ((1 : ℝ) • cl03Q i)) :=
  ⟨by rw [map_mul, cl03Lift_cl03P₂.1, mul_zero], cl03LiftOf_gen_mul cl03Lift_cl03P₂.2 i⟩

private lemma cl03_col_neg_P₁ (k : Fin 3) {q : ℍ[ℝ]} (hq : cl03Q k = q) (i : Fin 1) :
    cl03Lift₁ (![-(realGen 0 3 k * cl03P₁)] i) = colMat 0 (Pi.single i q) ∧
      cl03Lift₂ (![-(realGen 0 3 k * cl03P₁)] i) = 0 := by
  fin_cases i
  simp [(cl03Lift₁_gen_P₁ k).1, (cl03Lift₁_gen_P₁ k).2, colMat_neg, ← Pi.single_neg, hq]
private lemma cl03_col_P₂ (k : Fin 3) {q : ℍ[ℝ]} (hq : cl03Q k = q) (i : Fin 1) :
    cl03Lift₁ (![realGen 0 3 k * cl03P₂] i) = 0 ∧
      cl03Lift₂ (![realGen 0 3 k * cl03P₂] i) = colMat 0 (Pi.single i q) := by
  fin_cases i; simp [(cl03Lift₂_gen_P₂ k).1, (cl03Lift₂_gen_P₂ k).2, hq]

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{0,3} \simeq_{\mathbb{R}} \mathbb{H}(1) \times \mathbb{H}(1)$. -/
noncomputable def cl03AlgEquiv :
    RealCl 0 3 ≃ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] × Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  realClProdAlgEquivOfColSpan (p := 0) (q := 3) (d := 1) (D := ℍ[ℝ]) 0 cl03Lift₁ cl03Lift₂
    (by rw [finrank_quaternion_real]; norm_num) (cl03LiftOf_adj _) (cl03LiftOf_adj _)
    (colSpan_prod_of_basis_quat 0 cl03Lift₁ cl03Lift₂
      ![cl03P₁] ![-(realGen 0 3 0 * cl03P₁)] ![-(realGen 0 3 1 * cl03P₁)]
      ![-(realGen 0 3 2 * cl03P₁)]
      ![cl03P₂] ![realGen 0 3 0 * cl03P₂] ![realGen 0 3 1 * cl03P₂] ![realGen 0 3 2 * cl03P₂]
      (fun i ↦ by fin_cases i; exact ⟨cl03Lift_cl03P₁.1.trans (matE_eq_colMat 0 0),
        cl03Lift_cl03P₁.2⟩)
      (cl03_col_neg_P₁ 0 rfl) (cl03_col_neg_P₁ 1 rfl) (cl03_col_neg_P₁ 2 rfl)
      (fun i ↦ by fin_cases i; exact ⟨cl03Lift_cl03P₂.1,
        cl03Lift_cl03P₂.2.trans (matE_eq_colMat 0 0)⟩)
      (cl03_col_P₂ 0 rfl) (cl03_col_P₂ 1 rfl) (cl03_col_P₂ 2 rfl))

private lemma cl03AlgEquiv_apply_eq (x : RealCl 0 3) :
    cl03AlgEquiv x = (cl03Lift₁ x, cl03Lift₂ x) :=
  realClProdAlgEquivOfColSpan_apply (p := 0) (q := 3) (d := 1) (D := ℍ[ℝ]) 0 cl03Lift₁ cl03Lift₂
    _ _ _ _ x

@[simp] theorem cl03AlgEquiv_cl03P₁ : cl03AlgEquiv cl03P₁ = (matE 0 0, 0) := by
  rw [cl03AlgEquiv_apply_eq, cl03Lift_cl03P₁.1, cl03Lift_cl03P₁.2]
@[simp] theorem cl03AlgEquiv_cl03P₂ : cl03AlgEquiv cl03P₂ = (0, matE 0 0) := by
  rw [cl03AlgEquiv_apply_eq, cl03Lift_cl03P₂.1, cl03Lift_cl03P₂.2]

/-- Row 1: `cl03P₁` and `cl03P₂` are primitive idempotents in $Cl_{0,3}$. -/
theorem isPrimitiveIdempotent_cl03P₁ : TauCeti.IsPrimitiveIdempotent cl03P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl03AlgEquiv cl03AlgEquiv_cl03P₁
theorem isPrimitiveIdempotent_cl03P₂ : TauCeti.IsPrimitiveIdempotent cl03P₂ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl03AlgEquiv cl03AlgEquiv_cl03P₂

/-- Row 4: $2 \times 2$ block-diagonal quaternion generator matrices for $Cl_{0,3}$:
`eᵢ ↦ -qᵢ E₁₁ + qᵢ E₂₂`. -/
theorem cl03_blockDiag_gen :
    blockDiagAlgHom ℝ 1 (cl03AlgEquiv (realGen 0 3 0)) =
        (-quatQ1) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) + quatQ1 • matE 1 1 ∧
      blockDiagAlgHom ℝ 1 (cl03AlgEquiv (realGen 0 3 1)) =
        (-quatQ2) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) + quatQ2 • matE 1 1 ∧
      blockDiagAlgHom ℝ 1 (cl03AlgEquiv (realGen 0 3 2)) =
        (-quatQ3) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) + quatQ3 • matE 1 1 := by
  have hgen (i : Fin 3) : blockDiagAlgHom ℝ 1 (cl03AlgEquiv (realGen 0 3 i)) =
      cl03Coeff₁ i 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) + cl03Coeff₂ i 0 • matE 1 1 := by
    rw [cl03AlgEquiv_apply_eq, cl03Lift₁, cl03Lift₂, cl03LiftOf_gen, cl03LiftOf_gen,
      show (fun _ ↦ (-1 : ℝ) • cl03Q i) = cl03Coeff₁ i from by
        funext j; fin_cases j; fin_cases i <;> simp [cl03Q, cl03Coeff₁],
      show (fun _ ↦ (1 : ℝ) • cl03Q i) = cl03Coeff₂ i from by
        funext j; fin_cases j; fin_cases i <;> simp [cl03Q, cl03Coeff₂],
      blockDiagAlgHom_colMat_one]
  exact ⟨by simpa [cl03Coeff₁, cl03Coeff₂] using hgen 0,
    by simpa [cl03Coeff₁, cl03Coeff₂] using hgen 1,
    by simpa [cl03Coeff₁, cl03Coeff₂] using hgen 2⟩

/-- Header erratum (`spinorTables.tex` line 275): $Cl_{0,3}$ has real dimension $8 \neq 16$, so it
is not isomorphic to $M_2(\mathbb{H})$. -/
theorem cl03_not_mat2_quat : ¬ Nonempty (RealCl 0 3 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rintro ⟨e⟩
  have h := LinearEquiv.finrank_eq e.toLinearEquiv
  rw [TauCeti.finrank_cliffordAlgebra_realCliffordForm, finrank_matrix_over,
    finrank_quaternion_real] at h
  norm_num at h

/-- Row 2: corner ring isomorphism $P_1 Cl_{0,3} P_1 \simeq \mathbb{H}$. -/
noncomputable def cl03CornerRingEquiv : isIdempotentElem_cl03P₁.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapProdMatE 0 cl03AlgEquiv.toRingEquiv isIdempotentElem_cl03P₁
    cl03AlgEquiv_cl03P₁

/-- Row 2: two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_1 P_1, P_1 \mathbf{e}_2 P_1,
P_1 \mathbf{e}_3 P_1\} = \{P_1, \mathbf{e}_1 P_1, \mathbf{e}_2 P_1, \mathbf{e}_3 P_1\}$ mapping to
`{(E₁₁, 0), (-q₁ E₁₁, 0), (-q₂ E₁₁, 0), (-q₃ E₁₁, 0)}`. -/
theorem cl03_corner_basis :
    cl03P₁ * 1 * cl03P₁ = cl03P₁ ∧
      cl03P₁ * realGen 0 3 0 * cl03P₁ = realGen 0 3 0 * cl03P₁ ∧
      cl03P₁ * realGen 0 3 1 * cl03P₁ = realGen 0 3 1 * cl03P₁ ∧
      cl03P₁ * realGen 0 3 2 * cl03P₁ = realGen 0 3 2 * cl03P₁ ∧
      cl03AlgEquiv (cl03P₁ * 1 * cl03P₁) = (matE 0 0, 0) ∧
      cl03AlgEquiv (cl03P₁ * realGen 0 3 0 * cl03P₁) = ((-quatQ1) • matE 0 0, 0) ∧
      cl03AlgEquiv (cl03P₁ * realGen 0 3 1 * cl03P₁) = ((-quatQ2) • matE 0 0, 0) ∧
      cl03AlgEquiv (cl03P₁ * realGen 0 3 2 * cl03P₁) = ((-quatQ3) • matE 0 0, 0) := by
  have h1 : cl03P₁ * 1 * cl03P₁ = cl03P₁ := by rw [mul_one]; exact isIdempotentElem_cl03P₁.eq
  have hgen (i : Fin 3) : cl03P₁ * realGen 0 3 i * cl03P₁ = realGen 0 3 i * cl03P₁ := by
    apply cl03AlgEquiv.injective
    rw [map_mul, map_mul, map_mul, cl03AlgEquiv_cl03P₁, Prod.mk_mul_mk, Prod.mk_mul_mk,
      zero_mul, mul_zero]
    refine Prod.ext ?_ (by simp)
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c; simp [Matrix.mul_apply, matE_apply]
  have himg (i : Fin 3) :
      cl03AlgEquiv (cl03P₁ * realGen 0 3 i * cl03P₁) = (((-1 : ℝ) • cl03Q i) • matE 0 0, 0) := by
    rw [hgen i, cl03AlgEquiv_apply_eq, (cl03Lift₁_gen_P₁ i).1, (cl03Lift₁_gen_P₁ i).2]
    refine Prod.ext ?_ rfl
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c; simp [colMat_apply, matE_apply]
  exact ⟨h1, hgen 0, hgen 1, hgen 2, by rw [h1, cl03AlgEquiv_cl03P₁],
    by simpa [cl03Q] using himg 0, by simpa [cl03Q] using himg 1, by simpa [cl03Q] using himg 2⟩

/-- Row 3: 4-element real basis `![P₁, e₁ P₁, e₂ P₁, e₃ P₁]` of $Cl_{0,3} P_1$. -/
noncomputable def cl03IdealBasis₁ : Fin 4 → RealCl 0 3 :=
  ![cl03P₁, realGen 0 3 0 * cl03P₁, realGen 0 3 1 * cl03P₁, realGen 0 3 2 * cl03P₁]
theorem cl03IdealBasis₁_def : cl03IdealBasis₁ =
    ![cl03P₁, realGen 0 3 0 * cl03P₁, realGen 0 3 1 * cl03P₁, realGen 0 3 2 * cl03P₁] := by rfl

/-- Row 3: 4-element real basis `![P₂, e₁ P₂, e₂ P₂, e₃ P₂]` of $Cl_{0,3} P_2$. -/
noncomputable def cl03IdealBasis₂ : Fin 4 → RealCl 0 3 :=
  ![cl03P₂, realGen 0 3 0 * cl03P₂, realGen 0 3 1 * cl03P₂, realGen 0 3 2 * cl03P₂]
theorem cl03IdealBasis₂_def : cl03IdealBasis₂ =
    ![cl03P₂, realGen 0 3 0 * cl03P₂, realGen 0 3 1 * cl03P₂, realGen 0 3 2 * cl03P₂] := by rfl

private lemma scalarTrace_cl03P (b : Bool) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 3)
      (involutionFactor (realBlade 0 3 {0, 1, 2}) b) = (2 : ℝ)⁻¹ ^ 1 := by
  rw [scalarTrace_involutionFactor_real (by decide) b, pow_one]

private lemma cl03_ideal_span_aux (P : RealCl 0 3) (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 3) P = (2 : ℝ)⁻¹ ^ 1)
    (φ : RealCl 0 3 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ]) (s : ℝ) (hs : s ≠ 0)
    (hφP : φ P = matE 0 0)
    (hφg : ∀ i : Fin 3, φ (realGen 0 3 i * P) = colMat 0 (Pi.single 0 (s • cl03Q i))) :
    let B : Fin 4 → RealCl 0 3 := ![P, realGen 0 3 0 * P, realGen 0 3 1 * P, realGen 0 3 2 * P]
    LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) = (Ideal.span {P} : Ideal (RealCl 0 3)).restrictScalars ℝ := by
  intro B
  have hli : LinearIndependent ℝ B := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hmat := congrArg (fun x ↦ φ x 0 0) hg
    rw [map_sum, map_zero, Fin.sum_univ_four] at hmat
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_smul,
      hφP, hφg, Matrix.add_apply, Matrix.smul_apply, matE_apply, colMat_apply, and_self,
      ↓reduceIte, Pi.single_eq_same, Matrix.zero_apply] at hmat
    have hq : (⟨g 0, s * g 1, s * g 2, s * g 3⟩ : ℍ[ℝ]) = 0 := by
      rw [← hmat]; ext <;> simp [cl03Q, quatQ1_def, quatQ2_def, quatQ3_def] <;> ring
    intro i; fin_cases i <;> first
      | exact congrArg QuaternionAlgebra.re hq
      | exact (mul_eq_zero.mp (congrArg QuaternionAlgebra.imI hq)).resolve_left hs
      | exact (mul_eq_zero.mp (congrArg QuaternionAlgebra.imJ hq)).resolve_left hs
      | exact (mul_eq_zero.mp (congrArg QuaternionAlgebra.imK hq)).resolve_left hs
  have hdim : Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl 0 3)) = 4 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 0) (q := 3) (k := 1) (by omega) hP htr
  exact ⟨hli, ideal_span_eq_of_linearIndependent P B (fun i ↦ by dsimp [B]; fin_cases i <;> first
    | exact Ideal.subset_span rfl | exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) hli hdim⟩

private lemma cl03_ideal_span_e3 (P : RealCl 0 3) :
    (Ideal.span {realGen 0 3 2 * P} : Ideal (RealCl 0 3)) = Ideal.span {P} := by
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_singleton_le_iff_mem]
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · have hinv : (-realGen 0 3 2) * (realGen 0 3 2 * P) = P := by
      rw [neg_mul, ← mul_assoc, realGen_mul_self,
        TauCeti.realCliffordWeight_of_le (by decide : 0 ≤ (2 : ℕ)), map_neg, map_one,
        neg_one_mul, neg_neg]
    simpa [hinv] using Ideal.mul_mem_left (Ideal.span {realGen 0 3 2 * P}) (-realGen 0 3 2)
      (Ideal.subset_span rfl)

theorem cl03_ideal_span₁ :
    LinearIndependent ℝ cl03IdealBasis₁ ∧
      Submodule.span ℝ (Set.range cl03IdealBasis₁) =
        (Ideal.span {cl03P₁} : Ideal (RealCl 0 3)).restrictScalars ℝ ∧
      (Ideal.span {realGen 0 3 2 * cl03P₁} : Ideal (RealCl 0 3)) = Ideal.span {cl03P₁} :=
  have haux := cl03_ideal_span_aux cl03P₁ isIdempotentElem_cl03P₁
    (by rw [cl03P₁_eq]; exact scalarTrace_cl03P true) cl03Lift₁ (-1) (by norm_num)
    cl03Lift_cl03P₁.1 (fun i ↦ (cl03Lift₁_gen_P₁ i).1)
  ⟨haux.1, haux.2, cl03_ideal_span_e3 cl03P₁⟩

theorem cl03_ideal_span₂ :
    LinearIndependent ℝ cl03IdealBasis₂ ∧
      Submodule.span ℝ (Set.range cl03IdealBasis₂) =
        (Ideal.span {cl03P₂} : Ideal (RealCl 0 3)).restrictScalars ℝ ∧
      (Ideal.span {CliffordAlgebra.involute (realGen 0 3 2 * cl03P₁)} : Ideal (RealCl 0 3)) =
        Ideal.span {cl03P₂} := by
  have haux := cl03_ideal_span_aux cl03P₂ isIdempotentElem_cl03P₂
    (by rw [cl03P₂_eq]; exact scalarTrace_cl03P false) cl03Lift₂ 1 one_ne_zero
    cl03Lift_cl03P₂.2 (fun i ↦ (cl03Lift₂_gen_P₂ i).2)
  refine ⟨haux.1, haux.2, ?_⟩
  rw [map_mul, involute_cl03P₁, realGen_def, CliffordAlgebra.involute_ι, neg_mul,
    Ideal.span_singleton_neg, ← realGen_def]
  exact cl03_ideal_span_e3 cl03P₂

/-- Row 5: general spinor
$\Psi = (-s_1 - s_2 \mathbf{e}_1 + s_3 \mathbf{e}_2 + s_4 \mathbf{e}_3) P_1 +
(s_5 - s_6 \mathbf{e}_1 + s_7 \mathbf{e}_2 - s_8 \mathbf{e}_3) \widehat{P_1}$ in $Cl_{0,3}$. -/
noncomputable def cl03Spinor (s : Fin 8 → ℝ) : RealCl 0 3 :=
  ((-s 0) • 1 - s 1 • realGen 0 3 0 + s 2 • realGen 0 3 1 + s 3 • realGen 0 3 2) * cl03P₁ +
    (s 4 • 1 - s 5 • realGen 0 3 0 + s 6 • realGen 0 3 1 - s 7 • realGen 0 3 2) * cl03P₂
theorem cl03Spinor_def (s : Fin 8 → ℝ) : cl03Spinor s =
    ((-s 0) • 1 - s 1 • realGen 0 3 0 + s 2 • realGen 0 3 1 + s 3 • realGen 0 3 2) * cl03P₁ +
      (s 4 • 1 - s 5 • realGen 0 3 0 + s 6 • realGen 0 3 1 - s 7 • realGen 0 3 2) * cl03P₂ :=
  by rfl

private lemma cl03AlgEquiv_spinor_pair (s : Fin 8 → ℝ) :
    let q₁ : ℍ[ℝ] := (-s 0) • 1 + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3
    let q₂ : ℍ[ℝ] := s 4 • 1 - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3
    cl03AlgEquiv (cl03Spinor s) = (colMat 0 (fun _ ↦ q₁), colMat 0 (fun _ ↦ q₂)) := by
  intro q₁ q₂; rw [cl03AlgEquiv_apply_eq, cl03Spinor_def]
  refine Prod.ext ?_ ?_ <;>
  · simp only [sub_eq_add_neg, add_mul, neg_mul, smul_mul_assoc, one_mul, map_add, map_neg,
      map_smul, cl03Lift_cl03P₁.1, cl03Lift_cl03P₂.1, cl03Lift_cl03P₁.2, cl03Lift_cl03P₂.2,
      (cl03Lift₁_gen_P₁ _).1, (cl03Lift₁_gen_P₁ _).2, (cl03Lift₂_gen_P₂ _).1,
      (cl03Lift₂_gen_P₂ _).2, smul_zero, neg_zero, add_zero, zero_add]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;>
      simp [q₁, q₂, cl03Q, colMat_apply, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Row 6: $2 \times 2$ block-diagonal quaternion matrix representation
$\hat{\Psi} = (-s_1 + s_2 q_1 - s_3 q_2 - s_4 q_3) E_{11} +
(s_5 - s_6 q_1 + s_7 q_2 - s_8 q_3) E_{22}$ in $Cl_{0,3}$. -/
theorem cl03_blockDiag_spinor (s : Fin 8 → ℝ) :
    blockDiagAlgHom ℝ 1 (cl03AlgEquiv (cl03Spinor s)) =
      ((-s 0) • (1 : ℍ[ℝ]) + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3) •
          (matE 0 0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) +
        (s 4 • (1 : ℍ[ℝ]) - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) • matE 1 1 := by
  rw [cl03AlgEquiv_spinor_pair, blockDiagAlgHom_colMat_one]

/-- Row 7: squared Hermitian spinor norm
$\langle \cliffordconjugate{\Psi} \Psi \rangle_0 = \frac{1}{2}\sum_{i=1}^8 s_i^2$ in $Cl_{0,3}$.
-/
theorem cl03Spinor_normSq (s : Fin 8 → ℝ) :
    realSpinorNormSq 0 3 (cl03Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 3)
          (star (cl03Spinor s) * cl03Spinor s) ∧
      realSpinorNormSq 0 3 (cl03Spinor s) = (2⁻¹ : ℝ) * ∑ i : Fin 8, s i ^ 2 := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_star (p := 0) (q := 3) ⟨0, rfl⟩ (cl03Spinor s)
    rw [posIndexFinset_zero, realBlade_empty, one_mul, mul_one, pow_zero, one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hq (a b c d : ℝ) : ∑ _r : Fin 1,
        star (a • (1 : ℍ[ℝ]) + b • quatQ1 + c • quatQ2 + d • quatQ3) *
          (a • 1 + b • quatQ1 + c • quatQ2 + d • quatQ3) =
        algebraMap ℝ ℍ[ℝ] (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      rw [Fin.sum_univ_one, star_mul_self_quat]; congr 1
      simp [quatQ1_def, quatQ2_def, quatQ3_def]
    have hv₁ : ∑ _r : Fin 1, star ((-s 0) • (1 : ℍ[ℝ]) + s 1 • quatQ1 - s 2 • quatQ2 -
        s 3 • quatQ3) * ((-s 0) • 1 + s 1 • quatQ1 - s 2 • quatQ2 - s 3 • quatQ3) =
        algebraMap ℝ ℍ[ℝ] (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
      simpa [sub_eq_add_neg, neg_sq] using hq (-s 0) (s 1) (-s 2) (-s 3)
    have hv₂ : ∑ _r : Fin 1, star (s 4 • (1 : ℍ[ℝ]) - s 5 • quatQ1 + s 6 • quatQ2 -
        s 7 • quatQ3) * (s 4 • 1 - s 5 • quatQ1 + s 6 • quatQ2 - s 7 • quatQ3) =
        algebraMap ℝ ℍ[ℝ] (s 4 ^ 2 + s 5 ^ 2 + s 6 ^ 2 + s 7 ^ 2) := by
      simpa [sub_eq_add_neg, neg_sq] using hq (s 4) (-s 5) (s 6) (-s 7)
    have hsp := cl03AlgEquiv_spinor_pair s
    rw [cl03AlgEquiv_apply_eq] at hsp
    have hnorm := realSpinorNormSq_semisimple_of_colMat cl03Lift₁ cl03Lift₂
      (fun x y h ↦ cl03AlgEquiv.injective (by simpa [cl03AlgEquiv_apply_eq] using h))
      (cl03LiftOf_adj _) (cl03LiftOf_adj _) cl03Lift_cl03P₁ cl03Lift_cl03P₂
      (by rw [cl03P₁_eq]; exact scalarTrace_cl03P true)
      (by rw [cl03P₂_eq]; exact scalarTrace_cl03P false) (Prod.ext_iff.mp hsp) hv₁ hv₂
    rw [hnorm, Fin.sum_univ_eight]; ring

end Papers.arxiv_2412_14677
