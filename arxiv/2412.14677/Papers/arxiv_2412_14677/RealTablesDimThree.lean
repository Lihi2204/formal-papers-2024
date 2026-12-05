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
# Real Spinor Data Table for Vector Space Dimension $n = 3$, Part A ($Cl_{3,0}, Cl_{2,1}$)

This module formalizes every row (Items 1–7) of the first two columns of Table V
(`spinorTables.tex`, lines 185–274) in A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering
$Cl_{3,0} \cong M_2(\mathbb{C})$ and $Cl_{2,1} \cong M_2(\mathbb{R}) \times M_2(\mathbb{R})$,
together with an explicit counterexample for the Row 6 column-vs-row transpose typo in $Cl_{2,1}$
($Cl_{1,2}$ and $Cl_{0,3}$ live in `RealTablesDimThreeB.lean`), all under standard Lean axioms.

## Main declarations

* $Cl_{3,0}$: `cl30P`, `cl30P₁`, `cl30AlgEquiv`, `cl30CornerRingEquiv`, `cl30IdealBasis`,
  `cl30_ideal_span`, `cl30Spinor`, `cl30AlgEquiv_spinor`, `cl30Spinor_normSq`.
* $Cl_{2,1}$: `cl21P`, `cl21P₁`, `cl21P₃`, `cl21AlgEquiv`, `cl21_blockDiag_gen`,
  `cl21CornerRingEquiv`, `cl21_ideal_span₁`, `cl21_ideal_span₃`, `cl21Spinor`,
  `cl21_blockDiag_spinor`, `cl21_row6_erratum_counterexample`, `cl21Spinor_normSq`.

## Source correspondence

* `spinorTables.tex` lines 185–274 (`Table V`).

## Formalization Notes

* `cl21_row6_erratum_counterexample` (`spinorTables.tex` line 259, $Cl_{2,1}$ Row 6): the
  compiled table prints $s_1 E_{11} + s_2 E_{12} + s_3 E_{33} + s_4 E_{34}$ (row-vector
  placement) rather than the column spinor $s_1 E_{11} + s_2 E_{21} + s_3 E_{33} + s_4 E_{43}$
  produced by the Row 5 left-ideal expansion.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff

/-! ### $Cl_{3,0} [\mathbb{C}(2)]$ (Table V, column 1, top) -/

private def cl30Sigma : Fin 3 → Fin 2 → Fin 2 :=
  ![![0, 1], ![1, 0], ![1, 0]]

private noncomputable def cl30Coeff : Fin 3 → Fin 2 → ℂ :=
  ![![1, -1], ![1, 1], ![-Complex.I, Complex.I]]

private lemma cl30Sigma_inv (i : Fin 3) (r : Fin 2) : cl30Sigma i (cl30Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> decide

private lemma cl30Coeff_sq (i : Fin 3) (r : Fin 2) :
    cl30Coeff i r * cl30Coeff i (cl30Sigma i r) =
      algebraMap ℝ ℂ (TauCeti.realCliffordWeight 3 0 i) := by
  have hw : TauCeti.realCliffordWeight 3 0 i = 1 :=
    TauCeti.realCliffordWeight_of_lt (by omega)
  rw [hw, map_one]
  fin_cases i <;> fin_cases r <;> simp [cl30Sigma, cl30Coeff, Complex.I_mul_I]

private lemma cl30Sigma_comm (i j : Fin 3) (_hij : i ≠ j) (r : Fin 2) :
    cl30Sigma j (cl30Sigma i r) = cl30Sigma i (cl30Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private lemma cl30Coeff_anti (i j : Fin 3) (hij : i ≠ j) (r : Fin 2) :
    cl30Coeff i r * cl30Coeff j (cl30Sigma i r) +
      cl30Coeff j r * cl30Coeff i (cl30Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [cl30Sigma, cl30Coeff])

private lemma cl30Coeff_adj (i : Fin 3) (r : Fin 2) :
    star (cl30Coeff i (cl30Sigma i r)) = TauCeti.realCliffordWeight 3 0 i • cl30Coeff i r := by
  have hw : TauCeti.realCliffordWeight 3 0 i = 1 :=
    TauCeti.realCliffordWeight_of_lt (by omega)
  rw [hw, one_smul]
  fin_cases i <;> fin_cases r <;> simp [cl30Sigma, cl30Coeff]

/-- Row 1: mutually annihilating idempotent pair `P₁ = ½(1 + e₁)`, `P₂ = ½(1 - e₁)` in
$Cl_{3,0}$. -/
noncomputable def cl30P (ε : Fin 1 → Bool) : RealCl 3 0 :=
  involutionCube ![realGen 3 0 0] ε

theorem cl30P_def (ε : Fin 1 → Bool) :
    cl30P ε = involutionCube ![realGen 3 0 0] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{3,0}$. -/
theorem completeOrthogonalIdempotents_cl30P :
    CompleteOrthogonalIdempotents cl30P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Matrix.cons_val_fin_one, realGen_mul_self,
      TauCeti.realCliffordWeight_of_lt (by decide : ((0 : Fin 3) : ℕ) < 3), map_one]
  · exact absurd (Subsingleton.elim i j) hij

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{3,0}$. -/
noncomputable def cl30P₁ : RealCl 3 0 := cl30P ![true]

/-- Complementary primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{3,0}$. -/
noncomputable def cl30P₂ : RealCl 3 0 := cl30P ![false]

theorem cl30P₁_def : cl30P₁ = cl30P ![true] := by rfl
theorem cl30P₂_def : cl30P₂ = cl30P ![false] := by rfl

theorem cl30P₁_eq : cl30P₁ = involutionFactor (realGen 3 0 0) true := by
  rw [cl30P₁_def, cl30P_def, involutionCube_def]
  change involutionFactor (realGen 3 0 0) true * 1 = _
  rw [mul_one]

theorem cl30P₂_eq : cl30P₂ = involutionFactor (realGen 3 0 0) false := by
  rw [cl30P₂_def, cl30P_def, involutionCube_def]
  change involutionFactor (realGen 3 0 0) false * 1 = _
  rw [mul_one]

private noncomputable def cl30Lift : RealCl 3 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenLiftReal cl30Sigma cl30Coeff cl30Sigma_inv cl30Coeff_sq cl30Sigma_comm cl30Coeff_anti

private lemma cl30Lift_gen (i : Fin 3) :
    cl30Lift (realGen 3 0 i) = monoMat (cl30Sigma i) (cl30Coeff i) := by
  exact monoGenLiftReal_gen (p := 3) (q := 0) cl30Sigma cl30Coeff cl30Sigma_inv cl30Coeff_sq
    cl30Sigma_comm cl30Coeff_anti i

private lemma cl30Lift_cl30P₁ : cl30Lift cl30P₁ = matE 0 0 := by
  rw [cl30P₁_eq, involutionFactor_true, invOf_two_realCl, ← Algebra.smul_def, map_smul, map_add,
    map_one, cl30Lift_gen]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [cl30Sigma, cl30Coeff, matE_apply]
  norm_num

private lemma cl30Lift_e12_P₁ :
    cl30Lift (realBlade 3 0 {1, 2} * cl30P₁) =
      Complex.I • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [realBlade_pair (by decide : (1 : Fin 3) < 2), map_mul, map_mul, cl30Lift_gen, cl30Lift_gen,
    cl30Lift_cl30P₁]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl30Sigma, cl30Coeff, matE_apply]

private lemma cl30Lift_e1_P₁ :
    cl30Lift (realGen 3 0 1 * cl30P₁) = matE 1 0 := by
  rw [map_mul, cl30Lift_gen, cl30Lift_cl30P₁]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl30Sigma, cl30Coeff, matE_apply]

private lemma cl30Lift_e2_P₁ :
    cl30Lift (realGen 3 0 2 * cl30P₁) =
      Complex.I • (matE 1 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_mul, cl30Lift_gen, cl30Lift_cl30P₁]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, cl30Sigma, cl30Coeff, matE_apply]

private lemma cl30Lift_adj (i : Fin 3) :
    (cl30Lift (realGen 3 0 i))ᴴ =
      TauCeti.realCliffordWeight 3 0 i • cl30Lift (realGen 3 0 i) := by
  rw [cl30Lift_gen]
  exact monoMat_conjTranspose_eq (cl30Sigma_inv i) (cl30Coeff_adj i)

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{3,0} \simeq_{\mathbb{R}} M_2(\mathbb{C})$. -/
noncomputable def cl30AlgEquiv : RealCl 3 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  realClAlgEquivOfColSpan (p := 3) (q := 0) (d := 2) (D := ℂ) 0 cl30Lift
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    cl30Lift_adj
    (colSpan_of_basis_real_complex 0 cl30Lift ![cl30P₁, realGen 3 0 1 * cl30P₁]
      ![realBlade 3 0 {1, 2} * cl30P₁, realGen 3 0 2 * cl30P₁]
      (fun i ↦ by
        fin_cases i
        · exact cl30Lift_cl30P₁.trans (matE_eq_colMat 0 0)
        · exact cl30Lift_e1_P₁.trans (matE_eq_colMat 1 0))
      (fun i ↦ by
        fin_cases i
        · dsimp
          rw [cl30Lift_e12_P₁, matE_eq_colMat, smul_colMat]
          congr 1; ext j; fin_cases j <;> simp
        · dsimp
          rw [cl30Lift_e2_P₁, matE_eq_colMat, smul_colMat]
          congr 1; ext j; fin_cases j <;> simp))

private lemma cl30AlgEquiv_apply_eq (x : RealCl 3 0) : cl30AlgEquiv x = cl30Lift x :=
  realClAlgEquivOfColSpan_apply (p := 3) (q := 0) (d := 2) (D := ℂ) 0 cl30Lift _ cl30Lift_adj
    _ x

/-- Row 4 generator matrices for $Cl_{3,0}$:
`e₁ ↦ E₁₁ - E₂₂`, `e₂ ↦ E₁₂ + E₂₁`, `e₃ ↦ i(-E₁₂ + E₂₁)`. -/
theorem cl30AlgEquiv_gen :
    cl30AlgEquiv (realGen 3 0 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) - matE 1 1 ∧
      cl30AlgEquiv (realGen 3 0 1) = (matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0 ∧
      cl30AlgEquiv (realGen 3 0 2) =
        Complex.I • (-(matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [cl30AlgEquiv_apply_eq, cl30Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;> simp [cl30Sigma, cl30Coeff, matE_apply]

@[simp]
theorem cl30AlgEquiv_cl30P₁ : cl30AlgEquiv cl30P₁ = matE 0 0 := by
  rw [cl30AlgEquiv_apply_eq, cl30Lift_cl30P₁]

theorem isIdempotentElem_cl30P₁ : IsIdempotentElem cl30P₁ := by
  rw [cl30P₁_eq]
  apply isIdempotentElem_involutionFactor
  rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide : ((0 : Fin 3) : ℕ) < 3),
    map_one]

/-- Row 1: `cl30P₁` is a primitive idempotent in $Cl_{3,0}$. -/
theorem isPrimitiveIdempotent_cl30P₁ : TauCeti.IsPrimitiveIdempotent cl30P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl30AlgEquiv cl30AlgEquiv_cl30P₁

/-- Row 2: ring isomorphism $P_1 Cl_{3,0} P_1 \simeq \mathbb{C}$. -/
noncomputable def cl30CornerRingEquiv : isIdempotentElem_cl30P₁.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl30AlgEquiv.toRingEquiv isIdempotentElem_cl30P₁
    cl30AlgEquiv_cl30P₁

/-- Row 2: two-sided corner basis $\{P_1 1 P_1, P_1 \mathbf{e}_{23} P_1\} = \{P_1,
\mathbf{e}_{23} P_1\}$ mapping to $\{E_{11}, \mathrm{i} E_{11}\}$. -/
theorem cl30_corner_basis :
    cl30P₁ * 1 * cl30P₁ = cl30P₁ ∧
      cl30P₁ * realBlade 3 0 {1, 2} * cl30P₁ = realBlade 3 0 {1, 2} * cl30P₁ ∧
      cl30AlgEquiv (cl30P₁ * 1 * cl30P₁) = matE 0 0 ∧
      cl30AlgEquiv (cl30P₁ * realBlade 3 0 {1, 2} * cl30P₁) =
        Complex.I • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : cl30P₁ * 1 * cl30P₁ = cl30P₁ := by
    rw [mul_one]; exact isIdempotentElem_cl30P₁.eq
  have h2 : cl30P₁ * realBlade 3 0 {1, 2} * cl30P₁ = realBlade 3 0 {1, 2} * cl30P₁ := by
    apply cl30AlgEquiv.injective
    have hb : realBlade 3 0 {1, 2} = realGen 3 0 1 * realGen 3 0 2 :=
      realBlade_pair (by decide : (1 : Fin (3 + 0)) < 2)
    simp_rw [map_mul, cl30AlgEquiv_apply_eq, cl30Lift_cl30P₁, hb, map_mul, cl30Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, cl30Sigma, cl30Coeff, matE_apply]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, cl30AlgEquiv_cl30P₁]
  · rw [h2, cl30AlgEquiv_apply_eq, cl30Lift_e12_P₁]

/-- Row 3: 4-element real basis `![P₁, e₂₃ P₁, e₂ P₁, -e₃ P₁]` of the 4-dimensional minimal left
ideal $Cl_{3,0} P_1$, generated over the corner $\mathbb{C} \cong \{P_1, \mathbf{e}_{23} P_1\}$
by $\{P_1, \mathbf{e}_2 P_1\}$. -/
noncomputable def cl30IdealBasis : Fin 4 → RealCl 3 0 :=
  ![cl30P₁, realBlade 3 0 {1, 2} * cl30P₁, realGen 3 0 1 * cl30P₁, -(realGen 3 0 2 * cl30P₁)]

theorem cl30_ideal_span :
    LinearIndependent ℝ cl30IdealBasis ∧
      Submodule.span ℝ (Set.range cl30IdealBasis) =
        (Ideal.span {cl30P₁} : Ideal (RealCl 3 0)).restrictScalars ℝ ∧
      (realGen 3 0 1 * cl30P₁) * (cl30P₁ * realBlade 3 0 {1, 2} * cl30P₁) =
        realGen 3 0 2 * cl30P₁ := by
  have hli : LinearIndependent ℝ cl30IdealBasis := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hmat := congrArg cl30AlgEquiv hg
    rw [map_sum, map_zero, Fin.sum_univ_four] at hmat
    simp only [map_smul, cl30IdealBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_neg, cl30AlgEquiv_apply_eq, cl30Lift_cl30P₁, cl30Lift_e12_P₁,
      cl30Lift_e1_P₁, cl30Lift_e2_P₁] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h10 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, matE_apply,
      Matrix.zero_apply, Complex.real_smul] at h00 h10
    have hg0 : g 0 = 0 := by simpa using congrArg Complex.re h00
    have hg1 : g 1 = 0 := by simpa using congrArg Complex.im h00
    have hg2 : g 2 = 0 := by simpa using congrArg Complex.re h10
    have hg3 : g 3 = 0 := by simpa using congrArg Complex.im h10
    intro i; fin_cases i <;> assumption
  have hmem : ∀ i : Fin 4, cl30IdealBasis i ∈ (Ideal.span {cl30P₁} : Ideal (RealCl 3 0)) := by
    intro i
    fin_cases i
    · exact Ideal.subset_span rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 0) cl30P₁ = (2 : ℝ)⁻¹ ^ 1 := by
    rw [cl30P₁_eq, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) true,
      pow_one]
  have hdim : Module.finrank ℝ (Ideal.span {cl30P₁} : Ideal (RealCl 3 0)) = 4 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 3) (q := 0) (k := 1) (by omega)
      isIdempotentElem_cl30P₁ htr
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl30P₁ cl30IdealBasis hmem hli hdim, ?_⟩
  apply cl30AlgEquiv.injective
  rw [cl30_corner_basis.2.1, map_mul, cl30AlgEquiv_apply_eq, cl30AlgEquiv_apply_eq,
    cl30AlgEquiv_apply_eq, cl30Lift_e1_P₁, cl30Lift_e12_P₁, cl30Lift_e2_P₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]

/-- Row 5: general spinor $\Psi = (s_1 + s_2 \mathbf{e}_{23} + s_3 \mathbf{e}_2 -
s_4 \mathbf{e}_3) P_1$ in $Cl_{3,0}$. -/
noncomputable def cl30Spinor (s : Fin 4 → ℝ) : RealCl 3 0 :=
  (s 0 • 1 + s 1 • realBlade 3 0 {1, 2} + s 2 • realGen 3 0 1 - s 3 • realGen 3 0 2) * cl30P₁

theorem cl30Spinor_def (s : Fin 4 → ℝ) :
    cl30Spinor s =
      (s 0 • 1 + s 1 • realBlade 3 0 {1, 2} + s 2 • realGen 3 0 1 - s 3 • realGen 3 0 2) *
        cl30P₁ := by rfl

/-- Row 6: matrix representation
$\hat{\Psi} = (s_1 + \mathrm{i} s_2) E_{11} + (s_3 - \mathrm{i} s_4) E_{21}$ in $Cl_{3,0}$. -/
theorem cl30AlgEquiv_spinor (s : Fin 4 → ℝ) :
    cl30AlgEquiv (cl30Spinor s) =
      ((s 0 : ℂ) + Complex.I * s 1) • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((s 2 : ℂ) - Complex.I * s 3) • matE 1 0 := by
  rw [cl30Spinor_def]
  simp only [sub_eq_add_neg, add_mul, smul_mul_assoc, one_mul, neg_mul, map_add, map_smul,
    map_neg, cl30AlgEquiv_apply_eq, cl30Lift_cl30P₁, cl30Lift_e12_P₁, cl30Lift_e1_P₁,
    cl30Lift_e2_P₁]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [matE_apply, Complex.real_smul, mul_comm]

/-- Row 7: squared Hermitian spinor norm
$\langle \widetilde{\Psi} \Psi \rangle_0 = \frac{1}{2}(s_1^2 + s_2^2 + s_3^2 + s_4^2)$ in
$Cl_{3,0}$. -/
theorem cl30Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 3 0 (cl30Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 0)
          (CliffordAlgebra.reverse (cl30Spinor s) * cl30Spinor s) ∧
      realSpinorNormSq 3 0 (cl30Spinor s) =
        (2⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
  refine ⟨realSpinorNormSq_zero_right 3 (cl30Spinor s), ?_⟩
  let v : Fin 2 → ℂ := ![(s 0 : ℂ) + Complex.I * s 1, (s 2 : ℂ) - Complex.I * s 3]
  have hΨ : cl30AlgEquiv (cl30Spinor s) = colMat 0 v := by
    rw [cl30AlgEquiv_spinor]
    ext r c; fin_cases r <;> fin_cases c <;> simp [v, matE_apply, colMat_apply]
  have hv : ∑ r : Fin 2, star (v r) * v r =
      algebraMap ℝ ℂ (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
    rw [Fin.sum_univ_two]
    apply Complex.ext <;> simp [v, pow_two] <;> ring
  have htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 3 0) cl30P₁ = (2 : ℝ)⁻¹ ^ 1 := by
    rw [cl30P₁_eq, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) true,
      pow_one]
  have hadj : ∀ i : Fin 3,
      (cl30AlgEquiv.toAlgHom (realGen 3 0 i))ᴴ =
        TauCeti.realCliffordWeight 3 0 i • cl30AlgEquiv.toAlgHom (realGen 3 0 i) := fun i ↦ by
    change (cl30AlgEquiv (realGen 3 0 i))ᴴ =
      TauCeti.realCliffordWeight 3 0 i • cl30AlgEquiv (realGen 3 0 i)
    rw [cl30AlgEquiv_apply_eq, cl30Lift_gen]
    exact monoMat_conjTranspose_eq (cl30Sigma_inv i) (cl30Coeff_adj i)
  have hnorm := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl30AlgEquiv.toAlgHom
    cl30AlgEquiv.injective hadj cl30AlgEquiv_cl30P₁ htr hΨ hv).1
  simpa using hnorm

/-! ### $Cl_{2,1} [{}^2\mathbb{R}(2)]$ (Table V, column 2, top + Erratum #2b) -/

private def cl21Sigma : Fin 3 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0], ![1, 0]]
private def cl21Coeff₁ : Fin 3 → Fin 2 → ℝ := ![![1, -1], ![1, 1], ![-1, 1]]
private def cl21Coeff₂ : Fin 3 → Fin 2 → ℝ := ![![-1, 1], ![-1, -1], ![1, -1]]

private lemma cl21Sigma_inv (i : Fin 3) (r : Fin 2) : cl21Sigma i (cl21Sigma i r) = r := by
  fin_cases i <;> fin_cases r <;> decide

private lemma cl21Sigma_comm (i j : Fin 3) (_hij : i ≠ j) (r : Fin 2) :
    cl21Sigma j (cl21Sigma i r) = cl21Sigma i (cl21Sigma j r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

private lemma cl21Coeff₁_sq (i : Fin 3) (r : Fin 2) :
    cl21Coeff₁ i r * cl21Coeff₁ i (cl21Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 2 1 i) := by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (0 : ℕ) < 2), map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (1 : ℕ) < 2), map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]
  · rw [TauCeti.realCliffordWeight_of_le (by decide : 2 ≤ (2 : ℕ)), map_neg, map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]

private lemma cl21Coeff₂_sq (i : Fin 3) (r : Fin 2) :
    cl21Coeff₂ i r * cl21Coeff₂ i (cl21Sigma i r) =
      algebraMap ℝ ℝ (TauCeti.realCliffordWeight 2 1 i) := by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (0 : ℕ) < 2), map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (1 : ℕ) < 2), map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]
  · rw [TauCeti.realCliffordWeight_of_le (by decide : 2 ≤ (2 : ℕ)), map_neg, map_one]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]

private lemma cl21Coeff₁_anti (i j : Fin 3) (hij : i ≠ j) (r : Fin 2) :
    cl21Coeff₁ i r * cl21Coeff₁ j (cl21Sigma i r) +
      cl21Coeff₁ j r * cl21Coeff₁ i (cl21Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁])

private lemma cl21Coeff₂_anti (i j : Fin 3) (hij : i ≠ j) (r : Fin 2) :
    cl21Coeff₂ i r * cl21Coeff₂ j (cl21Sigma i r) +
      cl21Coeff₂ j r * cl21Coeff₂ i (cl21Sigma j r) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂])

private lemma cl21Coeff₁_adj (i : Fin 3) (r : Fin 2) :
    star (cl21Coeff₁ i (cl21Sigma i r)) =
      TauCeti.realCliffordWeight 2 1 i • cl21Coeff₁ i r := by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (0 : ℕ) < 2), one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (1 : ℕ) < 2), one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]
  · rw [TauCeti.realCliffordWeight_of_le (by decide : 2 ≤ (2 : ℕ)), neg_one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₁]

private lemma cl21Coeff₂_adj (i : Fin 3) (r : Fin 2) :
    star (cl21Coeff₂ i (cl21Sigma i r)) =
      TauCeti.realCliffordWeight 2 1 i • cl21Coeff₂ i r := by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (0 : ℕ) < 2), one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]
  · rw [TauCeti.realCliffordWeight_of_lt (by decide : (1 : ℕ) < 2), one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]
  · rw [TauCeti.realCliffordWeight_of_le (by decide : 2 ≤ (2 : ℕ)), neg_one_smul]
    fin_cases r <;> norm_num [cl21Sigma, cl21Coeff₂]

/-- Row 1: mutually annihilating idempotent quadruple
`P_ε = ¼(1 ± e₁)(1 ± e₂₃)` in $Cl_{2,1}$. -/
noncomputable def cl21P (ε : Fin 2 → Bool) : RealCl 2 1 :=
  involutionCube ![realGen 2 1 0, realBlade 2 1 {1, 2}] ε

theorem cl21P_def (ε : Fin 2 → Bool) :
    cl21P ε = involutionCube ![realGen 2 1 0, realBlade 2 1 {1, 2}] ε := by rfl

/-- Complete orthogonal idempotent family for $Cl_{2,1}$. -/
theorem completeOrthogonalIdempotents_cl21P : CompleteOrthogonalIdempotents cl21P := by
  have he0 : realGen 2 1 0 * realGen 2 1 0 = 1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide : (0 : ℕ) < 2), map_one]
  have he12 : realBlade 2 1 {1, 2} * realBlade 2 1 {1, 2} = 1 := by
    rw [realBlade_pair (by decide : (1 : Fin (2 + 1)) < 2)]
    have h1 : realGen 2 1 1 * realGen 2 1 1 = 1 := by
      rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide : (1 : ℕ) < 2), map_one]
    have h2 : realGen 2 1 2 * realGen 2 1 2 = -1 := by
      rw [realGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide : 2 ≤ (2 : ℕ)), map_neg,
        map_one]
    have h12 : realGen 2 1 2 * realGen 2 1 1 = -(realGen 2 1 1 * realGen 2 1 2) :=
      realGen_mul_realGen_of_ne (by decide)
    calc realGen 2 1 1 * realGen 2 1 2 * (realGen 2 1 1 * realGen 2 1 2)
        = realGen 2 1 1 * (realGen 2 1 2 * realGen 2 1 1) * realGen 2 1 2 := by
          simp only [mul_assoc]
      _ = -(realGen 2 1 1 * realGen 2 1 1 * (realGen 2 1 2 * realGen 2 1 2)) := by
          rw [h12]; noncomm_ring
      _ = 1 := by rw [h1, h2]; norm_num
  have hcomm : Commute (realGen 2 1 0) (realBlade 2 1 {1, 2}) := by
    rw [Commute, SemiconjBy, realBlade_pair (by decide : (1 : Fin (2 + 1)) < 2), ← mul_assoc,
      realGen_mul_realGen_of_ne (by decide), neg_mul, mul_assoc,
      realGen_mul_realGen_of_ne (by decide : (0 : Fin (2 + 1)) ≠ 2), mul_neg, neg_neg, mul_assoc]
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> [exact he0; exact he12]
  · fin_cases i <;> fin_cases j <;>
      [exact absurd rfl hij; exact hcomm; exact hcomm.symm; exact absurd rfl hij]

/-- First primitive idempotent $P_1 = \frac{1}{4}(1 + \mathbf{e}_1)(1 + \mathbf{e}_{23})$ in
$Cl_{2,1}$. -/
noncomputable def cl21P₁ : RealCl 2 1 := cl21P ![true, true]
/-- Second primitive idempotent $P_2 = \frac{1}{4}(1 + \mathbf{e}_1)(1 - \mathbf{e}_{23})$ in
$Cl_{2,1}$. -/
noncomputable def cl21P₂ : RealCl 2 1 := cl21P ![true, false]
/-- Third primitive idempotent $P_3 = \frac{1}{4}(1 - \mathbf{e}_1)(1 + \mathbf{e}_{23})$ in
$Cl_{2,1}$. -/
noncomputable def cl21P₃ : RealCl 2 1 := cl21P ![false, true]
/-- Fourth primitive idempotent $P_4 = \frac{1}{4}(1 - \mathbf{e}_1)(1 - \mathbf{e}_{23})$ in
$Cl_{2,1}$. -/
noncomputable def cl21P₄ : RealCl 2 1 := cl21P ![false, false]

theorem cl21P₁_def : cl21P₁ = cl21P ![true, true] := by rfl
theorem cl21P₂_def : cl21P₂ = cl21P ![true, false] := by rfl
theorem cl21P₃_def : cl21P₃ = cl21P ![false, true] := by rfl
theorem cl21P₄_def : cl21P₄ = cl21P ![false, false] := by rfl

private lemma cl21P_factor (b₀ b₁ : Bool) :
    cl21P ![b₀, b₁] =
      involutionFactor (realGen 2 1 0) b₀ * involutionFactor (realBlade 2 1 {1, 2}) b₁ := by
  rw [cl21P_def, involutionCube_def]
  change involutionFactor (realGen 2 1 0) b₀ *
    (involutionFactor (realBlade 2 1 {1, 2}) b₁ * 1) = _
  rw [mul_one]

theorem cl21P₁_eq :
    cl21P₁ =
      involutionFactor (realGen 2 1 0) true * involutionFactor (realBlade 2 1 {1, 2}) true :=
  cl21P_factor true true

theorem cl21P₃_eq :
    cl21P₃ =
      involutionFactor (realGen 2 1 0) false * involutionFactor (realBlade 2 1 {1, 2}) true :=
  cl21P_factor false true

/-- Grade inversion swaps $P_1$ and $P_3$ in $Cl_{2,1}$: $\widehat{P_1} = P_3$. -/
@[simp]
theorem involute_cl21P₁ : CliffordAlgebra.involute cl21P₁ = cl21P₃ := by
  have hi0 : CliffordAlgebra.involute (realGen 2 1 0) = -realGen 2 1 0 := by
    rw [realGen_def, CliffordAlgebra.involute_ι]
  have hi12 : CliffordAlgebra.involute (realBlade 2 1 {1, 2}) = realBlade 2 1 {1, 2} := by
    rw [involute_realBlade]; norm_num
  have h2 : CliffordAlgebra.involute (⅟(2 : RealCl 2 1)) = ⅟(2 : RealCl 2 1) := by
    rw [invOf_two_realCl, AlgHom.commutes]
  rw [cl21P₁_eq, cl21P₃_eq, map_mul, involutionFactor_true, involutionFactor_true,
    involutionFactor_false, map_mul, map_mul, h2, map_add, map_add, map_one, hi0, hi12,
    ← sub_eq_add_neg]

private noncomputable def cl21Lift₁ : RealCl 2 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  monoGenLiftReal cl21Sigma cl21Coeff₁ cl21Sigma_inv cl21Coeff₁_sq cl21Sigma_comm cl21Coeff₁_anti

private noncomputable def cl21Lift₂ : RealCl 2 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  monoGenLiftReal cl21Sigma cl21Coeff₂ cl21Sigma_inv cl21Coeff₂_sq cl21Sigma_comm cl21Coeff₂_anti

private lemma cl21Lift₁_gen (i : Fin 3) :
    cl21Lift₁ (realGen 2 1 i) = monoMat (cl21Sigma i) (cl21Coeff₁ i) := by
  exact monoGenLiftReal_gen (p := 2) (q := 1) cl21Sigma cl21Coeff₁ cl21Sigma_inv cl21Coeff₁_sq
    cl21Sigma_comm cl21Coeff₁_anti i

private lemma cl21Lift₂_gen (i : Fin 3) :
    cl21Lift₂ (realGen 2 1 i) = monoMat (cl21Sigma i) (cl21Coeff₂ i) := by
  exact monoGenLiftReal_gen (p := 2) (q := 1) cl21Sigma cl21Coeff₂ cl21Sigma_inv cl21Coeff₂_sq
    cl21Sigma_comm cl21Coeff₂_anti i

private lemma cl21Lift₁_adj (i : Fin 3) :
    (cl21Lift₁ (realGen 2 1 i))ᴴ =
      TauCeti.realCliffordWeight 2 1 i • cl21Lift₁ (realGen 2 1 i) := by
  rw [cl21Lift₁_gen]
  exact monoMat_conjTranspose_eq (cl21Sigma_inv i) (cl21Coeff₁_adj i)

private lemma cl21Lift₂_adj (i : Fin 3) :
    (cl21Lift₂ (realGen 2 1 i))ᴴ =
      TauCeti.realCliffordWeight 2 1 i • cl21Lift₂ (realGen 2 1 i) := by
  rw [cl21Lift₂_gen]
  exact monoMat_conjTranspose_eq (cl21Sigma_inv i) (cl21Coeff₂_adj i)

private lemma cl21Lift_cl21P₁ :
    cl21Lift₁ cl21P₁ = matE 0 0 ∧ cl21Lift₂ cl21P₁ = 0 := by
  have hb : realBlade 2 1 {1, 2} = realGen 2 1 1 * realGen 2 1 2 :=
    realBlade_pair (by decide : (1 : Fin (2 + 1)) < 2)
  rw [cl21P₁_eq, involutionFactor_true, involutionFactor_true, hb]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_smul, map_add, map_one, cl21Lift₁_gen]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₁, matE_apply]; norm_num
  · simp only [map_mul, map_smul, map_add, map_one, cl21Lift₂_gen]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₂]

private lemma cl21Lift_e1_P₁ :
    cl21Lift₁ (realGen 2 1 1 * cl21P₁) = matE 1 0 ∧
      cl21Lift₂ (realGen 2 1 1 * cl21P₁) = 0 := by
  rw [map_mul, map_mul, cl21Lift_cl21P₁.1, cl21Lift_cl21P₁.2, mul_zero, cl21Lift₁_gen]
  refine ⟨?_, rfl⟩
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₁, matE_apply]

private lemma cl21Lift_cl21P₃ :
    cl21Lift₁ cl21P₃ = 0 ∧ cl21Lift₂ cl21P₃ = matE 0 0 := by
  have hb : realBlade 2 1 {1, 2} = realGen 2 1 1 * realGen 2 1 2 :=
    realBlade_pair (by decide : (1 : Fin (2 + 1)) < 2)
  rw [cl21P₃_eq, involutionFactor_false, involutionFactor_true, hb]
  simp_rw [invOf_two_realCl, ← Algebra.smul_def]
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_smul, map_sub, map_add, map_one, cl21Lift₁_gen]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₁]
  · simp only [map_mul, map_smul, map_sub, map_add, map_one, cl21Lift₂_gen]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₂, matE_apply]; norm_num

private lemma cl21_involute_e1_P₁ :
    CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁) = -(realGen 2 1 1 * cl21P₃) := by
  rw [map_mul, involute_cl21P₁, realGen_def, CliffordAlgebra.involute_ι, neg_mul]

private lemma cl21Lift_inv_e1_P₁ :
    cl21Lift₁ (CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁)) = 0 ∧
      cl21Lift₂ (CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁)) = matE 1 0 := by
  rw [cl21_involute_e1_P₁, map_neg, map_neg, map_mul, map_mul, cl21Lift_cl21P₃.1,
    cl21Lift_cl21P₃.2, mul_zero, neg_zero, cl21Lift₂_gen]
  refine ⟨rfl, ?_⟩
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, cl21Sigma, cl21Coeff₂, matE_apply]

/-- Row 4: canonical $\mathbb{R}$-algebra isomorphism
$Cl_{2,1} \simeq_{\mathbb{R}} M_2(\mathbb{R}) \times M_2(\mathbb{R})$. -/
noncomputable def cl21AlgEquiv :
    RealCl 2 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  realClProdAlgEquivOfColSpan (p := 2) (q := 1) (d := 2) (D := ℝ) 0 cl21Lift₁ cl21Lift₂
    (by rw [Module.finrank_self]; norm_num) cl21Lift₁_adj cl21Lift₂_adj
    (colSpan_prod_of_basis_real 0 cl21Lift₁ cl21Lift₂ ![cl21P₁, realGen 2 1 1 * cl21P₁]
      ![cl21P₃, CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁)]
      (fun i ↦ by
        fin_cases i
        · exact ⟨cl21Lift_cl21P₁.1.trans (matE_eq_colMat 0 0), cl21Lift_cl21P₁.2⟩
        · exact ⟨cl21Lift_e1_P₁.1.trans (matE_eq_colMat 1 0), cl21Lift_e1_P₁.2⟩)
      (fun i ↦ by
        fin_cases i
        · exact ⟨cl21Lift_cl21P₃.1, cl21Lift_cl21P₃.2.trans (matE_eq_colMat 0 0)⟩
        · exact ⟨cl21Lift_inv_e1_P₁.1, cl21Lift_inv_e1_P₁.2.trans (matE_eq_colMat 1 0)⟩))

private lemma cl21AlgEquiv_apply_eq (x : RealCl 2 1) :
    cl21AlgEquiv x = (cl21Lift₁ x, cl21Lift₂ x) :=
  realClProdAlgEquivOfColSpan_apply (p := 2) (q := 1) (d := 2) (D := ℝ) 0 cl21Lift₁ cl21Lift₂
    _ cl21Lift₁_adj cl21Lift₂_adj _ x

@[simp]
theorem cl21AlgEquiv_cl21P₁ : cl21AlgEquiv cl21P₁ = (matE 0 0, 0) := by
  rw [cl21AlgEquiv_apply_eq, cl21Lift_cl21P₁.1, cl21Lift_cl21P₁.2]

@[simp]
theorem cl21AlgEquiv_cl21P₃ : cl21AlgEquiv cl21P₃ = (0, matE 0 0) := by
  rw [cl21AlgEquiv_apply_eq, cl21Lift_cl21P₃.1, cl21Lift_cl21P₃.2]

/-- Row 4: $4 \times 4$ block-diagonal generator matrices for $Cl_{2,1}$:
`e₁ ↦ E₁₁ - E₂₂ - E₃₃ + E₄₄`, `e₂ ↦ E₁₂ + E₂₁ - E₃₄ - E₄₃`,
`e₃ ↦ -E₁₂ + E₂₁ + E₃₄ - E₄₃`. -/
theorem cl21_blockDiag_gen :
    blockDiagAlgHom ℝ 2 (cl21AlgEquiv (realGen 2 1 0)) =
        (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) - matE 1 1 - matE 2 2 + matE 3 3 ∧
      blockDiagAlgHom ℝ 2 (cl21AlgEquiv (realGen 2 1 1)) =
        (matE 0 1 : Matrix (Fin 4) (Fin 4) ℝ) + matE 1 0 - matE 2 3 - matE 3 2 ∧
      blockDiagAlgHom ℝ 2 (cl21AlgEquiv (realGen 2 1 2)) =
        -(matE 0 1 : Matrix (Fin 4) (Fin 4) ℝ) + matE 1 0 + matE 2 3 - matE 3 2 := by
  have hs0 : finSumFinEquiv.symm (0 : Fin 4) = Sum.inl 0 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin 4) = Sum.inl 1 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs2 : finSumFinEquiv.symm (2 : Fin 4) = Sum.inr 0 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  have hs3 : finSumFinEquiv.symm (3 : Fin 4) = Sum.inr 1 :=
    (@finSumFinEquiv 2 2).symm_apply_eq.mpr rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [cl21AlgEquiv_apply_eq, cl21Lift₁_gen, cl21Lift₂_gen, blockDiagAlgHom_monoMat]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [cl21Sigma, cl21Coeff₁, cl21Coeff₂, matE_apply]

theorem isIdempotentElem_cl21P₁ : IsIdempotentElem cl21P₁ := by
  rw [IsIdempotentElem]; apply cl21AlgEquiv.injective
  rw [map_mul, cl21AlgEquiv_cl21P₁, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 2)).eq,
    mul_zero]

theorem isIdempotentElem_cl21P₃ : IsIdempotentElem cl21P₃ := by
  rw [IsIdempotentElem]; apply cl21AlgEquiv.injective
  rw [map_mul, cl21AlgEquiv_cl21P₃, Prod.mk_mul_mk, (isIdempotentElem_matE (0 : Fin 2)).eq,
    mul_zero]

/-- Row 1: `cl21P₁` and `cl21P₃` are primitive idempotents in $Cl_{2,1}$. -/
theorem isPrimitiveIdempotent_cl21P₁ : TauCeti.IsPrimitiveIdempotent cl21P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl21AlgEquiv cl21AlgEquiv_cl21P₁

theorem isPrimitiveIdempotent_cl21P₃ : TauCeti.IsPrimitiveIdempotent cl21P₃ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl21AlgEquiv cl21AlgEquiv_cl21P₃

/-- Row 2: corner ring isomorphism $P_1 Cl_{2,1} P_1 \simeq \mathbb{R}$. -/
noncomputable def cl21CornerRingEquiv : isIdempotentElem_cl21P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapProdMatE 0 cl21AlgEquiv.toRingEquiv isIdempotentElem_cl21P₁
    cl21AlgEquiv_cl21P₁

/-- Row 2: two-sided corner basis $\{P_1 1 P_1\} = \{P_1\}$ mapping to $(E_{11}, 0)$. -/
theorem cl21_corner_basis :
    cl21P₁ * 1 * cl21P₁ = cl21P₁ ∧ cl21AlgEquiv (cl21P₁ * 1 * cl21P₁) = (matE 0 0, 0) := by
  have h1 : cl21P₁ * 1 * cl21P₁ = cl21P₁ := by
    rw [mul_one]; exact isIdempotentElem_cl21P₁.eq
  exact ⟨h1, by rw [h1, cl21AlgEquiv_cl21P₁]⟩

/-- Row 3: 2-element basis `![P₁, e₂ P₁]` of the first minimal left ideal $Cl_{2,1} P_1$. -/
noncomputable def cl21IdealBasis₁ : Fin 2 → RealCl 2 1 := ![cl21P₁, realGen 2 1 1 * cl21P₁]

/-- Row 3: 2-element basis `![P₃, involute (e₂ P₁)]` of the second minimal left ideal
$Cl_{2,1} P_3$. -/
noncomputable def cl21IdealBasis₃ : Fin 2 → RealCl 2 1 :=
  ![cl21P₃, CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁)]

private lemma scalarTrace_cl21P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 1) cl21P₁ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [cl21P₁_eq, ← realBlade_singleton]
  exact scalarTrace_involutionFactor_mul2_real (by decide) (by decide) (by decide)

private lemma scalarTrace_cl21P₃ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 1) cl21P₃ = (2 : ℝ)⁻¹ ^ 2 := by
  rw [← involute_cl21P₁, CliffordAlgebra.scalarTrace_involute]
  exact scalarTrace_cl21P₁

theorem cl21_ideal_span₁ :
    LinearIndependent ℝ cl21IdealBasis₁ ∧
      Submodule.span ℝ (Set.range cl21IdealBasis₁) =
        (Ideal.span {cl21P₁} : Ideal (RealCl 2 1)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ cl21IdealBasis₁ := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hmat := congrArg (fun x ↦ (cl21AlgEquiv x).1) hg
    rw [map_sum, map_zero, Fin.sum_univ_two] at hmat
    simp only [map_smul, cl21IdealBasis₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      cl21AlgEquiv_apply_eq, Prod.fst_add, cl21Lift_cl21P₁.1, cl21Lift_e1_P₁.1,
      Prod.fst_zero] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h10 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.add_apply, Matrix.zero_apply] at h00 h10
    intro i; fin_cases i <;> simp_all
  have hmem : ∀ i : Fin 2, cl21IdealBasis₁ i ∈ (Ideal.span {cl21P₁} : Ideal (RealCl 2 1)) := by
    intro i; fin_cases i
    · exact Ideal.subset_span rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hdim : Module.finrank ℝ (Ideal.span {cl21P₁} : Ideal (RealCl 2 1)) = 2 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 2) (q := 1) (k := 2) (by omega)
      isIdempotentElem_cl21P₁ scalarTrace_cl21P₁
  exact ⟨hli, ideal_span_eq_of_linearIndependent cl21P₁ cl21IdealBasis₁ hmem hli hdim⟩

theorem cl21_ideal_span₃ :
    LinearIndependent ℝ cl21IdealBasis₃ ∧
      Submodule.span ℝ (Set.range cl21IdealBasis₃) =
        (Ideal.span {cl21P₃} : Ideal (RealCl 2 1)).restrictScalars ℝ := by
  have hli : LinearIndependent ℝ cl21IdealBasis₃ := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hmat := congrArg (fun x ↦ (cl21AlgEquiv x).2) hg
    rw [map_sum, map_zero, Fin.sum_univ_two] at hmat
    simp only [map_smul, cl21IdealBasis₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      cl21AlgEquiv_apply_eq, Prod.snd_add, cl21Lift_cl21P₃.2,
      cl21Lift_inv_e1_P₁.2, Prod.snd_zero] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h10 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.add_apply, Matrix.zero_apply] at h00 h10
    intro i; fin_cases i <;> simp_all
  have hmem : ∀ i : Fin 2, cl21IdealBasis₃ i ∈ (Ideal.span {cl21P₃} : Ideal (RealCl 2 1)) := by
    intro i; fin_cases i
    · exact Ideal.subset_span rfl
    · dsimp [cl21IdealBasis₃]
      rw [cl21_involute_e1_P₁]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hdim : Module.finrank ℝ (Ideal.span {cl21P₃} : Ideal (RealCl 2 1)) = 2 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 2) (q := 1) (k := 2) (by omega)
      isIdempotentElem_cl21P₃ scalarTrace_cl21P₃
  exact ⟨hli, ideal_span_eq_of_linearIndependent cl21P₃ cl21IdealBasis₃ hmem hli hdim⟩

/-- Row 5: general spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) P_1 + (s_3 - s_4 \mathbf{e}_2)
\widehat{P_1}$ in $Cl_{2,1}$. -/
noncomputable def cl21Spinor (s : Fin 4 → ℝ) : RealCl 2 1 :=
  (s 0 • 1 + s 1 • realGen 2 1 1) * cl21P₁ + (s 2 • 1 - s 3 • realGen 2 1 1) * cl21P₃

theorem cl21Spinor_def (s : Fin 4 → ℝ) :
    cl21Spinor s =
      (s 0 • 1 + s 1 • realGen 2 1 1) * cl21P₁ +
        (s 2 • 1 - s 3 • realGen 2 1 1) * cl21P₃ := by rfl

private lemma cl21AlgEquiv_spinor_pair (s : Fin 4 → ℝ) :
    cl21AlgEquiv (cl21Spinor s) = (colMat 0 ![s 0, s 1], colMat 0 ![s 2, s 3]) := by
  have hspin : cl21Spinor s =
      s 0 • cl21P₁ + s 1 • (realGen 2 1 1 * cl21P₁) +
        s 2 • cl21P₃ + s 3 • CliffordAlgebra.involute (realGen 2 1 1 * cl21P₁) := by
    rw [cl21Spinor_def, cl21_involute_e1_P₁]
    simp only [sub_eq_add_neg, add_mul, smul_mul_assoc, one_mul, neg_mul, smul_neg, add_assoc]
  rw [hspin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    cl21AlgEquiv_apply_eq, cl21AlgEquiv_apply_eq, cl21AlgEquiv_apply_eq, cl21AlgEquiv_apply_eq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, cl21Lift_cl21P₁.1, cl21Lift_e1_P₁.1,
      cl21Lift_cl21P₃.1, cl21Lift_inv_e1_P₁.1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [matE_apply, colMat_apply]
  · simp only [Prod.snd_add, cl21Lift_cl21P₁.2, cl21Lift_e1_P₁.2,
      cl21Lift_cl21P₃.2, cl21Lift_inv_e1_P₁.2]
    ext r c; fin_cases r <;> fin_cases c <;> simp [matE_apply, colMat_apply]

/-- Row 6 (repaired): $4 \times 4$ block-diagonal matrix representation
$\hat{\Psi} = s_1 E_{11} + s_2 E_{21} + s_3 E_{33} + s_4 E_{43}$ in $Cl_{2,1}$. -/
theorem cl21_blockDiag_spinor (s : Fin 4 → ℝ) :
    blockDiagAlgHom ℝ 2 (cl21AlgEquiv (cl21Spinor s)) =
      s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) + s 1 • matE 1 0 +
        s 2 • matE 2 2 + s 3 • matE 3 2 := by
  rw [cl21AlgEquiv_spinor_pair, blockDiagAlgHom_colMat_two]
  simp

/-- Erratum #2b (`spinorTables.tex` line 259, $Cl_{2,1}$ Row 6): for `s := ![0, 1, 0, 1]`, the
true $4 \times 4$ spinor matrix differs from the compiled Row 6 formula
`s 0 • matE 0 0 + s 1 • matE 0 1 + s 2 • matE 2 2 + s 3 • matE 2 3`. -/
theorem cl21_row6_erratum_counterexample :
    let s : Fin 4 → ℝ := ![0, 1, 0, 1]
    blockDiagAlgHom ℝ 2 (cl21AlgEquiv (cl21Spinor s)) ≠
      s 0 • (matE 0 0 : Matrix (Fin 4) (Fin 4) ℝ) + s 1 • matE 0 1 +
        s 2 • matE 2 2 + s 3 • matE 2 3 := by
  intro s h
  rw [cl21_blockDiag_spinor] at h
  have h10 := congrFun (congrFun h 1) 0
  simp [s, matE_apply] at h10

/-- Row 7: squared Hermitian spinor norm
$-\langle \mathbf{e}_3 \widetilde{\widehat{\Psi}} \mathbf{e}_3 \Psi \rangle_0 =
\frac{1}{4}(s_1^2 + s_2^2 + s_3^2 + s_4^2)$ in $Cl_{2,1}$. -/
theorem cl21Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 2 1 (cl21Spinor s) =
        -CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 1)
          (realGen 2 1 2 * star (cl21Spinor s) * realGen 2 1 2 * cl21Spinor s) ∧
      realSpinorNormSq 2 1 (cl21Spinor s) =
        (4⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_negBlade_star (p := 2) (q := 1) ⟨0, rfl⟩ (cl21Spinor s)
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    rw [negIndexFinset_one 2, h2, realBlade_singleton, show 1 * (1 + 1) / 2 = 1 by norm_num,
      pow_one, neg_one_smul] at hdag
    rw [realSpinorNormSq_def, hdag, neg_mul, map_neg]
  · have hv₁ : ∑ r : Fin 2, star (![s 0, s 1] r) * ![s 0, s 1] r =
        algebraMap ℝ ℝ (s 0 ^ 2 + s 1 ^ 2) := by
      rw [Fin.sum_univ_two]; simp; ring
    have hv₂ : ∑ r : Fin 2, star (![s 2, s 3] r) * ![s 2, s 3] r =
        algebraMap ℝ ℝ (s 2 ^ 2 + s 3 ^ 2) := by
      rw [Fin.sum_univ_two]; simp; ring
    have hsp := cl21AlgEquiv_spinor_pair s
    rw [cl21AlgEquiv_apply_eq] at hsp
    have hinj : Function.Injective (AlgHom.prod cl21Lift₁ cl21Lift₂) := fun x y h ↦ by
      apply cl21AlgEquiv.injective
      simpa [cl21AlgEquiv_apply_eq] using h
    have hnorm := realSpinorNormSq_semisimple_of_colMat cl21Lift₁ cl21Lift₂
      hinj cl21Lift₁_adj cl21Lift₂_adj cl21Lift_cl21P₁ cl21Lift_cl21P₃
      scalarTrace_cl21P₁ scalarTrace_cl21P₃ (Prod.ext_iff.mp hsp) hv₁ hv₂
    rw [hnorm, show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num]
    ring

end Papers.arxiv_2412_14677
