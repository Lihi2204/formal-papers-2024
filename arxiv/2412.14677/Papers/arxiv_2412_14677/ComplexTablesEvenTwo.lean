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
# Complex Spinor Data Tables for Vector Dimension $n = 2$ (Table X)

This module formalizes every entry (rows 1–7) of Table X (`complexSpinorTablesEven.tex`, lines
1–104) in A. Acus and A. Dargys, `arXiv:2412.14677v1`, covering the three
even-dimensional complexified Clifford algebras in vector space dimension $n = 2$:

* $Cl_{2,0}[\mathbb{C}(2)]$
* $Cl_{1,1}[\mathbb{C}(2)]$
* $Cl_{0,2}[\mathbb{C}(2)]$

together with formal counterexamples and sharp repairs for the three source discrepancies in
Table X, all under standard Lean axioms.

## Main declarations

* $Cl_{2,0}[\mathbb{C}(2)]$: `ccl20T`, `isIdempotentElem_ccl20T`, `isPrimitiveIdempotent_ccl20T`,
  `ccl20GenMat`, `ccl20AlgEquiv`, `ccl20AlgEquiv_gen`, `ccl20CornerRingEquiv`,
  `ccl20_corner_basis`, `ccl20IdealBasis`, `ccl20_ideal_span`, `ccl20Spinor`,
  `ccl20AlgEquiv_spinor`, `ccl20Spinor_normSq`, `ccl20_row2_erratum_counterexample`, and
  `ccl20_row7_erratum_counterexample`.
* $Cl_{1,1}[\mathbb{C}(2)]$: `ccl11T`, `isIdempotentElem_ccl11T`, `isPrimitiveIdempotent_ccl11T`,
  `ccl11GenMat`, `ccl11AlgEquiv`, `ccl11AlgEquiv_gen`, `ccl11CornerRingEquiv`,
  `ccl11_corner_basis`, `ccl11IdealBasis`, `ccl11_ideal_span`, `ccl11Spinor`,
  `ccl11AlgEquiv_spinor`, `ccl11Spinor_normSq`, and `ccl11_row7_erratum_counterexample`.
* $Cl_{0,2}[\mathbb{C}(2)]$: `ccl02T`, `isIdempotentElem_ccl02T`, `isPrimitiveIdempotent_ccl02T`,
  `ccl02GenMat`, `ccl02AlgEquiv`, `ccl02AlgEquiv_gen`, `ccl02CornerRingEquiv`,
  `ccl02_corner_basis`, `ccl02IdealBasis`, `ccl02_ideal_span`, `ccl02Spinor`,
  `ccl02AlgEquiv_spinor`, and `ccl02Spinor_normSq`.

## Source correspondence

* `complexSpinorTablesEven.tex` lines 1–104 (`Table X`): complex spinor data for
  $Cl_{2,0}$, $Cl_{1,1}$, and $Cl_{0,2}$.

## Formalization Notes

* `ccl20_row2_erratum_counterexample` (`complexSpinorTablesEven.tex` line 19, $Cl_{2,0}$ Row 2):
  the compiled table prints $\{t 1 t\} = \frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$, whereas the
  Row 1 primitive idempotent $t = \frac{1}{2}(1 + \mathbf{e}_1)$ satisfies $t \cdot 1 \cdot t = t$
  and $\frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$ is not even idempotent.
* `ccl20_row7_erratum_counterexample` (`complexSpinorTablesEven.tex` line 87, $Cl_{2,0}$ Row 7):
  the compiled table prints $\langle \widetilde{\Psi} \Psi \rangle$, omitting the scalar complex
  conjugation $*$; at $s = (\mathrm{i}, 0)$, $\langle \widetilde{\Psi} \Psi \rangle_0 = -1/2 \neq
  1/2$. The sharp form is $\langle \widetilde{\Psi}^* \Psi \rangle_0 =
  \frac{1}{2}(|s_1|^2 + |s_2|^2)$.
* `ccl11_row7_erratum_counterexample` (`complexSpinorTablesEven.tex` line 93, $Cl_{1,1}$ Row 7):
  the compiled table prints $\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle$,
  omitting the scalar complex conjugation $*$; at $s = (\mathrm{i}, 0)$,
  $\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 = -1/2 \neq 1/2$. The sharp
  form is $\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 =
  \frac{1}{2}(|s_1|^2 + |s_2|^2)$.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate

/-! ### Shared $2 \times 2$ complex Clifford representation helpers -/

private def ccl2Sigma : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]

private lemma ccl2_hinv : ∀ i r, ccl2Sigma i (ccl2Sigma i r) = r := fun i r ↦ by
  fin_cases i <;> fin_cases r <;> rfl

private lemma ccl2_hcomm :
    ∀ i j, i ≠ j → ∀ r, ccl2Sigma j (ccl2Sigma i r) = ccl2Sigma i (ccl2Sigma j r) :=
  fun i j hij r ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases r <;> first | exact absurd rfl hij | rfl

private lemma ideal_span_two_complex {p q : ℕ} (hpq : p + q = 2)
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    {t e₂ : ComplexCl p q} (ht_idem : IsIdempotentElem t)
    (ht_tr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) t =
      (2 : ℂ)⁻¹ ^ 1)
    (ht_mat : ρ t = matE 0 0) (he2t_mat : ρ (e₂ * t) = matE 1 0) :
    let B : Fin 2 → ComplexCl p q := ![t, e₂ * t]
    LinearIndependent ℂ B ∧
      Submodule.span ℂ (Set.range B) =
        (Ideal.span {t} : Ideal (ComplexCl p q)).restrictScalars ℂ ∧
      (Ideal.span (Set.range B) : Ideal (ComplexCl p q)) = Ideal.span {t} := by
  intro B
  have hmem : ∀ i : Fin 2, B i ∈ (Ideal.span {t} : Ideal (ComplexCl p q)) := fun i ↦ by
    fin_cases i
    · exact Ideal.subset_span rfl
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hli : LinearIndependent ℂ B := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hmat := congrArg ρ hg
    rw [map_sum, map_zero, Fin.sum_univ_two] at hmat
    simp only [map_smul, B, Matrix.cons_val_zero, Matrix.cons_val_one, ht_mat, he2t_mat] at hmat
    have h0 := congrFun (congrFun hmat 0) 0
    have h1 := congrFun (congrFun hmat 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, matE_apply, Matrix.zero_apply,
      smul_eq_mul] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hdim : Module.finrank ℂ (Ideal.span {t} : Ideal (ComplexCl p q)) = 2 := by
    simpa [hpq] using finrank_span_complexCl_of_scalarTrace (p := p) (q := q) (k := 1) (by omega)
      ht_idem ht_tr
  have hid : (Ideal.span (Set.range B) : Ideal (ComplexCl p q)) = Ideal.span {t} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmem i
    · rw [Ideal.span_le]
      rintro _ rfl
      exact Ideal.subset_span ⟨0, rfl⟩
  exact ⟨hli, ideal_span_eq_of_linearIndependent t B hmem hli hdim, hid⟩

private lemma spinor_two_complex_mat {p q : ℕ}
    (ρ : ComplexCl p q ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) {t e₂ : ComplexCl p q}
    (ht : ρ t = matE 0 0) (he2t : ρ (e₂ * t) = matE 1 0) (s : Fin 2 → ℂ) :
    ρ ((s 0 • 1 + s 1 • e₂) * t) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + s 1 • matE 1 0 ∧
      ρ ((s 0 • 1 + s 1 • e₂) * t) = colMat 0 s := by
  have h1 : ρ ((s 0 • 1 + s 1 • e₂) * t) =
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + s 1 • matE 1 0 := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_add, map_smul, map_smul, ht, he2t]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]

/-! ### $Cl_{2,0}[\mathbb{C}(2)]$ (Table X, column 1 + Row 2 & Row 7 Errata) -/

/-- Row 1: primitive idempotent $t = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{2,0}(\mathbb{C})$. -/
noncomputable def ccl20T : ComplexCl 2 0 := involutionFactor (complexGen 2 0 0) true

/-- Definitional unfolding of `ccl20T`. -/
theorem ccl20T_def : ccl20T = involutionFactor (complexGen 2 0 0) true := by rfl

/-- Explicit multivector expansion $t = \frac{1}{2}(1 + \mathbf{e}_1)$ in
$Cl_{2,0}(\mathbb{C})$. -/
theorem ccl20T_expansion : ccl20T = (2⁻¹ : ℂ) • (1 + complexGen 2 0 0) := by
  rw [ccl20T_def, involutionFactor_true, invOf_two_complexCl, Algebra.smul_def]

/-- `ccl20T` is an idempotent in $Cl_{2,0}(\mathbb{C})$. -/
theorem isIdempotentElem_ccl20T : IsIdempotentElem ccl20T := by
  rw [ccl20T_def]
  apply isIdempotentElem_involutionFactor
  rw [complexGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), Complex.ofReal_one,
    map_one]

private noncomputable def ccl20Coeff : Fin 2 → Fin 2 → ℂ := ![![1, -1], ![1, 1]]

/-- Row 4 complex $2 \times 2$ generator matrices $\hat{e}_1, \hat{e}_2$ of
$Cl_{2,0}(\mathbb{C})$. -/
noncomputable def ccl20GenMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i ↦ monoMat (ccl2Sigma i) (ccl20Coeff i)

/-- Explicit row-monomial matrix definition of `ccl20GenMat`. -/
theorem ccl20GenMat_def :
    ccl20GenMat = ![monoMat ![0, 1] ![1, -1], monoMat ![1, 0] ![1, 1]] := by
  funext i; fin_cases i <;> rfl

private lemma ccl20_hsq : ∀ i r, ccl20Coeff i r * ccl20Coeff i (ccl2Sigma i r) =
    (TauCeti.realCliffordWeight 2 0 i : ℂ) := fun i r ↦ by
  have hw : TauCeti.realCliffordWeight 2 0 i = 1 := TauCeti.realCliffordWeight_of_lt (by omega)
  rw [hw, Complex.ofReal_one]
  fin_cases i <;> fin_cases r <;> simp [ccl2Sigma, ccl20Coeff]

private lemma ccl20_hanti : ∀ i j, i ≠ j → ∀ r,
    ccl20Coeff i r * ccl20Coeff j (ccl2Sigma i r) +
      ccl20Coeff j r * ccl20Coeff i (ccl2Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [ccl2Sigma, ccl20Coeff])

private lemma ccl20_hadj : ∀ i r,
    star (ccl20Coeff i (ccl2Sigma i r)) =
      (TauCeti.realCliffordWeight 2 0 i : ℂ) • ccl20Coeff i r := fun i r ↦ by
  have hw : TauCeti.realCliffordWeight 2 0 i = 1 := TauCeti.realCliffordWeight_of_lt (by omega)
  rw [hw, Complex.ofReal_one, one_smul]
  fin_cases i <;> fin_cases r <;> simp [ccl2Sigma, ccl20Coeff]

private noncomputable def ccl20Lift : ComplexCl 2 0 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenLiftComplex ccl2Sigma ccl20Coeff ccl2_hinv ccl20_hsq ccl2_hcomm ccl20_hanti

private lemma ccl20Lift_gen (i : Fin 2) :
    ccl20Lift (complexGen 2 0 i) = monoMat (ccl2Sigma i) (ccl20Coeff i) :=
  monoGenLiftComplex_gen (p := 2) (q := 0) ccl2Sigma ccl20Coeff ccl2_hinv ccl20_hsq ccl2_hcomm
    ccl20_hanti i

private lemma ccl20Lift_ccl20T : ccl20Lift ccl20T = matE 0 0 := by
  rw [ccl20T_expansion, map_smul, map_add, map_one, ccl20Lift_gen]
  ext r c; fin_cases r <;> fin_cases c <;> simp [ccl2Sigma, ccl20Coeff, matE_apply]; norm_num

private lemma ccl20Lift_e2T : ccl20Lift (complexGen 2 0 1 * ccl20T) = matE 1 0 := by
  rw [map_mul, ccl20Lift_gen, ccl20Lift_ccl20T]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, ccl2Sigma, ccl20Coeff, matE_apply]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$Cl_{2,0}(\mathbb{C}) \simeq_{\mathbb{C}} M_2(\mathbb{C})$. -/
noncomputable def ccl20AlgEquiv : ComplexCl 2 0 ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenEquivComplex (p := 2) (q := 0) (d := 2) 0 ccl2Sigma ccl20Coeff ccl2_hinv ccl20_hsq
    ccl2_hcomm ccl20_hanti ccl20_hadj (by decide)
    (colSpan_of_basis_complex 0 ccl20Lift ![ccl20T, complexGen 2 0 1 * ccl20T] fun i ↦ by
      fin_cases i
      · exact ccl20Lift_ccl20T.trans (matE_eq_colMat 0 0)
      · exact ccl20Lift_e2T.trans (matE_eq_colMat 1 0))

private lemma ccl20AlgEquiv_apply_eq (x : ComplexCl 2 0) : ccl20AlgEquiv x = ccl20Lift x :=
  monoGenEquivComplex_apply (p := 2) (q := 0) (d := 2) 0 ccl2Sigma ccl20Coeff ccl2_hinv ccl20_hsq
    ccl2_hcomm ccl20_hanti ccl20_hadj (by decide) _ x

/-- Generator images under `ccl20AlgEquiv` match `ccl20GenMat`. -/
theorem ccl20AlgEquiv_genMat (i : Fin 2) :
    ccl20AlgEquiv (complexGen 2 0 i) = ccl20GenMat i := by
  rw [ccl20AlgEquiv_apply_eq, ccl20Lift_gen]; rfl

/-- Row 4 generator matrices for $Cl_{2,0}(\mathbb{C})$:
$\mathbf{e}_1 \mapsto E_{11} - E_{22}$, $\mathbf{e}_2 \mapsto E_{12} + E_{21}$. -/
theorem ccl20AlgEquiv_gen :
    ccl20AlgEquiv (complexGen 2 0 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) - matE 1 1 ∧
      ccl20AlgEquiv (complexGen 2 0 1) = (matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ccl20AlgEquiv_apply_eq, ccl20Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;> simp [ccl2Sigma, ccl20Coeff, matE_apply]

/-- Image of `ccl20T` under `ccl20AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl20AlgEquiv_ccl20T : ccl20AlgEquiv ccl20T = matE 0 0 := by
  rw [ccl20AlgEquiv_apply_eq, ccl20Lift_ccl20T]

/-- Row 1: `ccl20T` is a primitive idempotent in $Cl_{2,0}(\mathbb{C})$. -/
theorem isPrimitiveIdempotent_ccl20T : TauCeti.IsPrimitiveIdempotent ccl20T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl20AlgEquiv ccl20AlgEquiv_ccl20T

/-- Row 2: ring isomorphism identifying the corner ring $t Cl_{2,0}(\mathbb{C}) t$ with
$\mathbb{C}$. -/
noncomputable def ccl20CornerRingEquiv : isIdempotentElem_ccl20T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl20AlgEquiv.toRingEquiv isIdempotentElem_ccl20T
    ccl20AlgEquiv_ccl20T

/-- Evaluation of `ccl20CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl20CornerRingEquiv_apply (x : isIdempotentElem_ccl20T.Corner) :
    ccl20CornerRingEquiv x = ccl20AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl20AlgEquiv.toRingEquiv isIdempotentElem_ccl20T
    ccl20AlgEquiv_ccl20T x

/-- Row 2 (sharp repair): $t \cdot 1 \cdot t = t \mapsto E_{11}$ in $Cl_{2,0}(\mathbb{C})$. -/
theorem ccl20_corner_basis :
    ccl20T * 1 * ccl20T = ccl20T ∧ ccl20AlgEquiv (ccl20T * 1 * ccl20T) = matE 0 0 := by
  have h1 : ccl20T * 1 * ccl20T = ccl20T := by rw [mul_one, isIdempotentElem_ccl20T.eq]
  exact ⟨h1, by rw [h1, ccl20AlgEquiv_ccl20T]⟩

/-- Erratum (`complexSpinorTablesEven.tex` line 19, $Cl_{2,0}$ Row 2): the printed corner entry
$\frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$ differs from $t \cdot 1 \cdot t =
\frac{1}{2}(1 + \mathbf{e}_1)$ and is not even idempotent. -/
theorem ccl20_row2_erratum_counterexample :
    let printed : ComplexCl 2 0 := (2⁻¹ : ℂ) • (1 + Complex.I • complexGen 2 0 0)
    printed ≠ ccl20T * 1 * ccl20T ∧ ¬ IsIdempotentElem printed := by
  intro printed
  have h00 : ccl20AlgEquiv printed 0 0 = (2⁻¹ : ℂ) * (1 + Complex.I) := by
    rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
    simp [matE_apply]
  refine ⟨fun h ↦ ?_, fun hidem ↦ ?_⟩
  · have heq := congrArg (fun x ↦ ccl20AlgEquiv x 0 0) h
    rw [ccl20_corner_basis.2, h00] at heq
    have him := congrArg Complex.im heq
    simp [matE_apply] at him
  · have hsq := congrArg (fun x ↦ ccl20AlgEquiv x 0 0) hidem.eq
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at hsq
    have h01 : ccl20AlgEquiv printed 0 1 = 0 := by
      rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
      simp [matE_apply]
    have h10 : ccl20AlgEquiv printed 1 0 = 0 := by
      rw [map_smul, map_add, map_one, map_smul, ccl20AlgEquiv_gen.1]
      simp [matE_apply]
    rw [h00, h01, h10, mul_zero, add_zero] at hsq
    have hre := congrArg Complex.re hsq
    simp at hre

/-- Row 3: 2-element complex basis `![ccl20T, complexGen 2 0 1 * ccl20T]` of the minimal left
ideal $Cl_{2,0}(\mathbb{C}) t$. -/
noncomputable def ccl20IdealBasis : Fin 2 → ComplexCl 2 0 :=
  ![ccl20T, complexGen 2 0 1 * ccl20T]

/-- Definitional unfolding of `ccl20IdealBasis`. -/
theorem ccl20IdealBasis_def :
    ccl20IdealBasis = ![ccl20T, complexGen 2 0 1 * ccl20T] := by rfl

private lemma ccl20_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 0).baseChange ℂ) ccl20T =
      (2 : ℂ)⁻¹ ^ 1 := by
  rw [ccl20T_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 2 0 {0}),
    scalarTrace_involutionFactor_complex (p := 2) (q := 0) 1 (by decide) true, pow_one]

/-- Row 3: `ccl20IdealBasis` is a $\mathbb{C}$-basis spanning the minimal left ideal
`Ideal.span {ccl20T}`. -/
theorem ccl20_ideal_span :
    LinearIndependent ℂ ccl20IdealBasis ∧
      Submodule.span ℂ (Set.range ccl20IdealBasis) =
        (Ideal.span {ccl20T} : Ideal (ComplexCl 2 0)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl20IdealBasis) : Ideal (ComplexCl 2 0)) = Ideal.span {ccl20T} := by
  simpa [ccl20IdealBasis_def] using
    ideal_span_two_complex (by decide) ccl20AlgEquiv isIdempotentElem_ccl20T ccl20_scalarTrace_T
      ccl20AlgEquiv_ccl20T (by rw [ccl20AlgEquiv_apply_eq, ccl20Lift_e2T])

/-- Row 5: general complex algebraic spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) t$ in
$Cl_{2,0}(\mathbb{C})$. -/
noncomputable def ccl20Spinor (s : Fin 2 → ℂ) : ComplexCl 2 0 :=
  (s 0 • 1 + s 1 • complexGen 2 0 1) * ccl20T

/-- Definitional unfolding of `ccl20Spinor`. -/
theorem ccl20Spinor_def (s : Fin 2 → ℂ) :
    ccl20Spinor s = (s 0 • 1 + s 1 • complexGen 2 0 1) * ccl20T := by rfl

/-- Row 6: matrix representation $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$ of `ccl20Spinor s`. -/
theorem ccl20AlgEquiv_spinor (s : Fin 2 → ℂ) :
    ccl20AlgEquiv (ccl20Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + s 1 • matE 1 0 ∧
      ccl20AlgEquiv (ccl20Spinor s) = colMat 0 s :=
  spinor_two_complex_mat ccl20AlgEquiv ccl20AlgEquiv_ccl20T
    (by rw [ccl20AlgEquiv_apply_eq, ccl20Lift_e2T]) s

/-- Row 7 (sharp repair): squared Hermitian spinor norm in $Cl_{2,0}(\mathbb{C})$:
$\langle \widetilde{\Psi}^* \Psi \rangle_0 = \frac{1}{2}(|s_1|^2 + |s_2|^2)$. -/
theorem ccl20Spinor_normSq (s : Fin 2 → ℂ) :
    complexSpinorNormSq 2 0 (ccl20Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 0).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 2 0)
            (CliffordAlgebra.reverse (ccl20Spinor s)) * ccl20Spinor s) ∧
      complexSpinorNormSq 2 0 (ccl20Spinor s) =
        (2⁻¹ : ℂ) * (Complex.normSq (s 0) + Complex.normSq (s 1)) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_negBlade_reverse (p := 2) (q := 0) Even.zero (ccl20Spinor s)
    rw [negIndexFinset_zero, complexBlade_empty, one_mul, mul_one] at hdag
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin (2 + 0),
        (ccl20AlgEquiv.toAlgHom (complexGen 2 0 i))ᴴ =
          (TauCeti.realCliffordWeight 2 0 i : ℂ) •
            ccl20AlgEquiv.toAlgHom (complexGen 2 0 i) := fun i ↦ by
      change (ccl20AlgEquiv (complexGen 2 0 i))ᴴ =
        (TauCeti.realCliffordWeight 2 0 i : ℂ) • ccl20AlgEquiv (complexGen 2 0 i)
      rw [ccl20AlgEquiv_apply_eq, ccl20Lift_gen]
      exact monoMat_conjTranspose_eq (ccl2_hinv i) (ccl20_hadj i)
    have htr := (complexSpinorNormSq_eq_two_inv_pow_mul_trace ccl20AlgEquiv.toAlgHom
      ccl20AlgEquiv.injective hadj ccl20AlgEquiv_ccl20T ccl20_scalarTrace_T
      (ccl20AlgEquiv_spinor s).2).1
    simpa [pow_one, Fin.sum_univ_two, Complex.ofReal_add] using htr

/-- Erratum (`complexSpinorTablesEven.tex` line 87, $Cl_{2,0}$ Row 7): the printed formula
$\langle \widetilde{\Psi} \Psi \rangle_0$ omits scalar complex conjugation $*$; at
$s = (\mathrm{i}, 0)$, $\langle \widetilde{\Psi} \Psi \rangle_0 = -1/2 \neq 1/2$. -/
theorem ccl20_row7_erratum_counterexample :
    let s : Fin 2 → ℂ := ![Complex.I, 0]
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 0).baseChange ℂ)
        (CliffordAlgebra.reverse (ccl20Spinor s) * ccl20Spinor s) = -(2⁻¹ : ℂ) ∧
      CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 0).baseChange ℂ)
          (CliffordAlgebra.reverse (ccl20Spinor s) * ccl20Spinor s) ≠
        (2⁻¹ : ℂ) * (Complex.normSq (s 0) + Complex.normSq (s 1)) := by
  intro s
  have hspin : ccl20Spinor s = Complex.I • ccl20T := by
    simp [ccl20Spinor_def, s]
  have hrevT : CliffordAlgebra.reverse ccl20T = ccl20T := by
    rw [ccl20T_expansion, map_smul, map_add, CliffordAlgebra.reverse.map_one, complexGen_def,
      CliffordAlgebra.reverse_ι]
  have hmul : CliffordAlgebra.reverse (ccl20Spinor s) * ccl20Spinor s = -ccl20T := by
    rw [hspin, LinearMap.map_smul, hrevT, smul_mul_smul_comm, Complex.I_mul_I,
      isIdempotentElem_ccl20T.eq, neg_one_smul]
  have htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 2 0).baseChange ℂ)
      (CliffordAlgebra.reverse (ccl20Spinor s) * ccl20Spinor s) = -(2⁻¹ : ℂ) := by
    rw [hmul, map_neg, ccl20_scalarTrace_T, pow_one]
  refine ⟨htr, ?_⟩
  rw [htr]
  simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_I, Complex.normSq_zero,
    Complex.ofReal_one, ne_eq]
  norm_num

/-! ### $Cl_{1,1}[\mathbb{C}(2)]$ (Table X, column 2 + Row 7 Erratum) -/

/-- Row 1: primitive idempotent $t = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,1}(\mathbb{C})$. -/
noncomputable def ccl11T : ComplexCl 1 1 := involutionFactor (complexGen 1 1 0) true

/-- Definitional unfolding of `ccl11T`. -/
theorem ccl11T_def : ccl11T = involutionFactor (complexGen 1 1 0) true := by rfl

/-- Explicit multivector expansion $t = \frac{1}{2}(1 + \mathbf{e}_1)$ in
$Cl_{1,1}(\mathbb{C})$. -/
theorem ccl11T_expansion : ccl11T = (2⁻¹ : ℂ) • (1 + complexGen 1 1 0) := by
  rw [ccl11T_def, involutionFactor_true, invOf_two_complexCl, Algebra.smul_def]

/-- `ccl11T` is an idempotent in $Cl_{1,1}(\mathbb{C})$. -/
theorem isIdempotentElem_ccl11T : IsIdempotentElem ccl11T := by
  rw [ccl11T_def]
  apply isIdempotentElem_involutionFactor
  rw [complexGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), Complex.ofReal_one,
    map_one]

private noncomputable def ccl11Coeff : Fin 2 → Fin 2 → ℂ := ![![1, -1], ![-1, 1]]

/-- Row 4 complex $2 \times 2$ generator matrices $\hat{e}_1, \hat{e}_2$ of
$Cl_{1,1}(\mathbb{C})$. -/
noncomputable def ccl11GenMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i ↦ monoMat (ccl2Sigma i) (ccl11Coeff i)

/-- Explicit row-monomial matrix definition of `ccl11GenMat`. -/
theorem ccl11GenMat_def :
    ccl11GenMat = ![monoMat ![0, 1] ![1, -1], monoMat ![1, 0] ![-1, 1]] := by
  funext i; fin_cases i <;> rfl

private lemma ccl11_hsq : ∀ i r, ccl11Coeff i r * ccl11Coeff i (ccl2Sigma i r) =
    (TauCeti.realCliffordWeight 1 1 i : ℂ) := fun i r ↦ by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide), Complex.ofReal_one]
    fin_cases r <;> simp [ccl2Sigma, ccl11Coeff]
  · rw [TauCeti.realCliffordWeight_of_le (by decide), Complex.ofReal_neg, Complex.ofReal_one]
    fin_cases r <;> simp [ccl2Sigma, ccl11Coeff]

private lemma ccl11_hanti : ∀ i j, i ≠ j → ∀ r,
    ccl11Coeff i r * ccl11Coeff j (ccl2Sigma i r) +
      ccl11Coeff j r * ccl11Coeff i (ccl2Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [ccl2Sigma, ccl11Coeff])

private lemma ccl11_hadj : ∀ i r,
    star (ccl11Coeff i (ccl2Sigma i r)) =
      (TauCeti.realCliffordWeight 1 1 i : ℂ) • ccl11Coeff i r := fun i r ↦ by
  fin_cases i
  · rw [TauCeti.realCliffordWeight_of_lt (by decide), Complex.ofReal_one, one_smul]
    fin_cases r <;> simp [ccl2Sigma, ccl11Coeff]
  · rw [TauCeti.realCliffordWeight_of_le (by decide), Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul]
    fin_cases r <;> simp [ccl2Sigma, ccl11Coeff]

private noncomputable def ccl11Lift : ComplexCl 1 1 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenLiftComplex ccl2Sigma ccl11Coeff ccl2_hinv ccl11_hsq ccl2_hcomm ccl11_hanti

private lemma ccl11Lift_gen (i : Fin 2) :
    ccl11Lift (complexGen 1 1 i) = monoMat (ccl2Sigma i) (ccl11Coeff i) :=
  monoGenLiftComplex_gen (p := 1) (q := 1) ccl2Sigma ccl11Coeff ccl2_hinv ccl11_hsq ccl2_hcomm
    ccl11_hanti i

private lemma ccl11Lift_ccl11T : ccl11Lift ccl11T = matE 0 0 := by
  rw [ccl11T_expansion, map_smul, map_add, map_one, ccl11Lift_gen]
  ext r c; fin_cases r <;> fin_cases c <;> simp [ccl2Sigma, ccl11Coeff, matE_apply]; norm_num

private lemma ccl11Lift_e2T : ccl11Lift (complexGen 1 1 1 * ccl11T) = matE 1 0 := by
  rw [map_mul, ccl11Lift_gen, ccl11Lift_ccl11T]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, ccl2Sigma, ccl11Coeff, matE_apply]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$Cl_{1,1}(\mathbb{C}) \simeq_{\mathbb{C}} M_2(\mathbb{C})$. -/
noncomputable def ccl11AlgEquiv : ComplexCl 1 1 ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenEquivComplex (p := 1) (q := 1) (d := 2) 0 ccl2Sigma ccl11Coeff ccl2_hinv ccl11_hsq
    ccl2_hcomm ccl11_hanti ccl11_hadj (by decide)
    (colSpan_of_basis_complex 0 ccl11Lift ![ccl11T, complexGen 1 1 1 * ccl11T] fun i ↦ by
      fin_cases i
      · exact ccl11Lift_ccl11T.trans (matE_eq_colMat 0 0)
      · exact ccl11Lift_e2T.trans (matE_eq_colMat 1 0))

private lemma ccl11AlgEquiv_apply_eq (x : ComplexCl 1 1) : ccl11AlgEquiv x = ccl11Lift x :=
  monoGenEquivComplex_apply (p := 1) (q := 1) (d := 2) 0 ccl2Sigma ccl11Coeff ccl2_hinv ccl11_hsq
    ccl2_hcomm ccl11_hanti ccl11_hadj (by decide) _ x

/-- Generator images under `ccl11AlgEquiv` match `ccl11GenMat`. -/
theorem ccl11AlgEquiv_genMat (i : Fin 2) :
    ccl11AlgEquiv (complexGen 1 1 i) = ccl11GenMat i := by
  rw [ccl11AlgEquiv_apply_eq, ccl11Lift_gen]; rfl

/-- Row 4 generator matrices for $Cl_{1,1}(\mathbb{C})$:
$\mathbf{e}_1 \mapsto E_{11} - E_{22}$, $\mathbf{e}_2 \mapsto -E_{12} + E_{21}$. -/
theorem ccl11AlgEquiv_gen :
    ccl11AlgEquiv (complexGen 1 1 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) - matE 1 1 ∧
      ccl11AlgEquiv (complexGen 1 1 1) = -(matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ccl11AlgEquiv_apply_eq, ccl11Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;> simp [ccl2Sigma, ccl11Coeff, matE_apply]

/-- Image of `ccl11T` under `ccl11AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl11AlgEquiv_ccl11T : ccl11AlgEquiv ccl11T = matE 0 0 := by
  rw [ccl11AlgEquiv_apply_eq, ccl11Lift_ccl11T]

/-- Row 1: `ccl11T` is a primitive idempotent in $Cl_{1,1}(\mathbb{C})$. -/
theorem isPrimitiveIdempotent_ccl11T : TauCeti.IsPrimitiveIdempotent ccl11T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl11AlgEquiv ccl11AlgEquiv_ccl11T

/-- Row 2: ring isomorphism identifying the corner ring $t Cl_{1,1}(\mathbb{C}) t$ with
$\mathbb{C}$. -/
noncomputable def ccl11CornerRingEquiv : isIdempotentElem_ccl11T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl11AlgEquiv.toRingEquiv isIdempotentElem_ccl11T
    ccl11AlgEquiv_ccl11T

/-- Evaluation of `ccl11CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl11CornerRingEquiv_apply (x : isIdempotentElem_ccl11T.Corner) :
    ccl11CornerRingEquiv x = ccl11AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl11AlgEquiv.toRingEquiv isIdempotentElem_ccl11T
    ccl11AlgEquiv_ccl11T x

/-- Row 2: $t \cdot 1 \cdot t = t \mapsto E_{11}$ in $Cl_{1,1}(\mathbb{C})$. -/
theorem ccl11_corner_basis :
    ccl11T * 1 * ccl11T = ccl11T ∧ ccl11AlgEquiv (ccl11T * 1 * ccl11T) = matE 0 0 := by
  have h1 : ccl11T * 1 * ccl11T = ccl11T := by rw [mul_one, isIdempotentElem_ccl11T.eq]
  exact ⟨h1, by rw [h1, ccl11AlgEquiv_ccl11T]⟩

/-- Row 3: 2-element complex basis `![ccl11T, complexGen 1 1 1 * ccl11T]` of the minimal left
ideal $Cl_{1,1}(\mathbb{C}) t$. -/
noncomputable def ccl11IdealBasis : Fin 2 → ComplexCl 1 1 :=
  ![ccl11T, complexGen 1 1 1 * ccl11T]

/-- Definitional unfolding of `ccl11IdealBasis`. -/
theorem ccl11IdealBasis_def :
    ccl11IdealBasis = ![ccl11T, complexGen 1 1 1 * ccl11T] := by rfl

private lemma ccl11_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 1).baseChange ℂ) ccl11T =
      (2 : ℂ)⁻¹ ^ 1 := by
  rw [ccl11T_def, ← complexBlade_singleton, ← one_smul ℂ (complexBlade 1 1 {0}),
    scalarTrace_involutionFactor_complex (p := 1) (q := 1) 1 (by decide) true, pow_one]

/-- Row 3: `ccl11IdealBasis` is a $\mathbb{C}$-basis spanning the minimal left ideal
`Ideal.span {ccl11T}`. -/
theorem ccl11_ideal_span :
    LinearIndependent ℂ ccl11IdealBasis ∧
      Submodule.span ℂ (Set.range ccl11IdealBasis) =
        (Ideal.span {ccl11T} : Ideal (ComplexCl 1 1)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl11IdealBasis) : Ideal (ComplexCl 1 1)) = Ideal.span {ccl11T} := by
  simpa [ccl11IdealBasis_def] using
    ideal_span_two_complex (p := 1) (q := 1) (by decide) ccl11AlgEquiv isIdempotentElem_ccl11T
      ccl11_scalarTrace_T ccl11AlgEquiv_ccl11T (by rw [ccl11AlgEquiv_apply_eq, ccl11Lift_e2T])

/-- Row 5: general complex algebraic spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) t$ in
$Cl_{1,1}(\mathbb{C})$. -/
noncomputable def ccl11Spinor (s : Fin 2 → ℂ) : ComplexCl 1 1 :=
  (s 0 • 1 + s 1 • complexGen 1 1 1) * ccl11T

/-- Definitional unfolding of `ccl11Spinor`. -/
theorem ccl11Spinor_def (s : Fin 2 → ℂ) :
    ccl11Spinor s = (s 0 • 1 + s 1 • complexGen 1 1 1) * ccl11T := by rfl

/-- Row 6: matrix representation $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$ of `ccl11Spinor s`. -/
theorem ccl11AlgEquiv_spinor (s : Fin 2 → ℂ) :
    ccl11AlgEquiv (ccl11Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + s 1 • matE 1 0 ∧
      ccl11AlgEquiv (ccl11Spinor s) = colMat 0 s :=
  spinor_two_complex_mat ccl11AlgEquiv ccl11AlgEquiv_ccl11T
    (by rw [ccl11AlgEquiv_apply_eq, ccl11Lift_e2T]) s

/-- Row 7 (sharp repair): squared Hermitian spinor norm in $Cl_{1,1}(\mathbb{C})$:
$\langle \mathbf{e}_1 \widetilde{\Psi}^* \mathbf{e}_1 \Psi \rangle_0 =
\frac{1}{2}(|s_1|^2 + |s_2|^2)$. -/
theorem ccl11Spinor_normSq (s : Fin 2 → ℂ) :
    complexSpinorNormSq 1 1 (ccl11Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 1).baseChange ℂ)
          (complexGen 1 1 0 *
            CliffordAlgebra.complexConj (TauCeti.realCliffordForm 1 1)
              (CliffordAlgebra.reverse (ccl11Spinor s)) *
            complexGen 1 1 0 * ccl11Spinor s) ∧
      complexSpinorNormSq 1 1 (ccl11Spinor s) =
        (2⁻¹ : ℂ) * (Complex.normSq (s 0) + Complex.normSq (s 1)) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_reverse (p := 1) (q := 1) odd_one (ccl11Spinor s)
    rw [posIndexFinset_one, complexBlade_singleton] at hdag
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin (1 + 1),
        (ccl11AlgEquiv.toAlgHom (complexGen 1 1 i))ᴴ =
          (TauCeti.realCliffordWeight 1 1 i : ℂ) •
            ccl11AlgEquiv.toAlgHom (complexGen 1 1 i) := fun i ↦ by
      change (ccl11AlgEquiv (complexGen 1 1 i))ᴴ =
        (TauCeti.realCliffordWeight 1 1 i : ℂ) • ccl11AlgEquiv (complexGen 1 1 i)
      rw [ccl11AlgEquiv_apply_eq, ccl11Lift_gen]
      exact monoMat_conjTranspose_eq (ccl2_hinv i) (ccl11_hadj i)
    have htr := (complexSpinorNormSq_eq_two_inv_pow_mul_trace ccl11AlgEquiv.toAlgHom
      ccl11AlgEquiv.injective hadj ccl11AlgEquiv_ccl11T ccl11_scalarTrace_T
      (ccl11AlgEquiv_spinor s).2).1
    simpa [pow_one, Fin.sum_univ_two, Complex.ofReal_add] using htr

/-- Erratum (`complexSpinorTablesEven.tex` line 93, $Cl_{1,1}$ Row 7): the printed formula
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0$ omits scalar complex
conjugation $*$; at $s = (\mathrm{i}, 0)$,
$\langle \mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi \rangle_0 = -1/2 \neq 1/2$. -/
theorem ccl11_row7_erratum_counterexample :
    let s : Fin 2 → ℂ := ![Complex.I, 0]
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 1).baseChange ℂ)
        (complexGen 1 1 0 * CliffordAlgebra.reverse (ccl11Spinor s) * complexGen 1 1 0 *
          ccl11Spinor s) = -(2⁻¹ : ℂ) ∧
      CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 1).baseChange ℂ)
          (complexGen 1 1 0 * CliffordAlgebra.reverse (ccl11Spinor s) * complexGen 1 1 0 *
            ccl11Spinor s) ≠
        (2⁻¹ : ℂ) * (Complex.normSq (s 0) + Complex.normSq (s 1)) := by
  intro s
  have hspin : ccl11Spinor s = Complex.I • ccl11T := by
    simp [ccl11Spinor_def, s]
  have hrevT : CliffordAlgebra.reverse ccl11T = ccl11T := by
    rw [ccl11T_expansion, map_smul, map_add, CliffordAlgebra.reverse.map_one, complexGen_def,
      CliffordAlgebra.reverse_ι]
  have he1Te1 : complexGen 1 1 0 * ccl11T * complexGen 1 1 0 = ccl11T := by
    apply ccl11AlgEquiv.injective
    rw [map_mul, map_mul, ccl11AlgEquiv_ccl11T, ccl11AlgEquiv_gen.1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  have hmul : complexGen 1 1 0 * CliffordAlgebra.reverse (ccl11Spinor s) * complexGen 1 1 0 *
      ccl11Spinor s = -ccl11T := by
    rw [hspin, LinearMap.map_smul, hrevT]
    simp only [mul_smul_comm, smul_mul_assoc, he1Te1, smul_smul, Complex.I_mul_I,
      isIdempotentElem_ccl11T.eq, neg_one_smul]
  have htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 1 1).baseChange ℂ)
      (complexGen 1 1 0 * CliffordAlgebra.reverse (ccl11Spinor s) * complexGen 1 1 0 *
        ccl11Spinor s) = -(2⁻¹ : ℂ) := by
    rw [hmul, map_neg, ccl11_scalarTrace_T, pow_one]
  refine ⟨htr, ?_⟩
  rw [htr]
  simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_I, Complex.normSq_zero,
    Complex.ofReal_one, ne_eq]
  norm_num

/-! ### $Cl_{0,2}[\mathbb{C}(2)]$ (Table X, column 3) -/

/-- Row 1: primitive idempotent $t = \frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$ in
$Cl_{0,2}(\mathbb{C})$. -/
noncomputable def ccl02T : ComplexCl 0 2 := involutionFactor (Complex.I • complexGen 0 2 0) true

/-- Definitional unfolding of `ccl02T`. -/
theorem ccl02T_def : ccl02T = involutionFactor (Complex.I • complexGen 0 2 0) true := by rfl

/-- Explicit multivector expansion $t = \frac{1}{2}(1 + \mathrm{i}\mathbf{e}_1)$ in
$Cl_{0,2}(\mathbb{C})$. -/
theorem ccl02T_expansion : ccl02T = (2⁻¹ : ℂ) • (1 + Complex.I • complexGen 0 2 0) := by
  rw [ccl02T_def, involutionFactor_true, invOf_two_complexCl, ← Algebra.smul_def]

/-- `ccl02T` is an idempotent in $Cl_{0,2}(\mathbb{C})$. -/
theorem isIdempotentElem_ccl02T : IsIdempotentElem ccl02T := by
  rw [ccl02T_def]
  apply isIdempotentElem_involutionFactor
  rw [smul_mul_smul_comm, Complex.I_mul_I, complexGen_mul_self,
    TauCeti.realCliffordWeight_of_le (by decide), Complex.ofReal_neg, Complex.ofReal_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  norm_num

private noncomputable def ccl02Coeff : Fin 2 → Fin 2 → ℂ :=
  ![![-Complex.I, Complex.I], ![-1, 1]]

/-- Row 4 complex $2 \times 2$ generator matrices $\hat{e}_1, \hat{e}_2$ of
$Cl_{0,2}(\mathbb{C})$. -/
noncomputable def ccl02GenMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i ↦ monoMat (ccl2Sigma i) (ccl02Coeff i)

/-- Explicit row-monomial matrix definition of `ccl02GenMat`. -/
theorem ccl02GenMat_def :
    ccl02GenMat =
      ![monoMat ![0, 1] ![-Complex.I, Complex.I], monoMat ![1, 0] ![-1, 1]] := by
  funext i; fin_cases i <;> rfl

private lemma ccl02_hsq : ∀ i r, ccl02Coeff i r * ccl02Coeff i (ccl2Sigma i r) =
    (TauCeti.realCliffordWeight 0 2 i : ℂ) := fun i r ↦ by
  have hw : TauCeti.realCliffordWeight 0 2 i = -1 := TauCeti.realCliffordWeight_of_le (by omega)
  rw [hw, Complex.ofReal_neg, Complex.ofReal_one]
  fin_cases i <;> fin_cases r <;> simp [ccl2Sigma, ccl02Coeff]

private lemma ccl02_hanti : ∀ i j, i ≠ j → ∀ r,
    ccl02Coeff i r * ccl02Coeff j (ccl2Sigma i r) +
      ccl02Coeff j r * ccl02Coeff i (ccl2Sigma j r) = 0 := fun i j hij r ↦ by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (fin_cases r <;> simp [ccl2Sigma, ccl02Coeff])

private lemma ccl02_hadj : ∀ i r,
    star (ccl02Coeff i (ccl2Sigma i r)) =
      (TauCeti.realCliffordWeight 0 2 i : ℂ) • ccl02Coeff i r := fun i r ↦ by
  have hw : TauCeti.realCliffordWeight 0 2 i = -1 := TauCeti.realCliffordWeight_of_le (by omega)
  rw [hw, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  fin_cases i <;> fin_cases r <;> simp [ccl2Sigma, ccl02Coeff]

private noncomputable def ccl02Lift : ComplexCl 0 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenLiftComplex ccl2Sigma ccl02Coeff ccl2_hinv ccl02_hsq ccl2_hcomm ccl02_hanti

private lemma ccl02Lift_gen (i : Fin 2) :
    ccl02Lift (complexGen 0 2 i) = monoMat (ccl2Sigma i) (ccl02Coeff i) :=
  monoGenLiftComplex_gen (p := 0) (q := 2) ccl2Sigma ccl02Coeff ccl2_hinv ccl02_hsq ccl2_hcomm
    ccl02_hanti i

private lemma ccl02Lift_ccl02T : ccl02Lift ccl02T = matE 0 0 := by
  rw [ccl02T_expansion, map_smul, map_add, map_one, map_smul, ccl02Lift_gen]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [ccl2Sigma, ccl02Coeff, matE_apply, Complex.I_mul_I]; norm_num

private lemma ccl02Lift_e2T : ccl02Lift (complexGen 0 2 1 * ccl02T) = matE 1 0 := by
  rw [map_mul, ccl02Lift_gen, ccl02Lift_ccl02T]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, ccl2Sigma, ccl02Coeff, matE_apply]

/-- Row 4: canonical $\mathbb{C}$-algebra isomorphism
$Cl_{0,2}(\mathbb{C}) \simeq_{\mathbb{C}} M_2(\mathbb{C})$. -/
noncomputable def ccl02AlgEquiv : ComplexCl 0 2 ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  monoGenEquivComplex (p := 0) (q := 2) (d := 2) 0 ccl2Sigma ccl02Coeff ccl2_hinv ccl02_hsq
    ccl2_hcomm ccl02_hanti ccl02_hadj (by decide)
    (colSpan_of_basis_complex 0 ccl02Lift ![ccl02T, complexGen 0 2 1 * ccl02T] fun i ↦ by
      fin_cases i
      · exact ccl02Lift_ccl02T.trans (matE_eq_colMat 0 0)
      · exact ccl02Lift_e2T.trans (matE_eq_colMat 1 0))

private lemma ccl02AlgEquiv_apply_eq (x : ComplexCl 0 2) : ccl02AlgEquiv x = ccl02Lift x :=
  monoGenEquivComplex_apply (p := 0) (q := 2) (d := 2) 0 ccl2Sigma ccl02Coeff ccl2_hinv ccl02_hsq
    ccl2_hcomm ccl02_hanti ccl02_hadj (by decide) _ x

/-- Generator images under `ccl02AlgEquiv` match `ccl02GenMat`. -/
theorem ccl02AlgEquiv_genMat (i : Fin 2) :
    ccl02AlgEquiv (complexGen 0 2 i) = ccl02GenMat i := by
  rw [ccl02AlgEquiv_apply_eq, ccl02Lift_gen]; rfl

/-- Row 4 generator matrices for $Cl_{0,2}(\mathbb{C})$:
$\mathbf{e}_1 \mapsto \mathrm{i}(-E_{11} + E_{22})$, $\mathbf{e}_2 \mapsto -E_{12} + E_{21}$. -/
theorem ccl02AlgEquiv_gen :
    ccl02AlgEquiv (complexGen 0 2 0) =
        Complex.I • (-(matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 1) ∧
      ccl02AlgEquiv (complexGen 0 2 1) = -(matE 0 1 : Matrix (Fin 2) (Fin 2) ℂ) + matE 1 0 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ccl02AlgEquiv_apply_eq, ccl02Lift_gen]
    ext r c; fin_cases r <;> fin_cases c <;> simp [ccl2Sigma, ccl02Coeff, matE_apply]

/-- Image of `ccl02T` under `ccl02AlgEquiv` is `matE 0 0`. -/
@[simp]
theorem ccl02AlgEquiv_ccl02T : ccl02AlgEquiv ccl02T = matE 0 0 := by
  rw [ccl02AlgEquiv_apply_eq, ccl02Lift_ccl02T]

/-- Row 1: `ccl02T` is a primitive idempotent in $Cl_{0,2}(\mathbb{C})$. -/
theorem isPrimitiveIdempotent_ccl02T : TauCeti.IsPrimitiveIdempotent ccl02T :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 ccl02AlgEquiv ccl02AlgEquiv_ccl02T

/-- Row 2: ring isomorphism identifying the corner ring $t Cl_{0,2}(\mathbb{C}) t$ with
$\mathbb{C}$. -/
noncomputable def ccl02CornerRingEquiv : isIdempotentElem_ccl02T.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 ccl02AlgEquiv.toRingEquiv isIdempotentElem_ccl02T
    ccl02AlgEquiv_ccl02T

/-- Evaluation of `ccl02CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem ccl02CornerRingEquiv_apply (x : isIdempotentElem_ccl02T.Corner) :
    ccl02CornerRingEquiv x = ccl02AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 ccl02AlgEquiv.toRingEquiv isIdempotentElem_ccl02T
    ccl02AlgEquiv_ccl02T x

/-- Row 2: $t \cdot 1 \cdot t = t \mapsto E_{11}$ in $Cl_{0,2}(\mathbb{C})$. -/
theorem ccl02_corner_basis :
    ccl02T * 1 * ccl02T = ccl02T ∧ ccl02AlgEquiv (ccl02T * 1 * ccl02T) = matE 0 0 := by
  have h1 : ccl02T * 1 * ccl02T = ccl02T := by rw [mul_one, isIdempotentElem_ccl02T.eq]
  exact ⟨h1, by rw [h1, ccl02AlgEquiv_ccl02T]⟩

/-- Row 3: 2-element complex basis `![ccl02T, complexGen 0 2 1 * ccl02T]` of the minimal left
ideal $Cl_{0,2}(\mathbb{C}) t$. -/
noncomputable def ccl02IdealBasis : Fin 2 → ComplexCl 0 2 :=
  ![ccl02T, complexGen 0 2 1 * ccl02T]

/-- Definitional unfolding of `ccl02IdealBasis`. -/
theorem ccl02IdealBasis_def :
    ccl02IdealBasis = ![ccl02T, complexGen 0 2 1 * ccl02T] := by rfl

private lemma ccl02_scalarTrace_T :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 0 2).baseChange ℂ) ccl02T =
      (2 : ℂ)⁻¹ ^ 1 := by
  rw [ccl02T_def, ← complexBlade_singleton,
    scalarTrace_involutionFactor_complex (p := 0) (q := 2) Complex.I (by decide) true, pow_one]

/-- Row 3: `ccl02IdealBasis` is a $\mathbb{C}$-basis spanning the minimal left ideal
`Ideal.span {ccl02T}`. -/
theorem ccl02_ideal_span :
    LinearIndependent ℂ ccl02IdealBasis ∧
      Submodule.span ℂ (Set.range ccl02IdealBasis) =
        (Ideal.span {ccl02T} : Ideal (ComplexCl 0 2)).restrictScalars ℂ ∧
      (Ideal.span (Set.range ccl02IdealBasis) : Ideal (ComplexCl 0 2)) = Ideal.span {ccl02T} := by
  simpa [ccl02IdealBasis_def] using
    ideal_span_two_complex (p := 0) (q := 2) (by decide) ccl02AlgEquiv isIdempotentElem_ccl02T
      ccl02_scalarTrace_T ccl02AlgEquiv_ccl02T (by rw [ccl02AlgEquiv_apply_eq, ccl02Lift_e2T])

/-- Row 5: general complex algebraic spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) t$ in
$Cl_{0,2}(\mathbb{C})$. -/
noncomputable def ccl02Spinor (s : Fin 2 → ℂ) : ComplexCl 0 2 :=
  (s 0 • 1 + s 1 • complexGen 0 2 1) * ccl02T

/-- Definitional unfolding of `ccl02Spinor`. -/
theorem ccl02Spinor_def (s : Fin 2 → ℂ) :
    ccl02Spinor s = (s 0 • 1 + s 1 • complexGen 0 2 1) * ccl02T := by rfl

/-- Row 6: matrix representation $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$ of `ccl02Spinor s`. -/
theorem ccl02AlgEquiv_spinor (s : Fin 2 → ℂ) :
    ccl02AlgEquiv (ccl02Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℂ) + s 1 • matE 1 0 ∧
      ccl02AlgEquiv (ccl02Spinor s) = colMat 0 s :=
  spinor_two_complex_mat ccl02AlgEquiv ccl02AlgEquiv_ccl02T
    (by rw [ccl02AlgEquiv_apply_eq, ccl02Lift_e2T]) s

/-- Row 7: squared Hermitian spinor norm in $Cl_{0,2}(\mathbb{C})$:
$\langle \cliffordconjugate{\Psi}^* \Psi \rangle_0 = \frac{1}{2}(|s_1|^2 + |s_2|^2)$. -/
theorem ccl02Spinor_normSq (s : Fin 2 → ℂ) :
    complexSpinorNormSq 0 2 (ccl02Spinor s) =
        CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm 0 2).baseChange ℂ)
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm 0 2) (star (ccl02Spinor s)) *
            ccl02Spinor s) ∧
      complexSpinorNormSq 0 2 (ccl02Spinor s) =
        (2⁻¹ : ℂ) * (Complex.normSq (s 0) + Complex.normSq (s 1)) := by
  refine ⟨?_, ?_⟩
  · have hdag := complexDagger_eq_posBlade_star (p := 0) (q := 2) Even.zero (ccl02Spinor s)
    rw [posIndexFinset_zero, complexBlade_empty, one_mul, mul_one] at hdag
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul] at hdag
    rw [complexSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin (0 + 2),
        (ccl02AlgEquiv.toAlgHom (complexGen 0 2 i))ᴴ =
          (TauCeti.realCliffordWeight 0 2 i : ℂ) •
            ccl02AlgEquiv.toAlgHom (complexGen 0 2 i) := fun i ↦ by
      change (ccl02AlgEquiv (complexGen 0 2 i))ᴴ =
        (TauCeti.realCliffordWeight 0 2 i : ℂ) • ccl02AlgEquiv (complexGen 0 2 i)
      rw [ccl02AlgEquiv_apply_eq, ccl02Lift_gen]
      exact monoMat_conjTranspose_eq (ccl2_hinv i) (ccl02_hadj i)
    have htr := (complexSpinorNormSq_eq_two_inv_pow_mul_trace ccl02AlgEquiv.toAlgHom
      ccl02AlgEquiv.injective hadj ccl02AlgEquiv_ccl02T ccl02_scalarTrace_T
      (ccl02AlgEquiv_spinor s).2).1
    simpa [pow_one, Fin.sum_univ_two, Complex.ofReal_add] using htr

end Papers.arxiv_2412_14677
