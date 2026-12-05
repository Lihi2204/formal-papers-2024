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
# Real Spinor Data Tables for Vector Dimensions $n = 1$ and $n = 2$

This module formalizes every entry (rows 1–7) of the real spinor data tables for vector space
dimensions $n = 1$ ($Cl_{1,0}$ and $Cl_{0,1}$) and $n = 2$ ($Cl_{2,0}$, $Cl_{1,1}$, and
$Cl_{0,2}$) from A. Acus and A. Dargys, `arXiv:2412.14677v1`, together with formal
counterexamples for the three source discrepancies in those two tables, under standard Lean axioms.

## Main declarations

* $Cl_{1,0}[{}^2\mathbb{R}(1)]$: `cl10P`, `cl10P₁`, `cl10P₂`, `cl10AlgEquiv`,
  `cl10Block_gen`, `cl10CornerRingEquiv`, `span_cl10P₁_eq_ideal`, `span_cl10P₂_eq_ideal`,
  `cl10Spinor`, `cl10Block_spinor`, and `cl10Spinor_normSq`.
* $Cl_{0,1}[\mathbb{C}(1)]$: `cl01P`, `cl01AlgEquiv`, `cl01CornerRingEquiv`,
  `span_cl01Basis_eq_ideal`, `cl01Spinor`, `cl01AlgEquiv_spinor`, and `cl01Spinor_normSq`.
* $Cl_{2,0}[\mathbb{R}(2)]$: `cl20P`, `cl20P₁`, `cl20P₂`, `cl20AlgEquiv`,
  `cl20CornerRingEquiv`, `span_cl20Basis_eq_ideal`, `cl20Spinor`, `cl20AlgEquiv_spinor`,
  `cl20Spinor_normSq`, and `cl20_row6_erratum_counterexample`.
* $Cl_{1,1}[\mathbb{R}(2)]$: `cl11P`, `cl11P₁`, `cl11P₂`, `cl11AlgEquiv`,
  `cl11CornerRingEquiv`, `span_cl11Basis_eq_ideal`, `cl11Spinor`, `cl11AlgEquiv_spinor`,
  `cl11Spinor_normSq`, and `cl11_row6_erratum_counterexample`.
* $Cl_{0,2}[\mathbb{H}]$: `cl02P`, `cl02AlgEquiv`, `cl02CornerRingEquiv`,
  `span_cl02Basis_eq_ideal`, `cl02Spinor`, `cl02AlgEquiv_spinor`, `cl02Spinor_normSq`, and
  `cl02_row2_erratum_counterexample`.

## Source correspondence

* `spinorTables.tex` lines 1–73: real spinor data for $Cl_{1,0}$ and
  $Cl_{0,1}$.
* `spinorTables.tex` lines 76–182: real spinor data for $Cl_{2,0}$,
  $Cl_{1,1}$, and $Cl_{0,2}$.

## Formalization Notes

* `cl20_row6_erratum_counterexample` and `cl11_row6_erratum_counterexample`: `spinorTables.tex`
  lines 158 and 161 print $s_1 E_{11} + s_2 E_{12}$ (row 6 of $Cl_{2,0}$ and $Cl_{1,1}$),
  whereas the column-supported minimal left ideal image of $(s_1 + s_2 \mathbf{e}_2) P_1$ is
  $s_1 E_{11} + s_2 E_{21}$.
* `cl02_row2_erratum_counterexample`: `spinorTables.tex` line 108 prints
  $\{1, \mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$ in row 2 of $Cl_{0,2}$, whereas
  $\mathbb{R}^{0,2}$ has dimension $2$ (no third vector generator $\mathbf{e}_3$ exists) and the
  fourth corner basis element is the bivector $\mathbf{e}_{12}$ mapping to $q_3 E_{11}$.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion
open scoped Papers.arxiv_2412_14677

/-! ### Real spinor table for $Cl_{1,0} [{}^2\mathbb{R}(1)]$ -/

/-- Sign-indexed idempotent cube $P_\varepsilon = \frac{1}{2}(1 \pm \mathbf{e}_1)$ in $Cl_{1,0}$. -/
noncomputable def cl10P (ε : Fin 1 → Bool) : RealCl 1 0 := involutionCube ![realGen 1 0 0] ε

/-- Definitional unfolding of `cl10P`. -/
theorem cl10P_def (ε : Fin 1 → Bool) :
    cl10P ε = involutionCube ![realGen 1 0 0] ε := by rfl

/-- The two idempotents `cl10P` form a complete orthogonal idempotent family in $Cl_{1,0}$. -/
theorem completeOrthogonalIdempotents_cl10P : CompleteOrthogonalIdempotents cl10P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i; dsimp
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  · exact absurd (Fin.ext (by omega)) hij

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,0}$. -/
noncomputable def cl10P₁ : RealCl 1 0 := cl10P (fun _ ↦ true)

/-- Second primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{1,0}$. -/
noncomputable def cl10P₂ : RealCl 1 0 := cl10P (fun _ ↦ false)

/-- Explicit multivector expansion $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,0}$. -/
theorem cl10P₁_expansion : cl10P₁ = (2⁻¹ : ℝ) • (1 + realGen 1 0 0) := by
  rw [cl10P₁, cl10P_def, involutionCube_def]
  change involutionFactor (realGen 1 0 0) true * 1 = _
  rw [mul_one, involutionFactor_true, invOf_two_realCl, Algebra.smul_def]

/-- Explicit multivector expansion $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{1,0}$. -/
theorem cl10P₂_expansion : cl10P₂ = (2⁻¹ : ℝ) • (1 - realGen 1 0 0) := by
  rw [cl10P₂, cl10P_def, involutionCube_def]
  change involutionFactor (realGen 1 0 0) false * 1 = _
  rw [mul_one, involutionFactor_false, invOf_two_realCl, Algebra.smul_def]

/-- Grade inversion exchanges the two idempotents: $\widehat{P_1} = P_2$ in $Cl_{1,0}$. -/
theorem involute_cl10P₁ : CliffordAlgebra.involute cl10P₁ = cl10P₂ := by
  rw [cl10P₁_expansion, cl10P₂_expansion, map_smul, map_add, map_one, realGen_def,
    CliffordAlgebra.involute_ι, ← sub_eq_add_neg]

/-- `cl10P₁` is an idempotent in $Cl_{1,0}$. -/
theorem isIdempotentElem_cl10P₁ : IsIdempotentElem cl10P₁ :=
  completeOrthogonalIdempotents_cl10P.idem _

/-- `cl10P₂` is an idempotent in $Cl_{1,0}$. -/
theorem isIdempotentElem_cl10P₂ : IsIdempotentElem cl10P₂ :=
  completeOrthogonalIdempotents_cl10P.idem _

private noncomputable def cl10Lift (s : ℝ) (hs : s * s = 1) :
    RealCl 1 0 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  monoGenLiftReal (p := 1) (q := 0) (d := 1) (D := ℝ)
    (fun _ _ ↦ 0) (fun _ _ ↦ s)
    (fun _ r ↦ (Fin.fin_one_eq_zero r).symm)
    (fun i _ ↦ by fin_cases i; simp [TauCeti.realCliffordWeight_of_lt, hs])
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij)
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij)

private lemma cl10Lift_adj (s : ℝ) (hs : s * s = 1) (i : Fin (1 + 0)) :
    (cl10Lift s hs (realGen 1 0 i))ᴴ =
      TauCeti.realCliffordWeight 1 0 i • cl10Lift s hs (realGen 1 0 i) :=
  monoGenLiftReal_adj _ _ _ _ _ _ (fun j _ ↦ by
    fin_cases j; simp [TauCeti.realCliffordWeight_of_lt]) i

private lemma cl10Lift_pos_P₁ : cl10Lift 1 (mul_one 1) cl10P₁ = matE 0 0 := by
  rw [cl10P₁_expansion, map_smul, map_add, map_one, cl10Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r; fin_cases c; simp [monoMat_apply, matE_apply]; norm_num

private lemma cl10Lift_neg_P₁ : cl10Lift (-1) (by norm_num) cl10P₁ = 0 := by
  rw [cl10P₁_expansion, map_smul, map_add, map_one, cl10Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r; fin_cases c; simp [monoMat_apply]

private lemma cl10Lift_pos_P₂ : cl10Lift 1 (mul_one 1) cl10P₂ = 0 := by
  rw [cl10P₂_expansion, map_smul, map_sub, map_one, cl10Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r; fin_cases c; simp [monoMat_apply]

private lemma cl10Lift_neg_P₂ : cl10Lift (-1) (by norm_num) cl10P₂ = matE 0 0 := by
  rw [cl10P₂_expansion, map_smul, map_sub, map_one, cl10Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r; fin_cases c; simp [monoMat_apply, matE_apply]; norm_num

/-- Semisimple $\mathbb{R}$-algebra isomorphism $Cl_{1,0} \simeq_{\mathbb{R}} \mathbb{R}(1) \times
\mathbb{R}(1)$. -/
noncomputable def cl10AlgEquiv :
    RealCl 1 0 ≃ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ :=
  realClProdAlgEquivOfColSpan (p := 1) (q := 0) (d := 1) (D := ℝ) 0
    (cl10Lift 1 (mul_one 1)) (cl10Lift (-1) (by norm_num)) (by norm_num)
    (cl10Lift_adj 1 (mul_one 1)) (cl10Lift_adj (-1) (by norm_num))
    (colSpan_prod_of_basis_real 0 _ _ ![cl10P₁] ![cl10P₂]
      (fun i ↦ by fin_cases i; exact ⟨cl10Lift_pos_P₁.trans (matE_eq_colMat 0 0), cl10Lift_neg_P₁⟩)
      (fun i ↦ by fin_cases i; exact ⟨cl10Lift_pos_P₂, cl10Lift_neg_P₂.trans (matE_eq_colMat 0 0)⟩))

private lemma cl10AlgEquiv_apply_eq (x : RealCl 1 0) :
    cl10AlgEquiv x = (cl10Lift 1 (mul_one 1) x, cl10Lift (-1) (by norm_num) x) :=
  realClProdAlgEquivOfColSpan_apply (p := 1) (q := 0) (d := 1) (D := ℝ) 0
    (cl10Lift 1 (mul_one 1)) (cl10Lift (-1) (by norm_num)) _ _ _ _ x

/-- Generator image under `cl10AlgEquiv`: $\mathbf{e}_1 \mapsto (E_{11}, -E_{11})$. -/
@[simp]
theorem cl10AlgEquiv_gen : cl10AlgEquiv (realGen 1 0 0) = (matE 0 0, -matE 0 0) := by
  rw [cl10AlgEquiv_apply_eq, cl10Lift, cl10Lift, monoGenLiftReal_gen, monoGenLiftReal_gen]
  refine Prod.ext ?_ ?_ <;>
    (ext r c; fin_cases r; fin_cases c; simp [monoMat_apply, matE_apply])

/-- Under `cl10AlgEquiv`, `cl10P₁` maps to `(matE 0 0, 0)`. -/
@[simp]
theorem cl10AlgEquiv_cl10P₁ : cl10AlgEquiv cl10P₁ = (matE 0 0, 0) := by
  rw [cl10AlgEquiv_apply_eq, cl10Lift_pos_P₁, cl10Lift_neg_P₁]

/-- Under `cl10AlgEquiv`, `cl10P₂` maps to `(0, matE 0 0)`. -/
@[simp]
theorem cl10AlgEquiv_cl10P₂ : cl10AlgEquiv cl10P₂ = (0, matE 0 0) := by
  rw [cl10AlgEquiv_apply_eq, cl10Lift_pos_P₂, cl10Lift_neg_P₂]

/-- Block-diagonal generator representation $\hat{e}_1 = E_{11} - E_{22}$ in $M_2(\mathbb{R})$. -/
theorem cl10Block_gen :
    ((blockDiagAlgHom ℝ 1).comp cl10AlgEquiv.toAlgHom) (realGen 1 0 0) =
      (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) - matE 1 1 := by
  have hneg : -(matE 0 0 : Matrix (Fin 1) (Fin 1) ℝ) = colMat 0 (fun _ ↦ -1) := by
    ext r c; fin_cases r; fin_cases c; simp
  have h1 : (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) = fun _ ↦ 1 := by
    ext i; fin_cases i; simp
  change blockDiagAlgHom ℝ 1 (cl10AlgEquiv (realGen 1 0 0)) = _
  rw [cl10AlgEquiv_gen, hneg, matE_eq_colMat, h1, blockDiagAlgHom_colMat_one]
  simp [sub_eq_add_neg]

/-- `cl10P₁` is a primitive idempotent in $Cl_{1,0}$. -/
theorem isPrimitiveIdempotent_cl10P₁ : TauCeti.IsPrimitiveIdempotent cl10P₁ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE 0 cl10AlgEquiv cl10AlgEquiv_cl10P₁

/-- `cl10P₂` is a primitive idempotent in $Cl_{1,0}$. -/
theorem isPrimitiveIdempotent_cl10P₂ : TauCeti.IsPrimitiveIdempotent cl10P₂ :=
  isPrimitiveIdempotent_of_algEquiv_prod_matE_snd 0 cl10AlgEquiv cl10AlgEquiv_cl10P₂

/-- Two-sided corner identity $P_1 \cdot 1 \cdot P_1 = P_1$ in $Cl_{1,0}$. -/
theorem cl10_P₁_mul_one_mul_P₁ : cl10P₁ * 1 * cl10P₁ = cl10P₁ := by
  rw [mul_one, isIdempotentElem_cl10P₁.eq]

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{1,0} P_1$ with $\mathbb{R}$. -/
noncomputable def cl10CornerRingEquiv : isIdempotentElem_cl10P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapProdMatE 0 cl10AlgEquiv.toRingEquiv isIdempotentElem_cl10P₁
    cl10AlgEquiv_cl10P₁

/-- Evaluation of `cl10CornerRingEquiv` at the `(0, 0)` entry of the first block. -/
@[simp]
theorem cl10CornerRingEquiv_apply (x : isIdempotentElem_cl10P₁.Corner) :
    cl10CornerRingEquiv x = (cl10AlgEquiv x.1).1 0 0 :=
  cornerRingEquivOfMapProdMatE_apply 0 cl10AlgEquiv.toRingEquiv isIdempotentElem_cl10P₁
    cl10AlgEquiv_cl10P₁ x

private lemma cl10_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 0) cl10P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl10P₁, cl10P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 0)
    (involutionFactor (realGen 1 0 0) true * 1) = _
  rw [mul_one, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) true, pow_one]

private lemma cl10_scalarTrace_P₂ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 0) cl10P₂ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl10P₂, cl10P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 0)
    (involutionFactor (realGen 1 0 0) false * 1) = _
  rw [mul_one, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) false, pow_one]

/-- Left ideal $Cl_{1,0} P_1$ has $\mathbb{R}$-dimension $1$ and is spanned by `{cl10P₁}`. -/
theorem span_cl10P₁_eq_ideal :
    Submodule.span ℝ (Set.range ![cl10P₁]) =
        (Ideal.span {cl10P₁} : Ideal (RealCl 1 0)).restrictScalars ℝ ∧
      Module.finrank ℝ (Ideal.span {cl10P₁} : Ideal (RealCl 1 0)) = 1 := by
  have hdim : Module.finrank ℝ (Ideal.span {cl10P₁} : Ideal (RealCl 1 0)) = 1 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 1) (q := 0) (k := 1) (by omega)
      isIdempotentElem_cl10P₁ cl10_scalarTrace_P₁
  have hli : LinearIndependent ℝ ![cl10P₁] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    have h0 : g 0 • cl10P₁ = 0 := by simpa [Fin.sum_univ_one] using hg
    have hmat := congrArg (fun x ↦ (cl10AlgEquiv x).1 0 0) h0
    simpa [cl10AlgEquiv_cl10P₁, matE_apply] using hmat
  exact ⟨ideal_span_eq_of_linearIndependent cl10P₁ ![cl10P₁]
    (fun i ↦ by fin_cases i; exact Ideal.subset_span rfl) hli hdim, hdim⟩

/-- Left ideal $Cl_{1,0} P_2$ has $\mathbb{R}$-dimension $1$ and is spanned by `{cl10P₂}`. -/
theorem span_cl10P₂_eq_ideal :
    Submodule.span ℝ (Set.range ![cl10P₂]) =
        (Ideal.span {cl10P₂} : Ideal (RealCl 1 0)).restrictScalars ℝ ∧
      Module.finrank ℝ (Ideal.span {cl10P₂} : Ideal (RealCl 1 0)) = 1 := by
  have hdim : Module.finrank ℝ (Ideal.span {cl10P₂} : Ideal (RealCl 1 0)) = 1 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 1) (q := 0) (k := 1) (by omega)
      isIdempotentElem_cl10P₂ cl10_scalarTrace_P₂
  have hli : LinearIndependent ℝ ![cl10P₂] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    fin_cases i
    have h0 : g 0 • cl10P₂ = 0 := by simpa [Fin.sum_univ_one] using hg
    have hmat := congrArg (fun x ↦ (cl10AlgEquiv x).2 0 0) h0
    simpa [cl10AlgEquiv_cl10P₂, matE_apply] using hmat
  exact ⟨ideal_span_eq_of_linearIndependent cl10P₂ ![cl10P₂]
    (fun i ↦ by fin_cases i; exact Ideal.subset_span rfl) hli hdim, hdim⟩

/-- General algebraic spinor $\Psi = s_1 P_1 + s_2 P_2$ in $Cl_{1,0}$. -/
noncomputable def cl10Spinor (s : Fin 2 → ℝ) : RealCl 1 0 := s 0 • cl10P₁ + s 1 • cl10P₂

/-- Definitional unfolding of `cl10Spinor`. -/
theorem cl10Spinor_def (s : Fin 2 → ℝ) : cl10Spinor s = s 0 • cl10P₁ + s 1 • cl10P₂ := by rfl

/-- Block-diagonal matrix image $\hat{\Psi} = s_1 E_{11} + s_2 E_{22}$ of `cl10Spinor s`. -/
theorem cl10Block_spinor (s : Fin 2 → ℝ) :
    ((blockDiagAlgHom ℝ 1).comp cl10AlgEquiv.toAlgHom) (cl10Spinor s) =
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 1 1 := by
  have hprod : cl10AlgEquiv (cl10Spinor s) = (colMat 0 fun _ ↦ s 0, colMat 0 fun _ ↦ s 1) := by
    rw [cl10Spinor_def, map_add, map_smul, map_smul, cl10AlgEquiv_cl10P₁, cl10AlgEquiv_cl10P₂]
    refine Prod.ext ?_ ?_ <;> (ext r c; fin_cases r; fin_cases c; simp [colMat_apply, matE_apply])
  change blockDiagAlgHom ℝ 1 (cl10AlgEquiv (cl10Spinor s)) = _
  rw [hprod, blockDiagAlgHom_colMat_one]

/-- Squared spinor norm in $Cl_{1,0}$: $\|\Psi\|^2 = \langle\Psi\Psi\rangle_0 =
\frac{1}{2}(s_1^2 + s_2^2)$. -/
theorem cl10Spinor_normSq (s : Fin 2 → ℝ) :
    realSpinorNormSq 1 0 (cl10Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 0) (cl10Spinor s * cl10Spinor s) ∧
      realSpinorNormSq 1 0 (cl10Spinor s) = (2⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2) := by
  have hrev : CliffordAlgebra.reverse (cl10Spinor s) = cl10Spinor s := by
    rw [cl10Spinor_def, cl10P₁_expansion, cl10P₂_expansion]
    simp only [map_add, map_smul, map_sub, CliffordAlgebra.reverse.map_one, realGen_def,
      CliffordAlgebra.reverse_ι]
  have hdag : realDagger 1 0 (cl10Spinor s) = cl10Spinor s := by
    have hnb := realDagger_eq_negBlade_reverse (p := 1) (q := 0) ⟨0, rfl⟩ (cl10Spinor s)
    rw [negIndexFinset_zero, realBlade_empty, one_mul, mul_one, hrev] at hnb
    simpa using hnb
  refine ⟨by rw [realSpinorNormSq_def, hdag], ?_⟩
  have hΨ1 : cl10Lift 1 (mul_one 1) (cl10Spinor s) = colMat 0 fun _ ↦ s 0 := by
    rw [cl10Spinor_def, map_add, map_smul, map_smul, cl10Lift_pos_P₁, cl10Lift_pos_P₂]
    ext r c; fin_cases r; fin_cases c; simp [colMat_apply, matE_apply]
  have hΨ2 : cl10Lift (-1) (by norm_num) (cl10Spinor s) = colMat 0 fun _ ↦ s 1 := by
    rw [cl10Spinor_def, map_add, map_smul, map_smul, cl10Lift_neg_P₁, cl10Lift_neg_P₂]
    ext r c; fin_cases r; fin_cases c; simp [colMat_apply, matE_apply]
  have hinj : Function.Injective
      (AlgHom.prod (cl10Lift 1 (mul_one 1)) (cl10Lift (-1) (by norm_num))) := fun x y h ↦
    cl10AlgEquiv.injective (by simpa [cl10AlgEquiv_apply_eq] using h)
  have htr := realSpinorNormSq_semisimple_of_colMat (j := 0)
    (cl10Lift 1 (mul_one 1)) (cl10Lift (-1) (by norm_num)) hinj
    (cl10Lift_adj 1 (mul_one 1)) (cl10Lift_adj (-1) (by norm_num))
    ⟨cl10Lift_pos_P₁, cl10Lift_neg_P₁⟩ ⟨cl10Lift_pos_P₂, cl10Lift_neg_P₂⟩
    cl10_scalarTrace_P₁ cl10_scalarTrace_P₂ ⟨hΨ1, hΨ2⟩
    (a₁ := s 0 ^ 2) (by simp [pow_two]) (a₂ := s 1 ^ 2) (by simp [pow_two])
  simpa [pow_one] using htr

/-! ### Real spinor table for $Cl_{0,1} [\mathbb{C}(1)]$ -/

/-- Trivial primitive idempotent $P_1 = 1$ in $Cl_{0,1}$. -/
def cl01P : RealCl 0 1 := 1

/-- Definitional unfolding of `cl01P`. -/
theorem cl01P_def : cl01P = 1 := by rfl

/-- `cl01P` is an idempotent in $Cl_{0,1}$. -/
theorem isIdempotentElem_cl01P : IsIdempotentElem cl01P := by
  rw [IsIdempotentElem, cl01P_def, one_mul]

private noncomputable def cl01Lift : RealCl 0 1 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  monoGenLiftReal (p := 0) (q := 1) (d := 1) (D := ℂ)
    (fun _ _ ↦ 0) (fun _ _ ↦ Complex.I)
    (fun _ r ↦ (Fin.fin_one_eq_zero r).symm)
    (fun i _ ↦ by fin_cases i; simp [TauCeti.realCliffordWeight_of_le])
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij)
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij)

private lemma cl01Lift_adj (i : Fin (0 + 1)) :
    (cl01Lift (realGen 0 1 i))ᴴ =
      TauCeti.realCliffordWeight 0 1 i • cl01Lift (realGen 0 1 i) :=
  monoGenLiftReal_adj _ _ _ _ _ _ (fun j _ ↦ by
    fin_cases j; simp [TauCeti.realCliffordWeight_of_le]) i

/-- $\mathbb{R}$-algebra isomorphism $Cl_{0,1} \simeq_{\mathbb{R}} \mathbb{C}(1)$. -/
noncomputable def cl01AlgEquiv : RealCl 0 1 ≃ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  realClAlgEquivOfColSpan (p := 0) (q := 1) (d := 1) (D := ℂ) 0 cl01Lift
    (by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]; norm_num)
    cl01Lift_adj
    (colSpan_of_basis_real_complex 0 cl01Lift ![1] ![realGen 0 1 0]
      (fun i ↦ by fin_cases i; ext r c; fin_cases r; fin_cases c; simp [colMat_apply])
      (fun i ↦ by
        fin_cases i; dsimp
        rw [cl01Lift, monoGenLiftReal_gen]
        ext r c; fin_cases r; fin_cases c; simp [monoMat_apply, colMat_apply]))

private lemma cl01AlgEquiv_apply_eq (x : RealCl 0 1) : cl01AlgEquiv x = cl01Lift x :=
  realClAlgEquivOfColSpan_apply (p := 0) (q := 1) (d := 1) (D := ℂ) 0 cl01Lift _ cl01Lift_adj _
    x

/-- Generator image under `cl01AlgEquiv`: $\mathbf{e}_1 \mapsto \mathrm{i} E_{11}$. -/
@[simp]
theorem cl01AlgEquiv_gen : cl01AlgEquiv (realGen 0 1 0) = Complex.I • matE 0 0 := by
  rw [cl01AlgEquiv_apply_eq, cl01Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r; fin_cases c; simp [monoMat_apply, matE_apply]

/-- Under `cl01AlgEquiv`, `cl01P` maps to `matE 0 0`. -/
@[simp]
theorem cl01AlgEquiv_cl01P : cl01AlgEquiv cl01P = matE 0 0 := by
  rw [cl01P_def, map_one]
  ext r c; fin_cases r; fin_cases c; simp [matE_apply]

/-- `cl01P` is a primitive idempotent in $Cl_{0,1}$. -/
theorem isPrimitiveIdempotent_cl01P : TauCeti.IsPrimitiveIdempotent cl01P :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl01AlgEquiv cl01AlgEquiv_cl01P

/-- Row-2 two-sided ideal generators $\{1, \mathbf{e}_1\}$ map to $\{E_{11}, \mathrm{i} E_{11}\}$.
-/
theorem cl01_twoSided_images :
    cl01AlgEquiv 1 = matE 0 0 ∧ cl01AlgEquiv (realGen 0 1 0) = Complex.I • matE 0 0 :=
  ⟨by simpa [cl01P_def] using cl01AlgEquiv_cl01P, cl01AlgEquiv_gen⟩

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{0,1} P_1$ with $\mathbb{C}$. -/
noncomputable def cl01CornerRingEquiv : isIdempotentElem_cl01P.Corner ≃+* ℂ :=
  cornerRingEquivOfMapMatE 0 cl01AlgEquiv.toRingEquiv isIdempotentElem_cl01P cl01AlgEquiv_cl01P

/-- Evaluation of `cl01CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem cl01CornerRingEquiv_apply (x : isIdempotentElem_cl01P.Corner) :
    cl01CornerRingEquiv x = cl01AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl01AlgEquiv.toRingEquiv isIdempotentElem_cl01P
    cl01AlgEquiv_cl01P x

/-- `![1, realGen 0 1 0]` is an $\mathbb{R}$-basis spanning `Ideal.span {cl01P}` (`⊤`, dim 2). -/
theorem span_cl01Basis_eq_ideal :
    LinearIndependent ℝ ![(1 : RealCl 0 1), realGen 0 1 0] ∧
      Submodule.span ℝ (Set.range ![(1 : RealCl 0 1), realGen 0 1 0]) =
        (Ideal.span {cl01P} : Ideal (RealCl 0 1)).restrictScalars ℝ ∧
      (Ideal.span {cl01P} : Ideal (RealCl 0 1)) = ⊤ ∧
      Module.finrank ℝ (Ideal.span {cl01P} : Ideal (RealCl 0 1)) = 2 := by
  have htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 1) cl01P = (2 : ℝ)⁻¹ ^ 0 := by
    rw [cl01P_def, ← realBlade_empty 0 1, scalarTrace_realBlade]
    simp
  have hdim : Module.finrank ℝ (Ideal.span {cl01P} : Ideal (RealCl 0 1)) = 2 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 0) (q := 1) (k := 0) (by omega)
      isIdempotentElem_cl01P htr
  have hli : LinearIndependent ℝ ![(1 : RealCl 0 1), realGen 0 1 0] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hmat := congrArg (fun x ↦ cl01AlgEquiv x 0 0) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_one, cl01AlgEquiv_gen, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      matE_apply, mul_ite, mul_one, mul_zero, Complex.real_smul, smul_eq_mul, map_zero,
      Matrix.zero_apply] at hmat
    have hre := congrArg Complex.re hmat
    have him := congrArg Complex.im hmat
    simp at hre him
    fin_cases i <;> assumption
  have htop : (Ideal.span {cl01P} : Ideal (RealCl 0 1)) = ⊤ := by
    rw [cl01P_def, Ideal.span_singleton_one]
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl01P ![(1 : RealCl 0 1), realGen 0 1 0]
    (fun _ ↦ by rw [htop]; trivial) hli hdim, htop, hdim⟩

/-- General spinor $\Psi = s_1 + s_2 \mathbf{e}_1$ in $Cl_{0,1}$. -/
noncomputable def cl01Spinor (s : Fin 2 → ℝ) : RealCl 0 1 := s 0 • 1 + s 1 • realGen 0 1 0

/-- Definitional unfolding of `cl01Spinor`. -/
theorem cl01Spinor_def (s : Fin 2 → ℝ) : cl01Spinor s = s 0 • 1 + s 1 • realGen 0 1 0 := by rfl

/-- Matrix form $\hat{\Psi} = (s_1 + s_2 \mathrm{i}) E_{11}$ of `cl01Spinor s`. -/
theorem cl01AlgEquiv_spinor (s : Fin 2 → ℝ) :
    cl01AlgEquiv (cl01Spinor s) = ((s 0 : ℂ) + Complex.I * (s 1 : ℂ)) • matE 0 0 := by
  rw [cl01Spinor_def, map_add, map_smul, map_smul, map_one, cl01AlgEquiv_gen]
  ext r c; fin_cases r; fin_cases c
  simp [matE_apply, Complex.real_smul]
  ring

/-- Squared norm identities in $Cl_{0,1}$: $\overline{\Psi}\Psi = (s_1^2 + s_2^2) \cdot 1$ and
$\|\Psi\|^2 = \langle\overline{\Psi}\Psi\rangle_0 = s_1^2 + s_2^2$. -/
theorem cl01Spinor_normSq (s : Fin 2 → ℝ) :
    realSpinorNormSq 0 1 (cl01Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 1)
          (star (cl01Spinor s) * cl01Spinor s) ∧
      star (cl01Spinor s) * cl01Spinor s = (s 0 ^ 2 + s 1 ^ 2) • (1 : RealCl 0 1) ∧
      realSpinorNormSq 0 1 (cl01Spinor s) = s 0 ^ 2 + s 1 ^ 2 := by
  have hdag : ∀ x : RealCl 0 1, realDagger 0 1 x = star x := fun x ↦ by
    have hps := realDagger_eq_posBlade_star (p := 0) (q := 1) ⟨0, rfl⟩ x
    rw [posIndexFinset_zero, realBlade_empty, one_mul, mul_one] at hps
    simpa using hps
  have hstar_mul : star (cl01Spinor s) * cl01Spinor s =
      (s 0 ^ 2 + s 1 ^ 2) • (1 : RealCl 0 1) := by
    apply cl01AlgEquiv.injective
    have hadj : ∀ i : Fin (0 + 1),
        (cl01AlgEquiv.toAlgHom (realGen 0 1 i))ᴴ =
          TauCeti.realCliffordWeight 0 1 i • cl01AlgEquiv.toAlgHom (realGen 0 1 i) := fun i ↦ by
      change (cl01AlgEquiv (realGen 0 1 i))ᴴ =
        TauCeti.realCliffordWeight 0 1 i • cl01AlgEquiv (realGen 0 1 i)
      rw [cl01AlgEquiv_apply_eq]; exact cl01Lift_adj i
    have hconj : cl01AlgEquiv (star (cl01Spinor s)) = (cl01AlgEquiv (cl01Spinor s))ᴴ := by
      rw [← hdag]
      exact realClLift_realDagger cl01AlgEquiv.toAlgHom hadj (cl01Spinor s)
    rw [map_mul, hconj, cl01AlgEquiv_spinor, map_smul, map_one]
    ext r c; fin_cases r; fin_cases c
    apply Complex.ext <;>
      simp [Matrix.mul_apply, matE_apply, Complex.real_smul, pow_two]; ring
  refine ⟨by rw [realSpinorNormSq_def, hdag], hstar_mul, ?_⟩
  rw [realSpinorNormSq_def, hdag, hstar_mul, map_smul, ← realBlade_empty 0 1, scalarTrace_realBlade]
  simp

/-! ### Real spinor table for $Cl_{2,0} [\mathbb{R}(2)]$ -/

/-- Sign-indexed idempotent cube $P_\varepsilon = \frac{1}{2}(1 \pm \mathbf{e}_1)$ in $Cl_{2,0}$. -/
noncomputable def cl20P (ε : Fin 1 → Bool) : RealCl 2 0 := involutionCube ![realGen 2 0 0] ε

/-- Definitional unfolding of `cl20P`. -/
theorem cl20P_def (ε : Fin 1 → Bool) :
    cl20P ε = involutionCube ![realGen 2 0 0] ε := by rfl

/-- The two idempotents `cl20P` form a complete orthogonal idempotent family in $Cl_{2,0}$. -/
theorem completeOrthogonalIdempotents_cl20P : CompleteOrthogonalIdempotents cl20P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i; dsimp
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  · exact absurd (Fin.ext (by omega)) hij

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{2,0}$. -/
noncomputable def cl20P₁ : RealCl 2 0 := cl20P (fun _ ↦ true)

/-- Second primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{2,0}$. -/
noncomputable def cl20P₂ : RealCl 2 0 := cl20P (fun _ ↦ false)

/-- Explicit multivector expansion $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{2,0}$. -/
theorem cl20P₁_expansion : cl20P₁ = (2⁻¹ : ℝ) • (1 + realGen 2 0 0) := by
  rw [cl20P₁, cl20P_def, involutionCube_def]
  change involutionFactor (realGen 2 0 0) true * 1 = _
  rw [mul_one, involutionFactor_true, invOf_two_realCl, Algebra.smul_def]

/-- Explicit multivector expansion $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{2,0}$. -/
theorem cl20P₂_expansion : cl20P₂ = (2⁻¹ : ℝ) • (1 - realGen 2 0 0) := by
  rw [cl20P₂, cl20P_def, involutionCube_def]
  change involutionFactor (realGen 2 0 0) false * 1 = _
  rw [mul_one, involutionFactor_false, invOf_two_realCl, Algebra.smul_def]

/-- `cl20P₁` is an idempotent in $Cl_{2,0}$. -/
theorem isIdempotentElem_cl20P₁ : IsIdempotentElem cl20P₁ :=
  completeOrthogonalIdempotents_cl20P.idem _

private def cl20Sigma : Fin (2 + 0) → Fin 2 → Fin 2 := ![ ![0, 1], ![1, 0] ]
private def cl20Coeff : Fin (2 + 0) → Fin 2 → ℝ := ![ ![1, -1], ![1, 1] ]

private noncomputable def cl20Lift : RealCl 2 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  monoGenLiftReal cl20Sigma cl20Coeff
    (fun i r ↦ by fin_cases i <;> fin_cases r <;> rfl)
    (fun i r ↦ by
      fin_cases i <;> rw [TauCeti.realCliffordWeight_of_lt (by decide)] <;>
        fin_cases r <;> simp [cl20Sigma, cl20Coeff])
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; (fin_cases r <;> rfl); (fin_cases r <;> rfl); exact absurd rfl hij])
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; (fin_cases r <;> simp [cl20Sigma, cl20Coeff]);
          (fin_cases r <;> simp [cl20Sigma, cl20Coeff]); exact absurd rfl hij])

private lemma cl20Lift_adj (i : Fin (2 + 0)) :
    (cl20Lift (realGen 2 0 i))ᴴ =
      TauCeti.realCliffordWeight 2 0 i • cl20Lift (realGen 2 0 i) :=
  monoGenLiftReal_adj _ _ _ _ _ _ (fun j r ↦ by
    fin_cases j <;> rw [TauCeti.realCliffordWeight_of_lt (by decide)] <;>
      fin_cases r <;> simp [cl20Sigma, cl20Coeff]) i

private lemma cl20Lift_P₁ : cl20Lift cl20P₁ = matE 0 0 := by
  rw [cl20P₁_expansion, map_smul, map_add, map_one, cl20Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [cl20Sigma, cl20Coeff, monoMat_apply, matE_apply]; norm_num

private lemma cl20Lift_e2P₁ : cl20Lift (realGen 2 0 1 * cl20P₁) = matE 1 0 := by
  rw [map_mul, cl20Lift_P₁, cl20Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, cl20Sigma, cl20Coeff, monoMat_apply, matE_apply]

/-- $\mathbb{R}$-algebra isomorphism $Cl_{2,0} \simeq_{\mathbb{R}} M_2(\mathbb{R})$. -/
noncomputable def cl20AlgEquiv : RealCl 2 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  realClAlgEquivOfColSpan (p := 2) (q := 0) (d := 2) (D := ℝ) 0 cl20Lift (by simp) cl20Lift_adj
    (colSpan_of_basis_real 0 cl20Lift ![cl20P₁, realGen 2 0 1 * cl20P₁] (fun i ↦ by
      fin_cases i
      · exact cl20Lift_P₁.trans (matE_eq_colMat 0 0)
      · exact cl20Lift_e2P₁.trans (matE_eq_colMat 1 0)))

private lemma cl20AlgEquiv_apply_eq (x : RealCl 2 0) : cl20AlgEquiv x = cl20Lift x :=
  realClAlgEquivOfColSpan_apply (p := 2) (q := 0) (d := 2) (D := ℝ) 0 cl20Lift _ cl20Lift_adj _
    x

/-- Generator images under `cl20AlgEquiv`: $\mathbf{e}_1 \mapsto E_{11} - E_{22}$ and
$\mathbf{e}_2 \mapsto E_{12} + E_{21}$. -/
@[simp]
theorem cl20AlgEquiv_gens :
    cl20AlgEquiv (realGen 2 0 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) - matE 1 1 ∧
      cl20AlgEquiv (realGen 2 0 1) = (matE 0 1 : Matrix (Fin 2) (Fin 2) ℝ) + matE 1 0 := by
  rw [cl20AlgEquiv_apply_eq, cl20AlgEquiv_apply_eq, cl20Lift, monoGenLiftReal_gen,
    monoGenLiftReal_gen]
  refine ⟨?_, ?_⟩ <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [cl20Sigma, cl20Coeff, monoMat_apply, matE_apply])

/-- Under `cl20AlgEquiv`, `cl20P₁` maps to `matE 0 0`. -/
@[simp]
theorem cl20AlgEquiv_cl20P₁ : cl20AlgEquiv cl20P₁ = matE 0 0 := by
  rw [cl20AlgEquiv_apply_eq, cl20Lift_P₁]

/-- `cl20P₁` is a primitive idempotent in $Cl_{2,0}$. -/
theorem isPrimitiveIdempotent_cl20P₁ : TauCeti.IsPrimitiveIdempotent cl20P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl20AlgEquiv cl20AlgEquiv_cl20P₁

/-- `cl20P₂` is a primitive idempotent in $Cl_{2,0}$. -/
theorem isPrimitiveIdempotent_cl20P₂ : TauCeti.IsPrimitiveIdempotent cl20P₂ := by
  have hP₂ : cl20AlgEquiv cl20P₂ = matE 1 1 := by
    rw [cl20P₂_expansion, map_smul, map_sub, map_one, cl20AlgEquiv_gens.1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [matE_apply]; norm_num
  exact isPrimitiveIdempotent_of_algEquiv_matE 1 cl20AlgEquiv hP₂

/-- Two-sided corner identity $P_1 \cdot 1 \cdot P_1 = P_1$ in $Cl_{2,0}$. -/
theorem cl20_P₁_mul_one_mul_P₁ : cl20P₁ * 1 * cl20P₁ = cl20P₁ := by
  rw [mul_one, isIdempotentElem_cl20P₁.eq]

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{2,0} P_1$ with $\mathbb{R}$. -/
noncomputable def cl20CornerRingEquiv : isIdempotentElem_cl20P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE 0 cl20AlgEquiv.toRingEquiv isIdempotentElem_cl20P₁ cl20AlgEquiv_cl20P₁

/-- Evaluation of `cl20CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem cl20CornerRingEquiv_apply (x : isIdempotentElem_cl20P₁.Corner) :
    cl20CornerRingEquiv x = cl20AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl20AlgEquiv.toRingEquiv isIdempotentElem_cl20P₁
    cl20AlgEquiv_cl20P₁ x

private lemma cl20_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 0) cl20P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl20P₁, cl20P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 0)
    (involutionFactor (realGen 2 0 0) true * 1) = _
  rw [mul_one, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) true, pow_one]

/-- Spinor basis `![cl20P₁, realGen 2 0 1 * cl20P₁]` spans `Ideal.span {cl20P₁}` (dimension 2). -/
theorem span_cl20Basis_eq_ideal :
    LinearIndependent ℝ ![cl20P₁, realGen 2 0 1 * cl20P₁] ∧
      Submodule.span ℝ (Set.range ![cl20P₁, realGen 2 0 1 * cl20P₁]) =
        (Ideal.span {cl20P₁} : Ideal (RealCl 2 0)).restrictScalars ℝ ∧
      Module.finrank ℝ (Ideal.span {cl20P₁} : Ideal (RealCl 2 0)) = 2 := by
  have hdim : Module.finrank ℝ (Ideal.span {cl20P₁} : Ideal (RealCl 2 0)) = 2 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 2) (q := 0) (k := 1) (by omega)
      isIdempotentElem_cl20P₁ cl20_scalarTrace_P₁
  have hli : LinearIndependent ℝ ![cl20P₁, realGen 2 0 1 * cl20P₁] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hmat : colMat 0 g = colMat 0 0 := by
      have hg' := congrArg cl20AlgEquiv hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        map_zero] at hg'
      rw [cl20AlgEquiv_apply_eq, cl20AlgEquiv_apply_eq] at hg'
      rw [cl20Lift_P₁, cl20Lift_e2P₁, ← colMat_zero (d := 2) (K := ℝ) 0] at hg'
      rw [← hg']
      ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]
    exact congrFun (colMat_injective 0 hmat) i
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl20P₁ ![cl20P₁, realGen 2 0 1 * cl20P₁]
    (fun i ↦ by fin_cases i <;> [exact Ideal.subset_span rfl;
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)])
    hli hdim, hdim⟩

/-- General algebraic spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) P_1$ in $Cl_{2,0}$. -/
noncomputable def cl20Spinor (s : Fin 2 → ℝ) : RealCl 2 0 :=
  (s 0 • 1 + s 1 • realGen 2 0 1) * cl20P₁

/-- Definitional unfolding of `cl20Spinor`. -/
theorem cl20Spinor_def (s : Fin 2 → ℝ) :
    cl20Spinor s = (s 0 • 1 + s 1 • realGen 2 0 1) * cl20P₁ := by rfl

/-- Corrected matrix representation $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$ of `cl20Spinor s`. -/
theorem cl20AlgEquiv_spinor (s : Fin 2 → ℝ) :
    cl20AlgEquiv (cl20Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 1 0 ∧
      cl20AlgEquiv (cl20Spinor s) = colMat 0 s := by
  have h1 : cl20AlgEquiv (cl20Spinor s) =
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 1 0 := by
    rw [cl20Spinor_def, map_mul, map_add, map_smul, map_smul, map_one, cl20AlgEquiv_cl20P₁,
      cl20AlgEquiv_gens.2]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]

/-- Squared spinor norm in $Cl_{2,0}$: $\|\Psi\|^2 = \langle\widetilde{\Psi}\Psi\rangle_0 =
\frac{1}{2}(s_1^2 + s_2^2)$. -/
theorem cl20Spinor_normSq (s : Fin 2 → ℝ) :
    realSpinorNormSq 2 0 (cl20Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 2 0)
          (CliffordAlgebra.reverse (cl20Spinor s) * cl20Spinor s) ∧
      realSpinorNormSq 2 0 (cl20Spinor s) = (2⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2) := by
  refine ⟨realSpinorNormSq_zero_right 2 (cl20Spinor s), ?_⟩
  have hadj : ∀ i : Fin (2 + 0),
      (cl20AlgEquiv.toAlgHom (realGen 2 0 i))ᴴ =
        TauCeti.realCliffordWeight 2 0 i • cl20AlgEquiv.toAlgHom (realGen 2 0 i) := fun i ↦ by
    change (cl20AlgEquiv (realGen 2 0 i))ᴴ =
      TauCeti.realCliffordWeight 2 0 i • cl20AlgEquiv (realGen 2 0 i)
    rw [cl20AlgEquiv_apply_eq]; exact cl20Lift_adj i
  have htr := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl20AlgEquiv.toAlgHom
    cl20AlgEquiv.injective hadj cl20AlgEquiv_cl20P₁ cl20_scalarTrace_P₁
    (cl20AlgEquiv_spinor s).2 (a := s 0 ^ 2 + s 1 ^ 2)
    (by simp [Fin.sum_univ_two, pow_two])).1
  simpa [pow_one] using htr

/-- Counterexample for the row-6 spinor matrix print in $Cl_{2,0}$ (`spinorTables.tex` line 158):
for $s = (0, 1)$, $\hat{\Psi} = E_{21} \neq s_1 E_{11} + s_2 E_{12} = E_{12}$, and
$E_{12} \notin M_2(\mathbb{R}) E_{11}$. -/
theorem cl20_row6_erratum_counterexample :
    let s : Fin 2 → ℝ := ![0, 1]
    cl20AlgEquiv (cl20Spinor s) ≠
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 0 1 ∧
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 0 1 ∉
        (Ideal.span {cl20AlgEquiv cl20P₁} : Ideal (Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro s
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h10 := congrFun (congrFun h 1) 0
    rw [(cl20AlgEquiv_spinor s).1] at h10
    simp [s, matE_apply] at h10
  · rw [cl20AlgEquiv_cl20P₁, mem_span_matE_iff_col_eq_zero 0] at hmem
    have h01 := hmem 0 1 (by decide)
    simp [s, matE_apply] at h01

/-! ### Real spinor table for $Cl_{1,1} [\mathbb{R}(2)]$ -/

/-- Sign-indexed idempotent cube $P_\varepsilon = \frac{1}{2}(1 \pm \mathbf{e}_1)$ in $Cl_{1,1}$. -/
noncomputable def cl11P (ε : Fin 1 → Bool) : RealCl 1 1 := involutionCube ![realGen 1 1 0] ε

/-- Definitional unfolding of `cl11P`. -/
theorem cl11P_def (ε : Fin 1 → Bool) :
    cl11P ε = involutionCube ![realGen 1 1 0] ε := by rfl

/-- The two idempotents `cl11P` form a complete orthogonal idempotent family in $Cl_{1,1}$. -/
theorem completeOrthogonalIdempotents_cl11P : CompleteOrthogonalIdempotents cl11P := by
  refine completeOrthogonalIdempotents_involutionCube (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i; dsimp
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  · exact absurd (Fin.ext (by omega)) hij

/-- First primitive idempotent $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,1}$. -/
noncomputable def cl11P₁ : RealCl 1 1 := cl11P (fun _ ↦ true)

/-- Second primitive idempotent $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{1,1}$. -/
noncomputable def cl11P₂ : RealCl 1 1 := cl11P (fun _ ↦ false)

/-- Explicit multivector expansion $P_1 = \frac{1}{2}(1 + \mathbf{e}_1)$ in $Cl_{1,1}$. -/
theorem cl11P₁_expansion : cl11P₁ = (2⁻¹ : ℝ) • (1 + realGen 1 1 0) := by
  rw [cl11P₁, cl11P_def, involutionCube_def]
  change involutionFactor (realGen 1 1 0) true * 1 = _
  rw [mul_one, involutionFactor_true, invOf_two_realCl, Algebra.smul_def]

/-- Explicit multivector expansion $P_2 = \frac{1}{2}(1 - \mathbf{e}_1)$ in $Cl_{1,1}$. -/
theorem cl11P₂_expansion : cl11P₂ = (2⁻¹ : ℝ) • (1 - realGen 1 1 0) := by
  rw [cl11P₂, cl11P_def, involutionCube_def]
  change involutionFactor (realGen 1 1 0) false * 1 = _
  rw [mul_one, involutionFactor_false, invOf_two_realCl, Algebra.smul_def]

/-- `cl11P₁` is an idempotent in $Cl_{1,1}$. -/
theorem isIdempotentElem_cl11P₁ : IsIdempotentElem cl11P₁ :=
  completeOrthogonalIdempotents_cl11P.idem _

private def cl11Sigma : Fin (1 + 1) → Fin 2 → Fin 2 := ![ ![0, 1], ![1, 0] ]
private def cl11Coeff : Fin (1 + 1) → Fin 2 → ℝ := ![ ![1, -1], ![-1, 1] ]

private noncomputable def cl11Lift : RealCl 1 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  monoGenLiftReal cl11Sigma cl11Coeff
    (fun i r ↦ by fin_cases i <;> fin_cases r <;> rfl)
    (fun i r ↦ by
      fin_cases i
      · rw [TauCeti.realCliffordWeight_of_lt (by decide)]
        fin_cases r <;> simp [cl11Sigma, cl11Coeff]
      · rw [TauCeti.realCliffordWeight_of_le (by decide)]
        fin_cases r <;> simp [cl11Sigma, cl11Coeff])
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; (fin_cases r <;> rfl); (fin_cases r <;> rfl); exact absurd rfl hij])
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; (fin_cases r <;> simp [cl11Sigma, cl11Coeff]);
          (fin_cases r <;> simp [cl11Sigma, cl11Coeff]); exact absurd rfl hij])

private lemma cl11Lift_adj (i : Fin (1 + 1)) :
    (cl11Lift (realGen 1 1 i))ᴴ =
      TauCeti.realCliffordWeight 1 1 i • cl11Lift (realGen 1 1 i) :=
  monoGenLiftReal_adj _ _ _ _ _ _ (fun j r ↦ by
    fin_cases j
    · rw [TauCeti.realCliffordWeight_of_lt (by decide)]
      fin_cases r <;> simp [cl11Sigma, cl11Coeff]
    · rw [TauCeti.realCliffordWeight_of_le (by decide)]
      fin_cases r <;> simp [cl11Sigma, cl11Coeff]) i

private lemma cl11Lift_P₁ : cl11Lift cl11P₁ = matE 0 0 := by
  rw [cl11P₁_expansion, map_smul, map_add, map_one, cl11Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [cl11Sigma, cl11Coeff, monoMat_apply, matE_apply]; norm_num

private lemma cl11Lift_e2P₁ : cl11Lift (realGen 1 1 1 * cl11P₁) = matE 1 0 := by
  rw [map_mul, cl11Lift_P₁, cl11Lift, monoGenLiftReal_gen]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, cl11Sigma, cl11Coeff, monoMat_apply, matE_apply]

/-- $\mathbb{R}$-algebra isomorphism $Cl_{1,1} \simeq_{\mathbb{R}} M_2(\mathbb{R})$. -/
noncomputable def cl11AlgEquiv : RealCl 1 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  realClAlgEquivOfColSpan (p := 1) (q := 1) (d := 2) (D := ℝ) 0 cl11Lift (by simp) cl11Lift_adj
    (colSpan_of_basis_real 0 cl11Lift ![cl11P₁, realGen 1 1 1 * cl11P₁] (fun i ↦ by
      fin_cases i
      · exact cl11Lift_P₁.trans (matE_eq_colMat 0 0)
      · exact cl11Lift_e2P₁.trans (matE_eq_colMat 1 0)))

private lemma cl11AlgEquiv_apply_eq (x : RealCl 1 1) : cl11AlgEquiv x = cl11Lift x :=
  realClAlgEquivOfColSpan_apply (p := 1) (q := 1) (d := 2) (D := ℝ) 0 cl11Lift _ cl11Lift_adj _
    x

/-- Generator images under `cl11AlgEquiv`: $\mathbf{e}_1 \mapsto E_{11} - E_{22}$ and
$\mathbf{e}_2 \mapsto -E_{12} + E_{21}$. -/
@[simp]
theorem cl11AlgEquiv_gens :
    cl11AlgEquiv (realGen 1 1 0) = (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) - matE 1 1 ∧
      cl11AlgEquiv (realGen 1 1 1) = -(matE 0 1 : Matrix (Fin 2) (Fin 2) ℝ) + matE 1 0 := by
  rw [cl11AlgEquiv_apply_eq, cl11AlgEquiv_apply_eq, cl11Lift, monoGenLiftReal_gen,
    monoGenLiftReal_gen]
  refine ⟨?_, ?_⟩ <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [cl11Sigma, cl11Coeff, monoMat_apply, matE_apply])

/-- Under `cl11AlgEquiv`, `cl11P₁` maps to `matE 0 0`. -/
@[simp]
theorem cl11AlgEquiv_cl11P₁ : cl11AlgEquiv cl11P₁ = matE 0 0 := by
  rw [cl11AlgEquiv_apply_eq, cl11Lift_P₁]

/-- `cl11P₁` is a primitive idempotent in $Cl_{1,1}$. -/
theorem isPrimitiveIdempotent_cl11P₁ : TauCeti.IsPrimitiveIdempotent cl11P₁ :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl11AlgEquiv cl11AlgEquiv_cl11P₁

/-- `cl11P₂` is a primitive idempotent in $Cl_{1,1}$. -/
theorem isPrimitiveIdempotent_cl11P₂ : TauCeti.IsPrimitiveIdempotent cl11P₂ := by
  have hP₂ : cl11AlgEquiv cl11P₂ = matE 1 1 := by
    rw [cl11P₂_expansion, map_smul, map_sub, map_one, cl11AlgEquiv_gens.1]
    ext r c; fin_cases r <;> fin_cases c <;> simp [matE_apply]; norm_num
  exact isPrimitiveIdempotent_of_algEquiv_matE 1 cl11AlgEquiv hP₂

/-- Two-sided corner identity $P_1 \cdot 1 \cdot P_1 = P_1$ in $Cl_{1,1}$. -/
theorem cl11_P₁_mul_one_mul_P₁ : cl11P₁ * 1 * cl11P₁ = cl11P₁ := by
  rw [mul_one, isIdempotentElem_cl11P₁.eq]

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{1,1} P_1$ with $\mathbb{R}$. -/
noncomputable def cl11CornerRingEquiv : isIdempotentElem_cl11P₁.Corner ≃+* ℝ :=
  cornerRingEquivOfMapMatE 0 cl11AlgEquiv.toRingEquiv isIdempotentElem_cl11P₁ cl11AlgEquiv_cl11P₁

/-- Evaluation of `cl11CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem cl11CornerRingEquiv_apply (x : isIdempotentElem_cl11P₁.Corner) :
    cl11CornerRingEquiv x = cl11AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl11AlgEquiv.toRingEquiv isIdempotentElem_cl11P₁
    cl11AlgEquiv_cl11P₁ x

private lemma cl11_scalarTrace_P₁ :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 1) cl11P₁ = (2 : ℝ)⁻¹ ^ 1 := by
  rw [cl11P₁, cl11P_def, involutionCube_def]
  change CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 1)
    (involutionFactor (realGen 1 1 0) true * 1) = _
  rw [mul_one, ← realBlade_singleton, scalarTrace_involutionFactor_real (by decide) true, pow_one]

/-- Spinor basis `![cl11P₁, realGen 1 1 1 * cl11P₁]` spans `Ideal.span {cl11P₁}` (dimension 2). -/
theorem span_cl11Basis_eq_ideal :
    LinearIndependent ℝ ![cl11P₁, realGen 1 1 1 * cl11P₁] ∧
      Submodule.span ℝ (Set.range ![cl11P₁, realGen 1 1 1 * cl11P₁]) =
        (Ideal.span {cl11P₁} : Ideal (RealCl 1 1)).restrictScalars ℝ ∧
      Module.finrank ℝ (Ideal.span {cl11P₁} : Ideal (RealCl 1 1)) = 2 := by
  have hdim : Module.finrank ℝ (Ideal.span {cl11P₁} : Ideal (RealCl 1 1)) = 2 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 1) (q := 1) (k := 1) (by omega)
      isIdempotentElem_cl11P₁ cl11_scalarTrace_P₁
  have hli : LinearIndependent ℝ ![cl11P₁, realGen 1 1 1 * cl11P₁] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hmat : colMat 0 g = colMat 0 0 := by
      have hg' := congrArg cl11AlgEquiv hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        map_zero] at hg'
      rw [cl11AlgEquiv_apply_eq, cl11AlgEquiv_apply_eq] at hg'
      rw [cl11Lift_P₁, cl11Lift_e2P₁, ← colMat_zero (d := 2) (K := ℝ) 0] at hg'
      rw [← hg']
      ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]
    exact congrFun (colMat_injective 0 hmat) i
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl11P₁ ![cl11P₁, realGen 1 1 1 * cl11P₁]
    (fun i ↦ by fin_cases i <;> [exact Ideal.subset_span rfl;
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)])
    hli hdim, hdim⟩

/-- General algebraic spinor $\Psi = (s_1 + s_2 \mathbf{e}_2) P_1$ in $Cl_{1,1}$. -/
noncomputable def cl11Spinor (s : Fin 2 → ℝ) : RealCl 1 1 :=
  (s 0 • 1 + s 1 • realGen 1 1 1) * cl11P₁

/-- Definitional unfolding of `cl11Spinor`. -/
theorem cl11Spinor_def (s : Fin 2 → ℝ) :
    cl11Spinor s = (s 0 • 1 + s 1 • realGen 1 1 1) * cl11P₁ := by rfl

/-- Corrected matrix representation $\hat{\Psi} = s_1 E_{11} + s_2 E_{21}$ of `cl11Spinor s`. -/
theorem cl11AlgEquiv_spinor (s : Fin 2 → ℝ) :
    cl11AlgEquiv (cl11Spinor s) =
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 1 0 ∧
      cl11AlgEquiv (cl11Spinor s) = colMat 0 s := by
  have h1 : cl11AlgEquiv (cl11Spinor s) =
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 1 0 := by
    rw [cl11Spinor_def, map_mul, map_add, map_smul, map_smul, map_one, cl11AlgEquiv_cl11P₁,
      cl11AlgEquiv_gens.2]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, matE_apply]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext r c; fin_cases r <;> fin_cases c <;> simp [colMat_apply, matE_apply]

/-- Squared spinor norm in $Cl_{1,1}$:
$\|\Psi\|^2 = \langle\mathbf{e}_1 \widetilde{\Psi} \mathbf{e}_1 \Psi\rangle_0 =
\frac{1}{2}(s_1^2 + s_2^2)$. -/
theorem cl11Spinor_normSq (s : Fin 2 → ℝ) :
    realSpinorNormSq 1 1 (cl11Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 1 1)
          (realGen 1 1 0 * CliffordAlgebra.reverse (cl11Spinor s) *
            realGen 1 1 0 * cl11Spinor s) ∧
      realSpinorNormSq 1 1 (cl11Spinor s) = (2⁻¹ : ℝ) * (s 0 ^ 2 + s 1 ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hdag := realDagger_eq_posBlade_reverse (p := 1) (q := 1) odd_one (cl11Spinor s)
    rw [posIndexFinset_one, realBlade_singleton, pow_zero, one_smul] at hdag
    rw [realSpinorNormSq_def, hdag]
  · have hadj : ∀ i : Fin (1 + 1),
        (cl11AlgEquiv.toAlgHom (realGen 1 1 i))ᴴ =
          TauCeti.realCliffordWeight 1 1 i • cl11AlgEquiv.toAlgHom (realGen 1 1 i) := fun i ↦ by
      change (cl11AlgEquiv (realGen 1 1 i))ᴴ =
        TauCeti.realCliffordWeight 1 1 i • cl11AlgEquiv (realGen 1 1 i)
      rw [cl11AlgEquiv_apply_eq]; exact cl11Lift_adj i
    have htr := (realSpinorNormSq_eq_two_inv_pow_mul_trace cl11AlgEquiv.toAlgHom
      cl11AlgEquiv.injective hadj cl11AlgEquiv_cl11P₁ cl11_scalarTrace_P₁
      (cl11AlgEquiv_spinor s).2 (a := s 0 ^ 2 + s 1 ^ 2)
      (by simp [Fin.sum_univ_two, pow_two])).1
    simpa [pow_one] using htr

/-- Counterexample for the row-6 spinor matrix print in $Cl_{1,1}$ (`spinorTables.tex` line 161):
for $s = (0, 1)$, $\hat{\Psi} = E_{21} \neq s_1 E_{11} + s_2 E_{12} = E_{12}$, and
$E_{12} \notin M_2(\mathbb{R}) E_{11}$. -/
theorem cl11_row6_erratum_counterexample :
    let s : Fin 2 → ℝ := ![0, 1]
    cl11AlgEquiv (cl11Spinor s) ≠
        s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 0 1 ∧
      s 0 • (matE 0 0 : Matrix (Fin 2) (Fin 2) ℝ) + s 1 • matE 0 1 ∉
        (Ideal.span {cl11AlgEquiv cl11P₁} : Ideal (Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro s
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h10 := congrFun (congrFun h 1) 0
    rw [(cl11AlgEquiv_spinor s).1] at h10
    simp [s, matE_apply] at h10
  · rw [cl11AlgEquiv_cl11P₁, mem_span_matE_iff_col_eq_zero 0] at hmem
    have h01 := hmem 0 1 (by decide)
    simp [s, matE_apply] at h01

/-! ### Real spinor table for $Cl_{0,2} [\mathbb{H}]$ -/

/-- Trivial primitive idempotent $P_1 = 1$ in $Cl_{0,2}$. -/
def cl02P : RealCl 0 2 := 1

/-- Definitional unfolding of `cl02P`. -/
theorem cl02P_def : cl02P = 1 := by rfl

/-- `cl02P` is an idempotent in $Cl_{0,2}$. -/
theorem isIdempotentElem_cl02P : IsIdempotentElem cl02P := by
  rw [IsIdempotentElem, cl02P_def, one_mul]

private def cl02Coeff : Fin (0 + 2) → Fin 1 → ℍ[ℝ] := ![fun _ ↦ quatQ1, fun _ ↦ quatQ2]

private noncomputable def cl02Lift : RealCl 0 2 →ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  monoGenLiftReal (p := 0) (q := 2) (d := 1) (D := ℍ[ℝ])
    (fun _ _ ↦ 0) cl02Coeff
    (fun _ r ↦ (Fin.fin_one_eq_zero r).symm)
    (fun i r ↦ by
      fin_cases i <;> fin_cases r <;>
        rw [TauCeti.realCliffordWeight_of_le (by decide)] <;>
        (ext <;> simp [cl02Coeff]))
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; rfl; rfl; exact absurd rfl hij])
    (fun i j hij r ↦ by
      fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; (ext <;> simp [cl02Coeff]);
          (ext <;> simp [cl02Coeff]); exact absurd rfl hij])

private lemma cl02Lift_adj (i : Fin (0 + 2)) :
    (cl02Lift (realGen 0 2 i))ᴴ =
      TauCeti.realCliffordWeight 0 2 i • cl02Lift (realGen 0 2 i) :=
  monoGenLiftReal_adj _ _ _ _ _ _ (fun j r ↦ by
    fin_cases j <;> fin_cases r <;> rw [TauCeti.realCliffordWeight_of_le (by decide)] <;>
      (ext <;> simp [cl02Coeff, quatQ1_def, quatQ2_def])) i

private lemma cl02Lift_blade01 : cl02Lift (realBlade 0 2 {0, 1}) = quatQ3 • matE 0 0 := by
  rw [realBlade_pair (by decide : (0 : Fin 2) < 1), map_mul, cl02Lift, monoGenLiftReal_gen,
    monoGenLiftReal_gen]
  apply Matrix.ext; intro r c; fin_cases r; fin_cases c; apply QuaternionAlgebra.ext <;>
    simp [cl02Coeff, monoMat_apply, matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

/-- $\mathbb{R}$-algebra isomorphism $Cl_{0,2} \simeq_{\mathbb{R}} \mathbb{H}(1)$. -/
noncomputable def cl02AlgEquiv : RealCl 0 2 ≃ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℍ[ℝ] :=
  realClAlgEquivOfColSpan (p := 0) (q := 2) (d := 1) (D := ℍ[ℝ]) 0 cl02Lift
    (by rw [finrank_quaternion_real]; norm_num) cl02Lift_adj
    (colSpan_of_basis_quat 0 cl02Lift ![1] ![realGen 0 2 0] ![realGen 0 2 1]
      ![realBlade 0 2 {0, 1}]
      (fun i ↦ by
        fin_cases i
        apply Matrix.ext; intro r c; fin_cases r; fin_cases c
        apply QuaternionAlgebra.ext <;> simp [colMat_apply])
      (fun i ↦ by
        fin_cases i; dsimp
        rw [cl02Lift, monoGenLiftReal_gen]
        apply Matrix.ext; intro r c; fin_cases r; fin_cases c
        apply QuaternionAlgebra.ext <;> simp [cl02Coeff, monoMat_apply, colMat_apply, quatQ1_def])
      (fun i ↦ by
        fin_cases i; dsimp
        rw [cl02Lift, monoGenLiftReal_gen]
        apply Matrix.ext; intro r c; fin_cases r; fin_cases c
        apply QuaternionAlgebra.ext <;> simp [cl02Coeff, monoMat_apply, colMat_apply, quatQ2_def])
      (fun i ↦ by
        fin_cases i; dsimp
        rw [cl02Lift_blade01]
        apply Matrix.ext; intro r c; fin_cases r; fin_cases c
        apply QuaternionAlgebra.ext <;> simp [matE_apply, colMat_apply, quatQ3_def]))

private lemma cl02AlgEquiv_apply_eq (x : RealCl 0 2) : cl02AlgEquiv x = cl02Lift x :=
  realClAlgEquivOfColSpan_apply (p := 0) (q := 2) (d := 1) (D := ℍ[ℝ]) 0 cl02Lift _ cl02Lift_adj _
    x

/-- Generator images under `cl02AlgEquiv`: $\mathbf{e}_1 \mapsto q_1 E_{11}$,
$\mathbf{e}_2 \mapsto q_2 E_{11}$, $\mathbf{e}_{12} \mapsto q_3 E_{11}$, $P_1 \mapsto E_{11}$. -/
@[simp]
theorem cl02AlgEquiv_gens :
    cl02AlgEquiv (realGen 0 2 0) = quatQ1 • matE 0 0 ∧
      cl02AlgEquiv (realGen 0 2 1) = quatQ2 • matE 0 0 ∧
      cl02AlgEquiv (realBlade 0 2 {0, 1}) = quatQ3 • matE 0 0 ∧
      cl02AlgEquiv cl02P = matE 0 0 := by
  refine ⟨?_, ?_, by rw [cl02AlgEquiv_apply_eq, cl02Lift_blade01], ?_⟩
  · rw [cl02AlgEquiv_apply_eq, cl02Lift, monoGenLiftReal_gen]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [cl02Coeff, monoMat_apply, matE_apply, quatQ1_def]
  · rw [cl02AlgEquiv_apply_eq, cl02Lift, monoGenLiftReal_gen]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [cl02Coeff, monoMat_apply, matE_apply, quatQ2_def]
  · rw [cl02P_def, map_one]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [matE_apply]

/-- `cl02P` is a primitive idempotent in $Cl_{0,2}$. -/
theorem isPrimitiveIdempotent_cl02P : TauCeti.IsPrimitiveIdempotent cl02P :=
  isPrimitiveIdempotent_of_algEquiv_matE 0 cl02AlgEquiv cl02AlgEquiv_gens.2.2.2

/-- Canonical ring isomorphism identifying the corner ring $P_1 Cl_{0,2} P_1$ with $\mathbb{H}$. -/
noncomputable def cl02CornerRingEquiv : isIdempotentElem_cl02P.Corner ≃+* ℍ[ℝ] :=
  cornerRingEquivOfMapMatE 0 cl02AlgEquiv.toRingEquiv isIdempotentElem_cl02P
    cl02AlgEquiv_gens.2.2.2

/-- Evaluation of `cl02CornerRingEquiv` at the `(0, 0)` matrix entry. -/
@[simp]
theorem cl02CornerRingEquiv_apply (x : isIdempotentElem_cl02P.Corner) :
    cl02CornerRingEquiv x = cl02AlgEquiv x.1 0 0 :=
  cornerRingEquivOfMapMatE_apply 0 cl02AlgEquiv.toRingEquiv isIdempotentElem_cl02P
    cl02AlgEquiv_gens.2.2.2 x

/-- Corrected $\mathbb{R}$-basis `![1, realGen 0 2 0, realGen 0 2 1, realBlade 0 2 {0, 1}]`
spanning `Ideal.span {cl02P}` (dimension 4) and mapping to `![1, q₁, q₂, q₃] • matE 0 0`. -/
theorem span_cl02Basis_eq_ideal :
    let B : Fin 4 → RealCl 0 2 := ![1, realGen 0 2 0, realGen 0 2 1, realBlade 0 2 {0, 1}]
    LinearIndependent ℝ B ∧
      Submodule.span ℝ (Set.range B) =
        (Ideal.span {cl02P} : Ideal (RealCl 0 2)).restrictScalars ℝ ∧
      (Ideal.span {cl02P} : Ideal (RealCl 0 2)) = ⊤ ∧
      Module.finrank ℝ (Ideal.span {cl02P} : Ideal (RealCl 0 2)) = 4 ∧
      ∀ i : Fin 4, cl02AlgEquiv (B i) = ![(1 : ℍ[ℝ]), quatQ1, quatQ2, quatQ3] i • matE 0 0 := by
  intro B
  have htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 2) cl02P = (2 : ℝ)⁻¹ ^ 0 := by
    rw [cl02P_def, ← realBlade_empty 0 2, scalarTrace_realBlade]
    simp
  have hdim : Module.finrank ℝ (Ideal.span {cl02P} : Ideal (RealCl 0 2)) = 4 := by
    simpa using finrank_span_realCl_of_scalarTrace (p := 0) (q := 2) (k := 0) (by omega)
      isIdempotentElem_cl02P htr
  have hmap : ∀ i : Fin 4,
      cl02AlgEquiv (B i) = ![(1 : ℍ[ℝ]), quatQ1, quatQ2, quatQ3] i • matE 0 0 := fun i ↦ by
    fin_cases i
    · dsimp [B]; rw [map_one]
      apply Matrix.ext; intro r c; fin_cases r; fin_cases c
      apply QuaternionAlgebra.ext <;> simp [matE_apply]
    · simp [B]
    · simp [B]
    · simp [B]
  have hli : LinearIndependent ℝ B := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hmat := congrArg (fun x ↦ cl02AlgEquiv x 0 0) hg
    simp only [Fin.sum_univ_four, map_add, map_smul, hmap, Matrix.add_apply, Matrix.smul_apply,
      matE_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, map_zero, Matrix.zero_apply] at hmat
    have hq : (⟨g 0, g 1, g 2, g 3⟩ : ℍ[ℝ]) = 0 := by
      ext <;> simp [← hmat, quatQ1_def, quatQ2_def, quatQ3_def]
    have hre := congrArg QuaternionAlgebra.re hq
    have hi := congrArg QuaternionAlgebra.imI hq
    have hj := congrArg QuaternionAlgebra.imJ hq
    have hk := congrArg QuaternionAlgebra.imK hq
    simp at hre hi hj hk
    fin_cases i <;> assumption
  have htop : (Ideal.span {cl02P} : Ideal (RealCl 0 2)) = ⊤ := by
    rw [cl02P_def, Ideal.span_singleton_one]
  refine ⟨hli, ideal_span_eq_of_linearIndependent cl02P B
    (fun i ↦ by rw [htop]; trivial) hli hdim, htop, hdim, hmap⟩

/-- General spinor $\Psi = s_1 + s_2 \mathbf{e}_1 + s_3 \mathbf{e}_2 + s_4 \mathbf{e}_{12}$ in
$Cl_{0,2}$. -/
noncomputable def cl02Spinor (s : Fin 4 → ℝ) : RealCl 0 2 :=
  s 0 • 1 + s 1 • realGen 0 2 0 + s 2 • realGen 0 2 1 + s 3 • realBlade 0 2 {0, 1}

/-- Definitional unfolding of `cl02Spinor`. -/
theorem cl02Spinor_def (s : Fin 4 → ℝ) :
    cl02Spinor s =
      s 0 • 1 + s 1 • realGen 0 2 0 + s 2 • realGen 0 2 1 + s 3 • realBlade 0 2 {0, 1} := by rfl

/-- Quaternion matrix representation $\hat{\Psi} = (s_1 + s_2 q_1 + s_3 q_2 + s_4 q_3) E_{11}$
of `cl02Spinor s`. -/
theorem cl02AlgEquiv_spinor (s : Fin 4 → ℝ) :
    cl02AlgEquiv (cl02Spinor s) =
      (s 0 • (1 : ℍ[ℝ]) + s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3) • matE 0 0 := by
  rw [cl02Spinor_def, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_one, cl02AlgEquiv_gens.1, cl02AlgEquiv_gens.2.1, cl02AlgEquiv_gens.2.2.1]
  apply Matrix.ext; intro r c; fin_cases r; fin_cases c
  apply QuaternionAlgebra.ext <;> simp [matE_apply, quatQ1_def, quatQ2_def, quatQ3_def]

/-- Squared norm identities in $Cl_{0,2}$: $\cliffordconjugate{\Psi}\Psi =
(s_1^2 + s_2^2 + s_3^2 + s_4^2) \cdot 1$ and $\|\Psi\|^2 = s_1^2 + s_2^2 + s_3^2 + s_4^2$. -/
theorem cl02Spinor_normSq (s : Fin 4 → ℝ) :
    realSpinorNormSq 0 2 (cl02Spinor s) =
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm 0 2)
          (star (cl02Spinor s) * cl02Spinor s) ∧
      star (cl02Spinor s) * cl02Spinor s =
        (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) • (1 : RealCl 0 2) ∧
      realSpinorNormSq 0 2 (cl02Spinor s) = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 := by
  have hdag : ∀ x : RealCl 0 2, realDagger 0 2 x = star x := fun x ↦ by
    have hps := realDagger_eq_posBlade_star (p := 0) (q := 2) ⟨0, rfl⟩ x
    rw [posIndexFinset_zero, realBlade_empty, one_mul, mul_one] at hps
    simpa using hps
  have hstar_mul : star (cl02Spinor s) * cl02Spinor s =
      (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) • (1 : RealCl 0 2) := by
    apply cl02AlgEquiv.injective
    have hadj : ∀ i : Fin (0 + 2),
        (cl02AlgEquiv.toAlgHom (realGen 0 2 i))ᴴ =
          TauCeti.realCliffordWeight 0 2 i • cl02AlgEquiv.toAlgHom (realGen 0 2 i) := fun i ↦ by
      change (cl02AlgEquiv (realGen 0 2 i))ᴴ =
        TauCeti.realCliffordWeight 0 2 i • cl02AlgEquiv (realGen 0 2 i)
      rw [cl02AlgEquiv_apply_eq]; exact cl02Lift_adj i
    have hconj : cl02AlgEquiv (star (cl02Spinor s)) = (cl02AlgEquiv (cl02Spinor s))ᴴ := by
      rw [← hdag]
      exact realClLift_realDagger cl02AlgEquiv.toAlgHom hadj (cl02Spinor s)
    let q : ℍ[ℝ] := ⟨s 0, s 1, s 2, s 3⟩
    have hq_eq : s 0 • (1 : ℍ[ℝ]) + s 1 • quatQ1 + s 2 • quatQ2 + s 3 • quatQ3 = q := by
      ext <;> simp [q, quatQ1_def, quatQ2_def, quatQ3_def]
    have hmul : (q • (matE 0 0 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]))ᴴ * (q • matE 0 0) =
        (star q * q) • matE 0 0 := by
      apply Matrix.ext; intro r c; fin_cases r; fin_cases c
      apply QuaternionAlgebra.ext <;> simp [Matrix.mul_apply, matE_apply]
    rw [map_mul, hconj, cl02AlgEquiv_spinor, hq_eq, hmul, star_mul_self_quat,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [q, matE_apply]
  refine ⟨by rw [realSpinorNormSq_def, hdag], hstar_mul, ?_⟩
  rw [realSpinorNormSq_def, hdag, hstar_mul, map_smul, ← realBlade_empty 0 2, scalarTrace_realBlade]
  simp

/-- Counterexample for row 2 of $Cl_{0,2}$ (`spinorTables.tex` line 108, which prints
$\{1, \mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$): $\mathbb{R}^{0,2}$ has dimension $2$ so no
three linearly independent vectors exist, `(2 : Fin (0 + 2)) = 0`, and the missing fourth corner
basis element is $\mathbf{e}_{12}$, which squares to $-1$ and maps to $q_3 E_{11}$. -/
theorem cl02_row2_erratum_counterexample :
    (¬ ∃ v : Fin 3 → (Fin (0 + 2) → ℝ), LinearIndependent ℝ v) ∧
      (2 : Fin (0 + 2)) = 0 ∧
      realGen 0 2 2 = realGen 0 2 0 ∧
      realBlade 0 2 {0, 1} * realBlade 0 2 {0, 1} = -1 ∧
      cl02AlgEquiv (realBlade 0 2 {0, 1}) = quatQ3 • matE 0 0 := by
  refine ⟨?_, by decide, congrArg (realGen 0 2) (by decide), ?_, cl02AlgEquiv_gens.2.2.1⟩
  · rintro ⟨v, hv⟩
    have h := hv.fintype_card_le_finrank
    simp at h
  · apply cl02AlgEquiv.injective
    rw [map_mul, cl02AlgEquiv_gens.2.2.1, map_neg, map_one]
    apply Matrix.ext; intro r c; fin_cases r; fin_cases c
    apply QuaternionAlgebra.ext <;> simp [Matrix.mul_apply, matE_apply, quatQ3_def]

end Papers.arxiv_2412_14677
