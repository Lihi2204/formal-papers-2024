module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite-Dimensional Subspace Complements and Matrix Liftings

Hahn–Banach dual-basis complement decompositions $\mathcal{X} \simeq \mathcal{Y} 	imes
\mathcal{Z}$ for finite-dimensional subspaces $\mathcal{Y} \subseteq \mathcal{X}$ and triple-Jordan
ascent/descent lifting lemmas for operators lifted from $M_m(\mathbb{F})$ to
$\mathcal{B}(\mathcal{X})$,
used in Section 2 (Lemma 2.6) of Hosseinzadeh and Petek (`arXiv:2402.19130`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19130.spanBasis`, `Papers.arxiv_2402_19130.basisExtendDual`,
  `Papers.arxiv_2402_19130.projOfDual`, `Papers.arxiv_2402_19130.complOfDual`,
  `Papers.arxiv_2402_19130.prodEquivOfDual`:
  Hahn–Banach dual functional extension and topological direct sum decomposition.
- `Papers.arxiv_2402_19130.liftMatY`, `Papers.arxiv_2402_19130.liftMat`,
  `Papers.arxiv_2402_19130.liftMat_integral_and_deg_ge`,
  `Papers.arxiv_2402_19130.restrictOp`:
  lifting $m 	imes m$ matrices to bounded operators on $\mathcal{X}$ and restricting invariant
  subspaces.
- `Papers.arxiv_2402_19130.nan_ascent_descent_eq`,
  `Papers.arxiv_2402_19130.operatorAscent_and_descent_nan_le_one_of_isUnit`,
  `Papers.arxiv_2402_19130.ana_ascent_descent_eq`,
  `Papers.arxiv_2402_19130.exists_nan_of_col_eq`:
  triple-product ascent and descent comparison between lifted operators and $m 	imes m$ blocks.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Proof of Lemma 2.6, block-matrix decompositions on
  $\mathcal{X} = \mathcal{Y} \oplus \mathcal{Z}$ (`\eqref{eq:110}`): `prodEquivOfDual`,
  `liftMat`, `nan_ascent_descent_eq`, `ana_ascent_descent_eq`, `exists_nan_of_col_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section FiniteDimExtension

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Basis on the span of a linearly independent finite tuple in `X`. -/
noncomputable def spanBasis {m : ℕ} {v : Fin m → X} (hli : LinearIndependent 𝕜 v) :
    Module.Basis (Fin m) 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
  Module.Basis.span hli

theorem spanBasis_coe {m : ℕ} {v : Fin m → X} (hli : LinearIndependent 𝕜 v) (i : Fin m) :
    (spanBasis hli i : X) = v i := by
  simp [spanBasis, Module.Basis.span_apply]

/-- Hahn–Banach continuous extension of the `i`-th coordinate functional on `Y` to `X`. -/
noncomputable def basisExtendDual {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (i : Fin m) : StrongDual 𝕜 X :=
  have : FiniteDimensional 𝕜 Y := Module.Finite.of_basis b
  Classical.choose (exists_extension_norm_eq Y (b.coord i).toContinuousLinearMap)

theorem basisExtendDual_apply {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (i : Fin m) (y : Y) :
    basisExtendDual b i (y : X) = b.coord i y := by
  have : FiniteDimensional 𝕜 Y := Module.Finite.of_basis b
  exact (Classical.choose_spec (exists_extension_norm_eq Y (b.coord i).toContinuousLinearMap)).1 y

theorem basisExtendDual_basis {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (i j : Fin m) :
    basisExtendDual b i (b j : X) = if i = j then 1 else 0 := by
  rw [basisExtendDual_apply, b.coord_apply, b.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem dual_coord_of_basis {m : ℕ} {Y : Submodule 𝕜 X} (b : Module.Basis (Fin m) 𝕜 Y)
    {f : Fin m → StrongDual 𝕜 X}
    (hbasis : ∀ i j : Fin m, f i (b j : X) = if i = j then 1 else 0)
    (i : Fin m) (y : Y) : f i (y : X) = b.coord i y := by
  conv_lhs => rw [← b.sum_repr y]
  rw [Submodule.coe_sum, map_sum]
  simp only [Submodule.coe_smul, map_smul, hbasis, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- Continuous projection onto `Y` induced by a dual coordinate family `f`. -/
noncomputable def projOfDual {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X) : X →L[𝕜] Y :=
  ∑ i : Fin m, (f i).smulRight (b i)

theorem projOfDual_apply {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X) (x : X) :
    projOfDual b f x = ∑ i : Fin m, f i x • b i := by
  simp [projOfDual, ContinuousLinearMap.smulRight_apply]

theorem projOfDual_coe_eq_self {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y) (y : Y) :
    projOfDual b f (y : X) = y := by
  rw [projOfDual_apply]; simp only [hf]; exact b.sum_repr y

theorem dual_eq_zero_of_projOfDual_eq_zero {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X) {x : X}
    (hx : projOfDual b f x = 0) (i : Fin m) : f i x = 0 := by
  have hi := congrArg (fun y : Y ↦ b.coord i y) hx
  rw [projOfDual_apply, map_sum, map_zero] at hi
  simpa [Finsupp.single_apply] using hi

/-- Closed complementary subspace to `Y` given by the kernel of `projOfDual b f`. -/
noncomputable def complOfDual {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X) : Submodule 𝕜 X :=
  LinearMap.ker ((projOfDual b f : X →L[𝕜] Y) : X →ₗ[𝕜] Y)

theorem mem_complOfDual_iff {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X) (x : X) :
    x ∈ complOfDual b f ↔ projOfDual b f x = 0 :=
  LinearMap.mem_ker

/-- Continuous linear equivalence between `Y × complOfDual b f` and `X`. -/
noncomputable def prodEquivOfDual {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y) :
    (Y × complOfDual b f) ≃L[𝕜] X :=
  let toF : (Y × complOfDual b f) →L[𝕜] X :=
    Y.subtypeL.comp (ContinuousLinearMap.fst 𝕜 Y (complOfDual b f)) +
      (complOfDual b f).subtypeL.comp (ContinuousLinearMap.snd 𝕜 Y (complOfDual b f))
  let invF : X →L[𝕜] (Y × complOfDual b f) :=
    (projOfDual b f).prod
      ((ContinuousLinearMap.id 𝕜 X - Y.subtypeL.comp (projOfDual b f)).codRestrict
        (complOfDual b f) fun x ↦ by
          rw [mem_complOfDual_iff, sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
            map_sub, projOfDual_coe_eq_self b hf, sub_self])
  ContinuousLinearEquiv.equivOfInverse toF invF
    (fun ⟨y, z⟩ ↦ by
      have hz : projOfDual b f (z : X) = 0 := (mem_complOfDual_iff b f z).mp z.2
      have hsum : projOfDual b f ((y : X) + (z : X)) = y := by
        rw [map_add, projOfDual_coe_eq_self b hf, hz, add_zero]
      refine Prod.ext hsum (Subtype.ext ?_)
      change (y : X) + (z : X) - (projOfDual b f ((y : X) + (z : X)) : X) = (z : X)
      rw [hsum, add_sub_cancel_left])
    (fun x ↦ add_sub_cancel _ _)

/-- Continuous endomorphism on `Y` represented by matrix `M` in basis `b`. -/
noncomputable def liftMatY {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M : Matrix (Fin m) (Fin m) 𝕜) : Y →L[𝕜] Y :=
  have : FiniteDimensional 𝕜 Y := Module.Finite.of_basis b
  (Matrix.toLin b b M).toContinuousLinearMap

theorem liftMatY_zero {m : ℕ} {Y : Submodule 𝕜 X} (b : Module.Basis (Fin m) 𝕜 Y) :
    liftMatY b 0 = 0 :=
  ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (map_zero (Matrix.toLin b b)) y

theorem liftMatY_apply_basis {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) :
    liftMatY b M (b j) = ∑ i : Fin m, M i j • b i :=
  Matrix.toLin_self b b M j

theorem liftMatY_mul {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M₁ M₂ : Matrix (Fin m) (Fin m) 𝕜) :
    liftMatY b (M₁ * M₂) = liftMatY b M₁ * liftMatY b M₂ :=
  ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (Matrix.toLin_mul b b b M₁ M₂) y

theorem liftMatY_pow {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M : Matrix (Fin m) (Fin m) 𝕜) :
    ∀ k : ℕ, liftMatY b (M ^ k) = (liftMatY b M) ^ k
  | 0 => ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (Matrix.toLin_one b) y
  | k + 1 => by rw [pow_succ, pow_succ, liftMatY_mul, liftMatY_pow b M k]

theorem liftMatY_aeval {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M : Matrix (Fin m) (Fin m) 𝕜) (p : Polynomial 𝕜) :
    Polynomial.aeval (liftMatY b M) p = liftMatY b (Polynomial.aeval M p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
    exact ContinuousLinearMap.ext fun y ↦
      LinearMap.congr_fun (map_add (Matrix.toLin b b) _ _).symm y
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← liftMatY_pow]
    exact ContinuousLinearMap.ext fun y ↦
      LinearMap.congr_fun (map_smul (Matrix.toLin b b) c (M ^ n)).symm y

/-- Extension of `liftMatY b M` to `X` vanishing on `complOfDual b f`. -/
noncomputable def liftMat {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X)
    (M : Matrix (Fin m) (Fin m) 𝕜) : X →L[𝕜] X :=
  (Y.subtypeL.comp (liftMatY b M)).comp (projOfDual b f)

theorem liftMat_apply {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X)
    (M : Matrix (Fin m) (Fin m) 𝕜) (x : X) :
    liftMat b f M x = (liftMatY b M (projOfDual b f x) : X) := by
  rfl

theorem liftMat_coe {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (M : Matrix (Fin m) (Fin m) 𝕜) (y : Y) :
    liftMat b f M (y : X) = (liftMatY b M y : X) := by
  simp [liftMat, projOfDual_coe_eq_self b hf]

theorem liftMat_compl {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X)
    (M : Matrix (Fin m) (Fin m) 𝕜) (z : complOfDual b f) :
    liftMat b f M (z : X) = 0 := by
  have hz : projOfDual b f (z : X) = 0 := (mem_complOfDual_iff b f z).mp z.2
  simp [liftMat, hz]

theorem liftMat_pow_coe {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (M : Matrix (Fin m) (Fin m) 𝕜) (y : Y) :
    ∀ k : ℕ, ((liftMat b f M) ^ k) (y : X) = (((liftMatY b M) ^ k) y : X)
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_succ']
    change liftMat b f M (((liftMat b f M) ^ k) (y : X)) = _
    rw [liftMat_pow_coe b hf M y k, liftMat_coe b hf]; rfl

theorem liftMat_aeval_coe {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (M : Matrix (Fin m) (Fin m) 𝕜) (q : Polynomial 𝕜) (y : Y) :
    Polynomial.aeval (liftMat b f M) q (y : X) = (Polynomial.aeval (liftMatY b M) q y : X) := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    simp only [map_add, add_apply, Submodule.coe_add, ihp, ihr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, Submodule.coe_smul, liftMat_pow_coe b hf]

theorem liftMat_integral_and_deg_ge {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (M : Matrix (Fin m) (Fin m) 𝕜) (hM_deg : 3 ≤ (minpoly 𝕜 M).natDegree) :
    IsIntegral 𝕜 (liftMat b f M) ∧ 3 ≤ (minpoly 𝕜 (liftMat b f M)).natDegree := by
  set N := liftMat b f M
  let p : Polynomial 𝕜 := Polynomial.X * minpoly 𝕜 M
  have hp_monic : p.Monic :=
    Polynomial.monic_X.mul (minpoly.monic (Algebra.IsIntegral.isIntegral M))
  have hp_N : Polynomial.aeval N p = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    let y : Y := projOfDual b f x
    let z : complOfDual b f := ⟨x - (y : X), by
      rw [mem_complOfDual_iff, map_sub, projOfDual_coe_eq_self b hf, sub_self]⟩
    have hxyz : x = (y : X) + (z : X) := (add_sub_cancel _ _).symm
    have hy0 : Polynomial.aeval N p (y : X) = 0 := by
      rw [liftMat_aeval_coe b hf]
      simp [p, map_mul, liftMatY_aeval, minpoly.aeval, liftMatY_zero]
    have hz0 : Polynomial.aeval N p (z : X) = 0 := by
      have hp' : p = minpoly 𝕜 M * Polynomial.X := mul_comm _ _
      rw [hp', map_mul, Polynomial.aeval_X]
      change Polynomial.aeval N (minpoly 𝕜 M) (N (z : X)) = 0
      rw [liftMat_compl b f M z, map_zero]
    rw [hxyz, map_add, hy0, hz0, add_zero, zero_apply]
  have hint : IsIntegral 𝕜 N := ⟨p, hp_monic, hp_N⟩
  refine ⟨hint, ?_⟩
  have hmin_Y : Polynomial.aeval (liftMatY b M) (minpoly 𝕜 N) = 0 :=
    ContinuousLinearMap.ext fun y ↦ Subtype.ext (by
      rw [← liftMat_aeval_coe b hf]
      change Polynomial.aeval N (minpoly 𝕜 N) (y : X) = 0
      rw [minpoly.aeval, zero_apply])
  have hmin_M : Polynomial.aeval M (minpoly 𝕜 N) = 0 := by
    rw [liftMatY_aeval] at hmin_Y
    apply (Matrix.toLin b b).injective
    rw [map_zero]; exact LinearMap.ext fun y ↦ DFunLike.congr_fun hmin_Y y
  exact hM_deg.trans
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd 𝕜 M hmin_M) (minpoly.ne_zero hint))

/-- Restriction of an invariant bounded operator `A` on `X` to a closed/finite-dim submodule `Y`. -/
@[expose] noncomputable def restrictOp {Y : Submodule 𝕜 X} (A : X →L[𝕜] X)
    (hinv : ∀ y : Y, A (y : X) ∈ Y) : Y →L[𝕜] Y where
  toLinearMap := A.toLinearMap.restrict (fun y hy ↦ hinv ⟨y, hy⟩)
  cont := Continuous.subtype_mk (A.continuous.comp continuous_subtype_val) _

theorem restrictOp_apply {Y : Submodule 𝕜 X} (A : X →L[𝕜] X)
    (hinv : ∀ y : Y, A (y : X) ∈ Y) (y : Y) : (restrictOp A hinv y : X) = A (y : X) := rfl

theorem restrictOp_eq_liftMatY {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y)
    {M : Matrix (Fin m) (Fin m) 𝕜}
    (hMA : LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M) :
    restrictOp A hinv = liftMatY b M := by
  subst hMA
  exact ContinuousLinearMap.ext fun y ↦ (LinearMap.congr_fun
    (Matrix.toLin_toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) y).symm

theorem toMatrix_restrictOp_eq {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y)
    (M : Matrix (Fin m) (Fin m) 𝕜)
    (hcol : ∀ j : Fin m, A (b j : X) = ∑ i : Fin m, M i j • (b i : X)) :
    LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M := by
  ext i j; rw [LinearMap.toMatrix_apply]
  have h1 : ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) (b j) = ∑ k : Fin m, M k j • b k := by
    apply Subtype.ext; rw [ContinuousLinearMap.coe_coe, restrictOp_apply, hcol j, Submodule.coe_sum]
    rfl
  rw [h1, map_sum]; simp [Finsupp.single_apply]

theorem inv_of_col {m : ℕ} {Y : Submodule 𝕜 X} (b : Module.Basis (Fin m) 𝕜 Y)
    (A : X →L[𝕜] X) (M : Matrix (Fin m) (Fin m) 𝕜)
    (hcol : ∀ j : Fin m, A (b j : X) = ∑ i : Fin m, M i j • (b i : X)) (y : Y) :
    A (y : X) ∈ Y := by
  rw [← b.sum_repr y, Submodule.coe_sum, map_sum]
  refine Submodule.sum_mem Y fun j _ ↦ ?_
  rw [Submodule.coe_smul, map_smul, hcol j]
  exact Submodule.smul_mem Y _ (Submodule.sum_mem Y fun i _ ↦ Submodule.smul_mem Y _ (b i).2)

theorem toMatrix_restrictOp_shift_eq {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (A : X →L[𝕜] X) (hinvA : ∀ y : Y, A (y : X) ∈ Y)
    (M : Matrix (Fin m) (Fin m) 𝕜)
    (hcol : ∀ j : Fin m, A (b j : X) = ∑ i : Fin m, M i j • (b i : X)) (w : 𝕜) :
    LinearMap.toMatrix b b
      ((restrictOp (w • ContinuousLinearMap.id 𝕜 X + A)
        (fun y ↦ Y.add_mem (Y.smul_mem w y.2) (hinvA y)) : Y →L[𝕜] Y) :
        Y →ₗ[𝕜] Y) = w • 1 + M := by
  refine toMatrix_restrictOp_eq b _ _ _ fun j ↦ ?_
  simp [hcol j, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_smul,
    Finset.sum_add_distrib]

theorem operatorAscent_and_descent_liftMatY {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (M : Matrix (Fin m) (Fin m) 𝕜) :
    operatorAscent (liftMatY b M) = matrixAscent M ∧
      operatorDescent (liftMatY b M) = matrixDescent M := by
  have hmat : LinearMap.toMatrix b b ((liftMatY b M : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M :=
    LinearMap.toMatrix_toLin b b M
  exact ⟨(operatorAscent_eq_matrixAscent b (liftMatY b M)).trans (by rw [hmat]),
    (operatorDescent_eq_matrixDescent b (liftMatY b M)).trans (by rw [hmat])⟩

theorem conj_prodMap_eq {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y) (T : X →L[𝕜] X)
    (M : Matrix (Fin m) (Fin m) 𝕜)
    (hT : ∀ (y : Y) (z : complOfDual b f), T ((y : X) + (z : X)) = (liftMatY b M y : X)) :
    (prodEquivOfDual b hf).symm.toContinuousLinearMap.comp
        (T.comp (prodEquivOfDual b hf).toContinuousLinearMap) =
      (liftMatY b M).prodMap (0 : complOfDual b f →L[𝕜] complOfDual b f) := by
  refine ContinuousLinearMap.ext fun ⟨y, z⟩ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    (prodEquivOfDual b hf).symm_apply_eq]
  change T ((y : X) + (z : X)) = (liftMatY b M y : X) + 0
  rw [hT y z, add_zero]

theorem liftMat_mul_conj {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y)
    {M_A : Matrix (Fin m) (Fin m) 𝕜}
    (hMA : LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M_A)
    (M_N : Matrix (Fin m) (Fin m) 𝕜) :
    let N := liftMat b f M_N
    (prodEquivOfDual b hf).symm.toContinuousLinearMap.comp
        ((N * A * N).comp (prodEquivOfDual b hf).toContinuousLinearMap) =
      (liftMatY b (M_N * M_A * M_N)).prodMap (0 : complOfDual b f →L[𝕜] complOfDual b f) := by
  set N := liftMat b f M_N
  have hres := restrictOp_eq_liftMatY b A hinv hMA
  refine conj_prodMap_eq b hf (N * A * N) (M_N * M_A * M_N) fun y z ↦ ?_
  have hNy : N ((y : X) + (z : X)) = (liftMatY b M_N y : X) := by
    rw [map_add, liftMat_coe b hf, liftMat_compl, add_zero]
  rw [liftMatY_mul, liftMatY_mul]
  change N (A (N ((y : X) + (z : X)))) = (liftMatY b M_N (liftMatY b M_A (liftMatY b M_N y)) : X)
  rw [hNy, ← restrictOp_apply A hinv, hres, liftMat_coe b hf]

theorem ascent_descent_of_prodMap_zero {U V : Type*} [AddCommGroup U] [Module 𝕜 U]
    [TopologicalSpace U] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    (e : X ≃L[𝕜] (U × V)) (T : X →L[𝕜] X) (TU : U →L[𝕜] U)
    (hconj : e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap) =
      TU.prodMap (0 : V →L[𝕜] V))
    {k : ℕ∞} (hk : 1 ≤ k) (ha : operatorAscent TU = k) (hd : operatorDescent TU = k) :
    operatorAscent T = k ∧ operatorDescent T = k :=
  ⟨by have hc := operatorAscent_conjCLE e T
      rw [hconj, operatorAscent_prodMap_zero_of_one_le (ha ▸ hk), ha] at hc; exact hc.symm,
   by have hc := operatorDescent_conjCLE e T
      rw [hconj, operatorDescent_prodMap_zero_of_one_le (hd ▸ hk), hd] at hc; exact hc.symm⟩

theorem nan_ascent_descent_eq {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y)
    {M_A M_N : Matrix (Fin m) (Fin m) 𝕜}
    (hMA : LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M_A)
    {k : ℕ} (hk : 1 ≤ k)
    (ha : matrixAscent (M_N * M_A * M_N) = k) (hd : matrixDescent (M_N * M_A * M_N) = k) :
    operatorAscent (liftMat b f M_N * A * liftMat b f M_N) = k ∧
      operatorDescent (liftMat b f M_N * A * liftMat b f M_N) = k := by
  have had := operatorAscent_and_descent_liftMatY b (M_N * M_A * M_N)
  exact ascent_descent_of_prodMap_zero (prodEquivOfDual b hf).symm _ _
    (by simpa using liftMat_mul_conj b hf A hinv hMA M_N) (Nat.cast_le.mpr hk)
    (had.1.trans ha) (had.2.trans hd)

theorem operatorAscent_and_descent_nan_le_one_of_isUnit {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y) (M_N : Matrix (Fin m) (Fin m) 𝕜)
    (hu : IsUnit
      (M_N * LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) * M_N)) :
    operatorAscent (liftMat b f M_N * A * liftMat b f M_N) ≤ 1 ∧
      operatorDescent (liftMat b f M_N * A * liftMat b f M_N) ≤ 1 := by
  set e := (prodEquivOfDual b hf).symm; set N := liftMat b f M_N
  set M_A := LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  have hconj : e.toContinuousLinearMap.comp ((N * A * N).comp e.symm.toContinuousLinearMap) =
      (liftMatY b (M_N * M_A * M_N)).prodMap (0 : complOfDual b f →L[𝕜] complOfDual b f) := by
    simpa [e, M_A] using liftMat_mul_conj b hf A hinv (rfl : M_A = M_A) M_N
  have hbij : Function.Bijective (liftMatY b (M_N * M_A * M_N)) := by
    obtain ⟨U, hU⟩ := hu
    let Uinv : Matrix (Fin m) (Fin m) 𝕜 := ↑(U⁻¹ : (Matrix (Fin m) (Fin m) 𝕜)ˣ)
    have h1 : liftMatY b (M_N * M_A * M_N) * liftMatY b Uinv = liftMatY b 1 := by
      dsimp only [Uinv]; rw [← liftMatY_mul, ← hU, Units.mul_inv]
    have h2 : liftMatY b Uinv * liftMatY b (M_N * M_A * M_N) = liftMatY b 1 := by
      dsimp only [Uinv]; rw [← liftMatY_mul, ← hU, Units.inv_mul]
    have hid : ∀ y : Y, liftMatY b 1 y = y := fun y ↦ LinearMap.congr_fun (Matrix.toLin_one b) y
    exact ⟨fun y₁ y₂ hy ↦ by
        have h : (liftMatY b Uinv * liftMatY b (M_N * M_A * M_N)) y₁ =
            (liftMatY b Uinv * liftMatY b (M_N * M_A * M_N)) y₂ := congrArg (liftMatY b Uinv) hy
        rw [h2, hid, hid] at h; exact h,
      fun y ↦ ⟨liftMatY b Uinv y, by
        have h : (liftMatY b (M_N * M_A * M_N) * liftMatY b Uinv) y = y := by rw [h1, hid]
        exact h⟩⟩
  have ha0 := (injective_iff_operatorAscent_eq_zero _).mp hbij.1
  have hd0 := (surjective_iff_operatorDescent_eq_zero _).mp hbij.2
  refine ⟨?_, ?_⟩
  · have hc := operatorAscent_conjCLE e (N * A * N)
    rw [hconj, operatorAscent_prodMap, ha0, max_eq_right zero_le] at hc
    exact hc ▸ operatorAscent_zero_le_one
  · have hc := operatorDescent_conjCLE e (N * A * N)
    rw [hconj, operatorDescent_prodMap, hd0, max_eq_right zero_le] at hc
    exact hc ▸ operatorDescent_zero_le_one

theorem ana_ascent_descent_eq {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) {f : Fin m → StrongDual 𝕜 X}
    (hf : ∀ i (y : Y), f i (y : X) = b.coord i y)
    (A : X →L[𝕜] X) (hinv : ∀ y : Y, A (y : X) ∈ Y)
    {M_A M_N : Matrix (Fin m) (Fin m) 𝕜}
    (hMA : LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M_A)
    (hcompl : ∀ z : complOfDual b f, liftMat b f M_N (A (z : X)) = 0)
    {k : ℕ} (hk : 1 ≤ k)
    (ha : matrixAscent (M_A * M_N * M_A) = k) (hd : matrixDescent (M_A * M_N * M_A) = k) :
    operatorAscent (A * liftMat b f M_N * A) = k ∧
      operatorDescent (A * liftMat b f M_N * A) = k := by
  set N := liftMat b f M_N
  have hres := restrictOp_eq_liftMatY b A hinv hMA
  have hconj := conj_prodMap_eq b hf (A * N * A) (M_A * M_N * M_A) fun y z ↦ by
    rw [liftMatY_mul, liftMatY_mul]
    change A (N (A ((y : X) + (z : X)))) = (liftMatY b M_A (liftMatY b M_N (liftMatY b M_A y)) : X)
    rw [map_add, map_add, hcompl z, add_zero, ← restrictOp_apply A hinv, hres, liftMat_coe b hf,
      ← restrictOp_apply A hinv, hres]
  have had := operatorAscent_and_descent_liftMatY b (M_A * M_N * M_A)
  exact ascent_descent_of_prodMap_zero (prodEquivOfDual b hf).symm (A * N * A)
    (liftMatY b (M_A * M_N * M_A)) (by simpa using hconj) (Nat.cast_le.mpr hk)
    (had.1.trans ha) (had.2.trans hd)

/-- Every matrix lifting `liftMat b f M` has finite-dimensional range (contained in `Y`). -/
theorem finiteDimensional_range_liftMat {m : ℕ} {Y : Submodule 𝕜 X}
    (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X)
    (M : Matrix (Fin m) (Fin m) 𝕜) :
    FiniteDimensional 𝕜 (LinearMap.range ((liftMat b f M : X →L[𝕜] X) : Module.End 𝕜 X)) := by
  have hfinY : FiniteDimensional 𝕜 Y := Module.Finite.of_basis b
  have hle : LinearMap.range ((liftMat b f M : X →L[𝕜] X) : Module.End 𝕜 X) ≤ Y := by
    rintro _ ⟨x, rfl⟩
    exact (liftMatY b M (projOfDual b f x)).2
  exact Submodule.finiteDimensional_of_le hle

theorem exists_nan_of_col_eq {m : ℕ} {v : Fin m → X} (hli : LinearIndependent 𝕜 v)
    (A : X →L[𝕜] X) (M_A M_N : Matrix (Fin m) (Fin m) 𝕜)
    (hcolA : ∀ j : Fin m, A (v j) = ∑ i : Fin m, M_A i j • v i)
    (w : 𝕜) (hdeg_M : 3 ≤ (minpoly 𝕜 M_N).natDegree)
    {PA PB : (X →L[𝕜] X) → Prop}
    (hPA : ∀ {Y : Submodule 𝕜 X} (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X),
      (∀ i (y : Y), f i (y : X) = b.coord i y) → (hinv : ∀ y : Y, A (y : X) ∈ Y) →
      LinearMap.toMatrix b b ((restrictOp A hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = M_A →
      PA (liftMat b f M_N * A * liftMat b f M_N))
    (hPB : ∀ {Y : Submodule 𝕜 X} (b : Module.Basis (Fin m) 𝕜 Y) (f : Fin m → StrongDual 𝕜 X),
      (∀ i (y : Y), f i (y : X) = b.coord i y) →
      (hinv : ∀ y : Y, (w • ContinuousLinearMap.id 𝕜 X + A) (y : X) ∈ Y) →
      LinearMap.toMatrix b b
        ((restrictOp (w • ContinuousLinearMap.id 𝕜 X + A) hinv : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) =
        w • 1 + M_A →
      PB (liftMat b f M_N * (w • ContinuousLinearMap.id 𝕜 X + A) * liftMat b f M_N)) :
    let B : X →L[𝕜] X := w • ContinuousLinearMap.id 𝕜 X + A
    ∃ N : X →L[𝕜] X,
      IsIntegral 𝕜 N ∧ 3 ≤ (minpoly 𝕜 N).natDegree ∧
      FiniteDimensional 𝕜 (LinearMap.range (N : Module.End 𝕜 X)) ∧
      PA (N * A * N) ∧ PB (N * B * N) := by
  dsimp only
  let Y := Submodule.span 𝕜 (Set.range v)
  let b : Module.Basis (Fin m) 𝕜 Y := spanBasis hli
  have hcol' : ∀ j : Fin m, A (b j : X) = ∑ i : Fin m, M_A i j • (b i : X) := fun j ↦ by
    simpa [b, spanBasis_coe hli] using hcolA j
  have hinvA := inv_of_col b A M_A hcol'
  let f : Fin m → StrongDual 𝕜 X := fun i ↦ basisExtendDual b i
  have hf : ∀ i (y : Y), f i (y : X) = b.coord i y := fun i y ↦ basisExtendDual_apply b i y
  obtain ⟨hint, hdeg⟩ := liftMat_integral_and_deg_ge b hf M_N hdeg_M
  exact ⟨liftMat b f M_N, hint, hdeg, finiteDimensional_range_liftMat b f M_N,
    hPA b f hf hinvA (toMatrix_restrictOp_eq b A hinvA M_A hcol'),
    hPB b f hf (fun y ↦ Y.add_mem (Y.smul_mem w y.2) (hinvA y))
      (toMatrix_restrictOp_shift_eq b A hinvA M_A hcol' w)⟩

end FiniteDimExtension

end Papers.arxiv_2402_19130
