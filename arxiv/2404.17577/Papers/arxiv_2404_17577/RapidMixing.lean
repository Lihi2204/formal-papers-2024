module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Papers.arxiv_2404_17577.DensityStates
public import Papers.arxiv_2404_17577.SemigroupAppendix
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Rapid-Mixing Equivalence and Schrödinger-Picture Appendix (`arxiv-2404.17577`)

Appendix A rapid-mixing equivalence (`thm:rapid_mixing`) and matrix-representation remark
(`RoonSims_26.04.2024.tex` lines 1345–1382), proved under standard Lean axioms on top of
`DensityStates.lean`:
- Periodic points (`IsPeriodicPoint`, `isPeriodicPoint_iff_exp_nonneg`), Riesz representation
  (`rieszMatrixOfFunctional`), and bijection `periodicPoint_equiv_schrodinger`.
- Mixing coefficients `mixingCoeffWithProj` and `mixingCoeffToState`, plus the supremum identity
  `sup_state_apply_eq_two_mul_mixingCoeff` (`(1367)-(1370)`).
- Case-1 erratum in `thm:rapid_mixing`: concrete counterexample to the literal wording of
  `(b) → (a)` (`thm_rapid_mixing_literal_counterexample` on `Fin 2` with `L = 0`), repaired
  equivalence `thm_rapid_mixing` requiring a unique fixed density matrix, and a completely
  depolarizing non-vacuity witness on `Fin 2` (`thm_rapid_mixing_nonvacuity_finTwo`).
- Matrix transpose vs. conjugate-transpose remark (`rmk_rapid_mixing_transpose`).

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `L1346`: `IsPeriodicPoint`, `periodicPoint_equiv_schrodinger`.
- `(1350)`, `L1348–1351`: `mixingCoeffWithProj`, `mixingCoeffToState`.
- `(1367)–(1370)`: `sup_state_apply_eq_two_mul_mixingCoeff`.
- `\label{thm:rapid_mixing}`, `L1355–1378`: `thm_rapid_mixing_literal_counterexample`,
  `thm_rapid_mixing`, `thm_rapid_mixing_nonvacuity_finTwo`.
- Remark `L1380–1382`: `rmk_rapid_mixing_transpose`.

## Formalization Notes

In `thm:rapid_mixing` (`L1355–1361`), condition `(b)` asks only for the existence of a fixed
density matrix without uniqueness, under which `P₀ = T_{\phi, t}^\dagger` is not necessarily
rank one and `(b) → (a)` fails (`thm_rapid_mixing_literal_counterexample` with `L = 0` on
`M₂(ℂ)`). Requiring uniqueness of the fixed density matrix makes `(a) ↔ (b')` hold
(`thm_rapid_mixing`).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology ComplexOrder Matrix

namespace Papers.arxiv_2404_17577

/-! ### 1. Periodic points and Riesz bijection -/

section PeriodicPoints

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero vector `x` is a **periodic point** of `A : E →L[ℂ] E` with real frequency `lam` if
`A x = (i * lam) • x` (`L1346`). -/
def IsPeriodicPoint {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A : E →L[ℂ] E) (lam : ℝ) (x : E) : Prop :=
  x ≠ 0 ∧ A x = (Complex.I * (lam : ℂ)) • x

lemma isPeriodicPoint_def {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A : E →L[ℂ] E) (lam : ℝ) (x : E) :
    IsPeriodicPoint A lam x = (x ≠ 0 ∧ A x = (Complex.I * (lam : ℂ)) • x) := (rfl)

@[simp]
lemma isPeriodicPoint_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (A : E →L[ℂ] E) (lam : ℝ) (x : E) :
    IsPeriodicPoint A lam x ↔ x ≠ 0 ∧ A x = (Complex.I * (lam : ℂ)) • x := Iff.rfl

/-- Characterization of periodic points in semigroup form (`exp(t A) x = e^{i lam t} x` for all
`t ≥ 0`). -/
theorem isPeriodicPoint_iff_exp_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (lam : ℝ) (x : E) :
    IsPeriodicPoint A lam x ↔
      x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t →
        NormedSpace.exp ((t : ℂ) • A) x = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • x := by
  constructor
  · rintro ⟨hx0, hAx⟩
    refine ⟨hx0, fun t _ ↦ ?_⟩
    have hsm : ((t : ℂ) • A) x = (Complex.I * (lam : ℂ) * (t : ℂ)) • x := by
      rw [smul_apply, hAx, smul_smul]; ring_nf
    simpa [Complex.exp_eq_exp_ℂ] using
      ContinuousLinearMap.exp_apply_of_apply_eq_smul ((t : ℂ) • A) hsm
  · rintro ⟨hx0, hexp⟩
    refine ⟨hx0, ?_⟩
    let B : E →L[ℂ] E := A - (Complex.I * (lam : ℂ)) • ContinuousLinearMap.id ℂ E
    let t : ℝ := Real.log 2 / (2 * (‖B‖ + 1))
    have htpos : 0 < t := by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hnorm : ‖(t : ℂ) • B‖ < Real.log 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden : 0 < 2 * (‖B‖ + 1) := by positivity
      calc Real.log 2 / (2 * (‖B‖ + 1)) * ‖B‖
          < Real.log 2 / (2 * (‖B‖ + 1)) * (2 * (‖B‖ + 1)) := by
            apply mul_lt_mul_of_pos_left _ (div_pos hlog hden)
            linarith [norm_nonneg B]
        _ = Real.log 2 := div_mul_cancel₀ _ hden.ne'
    have hfix : NormedSpace.exp ((t : ℂ) • B) x = x := by
      have hsub : (t : ℂ) • B = (t : ℂ) • A +
          (-(Complex.I * (lam : ℂ) * (t : ℂ))) • ContinuousLinearMap.id ℂ E := by
        ext y
        simp only [B, smul_apply, add_apply]
        have hc : (t : ℂ) * (Complex.I * (lam : ℂ)) = Complex.I * (lam : ℂ) * (t : ℂ) := by ring
        change (t : ℂ) • (A y - (Complex.I * (lam : ℂ)) • y) =
          (t : ℂ) • A y + (-(Complex.I * (lam : ℂ) * (t : ℂ))) • y
        rw [smul_sub, smul_smul, hc, neg_smul, sub_eq_add_neg]
      have hc : Commute ((t : ℂ) • A)
          ((-(Complex.I * (lam : ℂ) * (t : ℂ))) • ContinuousLinearMap.id ℂ E) :=
        ((Commute.one_right A).smul_left (t : ℂ)).smul_right
          (-(Complex.I * (lam : ℂ) * (t : ℂ)))
      let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
      rw [hsub, NormedSpace.exp_add_of_commute hc]
      change NormedSpace.exp ((t : ℂ) • A)
        (NormedSpace.exp ((-(Complex.I * (lam : ℂ) * (t : ℂ))) •
          ContinuousLinearMap.id ℂ E) x) = x
      have hid : NormedSpace.exp ((-(Complex.I * (lam : ℂ) * (t : ℂ))) •
            ContinuousLinearMap.id ℂ E) x =
          Complex.exp (-(Complex.I * (lam : ℂ) * (t : ℂ))) • x := by
        simpa [Complex.exp_eq_exp_ℂ] using
          ContinuousLinearMap.exp_apply_of_apply_eq_smul
            ((-(Complex.I * (lam : ℂ) * (t : ℂ))) • ContinuousLinearMap.id ℂ E)
            (by simp : ((-(Complex.I * (lam : ℂ) * (t : ℂ))) • ContinuousLinearMap.id ℂ E) x =
              (-(Complex.I * (lam : ℂ) * (t : ℂ))) • x)
      rw [hid, map_smul, hexp t htpos.le, smul_smul, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_smul]
    have hBx : ((t : ℂ) • B) x = 0 := (ContinuousLinearMap.exp_apply_eq_self_iff hnorm).mp hfix
    rw [smul_apply] at hBx
    have hBx0 : B x = 0 :=
      (smul_eq_zero.mp hBx).resolve_left (Complex.ofReal_ne_zero.mpr htpos.ne')
    exact sub_eq_zero.mp hBx0

omit [DecidableEq ι] in
/-- Whether `ContinuousLinearMap.precomp ℂ L` admits a nonzero-frequency periodic point
(`λ ∈ ℝ, λ ≠ 0`). -/
def HasNonzeroPeriodicPointPrecomp (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) : Prop :=
  ∃ (lam : ℝ) (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)),
    lam ≠ 0 ∧ IsPeriodicPoint
      (ContinuousLinearMap.precomp ℂ L :
        StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ))
      lam θ

omit [Fintype ι] [DecidableEq ι] in
lemma hasNonzeroPeriodicPointPrecomp_def (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    HasNonzeroPeriodicPointPrecomp L =
      (∃ (lam : ℝ) (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)),
        lam ≠ 0 ∧ IsPeriodicPoint
          (ContinuousLinearMap.precomp ℂ L :
            StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ))
          lam θ) := (rfl)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma hasNonzeroPeriodicPointPrecomp_iff (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    HasNonzeroPeriodicPointPrecomp L ↔
      ∃ (lam : ℝ) (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)),
        lam ≠ 0 ∧ IsPeriodicPoint
          (ContinuousLinearMap.precomp ℂ L :
            StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ))
          lam θ := Iff.rfl

/-- Whether `schrodingerAdj L` admits a nonzero-frequency periodic point (`λ ∈ ℝ, λ ≠ 0`). -/
def HasNonzeroPeriodicPointSchrodinger (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) : Prop :=
  ∃ (lam : ℝ) (X : Matrix ι ι ℂ),
    lam ≠ 0 ∧ IsPeriodicPoint (schrodingerAdj L) lam X

lemma hasNonzeroPeriodicPointSchrodinger_def (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    HasNonzeroPeriodicPointSchrodinger L =
      (∃ (lam : ℝ) (X : Matrix ι ι ℂ),
        lam ≠ 0 ∧ IsPeriodicPoint (schrodingerAdj L) lam X) := (rfl)

@[simp]
lemma hasNonzeroPeriodicPointSchrodinger_iff (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    HasNonzeroPeriodicPointSchrodinger L ↔
      ∃ (lam : ℝ) (X : Matrix ι ι ℂ),
        lam ≠ 0 ∧ IsPeriodicPoint (schrodingerAdj L) lam X := Iff.rfl

/-- Riesz representation matrix `X_θ` of a functional `θ ∈ B(H)^*`, satisfying
`θ(A) = Tr(X_θᴴ A)` (`L1375–1377`). -/
def rieszMatrixOfFunctional (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)) : Matrix ι ι ℂ :=
  (densityOfFunctional θ)ᴴ

omit [Fintype ι] in
lemma rieszMatrixOfFunctional_def (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)) :
    rieszMatrixOfFunctional θ = (densityOfFunctional θ)ᴴ := (rfl)

omit [Fintype ι] in
@[simp]
lemma rieszMatrixOfFunctional_apply (θ : StrongDual ℂ (CStarMatrix ι ι ℂ)) (i j : ι) :
    rieszMatrixOfFunctional θ i j = star (θ (CStarMatrix.stdBasis i j)) := by
  rw [rieszMatrixOfFunctional_def, Matrix.conjTranspose_apply, densityOfFunctional_apply]

theorem trace_conjTranspose_rieszMatrixOfFunctional (θ : StrongDual ℂ (CStarMatrix ι ι ℂ))
    (A : CStarMatrix ι ι ℂ) :
    ((rieszMatrixOfFunctional θ)ᴴ * CStarMatrix.ofMatrix.symm A).trace = θ A := by
  rw [rieszMatrixOfFunctional_def, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm,
    ← functionalOfMatrix_apply, functionalOfMatrix_densityOfFunctional]

/-- **Bijection of periodic points (`L1375–1377`)**: for any star-preserving `L`, the Riesz map
`θ ↦ X_θ` (`θ(A) = Tr(X_θᴴ A)`) gives a bijection between periodic points of
`ContinuousLinearMap.precomp ℂ L` with frequency `lam` (`T'_t θ = e^{i lam t} θ`) and periodic
points of `schrodingerAdj L` with frequency `-lam` (`T_t^\dagger X_θ = e^{-i lam t} X_θ`). -/
def periodicPoint_equiv_schrodinger {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hstar : ∀ A : CStarMatrix ι ι ℂ, L (star A) = star (L A)) (lam : ℝ) :
    {θ : StrongDual ℂ (CStarMatrix ι ι ℂ) //
        IsPeriodicPoint
          (ContinuousLinearMap.precomp ℂ L :
            StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ))
          lam θ} ≃
      {X : Matrix ι ι ℂ // IsPeriodicPoint (schrodingerAdj L) (-lam) X} where
  toFun θ :=
    ⟨rieszMatrixOfFunctional θ.1, by
      refine ⟨fun h0 ↦ θ.2.1 ?_, ?_⟩
      · ext A
        rw [← trace_conjTranspose_rieszMatrixOfFunctional θ.1 A, h0]
        simp
      · have hdual (A : CStarMatrix ι ι ℂ) :
            ((schrodingerAdj L (rieszMatrixOfFunctional θ.1))ᴴ *
              CStarMatrix.ofMatrix.symm A).trace =
            (((Complex.I * (-lam : ℂ)) • rieszMatrixOfFunctional θ.1)ᴴ *
              CStarMatrix.ofMatrix.symm A).trace := by
          have hpre :
              ((ContinuousLinearMap.precomp ℂ L :
                StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ]
                  StrongDual ℂ (CStarMatrix ι ι ℂ)) θ.1) A = θ.1 (L A) := by
            simp
          rw [schrodingerAdj_hs_duality_of_map_star hstar,
            trace_conjTranspose_rieszMatrixOfFunctional, ← hpre, θ.2.2,
            smul_apply, smul_eq_mul,
            ← trace_conjTranspose_rieszMatrixOfFunctional θ.1 A, Matrix.conjTranspose_smul,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          congr 1
          simp [Complex.conj_I]
        have hconj : (schrodingerAdj L (rieszMatrixOfFunctional θ.1))ᴴ =
            ((Complex.I * (-lam : ℂ)) • rieszMatrixOfFunctional θ.1)ᴴ := by
          ext i j
          have h := hdual (CStarMatrix.stdBasis j i)
          rw [CStarMatrix.stdBasis_def, Equiv.symm_apply_apply, Matrix.trace_mul_comm,
            Matrix.trace_mul_comm _ (Matrix.single j i 1), trace_mul_single_eq,
            trace_mul_single_eq] at h
          exact h
        have h := congrArg Matrix.conjTranspose hconj
        simpa only [Matrix.conjTranspose_conjTranspose, Complex.ofReal_neg] using h⟩
  invFun X :=
    ⟨functionalOfMatrix X.1ᴴ, by
      refine ⟨fun h0 ↦ X.2.1 ?_, ?_⟩
      · have h1 := congrArg densityOfFunctional h0
        rw [densityOfFunctional_functionalOfMatrix] at h1
        have h2 := congrArg Matrix.conjTranspose h1
        have h00 : densityOfFunctional (0 : StrongDual ℂ (CStarMatrix ι ι ℂ)) = 0 := by
          ext i j; simp
        rw [h00, Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose] at h2
        exact h2
      · ext A
        rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          functionalOfMatrix_apply, Matrix.trace_mul_comm,
          ← schrodingerAdj_hs_duality_of_map_star hstar, X.2.2, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.trace_smul, smul_apply,
          functionalOfMatrix_apply, Matrix.trace_mul_comm, smul_eq_mul, smul_eq_mul]
        congr 1
        simp [Complex.conj_I]⟩
  left_inv θ := Subtype.ext <| by
    ext A
    rw [functionalOfMatrix_apply, Matrix.trace_mul_comm,
      trace_conjTranspose_rieszMatrixOfFunctional]
  right_inv X := Subtype.ext <| by
    dsimp only
    rw [rieszMatrixOfFunctional_def, densityOfFunctional_functionalOfMatrix,
      Matrix.conjTranspose_conjTranspose]

/-- Equivalence of existence of nonzero-frequency periodic points for
`ContinuousLinearMap.precomp ℂ L` and `schrodingerAdj L` whenever `L` is star-preserving. -/
theorem hasNonzeroPeriodicPointPrecomp_iff_schrodinger
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hstar : ∀ A : CStarMatrix ι ι ℂ, L (star A) = star (L A)) :
    HasNonzeroPeriodicPointPrecomp L ↔ HasNonzeroPeriodicPointSchrodinger L := by
  constructor
  · rintro ⟨lam, θ, hlam, hper⟩
    exact ⟨-lam, (periodicPoint_equiv_schrodinger hstar lam ⟨θ, hper⟩).1,
      neg_ne_zero.mpr hlam, (periodicPoint_equiv_schrodinger hstar lam ⟨θ, hper⟩).2⟩
  · rintro ⟨lam, X, hlam, hper⟩
    have hper' : IsPeriodicPoint (schrodingerAdj L) (-(-lam)) X := by simpa using hper
    exact ⟨-lam, ((periodicPoint_equiv_schrodinger hstar (-lam)).symm ⟨X, hper'⟩).1,
      neg_ne_zero.mpr hlam, ((periodicPoint_equiv_schrodinger hstar (-lam)).symm ⟨X, hper'⟩).2⟩

/-- Admitting a dynamical fixed point for a unital positive semigroup `exp(t L)` automatically
rules out all nonzero-frequency periodic points of `ContinuousLinearMap.precomp ℂ L`. -/
theorem not_hasNonzeroPeriodicPointPrecomp_of_isDynamicalFixedPoint
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a)
    {π : WeakDual ℂ (CStarMatrix ι ι ℂ)}
    (hπ : IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π) :
    ¬ HasNonzeroPeriodicPointPrecomp L := by
  obtain ⟨c, γ, P, _, hγ, _, _, hbd⟩ :=
    (thm_exponential_steady_state L h1 hpos).mp ⟨π, hπ⟩
  rintro ⟨lam, θ, hlam, hθ0, hLθ⟩
  let P_op : StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ) :=
    ContinuousLinearMap.precomp ℂ L
  have hexp : ∀ t : ℝ, 0 ≤ t →
      precompSemigroup L t θ = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • θ := fun t ht ↦ by
    rw [precompSemigroup_eq_exp]
    have hreal : NormedSpace.exp (t • P_op) = NormedSpace.exp ((t : ℂ) • P_op) := by
      congr 1
    rw [show (ContinuousLinearMap.precomp ℂ L :
        StrongDual ℂ (CStarMatrix ι ι ℂ) →L[ℂ] StrongDual ℂ (CStarMatrix ι ι ℂ)) =
        P_op from rfl, hreal]
    simpa [Complex.exp_eq_exp_ℂ] using
      ContinuousLinearMap.exp_apply_of_apply_eq_smul ((t : ℂ) • P_op)
        (by rw [smul_apply, hLθ, smul_smul]; ring_nf)
  have htendP : Filter.Tendsto (fun t : ℝ ↦ precompSemigroup L t θ) Filter.atTop (𝓝 (P θ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (-γ * t) * ‖θ‖) Filter.atTop (𝓝 0) := by
      have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) Filter.tendsto_id)
      simpa using ((hexp0.const_mul c).mul_const ‖θ‖)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    calc ‖precompSemigroup L t θ - P θ‖ = ‖(precompSemigroup L t - P) θ‖ := rfl
      _ ≤ ‖precompSemigroup L t - P‖ * ‖θ‖ := (precompSemigroup L t - P).le_opNorm θ
      _ ≤ (c * Real.exp (-γ * t)) * ‖θ‖ := mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg θ)
  have habs : 0 < |lam| := abs_pos.mpr hlam
  let tSeq : ℕ → ℝ := fun n ↦ (2 * Real.pi * (n : ℝ)) / |lam|
  let sSeq : ℕ → ℝ := fun n ↦ (2 * Real.pi * (n : ℝ) + Real.pi) / |lam|
  have htSeq_top : Filter.Tendsto tSeq Filter.atTop Filter.atTop := by
    have hpos_c : 0 < 2 * Real.pi / |lam| := by positivity
    have heq : tSeq = fun n : ℕ ↦ (2 * Real.pi / |lam|) * (n : ℝ) := by
      ext n; simp only [tSeq]; ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop hpos_c tendsto_natCast_atTop_atTop
  have hsSeq_top : Filter.Tendsto sSeq Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) htSeq_top
    simp only [tSeq, sSeq]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) habs.le
  have hP_eq_pos : P θ = θ := by
    refine tendsto_nhds_unique (htendP.comp htSeq_top) ?_
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have ht0 : 0 ≤ tSeq n := by simp only [tSeq]; positivity
    rw [Function.comp_apply, hexp (tSeq n) ht0]
    have hmul : Complex.I * (lam : ℂ) * (tSeq n : ℂ) =
        ((if 0 ≤ lam then (n : ℂ) else -(n : ℂ)) * (2 * Real.pi * Complex.I)) := by
      simp only [tSeq]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; push_cast
        have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
        field_simp [hne]
      · rw [abs_of_neg (lt_of_not_ge hsign)]; push_cast
        have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
        field_simp [hne]
    have hexp1 : Complex.exp (Complex.I * (lam : ℂ) * (tSeq n : ℂ)) = 1 := by
      rw [hmul]
      split_ifs
      · exact Complex.exp_nat_mul_two_pi_mul_I n
      · rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I n, inv_one]
    rw [hexp1, one_smul]
  have hP_eq_neg : P θ = -θ := by
    refine tendsto_nhds_unique (htendP.comp hsSeq_top) ?_
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hs0 : 0 ≤ sSeq n := by simp only [sSeq]; positivity
    rw [Function.comp_apply, hexp (sSeq n) hs0]
    have hmul : Complex.I * (lam : ℂ) * (sSeq n : ℂ) =
        (if 0 ≤ lam then (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I
          else -((n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I)) := by
      simp only [sSeq]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; push_cast
        have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
        field_simp [hne]
      · rw [abs_of_neg (lt_of_not_ge hsign)]; push_cast
        have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
        field_simp [hne]
    have hexpNeg : Complex.exp (Complex.I * (lam : ℂ) * (sSeq n : ℂ)) = -1 := by
      rw [hmul]
      split_ifs
      · rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I n, one_mul,
          Complex.exp_pi_mul_I]
      · rw [Complex.exp_neg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I n, one_mul,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexpNeg, neg_one_smul]
  have htheta_eq : θ = -θ := hP_eq_pos.symm.trans hP_eq_neg
  have h2 : (2 : ℂ) • θ = 0 := by
    calc (2 : ℂ) • θ = θ + θ := two_smul ℂ θ
      _ = θ + (-θ) := by nth_rw 2 [htheta_eq]
      _ = 0 := add_neg_cancel θ
  exact hθ0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end PeriodicPoints

/-! ### 2. Mixing coefficient, `thm:rapid_mixing`, Case-1 erratum, and witness -/

section RapidMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General mixing coefficient `η(T_t^\dagger)` relative to a periodic-subspace projection `P₀`
(`L1348–1351` when there are no nonzero periodic points, so `T_{\phi, t}^\dagger = P₀`). -/
def mixingCoeffWithProj (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (P₀ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  ⨆ ρ : {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ},
    (1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - P₀ ρ.1).traceNorm

lemma mixingCoeffWithProj_def (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (P₀ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (t : ℝ) :
    mixingCoeffWithProj L P₀ t =
      ⨆ ρ : {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ},
        (1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - P₀ ρ.1).traceNorm := (rfl)

/-- Mixing coefficient `η(T_t^\dagger) = sup_{ρ ≥ 0, Tr ρ = 1} (1/2) ‖T_t^\dagger ρ - ρ_π‖₁`
relative to a target density matrix `ρπ` (`L1346`, `L1350`, `L1370`). -/
def mixingCoeffToState (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (ρπ : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  ⨆ ρ : {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ},
    (1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm

lemma mixingCoeffToState_def (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (ρπ : Matrix ι ι ℂ) (t : ℝ) :
    mixingCoeffToState L ρπ t =
      ⨆ ρ : {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ},
        (1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm := (rfl)

/-- When `P₀(X) = Tr(X) • ρπ` is the rank-one projection onto a fixed density matrix `ρπ`,
`mixingCoeffWithProj L P₀` agrees identically with `mixingCoeffToState L ρπ` (`L1346`). -/
theorem mixingCoeffWithProj_rankOne_eq_mixingCoeffToState
    (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) (ρπ : Matrix ι ι ℂ)
    (P₀ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) (hP₀ : ∀ X : Matrix ι ι ℂ, P₀ X = X.trace • ρπ)
    (t : ℝ) :
    mixingCoeffWithProj L P₀ t = mixingCoeffToState L ρπ t := by
  simp only [mixingCoeffWithProj_def, mixingCoeffToState_def]
  congr 1
  ext ρ
  rw [hP₀ ρ.1, (Matrix.isDensityMatrix_iff.mp ρ.2).2, one_smul]

omit [DecidableEq ι] in
private lemma traceNorm_eq_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ}
    (hρ : Matrix.IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  have h := Matrix.isDensityMatrix_iff.mp hρ
  rw [h.1.traceNorm_eq_re_trace, h.2]
  simp

private lemma bddAbove_mixingCoeffToState
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a)
    {ρπ : Matrix ι ι ℂ} (hρπ : Matrix.IsDensityMatrix ρπ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun ρ : {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ} ↦
      (1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  have hρt := isDensityMatrix_schrodingerSemigroup h1 hpos ht ρ.2
  have htri : (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm ≤ 2 := by
    rw [sub_eq_add_neg]
    calc (schrodingerSemigroup L t ρ.1 + -ρπ).traceNorm
        ≤ (schrodingerSemigroup L t ρ.1).traceNorm + (-ρπ).traceNorm := Matrix.traceNorm_add_le _ _
      _ = 1 + 1 := by
          rw [Matrix.traceNorm_neg, traceNorm_eq_one_of_isDensityMatrix hρt,
            traceNorm_eq_one_of_isDensityMatrix hρπ]
      _ = 2 := by norm_num
  linarith

/-- Exact supremum identity (`(1367)-(1370)`):
`⨆ ψ ∈ S, ⨆ ‖A‖ ≤ 1, ‖(ψ - π)(T_t A)‖ = 2 * mixingCoeffToState L ρπ t`. -/
theorem sup_state_apply_eq_two_mul_mixingCoeff
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    {ρπ : Matrix ι ι ℂ} (hρπ : Matrix.IsDensityMatrix ρπ)
    (hfix : ∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρπ = ρπ) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ ψ : {ψ : WeakDual ℂ (CStarMatrix ι ι ℂ) //
        ψ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ)},
      ⨆ A : {A : CStarMatrix ι ι ℂ // ‖A‖ ≤ 1},
        ‖ψ.1 (NormedSpace.exp ((t : ℂ) • L) A.1) -
          stateOfDensity ρπ (NormedSpace.exp ((t : ℂ) • L) A.1)‖) =
      2 * mixingCoeffToState L ρπ t := by
  have hne : Nonempty {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ} := ⟨⟨ρπ, hρπ⟩⟩
  rw [mixingCoeffToState_def, Real.mul_iSup_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Equiv.iSup_comp densityStateEquiv]
  refine iSup_congr fun ρ ↦ ?_
  have hinner : (⨆ A : {A : CStarMatrix ι ι ℂ // ‖A‖ ≤ 1},
        ‖stateOfDensity ρ.1 (NormedSpace.exp ((t : ℂ) • L) A.1) -
          stateOfDensity ρπ (NormedSpace.exp ((t : ℂ) • L) A.1)‖) =
      (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm := by
    rw [traceNorm_eq_iSup_norm_trace_mul]
    refine iSup_congr fun A ↦ ?_
    simp only [stateOfDensity_apply, schrodingerSemigroup_duality, hfix t ht]
    rw [Matrix.trace_mul_comm (schrodingerSemigroup L t ρ.1 - ρπ), Matrix.mul_sub,
      Matrix.trace_sub]
  simpa only [densityStateEquiv_apply, hinner] using (by ring :
    (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm =
      2 * ((1 / 2 : ℝ) * (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm))

/-- **Theorem (`thm:rapid_mixing`, repaired `(a) ↔ (b')`)**: for a unital positive semigroup
`T_t = exp(t L)` on `CStarMatrix ι ι ℂ`, admitting a dynamical fixed point with
no nonzero periodic points for `T'_t` is equivalent to admitting a **unique** fixed density matrix
`ρπ` for `T_t^\dagger`, having no nonzero periodic points for `T_t^\dagger`, and satisfying
`η(T_t^\dagger) → 0` as `t → ∞`. -/
theorem thm_rapid_mixing
    (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a) :
    ((∃ π : WeakDual ℂ (CStarMatrix ι ι ℂ),
        IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π) ∧
      ¬ HasNonzeroPeriodicPointPrecomp L) ↔
    (∃ ρπ : Matrix ι ι ℂ,
      Matrix.IsDensityMatrix ρπ ∧
      (∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρπ = ρπ) ∧
      (∀ ρ' : Matrix ι ι ℂ, Matrix.IsDensityMatrix ρ' →
        (∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρ' = ρ') → ρ' = ρπ) ∧
      ¬ HasNonzeroPeriodicPointSchrodinger L ∧
      Filter.Tendsto (mixingCoeffToState L ρπ) Filter.atTop (𝓝 0)) := by
  have hstar : ∀ A : CStarMatrix ι ι ℂ, L (star A) = star (L A) := map_star_of_exp_pos hpos
  constructor
  · rintro ⟨⟨π, hπ⟩, hnoPer⟩
    obtain ⟨hπ_mem, hπ_inv, g, hg0, hgtend, hbd⟩ := (isDynamicalFixedPoint_iff _ _).mp hπ
    let ρπ : Matrix ι ι ℂ := densityOfState π
    have hρπ_dm : Matrix.IsDensityMatrix ρπ := (isDensityMatrix_densityOfState_iff π).mpr hπ_mem
    have hρπ_fix : ∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρπ = ρπ := fun t ht ↦ by
      have hstate : stateOfDensity (schrodingerSemigroup L t ρπ) = stateOfDensity ρπ := by
        apply DFunLike.ext
        intro A
        dsimp only [ρπ]
        simp only [stateOfDensity_apply, ← schrodingerSemigroup_duality,
          trace_mul_densityOfState, hπ_inv t ht A]
      simpa only [densityOfState_stateOfDensity] using congrArg densityOfState hstate
    have hρπ_uniq : ∀ ρ' : Matrix ι ι ℂ, Matrix.IsDensityMatrix ρ' →
        (∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρ' = ρ') → ρ' = ρπ := by
      intro ρ' hρ' hρ'_fix
      have hψ'_mem : stateOfDensity ρ' ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ) :=
        (stateOfDensity_mem_stateSpace_iff ρ').mpr hρ'
      have heq_state : stateOfDensity ρ' = π := by
        apply DFunLike.ext
        intro A
        have hzero : ‖stateOfDensity ρ' A - π A‖ = 0 := by
          refine le_antisymm ?_ (norm_nonneg _)
          have htend0 : Filter.Tendsto (fun t : ℝ ↦ ‖A‖ * g t) Filter.atTop (𝓝 0) := by
            simpa using hgtend.const_mul ‖A‖
          refine ge_of_tendsto htend0 ?_
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          have hψ't : stateOfDensity ρ' (NormedSpace.exp ((t : ℂ) • L) A) =
              stateOfDensity ρ' A := by
            rw [stateOfDensity_apply, schrodingerSemigroup_duality, hρ'_fix t ht,
              stateOfDensity_apply]
          simpa only [hψ't, hπ_inv t ht A] using hbd t ht _ hψ'_mem A
        exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
      rw [← densityOfState_stateOfDensity ρ', heq_state]
    have hnoPerS : ¬ HasNonzeroPeriodicPointSchrodinger L :=
      mt (hasNonzeroPeriodicPointPrecomp_iff_schrodinger hstar).mpr hnoPer
    have hmix_tend : Filter.Tendsto (mixingCoeffToState L ρπ) Filter.atTop (𝓝 0) := by
      have hhalf : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * g t) Filter.atTop (𝓝 0) := by
        simpa using hgtend.const_mul (1 / 2 : ℝ)
      refine squeeze_zero' ?_ ?_ hhalf
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        have hbdd := bddAbove_mixingCoeffToState h1 hpos hρπ_dm ht
        rw [mixingCoeffToState_def]
        exact le_ciSup_of_le hbdd ⟨ρπ, hρπ_dm⟩
          (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _))
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        have hne : Nonempty {ρ : Matrix ι ι ℂ // Matrix.IsDensityMatrix ρ} := ⟨⟨ρπ, hρπ_dm⟩⟩
        rw [mixingCoeffToState_def]
        refine ciSup_le fun ρ ↦ ?_
        have htn : (schrodingerSemigroup L t ρ.1 - ρπ).traceNorm ≤ g t := by
          rw [traceNorm_eq_iSup_norm_trace_mul]
          have hneM : Nonempty {M : CStarMatrix ι ι ℂ // ‖M‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
          refine ciSup_le fun M ↦ ?_
          have heq : ((schrodingerSemigroup L t ρ.1 - ρπ) *
                CStarMatrix.ofMatrix.symm M.1).trace =
              stateOfDensity ρ.1 (NormedSpace.exp ((t : ℂ) • L) M.1) -
                π (NormedSpace.exp ((t : ℂ) • L) M.1) := by
            rw [Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.trace_sub,
              ← schrodingerSemigroup_duality, ← hρπ_fix t ht, ← schrodingerSemigroup_duality,
              stateOfDensity_apply, trace_mul_densityOfState]
          rw [heq]
          exact (hbd t ht _ ((stateOfDensity_mem_stateSpace_iff ρ.1).mpr ρ.2) M.1).trans <|
            (mul_le_mul_of_nonneg_right M.2 (hg0 t ht)).trans_eq (one_mul _)
        exact mul_le_mul_of_nonneg_left htn (by norm_num)
    exact ⟨ρπ, hρπ_dm, hρπ_fix, hρπ_uniq, hnoPerS, hmix_tend⟩
  · rintro ⟨ρπ, hρπ_dm, hρπ_fix, _, _, hmix_tend⟩
    let π : WeakDual ℂ (CStarMatrix ι ι ℂ) := stateOfDensity ρπ
    have hπ_mem : π ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ) :=
      (stateOfDensity_mem_stateSpace_iff ρπ).mpr hρπ_dm
    have hπ_inv : ∀ t : ℝ, 0 ≤ t → ∀ A : CStarMatrix ι ι ℂ,
        π (NormedSpace.exp ((t : ℂ) • L) A) = π A := fun t ht A ↦ by
      simp only [π, stateOfDensity_apply, schrodingerSemigroup_duality, hρπ_fix t ht]
    have hπ_dfp : IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π := by
      rw [isDynamicalFixedPoint_iff]
      refine ⟨hπ_mem, hπ_inv, fun t ↦ 2 * mixingCoeffToState L ρπ t, ?_, ?_, ?_⟩
      · intro t ht
        dsimp only
        have hbdd := bddAbove_mixingCoeffToState h1 hpos hρπ_dm ht
        rw [mixingCoeffToState_def]
        exact mul_nonneg (by norm_num)
          (le_ciSup_of_le hbdd ⟨ρπ, hρπ_dm⟩ (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)))
      · simpa using hmix_tend.const_mul 2
      · intro t ht ψ hψ A
        let ρ : Matrix ι ι ℂ := densityOfState ψ
        have hρ_dm : Matrix.IsDensityMatrix ρ := (isDensityMatrix_densityOfState_iff ψ).mpr hψ
        have hdiff : ψ (NormedSpace.exp ((t : ℂ) • L) A) -
              π (NormedSpace.exp ((t : ℂ) • L) A) =
            ((schrodingerSemigroup L t ρ - ρπ) * CStarMatrix.ofMatrix.symm A).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.trace_sub,
            ← schrodingerSemigroup_duality, trace_mul_densityOfState,
            ← hρπ_fix t ht, ← schrodingerSemigroup_duality, ← stateOfDensity_apply]
        rw [hdiff]
        have hbdd := bddAbove_mixingCoeffToState h1 hpos hρπ_dm ht
        have hle_mix : (schrodingerSemigroup L t ρ - ρπ).traceNorm ≤
            2 * mixingCoeffToState L ρπ t := by
          have hstep := le_ciSup hbdd ⟨ρ, hρ_dm⟩
          rw [← mixingCoeffToState_def] at hstep
          linarith
        calc ‖((schrodingerSemigroup L t ρ - ρπ) * CStarMatrix.ofMatrix.symm A).trace‖
            ≤ (schrodingerSemigroup L t ρ - ρπ).traceNorm * ‖A‖ :=
              norm_trace_mul_le_traceNorm_mul_norm _ _
          _ ≤ (2 * mixingCoeffToState L ρπ t) * ‖A‖ :=
              mul_le_mul_of_nonneg_right hle_mix (norm_nonneg A)
          _ = ‖A‖ * (2 * mixingCoeffToState L ρπ t) := mul_comm _ _
    exact ⟨⟨π, hπ_dfp⟩,
      not_hasNonzeroPeriodicPointPrecomp_of_isDynamicalFixedPoint h1 hpos hπ_dfp⟩

/-- **Case-1 erratum counterexample (`thm:rapid_mixing`, literal `(b) ⇏ (a)`)**:
On `CStarMatrix (Fin 2) (Fin 2) ℂ`, the zero generator `L = 0` (`T_t = id`) is unital and
positive, admits a fixed density matrix `(1/2) I`, has no nonzero periodic points, and satisfies
`η(T_t^\dagger) = 0 → 0` with respect to the fixed-point projection `P₀ = id`, yet `T'_t = id`
admits **no** dynamical fixed point. -/
theorem thm_rapid_mixing_literal_counterexample :
    let L : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ := 0
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      ContinuousLinearMap.id ℂ _
    (∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix (Fin 2) (Fin 2) ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a) ∧
    (∃ ρ₀ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsDensityMatrix ρ₀ ∧ ∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t ρ₀ = ρ₀) ∧
    ¬ HasNonzeroPeriodicPointSchrodinger L ∧
    P₀.comp P₀ = P₀ ∧
    (LinearMap.range P₀.toLinearMap : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {X | ∀ t : ℝ, 0 ≤ t → schrodingerSemigroup L t X = X} ∧
    Filter.Tendsto (mixingCoeffWithProj L P₀) Filter.atTop (𝓝 0) ∧
    ¬ ∃ π : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π := by
  dsimp only
  have hexp0 (t : ℝ) : NormedSpace.exp ((t : ℂ) •
      (0 : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [smul_zero, NormedSpace.exp_zero]
  have hadj0 : schrodingerAdj
      (0 : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := by
    refine (schrodingerAdj_unique 0 0 fun A ρ ↦ ?_).symm
    have h0 : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := rfl
    simp [h0]
  have hS0 (t : ℝ) : schrodingerSemigroup
      (0 : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) t =
        ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [schrodingerSemigroup_eq_schrodingerAdj, hexp0 t, schrodingerAdj_one]
  have hdm_half : Matrix.IsDensityMatrix ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := Matrix.PosSemidef.one
      have h2 : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by
        rw [Complex.le_def]; constructor <;> norm_num
      exact h1.smul h2
    · simp [Matrix.trace]
  refine ⟨fun t _ ↦ by rw [hexp0 t]; rfl,
    fun t _ a ha ↦ by rw [hexp0 t]; exact ha,
    ⟨(2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), hdm_half, fun t _ ↦ by rw [hS0 t]; rfl⟩,
    ?_, rfl, ?_, ?_, ?_⟩
  · rintro ⟨lam, X, hlam, hX0, hLX⟩
    rw [hadj0, zero_apply] at hLX
    have hc : Complex.I * (lam : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)
    exact hX0 ((smul_eq_zero.mp hLX.symm).resolve_left hc)
  · ext X
    change X ∈ LinearMap.range
        (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)).toLinearMap ↔
      ∀ t : ℝ, 0 ≤ t → schrodingerSemigroup 0 t X = X
    constructor
    · rintro ⟨Y, rfl⟩ t _
      rw [hS0 t]; rfl
    · intro _; exact ⟨X, rfl⟩
  · have : Nonempty {ρ : Matrix (Fin 2) (Fin 2) ℂ // Matrix.IsDensityMatrix ρ} :=
      ⟨⟨(2⁻¹ : ℂ) • 1, hdm_half⟩⟩
    have hmix0 : mixingCoeffWithProj
        (0 : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)
        (ContinuousLinearMap.id ℂ _) = fun _ ↦ 0 := by
      ext t
      rw [mixingCoeffWithProj_def]
      have hconst : (fun ρ : {ρ : Matrix (Fin 2) (Fin 2) ℂ // Matrix.IsDensityMatrix ρ} ↦
          (1 / 2 : ℝ) * (schrodingerSemigroup 0 t ρ.1 -
            ContinuousLinearMap.id ℂ _ ρ.1).traceNorm) = fun _ ↦ 0 := by
        ext ρ
        rw [hS0 t, ContinuousLinearMap.id_apply, sub_self,
          Matrix.PosSemidef.zero.traceNorm_eq_re_trace, Matrix.trace_zero, RCLike.zero_re,
          mul_zero]
      rw [hconst, ciSup_const]
    rw [hmix0]
    exact tendsto_const_nhds
  · rintro ⟨π, hπ⟩
    obtain ⟨_, _, g, _, hgtend, hbd⟩ := (isDynamicalFixedPoint_iff _ _).mp hπ
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    have hρ₀ : Matrix.IsDensityMatrix ρ₀ := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨?_, ?_⟩
      · have hmat : ρ₀ = CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (0 : Fin 2) 0) := by
          rw [CStarMatrix.stdBasis_def, Equiv.symm_apply_apply]
        rw [hmat, ← CStarMatrix.nonneg_iff_posSemidef]
        exact CStarMatrix.stdBasis_diag_nonneg 0
      · simp [ρ₀, Matrix.trace]
    have hρ₁ : Matrix.IsDensityMatrix ρ₁ := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨?_, ?_⟩
      · have hmat : ρ₁ = CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (1 : Fin 2) 1) := by
          rw [CStarMatrix.stdBasis_def, Equiv.symm_apply_apply]
        rw [hmat, ← CStarMatrix.nonneg_iff_posSemidef]
        exact CStarMatrix.stdBasis_diag_nonneg 1
      · simp [ρ₁, Matrix.trace]
    let A : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
    have heval₀ : stateOfDensity ρ₀ A = 1 := by
      dsimp only [A]
      rw [stateOfDensity_apply, CStarMatrix.stdBasis_def, Equiv.symm_apply_apply,
        trace_mul_single_eq]
      simp [ρ₀]
    have heval₁ : stateOfDensity ρ₁ A = 0 := by
      dsimp only [A]
      rw [stateOfDensity_apply, CStarMatrix.stdBasis_def, Equiv.symm_apply_apply,
        trace_mul_single_eq]
      simp [ρ₁]
    have h1eq : π A = 1 := by
      have h0 : ‖(1 : ℂ) - π A‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        have htend0 : Filter.Tendsto (fun t : ℝ ↦ ‖A‖ * g t) Filter.atTop (𝓝 0) := by
          simpa using hgtend.const_mul ‖A‖
        refine ge_of_tendsto htend0 ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [hexp0 t, one_apply_eq_self, heval₀] using
          hbd t ht _ ((stateOfDensity_mem_stateSpace_iff ρ₀).mpr hρ₀) A
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have h0eq : π A = 0 := by
      have h0 : ‖(0 : ℂ) - π A‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        have htend0 : Filter.Tendsto (fun t : ℝ ↦ ‖A‖ * g t) Filter.atTop (𝓝 0) := by
          simpa using hgtend.const_mul ‖A‖
        refine ge_of_tendsto htend0 ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [hexp0 t, one_apply_eq_self, heval₁] using
          hbd t ht _ ((stateOfDensity_mem_stateSpace_iff ρ₁).mpr hρ₁) A
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    exact one_ne_zero (h1eq.symm.trans h0eq)

/-- Completely depolarizing Lindbladian `L(A) = (1/2) Tr(A) I - A` on
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def depolarizingGenFinTwo :
    CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) • 1 - A
      map_add' := fun A B ↦ by
        change ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A +
          CStarMatrix.ofMatrix.symm B).trace) • 1 - (A + B) = _
        rw [Matrix.trace_add, mul_add, add_smul]; abel
      map_smul' := fun c A ↦ by
        change ((2⁻¹ : ℂ) * (c • CStarMatrix.ofMatrix.symm A).trace) • 1 - c • A = _
        rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
    2 fun A ↦ by
      change ‖((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) •
          (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - A‖ ≤ 2 * ‖A‖
      have htr : ‖(CStarMatrix.ofMatrix.symm A).trace‖ ≤ 2 * ‖A‖ := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        calc ‖CStarMatrix.ofMatrix.symm A 0 0 + CStarMatrix.ofMatrix.symm A 1 1‖
            ≤ ‖CStarMatrix.ofMatrix.symm A 0 0‖ + ‖CStarMatrix.ofMatrix.symm A 1 1‖ :=
              norm_add_le _ _
          _ ≤ ‖A‖ + ‖A‖ :=
              add_le_add (CStarMatrix.norm_entry_le_norm (M := A) (i := 0) (j := 0))
                (CStarMatrix.norm_entry_le_norm (M := A) (i := 1) (j := 1))
          _ = 2 * ‖A‖ := by ring
      have h1_le : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
        have hsq : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ *
            ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ =
            ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ := by
          rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
        nlinarith [norm_nonneg (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)]
      have h2inv : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
      calc ‖((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) •
              (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) - A‖
          ≤ ‖((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) •
              (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ := norm_sub_le _ _
        _ = ‖(2⁻¹ : ℂ)‖ * ‖(CStarMatrix.ofMatrix.symm A).trace‖ *
              ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ + ‖A‖ := by
            rw [norm_smul, norm_mul]
        _ ≤ (2 : ℝ)⁻¹ * (2 * ‖A‖) * 1 + ‖A‖ := by
            rw [h2inv]
            have hmul : (2 : ℝ)⁻¹ * ‖(CStarMatrix.ofMatrix.symm A).trace‖ *
                  ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ ≤
                (2 : ℝ)⁻¹ * (2 * ‖A‖) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left htr (by norm_num)) h1_le
                (norm_nonneg _)
                (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (norm_nonneg A)))
            linarith
        _ = 2 * ‖A‖ := by ring

@[simp]
lemma depolarizingGenFinTwo_apply (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    depolarizingGenFinTwo A = ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) • 1 - A := (rfl)

/-- **Non-vacuity witness for `thm_rapid_mixing`**: the completely depolarizing Lindbladian on
`CStarMatrix (Fin 2) (Fin 2) ℂ` is unital and positive and satisfies both sides of
`thm_rapid_mixing` with unique fixed density matrix `(1/2) I`. -/
theorem thm_rapid_mixing_nonvacuity_finTwo :
    (∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • depolarizingGenFinTwo) 1 = 1) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix (Fin 2) (Fin 2) ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • depolarizingGenFinTwo) a) ∧
    ((∃ π : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
        IsDynamicalFixedPoint (fun t : ℝ ↦
          NormedSpace.exp ((t : ℂ) • depolarizingGenFinTwo)) π) ∧
      ¬ HasNonzeroPeriodicPointPrecomp depolarizingGenFinTwo) ∧
    (∃ ρπ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsDensityMatrix ρπ ∧
      (∀ t : ℝ, 0 ≤ t → schrodingerSemigroup depolarizingGenFinTwo t ρπ = ρπ) ∧
      (∀ ρ' : Matrix (Fin 2) (Fin 2) ℂ, Matrix.IsDensityMatrix ρ' →
        (∀ t : ℝ, 0 ≤ t → schrodingerSemigroup depolarizingGenFinTwo t ρ' = ρ') → ρ' = ρπ) ∧
      ¬ HasNonzeroPeriodicPointSchrodinger depolarizingGenFinTwo ∧
      Filter.Tendsto (mixingCoeffToState depolarizingGenFinTwo ρπ) Filter.atTop (𝓝 0)) := by
  let L := depolarizingGenFinTwo
  let Q : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    L + ContinuousLinearMap.id ℂ _
  have hQ_apply (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      Q A = ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) • 1 := by
    simp [Q, L]
  have hQ1 : Q 1 = 1 := by
    rw [hQ_apply]
    have hone : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have htr : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      simp [Matrix.trace]
    rw [hone, htr]; norm_num
  have hQ_idem : Q * Q = Q := by
    ext A : 1
    change Q (Q A) = Q A
    rw [hQ_apply A, map_smul, hQ1]
  have hL_eq : L = -(ContinuousLinearMap.id ℂ _ - Q) := by
    ext A; simp [Q, L]
  let P : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    ContinuousLinearMap.id ℂ _ - Q
  have hP_idem : P * P = P := by
    change (1 - Q) * (1 - Q) = 1 - Q
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hQ_idem]; abel
  have hL_pow (k : ℕ) (hk : 1 ≤ k) : L ^ k = ((-1 : ℂ) ^ k) • P := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp [hL_eq, P]
      · rw [pow_succ, ih hkpos, hL_eq]
        change ((-1 : ℂ) ^ k • P) * (-P) = _
        rw [mul_neg, smul_mul_assoc, hP_idem, pow_succ, mul_neg_one, neg_smul]
  have hexp_formula (t : ℝ) :
      NormedSpace.exp ((t : ℂ) • L) =
        Complex.exp (-(t : ℂ)) • ContinuousLinearMap.id ℂ _ +
          (1 - Complex.exp (-(t : ℂ))) • Q := by
    have hsum1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L)
    have hsum2 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) * (-(t : ℂ)) ^ k) • P)
        (Complex.exp (-(t : ℂ)) • P) := by
      have hcexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * (-(t : ℂ)) ^ k)
          (Complex.exp (-(t : ℂ))) := by
        simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul, NormedSpace.expSeries_apply_eq] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(t : ℂ))
      exact hcexp.smul_const P
    have hshift : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • ((t : ℂ) • L) ^ k)
        (Q + Complex.exp (-(t : ℂ)) • P) := by
      rw [← hasSum_nat_add_iff' 1]
      have htail : (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℂ) • ((t : ℂ) • L) ^ (n + 1)) =
          fun n : ℕ ↦ (((n + 1).factorial⁻¹ : ℂ) * (-(t : ℂ)) ^ (n + 1)) • P := by
        ext n
        rw [smul_pow, hL_pow (n + 1) (Nat.succ_pos n), smul_smul, smul_smul,
          mul_assoc, ← mul_pow, mul_neg_one]
      rw [htail]
      have h2' := (hasSum_nat_add_iff' 1).mpr hsum2
      convert h2' using 1
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul, mul_one, P]
      change Q + Complex.exp (-(t : ℂ)) • (ContinuousLinearMap.id ℂ _ - Q) -
        ContinuousLinearMap.id ℂ _ =
        Complex.exp (-(t : ℂ)) • (ContinuousLinearMap.id ℂ _ - Q) -
          (ContinuousLinearMap.id ℂ _ - Q)
      abel
    have heq := hsum1.unique hshift
    rw [heq]
    simp only [P, smul_sub, sub_smul, one_smul]
    abel
  have h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1 := fun t _ ↦ by
    rw [hexp_formula t]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hQ1, ← add_smul,
      add_sub_cancel, one_smul]
  have hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix (Fin 2) (Fin 2) ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a := fun t ht a ha ↦ by
    rw [hexp_formula t]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hQ_apply]
    have hexp_real : Complex.exp (-(t : ℂ)) = (Real.exp (-t) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    have hcoeff1 : (0 : ℝ) ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    have hcoeff2 : (0 : ℝ) ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have htr_nonneg : 0 ≤ (CStarMatrix.ofMatrix.symm a).trace := by
      have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp ha
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg
    have htr_re : (CStarMatrix.ofMatrix.symm a).trace =
        ((CStarMatrix.ofMatrix.symm a).trace.re : ℂ) :=
      Complex.ext rfl (Complex.le_def.mp htr_nonneg).2.symm
    have htr_re_nonneg : 0 ≤ (CStarMatrix.ofMatrix.symm a).trace.re :=
      (Complex.le_def.mp htr_nonneg).1
    have hc1 : (0 : ℂ) ≤ ((Real.exp (-t) : ℝ) : ℂ) := by
      rw [Complex.le_def]; exact ⟨hcoeff1, rfl⟩
    have hterm1 : 0 ≤ Complex.exp (-(t : ℂ)) • a := by
      have ha_psd : (CStarMatrix.ofMatrix.symm a).PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp ha
      rw [hexp_real, CStarMatrix.nonneg_iff_posSemidef]
      exact ha_psd.smul hc1
    have hterm2 : 0 ≤ (1 - Complex.exp (-(t : ℂ))) •
        (((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm a).trace) •
          (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
      rw [smul_smul, hexp_real, htr_re]
      have hreal : (1 - (Real.exp (-t) : ℂ)) *
            ((2⁻¹ : ℂ) * ((CStarMatrix.ofMatrix.symm a).trace.re : ℂ)) =
          (((1 - Real.exp (-t)) *
            (2⁻¹ * (CStarMatrix.ofMatrix.symm a).trace.re) : ℝ) : ℂ) := by
        push_cast; ring
      have hc2 : (0 : ℂ) ≤ (((1 - Real.exp (-t)) *
          (2⁻¹ * (CStarMatrix.ofMatrix.symm a).trace.re) : ℝ) : ℂ) := by
        rw [Complex.le_def]
        exact ⟨mul_nonneg hcoeff2 (mul_nonneg (by norm_num) htr_re_nonneg), rfl⟩
      rw [hreal, CStarMatrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul hc2
    exact add_nonneg hterm1 hterm2
  let ρπ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • 1
  have hρπ : Matrix.IsDensityMatrix ρπ := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · exact Matrix.PosSemidef.one.smul (by rw [Complex.le_def]; constructor <;> norm_num)
    · simp [ρπ, Matrix.trace]
  let π : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := stateOfDensity ρπ
  have hπ_mem : π ∈ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (stateOfDensity_mem_stateSpace_iff ρπ).mpr hρπ
  have hπ_eval (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      π A = (2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace := by
    simp [π, ρπ, Matrix.trace_smul]
  have hπ_dfp : IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π := by
    rw [isDynamicalFixedPoint_iff]
    refine ⟨hπ_mem, fun t _ A ↦ ?_, fun t ↦ 2 * Real.exp (-t),
      fun t _ ↦ by positivity, ?_, fun t ht ψ hψ A ↦ ?_⟩
    · rw [hexp_formula t]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, hQ_apply, map_add, map_smul, smul_eq_mul,
        TauCeti.map_one_of_mem_stateSpace hπ_mem, mul_one, ← hπ_eval A]
      ring
    · have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
      simpa using hexp0.const_mul 2
    · rw [hexp_formula t]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, hQ_apply, map_add, map_smul, smul_eq_mul,
        TauCeti.map_one_of_mem_stateSpace hψ, TauCeti.map_one_of_mem_stateSpace hπ_mem, mul_one]
      have hdiff : Complex.exp (-(t : ℂ)) * ψ A +
            (1 - Complex.exp (-(t : ℂ))) * ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace) -
          (Complex.exp (-(t : ℂ)) * π A +
            (1 - Complex.exp (-(t : ℂ))) * ((2⁻¹ : ℂ) * (CStarMatrix.ofMatrix.symm A).trace)) =
          Complex.exp (-(t : ℂ)) * (ψ A - π A) := by ring
      rw [hdiff, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsub : ‖ψ A - π A‖ ≤ 2 * ‖A‖ := by
        calc ‖ψ A - π A‖ ≤ ‖ψ A‖ + ‖π A‖ := norm_sub_le _ _
          _ ≤ ‖A‖ + ‖A‖ := add_le_add
              (TauCeti.norm_apply_le_of_mem_stateSpace hψ A)
              (TauCeti.norm_apply_le_of_mem_stateSpace hπ_mem A)
          _ = 2 * ‖A‖ := by ring
      calc Real.exp (-t) * ‖ψ A - π A‖ ≤ Real.exp (-t) * (2 * ‖A‖) :=
            mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
        _ = ‖A‖ * (2 * Real.exp (-t)) := by ring
  have hlhs : (∃ π : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
        IsDynamicalFixedPoint (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • L)) π) ∧
      ¬ HasNonzeroPeriodicPointPrecomp L :=
    ⟨⟨π, hπ_dfp⟩, not_hasNonzeroPeriodicPointPrecomp_of_isDynamicalFixedPoint h1 hpos hπ_dfp⟩
  exact ⟨h1, hpos, hlhs, (thm_rapid_mixing L h1 hpos).mp hlhs⟩

end RapidMixing

/-! ### 5. Remark: transpose vs. conjugate-transpose matrix representations (`L1380–1382`) -/

section RemarkTranspose

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of a superoperator `T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ`
in the standard matrix-unit basis `{E_{ij}}`:
`(superopMatrix T) (i, j) (k, l) = (T E_{kl})_{ij}`. -/
def superopMatrix (T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q ↦ (T (CStarMatrix.stdBasis q.1 q.2)) p.1 p.2

omit [Fintype ι] in
lemma superopMatrix_def (T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    superopMatrix T = Matrix.of fun p q ↦ (T (CStarMatrix.stdBasis q.1 q.2)) p.1 p.2 := (rfl)

omit [Fintype ι] in
@[simp]
lemma superopMatrix_apply (T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) (p q : ι × ι) :
    superopMatrix T p q = (T (CStarMatrix.stdBasis q.1 q.2)) p.1 p.2 := (rfl)

/-- Dual basis functional `E^*_{ij}(A) = A_{ij}` on `CStarMatrix ι ι ℂ`. -/
def dualBasisFunctional (p : ι × ι) : StrongDual ℂ (CStarMatrix ι ι ℂ) :=
  functionalOfMatrix (Matrix.single p.2 p.1 1)

@[simp]
lemma dualBasisFunctional_apply (p : ι × ι) (A : CStarMatrix ι ι ℂ) :
    dualBasisFunctional p A = A p.1 p.2 := by
  rw [dualBasisFunctional, functionalOfMatrix_apply, Matrix.trace_mul_comm, trace_mul_single_eq]
  rfl

/-- **Remark (`L1380–1382`)**: in the standard matrix-unit basis `{E_{ij}}` and its dual basis
`{E^*_{ij}}`, the matrix of the pre-composition operator `T'` is the **transpose** `Mᵀ` of the
matrix `M = superopMatrix T`, while for any star-preserving `T` (in particular any `T_t = exp(t L)`
of a positive semigroup) the matrix of the Schrödinger adjoint `T^\dagger` is the **conjugate
transpose** `Mᴴ`. Consequently, `Mᵀ c = e^{i λ t} c` holds if and only if
`Mᴴ (star c) = e^{-i λ t} (star c)`. -/
theorem rmk_rapid_mixing_transpose (T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (hstar : ∀ A : CStarMatrix ι ι ℂ, T (star A) = star (T A)) :
    (∀ p q : ι × ι,
      ContinuousLinearMap.precomp ℂ T (dualBasisFunctional p)
        (CStarMatrix.stdBasis q.1 q.2) =
        (superopMatrix T)ᵀ q p) ∧
    (∀ p q : ι × ι,
      schrodingerAdj T (Matrix.single p.1 p.2 1) q.1 q.2 =
        (superopMatrix T)ᴴ q p) ∧
    (∀ (lam : ℝ) (c : ι × ι → ℂ),
      (superopMatrix T)ᵀ *ᵥ c = (Complex.I * (lam : ℂ)) • c ↔
        (superopMatrix T)ᴴ *ᵥ (star c) = (Complex.I * (-lam : ℂ)) • (star c)) := by
  refine ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun lam c ↦ ?_⟩
  · rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      dualBasisFunctional_apply, Matrix.transpose_apply, superopMatrix_apply]
  · rw [schrodingerAdj_apply, Matrix.conjTranspose_apply, superopMatrix_apply]
    have htr : (CStarMatrix.ofMatrix.symm (T (CStarMatrix.stdBasis q.2 q.1)) *
        Matrix.single p.1 p.2 1).trace =
        (T (CStarMatrix.stdBasis q.2 q.1)) p.2 p.1 := by
      rw [Matrix.trace_mul_comm, trace_mul_single_eq]; rfl
    rw [htr, ← CStarMatrix.star_stdBasis q.1 q.2, hstar]
    rfl
  · have hstar_mv : ∀ v : ι × ι → ℂ,
        star ((superopMatrix T)ᵀ *ᵥ v) = (superopMatrix T)ᴴ *ᵥ star v := fun v ↦ by
      ext q
      simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
        Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    constructor
    · intro h
      have h1 := congrArg star h
      rw [hstar_mv c, star_smul] at h1
      simpa [Complex.star_def, Complex.conj_I] using h1
    · intro h
      have h1 := congrArg star h
      have h2 : star ((superopMatrix T)ᴴ *ᵥ star c) = (superopMatrix T)ᵀ *ᵥ c := by
        rw [← hstar_mv c, star_star]
      rw [h2, star_smul, star_star] at h1
      simpa [Complex.star_def, Complex.conj_I] using h1

end RemarkTranspose

end Papers.arxiv_2404_17577
