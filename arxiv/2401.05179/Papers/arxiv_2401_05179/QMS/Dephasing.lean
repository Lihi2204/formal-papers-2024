module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.Intertwining

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Intertwining Curvature for Dephasing Quantum Markov Semigroups

Formalizes Section 3.1 (`\subsection{Intertwining curvature for dephasing semigroups}`, lines
1134–1242) of Münch, Wirth, and Zhang (`arXiv:2401.05179v1`):
1. `IsConditionalExpectation E`, `dephasingGenerator E = id - E`, explicit semigroup formula, QMS
   generation, and GNS symmetry with respect to $\sigma$.
2. Pimsner–Popa index `pimsnerPopaIndex E` ($0 \le C(E) \le 1$, $C(E) A \le E(A)$ for $A \ge 0$).
3. Bakry–Émery and intertwining curvature bounds (`lem:Bakry-Emery_dephasing`,
   `prop:intertwining_curv_dephasing`) with $K = \frac{1}{2} + \frac{C(E)}{1 + C(E)}$.
4. Depolarizing semigroup example and sharpness (`depolarizingExpectation`, $n \ge 2$).

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section ConditionalExpectationDefs

variable {ι : Type*}

/-- The generator $\mathcal{L}(A) = A - E(A)$ of the dephasing semigroup associated with $E$. -/
def dephasingGenerator (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := LinearMap.id - E

@[simp, grind =] lemma dephasingGenerator_apply (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) : dephasingGenerator E A = A - E A := rfl

/-- The Pimsner–Popa index $C(E) = \sup \{C \ge 0 \mid \forall A \ge 0,\, C A \le E(A)\}$. -/
noncomputable def pimsnerPopaIndex (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup {C : ℝ | 0 ≤ C ∧ ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)}

lemma pimsnerPopaIndex_def (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    pimsnerPopaIndex E =
      sSup {C : ℝ | 0 ≤ C ∧ ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)} := rfl

/-- The Pimsner–Popa index $C(E)$ is nonnegative for every linear map $E$. -/
theorem pimsnerPopaIndex_nonneg (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    0 ≤ pimsnerPopaIndex E :=
  Real.sSup_nonneg fun _ hC ↦ hC.1

end ConditionalExpectationDefs

section ConditionalExpectationFintype

variable {ι : Type*} [Fintype ι]

section WithDecidable

variable [DecidableEq ι]

/-- A conditional expectation $E : M_n(\mathbb{C}) \to M_n(\mathbb{C})$: unital, completely
positive, idempotent, and $E(E(A) B) = E(A) E(B) = E(A E(B))$. -/
def IsConditionalExpectation (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  E 1 = 1 ∧ IsCompletelyPositive E ∧ (∀ A, E (E A) = E A) ∧
    (∀ A B, E (E A * B) = E A * E B ∧ E (A * E B) = E A * E B)

lemma isConditionalExpectation_def (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsConditionalExpectation E = (E 1 = 1 ∧ IsCompletelyPositive E ∧ (∀ A, E (E A) = E A) ∧
      (∀ A B, E (E A * B) = E A * E B ∧ E (A * E B) = E A * E B)) := rfl

@[simp, grind =] lemma isConditionalExpectation_iff (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsConditionalExpectation E ↔ E 1 = 1 ∧ IsCompletelyPositive E ∧ (∀ A, E (E A) = E A) ∧
      (∀ A B, E (E A * B) = E A * E B ∧ E (A * E B) = E A * E B) := Iff.rfl

lemma IsConditionalExpectation.map_one {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) : E 1 = 1 := hE.1
lemma IsConditionalExpectation.isCompletelyPositive {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) : IsCompletelyPositive E := hE.2.1
lemma IsConditionalExpectation.idem {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) : E (E A) = E A := hE.2.2.1 A
lemma IsConditionalExpectation.bimod_left {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) (A B : Matrix ι ι ℂ) : E (E A * B) = E A * E B :=
  (hE.2.2.2 A B).1
lemma IsConditionalExpectation.bimod_right {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) (A B : Matrix ι ι ℂ) : E (A * E B) = E A * E B :=
  (hE.2.2.2 A B).2
lemma IsConditionalExpectation.isStarPreserving {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) : IsStarPreserving E := hE.2.1.isStarPreserving

lemma IsConditionalExpectation.dephasingGenerator_idem {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) :
    dephasingGenerator E (dephasingGenerator E A) = dephasingGenerator E A := by
  simp [dephasingGenerator_apply, map_sub, hE.idem]

lemma IsConditionalExpectation.comp_dephasingGenerator {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) : E (dephasingGenerator E A) = 0 := by
  rw [dephasingGenerator_apply, map_sub, hE.idem, sub_self]

/-- Explicit formula $P_t(A) = e^{-t} A + (1 - e^{-t}) E(A)$ for `dephasingGenerator E`. -/
theorem IsConditionalExpectation.semigroupExp_dephasingGenerator
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E) (t : ℝ)
    (A : Matrix ι ι ℂ) : semigroupExp (dephasingGenerator E) t A =
      ((Real.exp (-t) : ℝ) : ℂ) • A + ((1 - Real.exp (-t) : ℝ) : ℂ) • E A := by
  open scoped Matrix.Norms.L2Operator in
  let Lclm : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (dephasingGenerator E).toContinuousLinearMap
  have hpow : ∀ k : ℕ, ((-t : ℂ) • Lclm) ^ (k + 1) = ((-t : ℂ) ^ (k + 1)) • Lclm := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ ((-t : ℂ) • Lclm) (k + 1), ih, pow_succ (-t : ℂ) (k + 1)]; ext X i j
      have hidem := congrArg (fun M ↦ M i j) (hE.dephasingGenerator_idem X)
      simp only [Lclm, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, smul_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.smul_apply, smul_eq_mul] at hidem ⊢
      rw [hidem]; ring
  let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) A
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-t : ℂ) • Lclm)).mapL ev
  have hexpC : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (-t : ℂ) ^ k) (Complex.exp (-t : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul, mul_comm] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-t : ℂ)
  have hsumR : HasSum (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • (((-t : ℂ) • Lclm) ^ k)))
      (((Real.exp (-t) : ℝ) : ℂ) • A + ((1 - Real.exp (-t) : ℝ) : ℂ) • E A) := by
    have hf_eq : (fun k : ℕ ↦ ev ((k.factorial : ℂ)⁻¹ • (((-t : ℂ) • Lclm) ^ k))) =
        fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * (-t : ℂ) ^ k) • (A - E A) +
          if k = 0 then E A else 0 := by
      ext (_ | k) : 1
      · simp [ev, Lclm]
      · dsimp only [ev]
        rw [ContinuousLinearMap.apply_apply, smul_apply, hpow k, smul_apply, smul_smul]
        simp [Lclm]
    rw [hf_eq]; convert (hexpC.smul_const (A - E A)).add (hasSum_ite_eq 0 (E A)) using 1
    rw [← Complex.ofReal_neg, Complex.ofReal_exp, smul_sub]; push_cast; module
  exact hsumL.unique hsumR

/-- The dephasing generator $\mathcal{L}(A) = A - E(A)$ generates a quantum Markov semigroup. -/
theorem IsConditionalExpectation.dephasing_isQMSGenerator {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) : IsQMSGenerator (dephasingGenerator E) := by
  intro t ht
  have hPt : semigroupExp (dephasingGenerator E) t =
      ((Real.exp (-t) : ℝ) : ℂ) • LinearMap.id + ((1 - Real.exp (-t) : ℝ) : ℂ) • E :=
    LinearMap.ext (hE.semigroupExp_dephasingGenerator t)
  rw [hPt]
  refine ⟨?_, (isCompletelyPositive_id.smul (Real.exp_nonneg _)).add
    (hE.isCompletelyPositive.smul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, hE.map_one,
    ← add_smul]
  push_cast; ring_nf; simp

omit [DecidableEq ι] in
lemma carreDuChamp_dephasingGenerator
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    carreDuChamp (dephasingGenerator E) A B =
      (1 / 2 : ℂ) • ((A - E A)ᴴ * (B - E B) + (E (Aᴴ * B) - (E A)ᴴ * E B)) := by
  rw [carreDuChamp_def, dephasingGenerator_apply, dephasingGenerator_apply,
    dephasingGenerator_apply]
  congr 1; simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub]; abel

lemma IsConditionalExpectation.carreDuChamp_dephasingGenerator_expect_left
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (A B : Matrix ι ι ℂ) : carreDuChamp (dephasingGenerator E) (E A) B = 0 := by
  rw [carreDuChamp_dephasingGenerator, hE.idem, sub_self, Matrix.conjTranspose_zero,
    Matrix.zero_mul, zero_add, ← hE.isStarPreserving.map_conjTranspose, hE.bimod_left, sub_self,
    smul_zero]

lemma IsConditionalExpectation.carreDuChamp_dephasingGenerator_expect_right
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (A B : Matrix ι ι ℂ) : carreDuChamp (dephasingGenerator E) A (E B) = 0 := by
  rw [← conjTranspose_carreDuChamp hE.dephasing_isQMSGenerator.isStarPreserving,
    hE.carreDuChamp_dephasingGenerator_expect_left, Matrix.conjTranspose_zero]

lemma IsConditionalExpectation.carreDuChamp_dephasingGenerator_sub_expect
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) :
    carreDuChamp (dephasingGenerator E) (A - E A) (A - E A) =
      carreDuChamp (dephasingGenerator E) A A := by
  simp only [sub_eq_add_neg, carreDuChamp_add_left, carreDuChamp_add_right,
    show -E A = (-1 : ℂ) • E A by simp, carreDuChamp_smul_left, carreDuChamp_smul_right,
    hE.carreDuChamp_dephasingGenerator_expect_left,
    hE.carreDuChamp_dephasingGenerator_expect_right, smul_zero, add_zero]

lemma IsConditionalExpectation.iteratedCarreDuChamp_dephasingGenerator
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) :
    iteratedCarreDuChamp (dephasingGenerator E) A A = (1 / 2 : ℂ) •
      (carreDuChamp (dephasingGenerator E) A A + E (carreDuChamp (dephasingGenerator E) A A)) := by
  rw [iteratedCarreDuChamp_def, dephasingGenerator_apply, dephasingGenerator_apply]
  have hL : carreDuChamp (dephasingGenerator E) (A - E A) A =
      carreDuChamp (dephasingGenerator E) A A := by
    rw [sub_eq_add_neg, carreDuChamp_add_left, show -E A = (-1 : ℂ) • E A by simp,
      carreDuChamp_smul_left, hE.carreDuChamp_dephasingGenerator_expect_left, smul_zero, add_zero]
  have hR : carreDuChamp (dephasingGenerator E) A (A - E A) =
      carreDuChamp (dephasingGenerator E) A A := by
    rw [sub_eq_add_neg, carreDuChamp_add_right, show -E A = (-1 : ℂ) • E A by simp,
      carreDuChamp_smul_right, hE.carreDuChamp_dephasingGenerator_expect_right, smul_zero, add_zero]
  rw [hL, hR]; congr 1; abel

end WithDecidable

private lemma zero_mem_pimsnerPopaSet {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsCompletelyPositive E) :
    (0 : ℝ) ∈ {C : ℝ | 0 ≤ C ∧ ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)} :=
  ⟨le_rfl, fun A hA ↦ by simpa [Matrix.le_iff] using hE.posSemidef hA⟩

end ConditionalExpectationFintype

section PimsnerPopaFinite

variable {ι : Type*} [Finite ι] [Nonempty ι]

private lemma bddAbove_pimsnerPopaSet (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove {C : ℝ | 0 ≤ C ∧ ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨(normTrace (E 1)).re, fun C hC ↦ ?_⟩
  have htr := normTrace_posSemidef_re_nonneg
    (Matrix.le_iff.mp (hC.2 1 Matrix.PosDef.one.posSemidef))
  rw [normTrace_sub, normTrace_smul, normTrace_one, mul_one, Complex.sub_re,
    Complex.ofReal_re] at htr; linarith

/-- For a unital linear map $E$, the Pimsner–Popa index satisfies $C(E) \le 1$. -/
theorem pimsnerPopaIndex_le_one [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h1 : E 1 = 1) : pimsnerPopaIndex E ≤ 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pimsnerPopaIndex_def]
  set S := {C : ℝ | 0 ≤ C ∧ ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)}
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun C hC ↦ ?_
    have hle := Matrix.le_iff.mp (hC.2 1 Matrix.PosDef.one.posSemidef)
    rw [h1] at hle; have htr := normTrace_posSemidef_re_nonneg hle
    rw [normTrace_sub, normTrace_smul, normTrace_one, mul_one, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re] at htr; linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

lemma le_pimsnerPopaIndex {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ A : Matrix ι ι ℂ, A.PosSemidef → ((C : ℂ) • A ≤ E A)) :
    C ≤ pimsnerPopaIndex E := le_csSup (bddAbove_pimsnerPopaSet E) ⟨hC0, hC⟩

end PimsnerPopaFinite

section PimsnerPopaCP

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a completely positive map $E$, $C(E) A \le E(A)$ for every positive semidefinite $A$. -/
theorem pimsnerPopaIndex_smul_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hcp : IsCompletelyPositive E) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (pimsnerPopaIndex E : ℂ) • A ≤ E A := by
  have hclosed : IsClosed {c : ℝ | (c : ℂ) • A ≤ E A} := isClosed_setOfPred_posSemidef.preimage
    (continuous_const.sub (Complex.continuous_ofReal.smul continuous_const))
  exact hclosed.closure_subset (closure_mono (fun c (hc : c ∈ {C : ℝ | 0 ≤ C ∧ ∀ B : Matrix ι ι ℂ,
    B.PosSemidef → ((C : ℂ) • B ≤ E B)}) ↦ hc.2 A hA)
    (csSup_mem_closure ⟨0, zero_mem_pimsnerPopaSet hcp⟩ (bddAbove_pimsnerPopaSet E)))

end PimsnerPopaCP

section DephasingGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- If $\tau(E(A)\sigma) = \tau(A\sigma)$ for all $A$, then `dephasingGenerator E` is GNS-symmetric
with respect to $\sigma$. -/
theorem IsConditionalExpectation.dephasing_isGNSSymmetric {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (hinv : ∀ A : Matrix ι ι ℂ, normTrace (E A * σ) = normTrace (A * σ)) :
    IsGNSSymmetric σ (dephasingGenerator E) := by
  rw [isGNSSymmetric_iff_gnsAdjoint_eq hσ, eq_comm, eq_gnsAdjoint_iff hσ]; intro A B
  have hEB : normTrace (E A * B * σ) = normTrace (A * E B * σ) := by
    rw [← hinv (E A * B), hE.bimod_left, ← hE.bimod_right, hinv (A * E B)]
  simp only [dephasingGenerator_apply, sub_mul, mul_sub, normTrace_sub, hEB]

/-- For a conditional expectation $E$, the Pimsner–Popa index satisfies $C(E) \le 1$. -/
theorem IsConditionalExpectation.pimsnerPopaIndex_le_one {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) : pimsnerPopaIndex E ≤ 1 :=
  QuantumMarkovSemigroup.pimsnerPopaIndex_le_one hE.map_one

/-- For a conditional expectation $E$, $C(E) A \le E(A)$ for every positive semidefinite $A$. -/
theorem IsConditionalExpectation.pimsnerPopaIndex_smul_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : IsConditionalExpectation E) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (pimsnerPopaIndex E : ℂ) • A ≤ E A :=
  QuantumMarkovSemigroup.pimsnerPopaIndex_smul_le hE.isCompletelyPositive hA

/-! ### Bakry–Émery curvature bound for dephasing semigroups (`lem:Bakry-Emery_dephasing`) -/

/-- Infinitesimal Bakry–Émery bound $\Gamma_2(A) \ge K \Gamma(A)$ for `dephasingGenerator E` with
$K = \frac{1}{2} + \frac{C(E)}{1 + C(E)}$ (`lem:Bakry-Emery_dephasing`). -/
theorem IsConditionalExpectation.dephasing_gamma2_ge
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ) :
    (iteratedCarreDuChamp (dephasingGenerator E) A A -
      ((1 / 2 + pimsnerPopaIndex E / (1 + pimsnerPopaIndex E) : ℝ) : ℂ) •
        carreDuChamp (dephasingGenerator E) A A).PosSemidef := by
  let c := pimsnerPopaIndex E
  let K : ℝ := 1 / 2 + c / (1 + c)
  have h1c : 0 < 1 + c := by linarith [pimsnerPopaIndex_nonneg E]
  let B := A - E A
  have hEB : E B = 0 := hE.comp_dephasingGenerator A
  have hΓB : carreDuChamp (dephasingGenerator E) B B = (1 / 2 : ℂ) • (Bᴴ * B + E (Bᴴ * B)) := by
    rw [carreDuChamp_dephasingGenerator E B B, hEB]; simp
  have hEΓB : E (carreDuChamp (dephasingGenerator E) B B) = E (Bᴴ * B) := by
    rw [hΓB, map_smul, map_add, hE.idem]
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hE.iteratedCarreDuChamp_dephasingGenerator A,
    ← hE.carreDuChamp_dephasingGenerator_sub_expect A, hEΓB, hΓB]
  have halg : (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (Bᴴ * B + E (Bᴴ * B)) + E (Bᴴ * B)) -
      ((K : ℝ) : ℂ) • ((1 / 2 : ℂ) • (Bᴴ * B + E (Bᴴ * B))) =
      (1 / (2 * (1 + c)) : ℝ) • (E (Bᴴ * B) - (c : ℂ) • (Bᴴ * B)) := by
    have h1cC : (1 + (c : ℂ)) ≠ 0 := by exact_mod_cast h1c.ne'
    ext i j; simp only [K, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]; push_cast; field_simp [h1cC]; ring
  rw [halg]
  exact (hE.pimsnerPopaIndex_smul_le (Matrix.posSemidef_conjTranspose_mul_self B)).smul
    (by positivity : 0 ≤ (1 / (2 * (1 + c)) : ℝ))

/-- Bakry–Émery gradient estimate $\Gamma(P_t A) \le e^{-2Kt} P_t \Gamma(A)$ for the dephasing
semigroup $(P_t)$ with $K = \frac{1}{2} + \frac{C(E)}{1 + C(E)}$ (`lem:Bakry-Emery_dephasing`). -/
theorem IsConditionalExpectation.bakryEmery_dephasing
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E) (A : Matrix ι ι ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (((Real.exp (-2 * (1 / 2 + pimsnerPopaIndex E / (1 + pimsnerPopaIndex E)) * t) : ℝ) : ℂ) •
      semigroupExp (dephasingGenerator E) t (carreDuChamp (dephasingGenerator E) A A) -
      carreDuChamp (dephasingGenerator E) (semigroupExp (dephasingGenerator E) t A)
        (semigroupExp (dephasingGenerator E) t A)).PosSemidef := by
  let L := dephasingGenerator E
  let K : ℝ := 1 / 2 + pimsnerPopaIndex E / (1 + pimsnerPopaIndex E)
  have hPt_Γ : carreDuChamp L (semigroupExp L t A) (semigroupExp L t A) =
      ((Real.exp (-2 * t) : ℝ) : ℂ) • carreDuChamp L A A := by
    rw [hE.semigroupExp_dephasingGenerator t A]
    simp only [L, carreDuChamp_add_left, carreDuChamp_add_right, carreDuChamp_smul_left,
      carreDuChamp_smul_right, hE.carreDuChamp_dephasingGenerator_expect_left,
      hE.carreDuChamp_dephasingGenerator_expect_right, smul_zero, add_zero, Complex.star_def,
      Complex.conj_ofReal, smul_smul]
    congr 1; rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_inj]; congr 1; ring
  rw [hPt_Γ, hE.semigroupExp_dephasingGenerator t (carreDuChamp L A A)]
  have hc0 := pimsnerPopaIndex_nonneg E
  have hc1 := hE.pimsnerPopaIndex_le_one
  have hK_lo : 1 / 2 ≤ K := by
    dsimp only [K]; linarith [div_nonneg hc0 (by linarith : 0 ≤ 1 + pimsnerPopaIndex E)]
  have hK_hi : K ≤ 1 := by
    dsimp only [K]
    have : pimsnerPopaIndex E / (1 + pimsnerPopaIndex E) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hγ2 : ((1 / 2 : ℝ) • (E (carreDuChamp L A A) - ((2 * K - 1 : ℝ) : ℂ) •
      carreDuChamp L A A)).PosSemidef := by
    convert hE.dephasing_gamma2_ge A using 1
    rw [hE.iteratedCarreDuChamp_dephasingGenerator A]; ext i j
    simp only [K, L, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Complex.real_smul,
      smul_eq_mul]; push_cast; ring
  have hE_ge :
      (E (carreDuChamp L A A) - ((2 * K - 1 : ℝ) : ℂ) • carreDuChamp L A A).PosSemidef := by
    have h2 := hγ2.smul (show (0 : ℝ) ≤ 2 by norm_num)
    rwa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2
  let α : ℝ := 2 - 2 * K
  have hjensen : 1 ≤ (1 - α) * Real.exp (α * t) + α * Real.exp (-(1 - α) * t) := by
    have hα0 : 0 ≤ 1 - α := by change 0 ≤ 1 - (2 - 2 * K); linarith
    have hα1 : 0 ≤ α := by change 0 ≤ 2 - 2 * K; linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (α * t)) (Set.mem_univ (-(1 - α) * t)) hα0 hα1
      (by ring)
    have hzero : (1 - α) • (α * t) + α • (-(1 - α) * t) = 0 := by simp only [smul_eq_mul]; ring
    rw [hzero, Real.exp_zero] at hconv; simpa only [smul_eq_mul] using hconv
  have hcoeff_pos : 0 ≤ Real.exp (-2 * K * t) * Real.exp (-t) +
      Real.exp (-2 * K * t) * (1 - Real.exp (-t)) * (2 * K - 1) - Real.exp (-2 * t) := by
    have h1 : Real.exp (-2 * t) * Real.exp (α * t) = Real.exp (-2 * K * t) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    have h2 : Real.exp (-2 * t) * Real.exp (-(1 - α) * t) =
        Real.exp (-2 * K * t) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [α]; ring
    have heq : Real.exp (-2 * K * t) * Real.exp (-t) +
        Real.exp (-2 * K * t) * (1 - Real.exp (-t)) * (2 * K - 1) - Real.exp (-2 * t) =
        Real.exp (-2 * t) * ((1 - α) * Real.exp (α * t) + α * Real.exp (-(1 - α) * t) - 1) := by
      linear_combination -(1 - α) * h1 - α * h2
    rw [heq]; exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hjensen)
  have hdecomp : ((Real.exp (-2 * K * t) : ℝ) : ℂ) •
        (((Real.exp (-t) : ℝ) : ℂ) • carreDuChamp L A A +
          ((1 - Real.exp (-t) : ℝ) : ℂ) • E (carreDuChamp L A A)) -
        ((Real.exp (-2 * t) : ℝ) : ℂ) • carreDuChamp L A A =
      (Real.exp (-2 * K * t) * (1 - Real.exp (-t)) : ℝ) •
        (E (carreDuChamp L A A) - ((2 * K - 1 : ℝ) : ℂ) • carreDuChamp L A A) +
      (Real.exp (-2 * K * t) * Real.exp (-t) +
        Real.exp (-2 * K * t) * (1 - Real.exp (-t)) * (2 * K - 1) -
          Real.exp (-2 * t) : ℝ) • carreDuChamp L A A := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]; push_cast; ring
  rw [hdecomp]
  have h1_nn : 0 ≤ Real.exp (-2 * K * t) * (1 - Real.exp (-t)) :=
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hΓ_psd : (carreDuChamp L A A).PosSemidef := by
    simpa using carreDuChamp_completePos hE.dephasing_isQMSGenerator 1 (fun _ ↦ A) (fun _ ↦ 1)
  exact (hE_ge.smul h1_nn).add (hΓ_psd.smul hcoeff_pos)

/-! ### Intertwining curvature for dephasing semigroups (`prop:intertwining_curv_dephasing`) -/

section IntertwiningDephasing

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

lemma IsConditionalExpectation.partialMap_expect_eq_zero {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (C : FirstOrderDiffCalc hσ (dephasingGenerator E)) (A : Matrix ι ι ℂ) :
    C.partialMap (E A) = 0 := by
  rw [← HilbertCStarBimodule.modInner_self_eq_zero_iff, C.modInner_partialMap,
    hE.carreDuChamp_dephasingGenerator_expect_left]

lemma IsConditionalExpectation.partialMap_dephasingGenerator {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (C : FirstOrderDiffCalc hσ (dephasingGenerator E)) (A : Matrix ι ι ℂ) :
    C.partialMap (dephasingGenerator E A) = C.partialMap A := by
  rw [dephasingGenerator_apply, map_sub, hE.partialMap_expect_eq_zero C A, sub_zero]

/-- Intertwining curvature lower bound $\frac{1}{2} + \frac{C(E)}{1 + C(E)}$ for the dephasing
semigroup generated by `dephasingGenerator E` (`prop:intertwining_curv_dephasing`). -/
theorem IsConditionalExpectation.hasIntertwiningCurvature_dephasing {σ : Matrix ι ι ℂ}
    {hσ : σ.PosDef} {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsConditionalExpectation E)
    (hinv : ∀ A : Matrix ι ι ℂ, normTrace (E A * σ) = normTrace (A * σ))
    (C : FirstOrderDiffCalc hσ (dephasingGenerator E)) :
    HasIntertwiningCurvature C (1 / 2 + pimsnerPopaIndex E / (1 + pimsnerPopaIndex E)) := by
  let L := dephasingGenerator E
  let K : ℝ := 1 / 2 + pimsnerPopaIndex E / (1 + pimsnerPopaIndex E)
  let H := GNSBimodule C.F hσ
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let partGNS : Matrix ι ι ℂ →ₗ[ℂ] H := (toGNSBimodule C.F hσ).toLinearMap.comp C.partialMap
  let U : Submodule ℂ H := LinearMap.range partGNS
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let PGNS : H →L[ℂ] H := U.starProjection
  let P : C.F →ₗ[ℂ] C.F := (toGNSBimodule C.F hσ).symm.toLinearMap.comp
    (PGNS.toLinearMap.comp (toGNSBimodule C.F hσ).toLinearMap)
  let Lvec : C.F →ₗ[ℂ] C.F := P + ((2 * K : ℝ) : ℂ) • (LinearMap.id - P)
  have hP_toGNS : ∀ ξ : C.F, toGNSBimodule C.F hσ (P ξ) = PGNS (toGNSBimodule C.F hσ ξ) :=
    fun _ ↦ rfl
  have hP_partial : ∀ A : Matrix ι ι ℂ, P (C.partialMap A) = C.partialMap A := fun A ↦
    (toGNSBimodule C.F hσ).injective (Submodule.starProjection_eq_self_iff.mpr ⟨A, rfl⟩)
  have hP_J : ∀ ξ : C.F, C.J (P ξ) = P (C.J ξ) := fun ξ ↦ by
    symm; apply (toGNSBimodule C.F hσ).injective; rw [hP_toGNS]
    have hmem : toGNSBimodule C.F hσ (C.J (P ξ)) ∈ U := by
      obtain ⟨A, hA⟩ := Submodule.starProjection_apply_mem U (toGNSBimodule C.F hσ ξ)
      refine ⟨modularPower σ (1 / 2) Aᴴ, ?_⟩
      change toGNSBimodule C.F hσ (C.partialMap (modularPower σ (1 / 2) Aᴴ)) = _
      rw [C.partialMap_J, show P ξ = C.partialMap A from
        (toGNSBimodule C.F hσ).injective (hP_toGNS ξ ▸ hA.symm)]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w ⟨B, hB⟩ ↦ ?_
    subst hB; let B' := modularPower σ (1 / 2) Bᴴ
    have hJB' : C.J (C.partialMap B') = C.partialMap B := by
      rw [← C.partialMap_J B']; dsimp only [B']
      rw [modularPower_conjTranspose hσ, ← modularPower_add hσ,
        show (1 / 2 : ℂ) + -star (1 / 2 : ℂ) = 0 by norm_num, modularPower_zero hσ,
        Matrix.conjTranspose_conjTranspose]
    have horth : gnsBimoduleInner σ (ξ - P ξ) (C.partialMap B') = 0 :=
      Submodule.starProjection_inner_eq_zero (toGNSBimodule C.F hσ ξ) (partGNS B') ⟨B', rfl⟩
    change gnsBimoduleInner σ (C.J ξ - C.J (P ξ)) (C.partialMap B) = 0
    rw [← map_sub C.J ξ (P ξ), ← hJB', C.J_inner,
      ← gnsBimoduleInner_conj_symm hσ.isHermitian, horth, star_zero]
  rw [hasIntertwiningCurvature_iff_exists_vecGenerator C hE.dephasing_isQMSGenerator
    (hE.dephasing_isGNSSymmetric hσ hinv) K]
  refine ⟨Lvec, fun A ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · change P (C.partialMap A) + ((2 * K : ℝ) : ℂ) • (C.partialMap A - P (C.partialMap A)) = _
    rw [hP_partial A, sub_self, smul_zero, add_zero, hE.partialMap_dephasingGenerator C A]
  · change C.J (P ξ + ((2 * K : ℝ) : ℂ) • (ξ - P ξ)) =
      P (C.J ξ) + ((2 * K : ℝ) : ℂ) • (C.J ξ - P (C.J ξ))
    rw [map_add, C.J.map_smulₛₗ, Complex.conj_ofReal, map_sub, hP_J ξ]
  · obtain ⟨A, hA⟩ := Submodule.starProjection_apply_mem U (toGNSBimodule C.F hσ ξ)
    have hPA : P ξ = C.partialMap A := (toGNSBimodule C.F hσ).injective (hP_toGNS ξ ▸ hA.symm)
    let η : C.F := ξ - P ξ
    have hξ : ξ = C.partialMap A + η := by dsimp only [η]; rw [← hPA, add_sub_cancel]
    have hLA : C.partialMap (L A) = C.partialMap A := hE.partialMap_dephasingGenerator C A
    have hLvec_ξ : Lvec ξ = C.partialMap A + ((2 * K : ℝ) : ℂ) • η := by
      change P ξ + ((2 * K : ℝ) : ℂ) • η = _; rw [hPA]
    have hE_eta_part : E (HilbertCStarBimodule.modInner η (C.partialMap A)) = 0 := by
      let Y := (E (HilbertCStarBimodule.modInner η (C.partialMap A)))ᴴ
      have hEY : E Y = Y := by dsimp only [Y]; rw [← hE.isStarPreserving.map_conjTranspose, hE.idem]
      have hpartAY : C.partialMap (A * Y) = HilbertCStarBimodule.rightAct (C.partialMap A) Y := by
        rw [C.partialMap_mul, ← hEY, hE.partialMap_expect_eq_zero C _, leftAct_zero_right, zero_add]
      have horthAY : gnsBimoduleInner σ η (C.partialMap (A * Y)) = 0 :=
        Submodule.starProjection_inner_eq_zero (toGNSBimodule C.F hσ ξ)
          (partGNS (A * Y)) ⟨A * Y, rfl⟩
      have htr0 : normTrace ((Yᴴ * Y) * σ) = 0 := by
        calc normTrace ((Yᴴ * Y) * σ)
            = normTrace ((E (HilbertCStarBimodule.modInner η (C.partialMap A)) * E Y) * σ) := by
              dsimp only [Y]; rw [Matrix.conjTranspose_conjTranspose, hEY]
          _ = normTrace ((HilbertCStarBimodule.modInner η (C.partialMap A) * Y) * σ) := by
              rw [← hE.bimod_right, hinv, hEY]
          _ = gnsBimoduleInner σ η (C.partialMap (A * Y)) := by
              rw [← modInner_rightAct_right, ← hpartAY, gnsBimoduleInner_def]
          _ = 0 := horthAY
      rw [normTrace_posSemidef_mul_posDef_eq_zero_iff
        (Matrix.posSemidef_conjTranspose_mul_self Y) hσ,
        ← normTrace_posSemidef_eq_zero_iff (Matrix.posSemidef_conjTranspose_mul_self Y),
        normTrace_conjTranspose_mul_self_eq_zero_iff] at htr0
      simpa [Y] using congrArg Matrix.conjTranspose htr0
    have hE_part_eta : E (HilbertCStarBimodule.modInner (C.partialMap A) η) = 0 := by
      rw [← modInner_conjTranspose η (C.partialMap A), hE.isStarPreserving.map_conjTranspose,
        hE_eta_part, Matrix.conjTranspose_zero]
    have hident : (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (Lvec ξ) ξ +
          HilbertCStarBimodule.modInner ξ (Lvec ξ) -
          L (HilbertCStarBimodule.modInner ξ ξ)) -
          (K : ℂ) • HilbertCStarBimodule.modInner ξ ξ =
        (iteratedCarreDuChamp L A A - (K : ℂ) • carreDuChamp L A A) +
          (1 / 2 : ℝ) • ((2 * K - 1 : ℝ) • HilbertCStarBimodule.modInner η η +
            E (HilbertCStarBimodule.modInner η η)) := by
      have hΓ2A : iteratedCarreDuChamp L A A =
          (1 / 2 : ℂ) • (HilbertCStarBimodule.modInner (C.partialMap A) (C.partialMap A) +
            HilbertCStarBimodule.modInner (C.partialMap A) (C.partialMap A) -
            L (HilbertCStarBimodule.modInner (C.partialMap A) (C.partialMap A))) := by
        rw [iteratedCarreDuChamp_def, ← C.modInner_partialMap (L A) A,
          ← C.modInner_partialMap A (L A), ← C.modInner_partialMap A A, hLA]
      rw [hLvec_ξ, hξ, hΓ2A, ← C.modInner_partialMap A A]
      simp only [HilbertCStarBimodule.modInner_add_left, HilbertCStarBimodule.modInner_add_right,
        HilbertCStarBimodule.modInner_smul_left, HilbertCStarBimodule.modInner_smul_right,
        Complex.star_def, Complex.conj_ofReal, map_add]
      have hcrossL : L (HilbertCStarBimodule.modInner (C.partialMap A) η) =
          HilbertCStarBimodule.modInner (C.partialMap A) η := by
        change dephasingGenerator E _ = _; rw [dephasingGenerator_apply, hE_part_eta, sub_zero]
      have hcrossR : L (HilbertCStarBimodule.modInner η (C.partialMap A)) =
          HilbertCStarBimodule.modInner η (C.partialMap A) := by
        change dephasingGenerator E _ = _; rw [dephasingGenerator_apply, hE_eta_part, sub_zero]
      have hLη : L (HilbertCStarBimodule.modInner η η) =
          HilbertCStarBimodule.modInner η η - E (HilbertCStarBimodule.modInner η η) := rfl
      rw [hcrossL, hcrossR, hLη]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]; push_cast; ring
    rw [hident]
    have hK_half : 0 ≤ 2 * K - 1 := by
      dsimp only [K]; have hc0 := pimsnerPopaIndex_nonneg E
      linarith [div_nonneg hc0 (by linarith : 0 ≤ 1 + pimsnerPopaIndex E)]
    have hη_psd := HilbertCStarBimodule.modInner_self_posSemidef η
    exact (hE.dephasing_gamma2_ge A).add
      (((hη_psd.smul hK_half).add (hE.isCompletelyPositive.posSemidef hη_psd)).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2))

end IntertwiningDephasing

end DephasingGeneral

/-! ### Depolarizing semigroup example and sharpness (`ex` lines 1220–1241) -/

section DepolarizingSharpness

/-- The depolarizing conditional expectation $E(A) = \tau(A) \mathbf{1}$ on $M_n(\mathbb{C})$. -/
noncomputable def depolarizingExpectation {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := normTrace A • (1 : Matrix ι ι ℂ)
  map_add' A B := by rw [normTrace_add, add_smul]
  map_smul' c A := by rw [normTrace_smul, mul_smul]; rfl

@[simp, grind =] lemma depolarizingExpectation_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    depolarizingExpectation A = normTrace A • (1 : Matrix ι ι ℂ) := rfl

private lemma normTrace_single_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    normTrace (Matrix.single i i (1 : ℂ)) = ((Fintype.card ι : ℝ) : ℂ)⁻¹ := by
  simp [normTrace_def, Matrix.trace, Matrix.diag, Matrix.single_apply]

lemma depolarizingExpectation_eq_sum_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    depolarizingExpectation A = ((Fintype.card ι : ℝ) : ℂ)⁻¹ •
      ∑ r : ι, ∑ s : ι, (Matrix.single r s (1 : ℂ))ᴴ * A * Matrix.single r s 1 := by
  have hsand : ∀ r s : ι, (Matrix.single r s (1 : ℂ))ᴴ * A * Matrix.single r s 1 =
      Matrix.single s s (A r r) := fun r s ↦ by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [hsand]; ext p q
  simp only [depolarizingExpectation_apply, normTrace_def, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, Matrix.trace, Matrix.diag]; congr 1; symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single p] <;> simp +contextual
  · simp only [hpq, ↓reduceIte]; symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    simp only [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hpq rfl).elim

lemma isCompletelyPositive_depolarizingExpectation (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompletelyPositive (depolarizingExpectation (ι := ι)) := fun m A B ↦ by
  let T : Fin m → Fin m → ι → ι → Matrix ι ι ℂ := fun j k r s ↦
    (B j)ᴴ * sandwichLinearMap (Matrix.single r s (1 : ℂ)) ((A j)ᴴ * A k) * B k
  have hLHS : ∀ j k : Fin m, (B j)ᴴ * depolarizingExpectation ((A j)ᴴ * A k) * B k =
      (Fintype.card ι : ℝ)⁻¹ • ∑ r : ι, ∑ s : ι, T j k r s := fun j k ↦ by
    rw [depolarizingExpectation_eq_sum_sandwich, Matrix.mul_smul, Matrix.smul_mul]; ext p q
    simp only [T, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_apply, Matrix.sum_apply,
      sandwichLinearMap_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  have hEq : (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * depolarizingExpectation ((A j)ᴴ * A k) * B k) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ r : ι, ∑ s : ι, ∑ j : Fin m, ∑ k : Fin m, T j k r s := by
    simp_rw [hLHS, ← Finset.smul_sum]; congr 1
    calc ∑ j, ∑ k, ∑ r, ∑ s, T j k r s
        = ∑ j, ∑ r, ∑ k, ∑ s, T j k r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ k, ∑ s, T j k r s := Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ s, ∑ k, T j k r s :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ j, ∑ k, T j k r s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hEq]
  exact (Matrix.posSemidef_sum Finset.univ fun r _ ↦ Matrix.posSemidef_sum Finset.univ fun s _ ↦
    isCompletelyPositive_sandwich (Matrix.single r s (1 : ℂ)) m A B).smul
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))

/-- For a nonempty finite type `ι`, `depolarizingExpectation` is a conditional expectation. -/
theorem isConditionalExpectation_depolarizingExpectation (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    IsConditionalExpectation (depolarizingExpectation (ι := ι)) := by
  refine ⟨by rw [depolarizingExpectation_apply, normTrace_one, one_smul],
    isCompletelyPositive_depolarizingExpectation ι, fun A ↦ by
      rw [depolarizingExpectation_apply, depolarizingExpectation_apply, normTrace_smul,
        normTrace_one, mul_one], fun A B ↦ ?_⟩
  have h1 : depolarizingExpectation (depolarizingExpectation A * B) =
      (normTrace A * normTrace B) • (1 : Matrix ι ι ℂ) := by
    rw [depolarizingExpectation_apply A, smul_mul_assoc, one_mul, depolarizingExpectation_apply,
      normTrace_smul]
  have h2 : depolarizingExpectation (A * depolarizingExpectation B) =
      (normTrace A * normTrace B) • (1 : Matrix ι ι ℂ) := by
    rw [depolarizingExpectation_apply B, mul_smul_comm, mul_one, depolarizingExpectation_apply,
      normTrace_smul, mul_comm]
  have h3 : depolarizingExpectation A * depolarizingExpectation B =
      (normTrace A * normTrace B) • (1 : Matrix ι ι ℂ) := by
    rw [depolarizingExpectation_apply, depolarizingExpectation_apply, smul_mul_smul_comm, one_mul]
  exact ⟨h1.trans h3.symm, h2.trans h3.symm⟩

lemma normTrace_depolarizingExpectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    normTrace (depolarizingExpectation A * 1) = normTrace (A * 1) := by
  by_cases hne : Nonempty ι
  · simp [depolarizingExpectation_apply]
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    simp [normTrace_def]

/-- For a nonempty finite type `ι`, the Pimsner–Popa index of `depolarizingExpectation` is
$\frac{1}{|\iota|}$. -/
theorem pimsnerPopaIndex_depolarizingExpectation (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    pimsnerPopaIndex (depolarizingExpectation (ι := ι)) = 1 / (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hCE := isConditionalExpectation_depolarizingExpectation ι
  apply le_antisymm
  · refine csSup_le ⟨0, zero_mem_pimsnerPopaSet hCE.isCompletelyPositive⟩ fun C hC ↦ ?_
    let i₀ : ι := Classical.arbitrary ι
    let P : Matrix ι ι ℂ := Matrix.single i₀ i₀ 1
    have hP_sq : Pᴴ * P = P := by
      simp [P, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
    have hle := hC.2 P (hP_sq ▸ Matrix.posSemidef_conjTranspose_mul_self P)
    rw [Matrix.le_iff, depolarizingExpectation_apply, normTrace_single_diag i₀] at hle
    have hdiag := (Complex.nonneg_iff.mp (hle.diag_nonneg (i := i₀))).1
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      Matrix.single_apply, and_self, smul_eq_mul, mul_one] at hdiag
    have hre' : (((Fintype.card ι : ℝ) : ℂ)⁻¹ - (C : ℂ)).re =
        1 / (Fintype.card ι : ℝ) - C := by
      rw [show ((Fintype.card ι : ℝ) : ℂ)⁻¹ = ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sub, Complex.ofReal_re]
    linarith
  · refine le_pimsnerPopaIndex (by positivity) fun A hA ↦ ?_
    rw [Matrix.le_iff, depolarizingExpectation_apply, normTrace_def]
    let U := hA.isHermitian.eigenvectorUnitary
    let ev := hA.isHermitian.eigenvalues
    have hdiag : (Matrix.diagonal fun i : ι ↦
        (((∑ j : ι, ev j) / (Fintype.card ι : ℝ) -
          (1 / (Fintype.card ι : ℝ)) * ev i : ℝ) : ℂ)).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr ?_
      have hle_sum := Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
      rw [show (∑ j : ι, ev j) / (Fintype.card ι : ℝ) - (1 / (Fintype.card ι : ℝ)) * ev i =
        ((∑ j : ι, ev j) - ev i) / (Fintype.card ι : ℝ) by ring]
      exact div_nonneg (sub_nonneg.mpr hle_sum) hn_pos.le
    convert Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := U)) |>.mpr hdiag using 1
    have hspec : A = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ (ev i : ℂ)) * star (U : Matrix ι ι ℂ) := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    have h1_conj : (1 : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * 1 * star (U : Matrix ι ι ℂ) := by
      rw [Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
    have hdiag_split : (Matrix.diagonal fun i : ι ↦
          (((∑ j : ι, ev j) / (Fintype.card ι : ℝ) -
            (1 / (Fintype.card ι : ℝ)) * ev i : ℝ) : ℂ)) =
        (((Fintype.card ι : ℝ) : ℂ)⁻¹ * A.trace) • (1 : Matrix ι ι ℂ) -
          ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) • Matrix.diagonal (fun i ↦ (ev i : ℂ)) := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues]; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [ev, Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        change (((∑ k : ι, hA.isHermitian.eigenvalues k) / (Fintype.card ι : ℝ) -
            1 / (Fintype.card ι : ℝ) * hA.isHermitian.eigenvalues i : ℝ) : ℂ) =
          ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ k : ι, (hA.isHermitian.eigenvalues k : ℂ) -
            ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) * (hA.isHermitian.eigenvalues i : ℂ)
        push_cast; ring
      · simp [hij]
    rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← h1_conj,
      Matrix.mul_smul, Matrix.smul_mul, ← hspec]

/-- Intertwining curvature lower bound $\frac{1}{2} + \frac{1}{|\iota| + 1}$ for the depolarizing
semigroup on $M_\iota(\mathbb{C})$ (`ex` line 1221). -/
theorem hasIntertwiningCurvature_depolarizing {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : FirstOrderDiffCalc (Matrix.PosDef.one (n := ι) (R := ℂ))
      (dephasingGenerator (depolarizingExpectation (ι := ι)))) :
    HasIntertwiningCurvature C (1 / 2 + 1 / ((Fintype.card ι : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcurv :=
    (isConditionalExpectation_depolarizingExpectation ι).hasIntertwiningCurvature_dephasing
      normTrace_depolarizingExpectation C
  rw [pimsnerPopaIndex_depolarizingExpectation] at hcurv
  rwa [show 1 / 2 + (1 / (Fintype.card ι : ℝ)) / (1 + 1 / (Fintype.card ι : ℝ)) =
    1 / 2 + 1 / ((Fintype.card ι : ℝ) + 1) by
      field_simp [hn_pos.ne', show (Fintype.card ι : ℝ) + 1 ≠ 0 by linarith]] at hcurv

/-- Sharpness of the Bakry–Émery / $\Gamma_2$ bound $\frac{1}{2} + \frac{1}{|\iota| + 1}$ on all
matrices for the depolarizing semigroup when $2 \le |\iota|$ (`ex` lines 1223–1240). -/
theorem depolarizing_gamma2_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {K : ℝ}
    (hK : ∀ A : Matrix ι ι ℂ,
      ((2 : ℂ) • iteratedCarreDuChamp
          (dephasingGenerator (depolarizingExpectation (ι := ι))) A A -
        ((2 * K : ℝ) : ℂ) • carreDuChamp
          (dephasingGenerator (depolarizingExpectation (ι := ι))) A A).PosSemidef) :
    K ≤ 1 / 2 + 1 / ((Fintype.card ι : ℝ) + 1) := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨i₁, h10⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
  have h01 : i₀ ≠ i₁ := h10.symm
  let A : Matrix ι ι ℂ := Matrix.single i₀ i₁ 1
  have hCE := isConditionalExpectation_depolarizingExpectation ι
  have hEA : depolarizingExpectation A = 0 := by
    have htrA : A.trace = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have : ¬(i₀ = i ∧ i₁ = i) := fun ⟨h1, h2⟩ ↦ h01 (h1.trans h2.symm)
      simp only [A, Matrix.diag, Matrix.single_apply, this, ↓reduceIte]
    simp [depolarizingExpectation_apply, normTrace_def, htrA]
  have hAstarA : Aᴴ * A = Matrix.single i₁ i₁ 1 := by
    simp [A, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  have htr_AstarA : normTrace (Aᴴ * A) = ((Fintype.card ι : ℝ) : ℂ)⁻¹ := by
    rw [hAstarA, normTrace_single_diag]
  have hΓA : carreDuChamp (dephasingGenerator (depolarizingExpectation (ι := ι))) A A =
      (1 / 2 : ℂ) • (Matrix.single i₁ i₁ 1 +
        ((Fintype.card ι : ℝ) : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
    rw [carreDuChamp_dephasingGenerator _ A A, hEA, sub_zero, Matrix.conjTranspose_zero,
      Matrix.zero_mul, sub_zero, depolarizingExpectation_apply, htr_AstarA, hAstarA]
  have hEΓA : depolarizingExpectation
      (carreDuChamp (dephasingGenerator (depolarizingExpectation (ι := ι))) A A) =
      ((Fintype.card ι : ℝ) : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
    rw [hΓA, map_smul, map_add, map_smul, hCE.map_one, depolarizingExpectation_apply, ← hAstarA,
      htr_AstarA]; ext r s; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h2Γ2 : (2 : ℂ) •
        iteratedCarreDuChamp (dephasingGenerator (depolarizingExpectation (ι := ι))) A A -
      ((2 * K : ℝ) : ℂ) •
        carreDuChamp (dephasingGenerator (depolarizingExpectation (ι := ι))) A A =
      ((1 - 2 * K : ℝ) : ℂ) •
        carreDuChamp (dephasingGenerator (depolarizingExpectation (ι := ι))) A A +
        ((Fintype.card ι : ℝ) : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
    rw [hCE.iteratedCarreDuChamp_dephasingGenerator A, hEΓA]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hpsd := hK A; rw [h2Γ2, hΓA] at hpsd
  have hdiag := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i₁))).1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, and_self, ↓reduceIte,
    Matrix.one_apply, smul_eq_mul, mul_one] at hdiag
  have hn_pos : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  have hre : 0 ≤ (1 - 2 * K) * ((1 / 2 : ℝ) * (1 + 1 / (Fintype.card ι : ℝ))) +
      1 / (Fintype.card ι : ℝ) := by
    rwa [show (((1 - 2 * K : ℝ) : ℂ) * ((1 / 2 : ℂ) * (1 + ((Fintype.card ι : ℝ) : ℂ)⁻¹)) +
        ((Fintype.card ι : ℝ) : ℂ)⁻¹) =
      (((1 - 2 * K) * ((1 / 2 : ℝ) * (1 + 1 / (Fintype.card ι : ℝ))) +
        1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re] at hdiag
  rw [show (1 - 2 * K) * ((1 / 2 : ℝ) * (1 + 1 / (Fintype.card ι : ℝ))) +
      1 / (Fintype.card ι : ℝ) =
    (((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) *
      ((1 / 2 + 1 / ((Fintype.card ι : ℝ) + 1)) - K) by
      field_simp [hn_pos.ne', show (Fintype.card ι : ℝ) + 1 ≠ 0 by linarith]; ring] at hre
  linarith [nonneg_of_mul_nonneg_right hre
    (by positivity : 0 < ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ))]

/-- Sharpness of the intertwining curvature bound $\frac{1}{2} + \frac{1}{|\iota| + 1}$ for the
depolarizing semigroup on $M_\iota(\mathbb{C})$ when $2 \le |\iota|$ (`ex` lines 1223–1240). -/
theorem depolarizing_intertwiningCurvature_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (C : @FirstOrderDiffCalc ι _ _ (Fintype.card_pos_iff.mp (by omega))
      (1 : Matrix ι ι ℂ) Matrix.PosDef.one
      (dephasingGenerator (depolarizingExpectation (ι := ι))))
    {K : ℝ} (hK : @HasIntertwiningCurvature ι _ _ (Fintype.card_pos_iff.mp (by omega))
      (1 : Matrix ι ι ℂ) Matrix.PosDef.one
      (dephasingGenerator (depolarizingExpectation (ι := ι))) C K) :
    K ≤ 1 / 2 + 1 / ((Fintype.card ι : ℝ) + 1) := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let L := dephasingGenerator (depolarizingExpectation (ι := ι))
  obtain ⟨Lvec, hinter, -, -, hG2⟩ := (hasIntertwiningCurvature_iff_exists_vecGenerator_comm_V C
    (isConditionalExpectation_depolarizingExpectation ι).dephasing_isQMSGenerator K).mp hK
  refine depolarizing_gamma2_sharp hcard fun A ↦ ?_
  have h := hG2 (C.partialMap A)
  rw [hinter A, C.modInner_partialMap (L A) A, C.modInner_partialMap A (L A),
    C.modInner_partialMap A A, ← iteratedCarreDuChamp_def] at h
  have h2 := h.smul (show (0 : ℝ) ≤ 2 by norm_num)
  have heq : (2 : ℝ) • (iteratedCarreDuChamp L A A - (K : ℂ) • carreDuChamp L A A) =
      (2 : ℂ) • iteratedCarreDuChamp L A A - ((2 * K : ℝ) : ℂ) • carreDuChamp L A A := by
    ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  rwa [heq] at h2

end DepolarizingSharpness

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
