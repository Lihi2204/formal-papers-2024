module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2401_11364.Homogenization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# AIRs, Relaxed AIRs, Custom-Gate Folding, Verifier Input, and Nova R1CS

This module formalizes Sections 2.1–2.2, 3.1–3.4, and 5.1 (`main.tex:79-145, 177-337, 533-537`)
of Aard Vark and Yan X Zhang, *Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`).

## Main definitions

* `Papers.arxiv_2401_11364.AdditiveHomCommitment`: `F`-linear (additively and
  scalar-homomorphic) commitment scheme (`main.tex:130-135`).
* `Papers.arxiv_2401_11364.AIRStructure`: preprocessed algebraic intermediate representation
  (PAIR / AIR) with `l` constraint polynomials in `2w` variables on `n` cyclic rows
  (`main.tex:79-91`).
* `Papers.arxiv_2401_11364.RelaxedAIRPair`, `Papers.arxiv_2401_11364.CommittedRelaxedAIR`:
  relaxed AIR and committed relaxed AIR instance-witness pairs (`main.tex:183-217`).
* `Papers.arxiv_2401_11364.singleFoldProver`, `Papers.arxiv_2401_11364.singleFoldVerifier`,
  `Papers.arxiv_2401_11364.fullFoldProver`, `Papers.arxiv_2401_11364.fullFoldVerifier`:
  Protocol 3.1 (`\label{protocol:single-fold}`, `main.tex:228-252`) and Protocol 3.2
  (`main.tex:258-283`).
* `Papers.arxiv_2401_11364.CGVISystem`, `Papers.arxiv_2401_11364.CGVIRelaxedPair`,
  `Papers.arxiv_2401_11364.CGVICommittedInstance`: Protocol 3.3 (`\label{protocol:full-cgvi}`,
  `main.tex:286-337`) for custom gates with verifier input.
* `Papers.arxiv_2401_11364.R1CSSystem`: Nova's R1CS folding as a degree-`2` special case
  (`main.tex:533-537`).

## Main results

* `Papers.arxiv_2401_11364.AIRStructure.satisfiesRelaxed_promoteAIR_iff` and
  `Papers.arxiv_2401_11364.AIRStructure.satisfiesRelaxed_zero`.
* `Papers.arxiv_2401_11364.singleFold_satisfiesRelaxed`,
  `Papers.arxiv_2401_11364.singleFold_committed_complete`: completeness of Protocol 3.1.
* `Papers.arxiv_2401_11364.fullFold_satisfiesRelaxed`,
  `Papers.arxiv_2401_11364.fullFold_committed_complete`: completeness of Protocol 3.2.
* `Papers.arxiv_2401_11364.CGVISystem.singleFold_satisfiesRelaxed`,
  `Papers.arxiv_2401_11364.CGVISystem.singleFold_committed_complete`,
  `Papers.arxiv_2401_11364.CGVISystem.fullFold_satisfiesRelaxed`,
  `Papers.arxiv_2401_11364.CGVISystem.fullFold_committed_complete`: completeness of Protocol 3.3.
* `Papers.arxiv_2401_11364.R1CSSystem.singleFold_complete`: recovery of Nova's R1CS folding.
-/

public section

namespace Papers.arxiv_2401_11364

open MvPolynomial

/-! ### Section 2.2: Additively homomorphic commitments -/

/-- An `F`-linear (additively and scalar-homomorphic) commitment scheme (`main.tex:130-135`),
taking a message in `M` and opening randomness in `Rnd` to a commitment in `C`. Deterministic
schemes such as KZG are obtained by taking `Rnd = PUnit`. -/
@[ext]
structure AdditiveHomCommitment (F M Rnd C : Type*) [Semiring F]
    [AddCommMonoid M] [Module F M] [AddCommMonoid Rnd] [Module F Rnd]
    [AddCommMonoid C] [Module F C] where
  /-- Commitment map `Com(pp, x, ρ)`. -/
  commit : M → Rnd → C
  /-- Additive homomorphism: `Com(x + y, ρ₁ + ρ₂) = Com(x, ρ₁) + Com(y, ρ₂)`. -/
  map_add : ∀ x y ρ₁ ρ₂, commit (x + y) (ρ₁ + ρ₂) = commit x ρ₁ + commit y ρ₂
  /-- Scalar homomorphism: `Com(r • x, r • ρ) = r • Com(x, ρ)`. -/
  map_smul : ∀ (r : F) x ρ, commit (r • x) (r • ρ) = r • commit x ρ

namespace AdditiveHomCommitment

variable {F M Rnd C : Type*} [Semiring F]
  [AddCommMonoid M] [Module F M] [AddCommMonoid Rnd] [Module F Rnd]
  [AddCommMonoid C] [Module F C]

/-- Committing to zero message with zero randomness gives the zero commitment. -/
@[simp]
theorem map_zero (S : AdditiveHomCommitment F M Rnd C) : S.commit 0 0 = 0 := by
  have h := S.map_smul (0 : F) 0 0
  simpa using h

/-- Committing commutes with finite sums. -/
theorem map_sum (S : AdditiveHomCommitment F M Rnd C) {α : Type*} (s : Finset α)
    (x : α → M) (ρ : α → Rnd) :
    S.commit (∑ a ∈ s, x a) (∑ a ∈ s, ρ a) = ∑ a ∈ s, S.commit (x a) (ρ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, S.map_add, ih]

/-- Build a deterministic `AdditiveHomCommitment` from any `F`-linear map `M →ₗ[F] C`. -/
def ofLinearMap (L : M →ₗ[F] C) : AdditiveHomCommitment F M PUnit C where
  commit x _ := L x
  map_add x y _ _ := L.map_add x y
  map_smul r x _ := L.map_smul r x

end AdditiveHomCommitment

/-! ### Sections 2.1 & 3.1: PAIR / AIR and Relaxed AIR Instances -/

/-- A preprocessed algebraic intermediate representation (PAIR / AIR) structure over `F` with `n`
rows, width `w`, `l` constraint polynomials in `2w` variables, and `preprocessedCols ≤ w` public
instance columns (`main.tex:79-91`). -/
@[ext]
structure AIRStructure (F : Type*) [CommSemiring F] (n w l : ℕ) where
  /-- The constraint polynomials `f_1, ..., f_l` in `2w` variables (current row and next row). -/
  polys : Fin l → MvPolynomial (Fin w ⊕ Fin w) F
  /-- Degree bound `d_i ≥ 1` for each constraint polynomial `f_i`. -/
  deg : Fin l → ℕ
  /-- Each degree bound is positive (`1 ≤ d_i`), required for separated-endpoint folding and zero
  initialization. -/
  deg_pos : ∀ i, 1 ≤ deg i
  /-- Each constraint polynomial has total degree at most `deg i`. -/
  totalDegree_le : ∀ i, (polys i).totalDegree ≤ deg i
  /-- Number `t ≤ w` of predefined public columns (the PAIR instance). -/
  preprocessedCols : ℕ
  /-- Witness width compatibility `t ≤ w`. -/
  preprocessedCols_le : preprocessedCols ≤ w

/-- Consecutive-row variable assignment `(T_{j,·}, T_{j+1,·})` with cyclic wraparound mod `n`
(`main.tex:86-88, 186-188`). -/
@[expose] def rowPair {F : Type*} {n w : ℕ} [NeZero n] (T : Fin n → Fin w → F) (j : Fin n) :
    Fin w ⊕ Fin w → F :=
  Sum.elim (T j) (T (j + 1))

/-- `rowPair` is `F`-linear in the trace matrix. -/
theorem rowPair_add_smul {F : Type*} [CommSemiring F] {n w : ℕ} [NeZero n]
    (T₁ T₂ : Fin n → Fin w → F) (r : F) (j : Fin n) (x : Fin w ⊕ Fin w) :
    rowPair (T₁ + r • T₂) j x = rowPair T₁ j x + r * rowPair T₂ j x := by
  cases x <;> simp [rowPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- A trace `T` is valid for an AIR structure `S` if every constraint `f_i` vanishes on every
cyclic pair of consecutive rows (`main.tex:86-88`). -/
@[expose] def AIRStructure.IsValid {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) (T : Fin n → Fin w → F) : Prop :=
  ∀ (i : Fin l) (j : Fin n), eval (rowPair T j) (S.polys i) = 0

/-- A relaxed AIR instance-witness pair `I = (u, T, E)` (`main.tex:190-198`). -/
@[ext]
structure RelaxedAIRPair (F : Type*) (n w l : ℕ) where
  /-- Homogenization scalar `u ∈ F`. -/
  u : F
  /-- Execution trace `T` (`n × w` array over `F`). -/
  trace : Fin n → Fin w → F
  /-- Slack vectors `E_1, ..., E_l ∈ F^n`. -/
  slack : Fin l → Fin n → F

/-- Satisfaction of a relaxed AIR instance-witness pair (`main.tex:190-195`):
`f_i^{homog}(T_j, T_{j+1}, u) = (E_i)_j` for all `i, j`. -/
@[expose] def AIRStructure.SatisfiesRelaxed {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) (I : RelaxedAIRPair F n w l) : Prop :=
  ∀ (i : Fin l) (j : Fin n),
    eval (Option.elim' I.u (rowPair I.trace j)) (homogenize (S.deg i) (S.polys i)) = I.slack i j

/-- Promote a plain AIR trace `T` to a relaxed AIR pair with `u = 1` and `E = 0`
(`main.tex:199, 270`). -/
@[expose] def promoteAIR {F : Type*} [CommSemiring F] {n w l : ℕ} (T : Fin n → Fin w → F) :
    RelaxedAIRPair F n w l where
  u := 1
  trace := T
  slack := 0

/-- The all-zero initial cumulative relaxed AIR pair (`main.tex:269`). -/
@[expose] def zeroRelaxedAIR {F : Type*} [CommSemiring F] {n w l : ℕ} : RelaxedAIRPair F n w l where
  u := 0
  trace := 0
  slack := 0

/-- Promotion preserves validity: `promoteAIR T` satisfies the relaxed AIR iff `T` is a valid AIR
trace (`main.tex:199`). -/
theorem AIRStructure.satisfiesRelaxed_promoteAIR_iff {F : Type*} [CommSemiring F] {n w l : ℕ}
    [NeZero n] (S : AIRStructure F n w l) (T : Fin n → Fin w → F) :
    S.SatisfiesRelaxed (promoteAIR T) ↔ S.IsValid T := by
  constructor
  · intro h i j
    have hij := h i j
    rw [promoteAIR, eval_homogenize_one (S.deg i) (S.polys i) (S.totalDegree_le i)] at hij
    exact hij
  · intro h i j
    rw [promoteAIR, eval_homogenize_one (S.deg i) (S.polys i) (S.totalDegree_le i)]
    exact h i j

/-- The all-zero cumulative instance satisfies the relaxed AIR (`main.tex:269`). -/
theorem AIRStructure.satisfiesRelaxed_zero {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) : S.SatisfiesRelaxed zeroRelaxedAIR := by
  intro i j
  have hzero : Option.elim' (0 : F) (rowPair (0 : Fin n → Fin w → F) j) = 0 := by
    funext x
    cases x with
    | none => rfl
    | some y => cases y <;> rfl
  rw [zeroRelaxedAIR, hzero]
  exact eval_homogenize_zero (S.deg_pos i) (S.polys i)

/-! ### Sections 3.2 & 3.3: Committed Relaxed AIR and Protocols 3.1–3.2 -/

/-- A committed relaxed AIR instance `(u, T̄, Ē)` (`main.tex:203-216`). -/
@[ext]
structure CommittedRelaxedAIR (F CT CE : Type*) (l : ℕ) where
  /-- Scalar `u ∈ F`. -/
  u : F
  /-- Commitment to the trace matrix `T`. -/
  comT : CT
  /-- Commitments to the slack vectors `E_1, ..., E_l`. -/
  comE : Fin l → CE

/-- Opening randomness `(ρ_T, ρ_E)` for a committed relaxed AIR instance. -/
@[ext]
structure AIRCommitmentOpening (RT RE : Type*) (l : ℕ) where
  /-- Opening randomness for `T`. -/
  openT : RT
  /-- Opening randomness for each slack vector `E_i`. -/
  openE : Fin l → RE

/-- The zero committed relaxed AIR instance (`main.tex:269`). -/
@[expose] def zeroCommittedRelaxedAIR {F CT CE : Type*} [Zero F] [Zero CT] [Zero CE] {l : ℕ} :
    CommittedRelaxedAIR F CT CE l where
  u := 0
  comT := 0
  comE := 0

/-- The zero commitment opening. -/
@[expose] def zeroAIRCommitmentOpening {RT RE : Type*} [Zero RT] [Zero RE] {l : ℕ} :
    AIRCommitmentOpening RT RE l where
  openT := 0
  openE := 0

/-- Validity of a relaxed AIR witness `(I, op)` for a committed instance `C`
(`main.tex:211-216`). -/
@[expose] def CommittedRelaxedAIR.IsValidWitness {F CT CE RT RE : Type*} [CommSemiring F]
    [AddCommMonoid CT] [Module F CT] [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid RT] [Module F RT] [AddCommMonoid RE] [Module F RE]
    {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l)
    (comT : AdditiveHomCommitment F (Fin n → Fin w → F) RT CT)
    (comE : AdditiveHomCommitment F (Fin n → F) RE CE)
    (C : CommittedRelaxedAIR F CT CE l) (I : RelaxedAIRPair F n w l)
    (op : AIRCommitmentOpening RT RE l) : Prop :=
  C.u = I.u ∧
  C.comT = comT.commit I.trace op.openT ∧
  (∀ i, C.comE i = comE.commit (I.slack i) (op.openE i)) ∧
  S.SatisfiesRelaxed I

/-- Cross term `B_{i, k} = Δ^k f_i^{homog}(T¹, u¹; T², u²)` in Protocol 3.1 step 2
(`main.tex:242-243`). -/
noncomputable def singleFoldCrossTerm {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) (I₁ I₂ : RelaxedAIRPair F n w l)
    (i : Fin l) (k : ℕ) (j : Fin n) : F :=
  eval (Sum.elim (Option.elim' I₁.u (rowPair I₁.trace j))
      (Option.elim' I₂.u (rowPair I₂.trace j)))
    (crossTerm k (homogenize (S.deg i) (S.polys i)))

/-- Prover's folded relaxed AIR pair in Protocol 3.1 step 4 (`\label{protocol:single-fold}`,
`main.tex:247`). -/
noncomputable def singleFoldProver {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) (I₁ I₂ : RelaxedAIRPair F n w l) (r : F) :
    RelaxedAIRPair F n w l where
  u := I₁.u + r * I₂.u
  trace := I₁.trace + r • I₂.trace
  slack i := I₁.slack i + r ^ S.deg i • I₂.slack i +
    ∑ k ∈ Finset.Icc 1 (S.deg i - 1), r ^ k • singleFoldCrossTerm S I₁ I₂ i k

/-- Verifier's folded committed relaxed AIR instance in Protocol 3.1 step 5
(`\label{protocol:single-fold}`, `main.tex:249`). -/
def singleFoldVerifier {F CT CE : Type*} [CommSemiring F]
    [AddCommMonoid CT] [Module F CT] [AddCommMonoid CE] [Module F CE] {l : ℕ}
    (deg : Fin l → ℕ) (C₁ C₂ : CommittedRelaxedAIR F CT CE l)
    (comB : Fin l → ℕ → CE) (r : F) : CommittedRelaxedAIR F CT CE l where
  u := C₁.u + r * C₂.u
  comT := C₁.comT + r • C₂.comT
  comE i := C₁.comE i + r ^ deg i • C₂.comE i +
    ∑ k ∈ Finset.Icc 1 (deg i - 1), r ^ k • comB i k

/-- Folded opening randomness corresponding to Protocol 3.1 steps 4–5. -/
def singleFoldOpening {F RT RE : Type*} [CommSemiring F]
    [AddCommMonoid RT] [Module F RT] [AddCommMonoid RE] [Module F RE] {l : ℕ}
    (deg : Fin l → ℕ) (op₁ op₂ : AIRCommitmentOpening RT RE l)
    (opB : Fin l → ℕ → RE) (r : F) : AIRCommitmentOpening RT RE l where
  openT := op₁.openT + r • op₂.openT
  openE i := op₁.openE i + r ^ deg i • op₂.openE i +
    ∑ k ∈ Finset.Icc 1 (deg i - 1), r ^ k • opB i k

/-- **Algebraic completeness of Protocol 3.1 (`\label{protocol:single-fold}`, `main.tex:228-252`)**:
folding two satisfying relaxed AIR pairs yields a satisfying relaxed AIR pair for every challenge
`r : F`. -/
theorem singleFold_satisfiesRelaxed {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) {I₁ I₂ : RelaxedAIRPair F n w l}
    (h₁ : S.SatisfiesRelaxed I₁) (h₂ : S.SatisfiesRelaxed I₂) (r : F) :
    S.SatisfiesRelaxed (singleFoldProver S I₁ I₂ r) := by
  intro i j
  have harg : Option.elim' (I₁.u + r * I₂.u) (rowPair (I₁.trace + r • I₂.trace) j) =
      fun x => Option.elim' I₁.u (rowPair I₁.trace j) x +
        r * Option.elim' I₂.u (rowPair I₂.trace j) x := by
    funext x
    cases x with
    | none => rfl
    | some y => exact rowPair_add_smul I₁.trace I₂.trace r j y
  change eval (Option.elim' (I₁.u + r * I₂.u) (rowPair (I₁.trace + r • I₂.trace) j))
      (homogenize (S.deg i) (S.polys i)) = _
  rw [harg, eval_add_smul_eq_crossTerm_sum (S.deg_pos i) (isHomogeneous_homogenize _ _),
    h₁ i j, h₂ i j]
  simp only [singleFoldProver, singleFoldCrossTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]

/-- **Committed completeness of Protocol 3.1 (`\label{protocol:single-fold}`, `main.tex:228-252`)**:
under `F`-linear commitments, the folded pair with folded opening is a valid witness to the
verifier's folded committed instance. -/
theorem singleFold_committed_complete {F CT CE RT RE : Type*} [CommSemiring F]
    [AddCommMonoid CT] [Module F CT] [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid RT] [Module F RT] [AddCommMonoid RE] [Module F RE]
    {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l)
    (comT : AdditiveHomCommitment F (Fin n → Fin w → F) RT CT)
    (comE : AdditiveHomCommitment F (Fin n → F) RE CE)
    {C₁ C₂ : CommittedRelaxedAIR F CT CE l}
    {I₁ I₂ : RelaxedAIRPair F n w l}
    {op₁ op₂ : AIRCommitmentOpening RT RE l}
    (h₁ : C₁.IsValidWitness S comT comE I₁ op₁)
    (h₂ : C₂.IsValidWitness S comT comE I₂ op₂)
    (comB : Fin l → ℕ → CE) (opB : Fin l → ℕ → RE)
    (hB : ∀ i, ∀ k ∈ Finset.Icc 1 (S.deg i - 1),
      comB i k = comE.commit (singleFoldCrossTerm S I₁ I₂ i k) (opB i k))
    (r : F) :
    (singleFoldVerifier S.deg C₁ C₂ comB r).IsValidWitness S comT comE
      (singleFoldProver S I₁ I₂ r) (singleFoldOpening S.deg op₁ op₂ opB r) := by
  rcases h₁ with ⟨hu₁, hT₁, hE₁, hsat₁⟩
  rcases h₂ with ⟨hu₂, hT₂, hE₂, hsat₂⟩
  refine ⟨?_, ?_, ?_, singleFold_satisfiesRelaxed S hsat₁ hsat₂ r⟩
  · simp [singleFoldVerifier, singleFoldProver, hu₁, hu₂]
  · simp [singleFoldVerifier, singleFoldProver, singleFoldOpening, comT.map_add, comT.map_smul,
      hT₁, hT₂]
  · intro i
    simp only [singleFoldVerifier, singleFoldProver, singleFoldOpening]
    rw [comE.map_add, comE.map_add, comE.map_smul, comE.map_sum, hE₁ i, hE₂ i]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [comE.map_smul, hB i k hk]

/-- Prover's cumulative state after `N` steps of Protocol 3.2 (`main.tex:258-283`). -/
noncomputable def fullFoldProver {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) :
    ∀ {N : ℕ}, (Fin N → Fin n → Fin w → F) → (Fin N → F) → RelaxedAIRPair F n w l
  | 0, _, _ => zeroRelaxedAIR
  | _ + 1, traces, rs =>
    singleFoldProver S
      (fullFoldProver S (fun i => traces i.castSucc) (fun i => rs i.castSucc))
      (promoteAIR (traces (Fin.last _)))
      (rs (Fin.last _))

/-- Verifier's cumulative committed instance after `N` steps of Protocol 3.2
(`main.tex:258-283`). -/
def fullFoldVerifier {F CT CE : Type*} [CommSemiring F]
    [AddCommMonoid CT] [Module F CT] [AddCommMonoid CE] [Module F CE] {l : ℕ}
    (deg : Fin l → ℕ) :
    ∀ {N : ℕ}, (Fin N → CommittedRelaxedAIR F CT CE l) →
      (Fin N → Fin l → ℕ → CE) → (Fin N → F) → CommittedRelaxedAIR F CT CE l
  | 0, _, _, _ => zeroCommittedRelaxedAIR
  | _ + 1, Cs, comBs, rs =>
    singleFoldVerifier deg
      (fullFoldVerifier deg (fun i => Cs i.castSucc) (fun i => comBs i.castSucc)
        (fun i => rs i.castSucc))
      (Cs (Fin.last _))
      (comBs (Fin.last _))
      (rs (Fin.last _))

/-- Cumulative opening randomness after `N` steps of Protocol 3.2. -/
def fullFoldOpening {F RT RE : Type*} [CommSemiring F]
    [AddCommMonoid RT] [Module F RT] [AddCommMonoid RE] [Module F RE] {l : ℕ}
    (deg : Fin l → ℕ) :
    ∀ {N : ℕ}, (Fin N → AIRCommitmentOpening RT RE l) →
      (Fin N → Fin l → ℕ → RE) → (Fin N → F) → AIRCommitmentOpening RT RE l
  | 0, _, _, _ => zeroAIRCommitmentOpening
  | _ + 1, ops, opBs, rs =>
    singleFoldOpening deg
      (fullFoldOpening deg (fun i => ops i.castSucc) (fun i => opBs i.castSucc)
        (fun i => rs i.castSucc))
      (ops (Fin.last _))
      (opBs (Fin.last _))
      (rs (Fin.last _))

/-- **Algebraic completeness of Protocol 3.2 (`main.tex:258-283`)**: folding `N` valid AIR traces
produces a satisfying relaxed AIR pair. -/
theorem fullFold_satisfiesRelaxed {F : Type*} [CommSemiring F] {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l) :
    ∀ {N : ℕ} (traces : Fin N → Fin n → Fin w → F) (rs : Fin N → F),
      (∀ i, S.IsValid (traces i)) →
      S.SatisfiesRelaxed (fullFoldProver S traces rs)
  | 0, _, _, _ => S.satisfiesRelaxed_zero
  | _ + 1, traces, rs, hvalid =>
    singleFold_satisfiesRelaxed S
      (fullFold_satisfiesRelaxed S (fun i => traces i.castSucc) (fun i => rs i.castSucc)
        (fun i => hvalid i.castSucc))
      ((S.satisfiesRelaxed_promoteAIR_iff _).mpr (hvalid (Fin.last _)))
      (rs (Fin.last _))

/-- **Committed completeness of Protocol 3.2 (`main.tex:258-283`)**: if each promoted trace and
each step's cross terms are honestly committed, the final cumulative pair is a valid witness to
the verifier's cumulative committed instance. -/
theorem fullFold_committed_complete {F CT CE RT RE : Type*} [CommSemiring F]
    [AddCommMonoid CT] [Module F CT] [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid RT] [Module F RT] [AddCommMonoid RE] [Module F RE]
    {n w l : ℕ} [NeZero n]
    (S : AIRStructure F n w l)
    (comT : AdditiveHomCommitment F (Fin n → Fin w → F) RT CT)
    (comE : AdditiveHomCommitment F (Fin n → F) RE CE) :
    ∀ {N : ℕ} (traces : Fin N → Fin n → Fin w → F)
      (Cs : Fin N → CommittedRelaxedAIR F CT CE l)
      (ops : Fin N → AIRCommitmentOpening RT RE l)
      (comBs : Fin N → Fin l → ℕ → CE)
      (opBs : Fin N → Fin l → ℕ → RE)
      (rs : Fin N → F),
      (∀ i, (Cs i).IsValidWitness S comT comE (promoteAIR (traces i)) (ops i)) →
      (∀ (i : Fin N) (m : Fin l), ∀ k ∈ Finset.Icc 1 (S.deg m - 1),
        comBs i m k = comE.commit
          (singleFoldCrossTerm S
            (fullFoldProver S (fun j : Fin i.val => traces ⟨j.val, lt_trans j.isLt i.isLt⟩)
              (fun j : Fin i.val => rs ⟨j.val, lt_trans j.isLt i.isLt⟩))
            (promoteAIR (traces i)) m k)
          (opBs i m k)) →
      (fullFoldVerifier S.deg Cs comBs rs).IsValidWitness S comT comE
        (fullFoldProver S traces rs) (fullFoldOpening S.deg ops opBs rs)
  | 0, _, _, _, _, _, _, _, _ => by
    refine ⟨rfl, ?_, ?_, S.satisfiesRelaxed_zero⟩
    · simp [fullFoldVerifier, fullFoldProver, fullFoldOpening,
        zeroCommittedRelaxedAIR, zeroRelaxedAIR, zeroAIRCommitmentOpening]
    · intro i
      simp [fullFoldVerifier, fullFoldProver, fullFoldOpening,
        zeroCommittedRelaxedAIR, zeroRelaxedAIR, zeroAIRCommitmentOpening]
  | m + 1, traces, Cs, ops, comBs, opBs, rs, hC, hB => by
    have ih := fullFold_committed_complete S comT comE
      (fun i => traces i.castSucc) (fun i => Cs i.castSucc) (fun i => ops i.castSucc)
      (fun i => comBs i.castSucc) (fun i => opBs i.castSucc) (fun i => rs i.castSucc)
      (fun i => hC i.castSucc)
      (fun i j k hk => hB i.castSucc j k hk)
    exact singleFold_committed_complete S comT comE ih (hC (Fin.last m))
      (comBs (Fin.last m)) (opBs (Fin.last m))
      (fun j k hk => hB (Fin.last m) j k hk)
      (rs (Fin.last m))

/-! ### Section 3.4: Custom Gates with Verifier Input (Protocol 3.3) -/

/-- A polynomial constraint system with verifier input (`main.tex:286-337`):
variables split into partial trace `ι₀` (committed before verifier input), completion trace `ι₁`
(computed after verifier input), and verifier input `ιR` (sent in the clear by the verifier),
subject to constraints indexed by `κ`. -/
@[ext]
structure CGVISystem (F : Type*) [CommSemiring F] (ι₀ ι₁ ιR κ : Type*) where
  /-- Constraint polynomials `f_j(T_0, T_1, R)` for `j : κ`. -/
  polys : κ → MvPolynomial (ι₀ ⊕ ι₁ ⊕ ιR) F
  /-- Degree bound `d_j ≥ 1` for each constraint polynomial `f_j`. -/
  deg : κ → ℕ
  /-- Positivity `1 ≤ d_j`. -/
  deg_pos : ∀ j, 1 ≤ deg j
  /-- Total degree bound `(f_j).totalDegree ≤ d_j`. -/
  totalDegree_le : ∀ j, (polys j).totalDegree ≤ deg j

/-- Combine partial trace `t₀`, completion trace `t₁`, and verifier input `R` into a single
variable assignment. -/
@[expose] def cgviAssign {F ι₀ ι₁ ιR : Type*} (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    ι₀ ⊕ ι₁ ⊕ ιR → F :=
  Sum.elim t₀ (Sum.elim t₁ R)

/-- Evaluation of `cgviAssign` on a partial-trace variable. -/
@[simp] theorem cgviAssign_inl {F ι₀ ι₁ ιR : Type*} (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F)
    (a : ι₀) : cgviAssign t₀ t₁ R (Sum.inl a) = t₀ a := rfl

/-- Evaluation of `cgviAssign` on a completion-trace variable. -/
@[simp] theorem cgviAssign_inr_inl {F ι₀ ι₁ ιR : Type*} (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F)
    (b : ι₁) : cgviAssign t₀ t₁ R (Sum.inr (Sum.inl b)) = t₁ b := rfl

/-- Evaluation of `cgviAssign` on a verifier-input variable. -/
@[simp] theorem cgviAssign_inr_inr {F ι₀ ι₁ ιR : Type*} (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F)
    (c : ιR) : cgviAssign t₀ t₁ R (Sum.inr (Sum.inr c)) = R c := rfl

/-- `cgviAssign` is `F`-linear in `(t₀, t₁, R)`. -/
theorem cgviAssign_add_smul {F ι₀ ι₁ ιR : Type*} [CommSemiring F]
    (t₀₁ t₀₂ : ι₀ → F) (t₁₁ t₁₂ : ι₁ → F) (R₁ R₂ : ιR → F) (r : F) (x : ι₀ ⊕ ι₁ ⊕ ιR) :
    cgviAssign (t₀₁ + r • t₀₂) (t₁₁ + r • t₁₂) (R₁ + r • R₂) x =
      cgviAssign t₀₁ t₁₁ R₁ x + r * cgviAssign t₀₂ t₁₂ R₂ x := by
  rcases x with a | b | c <;> simp [cgviAssign, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- A relaxed instance-witness pair `(u, T_0, T_1, R, E)` for a CGVI system
(`main.tex:306, 315`). -/
@[ext]
structure CGVIRelaxedPair (F ι₀ ι₁ ιR κ : Type*) where
  /-- Homogenization scalar `u ∈ F`. -/
  u : F
  /-- Partial trace `T_0`. -/
  t₀ : ι₀ → F
  /-- Completion trace `T_1`. -/
  t₁ : ι₁ → F
  /-- Verifier input `R` (folded linearly in the clear). -/
  verifIn : ιR → F
  /-- Slack vector `E`. -/
  slack : κ → F

/-- A committed relaxed CGVI instance `(u, T̄_0, T̄_1, R, Ē)` (`main.tex:307, 324`). -/
@[ext]
structure CGVICommittedInstance (F C₀ C₁ CE ιR : Type*) where
  /-- Homogenization scalar `u ∈ F`. -/
  u : F
  /-- Commitment to partial trace `T_0`. -/
  comT₀ : C₀
  /-- Commitment to completion trace `T_1`. -/
  comT₁ : C₁
  /-- Public verifier input `R` (uncommitted, `main.tex:335`). -/
  verifIn : ιR → F
  /-- Commitment to slack vector `E`. -/
  comE : CE

/-- Commitment openings `(ρ_0, ρ_1, ρ_E)` for a committed relaxed CGVI instance. -/
@[ext]
structure CGVIOpening (R₀ R₁ RE : Type*) where
  /-- Opening for `T_0`. -/
  openT₀ : R₀
  /-- Opening for `T_1`. -/
  openT₁ : R₁
  /-- Opening for `E`. -/
  openE : RE

namespace CGVISystem

variable {F ι₀ ι₁ ιR κ : Type*} [CommSemiring F]

/-- Unrelaxed constraint satisfaction: `f_j(T_0, T_1, R) = 0` for all `j : κ`. -/
@[expose] def IsValid (S : CGVISystem F ι₀ ι₁ ιR κ)
    (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) : Prop :=
  ∀ j, eval (cgviAssign t₀ t₁ R) (S.polys j) = 0

/-- Relaxed constraint satisfaction: `f_j^{homog}(u, T_0, T_1, R) = E_j` for all `j : κ`. -/
@[expose] def SatisfiesRelaxed (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I : CGVIRelaxedPair F ι₀ ι₁ ιR κ) : Prop :=
  ∀ j, eval (Option.elim' I.u (cgviAssign I.t₀ I.t₁ I.verifIn))
    (homogenize (S.deg j) (S.polys j)) = I.slack j

/-- Promote a plain CGVI trace `(t₀, t₁, R)` to a relaxed CGVI pair (`u = 1`, `E = 0`,
`main.tex:315`). -/
@[expose] def promote (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    CGVIRelaxedPair F ι₀ ι₁ ιR κ where
  u := 1
  t₀ := t₀
  t₁ := t₁
  verifIn := R
  slack := 0

/-- Scalar projection of `CGVISystem.promote`. -/
@[simp] theorem promote_u (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    (promote (κ := κ) t₀ t₁ R).u = 1 := rfl
/-- Partial-trace projection of `CGVISystem.promote`. -/
@[simp] theorem promote_t₀ (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    (promote (κ := κ) t₀ t₁ R).t₀ = t₀ := rfl
/-- Completion-trace projection of `CGVISystem.promote`. -/
@[simp] theorem promote_t₁ (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    (promote (κ := κ) t₀ t₁ R).t₁ = t₁ := rfl
/-- Verifier-input projection of `CGVISystem.promote`. -/
@[simp] theorem promote_verifIn (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    (promote (κ := κ) t₀ t₁ R).verifIn = R := rfl
/-- Slack projection of `CGVISystem.promote`. -/
@[simp] theorem promote_slack (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    (promote (κ := κ) t₀ t₁ R).slack = 0 := rfl

/-- All-zero initial cumulative relaxed CGVI pair (`main.tex:310`). -/
@[expose] def zeroPair : CGVIRelaxedPair F ι₀ ι₁ ιR κ where
  u := 0
  t₀ := 0
  t₁ := 0
  verifIn := 0
  slack := 0

/-- Scalar projection of `CGVISystem.zeroPair`. -/
@[simp] theorem zeroPair_u : (zeroPair (F := F) (ι₀ := ι₀) (ι₁ := ι₁) (ιR := ιR) (κ := κ)).u = 0 :=
  rfl
/-- Partial-trace projection of `CGVISystem.zeroPair`. -/
@[simp] theorem zeroPair_t₀ :
    (zeroPair (F := F) (ι₀ := ι₀) (ι₁ := ι₁) (ιR := ιR) (κ := κ)).t₀ = 0 := rfl
/-- Completion-trace projection of `CGVISystem.zeroPair`. -/
@[simp] theorem zeroPair_t₁ :
    (zeroPair (F := F) (ι₀ := ι₀) (ι₁ := ι₁) (ιR := ιR) (κ := κ)).t₁ = 0 := rfl
/-- Verifier-input projection of `CGVISystem.zeroPair`. -/
@[simp] theorem zeroPair_verifIn :
    (zeroPair (F := F) (ι₀ := ι₀) (ι₁ := ι₁) (ιR := ιR) (κ := κ)).verifIn = 0 := rfl
/-- Slack projection of `CGVISystem.zeroPair`. -/
@[simp] theorem zeroPair_slack :
    (zeroPair (F := F) (ι₀ := ι₀) (ι₁ := ι₁) (ιR := ιR) (κ := κ)).slack = 0 := rfl

/-- All-zero initial cumulative committed CGVI instance (`main.tex:310`). -/
@[expose] def zeroCommitted {C₀ C₁ CE : Type*} [Zero C₀] [Zero C₁] [Zero CE] :
    CGVICommittedInstance F C₀ C₁ CE ιR where
  u := 0
  comT₀ := 0
  comT₁ := 0
  verifIn := 0
  comE := 0

/-- Promotion preserves validity. -/
theorem satisfiesRelaxed_promote_iff (S : CGVISystem F ι₀ ι₁ ιR κ)
    (t₀ : ι₀ → F) (t₁ : ι₁ → F) (R : ιR → F) :
    S.SatisfiesRelaxed (promote t₀ t₁ R) ↔ S.IsValid t₀ t₁ R := by
  constructor
  · intro h j
    have hj := h j
    rw [promote, eval_homogenize_one (S.deg j) (S.polys j) (S.totalDegree_le j)] at hj
    exact hj
  · intro h j
    rw [promote, eval_homogenize_one (S.deg j) (S.polys j) (S.totalDegree_le j)]
    exact h j

/-- The zero CGVI pair satisfies the relaxed constraints. -/
theorem satisfiesRelaxed_zero (S : CGVISystem F ι₀ ι₁ ιR κ) :
    S.SatisfiesRelaxed zeroPair := by
  intro j
  have hzero : Option.elim' (0 : F) (cgviAssign (0 : ι₀ → F) (0 : ι₁ → F) (0 : ιR → F)) = 0 := by
    funext x
    rcases x with _ | a | b | c <;> rfl
  rw [zeroPair, hzero]
  exact eval_homogenize_zero (S.deg_pos j) (S.polys j)

/-- Cross-term evaluation `B_{j, k} = Δ^k f_j^{homog}(I₁; I₂)` for CGVI folding. -/
noncomputable def crossTermEval (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (j : κ) (k : ℕ) : F :=
  eval (Sum.elim (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn))
      (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn)))
    (crossTerm k (homogenize (S.deg j) (S.polys j)))

/-- Formula for `crossTermEval` in terms of `crossTerm` and `homogenize`. -/
theorem crossTermEval_eq (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (j : κ) (k : ℕ) :
    S.crossTermEval I₁ I₂ j k =
      eval (Sum.elim (Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn))
          (Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn)))
        (crossTerm k (homogenize (S.deg j) (S.polys j))) := by
  rfl

/-- Single-fold prover step for CGVI (`\label{protocol:full-cgvi}`, `main.tex:316-322`). -/
noncomputable def singleFoldProver (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) : CGVIRelaxedPair F ι₀ ι₁ ιR κ where
  u := I₁.u + r * I₂.u
  t₀ := I₁.t₀ + r • I₂.t₀
  t₁ := I₁.t₁ + r • I₂.t₁
  verifIn := I₁.verifIn + r • I₂.verifIn
  slack j := I₁.slack j + r ^ S.deg j * I₂.slack j +
    ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k * S.crossTermEval I₁ I₂ j k

/-- Scalar projection of `CGVISystem.singleFoldProver`. -/
@[simp] theorem singleFoldProver_u (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) :
    (S.singleFoldProver I₁ I₂ r).u = I₁.u + r * I₂.u := by rfl

/-- Partial-trace projection of `CGVISystem.singleFoldProver`. -/
@[simp] theorem singleFoldProver_t₀ (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) :
    (S.singleFoldProver I₁ I₂ r).t₀ = I₁.t₀ + r • I₂.t₀ := by rfl

/-- Completion-trace projection of `CGVISystem.singleFoldProver`. -/
@[simp] theorem singleFoldProver_t₁ (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) :
    (S.singleFoldProver I₁ I₂ r).t₁ = I₁.t₁ + r • I₂.t₁ := by rfl

/-- Verifier-input projection of `CGVISystem.singleFoldProver`. -/
@[simp] theorem singleFoldProver_verifIn (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) :
    (S.singleFoldProver I₁ I₂ r).verifIn = I₁.verifIn + r • I₂.verifIn := by rfl

/-- Slack projection of `CGVISystem.singleFoldProver`. -/
@[simp] theorem singleFoldProver_slack (S : CGVISystem F ι₀ ι₁ ιR κ)
    (I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ) (r : F) (j : κ) :
    (S.singleFoldProver I₁ I₂ r).slack j =
      I₁.slack j + r ^ S.deg j * I₂.slack j +
        ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k * S.crossTermEval I₁ I₂ j k := by rfl

/-- **Single-fold algebraic completeness for CGVI**:
folding two satisfying relaxed CGVI pairs produces a satisfying relaxed CGVI pair for every
challenge `r : F`. -/
theorem singleFold_satisfiesRelaxed (S : CGVISystem F ι₀ ι₁ ιR κ)
    {I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ}
    (h₁ : S.SatisfiesRelaxed I₁) (h₂ : S.SatisfiesRelaxed I₂) (r : F) :
    S.SatisfiesRelaxed (S.singleFoldProver I₁ I₂ r) := by
  intro j
  have harg : Option.elim' (I₁.u + r * I₂.u)
      (cgviAssign (I₁.t₀ + r • I₂.t₀) (I₁.t₁ + r • I₂.t₁) (I₁.verifIn + r • I₂.verifIn)) =
      fun x => Option.elim' I₁.u (cgviAssign I₁.t₀ I₁.t₁ I₁.verifIn) x +
        r * Option.elim' I₂.u (cgviAssign I₂.t₀ I₂.t₁ I₂.verifIn) x := by
    funext x
    cases x with
    | none => rfl
    | some y => exact cgviAssign_add_smul I₁.t₀ I₂.t₀ I₁.t₁ I₂.t₁ I₁.verifIn I₂.verifIn r y
  change eval (Option.elim' (I₁.u + r * I₂.u)
      (cgviAssign (I₁.t₀ + r • I₂.t₀) (I₁.t₁ + r • I₂.t₁) (I₁.verifIn + r • I₂.verifIn)))
      (homogenize (S.deg j) (S.polys j)) = _
  rw [harg, eval_add_smul_eq_crossTerm_sum (S.deg_pos j) (isHomogeneous_homogenize _ _),
    h₁ j, h₂ j]
  rfl

/-- Per-constraint committed relaxed CGVI instance (with separate commitment per constraint `j : κ`,
matching `E_j` in `main.tex:249, 326`). -/
@[ext]
structure CommittedState (F C₀ C₁ CE ιR κ : Type*) where
  /-- Homogenization scalar `u ∈ F`. -/
  u : F
  /-- Commitment to `T_0`. -/
  comT₀ : C₀
  /-- Commitment to `T_1`. -/
  comT₁ : C₁
  /-- Public verifier input `R`. -/
  verifIn : ιR → F
  /-- Commitment to each slack coordinate `E_j`. -/
  comE : κ → CE

/-- Opening randomness for `CommittedState`. -/
@[ext]
structure StateOpening (R₀ R₁ RE κ : Type*) where
  /-- Opening for `T_0`. -/
  openT₀ : R₀
  /-- Opening for `T_1`. -/
  openT₁ : R₁
  /-- Opening for each slack coordinate `E_j`. -/
  openE : κ → RE

/-- Validity of a relaxed CGVI witness `(I, op)` for `CommittedState`. -/
@[expose] def IsValidCommittedWitness {C₀ C₁ CE R₀ R₁ RE : Type*}
    [AddCommMonoid C₀] [Module F C₀] [AddCommMonoid C₁] [Module F C₁]
    [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid R₀] [Module F R₀] [AddCommMonoid R₁] [Module F R₁]
    [AddCommMonoid RE] [Module F RE]
    (S : CGVISystem F ι₀ ι₁ ιR κ)
    (com₀ : AdditiveHomCommitment F (ι₀ → F) R₀ C₀)
    (com₁ : AdditiveHomCommitment F (ι₁ → F) R₁ C₁)
    (comE : AdditiveHomCommitment F F RE CE)
    (C : CommittedState F C₀ C₁ CE ιR κ)
    (I : CGVIRelaxedPair F ι₀ ι₁ ιR κ)
    (op : StateOpening R₀ R₁ RE κ) : Prop :=
  C.u = I.u ∧
  C.verifIn = I.verifIn ∧
  C.comT₀ = com₀.commit I.t₀ op.openT₀ ∧
  C.comT₁ = com₁.commit I.t₁ op.openT₁ ∧
  (∀ j, C.comE j = comE.commit (I.slack j) (op.openE j)) ∧
  S.SatisfiesRelaxed I

/-- Single-fold verifier step for CGVI (`\label{protocol:full-cgvi}`, `main.tex:323-326`). -/
def singleFoldVerifier {C₀ C₁ CE : Type*}
    [AddCommMonoid C₀] [Module F C₀] [AddCommMonoid C₁] [Module F C₁]
    [AddCommMonoid CE] [Module F CE]
    (S : CGVISystem F ι₀ ι₁ ιR κ)
    (st₁ st₂ : CommittedState F C₀ C₁ CE ιR κ)
    (comB : κ → ℕ → CE) (r : F) : CommittedState F C₀ C₁ CE ιR κ where
  u := st₁.u + r * st₂.u
  comT₀ := st₁.comT₀ + r • st₂.comT₀
  comT₁ := st₁.comT₁ + r • st₂.comT₁
  verifIn := st₁.verifIn + r • st₂.verifIn
  comE j := st₁.comE j + r ^ S.deg j • st₂.comE j +
    ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k • comB j k

/-- Single-fold opening combiner for CGVI. -/
def singleFoldOpening {R₀ R₁ RE : Type*}
    [AddCommMonoid R₀] [Module F R₀] [AddCommMonoid R₁] [Module F R₁]
    [AddCommMonoid RE] [Module F RE]
    (S : CGVISystem F ι₀ ι₁ ιR κ)
    (op₁ op₂ : StateOpening R₀ R₁ RE κ)
    (opB : κ → ℕ → RE) (r : F) : StateOpening R₀ R₁ RE κ where
  openT₀ := op₁.openT₀ + r • op₂.openT₀
  openT₁ := op₁.openT₁ + r • op₂.openT₁
  openE j := op₁.openE j + r ^ S.deg j • op₂.openE j +
    ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k • opB j k

/-- **Committed completeness of one CGVI fold**. -/
theorem singleFold_committed_complete {C₀ C₁ CE R₀ R₁ RE : Type*}
    [AddCommMonoid C₀] [Module F C₀] [AddCommMonoid C₁] [Module F C₁]
    [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid R₀] [Module F R₀] [AddCommMonoid R₁] [Module F R₁]
    [AddCommMonoid RE] [Module F RE]
    (S : CGVISystem F ι₀ ι₁ ιR κ)
    (com₀ : AdditiveHomCommitment F (ι₀ → F) R₀ C₀)
    (com₁ : AdditiveHomCommitment F (ι₁ → F) R₁ C₁)
    (comE : AdditiveHomCommitment F F RE CE)
    {st₁ st₂ : CommittedState F C₀ C₁ CE ιR κ}
    {I₁ I₂ : CGVIRelaxedPair F ι₀ ι₁ ιR κ}
    {op₁ op₂ : StateOpening R₀ R₁ RE κ}
    (h₁ : S.IsValidCommittedWitness com₀ com₁ comE st₁ I₁ op₁)
    (h₂ : S.IsValidCommittedWitness com₀ com₁ comE st₂ I₂ op₂)
    (comB : κ → ℕ → CE) (opB : κ → ℕ → RE)
    (hB : ∀ j, ∀ k ∈ Finset.Icc 1 (S.deg j - 1),
      comB j k = comE.commit (S.crossTermEval I₁ I₂ j k) (opB j k))
    (r : F) :
    S.IsValidCommittedWitness com₀ com₁ comE
      (S.singleFoldVerifier st₁ st₂ comB r)
      (S.singleFoldProver I₁ I₂ r)
      (S.singleFoldOpening op₁ op₂ opB r) := by
  rcases h₁ with ⟨hu₁, hR₁, hT₀₁, hT₁₁, hE₁, hsat₁⟩
  rcases h₂ with ⟨hu₂, hR₂, hT₀₂, hT₁₂, hE₂, hsat₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, S.singleFold_satisfiesRelaxed hsat₁ hsat₂ r⟩
  · simp [singleFoldVerifier, singleFoldProver, hu₁, hu₂]
  · simp [singleFoldVerifier, singleFoldProver, hR₁, hR₂]
  · simp [singleFoldVerifier, singleFoldProver, singleFoldOpening, com₀.map_add, com₀.map_smul,
      hT₀₁, hT₀₂]
  · simp [singleFoldVerifier, singleFoldProver, singleFoldOpening, com₁.map_add, com₁.map_smul,
      hT₁₁, hT₁₂]
  · intro j
    simp only [singleFoldVerifier, singleFoldProver, singleFoldOpening]
    rw [comE.map_add, comE.map_add, ← smul_eq_mul, comE.map_smul, hE₁ j, hE₂ j]
    congr 1
    have hsum : (∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k * S.crossTermEval I₁ I₂ j k) =
        ∑ k ∈ Finset.Icc 1 (S.deg j - 1), r ^ k • S.crossTermEval I₁ I₂ j k := by
      refine Finset.sum_congr rfl fun k _ => (smul_eq_mul _ _).symm
    rw [hsum, comE.map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [comE.map_smul, hB j k hk]

/-- Prover's cumulative state after `N` steps of Protocol 3.3 (`\label{protocol:full-cgvi}`,
`main.tex:298-330`). -/
noncomputable def fullFoldProver (S : CGVISystem F ι₀ ι₁ ιR κ) :
    ∀ {N : ℕ}, (Fin N → ι₀ → F) → (Fin N → ι₁ → F) → (Fin N → ιR → F) → (Fin N → F) →
      CGVIRelaxedPair F ι₀ ι₁ ιR κ
  | 0, _, _, _, _ => zeroPair
  | _ + 1, t₀s, t₁s, Rs, rs =>
    S.singleFoldProver
      (S.fullFoldProver (fun i => t₀s i.castSucc) (fun i => t₁s i.castSucc)
        (fun i => Rs i.castSucc) (fun i => rs i.castSucc))
      (promote (t₀s (Fin.last _)) (t₁s (Fin.last _)) (Rs (Fin.last _)))
      (rs (Fin.last _))

/-- Verifier's cumulative committed state after `N` steps of Protocol 3.3
(`\label{protocol:full-cgvi}`, `main.tex:298-330`). -/
def fullFoldVerifier {C₀ C₁ CE : Type*}
    [AddCommMonoid C₀] [Module F C₀] [AddCommMonoid C₁] [Module F C₁]
    [AddCommMonoid CE] [Module F CE]
    (S : CGVISystem F ι₀ ι₁ ιR κ) :
    ∀ {N : ℕ}, (Fin N → CommittedState F C₀ C₁ CE ιR κ) →
      (Fin N → κ → ℕ → CE) → (Fin N → F) → CommittedState F C₀ C₁ CE ιR κ
  | 0, _, _, _ => ⟨0, 0, 0, 0, 0⟩
  | _ + 1, Cs, comBs, rs =>
    S.singleFoldVerifier
      (S.fullFoldVerifier (fun i => Cs i.castSucc) (fun i => comBs i.castSucc)
        (fun i => rs i.castSucc))
      (Cs (Fin.last _))
      (comBs (Fin.last _))
      (rs (Fin.last _))

/-- Cumulative opening randomness after `N` steps of Protocol 3.3. -/
def fullFoldOpening {R₀ R₁ RE : Type*}
    [AddCommMonoid R₀] [Module F R₀] [AddCommMonoid R₁] [Module F R₁]
    [AddCommMonoid RE] [Module F RE]
    (S : CGVISystem F ι₀ ι₁ ιR κ) :
    ∀ {N : ℕ}, (Fin N → StateOpening R₀ R₁ RE κ) →
      (Fin N → κ → ℕ → RE) → (Fin N → F) → StateOpening R₀ R₁ RE κ
  | 0, _, _, _ => ⟨0, 0, 0⟩
  | _ + 1, ops, opBs, rs =>
    S.singleFoldOpening
      (S.fullFoldOpening (fun i => ops i.castSucc) (fun i => opBs i.castSucc)
        (fun i => rs i.castSucc))
      (ops (Fin.last _))
      (opBs (Fin.last _))
      (rs (Fin.last _))

/-- **Algebraic completeness of Protocol 3.3 (`\label{protocol:full-cgvi}`, `main.tex:298-330`)**:
folding `N` valid CGVI executions produces a satisfying relaxed CGVI pair. -/
theorem fullFold_satisfiesRelaxed (S : CGVISystem F ι₀ ι₁ ιR κ) :
    ∀ {N : ℕ} (t₀s : Fin N → ι₀ → F) (t₁s : Fin N → ι₁ → F)
      (Rs : Fin N → ιR → F) (rs : Fin N → F),
      (∀ i, S.IsValid (t₀s i) (t₁s i) (Rs i)) →
      S.SatisfiesRelaxed (S.fullFoldProver t₀s t₁s Rs rs)
  | 0, _, _, _, _, _ => S.satisfiesRelaxed_zero
  | _ + 1, t₀s, t₁s, Rs, rs, hvalid =>
    S.singleFold_satisfiesRelaxed
      (S.fullFold_satisfiesRelaxed (fun i => t₀s i.castSucc) (fun i => t₁s i.castSucc)
        (fun i => Rs i.castSucc) (fun i => rs i.castSucc) (fun i => hvalid i.castSucc))
      ((S.satisfiesRelaxed_promote_iff _ _ _).mpr (hvalid (Fin.last _)))
      (rs (Fin.last _))

/-- **Committed completeness of Protocol 3.3 (`\label{protocol:full-cgvi}`,
`main.tex:298-330`)**. -/
theorem fullFold_committed_complete {C₀ C₁ CE R₀ R₁ RE : Type*}
    [AddCommMonoid C₀] [Module F C₀] [AddCommMonoid C₁] [Module F C₁]
    [AddCommMonoid CE] [Module F CE]
    [AddCommMonoid R₀] [Module F R₀] [AddCommMonoid R₁] [Module F R₁]
    [AddCommMonoid RE] [Module F RE]
    (S : CGVISystem F ι₀ ι₁ ιR κ)
    (com₀ : AdditiveHomCommitment F (ι₀ → F) R₀ C₀)
    (com₁ : AdditiveHomCommitment F (ι₁ → F) R₁ C₁)
    (comE : AdditiveHomCommitment F F RE CE) :
    ∀ {N : ℕ} (t₀s : Fin N → ι₀ → F) (t₁s : Fin N → ι₁ → F) (Rs : Fin N → ιR → F)
      (Cs : Fin N → CommittedState F C₀ C₁ CE ιR κ)
      (ops : Fin N → StateOpening R₀ R₁ RE κ)
      (comBs : Fin N → κ → ℕ → CE) (opBs : Fin N → κ → ℕ → RE) (rs : Fin N → F),
      (∀ i, S.IsValidCommittedWitness com₀ com₁ comE (Cs i)
        (promote (t₀s i) (t₁s i) (Rs i)) (ops i)) →
      (∀ (i : Fin N) (j : κ), ∀ k ∈ Finset.Icc 1 (S.deg j - 1),
        comBs i j k = comE.commit
          (S.crossTermEval
            (S.fullFoldProver
              (fun a : Fin i.val => t₀s ⟨a.val, lt_trans a.isLt i.isLt⟩)
              (fun a : Fin i.val => t₁s ⟨a.val, lt_trans a.isLt i.isLt⟩)
              (fun a : Fin i.val => Rs ⟨a.val, lt_trans a.isLt i.isLt⟩)
              (fun a : Fin i.val => rs ⟨a.val, lt_trans a.isLt i.isLt⟩))
            (promote (t₀s i) (t₁s i) (Rs i)) j k)
          (opBs i j k)) →
      S.IsValidCommittedWitness com₀ com₁ comE
        (S.fullFoldVerifier Cs comBs rs)
        (S.fullFoldProver t₀s t₁s Rs rs)
        (S.fullFoldOpening ops opBs rs)
  | 0, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨rfl, rfl, ?_, ?_, ?_, S.satisfiesRelaxed_zero⟩
    · simp [fullFoldVerifier, fullFoldProver, fullFoldOpening, zeroPair]
    · simp [fullFoldVerifier, fullFoldProver, fullFoldOpening, zeroPair]
    · intro j
      simp [fullFoldVerifier, fullFoldProver, fullFoldOpening, zeroPair]
  | m + 1, t₀s, t₁s, Rs, Cs, ops, comBs, opBs, rs, hC, hB => by
    have ih := S.fullFold_committed_complete com₀ com₁ comE
      (fun i => t₀s i.castSucc) (fun i => t₁s i.castSucc) (fun i => Rs i.castSucc)
      (fun i => Cs i.castSucc) (fun i => ops i.castSucc)
      (fun i => comBs i.castSucc) (fun i => opBs i.castSucc) (fun i => rs i.castSucc)
      (fun i => hC i.castSucc)
      (fun i j k hk => hB i.castSucc j k hk)
    exact S.singleFold_committed_complete com₀ com₁ comE ih (hC (Fin.last m))
      (comBs (Fin.last m)) (opBs (Fin.last m))
      (fun j k hk => hB (Fin.last m) j k hk)
      (rs (Fin.last m))

end CGVISystem

/-! ### Section 5.1: Nova R1CS as a Degree-2 Special Case -/

/-- An R1CS constraint system `(A, B, C)` with `m` constraints in `n` variables
(`main.tex:533-537`): `(A z) ∘ (B z) - (C z) = 0`. -/
@[ext]
structure R1CSSystem (F : Type*) (m n : ℕ) where
  /-- Left linear combination matrix `A`. -/
  A : Matrix (Fin m) (Fin n) F
  /-- Right linear combination matrix `B`. -/
  B : Matrix (Fin m) (Fin n) F
  /-- Output linear combination matrix `C`. -/
  C : Matrix (Fin m) (Fin n) F

namespace R1CSSystem

variable {F : Type*} [CommRing F] {m n : ℕ}

/-- Relaxed R1CS satisfaction `(A z)_i * (B z)_i - u * (C z)_i = E_i` (`main.tex:535`). -/
@[expose] def SatisfiesRelaxed (R : R1CSSystem F m n) (u : F) (z : Fin n → F) (E : Fin m → F) :
    Prop :=
  ∀ i, Matrix.mulVec R.A z i * Matrix.mulVec R.B z i - u * Matrix.mulVec R.C z i = E i

/-- Nova's single R1CS cross term `T_i = (A z₁)_i (B z₂)_i + (A z₂)_i (B z₁)_i - u₁ (C z₂)_i -
u₂ (C z₁)_i` (`main.tex:535`). -/
def crossTerm (R : R1CSSystem F m n) (u₁ u₂ : F) (z₁ z₂ : Fin n → F) (i : Fin m) : F :=
  Matrix.mulVec R.A z₁ i * Matrix.mulVec R.B z₂ i +
  Matrix.mulVec R.A z₂ i * Matrix.mulVec R.B z₁ i -
  u₁ * Matrix.mulVec R.C z₂ i -
  u₂ * Matrix.mulVec R.C z₁ i

/-- **Section 5.1 (`main.tex:533-537`)**: Nova's degree-`2` R1CS folding scheme is recovered as a
special case of relaxed polynomial folding with a single cross term. -/
theorem singleFold_complete (R : R1CSSystem F m n) {u₁ u₂ : F} {z₁ z₂ : Fin n → F}
    {E₁ E₂ : Fin m → F}
    (h₁ : R.SatisfiesRelaxed u₁ z₁ E₁) (h₂ : R.SatisfiesRelaxed u₂ z₂ E₂) (r : F) :
    R.SatisfiesRelaxed (u₁ + r * u₂) (z₁ + r • z₂)
      (fun i => E₁ i + r ^ 2 * E₂ i + r * R.crossTerm u₁ u₂ z₁ z₂ i) := by
  intro i
  have hA : Matrix.mulVec R.A (z₁ + r • z₂) i =
      Matrix.mulVec R.A z₁ i + r * Matrix.mulVec R.A z₂ i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hB : Matrix.mulVec R.B (z₁ + r • z₂) i =
      Matrix.mulVec R.B z₁ i + r * Matrix.mulVec R.B z₂ i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hC : Matrix.mulVec R.C (z₁ + r • z₂) i =
      Matrix.mulVec R.C z₁ i + r * Matrix.mulVec R.C z₂ i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [hA, hB, hC, ← h₁ i, ← h₂ i, crossTerm]
  ring

end R1CSSystem

end Papers.arxiv_2401_11364
