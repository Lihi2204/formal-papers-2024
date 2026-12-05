module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker

/-!
# Core Definitions for Tolerant Quantum Junta Testing (`arXiv:2411.02244`)

This module defines the mathematical objects and quantum query model used throughout the
formalization of Zhaoyang Chen, Lvzhou Li, and Jingquan Luo, *Tolerant Quantum Junta Testing*
(`arXiv:2411.02244`).

## Main definitions

* **Tolerant property testing** (`main.tex` Section 1): `IsEpsClose`, `IsEpsFar`,
  `IsTolerantTester`.
* **Intersecting families and `p`-biased measure** (`main.tex` Section 2.1): `IsTIntersecting`,
  `pBiasedWeight`, `pBiasedMeasure`, `pBiasedPMF`.
* **Hilbert-Schmidt inner product, Frobenius norm, and phase-invariant distance** (`main.tex`
  Definition `definition:distance metric`): `hsInner`, `frobeniusNorm`, `operatorDist`.
* **Quantum `k`-juntas** (`main.tex` Definition `definition:quantum k-junta`): `qubitSplitEquiv`,
  `tensorWithIdCompl`, `IsQuantumJuntaOn`, `IsQuantumKJunta`, `IsCloseToQuantumKJunta`,
  `IsFarFromQuantumKJunta`.
* **Pauli spectrum and influence of qubits** (`main.tex` Section 2.4, Definition
  `definition:influence of qubits`): `pauliY`, `pauliMatrix`, `pauliString`, `pauliCoeff`,
  `pauliSupport`, `influence`.
* **Choi-Jamiolkowski state** (`main.tex` Section 2.5): `choiState`.
* **Partition quantum `k`-part juntas** (`main.tex` Definition
  `definition:partition quantum juntas`): `partUnion`, `IsQuantumKPartJunta`,
  `IsCloseToKPartJunta`, `IsFarFromKPartJunta`.
* **Random `ρ`-biased subsets and `ρ`-subset influence** (`main.tex` Section 4.1):
  `rhoSubsetPMF`, `rhoSubsetInfluence`.
* **Legal collections of covers** (`main.tex` Appendix A): `IsCover`,
  `IsLegalCollectionOfCovers`.
* **Non-adaptive quantum unitary-oracle tester model** (`main.tex` Problem
  `problem:toleran testing`, Theorem `theorem:main result`): `NonAdaptiveUnitaryTester`,
  `NonAdaptiveUnitaryTester.run`, `IsTolerantQuantumJuntaTester`.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Matrix Cslib.Quantum Cslib.Probability.PMF
open scoped Kronecker ENNReal

/-! ### 1. General Tolerant Property Testing -/

/-- An object `x` is `ε`-close to a property `P` under distance `d` if there exists `y ∈ P`
with `d x y ≤ ε` (`main.tex` Section 1). -/
def IsEpsClose {X : Type*} (d : X → X → ℝ) (P : Set X) (ε : ℝ) (x : X) : Prop :=
  ∃ y ∈ P, d x y ≤ ε

/-- Characterization of `IsEpsClose`. -/
theorem isEpsClose_iff {X : Type*} {d : X → X → ℝ} {P : Set X} {ε : ℝ} {x : X} :
    IsEpsClose d P ε x ↔ ∃ y ∈ P, d x y ≤ ε := by rfl

/-- An object `x` is `ε`-far from a property `P` under distance `d` if `d x y > ε` for every
`y ∈ P` (`main.tex` Section 1). -/
def IsEpsFar {X : Type*} (d : X → X → ℝ) (P : Set X) (ε : ℝ) (x : X) : Prop :=
  ∀ y ∈ P, ε < d x y

/-- Characterization of `IsEpsFar`. -/
theorem isEpsFar_iff {X : Type*} {d : X → X → ℝ} {P : Set X} {ε : ℝ} {x : X} :
    IsEpsFar d P ε x ↔ ∀ y ∈ P, ε < d x y := by rfl

/-- An `(ε₁, ε₂)` tolerant property tester accepts `ε₁`-close inputs with probability at least
`2/3` and rejects `ε₂`-far inputs with probability at least `2/3` (`main.tex` Definition of
tolerant property testing). -/
def IsTolerantTester {X : Type*} (d : X → X → ℝ) (P : Set X) (ε₁ ε₂ : ℝ)
    (alg : X → PMF Bool) : Prop :=
  (∀ x, IsEpsClose d P ε₁ x → (2 / 3 : ℝ) ≤ (alg x true).toReal) ∧
  (∀ x, IsEpsFar d P ε₂ x → (2 / 3 : ℝ) ≤ (alg x false).toReal)

/-- Characterization of `IsTolerantTester`. -/
theorem isTolerantTester_iff {X : Type*} {d : X → X → ℝ} {P : Set X} {ε₁ ε₂ : ℝ}
    {alg : X → PMF Bool} :
    IsTolerantTester d P ε₁ ε₂ alg ↔
      (∀ x, IsEpsClose d P ε₁ x → (2 / 3 : ℝ) ≤ (alg x true).toReal) ∧
      (∀ x, IsEpsFar d P ε₂ x → (2 / 3 : ℝ) ≤ (alg x false).toReal) := by rfl

/-! ### 2. Intersecting Families and `p`-Biased Measure -/

/-- A family `F` of finite subsets of `α` is `t`-intersecting if every pair of sets in `F`
intersects in at least `t` elements (`main.tex` Section 2.1). -/
def IsTIntersecting {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (t : ℕ) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, t ≤ (S ∩ T).card

/-- Characterization of `IsTIntersecting`. -/
theorem isTIntersecting_iff {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {t : ℕ} :
    IsTIntersecting F t ↔ ∀ S ∈ F, ∀ T ∈ F, t ≤ (S ∩ T).card := by rfl

/-- The `p`-biased probability weight `p^|S| (1 - p)^(n - |S|)` of a subset `S` of a finite
universe `α` (`main.tex` Section 2.1). -/
def pBiasedWeight {α : Type*} [Fintype α] (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card α - S.card)

/-- Formula for `pBiasedWeight`. -/
theorem pBiasedWeight_eq {α : Type*} [Fintype α] (p : ℝ) (S : Finset α) :
    pBiasedWeight p S = p ^ S.card * (1 - p) ^ (Fintype.card α - S.card) := by rfl

/-- The `p`-biased measure `μ_p(F) = ∑_{S ∈ F} p^|S| (1 - p)^(n - |S|)` of a family `F`
of subsets of a finite universe `α` (`main.tex` Section 2.1). -/
def pBiasedMeasure {α : Type*} [Fintype α] (p : ℝ) (F : Finset (Finset α)) : ℝ :=
  ∑ S ∈ F, pBiasedWeight p S

/-- Sum formula for `pBiasedMeasure`. -/
theorem pBiasedMeasure_eq_sum {α : Type*} [Fintype α] (p : ℝ) (F : Finset (Finset α)) :
    pBiasedMeasure p F = ∑ S ∈ F, pBiasedWeight p S := by rfl

/-- Independent Bernoulli(`p`) probability mass function on `Bool`, returning `true` with
probability `p` and `false` with probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Point mass of `bernoulliPMF` at `true`. -/
@[simp] theorem bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by rfl

/-- Point mass of `bernoulliPMF` at `false`. -/
@[simp] theorem bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by rfl

/-- The `p`-biased random subset distribution on `Finset α`, obtained by including each
element `i : α` independently with probability `p` (`main.tex` Section 2.1). -/
noncomputable def pBiasedPMF (α : Type*) [Fintype α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Finset α) :=
  (Cslib.Probability.PMF.pi (fun _ : α => bernoulliPMF p hp0 hp1)).map
    (fun f => Finset.univ.filter (fun i => f i = true))

/-- Map representation of `pBiasedPMF`. -/
theorem pBiasedPMF_eq_map (α : Type*) [Fintype α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pBiasedPMF α p hp0 hp1 =
      (Cslib.Probability.PMF.pi (fun _ : α => bernoulliPMF p hp0 hp1)).map
        (fun f => Finset.univ.filter (fun i => f i = true)) := by rfl

/-- The `ρ`-biased random subset distribution `S' ~_ρ S` on subsets of `S`, obtained by
including each element `i ∈ S` independently with probability `ρ` (`main.tex` Section 4.1). -/
noncomputable def rhoSubsetPMF {α : Type*} (S : Finset α)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : PMF (Finset α) :=
  (Cslib.Probability.PMF.pi (fun _ : S => bernoulliPMF ρ hρ0 hρ1)).map
    (fun f => S.attach.filter (fun i => f i = true) |>.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- Map representation of `rhoSubsetPMF`. -/
theorem rhoSubsetPMF_eq_map {α : Type*} (S : Finset α)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    rhoSubsetPMF S ρ hρ0 hρ1 =
      (Cslib.Probability.PMF.pi (fun _ : S => bernoulliPMF ρ hρ0 hρ1)).map
        (fun f => S.attach.filter (fun i => f i = true) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-! ### 3. Hilbert-Schmidt Inner Product, Frobenius Norm, and Operator Distance -/

/-- The Hilbert-Schmidt inner product `⟨A, B⟩ = Tr(Aᴴ B)` (`main.tex` Section 2.3). -/
def hsInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Trace formula for `hsInner`. -/
theorem hsInner_eq_trace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = (Aᴴ * B).trace := by rfl

/-- The Frobenius norm `‖A‖_F = √(Tr(Aᴴ A))` (`main.tex` Definition
`definition:distance metric`). -/
noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re

/-- Square-root formula for `frobeniusNorm`. -/
theorem frobeniusNorm_eq_sqrt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A = Real.sqrt (hsInner A A).re := by rfl

/-- The normalized phase-invariant Frobenius distance
`dist(A, B) = inf_{θ ∈ [0, 2π)} (1 / √(2N)) ‖e^{iθ} A - B‖_F` (`main.tex` Definition
`definition:distance metric`). -/
noncomputable def operatorDist {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℝ :=
  sInf ((fun θ : ℝ =>
    (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
      frobeniusNorm (Complex.exp (Complex.I * θ) • A - B)) '' Set.Ico 0 (2 * Real.pi))

/-- Infimum formula for `operatorDist`. -/
theorem operatorDist_eq_sInf {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    operatorDist A B = sInf ((fun θ : ℝ =>
      (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹ *
        frobeniusNorm (Complex.exp (Complex.I * θ) • A - B)) '' Set.Ico 0 (2 * Real.pi)) := by rfl

/-! ### 4. Quantum `k`-Juntas -/

/-- Canonical equivalence splitting an `n`-qubit computational basis state into its coordinates
inside `T` and its coordinates outside `T`. -/
def qubitSplitEquiv {n : ℕ} (T : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if h : i ∈ T then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  right_inv p := by
    ext i <;> simp [i.2]

/-- The `n`-qubit operator `V_T ⊗ I_{Tᶜ}` obtained by acting with `V` on the qubits in `T`
and as the identity on the complementary qubits `Tᶜ` (`main.tex` Definition
`definition:quantum k-junta`). -/
def tensorWithIdCompl {n : ℕ} (T : Finset (Fin n))
    (V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.reindex (qubitSplitEquiv T).symm (qubitSplitEquiv T).symm
    (V ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ T} → Bool) ({i : Fin n // i ∉ T} → Bool) ℂ))

/-- Explicit entry formula for `tensorWithIdCompl T V`. -/
theorem tensorWithIdCompl_apply {n : ℕ} (T : Finset (Fin n))
    (V : Matrix ({i : Fin n // i ∈ T} → Bool) ({i : Fin n // i ∈ T} → Bool) ℂ)
    (x y : Fin n → Bool) :
    tensorWithIdCompl T V x y =
      if ∀ i ∉ T, x i = y i then V (fun i => x i.1) (fun i => y i.1) else 0 := by
  classical
  simp only [tensorWithIdCompl, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, Matrix.one_apply, qubitSplitEquiv,
    Equiv.coe_fn_mk]
  have hiff : ((fun i : {i : Fin n // i ∉ T} => x i.1) = fun i => y i.1) ↔
      (∀ i ∉ T, x i = y i) := by
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext ⟨i, hi⟩
      exact h i hi
  split_ifs with h1 h2 h2
  · exact mul_one _
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact mul_zero _

/-- Characterization of `qubitSplitEquiv` forward map. -/
theorem qubitSplitEquiv_apply {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    qubitSplitEquiv T x = (fun i => x i.1, fun i => x i.1) := by rfl

/-- Characterization of `qubitSplitEquiv` inverse map. -/
theorem qubitSplitEquiv_symm_apply {n : ℕ} (T : Finset (Fin n))
    (p : ({i : Fin n // i ∈ T} → Bool) × ({i : Fin n // i ∉ T} → Bool)) (i : Fin n) :
    (qubitSplitEquiv T).symm p i = if h : i ∈ T then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩ := by rfl

/-- An `n`-qubit unitary `U` is a quantum junta on `T ⊆ [n]` if `U = V_T ⊗ I_{Tᶜ}` for some
unitary `V_T` acting on the qubits in `T` (`main.tex` Definition
`definition:quantum k-junta`). -/
def IsQuantumJuntaOn {n : ℕ} (T : Finset (Fin n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ V : Matrix.unitaryGroup ({i : Fin n // i ∈ T} → Bool) ℂ,
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = tensorWithIdCompl T V.1

/-- Characterization of `IsQuantumJuntaOn`. -/
theorem isQuantumJuntaOn_iff {n : ℕ} {T : Finset (Fin n)}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsQuantumJuntaOn T U ↔
      ∃ V : Matrix.unitaryGroup ({i : Fin n // i ∈ T} → Bool) ℂ,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = tensorWithIdCompl T V.1 := by rfl

/-- An `n`-qubit unitary `U` is a quantum `k`-junta if it is a quantum junta on some subset
`T ⊆ [n]` of size at most `k` (`main.tex` Definition `definition:quantum k-junta`, equivalent
to `|T| = k` whenever `k ≤ n`). -/
def IsQuantumKJunta {n : ℕ} (k : ℕ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ k ∧ IsQuantumJuntaOn T U

/-- Characterization of `IsQuantumKJunta`. -/
theorem isQuantumKJunta_iff {n : ℕ} {k : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsQuantumKJunta k U ↔ ∃ T : Finset (Fin n), T.card ≤ k ∧ IsQuantumJuntaOn T U := by rfl

/-- A unitary `U` is `ε`-close to a quantum junta on `T`. -/
def IsCloseToQuantumJuntaOn {n : ℕ} (T : Finset (Fin n)) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ, IsQuantumJuntaOn T V ∧ operatorDist U.1 V.1 ≤ ε

/-- Characterization of `IsCloseToQuantumJuntaOn`. -/
theorem isCloseToQuantumJuntaOn_iff {n : ℕ} {T : Finset (Fin n)} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsCloseToQuantumJuntaOn T ε U ↔
      ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        IsQuantumJuntaOn T V ∧ operatorDist U.1 V.1 ≤ ε := by rfl

/-- A unitary `U` is `ε`-close to the class `𝒱_k` of quantum `k`-juntas (`main.tex` Section 1.1). -/
def IsCloseToQuantumKJunta {n : ℕ} (k : ℕ) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  IsEpsClose (fun A B : Matrix.unitaryGroup (Fin n → Bool) ℂ => operatorDist A.1 B.1)
    {V | IsQuantumKJunta k V} ε U

/-- Characterization of `IsCloseToQuantumKJunta`. -/
theorem isCloseToQuantumKJunta_iff {n : ℕ} {k : ℕ} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsCloseToQuantumKJunta k ε U ↔
      ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        IsQuantumKJunta k V ∧ operatorDist U.1 V.1 ≤ ε := by rfl

/-- A unitary `U` is `ε`-far from every quantum `k`-junta (`main.tex` Section 1.1). -/
def IsFarFromQuantumKJunta {n : ℕ} (k : ℕ) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  IsEpsFar (fun A B : Matrix.unitaryGroup (Fin n → Bool) ℂ => operatorDist A.1 B.1)
    {V | IsQuantumKJunta k V} ε U

/-- Characterization of `IsFarFromQuantumKJunta`. -/
theorem isFarFromQuantumKJunta_iff {n : ℕ} {k : ℕ} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsFarFromQuantumKJunta k ε U ↔
      ∀ V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        IsQuantumKJunta k V → ε < operatorDist U.1 V.1 := by rfl

/-! ### 5. Pauli Operators, Pauli Spectrum, and Qubit Influence -/

/-- The single-qubit Pauli matrix `Y = [[0, -i], [i, 0]]` indexed by `Bool` (`false = 0`,
`true = 1`), matching `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ` (`main.tex`
Section 2.4). -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    match b, c with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Entries of the Pauli `Y` matrix. -/
theorem pauliY_apply (b c : Bool) :
    pauliY b c = match b, c with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0 := by rfl

/-- The four single-qubit Pauli operators `σ₀ = I`, `σ₁ = X`, `σ₂ = Y`, `σ₃ = Z` indexed by
`Fin 4` (`main.tex` Section 2.4). -/
noncomputable def pauliMatrix : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Cslib.Quantum.pauliX
  | ⟨2, _⟩ => pauliY
  | ⟨3, _⟩ => Cslib.Quantum.pauliZ

/-- `pauliMatrix 0` is the `2 × 2` identity matrix. -/
@[simp] theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by rfl

/-- `pauliMatrix 1` is the Pauli `X` matrix. -/
@[simp] theorem pauliMatrix_one : pauliMatrix 1 = Cslib.Quantum.pauliX := by rfl

/-- `pauliMatrix 2` is the Pauli `Y` matrix. -/
@[simp] theorem pauliMatrix_two : pauliMatrix 2 = pauliY := by rfl

/-- `pauliMatrix 3` is the Pauli `Z` matrix. -/
@[simp] theorem pauliMatrix_three : pauliMatrix 3 = Cslib.Quantum.pauliZ := by rfl

/-- The `n`-qubit Pauli string `σ_x = ⊗_{i=1}^n σ_{x_i}` for `x : Fin n → Fin 4` (`main.tex`
Section 2.4). -/
noncomputable def pauliString {n : ℕ} (x : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b => ∏ i : Fin n, pauliMatrix (x i) (a i) (b i)

/-- Entry formula for `pauliString`. -/
theorem pauliString_apply {n : ℕ} (x : Fin n → Fin 4) (a b : Fin n → Bool) :
    pauliString x a b = ∏ i : Fin n, pauliMatrix (x i) (a i) (b i) := by rfl

/-- The Pauli coefficient `Â(x) = 2⁻ⁿ ⟨σ_x, A⟩ = 2⁻ⁿ Tr(σ_x A)` (`main.tex` Section 2.4). -/
noncomputable def pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Fin 4) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * hsInner (pauliString x) A

/-- Inner-product formula for `pauliCoeff`. -/
theorem pauliCoeff_eq {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Fin 4) :
    pauliCoeff A x = ((2 ^ n : ℂ)⁻¹) * hsInner (pauliString x) A := by rfl

/-- The support `supp(x) = {i ∈ [n] : x_i ≠ 0}` of a Pauli index vector `x : Fin n → Fin 4`
(`main.tex` Definition `definition:influence of qubits`). -/
def pauliSupport {n : ℕ} (x : Fin n → Fin 4) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- Membership characterization for `pauliSupport`. -/
@[simp] theorem mem_pauliSupport_iff {n : ℕ} {x : Fin n → Fin 4} {i : Fin n} :
    i ∈ pauliSupport x ↔ x i ≠ 0 := by
  simp [pauliSupport]

/-- The influence `Inf_U[S] = ∑_{x : supp(x) ∩ S ≠ ∅} |Û(x)|²` of a subset `S ⊆ [n]` of
qubits on an `n`-qubit operator `U` (`main.tex` Definition `definition:influence of qubits`). -/
noncomputable def influence {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ S).Nonempty),
    ‖pauliCoeff U x‖ ^ 2

/-- Sum formula for `influence`. -/
theorem influence_eq_sum {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (S : Finset (Fin n)) :
    influence U S =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 4 => (pauliSupport x ∩ S).Nonempty),
        ‖pauliCoeff U x‖ ^ 2 := by rfl

/-! ### 6. Choi-Jamiolkowski State -/

/-- The Choi-Jamiolkowski state `|v(U)⟩ = (U ⊗ I) |Φ_{2^n}⟩` associated to an `n`-qubit
matrix `U` (`main.tex` Section 2.5). -/
noncomputable def choiState {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Matrix.toEuclideanLin (U ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (Cslib.Quantum.maxEntangled (Fin n → Bool))

/-- Linear-operator formula for `choiState`. -/
theorem choiState_eq {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    choiState U =
      Matrix.toEuclideanLin (U ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        (Cslib.Quantum.maxEntangled (Fin n → Bool)) := by rfl

/-! ### 7. Partition Quantum `k`-Part Juntas and `ρ`-Subset Influence -/

/-- For an `l`-partition `part : Fin n → Fin l` of `[n]` and a subset `S ⊆ [l]`, the union
`φ_ℐ(S) = ⋃_{j ∈ S} I_j = {i ∈ [n] : part i ∈ S}` (`main.tex` Definition
`definition:partition quantum juntas`). -/
def partUnion {n l : ℕ} (part : Fin n → Fin l) (S : Finset (Fin l)) : Finset (Fin n) :=
  Finset.univ.filter fun i => part i ∈ S

/-- Membership characterization for `partUnion`. -/
@[simp] theorem mem_partUnion_iff {n l : ℕ} {part : Fin n → Fin l} {S : Finset (Fin l)}
    {i : Fin n} : i ∈ partUnion part S ↔ part i ∈ S := by
  simp [partUnion]

/-- A unitary `U` is a quantum `k`-part junta with respect to `part` if it is a quantum junta
on `φ_ℐ(K)` for some `K ⊆ [l]` with `|K| ≤ k` (`main.tex` Definition
`definition:partition quantum juntas`). -/
def IsQuantumKPartJunta {n l : ℕ} (part : Fin n → Fin l) (k : ℕ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ K : Finset (Fin l), K.card ≤ k ∧ IsQuantumJuntaOn (partUnion part K) U

/-- Characterization of `IsQuantumKPartJunta`. -/
theorem isQuantumKPartJunta_iff {n l : ℕ} {part : Fin n → Fin l} {k : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsQuantumKPartJunta part k U ↔
      ∃ K : Finset (Fin l), K.card ≤ k ∧ IsQuantumJuntaOn (partUnion part K) U := by rfl

/-- A unitary `U` is `ε`-close to some quantum `k`-part junta with respect to `part` if there
exists `S ⊆ [l]` of size `l - k` with `Inf_U[φ_ℐ(S)] ≤ ε` (`main.tex` Definition
`definition:partition quantum juntas`). -/
def IsCloseToKPartJunta {n l : ℕ} (part : Fin n → Fin l) (k : ℕ) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ S : Finset (Fin l), S.card = l - k ∧ influence U.1 (partUnion part S) ≤ ε

/-- Characterization of `IsCloseToKPartJunta`. -/
theorem isCloseToKPartJunta_iff {n l : ℕ} {part : Fin n → Fin l} {k : ℕ} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsCloseToKPartJunta part k ε U ↔
      ∃ S : Finset (Fin l), S.card = l - k ∧ influence U.1 (partUnion part S) ≤ ε := by rfl

/-- A unitary `U` is `ε`-far from every quantum `k`-part junta with respect to `part` if every
`S ⊆ [l]` of size `l - k` satisfies `Inf_U[φ_ℐ(S)] > ε` (`main.tex` Definition
`definition:partition quantum juntas`). -/
def IsFarFromKPartJunta {n l : ℕ} (part : Fin n → Fin l) (k : ℕ) (ε : ℝ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ S : Finset (Fin l), S.card = l - k → ε < influence U.1 (partUnion part S)

/-- Characterization of `IsFarFromKPartJunta`. -/
theorem isFarFromKPartJunta_iff {n l : ℕ} {part : Fin n → Fin l} {k : ℕ} {ε : ℝ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    IsFarFromKPartJunta part k ε U ↔
      ∀ S : Finset (Fin l), S.card = l - k → ε < influence U.1 (partUnion part S) := by rfl

/-- The `ρ`-subset influence `E_{S' ~_ρ S}[Inf_U[φ_ℐ(S')]]` of `S ⊆ [l]` with respect to
partition `part` (`main.tex` Section 4.1). -/
noncomputable def rhoSubsetInfluence {n l : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (part : Fin n → Fin l) (S : Finset (Fin l)) (ρ : ℝ) : ℝ :=
  ∑ T ∈ S.powerset,
    ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) * influence U (partUnion part T)

/-- Sum formula for `rhoSubsetInfluence`. -/
theorem rhoSubsetInfluence_eq_sum {n l : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (part : Fin n → Fin l) (S : Finset (Fin l)) (ρ : ℝ) :
    rhoSubsetInfluence U part S ρ =
      ∑ T ∈ S.powerset,
        ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) * influence U (partUnion part T) := by rfl

/-! ### 8. Legal Collections of Covers -/

/-- A subfamily `C` of `s'`-element subsets of `S` is a cover of `S` if its union equals `S`
(`main.tex` Appendix A). -/
def IsCover {α : Type*} [DecidableEq α] (S : Finset α) (s' : ℕ)
    (C : Finset (Finset α)) : Prop :=
  C ⊆ S.powersetCard s' ∧ C.biUnion id = S

/-- Characterization of `IsCover`. -/
theorem isCover_iff {α : Type*} [DecidableEq α] {S : Finset α} {s' : ℕ}
    {C : Finset (Finset α)} :
    IsCover S s' C ↔ C ⊆ S.powersetCard s' ∧ C.biUnion id = S := by rfl

/-- A finite collection `𝒞` of subfamilies is a legal collection of `s'`-covers for `S` if
every `C ∈ 𝒞` is a cover of `S` and distinct covers in `𝒞` are disjoint (`main.tex`
Appendix A). -/
def IsLegalCollectionOfCovers {α : Type*} [DecidableEq α] (S : Finset α) (s' : ℕ)
    (𝒞 : Finset (Finset (Finset α))) : Prop :=
  (∀ C ∈ 𝒞, IsCover S s' C) ∧ (𝒞 : Set (Finset (Finset α))).Pairwise Disjoint

/-- Characterization of `IsLegalCollectionOfCovers`. -/
theorem isLegalCollectionOfCovers_iff {α : Type*} [DecidableEq α] {S : Finset α} {s' : ℕ}
    {𝒞 : Finset (Finset (Finset α))} :
    IsLegalCollectionOfCovers S s' 𝒞 ↔
      (∀ C ∈ 𝒞, IsCover S s' C) ∧ (𝒞 : Set (Finset (Finset α))).Pairwise Disjoint := by rfl

/-! ### 9. Non-Adaptive Quantum Unitary-Oracle Tester Model -/

/-- If `U` is an `n`-qubit unitary, then `U ⊗ I` is a `2n`-qubit unitary. -/
theorem kronecker_one_mem_unitaryGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
      Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp U.2, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- Applying a unitary matrix `M` to a unit vector preserves unit norm. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖Matrix.toEuclideanLin M ψ‖ = 1 := by
  have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM M).mp hM ψ
  change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ = 1
  rw [hnorm, hψ]

/-- A non-adaptive quantum algorithm with black-box oracle access to an `n`-qubit unitary `U`
(without access to `U†`). For a classically sampled random seed `s`, the algorithm executes
`queries` parallel single-query quantum experiments: each prepares a `U`-independent unit
state `prepState s i` on `2n` qubits, queries `U ⊗ I` once, applies a `U`-independent
measurement basis rotation `measUnitary s i`, measures in the computational basis according
to the Born rule, and feeds all outcomes to a `U`-independent classical decision rule
`postprocess`. -/
structure NonAdaptiveUnitaryTester (n : ℕ) where
  /-- Type of classical random seeds. -/
  Seed : Type
  /-- Finiteness of the classical seed space. -/
  [fintypeSeed : Fintype Seed]
  /-- Decidable equality on the classical seed space. -/
  [decEqSeed : DecidableEq Seed]
  /-- Number of non-adaptive queries to the unitary oracle `U`. -/
  queries : ℕ
  /-- Distribution over classical random seeds. -/
  seedDist : PMF Seed
  /-- Initial `2n`-qubit state prepared before query `i`. -/
  prepState : Seed → Fin queries → EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))
  /-- Normalization of each prepared initial state. -/
  prepState_norm : ∀ s i, ‖prepState s i‖ = 1
  /-- Unitary measurement-basis transformation applied after query `i`. -/
  measUnitary : Seed → Fin queries →
    Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ
  /-- Classical Boolean post-processing of the seed and all measurement outcomes. -/
  postprocess : Seed → (Fin queries → ((Fin n → Bool) × (Fin n → Bool))) → Bool

/-- Scoped `Fintype` instance for the classical seed space of a `NonAdaptiveUnitaryTester`. -/
scoped instance instFintypeNonAdaptiveUnitaryTesterSeed {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) : Fintype A.Seed := A.fintypeSeed

/-- Scoped `DecidableEq` instance for the classical seed space of a
`NonAdaptiveUnitaryTester`. -/
scoped instance instDecidableEqNonAdaptiveUnitaryTesterSeed {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) : DecidableEq A.Seed := A.decEqSeed

/-- The post-oracle, pre-measurement `2n`-qubit quantum state produced on query `i` of a
`NonAdaptiveUnitaryTester` with seed `s` and oracle `U`. -/
noncomputable def NonAdaptiveUnitaryTester.queryState {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (s : A.Seed) (i : Fin A.queries) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Matrix.toEuclideanLin
    ((A.measUnitary s i).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
    (A.prepState s i)

/-- Every query state of a `NonAdaptiveUnitaryTester` has unit norm. -/
theorem NonAdaptiveUnitaryTester.norm_queryState {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (s : A.Seed) (i : Fin A.queries) :
    ‖A.queryState U s i‖ = 1 := by
  have hU : (A.measUnitary s i).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∈
      Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem (A.measUnitary s i).2 (kronecker_one_mem_unitaryGroup U)
  exact norm_toEuclideanLin_of_mem_unitaryGroup hU (A.prepState_norm s i)

/-- Linear-operator formula for `NonAdaptiveUnitaryTester.queryState`. -/
theorem NonAdaptiveUnitaryTester.queryState_eq {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (s : A.Seed) (i : Fin A.queries) :
    A.queryState U s i =
      Matrix.toEuclideanLin
        ((A.measUnitary s i).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
        (A.prepState s i) := by rfl

/-- Born-rule output distribution `PMF Bool` of running a `NonAdaptiveUnitaryTester` on oracle
unitary `U` (`true` = accept, `false` = reject). -/
noncomputable def NonAdaptiveUnitaryTester.run {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : PMF Bool :=
  A.seedDist.bind fun s =>
    (Cslib.Probability.PMF.pi fun i : Fin A.queries =>
      Cslib.Quantum.measure (A.queryState U s i) (A.norm_queryState U s i)).map
      (A.postprocess s)

/-- Bind-and-map formula for `NonAdaptiveUnitaryTester.run`. -/
theorem NonAdaptiveUnitaryTester.run_eq {n : ℕ}
    (A : NonAdaptiveUnitaryTester n) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    A.run U = A.seedDist.bind fun s =>
      (Cslib.Probability.PMF.pi fun i : Fin A.queries =>
        Cslib.Quantum.measure (A.queryState U s i) (A.norm_queryState U s i)).map
        (A.postprocess s) := by rfl

/-- Predicate asserting that `A` solves the `(ε₁, ε₂)` tolerant quantum `k`-junta testing
problem (`main.tex` Problem `problem:toleran testing`). -/
def IsTolerantQuantumJuntaTester {n : ℕ} (k : ℕ) (ε₁ ε₂ : ℝ)
    (A : NonAdaptiveUnitaryTester n) : Prop :=
  IsTolerantTester (fun U V : Matrix.unitaryGroup (Fin n → Bool) ℂ => operatorDist U.1 V.1)
    {V | IsQuantumKJunta k V} ε₁ ε₂ A.run

/-- Characterization of `IsTolerantQuantumJuntaTester`. -/
theorem isTolerantQuantumJuntaTester_iff {n : ℕ} {k : ℕ} {ε₁ ε₂ : ℝ}
    {A : NonAdaptiveUnitaryTester n} :
    IsTolerantQuantumJuntaTester k ε₁ ε₂ A ↔
      (∀ U, IsCloseToQuantumKJunta k ε₁ U → (2 / 3 : ℝ) ≤ (A.run U true).toReal) ∧
      (∀ U, IsFarFromQuantumKJunta k ε₂ U → (2 / 3 : ℝ) ≤ (A.run U false).toReal) := by rfl

end Papers.arxiv_2411_02244
