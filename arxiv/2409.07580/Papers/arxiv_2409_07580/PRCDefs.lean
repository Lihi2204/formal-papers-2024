module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2409_07580.Probability
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indistinguishability, LPN, Binary Channels, and Pseudorandom Code Definitions

This module formalizes Section 2.3 and Section 2.4 (definitions) of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`, `prelims.tex:63-162`).

## Main definitions

* `Papers.arxiv_2409_07580.IsLittleO`, `IsErrorClass`, `EnsembleIndistinguishable`:
  `ε`-indistinguishability of distribution ensembles (`prelims.tex:64-69`).
* `Papers.arxiv_2409_07580.LPNAssumption`, `SparseSecretLPNAssumption`: LPN and sparse-secret
  LPN (`assump: LPN`, `assump: LPN_sparse_secret`, `prelims.tex:71-93`) instantiated from
  `Cslib.Crypto.PrimeLWE` at modulus `2`.
* `Papers.arxiv_2409_07580.BinaryChannel`, `IsPBoundedChannel`, `hypergeometricChannel`,
  `bscChannel`: binary channels (`def: p-bounded`, `prelims.tex:97-105`).
* `Papers.arxiv_2409_07580.SecretKeyPRC`, `PublicKeyPRC`, `prcRate`, `ZeroBitSecretKeyPRC`,
  `ZeroBitPublicKeyPRC`: secret-key, public-key, and zero-bit PRCs (`prelims.tex:109-160`).

## Main results

* `advantage_bind_le_dist`: statistical distance upper-bounds distinguishing advantage
  (`prelims.tex:69`).
* `lpn_normalForm_advantage_le`: finite reduction from sparse-secret LPN to uniform-secret LPN
  via `Cslib.Crypto.PrimeLWE.decisionNormalForm`.
* `multiLPN_hybrid_advantage_le`: `q`-sample hybrid reduction for shared-matrix LPN
  (`prelims.tex:81`).
* `hypergeometricSphere_subsetWeight_eq` & `hypergeometricSphere_parity_prob`: exact
  hypergeometric distribution and parity bias of a subset restriction of a uniform sphere vector.
* `negligible_exp_neg_of_linear`: exponential decay criterion for `Cslib.Crypto.Negligible`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF Matrix

/-! ### Indistinguishability, negligible bounds, and statistical distance (`prelims.tex:63-69`) -/

/-- Vanishing error class `o(1)` for `ℕ → ℝ≥0`. -/
@[expose]
def IsLittleO (f : ℕ → ℝ≥0) : Prop :=
  Filter.Tendsto (fun n => (f n : ℝ)) Filter.atTop (nhds 0)

/-- An error class `ErrorClass : (ℕ → ℝ≥0) → Prop` is closed under zero, addition, and downward
monotonicity. -/
structure IsErrorClass (ErrorClass : (ℕ → ℝ≥0) → Prop) : Prop where
  zero_mem : ErrorClass (fun _ => 0)
  add_mem : ∀ {f g}, ErrorClass f → ErrorClass g → ErrorClass (fun n => f n + g n)
  mono : ∀ {f g}, ErrorClass g → (∀ n, f n ≤ g n) → ErrorClass f

/-- `IsLittleO` is an `IsErrorClass`. -/
theorem isErrorClass_isLittleO : IsErrorClass IsLittleO where
  zero_mem := by simp [IsLittleO]
  add_mem hf hg := by simpa [IsLittleO] using hf.add hg
  mono hg hle :=
    squeeze_zero (fun n => NNReal.coe_nonneg _) (fun n => by exact_mod_cast hle n) hg

/-- `Cslib.Crypto.Negligible` is an `IsErrorClass`. -/
theorem isErrorClass_negligible : IsErrorClass Negligible where
  zero_mem := negligible_zero
  add_mem hf hg := hf.add hg
  mono hg hle := by
    rw [negligible_iff_coe] at hg ⊢
    intro d
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) (hg d)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle n) (by positivity)

/-- Every negligible function is `o(1)`. -/
theorem isLittleO_of_negligible {f : ℕ → ℝ≥0} (hf : Negligible f) : IsLittleO f := by
  rw [negligible_iff_coe] at hf
  simpa [IsLittleO] using hf 0

/-- If `f : ℕ → ℝ` satisfies `c * n ≤ f n` eventually for some `c > 0`, then
`n ↦ exp (-f n)` is `Negligible`. -/
theorem negligible_exp_neg_of_linear {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ≤ f n) :
    Negligible fun n => Real.toNNReal (Real.exp (-f n)) := by
  have hratio : Real.toNNReal (Real.exp (-c)) < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_one]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := negligible_geometric hratio
  rw [negligible_iff_coe] at hgeom ⊢
  intro d
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ (hgeom d)
  refine hf.mono fun n hfn => ?_
  dsimp only
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hexp : Real.exp (-f n) ≤ (Real.exp (-c)) ^ n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left hexp (pow_nonneg (Nat.cast_nonneg n) d)

/-- Two distribution ensembles `{D_n}` and `{E_n}` are `ErrorClass`-indistinguishable against
adversaries in `Admissible` (`prelims.tex:64-69`). -/
@[expose]
def EnsembleIndistinguishable {α : ℕ → Type*} (D E : ∀ n, PMF (α n))
    (Admissible : (∀ n, α n → PMF Bool) → Prop)
    (ErrorClass : (ℕ → ℝ≥0) → Prop) : Prop :=
  ∀ A, Admissible A →
    ErrorClass (fun n => Game.advantage ((D n).bind (A n)) ((E n).bind (A n)))

/-- Reflexivity of `EnsembleIndistinguishable`. -/
theorem EnsembleIndistinguishable.refl {α : ℕ → Type*} (D : ∀ n, PMF (α n))
    (Admissible : (∀ n, α n → PMF Bool) → Prop) {ErrorClass : (ℕ → ℝ≥0) → Prop}
    (hE : IsErrorClass ErrorClass) : EnsembleIndistinguishable D D Admissible ErrorClass := by
  intro A _
  simpa [Game.advantage_self] using hE.zero_mem

/-- Symmetry of `EnsembleIndistinguishable`. -/
theorem EnsembleIndistinguishable.symm {α : ℕ → Type*} {D E : ∀ n, PMF (α n)}
    {Admissible : (∀ n, α n → PMF Bool) → Prop} {ErrorClass : (ℕ → ℝ≥0) → Prop}
    (h : EnsembleIndistinguishable D E Admissible ErrorClass) :
    EnsembleIndistinguishable E D Admissible ErrorClass := by
  intro A hA
  simpa [Game.advantage_comm] using h A hA

/-- Transitivity (hybrid lemma) for `EnsembleIndistinguishable`. -/
theorem EnsembleIndistinguishable.trans {α : ℕ → Type*} {D E F : ∀ n, PMF (α n)}
    {Admissible : (∀ n, α n → PMF Bool) → Prop} {ErrorClass : (ℕ → ℝ≥0) → Prop}
    (hEC : IsErrorClass ErrorClass)
    (hDE : EnsembleIndistinguishable D E Admissible ErrorClass)
    (hEF : EnsembleIndistinguishable E F Admissible ErrorClass) :
    EnsembleIndistinguishable D F Admissible ErrorClass := by
  intro A hA
  exact hEC.mono (hEC.add_mem (hDE A hA) (hEF A hA)) fun n =>
    Game.advantage_triangle ((D n).bind (A n)) ((E n).bind (A n)) ((F n).bind (A n))

/-- Monotonicity of `EnsembleIndistinguishable` under widening the error class. -/
theorem EnsembleIndistinguishable.mono_error {α : ℕ → Type*} {D E : ∀ n, PMF (α n)}
    {Admissible : (∀ n, α n → PMF Bool) → Prop} {E₁ E₂ : (ℕ → ℝ≥0) → Prop}
    (h : EnsembleIndistinguishable D E Admissible E₁) (hsub : ∀ f, E₁ f → E₂ f) :
    EnsembleIndistinguishable D E Admissible E₂ :=
  fun A hA => hsub _ (h A hA)

/-- `ComputationallyIndistinguishable` coincides with `EnsembleIndistinguishable` for
`IsPPTTest` and `Negligible`. -/
theorem computationallyIndistinguishable_iff_ensemble {X Y : ℕ → PMF (List Bool)} :
    ComputationallyIndistinguishable X Y ↔
      EnsembleIndistinguishable X Y IsPPTTest Negligible :=
  computationallyIndistinguishable_iff_tests

/-- **Statistical distance bounds distinguishing advantage (`prelims.tex:69`)**: for any two
distributions `X, Y : PMF α` on a finite domain and any randomized test `A : α → PMF Bool`,
`|Pr[A(X) = 1] - Pr[A(Y) = 1]| ≤ Δ(X, Y)`. -/
theorem advantage_bind_le_dist {α : Type*} [Fintype α] (X Y : PMF α) (A : α → PMF Bool) :
    (Game.advantage (X.bind A) (Y.bind A) : ℝ) ≤ dist X Y := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Cslib.Probability.PMF.dist_eq]
  have hbind : ∀ P : PMF α, ((P.bind A) true).toReal =
      ∑ x : α, (P x).toReal * (A x true).toReal := fun P => by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (P.apply_ne_top x) ((A x).apply_ne_top _)]
    refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
  rw [hbind X, hbind Y, ← Finset.sum_sub_distrib]
  have hsum0 : ∑ x : α, ((X x).toReal - (Y x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
      Cslib.Probability.PMF.sum_toReal, sub_self]
  have hshift : ∑ x : α, ((X x).toReal * (A x true).toReal - (Y x).toReal * (A x true).toReal) =
      ∑ x : α, ((X x).toReal - (Y x).toReal) * ((A x true).toReal - 1 / 2) := by
    have h1 : ∀ x : α, (X x).toReal * (A x true).toReal - (Y x).toReal * (A x true).toReal =
        ((X x).toReal - (Y x).toReal) * ((A x true).toReal - 1 / 2) +
          (1 / 2) * ((X x).toReal - (Y x).toReal) := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero]
  rw [hshift]
  have hle : |∑ x : α, ((X x).toReal - (Y x).toReal) * ((A x true).toReal - 1 / 2)| ≤
      ∑ x : α, |(X x).toReal - (Y x).toReal| * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hA0 : 0 ≤ (A x true).toReal := ENNReal.toReal_nonneg
    have hA1 : (A x true).toReal ≤ 1 := by
      have := Cslib.Probability.PMF.toReal_true_add_toReal_false (A x)
      linarith [@ENNReal.toReal_nonneg (A x false)]
    have hhalf : |(A x true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
  refine hle.trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

/-- Statistical closeness `Δ(D_n, E_n) ∈ ErrorClass` implies `ErrorClass`-indistinguishability
against every adversary class. -/
theorem EnsembleIndistinguishable.of_dist_mem {α : ℕ → Type*} [∀ n, Fintype (α n)]
    {D E : ∀ n, PMF (α n)} {Admissible : (∀ n, α n → PMF Bool) → Prop}
    {ErrorClass : (ℕ → ℝ≥0) → Prop} (hEC : IsErrorClass ErrorClass)
    (hdist : ErrorClass (fun n => ⟨dist (D n) (E n), dist_nonneg⟩)) :
    EnsembleIndistinguishable D E Admissible ErrorClass := by
  intro A _
  refine hEC.mono hdist fun n => ?_
  change (Game.advantage ((D n).bind (A n)) ((E n).bind (A n)) : ℝ) ≤ dist (D n) (E n)
  exact advantage_bind_le_dist (D n) (E n) (A n)

/-- Post-processing preserves `EnsembleIndistinguishable` whenever `Admissible` is closed under
pre-composition with the post-processing kernel `K`. -/
theorem EnsembleIndistinguishable.postprocess {α β : ℕ → Type*}
    {D E : ∀ n, PMF (α n)} (K : ∀ n, α n → PMF (β n))
    {AdmA : (∀ n, α n → PMF Bool) → Prop} {AdmB : (∀ n, β n → PMF Bool) → Prop}
    {ErrorClass : (ℕ → ℝ≥0) → Prop}
    (h : EnsembleIndistinguishable D E AdmA ErrorClass)
    (hclosed : ∀ B, AdmB B → AdmA (fun n a => (K n a).bind (B n))) :
    EnsembleIndistinguishable (fun n => (D n).bind (K n)) (fun n => (E n).bind (K n))
      AdmB ErrorClass := by
  intro B hB
  simpa [PMF.bind_bind] using h (fun n a => (K n a).bind (B n)) (hclosed B hB)

/-! ### LPN, sparse-secret LPN, normal form, and multi-sample hybrid (`prelims.tex:71-93`) -/

/-- Bernoulli noise distribution on `ZMod 2` taking value `1` with probability `p`. -/
@[expose]
noncomputable def bernoulliZMod2 (p : ℝ≥0) (hp : p ≤ 1) : PMF (ZMod 2) :=
  (bernoulliPMF p hp).map fun b => if b then (1 : ZMod 2) else 0

theorem bernoulliZMod2_eq_map (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliZMod2 p hp = (bernoulliPMF p hp).map fun b => if b then (1 : ZMod 2) else 0 :=
  rfl

/-- **Assumption 2.10 (`assump: LPN`, `prelims.tex:71-80`)**: standard uniform-secret LPN at noise
rate `η` with `n(κ)` samples and secret dimension `m(κ)`, instantiated via
`Cslib.Crypto.PrimeLWE.DecisionLWE` at prime modulus `q = 2`. -/
@[expose]
def LPNAssumption (n m : ℕ → ℕ) (η : ℕ → ℝ≥0) (hη : ∀ κ, η κ ≤ 1) : Prop :=
  @PrimeLWE.DecisionLWE m n (fun _ => 2) (fun _ => ⟨Nat.prime_two⟩)
    (fun κ => bernoulliZMod2 (η κ) (hη κ))

/-- **Assumption 2.11 (`assump: LPN_sparse_secret`, `prelims.tex:84-93`)**: normal-form
(error-secret / sparse-secret) LPN at noise rate `η`, instantiated via
`Cslib.Crypto.PrimeLWE.DecisionLWEErrorSecret` at prime modulus `q = 2`. -/
@[expose]
def SparseSecretLPNAssumption (n m : ℕ → ℕ) (η : ℕ → ℝ≥0) (hη : ∀ κ, η κ ≤ 1) : Prop :=
  @PrimeLWE.DecisionLWEErrorSecret m n (fun _ => 2) (fun _ => ⟨Nat.prime_two⟩)
    (fun κ => bernoulliZMod2 (η κ) (hη κ))

/-- **Finite normal-form reduction for LPN (`prelims.tex:83`, ACPS09)**: instantiates
`Cslib.Crypto.PrimeLWE.decisionNormalForm` at modulus `q = 2`. -/
theorem lpn_normalForm_advantage_le (n m : ℕ) (η : ℝ≥0) (hη : η ≤ 1)
    (adversary : List Bool → ProbComp Bool) :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (Game.advantage
      (distinguishingGame
        (PrimeLWE.realEnsembleErrorSecret (fun _ => m) (fun _ => n) (fun _ => 2)
          (fun _ => bernoulliZMod2 η hη) 0) adversary)
      (distinguishingGame
        (PrimeLWE.uniformEnsemble (fun _ => m) (fun _ => n) (fun _ => 2) 0) adversary) : ℝ) ≤
      (Game.advantage
        (distinguishingGame
          (PrimeLWE.realEnsemble (fun _ => m) (fun _ => m + n) (fun _ => 2)
            (fun _ => bernoulliZMod2 η hη) 0)
          (PrimeLWE.reduceNormalDecision (n := m) (m := n) (q := 2) adversary))
        (distinguishingGame
          (PrimeLWE.uniformEnsemble (fun _ => m) (fun _ => m + n) (fun _ => 2) 0)
          (PrimeLWE.reduceNormalDecision (n := m) (m := n) (q := 2) adversary)) : ℝ) +
      ((Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin m) (Fin m) (ZMod 2))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact PrimeLWE.decisionNormalForm (n := m) (m := n) (q := 2)
    (noise := bernoulliZMod2 η hη) adversary

/-- Single LPN sample `(G, G *ᵥ s + e)` with `G ← F_2^{n × m}`, `s ← secretLaw`, `e ← errLaw`. -/
@[expose]
noncomputable def singleLPNSample (n m : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
    secretLaw.bind fun s => errLaw.map fun e => (G, G *ᵥ s + e)

/-- Uniform baseline `(G, u)` for a single LPN sample. -/
@[expose]
noncomputable def singleLPNUniform (n m : ℕ) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map fun u => (G, u)

/-- `q` independent LPN samples sharing the same public matrix `G` (`prelims.tex:81`). -/
@[expose]
noncomputable def multiLPNSample (n m q : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
    (Cslib.Probability.PMF.pi fun _ : Fin q =>
      secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).map fun ys => (G, ys)

/-- Uniform baseline `(G, u_1, ..., u_q)` for `q`-sample shared-matrix LPN. -/
@[expose]
noncomputable def multiLPNUniform (n m q : ℕ) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
    (Cslib.Probability.PMF.pi fun _ : Fin q =>
      Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map fun ys => (G, ys)

/-- Hybrid distribution `H_k` (`0 ≤ k ≤ q`) for `q`-sample shared-matrix LPN: the first `k`
samples are uniform and the remaining `q - k` samples are real LPN samples under `G`. -/
@[expose]
noncomputable def multiLPNHybrid (n m q : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) (k : ℕ) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
    (Cslib.Probability.PMF.pi fun i : Fin q =>
      if i.val < k then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
      else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).map fun ys => (G, ys)

/-- Single-sample reduction adversary embedding `(G, b)` into slot `j : Fin q` of `multiLPNHybrid`,
filling slots `< j` with uniform vectors and slots `> j` with fresh LPN samples under `G`. -/
@[expose]
noncomputable def multiLPNHybridReducer {n m q : ℕ} (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) (j : Fin q)
    (A : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2) → PMF Bool) :
    Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2) → PMF Bool :=
  fun ⟨G, b⟩ =>
    (Cslib.Probability.PMF.pi fun i : Fin q =>
      if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
      else if i = j then PMF.pure b
      else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).bind fun ys =>
      A (G, ys)

theorem singleLPNSample_eq_bind (n m : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) :
    singleLPNSample n m secretLaw errLaw =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
        secretLaw.bind fun s => errLaw.map fun e => (G, G *ᵥ s + e) :=
  rfl

theorem singleLPNUniform_eq_bind (n m : ℕ) :
    singleLPNUniform n m =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map fun u => (G, u) :=
  rfl

theorem multiLPNSample_eq_bind (n m q : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) :
    multiLPNSample n m q secretLaw errLaw =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
        (Cslib.Probability.PMF.pi fun _ : Fin q =>
          secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).map fun ys => (G, ys) :=
  rfl

theorem multiLPNUniform_eq_bind (n m q : ℕ) :
    multiLPNUniform n m q =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
        (Cslib.Probability.PMF.pi fun _ : Fin q =>
          Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)).map fun ys => (G, ys) :=
  rfl

theorem multiLPNHybrid_eq_bind (n m q : ℕ) (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) (k : ℕ) :
    multiLPNHybrid n m q secretLaw errLaw k =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod 2))).bind fun G =>
        (Cslib.Probability.PMF.pi fun i : Fin q =>
          if i.val < k then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
          else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).map fun ys => (G, ys) :=
  rfl

theorem multiLPNHybridReducer_eq_bind {n m q : ℕ} (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2)) (j : Fin q)
    (A : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2) → PMF Bool)
    (G : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Fin n → ZMod 2) :
    multiLPNHybridReducer secretLaw errLaw j A (G, b) =
      (Cslib.Probability.PMF.pi fun i : Fin q =>
        if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
        else if i = j then PMF.pure b
        else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e).bind fun ys =>
        A (G, ys) :=
  rfl

private theorem pi_replace_coord {q : ℕ} {α : Type*} [Finite α]
    (D : Fin q → PMF α) (j : Fin q) (P : PMF α) :
    P.bind (fun b => Cslib.Probability.PMF.pi fun i : Fin q => if i = j then PMF.pure b else D i) =
      Cslib.Probability.PMF.pi fun i : Fin q => if i = j then P else D i := by
  classical
  let : Fintype α := Fintype.ofFinite α
  ext v
  rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply]
  have hterm : ∀ b : α,
      P b * (Cslib.Probability.PMF.pi fun i : Fin q => if i = j then PMF.pure b else D i) v =
        if b = v j then P (v j) * ∏ i ∈ Finset.univ.erase j, D i (v i) else 0 := by
    intro b
    rw [Cslib.Probability.PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, PMF.pure_apply]
    by_cases hb : b = v j
    · subst hb
      simp only [↓reduceIte, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1]
    · simp [hb, Ne.symm hb]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.mp hi).1]

/-- **Multi-sample LPN hybrid lemma (`prelims.tex:81`)**: for any distinguisher `A` receiving
`(G, y_1, ..., y_q)`, its advantage between `q` shared-matrix LPN samples and `q` uniform vectors
is at most the sum over `j : Fin q` of the single-sample advantages of `multiLPNHybridReducer`. -/
theorem multiLPN_hybrid_advantage_le {n m q : ℕ} (secretLaw : PMF (Fin m → ZMod 2))
    (errLaw : PMF (Fin n → ZMod 2))
    (A : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin q → Fin n → ZMod 2) → PMF Bool) :
    Game.advantage ((multiLPNSample n m q secretLaw errLaw).bind A)
        ((multiLPNUniform n m q).bind A) ≤
      ∑ j : Fin q, Game.advantage
        ((singleLPNSample n m secretLaw errLaw).bind
          (multiLPNHybridReducer secretLaw errLaw j A))
        ((singleLPNUniform n m).bind
          (multiLPNHybridReducer secretLaw errLaw j A)) := by
  have hH0 : multiLPNHybrid n m q secretLaw errLaw 0 = multiLPNSample n m q secretLaw errLaw := by
    simp [multiLPNHybrid, multiLPNSample]
  have hHq : multiLPNHybrid n m q secretLaw errLaw q = multiLPNUniform n m q := by
    simp [multiLPNHybrid, multiLPNUniform, Fin.is_lt]
  have hstep : ∀ j : Fin q,
      Game.advantage ((multiLPNHybrid n m q secretLaw errLaw j.val).bind A)
        ((multiLPNHybrid n m q secretLaw errLaw (j.val + 1)).bind A) =
      Game.advantage
        ((singleLPNSample n m secretLaw errLaw).bind
          (multiLPNHybridReducer secretLaw errLaw j A))
        ((singleLPNUniform n m).bind
          (multiLPNHybridReducer secretLaw errLaw j A)) := by
    intro j
    have hL : (singleLPNSample n m secretLaw errLaw).bind
          (multiLPNHybridReducer secretLaw errLaw j A) =
        (multiLPNHybrid n m q secretLaw errLaw j.val).bind A := by
      unfold singleLPNSample multiLPNHybridReducer multiLPNHybrid
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      congr 1
      funext G
      let D : Fin q → PMF (Fin n → ZMod 2) := fun i =>
        if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
        else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      let P : PMF (Fin n → ZMod 2) := secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      have hinner : (secretLaw.bind fun s => errLaw.bind fun e =>
          (Cslib.Probability.PMF.pi fun i : Fin q =>
            if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
            else if i = j then PMF.pure (G *ᵥ s + e)
            else secretLaw.bind fun s' => errLaw.map fun e' => G *ᵥ s' + e').bind fun ys =>
              A (G, ys)) =
          (P.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i).bind fun ys => A (G, ys) := by
        simp only [P, D, PMF.bind_bind]
        congr 1; funext s
        rw [PMF.bind_map]
        congr 1; funext e; congr 1
        refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hinner, pi_replace_coord D j P]
      congr 1
      refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
      by_cases hij : i = j
      · subst hij; simp [P]
      · simp [D, hij]
    have hR : (singleLPNUniform n m).bind
          (multiLPNHybridReducer secretLaw errLaw j A) =
        (multiLPNHybrid n m q secretLaw errLaw (j.val + 1)).bind A := by
      unfold singleLPNUniform multiLPNHybridReducer multiLPNHybrid
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      congr 1
      funext G
      let D : Fin q → PMF (Fin n → ZMod 2) := fun i =>
        if i.val < j.val then Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
        else secretLaw.bind fun s => errLaw.map fun e => G *ᵥ s + e
      let U : PMF (Fin n → ZMod 2) := Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod 2)
      have hinner : (U.bind fun b =>
          (Cslib.Probability.PMF.pi fun i : Fin q =>
            if i.val < j.val then U
            else if i = j then PMF.pure b
            else secretLaw.bind fun s' => errLaw.map fun e' => G *ᵥ s' + e').bind fun ys =>
              A (G, ys)) =
          (U.bind fun b => Cslib.Probability.PMF.pi fun i : Fin q =>
            if i = j then PMF.pure b else D i).bind fun ys => A (G, ys) := by
        simp only [U, D, PMF.bind_bind]
        congr 1; funext b; congr 1
        refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hinner, pi_replace_coord D j U]
      congr 1
      refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
      by_cases hij : i = j
      · subst hij; simp [U]
      · have hiff : i.val < j.val + 1 ↔ i.val < j.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        simp [D, hij, hiff]
    rw [hL, hR]
  rw [← hH0, ← hHq]
  have htele : ∀ k ≤ q,
      Game.advantage ((multiLPNHybrid n m q secretLaw errLaw 0).bind A)
        ((multiLPNHybrid n m q secretLaw errLaw k).bind A) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.val < k),
        Game.advantage ((multiLPNHybrid n m q secretLaw errLaw j.val).bind A)
          ((multiLPNHybrid n m q secretLaw errLaw (j.val + 1)).bind A) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let jk : Fin q := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun j : Fin q => j.val < k + 1) =
          insert jk (Finset.univ.filter (fun j : Fin q => j.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jk]
        omega
      have hnot : jk ∉ Finset.univ.filter (fun j : Fin q => j.val < k) := by simp [jk]
      rw [hfilt, Finset.sum_insert hnot]
      refine (Game.advantage_triangle _ ((multiLPNHybrid n m q secretLaw errLaw k).bind A) _).trans
        ?_
      rw [add_comm]
      exact add_le_add_right (ih (by omega)) _
  have hq := htele q le_rfl
  have hfilt_all : Finset.univ.filter (fun j : Fin q => j.val < q) = Finset.univ := by
    ext j; simp
  rw [hfilt_all] at hq
  refine hq.trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => hstep j

/-! ### Binary channels and exact hypergeometric subset projections (`prelims.tex:96-105`) -/

/-- A length-preserving randomized binary channel (`prelims.tex:99`). -/
abbrev BinaryChannel := ∀ n : ℕ, (Fin n → Bool) → PMF (Fin n → Bool)

/-- **Definition 2.12 (`def: p-bounded`, `prelims.tex:97-101`)**: a binary channel `E` is
`p`-bounded if `Pr_{x ← {0, 1}^n}[Δ(E(x), x) > p n]` is negligible in `n`. -/
@[expose]
def IsPBoundedChannel (p : ℝ) (E : BinaryChannel) : Prop :=
  Negligible fun n => Game.succProbability <|
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun x =>
      (E n x).map fun y => decide (p * (n : ℝ) < (hammingDist x y : ℝ))

/-- **Definition 2.13 (`prelims.tex:103-105`)**: the `d`-hypergeometric channel on `{0, 1}^n`
samples `y ← S_{d, n}` uniformly and outputs `x ⊕ y`. -/
@[expose]
noncomputable def hypergeometricChannel (n d : ℕ) (hd : d ≤ n) (x : Fin n → Bool) :
    PMF (Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd)).map
    fun y i => xor (x i) (y i)

theorem hypergeometricChannel_eq_map (n d : ℕ) (hd : d ≤ n) (x : Fin n → Bool) :
    hypergeometricChannel n d hd x =
      (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd)).map
        fun y i => xor (x i) (y i) :=
  rfl

/-- The binary symmetric channel `BSC(p)` flipping each coordinate independently with probability
`p` (`prelims.tex:2`). -/
@[expose]
noncomputable def bscChannel (p : ℝ≥0) (hp : p ≤ 1) : BinaryChannel :=
  fun n x => (bernoulliPi (fun _ : Fin n => p) (fun _ => hp)).map fun e i => xor (x i) (e i)

/-- Number of `true` coordinates of `e : Fin n → Bool` inside a subset `S : Finset (Fin n)`. -/
@[expose]
def subsetWeight {n : ℕ} (S : Finset (Fin n)) (e : Fin n → Bool) : ℕ :=
  (S.filter fun i => e i = true).card

theorem subsetWeight_eq_card_filter {n : ℕ} (S : Finset (Fin n)) (e : Fin n → Bool) :
    subsetWeight S e = (S.filter fun i => e i = true).card :=
  rfl

@[simp]
theorem subsetWeight_empty {n : ℕ} (e : Fin n → Bool) : subsetWeight ∅ e = 0 := by
  simp [subsetWeight]

/-- Parity (XOR) of the coordinates of `x : Fin n → Bool` indexed by `S : Finset (Fin n)`. -/
@[expose]
def subsetParity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (Odd (subsetWeight S x))

theorem subsetParity_eq_decide {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    subsetParity S x = decide (Odd (subsetWeight S x)) :=
  rfl

@[simp]
theorem subsetParity_empty {n : ℕ} (x : Fin n → Bool) : subsetParity ∅ x = false := by
  simp [subsetParity]

/-- Symmetry of hypergeometric probabilities in `(K, n)` for `k ≤ d` and `k ≤ t`:
`C(d, k) * C(N - d, t - k) * C(N, d) = C(t, k) * C(N - t, d - k) * C(N, t)`. -/
private theorem hypergeometricWeight_symm_nat {N d t k : ℕ} (hd : d ≤ N) (ht : t ≤ N)
    (hkd : k ≤ d) (hkt : k ≤ t) :
    d.choose k * (N - d).choose (t - k) * N.choose d =
      t.choose k * (N - t).choose (d - k) * N.choose t := by
  by_cases htd : d + t ≤ N + k
  · have h4 : d - k ≤ N - t := by omega
    have h5 : t - k ≤ N - d := by omega
    have h6 : N - t - (d - k) = N - d - (t - k) := by omega
    let F := k.factorial * (d - k).factorial * (t - k).factorial *
      (N - d - (t - k)).factorial * d.factorial * (N - d).factorial *
      t.factorial * (N - t).factorial
    have hF_pos : 0 < F := by positivity
    apply Nat.eq_of_mul_eq_mul_right hF_pos
    have e1 := Nat.choose_mul_factorial_mul_factorial hkd
    have e2 := Nat.choose_mul_factorial_mul_factorial h5
    have e3 := Nat.choose_mul_factorial_mul_factorial hd
    have e4 := Nat.choose_mul_factorial_mul_factorial hkt
    have e5 := Nat.choose_mul_factorial_mul_factorial h4
    have e6 := Nat.choose_mul_factorial_mul_factorial ht
    rw [h6] at e5
    have hL : d.choose k * (N - d).choose (t - k) * N.choose d * F =
        d.factorial * (N - d).factorial * N.factorial * (t.factorial * (N - t).factorial) := by
      calc d.choose k * (N - d).choose (t - k) * N.choose d * F
          = (d.choose k * k.factorial * (d - k).factorial) *
            ((N - d).choose (t - k) * (t - k).factorial * (N - d - (t - k)).factorial) *
            (N.choose d * d.factorial * (N - d).factorial) *
            (t.factorial * (N - t).factorial) := by dsimp only [F]; ring
        _ = d.factorial * (N - d).factorial * N.factorial * (t.factorial * (N - t).factorial) := by
            rw [e1, e2, e3]
    have hR : t.choose k * (N - t).choose (d - k) * N.choose t * F =
        d.factorial * (N - d).factorial * N.factorial * (t.factorial * (N - t).factorial) := by
      calc t.choose k * (N - t).choose (d - k) * N.choose t * F
          = (t.choose k * k.factorial * (t - k).factorial) *
            ((N - t).choose (d - k) * (d - k).factorial * (N - d - (t - k)).factorial) *
            (N.choose t * t.factorial * (N - t).factorial) *
            (d.factorial * (N - d).factorial) := by dsimp only [F]; ring
        _ = t.factorial * (N - t).factorial * N.factorial * (d.factorial * (N - d).factorial) := by
            rw [e4, e5, e6]
        _ = d.factorial * (N - d).factorial * N.factorial * (t.factorial * (N - t).factorial) := by
            ring
    exact hL.trans hR.symm
  · have hgt1 : N - d < t - k := by omega
    have hgt2 : N - t < d - k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
    simp

/-- **Exact hypergeometric law of subset weight**: if `e` is uniform on the Hamming sphere
`S_{d, n}` and `S ⊆ Fin n`, then `subsetWeight S e` is distributed as `Hyp(n, d, |S|)`. -/
theorem hypergeometricSphere_subsetWeight_eq {n d : ℕ} (hd : d ≤ n) (S : Finset (Fin n)) :
    (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd)).map
        (subsetWeight S) =
      hypergeometricPMF n d S.card hd (by simpa using Finset.card_le_univ S) := by
  classical
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  ext k
  rw [PMF.map_apply, tsum_fintype, hypergeometricPMF_apply]
  have hsum : (∑ e : Fin n → Bool, if k = subsetWeight S e then
        Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd) e
        else 0) =
      (((hammingSphere d n).filter fun e => subsetWeight S e = k).card : ℝ≥0∞) /
        (n.choose d : ℝ≥0∞) := by
    have h1 : ∀ e : Fin n → Bool,
        (if k = subsetWeight S e then
          Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd) e
          else 0) =
        if e ∈ (hammingSphere d n).filter (fun e => subsetWeight S e = k) then
          ((n.choose d : ℝ≥0∞))⁻¹ else 0 := by
      intro e
      simp only [Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingSphere,
        Finset.mem_filter]
      by_cases he : e ∈ hammingSphere d n <;> by_cases hk : subsetWeight S e = k
      · simp [he, hk]
      · simp [he, hk, Ne.symm hk]
      · simp [he, hk]
      · simp [he, hk, Ne.symm hk]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hdec : (∑ e : Fin n → Bool, @ite ℝ≥0∞ (k = subsetWeight S e) (Classical.propDecidable _)
        (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd) e)
        0) =
      ∑ e : Fin n → Bool, if k = subsetWeight S e then
        Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd) e
        else 0 :=
    Finset.sum_congr rfl fun e _ => by by_cases hk : k = subsetWeight S e <;> simp [hk]
  rw [hdec, hsum]
  by_cases hkS : k ≤ S.card
  · by_cases hkd : k ≤ d
    · have hcard : ((hammingSphere d n).filter fun e => subsetWeight S e = k).card =
          S.card.choose k * (n - S.card).choose (d - k) := by
        have hbij : ((hammingSphere d n).filter fun e => subsetWeight S e = k).card =
            ((S.powersetCard k) ×ˢ (Sᶜ.powersetCard (d - k))).card := by
          refine Finset.card_bij
            (fun e _ => (S.filter fun i => e i = true, Sᶜ.filter fun i => e i = true))
            ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, mem_hammingSphere,
              Finset.mem_product, Finset.mem_powersetCard] at he ⊢
            have hdisj : Disjoint (S.filter fun i => e i = true)
                (Sᶜ.filter fun i => e i = true) :=
              Finset.disjoint_filter_filter disjoint_compl_right
            have hunion : (S.filter fun i => e i = true) ∪ (Sᶜ.filter fun i => e i = true) =
                Finset.univ.filter fun i => e i = true := by
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
                true_and]
              tauto
            have hsum_w : subsetWeight S e + (Sᶜ.filter fun i => e i = true).card =
                hammingWeight e := by
              rw [subsetWeight, ← Finset.card_union_of_disjoint hdisj, hunion,
                hammingWeight_eq_card_filter]
            refine ⟨⟨Finset.filter_subset _ _, he.2⟩, ⟨Finset.filter_subset _ _, ?_⟩⟩
            omega
          · intro e₁ _ e₂ _ h
            have h1 := (Prod.mk.inj h).1
            have h2 := (Prod.mk.inj h).2
            funext i
            by_cases hi : i ∈ S
            · have : i ∈ S.filter (fun j => e₁ j = true) ↔ i ∈ S.filter (fun j => e₂ j = true) := by
                rw [h1]
              simp only [Finset.mem_filter, hi, true_and] at this
              cases hx1 : e₁ i <;> cases hx2 : e₂ i <;> simp_all
            · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
              have : i ∈ Sᶜ.filter (fun j => e₁ j = true) ↔
                  i ∈ Sᶜ.filter (fun j => e₂ j = true) := by rw [h2]
              simp only [Finset.mem_filter, hi', true_and] at this
              cases hx1 : e₁ i <;> cases hx2 : e₂ i <;> simp_all
          · intro ⟨A, B⟩ hAB
            simp only [Finset.mem_product, Finset.mem_powersetCard] at hAB
            refine ⟨fun i => decide (i ∈ A ∪ B), ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_hammingSphere]
              have hdisj : Disjoint A B :=
                disjoint_compl_right.mono hAB.1.1 hAB.2.1
              have hfilt_all : (Finset.univ.filter fun i : Fin n => decide (i ∈ A ∪ B) = true) =
                  A ∪ B := by ext i; simp
              have hfilt_S : (S.filter fun i : Fin n => decide (i ∈ A ∪ B) = true) = A := by
                ext i
                simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_union]
                constructor
                · rintro ⟨hiS, hiA | hiB⟩
                  · exact hiA
                  · exact absurd hiS (Finset.mem_compl.mp (hAB.2.1 hiB))
                · intro hiA; exact ⟨hAB.1.1 hiA, Or.inl hiA⟩
              rw [hammingWeight_eq_card_filter, hfilt_all, Finset.card_union_of_disjoint hdisj,
                subsetWeight, hfilt_S, hAB.1.2, hAB.2.2]
              exact ⟨by omega, rfl⟩
            · refine Prod.ext ?_ ?_
              · ext i
                simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_union]
                constructor
                · rintro ⟨hiS, hiA | hiB⟩
                  · exact hiA
                  · exact absurd hiS (Finset.mem_compl.mp (hAB.2.1 hiB))
                · intro hiA; exact ⟨hAB.1.1 hiA, Or.inl hiA⟩
              · ext i
                simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_union]
                constructor
                · rintro ⟨hiSc, hiA | hiB⟩
                  · exact absurd (hAB.1.1 hiA) (Finset.mem_compl.mp hiSc)
                  · exact hiB
                · intro hiB; exact ⟨hAB.2.1 hiB, Or.inr hiB⟩
        rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_compl, Fintype.card_fin]
      rw [hcard, hypergeometricWeight_of_le hkS]
      have hNd_ne : (n.choose d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
      have hNd_top : (n.choose d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hNS_ne : (n.choose S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hSn).ne'
      have hNS_top : (n.choose S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.div_eq_div_iff hNS_ne hNS_top hNd_ne hNd_top]
      have hsym := hypergeometricWeight_symm_nat hd hSn hkd hkS
      have hmul : n.choose S.card * (S.card.choose k * (n - S.card).choose (d - k)) =
          n.choose d * (d.choose k * (n - d).choose (S.card - k)) := by linarith
      exact_mod_cast hmul
    · have hgt : d < k := by omega
      have hemp : (hammingSphere d n).filter (fun e => subsetWeight S e = k) = ∅ := by
        ext e
        simp only [Finset.mem_filter, mem_hammingSphere, Finset.notMem_empty, iff_false, not_and]
        intro hw hsw
        have hle : subsetWeight S e ≤ hammingWeight e := by
          rw [subsetWeight, hammingWeight_eq_card_filter]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        omega
      rw [hemp, hypergeometricWeight_of_le hkS, Nat.choose_eq_zero_of_lt hgt]
      simp
  · rw [hypergeometricWeight_of_not_le hkS]
    have hemp : (hammingSphere d n).filter (fun e => subsetWeight S e = k) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hsw
      have hle : subsetWeight S e ≤ S.card := Finset.card_filter_le _ _
      omega
    simp [hemp]

/-- Exact even-parity probability of `subsetParity S e` for `e` uniform on `hammingSphere d n`. -/
theorem hypergeometricSphere_parity_prob {n d : ℕ} (hd : d ≤ n) (S : Finset (Fin n)) :
    (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n) (hammingSphere_nonempty hd)).map
        (subsetParity S)) false).toReal =
      (1 + hypergeometricParityBias n d S.card) / 2 := by
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hcomp : (Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n)
        (hammingSphere_nonempty hd)).map (subsetParity S) =
      ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere d n)
        (hammingSphere_nonempty hd)).map (subsetWeight S)).map (fun k => decide (Odd k)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, hypergeometricSphere_subsetWeight_eq hd S]
  have hev_meas :
      ((hypergeometricPMF n d S.card hd hS).map (fun k => decide (Odd k)) false).toReal =
      (hypergeometricMeasure n d S.card).real {k : ℕ | Even k} := by
    rw [← toMeasure_hypergeometricPMF n d S.card hd hS, Measure.real,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete, PMF.map_apply]
    congr 1
    refine tsum_congr fun k => ?_
    by_cases hk : Even k
    · have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
      rw [Set.indicator_of_mem (show k ∈ {k : ℕ | Even k} from hk)]
      simp [hnot]
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | Even k} from hk)]
      simp [hodd]
  rw [hev_meas, hypergeometric_even_prob_eq hd hS]

/-! ### Secret-key, public-key, and zero-bit PRCs (`prelims.tex:109-160`) -/

/-- **Definition 2.14 (`def: secret-keyPRC`, `prelims.tex:109-127`)**: syntax of a secret-key
pseudorandom error-correcting code over an alphabet `Alph`. -/
structure SecretKeyPRC (Alph : Type*) where
  /-- Key length as a function of the security parameter `λ`. -/
  keyLen : ℕ → ℕ
  /-- Codeword block length as a function of `λ`. -/
  codeLen : ℕ → ℕ
  /-- Message length as a function of `λ`. -/
  msgLen : ℕ → ℕ
  /-- Randomized key-generation algorithm outputting a secret key. -/
  keyGen : ∀ lam, PMF (Fin (keyLen lam) → Bool)
  /-- Randomized encoding algorithm mapping `(sk, m)` to a codeword distribution. -/
  encode : ∀ lam, (Fin (keyLen lam) → Bool) → (Fin (msgLen lam) → Alph) →
    PMF (Fin (codeLen lam) → Alph)
  /-- Randomized decoding algorithm outputting a recovered message or `none` (`⊥`). -/
  decode : ∀ lam, (Fin (keyLen lam) → Bool) → (Fin (codeLen lam) → Alph) →
    PMF (Option (Fin (msgLen lam) → Alph))

/-- **Definition 2.15 (`def: public-keyPRC`, `prelims.tex:129-146`)**: syntax of a public-key
pseudorandom error-correcting code over an alphabet `Alph`. -/
structure PublicKeyPRC (Alph : Type*) where
  /-- Decoding-key length as a function of `λ`. -/
  decKeyLen : ℕ → ℕ
  /-- Encoding-key length as a function of `λ`. -/
  encKeyLen : ℕ → ℕ
  /-- Codeword block length as a function of `λ`. -/
  codeLen : ℕ → ℕ
  /-- Message length as a function of `λ`. -/
  msgLen : ℕ → ℕ
  /-- Randomized key-generation algorithm outputting a `(sk, pk)` pair. -/
  keyGen : ∀ lam, PMF ((Fin (decKeyLen lam) → Bool) × (Fin (encKeyLen lam) → Bool))
  /-- Randomized encoding algorithm mapping `(pk, m)` to a codeword distribution. -/
  encode : ∀ lam, (Fin (encKeyLen lam) → Bool) → (Fin (msgLen lam) → Alph) →
    PMF (Fin (codeLen lam) → Alph)
  /-- Randomized decoding algorithm outputting a recovered message or `none` (`⊥`). -/
  decode : ∀ lam, (Fin (decKeyLen lam) → Bool) → (Fin (codeLen lam) → Alph) →
    PMF (Option (Fin (msgLen lam) → Alph))

/-- **Definition 2.16 (`def: rate`, `prelims.tex:152-155`)**: rate `k(λ) / n(λ)` of a PRC. -/
@[expose]
noncomputable def prcRate (k n : ℕ → ℕ) (lam : ℕ) : ℝ :=
  (k lam : ℝ) / (n lam : ℝ)

/-- **Definition 2.17 (`def: zero-bit`, `prelims.tex:157-160`)**: zero-bit binary secret-key PRC
with key carrier `SK lam` (decoding outputs `true` for `1` and `false` for `⊥`). -/
structure ZeroBitSecretKeyPRC where
  /-- Carrier type for secret keys at security parameter `λ`. -/
  SK : ℕ → Type
  /-- Codeword block length as a function of `λ`. -/
  codeLen : ℕ → ℕ
  /-- Randomized key-generation algorithm outputting a secret key. -/
  keyGen : ∀ lam, PMF (SK lam)
  /-- Randomized zero-bit encoding algorithm outputting a binary codeword. -/
  encode : ∀ lam, SK lam → PMF (Fin (codeLen lam) → Bool)
  /-- Randomized decoding algorithm outputting `true` (`1`) or `false` (`⊥`). -/
  decode : ∀ lam, SK lam → (Fin (codeLen lam) → Bool) → PMF Bool

/-- **Definition 2.17 (`def: zero-bit`, `prelims.tex:157-160`)**: zero-bit binary public-key PRC
with key carriers `SK lam`, `PK lam`. -/
structure ZeroBitPublicKeyPRC where
  /-- Carrier type for secret decoding keys at security parameter `λ`. -/
  SK : ℕ → Type
  /-- Carrier type for public encoding keys at security parameter `λ`. -/
  PK : ℕ → Type
  /-- Codeword block length as a function of `λ`. -/
  codeLen : ℕ → ℕ
  /-- Randomized key-generation algorithm outputting a `(sk, pk)` key pair. -/
  keyGen : ∀ lam, PMF (SK lam × PK lam)
  /-- Randomized zero-bit encoding algorithm using the public key `pk`. -/
  encode : ∀ lam, PK lam → PMF (Fin (codeLen lam) → Bool)
  /-- Randomized decoding algorithm using the secret key `sk`. -/
  decode : ∀ lam, SK lam → (Fin (codeLen lam) → Bool) → PMF Bool

/-- Robustness of a zero-bit secret-key PRC against a binary channel `E` with success probability
at least `1 - negl(λ)`. -/
@[expose]
def ZeroBitSecretKeyPRC.IsRobust (prc : ZeroBitSecretKeyPRC) (E : BinaryChannel) : Prop :=
  Negligible fun lam => Game.failProbability <|
    (prc.keyGen lam).bind fun sk =>
      (prc.encode lam sk).bind fun x =>
        (E (prc.codeLen lam) x).bind fun y => prc.decode lam sk y

/-- Soundness of a zero-bit secret-key PRC: every fixed word `c` decodes to `⊥` (`false`) with
probability `1 - negl(λ)`. -/
@[expose]
def ZeroBitSecretKeyPRC.IsSound (prc : ZeroBitSecretKeyPRC) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ lam (c : Fin (prc.codeLen lam) → Bool),
    Game.succProbability ((prc.keyGen lam).bind fun sk => prc.decode lam sk c) ≤ ε lam

/-- `q`-sample real distribution of a zero-bit secret-key PRC. -/
@[expose]
noncomputable def ZeroBitSecretKeyPRC.multiSampleReal (prc : ZeroBitSecretKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) : PMF (Fin (q lam) → Fin (prc.codeLen lam) → Bool) :=
  (prc.keyGen lam).bind fun sk => Cslib.Probability.PMF.pi fun _ : Fin (q lam) => prc.encode lam sk

/-- `q`-sample uniform distribution matching a zero-bit secret-key PRC. -/
@[expose]
noncomputable def ZeroBitSecretKeyPRC.multiSampleUniform (prc : ZeroBitSecretKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) : PMF (Fin (q lam) → Fin (prc.codeLen lam) → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
    Cslib.Probability.PMF.uniformOfFintype (Fin (prc.codeLen lam) → Bool)

/-- Robustness of a zero-bit public-key PRC against a binary channel `E`. -/
@[expose]
def ZeroBitPublicKeyPRC.IsRobust (prc : ZeroBitPublicKeyPRC) (E : BinaryChannel) : Prop :=
  Negligible fun lam => Game.failProbability <|
    (prc.keyGen lam).bind fun ⟨sk, pk⟩ =>
      (prc.encode lam pk).bind fun x =>
        (E (prc.codeLen lam) x).bind fun y => prc.decode lam sk y

/-- Soundness of a zero-bit public-key PRC: every fixed word `c` decodes to `⊥` (`false`) with
probability `1 - negl(λ)`. -/
@[expose]
def ZeroBitPublicKeyPRC.IsSound (prc : ZeroBitPublicKeyPRC) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ lam (c : Fin (prc.codeLen lam) → Bool),
    Game.succProbability ((prc.keyGen lam).bind fun ⟨sk, _⟩ => prc.decode lam sk c) ≤ ε lam

/-- `q`-sample public-key real distribution `(pk, X_1, ..., X_q)`. -/
@[expose]
noncomputable def ZeroBitPublicKeyPRC.multiSampleReal (prc : ZeroBitPublicKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    PMF (prc.PK lam × (Fin (q lam) → Fin (prc.codeLen lam) → Bool)) :=
  (prc.keyGen lam).bind fun ⟨_, pk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (q lam) => prc.encode lam pk).map fun xs => (pk, xs)

/-- `q`-sample public-key uniform distribution `(pk, Y_1, ..., Y_q)`. -/
@[expose]
noncomputable def ZeroBitPublicKeyPRC.multiSampleUniform (prc : ZeroBitPublicKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    PMF (prc.PK lam × (Fin (q lam) → Fin (prc.codeLen lam) → Bool)) :=
  (prc.keyGen lam).bind fun ⟨_, pk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
      Cslib.Probability.PMF.uniformOfFintype (Fin (prc.codeLen lam) → Bool)).map fun ys => (pk, ys)

theorem ZeroBitSecretKeyPRC.isRobust_iff (prc : ZeroBitSecretKeyPRC) (E : BinaryChannel) :
    prc.IsRobust E ↔ Negligible fun lam => Game.failProbability <|
      (prc.keyGen lam).bind fun sk =>
        (prc.encode lam sk).bind fun x =>
          (E (prc.codeLen lam) x).bind fun y => prc.decode lam sk y :=
  Iff.rfl

theorem ZeroBitSecretKeyPRC.multiSampleReal_eq_bind (prc : ZeroBitSecretKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    prc.multiSampleReal q lam =
      (prc.keyGen lam).bind fun sk =>
        Cslib.Probability.PMF.pi fun _ : Fin (q lam) => prc.encode lam sk :=
  rfl

theorem ZeroBitSecretKeyPRC.multiSampleUniform_eq_pi (prc : ZeroBitSecretKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    prc.multiSampleUniform q lam =
      Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
        Cslib.Probability.PMF.uniformOfFintype (Fin (prc.codeLen lam) → Bool) :=
  rfl

theorem ZeroBitPublicKeyPRC.isRobust_iff (prc : ZeroBitPublicKeyPRC) (E : BinaryChannel) :
    prc.IsRobust E ↔ Negligible fun lam => Game.failProbability <|
      (prc.keyGen lam).bind fun ⟨sk, pk⟩ =>
        (prc.encode lam pk).bind fun x =>
          (E (prc.codeLen lam) x).bind fun y => prc.decode lam sk y :=
  Iff.rfl

theorem ZeroBitPublicKeyPRC.multiSampleReal_eq_bind (prc : ZeroBitPublicKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    prc.multiSampleReal q lam =
      (prc.keyGen lam).bind fun ⟨_, pk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (q lam) => prc.encode lam pk).map
          fun xs => (pk, xs) :=
  rfl

theorem ZeroBitPublicKeyPRC.multiSampleUniform_eq_bind (prc : ZeroBitPublicKeyPRC)
    (q : ℕ → ℕ) (lam : ℕ) :
    prc.multiSampleUniform q lam =
      (prc.keyGen lam).bind fun ⟨_, pk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
          Cslib.Probability.PMF.uniformOfFintype (Fin (prc.codeLen lam) → Bool)).map
          fun ys => (pk, ys) :=
  rfl

end Papers.arxiv_2409_07580
