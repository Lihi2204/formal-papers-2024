module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Request-Answer Framework and Behavioral Online Algorithms

This module formalizes under standard Lean axioms the foundational game-theoretic and
measure-theoretic framework of Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`) for analyzing
deterministic and randomized online algorithms.

## Main declarations

* `Papers.arxiv_2405_19071.SamplePoint`, `Papers.arxiv_2405_19071.samplePointMeasure`,
  `Papers.arxiv_2405_19071.SampleStream`, `Papers.arxiv_2405_19071.sampleStreamMeasure`:
  the Borel unit interval `Set.Icc (0 : ℝ) 1` with Lebesgue probability measure and the countable
  independent product stream `ℕ → SamplePoint` via `MeasureTheory.Measure.infinitePi`.
* `Papers.arxiv_2405_19071.RequestAnswerGame`, `Papers.arxiv_2405_19071.DetOnlineAlg`,
  `Papers.arxiv_2405_19071.GeneralBehavioralStrategy`,
  `Papers.arxiv_2405_19071.BehavioralOnlineAlg`: request-answer games, causal deterministic
  online algorithms, general measurable behavioral strategies, and online behavioral algorithms
  with joint Borel measurability on history-sample products.
* `Papers.arxiv_2405_19071.BehavioralOnlineAlg.sampleStreamMeasure_real_run_eq`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.expectedPayoff_eq_sum_prod`: exact trajectory
  probability factorization and multilinear finite-sum identity for expected payoffs.
* `Papers.arxiv_2405_19071.DetOnlineAlg.toBehavioral`,
  `Papers.arxiv_2405_19071.sampleFin`: embedding of measurable deterministic online algorithms
  and categorical interval sampling on `Fin m`.
* `Papers.arxiv_2405_19071.RequestAnswerGame.detGameValue`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.randGameValue`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.randGameValue_restrict_mono`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.le_randGameValue_of_distributional`:
  deterministic and randomized minimax values, subset restriction monotonicity, and Yao's
  distributional lower bound principle via fixed-stream deterministic realizations.

## Source correspondence

* Section 2.2 (`source_2.tex`, lines 206–236) & Section 3 (`source_2.tex`, lines 244–246):
  request-answer games, deterministic and randomized values, and restriction monotonicity.
* Appendix A (`source_2.tex`, lines 989–998) & Appendix B (`source_2.tex`, lines 1015–1028,
  1105–1139): measurable behavioral strategies, `[0, 1]` sample spaces, step probabilities, and
  path-probability product expansion of expected payoffs.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_19071

open MeasureTheory

/-! ### Canonical `[0, 1]` Sample Space and Countable Independent Sample Stream -/

/-- A single random sample point in the unit interval `[0, 1] ⊆ ℝ`. -/
abbrev SamplePoint : Type := Set.Icc (0 : ℝ) 1

/-- Canonical uniform Lebesgue probability measure on `SamplePoint = Set.Icc (0 : ℝ) 1`, defined as
the subspace pullback of `MeasureTheory.volume`. -/
noncomputable def samplePointMeasure : Measure SamplePoint :=
  Measure.comap Subtype.val volume

theorem samplePointMeasure_def :
    samplePointMeasure = Measure.comap Subtype.val volume :=
  rfl

theorem samplePointMeasure_eq_volume :
    samplePointMeasure = (volume : Measure SamplePoint) :=
  rfl

instance instIsProbabilityMeasureSamplePoint : IsProbabilityMeasure samplePointMeasure := by
  rw [samplePointMeasure_eq_volume]
  infer_instance

instance instNullSingletonClassSamplePoint : NullSingletonClass samplePointMeasure := by
  rw [samplePointMeasure_eq_volume]
  infer_instance

theorem samplePointMeasure_real_univ : samplePointMeasure.real Set.univ = 1 := by
  simp [Measure.real]

/-- Real measure of `{ω ∈ [0, 1] | (ω : ℝ) ≤ p}` for `p ∈ [0, 1]`. -/
theorem samplePointMeasure_real_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    samplePointMeasure.real {ω : SamplePoint | (ω : ℝ) ≤ p} = p := by
  let q : SamplePoint := ⟨p, hp₀, hp₁⟩
  have hset : {ω : SamplePoint | (ω : ℝ) ≤ p} = Set.Iic q := by
    ext ω
    exact Subtype.mk_le_mk.symm
  rw [hset, samplePointMeasure_eq_volume, Measure.real, unitInterval.volume_Iic]
  exact ENNReal.toReal_ofReal hp₀

/-- Real measure of `{ω ∈ [0, 1] | p < (ω : ℝ)}` for `p ∈ [0, 1]`. -/
theorem samplePointMeasure_real_gt {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    samplePointMeasure.real {ω : SamplePoint | p < (ω : ℝ)} = 1 - p := by
  let q : SamplePoint := ⟨p, hp₀, hp₁⟩
  have hset : {ω : SamplePoint | p < (ω : ℝ)} = Set.Ioi q := by
    ext ω
    exact Subtype.mk_lt_mk.symm
  rw [hset, samplePointMeasure_eq_volume, Measure.real, unitInterval.volume_Ioi]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)

/-- Real measure of the half-open subinterval `{ω ∈ [0, 1] | a < (ω : ℝ) ∧ (ω : ℝ) ≤ b}`. -/
private theorem samplePointMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    samplePointMeasure.real {ω : SamplePoint | a < (ω : ℝ) ∧ (ω : ℝ) ≤ b} = b - a := by
  let qa : SamplePoint := ⟨a, ha, hab.trans hb⟩
  let qb : SamplePoint := ⟨b, ha.trans hab, hb⟩
  have hset : {ω : SamplePoint | a < (ω : ℝ) ∧ (ω : ℝ) ≤ b} = Set.Ioc qa qb := by
    ext ω
    rfl
  rw [hset, samplePointMeasure_eq_volume, Measure.real, unitInterval.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hab)

/-- Countable stream of independent uniform `[0, 1]` sample points driving behavioral moves. -/
abbrev SampleStream : Type := ℕ → SamplePoint

/-- Canonical infinite product probability measure on `SampleStream = ℕ → SamplePoint`. -/
noncomputable def sampleStreamMeasure : Measure SampleStream :=
  Measure.infinitePi (fun _ : ℕ ↦ samplePointMeasure)

theorem sampleStreamMeasure_def :
    sampleStreamMeasure = Measure.infinitePi (fun _ : ℕ ↦ samplePointMeasure) :=
  rfl

instance instIsProbabilityMeasureSampleStream : IsProbabilityMeasure sampleStreamMeasure := by
  rw [sampleStreamMeasure_def]
  infer_instance

theorem sampleStreamMeasure_real_univ : sampleStreamMeasure.real Set.univ = 1 := by
  simp [Measure.real]

/-- Finite cylinder factorization of `sampleStreamMeasure` over a `Finset ℕ` of coordinates. -/
theorem sampleStreamMeasure_pi {s : Finset ℕ} {S : ℕ → Set SamplePoint}
    (hS : ∀ k ∈ s, MeasurableSet (S k)) :
    sampleStreamMeasure (Set.pi (s : Set ℕ) S) = ∏ k ∈ s, samplePointMeasure (S k) := by
  rw [sampleStreamMeasure_def]
  exact Measure.infinitePi_pi (fun _ ↦ samplePointMeasure) hS

/-- Real-valued finite cylinder factorization of `sampleStreamMeasure`. -/
theorem sampleStreamMeasure_real_pi {s : Finset ℕ} {S : ℕ → Set SamplePoint}
    (hS : ∀ k ∈ s, MeasurableSet (S k)) :
    sampleStreamMeasure.real (Set.pi (s : Set ℕ) S) =
      ∏ k ∈ s, samplePointMeasure.real (S k) := by
  simp only [Measure.real, sampleStreamMeasure_pi hS, ENNReal.toReal_prod]

/-- Prefix cylinder factorization on the first `n` coordinates `0, ..., n - 1`. -/
theorem sampleStreamMeasure_prefixCylinder {n : ℕ} {S : Fin n → Set SamplePoint}
    (hS : ∀ k : Fin n, MeasurableSet (S k)) :
    sampleStreamMeasure {ω : SampleStream | ∀ k : Fin n, ω k.1 ∈ S k} =
      ∏ k : Fin n, samplePointMeasure (S k) := by
  let T : ℕ → Set SamplePoint := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Set.univ
  have hEq : {ω : SampleStream | ∀ k : Fin n, ω k.1 ∈ S k} =
      Set.pi (Finset.range n : Set ℕ) T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, T]
    constructor
    · intro h k hk
      split_ifs
      exact h ⟨k, hk⟩
    · intro h ⟨k, hk⟩
      have h' := h k hk
      split_ifs at h'
      exact h'
  have hT : ∀ k ∈ Finset.range n, MeasurableSet (T k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    dsimp [T]
    split_ifs
    exact hS ⟨k, hk⟩
  rw [hEq, sampleStreamMeasure_pi hT, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp [T]
  split_ifs with hk
  · rfl
  · exact False.elim (hk k.2)

/-- Real-valued prefix cylinder factorization on the first `n` coordinates `0, ..., n - 1`. -/
theorem sampleStreamMeasure_real_prefixCylinder {n : ℕ} {S : Fin n → Set SamplePoint}
    (hS : ∀ k : Fin n, MeasurableSet (S k)) :
    sampleStreamMeasure.real {ω : SampleStream | ∀ k : Fin n, ω k.1 ∈ S k} =
      ∏ k : Fin n, samplePointMeasure.real (S k) := by
  simp only [Measure.real, sampleStreamMeasure_prefixCylinder hS, ENNReal.toReal_prod]

/-- Single-coordinate marginal identity for `sampleStreamMeasure.real`. -/
theorem sampleStreamMeasure_real_coord (k : ℕ) {S : Set SamplePoint} (hS : MeasurableSet S) :
    sampleStreamMeasure.real {ω : SampleStream | ω k ∈ S} = samplePointMeasure.real S := by
  have hEq : {ω : SampleStream | ω k ∈ S} = Set.pi ({k} : Finset ℕ) (fun _ ↦ S) := by
    ext ω
    simp
  rw [hEq, sampleStreamMeasure_real_pi (fun _ _ ↦ hS), Finset.prod_singleton]

/-! ### Request-Answer Games and Deterministic Online Algorithms -/

/-- A request-answer game `(ℐ, 𝒟, f)` consisting of a set `instances` of valid finite request
sequences and a real-valued `payoff` function that the online algorithm seeks to minimize. -/
structure RequestAnswerGame (Req Dec : Type*) where
  /-- Valid finite sequences of requests that the adversary may present. -/
  instances : Set (List Req)
  /-- Payoff `f(I, D)` assigned to request sequence `I` and decision sequence `D`. -/
  payoff : List Req → List Dec → ℝ

namespace RequestAnswerGame

/-- Domain `F = {(I, D) | I ∈ ℐ ∧ |D| = |I|}` of valid instance-decision pairs. -/
def ValidPair {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (I : List Req) (D : List Dec) : Prop :=
  I ∈ G.instances ∧ D.length = I.length

@[simp, grind =]
theorem validPair_iff {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (I : List Req) (D : List Dec) :
    G.ValidPair I D ↔ I ∈ G.instances ∧ D.length = I.length :=
  Iff.rfl

/-- Restriction of a request-answer game to a subset `S` of request sequences with the same
payoff function. -/
def restrict {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (S : Set (List Req)) : RequestAnswerGame Req Dec where
  instances := S
  payoff := G.payoff

@[simp, grind =]
theorem restrict_instances {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (S : Set (List Req)) : (G.restrict S).instances = S :=
  rfl

@[simp, grind =]
theorem restrict_payoff {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (S : Set (List Req)) : (G.restrict S).payoff = G.payoff :=
  rfl

end RequestAnswerGame

/-- A causal deterministic online algorithm: at each arriving request `r`, its decision `step`
depends solely on the prefix of previously revealed requests `I_prev`, previous decisions `D_prev`,
and the current request `r`. -/
structure DetOnlineAlg (Req Dec : Type*) where
  /-- Causal step function `(I_prev, D_prev, r) ↦ d`. -/
  step : List Req → List Dec → Req → Dec

namespace DetOnlineAlg

/-- Sequential execution of a deterministic online algorithm from an accumulated history
`(I_prev, D_prev)`. -/
def runFrom {Req Dec : Type*} (A : DetOnlineAlg Req Dec) :
    List Req → List Dec → List Req → List Dec
  | _, _, [] => []
  | I_prev, D_prev, r :: rest =>
    let d := A.step I_prev D_prev r
    d :: A.runFrom (I_prev ++ [r]) (D_prev ++ [d]) rest

@[simp, grind =]
theorem runFrom_nil {Req Dec : Type*} (A : DetOnlineAlg Req Dec)
    (I_prev : List Req) (D_prev : List Dec) :
    A.runFrom I_prev D_prev [] = [] :=
  rfl

@[simp, grind =]
theorem runFrom_cons {Req Dec : Type*} (A : DetOnlineAlg Req Dec)
    (I_prev : List Req) (D_prev : List Dec) (r : Req) (rest : List Req) :
    A.runFrom I_prev D_prev (r :: rest) =
      let d := A.step I_prev D_prev r
      d :: A.runFrom (I_prev ++ [r]) (D_prev ++ [d]) rest :=
  rfl

@[simp, grind =]
theorem runFrom_length {Req Dec : Type*} (A : DetOnlineAlg Req Dec) :
    ∀ (I_prev : List Req) (D_prev : List Dec) (I : List Req),
      (A.runFrom I_prev D_prev I).length = I.length
  | _, _, [] => rfl
  | I_prev, D_prev, r :: rest => by
    simp [runFrom_cons, runFrom_length]

theorem runFrom_append {Req Dec : Type*} (A : DetOnlineAlg Req Dec) :
    ∀ (I_prev : List Req) (D_prev : List Dec) (I₁ I₂ : List Req),
      A.runFrom I_prev D_prev (I₁ ++ I₂) =
        A.runFrom I_prev D_prev I₁ ++
          A.runFrom (I_prev ++ I₁) (D_prev ++ A.runFrom I_prev D_prev I₁) I₂
  | _, _, [], _ => by simp
  | I_prev, D_prev, r :: rest, I₂ => by
    simp only [List.cons_append, runFrom_cons]
    rw [runFrom_append]
    simp [List.append_assoc]

/-- Full online decision sequence `A(I)` produced by deterministic algorithm `A` on input `I`. -/
def run {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req) : List Dec :=
  A.runFrom [] [] I

theorem run_def {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req) :
    A.run I = A.runFrom [] [] I :=
  rfl

@[simp, grind =]
theorem run_nil {Req Dec : Type*} (A : DetOnlineAlg Req Dec) : A.run [] = [] :=
  rfl

@[simp, grind =]
theorem run_singleton {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (r : Req) :
    A.run [r] = [A.step [] [] r] :=
  rfl

theorem run_append {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I₁ I₂ : List Req) :
    A.run (I₁ ++ I₂) = A.run I₁ ++ A.runFrom I₁ (A.run I₁) I₂ := by
  simpa [run_def] using A.runFrom_append [] [] I₁ I₂

@[simp, grind =]
theorem run_concat {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req) (r : Req) :
    A.run (I ++ [r]) = A.run I ++ [A.step I (A.run I) r] := by
  rw [run_append]
  rfl

@[simp, grind =]
theorem run_length {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req) :
    (A.run I).length = I.length :=
  A.runFrom_length [] [] I

/-- Prefix causality: decisions on the first `I₁.length` items do not depend on future items. -/
theorem run_take_append {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I₁ I₂ : List Req) :
    (A.run (I₁ ++ I₂)).take I₁.length = A.run I₁ := by
  rw [run_append, List.take_left' (A.run_length I₁)]

@[simp, grind =]
theorem run_take {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req) (k : ℕ) :
    (A.run I).take k = A.run (I.take k) := by
  rcases le_or_gt k I.length with hk | hk
  · have hEq := A.run_take_append (I.take k) (I.drop k)
    have hlen : (I.take k).length = k := List.length_take_of_le hk
    rw [List.take_append_drop, hlen] at hEq
    exact hEq
  · rw [List.take_of_length_le (by rw [run_length]; exact hk.le),
      List.take_of_length_le hk.le]

/-- At step `k < I.length`, `(A.run I)[k]` is computed from `(I.take k, (A.run I).take k, I[k])`. -/
theorem getElem_run {Req Dec : Type*} (A : DetOnlineAlg Req Dec) (I : List Req)
    (k : ℕ) (hk : k < I.length) :
    (A.run I)[k]'(by rw [run_length]; exact hk) =
      A.step (I.take k) ((A.run I).take k) I[k] := by
  have hsplit : I.take (k + 1) = I.take k ++ [I[k]] := List.take_succ_eq_append_getElem hk
  have htake : (A.run I).take (k + 1) =
      A.run (I.take k) ++ [A.step (I.take k) (A.run (I.take k)) I[k]] := by
    rw [run_take, hsplit, run_concat]
  have hlenk : (A.run (I.take k)).length = k := by
    rw [run_length, List.length_take_of_le hk.le]
  have hget : (A.run I)[k]'(by rw [run_length]; exact hk) =
      ((A.run I).take (k + 1))[k]'(by
        rw [List.length_take_of_le (by rw [run_length]; exact Nat.succ_le_of_lt hk)]
        exact Nat.lt_succ_self k) :=
    List.getElem_take.symm
  rw [hget]
  have hget' : ((A.run I).take (k + 1))[k]'(by
      rw [List.length_take_of_le (by rw [run_length]; exact Nat.succ_le_of_lt hk)]
      exact Nat.lt_succ_self k) =
      (A.run (I.take k) ++ [A.step (I.take k) (A.run (I.take k)) I[k]])[k]'(by
        rw [List.length_append, hlenk]
        simp) := by
    congr 1
  rw [hget', List.getElem_append_right (by rw [hlenk])]
  simp [hlenk, run_take]

end DetOnlineAlg

/-! ### Behavioral Strategies and Behavioral Online Algorithms -/

/-- General behavioral strategy `(b_i)_{i ∈ ℕ}` in the sense of Aumann: each `b_i : X_i × Ω_i → Y_i`
is a measurable transformation from the pre-move information space `X_i` and move sample space `Ω_i`
into the move decision space `Y_i`. -/
structure GeneralBehavioralStrategy (X Ω Y : ℕ → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Y i)] where
  /-- Measurable move rule `b_i : X_i × Ω_i → Y_i` at step `i`. -/
  step : ∀ i : ℕ, X i × Ω i → Y i
  /-- Joint measurability of each step transformation `b_i`. -/
  measurable_step : ∀ i : ℕ, Measurable (step i)

namespace GeneralBehavioralStrategy

/-- Action random variable `ω ↦ b_i(x, ω)` induced by fixing information state `x : X i`. -/
def actionRV {X Ω Y : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Y i)]
    (b : GeneralBehavioralStrategy X Ω Y) (i : ℕ) (x : X i) : Ω i → Y i :=
  fun ω ↦ b.step i (x, ω)

@[simp, grind =]
theorem actionRV_apply {X Ω Y : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Y i)]
    (b : GeneralBehavioralStrategy X Ω Y) (i : ℕ) (x : X i) (ω : Ω i) :
    b.actionRV i x ω = b.step i (x, ω) :=
  rfl

theorem measurable_actionRV {X Ω Y : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Y i)]
    (b : GeneralBehavioralStrategy X Ω Y) (i : ℕ) (x : X i) :
    Measurable (b.actionRV i x) :=
  (b.measurable_step i).comp (measurable_const.prodMk measurable_id)

end GeneralBehavioralStrategy

/-- Information state `X_i = Req^{i+1} × Dec^i` visible to an online algorithm right before its
`(i + 1)`-th move: the `i + 1` requests revealed so far together with the `i` decisions already
taken. -/
abbrev StepHistory (Req Dec : Type*) (i : ℕ) : Type _ :=
  (Fin (i + 1) → Req) × (Fin i → Dec)

namespace StepHistory

/-- List of the first `i` requests from `StepHistory Req Dec i`. -/
def prevReqs {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) : List Req :=
  List.ofFn (fun j : Fin i ↦ h.1 j.castSucc)

theorem prevReqs_def {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) :
    h.prevReqs = List.ofFn (fun j : Fin i ↦ h.1 j.castSucc) :=
  rfl

/-- List of the previous `i` decisions from `StepHistory Req Dec i`. -/
def prevDecs {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) : List Dec :=
  List.ofFn h.2

theorem prevDecs_def {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) :
    h.prevDecs = List.ofFn h.2 :=
  rfl

/-- Current `(i + 1)`-th arriving request from `StepHistory Req Dec i`. -/
def currReq {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) : Req :=
  h.1 (Fin.last i)

theorem currReq_def {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) :
    h.currReq = h.1 (Fin.last i) :=
  rfl

@[simp, grind =]
theorem prevReqs_length {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) :
    h.prevReqs.length = i := by
  simp [prevReqs]

@[simp, grind =]
theorem prevDecs_length {Req Dec : Type*} {i : ℕ} (h : StepHistory Req Dec i) :
    h.prevDecs.length = i := by
  simp [prevDecs]

end StepHistory

/-- A behavioral randomized online algorithm on request space `Req` and decision space `Dec`:
a sequence of jointly Borel-measurable decision functions
`step i : StepHistory Req Dec i × SamplePoint → Dec` driven by copies of `[0, 1]`. -/
structure BehavioralOnlineAlg (Req Dec : Type*)
    [MeasurableSpace Req] [MeasurableSpace Dec] where
  /-- Measurable randomized decision rule at `0`-indexed move `i`. -/
  step : ∀ i : ℕ, StepHistory Req Dec i × SamplePoint → Dec
  /-- Joint measurability of `step i` with respect to the product measurable space. -/
  measurable_step : ∀ i : ℕ, Measurable (step i)

/-- Request prefix tuple `(I_prev ++ [r]) : Fin (I_prev.length + 1) → Req` for constructing
deterministic histories. -/
def mkReqPrefix {Req : Type*} (I_prev : List Req) (r : Req) :
    Fin (I_prev.length + 1) → Req :=
  fun j ↦ if hj : j.1 < I_prev.length then I_prev[j.1] else r

/-- History tuple `(I|_{0..k}, D|_{0..k-1}) : StepHistory Req Dec k` extracted at index `k` from
full sequences `I` and `D` of equal length. -/
def stepHistoryAt {Req Dec : Type*} (I : List Req) (D : List Dec) (_ : D.length = I.length)
    (k : Fin I.length) : StepHistory Req Dec k.1 :=
  (fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega),
   fun j : Fin k.1 ↦ D[j.1]'(by omega))

/-- History tuple at index `k` when decisions are given as `D : Fin I.length → Dec`. -/
def stepHistoryOfFn {Req Dec : Type*} (I : List Req) (D : Fin I.length → Dec)
    (k : Fin I.length) : StepHistory Req Dec k.1 :=
  (fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega),
   fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩)

theorem stepHistoryOfFn_def {Req Dec : Type*} (I : List Req) (D : Fin I.length → Dec)
    (k : Fin I.length) :
    stepHistoryOfFn I D k =
      (fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega),
       fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem stepHistoryAt_ofFn {Req Dec : Type*} (I : List Req) (D : Fin I.length → Dec)
    (k : Fin I.length) :
    stepHistoryAt I (List.ofFn D) List.length_ofFn k = stepHistoryOfFn I D k := by
  ext j <;> simp [stepHistoryAt, stepHistoryOfFn]

namespace BehavioralOnlineAlg

section General

variable {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]

/-- Canonical view of a `BehavioralOnlineAlg` as a `GeneralBehavioralStrategy`. -/
def toGeneralBehavioralStrategy (A : BehavioralOnlineAlg Req Dec) :
    GeneralBehavioralStrategy (StepHistory Req Dec) (fun _ ↦ SamplePoint) (fun _ ↦ Dec) where
  step := A.step
  measurable_step := A.measurable_step

/-- Slice measurability of `ω ↦ A.step i (h, ω)` for any fixed step history `h`. -/
theorem measurable_step_omega (A : BehavioralOnlineAlg Req Dec) (i : ℕ)
    (h : StepHistory Req Dec i) :
    Measurable (fun ω : SamplePoint ↦ A.step i (h, ω)) :=
  (A.measurable_step i).comp (measurable_const.prodMk measurable_id)

/-- Probability `ℙ_{ω ∈ [0, 1]}(A_i(h, ω) = d)` of choosing decision `d` at move `i` given
history `h`. -/
noncomputable def stepProb
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) : ℝ :=
  samplePointMeasure.real {ω : SamplePoint | A.step i (h, ω) = d}

theorem stepProb_def
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) :
    A.stepProb i h d = samplePointMeasure.real {ω : SamplePoint | A.step i (h, ω) = d} :=
  rfl

theorem measurableSet_step_eq [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) :
    MeasurableSet {ω : SamplePoint | A.step i (h, ω) = d} :=
  (A.measurable_step_omega i h) (measurableSet_singleton d)

theorem stepProb_nonneg
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) :
    0 ≤ A.stepProb i h d :=
  measureReal_nonneg

theorem stepProb_le_one
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) :
    A.stepProb i h d ≤ 1 := by
  simp [stepProb_def]

@[simp, grind =]
theorem sum_stepProb_eq_one [Fintype Dec] [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (i : ℕ) (h : StepHistory Req Dec i) :
    ∑ d : Dec, A.stepProb i h d = 1 := by
  have hdisj :
      Pairwise (fun d₁ d₂ : Dec ↦
        Disjoint {ω : SamplePoint | A.step i (h, ω) = d₁}
          {ω : SamplePoint | A.step i (h, ω) = d₂}) := by
    intro d₁ d₂ hd
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hd (h₁.symm.trans h₂)
  have hunion : (⋃ d : Dec, {ω : SamplePoint | A.step i (h, ω) = d}) = Set.univ := by
    ext ω
    simp
  simp only [stepProb_def]
  rw [← measureReal_iUnion_fintype hdisj (A.measurableSet_step_eq i h), hunion,
    samplePointMeasure_real_univ]

/-- Inductive trajectory `A.runFrom ω I_prev D_prev hlen I` of behavioral algorithm `A` on
remaining requests `I` given matching-length prefix history `(I_prev, D_prev)`. -/
def runFrom (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream) :
    (I_prev : List Req) → (D_prev : List Dec) → D_prev.length = I_prev.length →
      List Req → List Dec
  | _, _, _, [] => []
  | I_prev, D_prev, hlen, r :: rest =>
    let decPrev : Fin I_prev.length → Dec := fun j ↦ D_prev[j.1]'(by omega)
    let d := A.step I_prev.length ((mkReqPrefix I_prev r, decPrev), ω I_prev.length)
    d :: A.runFrom ω (I_prev ++ [r]) (D_prev ++ [d]) (by simp [hlen]) rest

@[simp, grind =]
theorem runFrom_nil (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream)
    (I_prev : List Req) (D_prev : List Dec) (hlen : D_prev.length = I_prev.length) :
    A.runFrom ω I_prev D_prev hlen [] = [] :=
  rfl

@[simp, grind =]
theorem runFrom_cons (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream)
    (I_prev : List Req) (D_prev : List Dec) (hlen : D_prev.length = I_prev.length)
    (r : Req) (rest : List Req) :
    A.runFrom ω I_prev D_prev hlen (r :: rest) =
      let decPrev : Fin I_prev.length → Dec := fun j ↦ D_prev[j.1]'(by omega)
      let d := A.step I_prev.length ((mkReqPrefix I_prev r, decPrev), ω I_prev.length)
      d :: A.runFrom ω (I_prev ++ [r]) (D_prev ++ [d]) (by simp [hlen]) rest :=
  rfl

/-- Trajectory `A(I)(ω)` of behavioral online algorithm `A` on request sequence `I` and sample
stream `ω`. -/
def run (A : BehavioralOnlineAlg Req Dec) (I : List Req) (ω : SampleStream) : List Dec :=
  A.runFrom ω [] [] rfl I

theorem run_def (A : BehavioralOnlineAlg Req Dec) (I : List Req) (ω : SampleStream) :
    A.run I ω = A.runFrom ω [] [] rfl I :=
  rfl

@[simp, grind =]
theorem runFrom_length (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream) :
    ∀ (I_prev : List Req) (D_prev : List Dec) (hlen : D_prev.length = I_prev.length)
      (I : List Req), (A.runFrom ω I_prev D_prev hlen I).length = I.length
  | _, _, _, [] => rfl
  | I_prev, D_prev, hlen, _ :: rest => by
    simp [runFrom, runFrom_length]

@[simp, grind =]
theorem run_length (A : BehavioralOnlineAlg Req Dec) (I : List Req) (ω : SampleStream) :
    (A.run I ω).length = I.length :=
  A.runFrom_length ω [] [] rfl I

/-- Fixing a sample stream `ω : SampleStream` turns any behavioral online algorithm `A` into a
causal deterministic online algorithm `A.toDetAt ω` agreeing with `A.run I ω` on every `I`. -/
def toDetAt (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream) : DetOnlineAlg Req Dec where
  step I_prev D_prev r :=
    if hlen : D_prev.length = I_prev.length then
      let decPrev : Fin I_prev.length → Dec := fun j ↦ D_prev[j.1]'(by omega)
      A.step I_prev.length ((mkReqPrefix I_prev r, decPrev), ω I_prev.length)
    else
      let D_replay := A.run I_prev ω
      let hreplay : D_replay.length = I_prev.length := A.run_length I_prev ω
      let decPrev : Fin I_prev.length → Dec := fun j ↦ D_replay[j.1]'(by omega)
      A.step I_prev.length ((mkReqPrefix I_prev r, decPrev), ω I_prev.length)

@[simp, grind =]
theorem toDetAt_run (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream) (I : List Req) :
    (A.toDetAt ω).run I = A.run I ω := by
  have hrunFrom : ∀ (I_prev : List Req) (D_prev : List Dec)
      (hlen : D_prev.length = I_prev.length) (J : List Req),
      (A.toDetAt ω).runFrom I_prev D_prev J = A.runFrom ω I_prev D_prev hlen J := by
    intro I_prev D_prev hlen J
    induction J generalizing I_prev D_prev with
    | nil => rfl
    | cons r rest ih =>
      simp only [DetOnlineAlg.runFrom_cons, runFrom]
      have hstep : (A.toDetAt ω).step I_prev D_prev r =
          A.step I_prev.length
            ((mkReqPrefix I_prev r, fun j ↦ D_prev[j.1]'(by omega)), ω I_prev.length) := by
        dsimp [toDetAt]
        rw [dite_eq_left hlen]
      rw [hstep, ih (I_prev ++ [r]) _ (by simp [hlen])]
  exact hrunFrom [] [] rfl I

@[simp, grind =]
theorem run_nil (A : BehavioralOnlineAlg Req Dec) (ω : SampleStream) :
    A.run [] ω = [] :=
  rfl

theorem run_take_append (A : BehavioralOnlineAlg Req Dec) (I₁ I₂ : List Req) (ω : SampleStream) :
    (A.run (I₁ ++ I₂) ω).take I₁.length = A.run I₁ ω := by
  rw [← A.toDetAt_run ω (I₁ ++ I₂), ← A.toDetAt_run ω I₁]
  exact (A.toDetAt ω).run_take_append I₁ I₂

@[simp, grind =]
theorem run_take (A : BehavioralOnlineAlg Req Dec) (I : List Req) (k : ℕ) (ω : SampleStream) :
    (A.run I ω).take k = A.run (I.take k) ω := by
  rw [← A.toDetAt_run ω I, ← A.toDetAt_run ω (I.take k)]
  exact (A.toDetAt ω).run_take I k

/-- Stepwise evaluation formula for `(A.run I ω)[k]`. -/
theorem getElem_run (A : BehavioralOnlineAlg Req Dec) (I : List Req) (ω : SampleStream)
    (k : ℕ) (hk : k < I.length) :
    (A.run I ω)[k]'(by rw [run_length]; exact hk) =
      A.step k (stepHistoryAt I (A.run I ω) (A.run_length I ω) ⟨k, hk⟩, ω k) := by
  have hdet := DetOnlineAlg.getElem_run (A.toDetAt ω) I k hk
  simp only [toDetAt_run] at hdet
  rw [hdet]
  have hlenI : (I.take k).length = k := List.length_take_of_le hk.le
  have hlenD : ((A.run I ω).take k).length = (I.take k).length := by
    rw [run_take, run_length]
  have hstep : (A.toDetAt ω).step (I.take k) ((A.run I ω).take k) I[k] =
      A.step (I.take k).length
        ((mkReqPrefix (I.take k) I[k],
          fun j ↦ ((A.run I ω).take k)[j.1]'(by omega)),
         ω (I.take k).length) := by
    dsimp [toDetAt]
    rw [dite_eq_left hlenD]
  rw [hstep]
  have hcongr_step : ∀ (i₁ i₂ : ℕ) (hi : i₁ = i₂)
      (h₁ : StepHistory Req Dec i₁) (h₂ : StepHistory Req Dec i₂) (u₁ u₂ : SamplePoint),
      (∀ j : Fin (i₁ + 1), h₁.1 j = h₂.1 ⟨j.1, by omega⟩) →
      (∀ j : Fin i₁, h₁.2 j = h₂.2 ⟨j.1, by omega⟩) →
      u₁ = u₂ →
      A.step i₁ (h₁, u₁) = A.step i₂ (h₂, u₂) := by
    rintro i₁ _ rfl h₁ h₂ u₁ _ hr hd rfl
    congr 2
    ext j
    · exact hr j
    · exact hd j
  refine hcongr_step (I.take k).length k hlenI _ _ _ _ ?_ ?_ (by rw [hlenI])
  · intro j
    dsimp [mkReqPrefix, stepHistoryAt]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j.1 < k + 1)) with hj | hj
    · have hj' : j.1 < (I.take k).length := by omega
      rw [dite_eq_left hj']
      exact List.getElem_take
    · have hj' : ¬ j.1 < (I.take k).length := by omega
      rw [dite_eq_right hj']
      have hjk : j.1 = k := by omega
      simp [hjk]
  · intro j
    dsimp [stepHistoryAt]
    exact List.getElem_take

/-- Characterization of the trajectory event `A.run I ω = D` as simultaneous step conditions on
coordinates `0, ..., I.length - 1` of `ω`. -/
theorem run_eq_iff (A : BehavioralOnlineAlg Req Dec) (I : List Req) (D : List Dec)
    (hD : D.length = I.length) (ω : SampleStream) :
    A.run I ω = D ↔
      ∀ k : Fin I.length,
        A.step k.1 (stepHistoryAt I D hD k, ω k.1) = D[k.1]'(by omega) := by
  constructor
  · intro hrun k
    have hk := A.getElem_run I ω k.1 k.2
    have hcongr : (A.run I ω)[k.1]'(by rw [run_length]; exact k.2) = D[k.1]'(by omega) := by
      simp [hrun]
    rw [← hcongr, hk]
    congr 2
    ext j
    · rfl
    · simp [stepHistoryAt, hrun]
  · intro hsteps
    have hall : ∀ n (hn : n < I.length),
        (A.run I ω)[n]'(by rw [run_length]; exact hn) = D[n]'(by omega) := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rw [A.getElem_run I ω n hn]
        have hhist : stepHistoryAt I (A.run I ω) (A.run_length I ω) ⟨n, hn⟩ =
            stepHistoryAt I D hD ⟨n, hn⟩ := by
          ext j
          · rfl
          · dsimp [stepHistoryAt]
            exact ih j.1 j.2 (by omega)
        rw [hhist]
        exact hsteps ⟨n, hn⟩
    apply List.ext_getElem
    · rw [run_length, hD]
    · intro k hk₁ _
      have hk : k < I.length := by rw [← run_length A I ω]; exact hk₁
      exact hall k hk

/-- Measurability of the trajectory event `{ω | A.run I ω = D}`. -/
theorem measurableSet_run_eq [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (I : List Req) (D : List Dec) :
    MeasurableSet {ω : SampleStream | A.run I ω = D} := by
  by_cases hD : D.length = I.length
  · have hEq : {ω : SampleStream | A.run I ω = D} =
        ⋂ k : Fin I.length,
          (fun ω : SampleStream ↦ ω k.1) ⁻¹'
            {u : SamplePoint |
              A.step k.1 (stepHistoryAt I D hD k, u) = D[k.1]'(by omega)} := by
      ext ω
      simp [A.run_eq_iff I D hD ω]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact (measurable_pi_apply k.1) (A.measurableSet_step_eq k.1 _ _)
  · have hEmpty : {ω : SampleStream | A.run I ω = D} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hD (by rw [← h, run_length])
    rw [hEmpty]
    exact MeasurableSet.empty

/-- Exact trajectory probability factorization over independent move samples. -/
theorem sampleStreamMeasure_run_eq [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (I : List Req) (D : List Dec) (hD : D.length = I.length) :
    sampleStreamMeasure {ω : SampleStream | A.run I ω = D} =
      ∏ k : Fin I.length,
        samplePointMeasure
          {u : SamplePoint | A.step k.1 (stepHistoryAt I D hD k, u) = D[k.1]'(by omega)} := by
  have hEq : {ω : SampleStream | A.run I ω = D} =
      {ω : SampleStream | ∀ k : Fin I.length,
        ω k.1 ∈ {u : SamplePoint |
          A.step k.1 (stepHistoryAt I D hD k, u) = D[k.1]'(by omega)}} := by
    ext ω
    exact A.run_eq_iff I D hD ω
  rw [hEq]
  exact sampleStreamMeasure_prefixCylinder (fun k ↦ A.measurableSet_step_eq k.1 _ _)

/-- Real-valued exact path probability product formula:
`ℙ(A(I) = D) = ∏_{k < |I|} p_{k, (I|_{0..k}, D|_{0..k-1}), D_k}`. -/
theorem sampleStreamMeasure_real_run_eq [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (I : List Req) (D : List Dec) (hD : D.length = I.length) :
    sampleStreamMeasure.real {ω : SampleStream | A.run I ω = D} =
      ∏ k : Fin I.length, A.stepProb k.1 (stepHistoryAt I D hD k) (D[k.1]'(by omega)) := by
  simp only [Measure.real, A.sampleStreamMeasure_run_eq I D hD, ENNReal.toReal_prod, stepProb_def]

/-- Path probability product formula indexed by `D : Fin I.length → Dec`. -/
theorem sampleStreamMeasure_real_run_eq_ofFn [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (I : List Req) (D : Fin I.length → Dec) :
    sampleStreamMeasure.real {ω : SampleStream | A.run I ω = List.ofFn D} =
      ∏ k : Fin I.length, A.stepProb k.1 (stepHistoryOfFn I D k) (D k) := by
  have hlen : (List.ofFn D).length = I.length := List.length_ofFn
  rw [A.sampleStreamMeasure_real_run_eq I (List.ofFn D) hlen]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp

end General

end BehavioralOnlineAlg

/-! ### Deterministic Embedding, Categorical Sampler, and Two-Algorithm Mixtures -/

/-- Borel-measurable deterministic online algorithm embedded as a behavioral online algorithm that
ignores the random sample coordinate. -/
def DetOnlineAlg.toBehavioral {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]
    (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq)) :
    BehavioralOnlineAlg Req Dec where
  step _ p := A.step p.1.prevReqs p.1.prevDecs p.1.currReq
  measurable_step i := (hmeas i).comp measurable_fst

@[simp, grind =]
theorem DetOnlineAlg.toBehavioral_run {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq))
    (I : List Req) (ω : SampleStream) :
    (A.toBehavioral hmeas).run I ω = A.run I := by
  rw [← (A.toBehavioral hmeas).toDetAt_run ω I]
  have hrunFrom : ∀ (I_prev : List Req) (D_prev : List Dec) (J : List Req),
      I_prev.length = D_prev.length →
      ((A.toBehavioral hmeas).toDetAt ω).runFrom I_prev D_prev J = A.runFrom I_prev D_prev J := by
    intro I_prev D_prev J hlen
    induction J generalizing I_prev D_prev with
    | nil => rfl
    | cons r rest ih =>
      simp only [DetOnlineAlg.runFrom_cons]
      have hstep : ((A.toBehavioral hmeas).toDetAt ω).step I_prev D_prev r =
          A.step I_prev D_prev r := by
        dsimp [BehavioralOnlineAlg.toDetAt]
        rw [dite_eq_left hlen.symm]
        dsimp [DetOnlineAlg.toBehavioral, StepHistory.prevReqs, StepHistory.prevDecs,
          StepHistory.currReq, mkReqPrefix]
        have h1 : List.ofFn (fun j : Fin I_prev.length ↦
            if hj : j.1 < I_prev.length then I_prev[j.1] else r) = I_prev := by
          apply List.ext_getElem
          · simp
          · intro k _ hk₂
            simp only [List.getElem_ofFn]
            rw [dite_eq_left hk₂]
        have h2 : List.ofFn (fun j : Fin I_prev.length ↦
            D_prev[j.1]'(by omega)) = D_prev := by
          apply List.ext_getElem
          · simp [hlen]
          · intro k _ _
            simp
        have h3 : (if h : I_prev.length < I_prev.length then
            I_prev[I_prev.length] else r) = r :=
          dite_eq_right (Nat.lt_irrefl _)
        simpa [Fin.val_castSucc, Fin.val_last] using congrArg₂ (fun x y ↦ A.step x y _) h1 h2
      rw [hstep, ih (I_prev ++ [r]) (D_prev ++ [A.step I_prev D_prev r]) (by simp [hlen])]
  exact hrunFrom [] [] I rfl

/-- Stepwise categorical sampler on `Fin m` built by nested cumulative-threshold splits on `[0, 1]`.
For any `p : Fin m → ℝ` with `0 ≤ p` and `∑ d, p d = 1`, `sampleFin m p ω = d` holds with exact
Lebesgue measure `p d`. -/
noncomputable def sampleFinAux : (m : ℕ) → [NeZero m] → (Fin m → ℝ) → ℝ → SamplePoint → Fin m
  | 0, hm, _, _, _ => absurd rfl hm.out
  | 1, _, _, _, _ => 0
  | k + 2, _, p, acc, ω =>
    let acc' := acc + p 0
    if (ω : ℝ) ≤ acc' then 0
    else (sampleFinAux (k + 1) (fun j ↦ p j.succ) acc' ω).succ

/-- Categorical sampler `sampleFin m p : SamplePoint → Fin m`. -/
noncomputable def sampleFin (m : ℕ) [NeZero m] (p : Fin m → ℝ) (ω : SamplePoint) : Fin m :=
  sampleFinAux m p 0 ω

private theorem measurable_sampleFinAux_joint {α : Type*} [MeasurableSpace α] :
    ∀ (m : ℕ) [NeZero m] (p : α → Fin m → ℝ) (acc : α → ℝ),
      (∀ d : Fin m, Measurable (fun a ↦ p a d)) → Measurable acc →
      Measurable (fun q : α × SamplePoint ↦ sampleFinAux m (p q.1) (acc q.1) q.2)
  | 0, hm, _, _, _, _ => absurd rfl hm.out
  | 1, _, _, _, _, _ => measurable_const
  | k + 2, _, p, acc, hp, hacc => by
    have hacc' : Measurable (fun q : α × SamplePoint ↦ acc q.1 + p q.1 0) :=
      (hacc.comp measurable_fst).add ((hp 0).comp measurable_fst)
    have hcond : MeasurableSet
        {q : α × SamplePoint | (q.2 : ℝ) ≤ acc q.1 + p q.1 0} :=
      measurableSet_le (measurable_subtype_coe.comp measurable_snd) hacc'
    have hrec := measurable_sampleFinAux_joint (k + 1) (fun a j ↦ p a j.succ)
      (fun a ↦ acc a + p a 0) (fun j ↦ hp j.succ) (hacc.add (hp 0))
    have hsucc : Measurable (Fin.succ : Fin (k + 1) → Fin (k + 2)) := measurable_of_finite _
    exact Measurable.ite hcond measurable_const (hsucc.comp hrec)

/-- Joint measurability of `sampleFin` when the probability vector depends measurably on
parameter `a : α`. -/
theorem measurable_sampleFin_joint {α : Type*} [MeasurableSpace α] {m : ℕ} [NeZero m]
    (p : α → Fin m → ℝ) (hp : ∀ d : Fin m, Measurable (fun a ↦ p a d)) :
    Measurable (fun q : α × SamplePoint ↦ sampleFin m (p q.1) q.2) :=
  measurable_sampleFinAux_joint m p (fun _ ↦ 0) hp measurable_const

/-- Measurability of `sampleFin m p : SamplePoint → Fin m` for fixed weights `p`. -/
theorem measurable_sampleFin {m : ℕ} [NeZero m] (p : Fin m → ℝ) :
    Measurable (sampleFin m p) :=
  (measurable_sampleFin_joint (fun _ : Unit ↦ p) (fun _ ↦ measurable_const)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

private theorem sampleFinAux_gt_measureReal_eq :
    ∀ (m : ℕ) [NeZero m] (p : Fin m → ℝ) (acc : ℝ)
      (_ : 0 ≤ acc) (_ : ∀ j : Fin m, 0 ≤ p j) (_ : acc + ∑ j : Fin m, p j = 1)
      (d : Fin m),
      samplePointMeasure.real {ω : SamplePoint | acc < (ω : ℝ) ∧ sampleFinAux m p acc ω = d} = p d
  | 0, hm, _, _, _, _, _, _ => absurd rfl hm.out
  | 1, _, p, acc, hacc₀, hp₀, hsum, d => by
    have hd : d = 0 := Subsingleton.elim d 0
    subst hd
    have hacc₁ : acc ≤ 1 := by
      have h0 := hp₀ 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      linarith
    have hp_val : p 0 = 1 - acc := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      linarith
    have hset : {ω : SamplePoint | acc < (ω : ℝ) ∧ sampleFinAux 1 p acc ω = 0} =
        {ω : SamplePoint | acc < (ω : ℝ)} := by
      ext ω
      simp [sampleFinAux]
    rw [hset, samplePointMeasure_real_gt hacc₀ hacc₁, hp_val]
  | k + 2, _, p, acc, hacc₀, hp₀, hsum, d => by
    have hacc'₀ : 0 ≤ acc + p 0 := add_nonneg hacc₀ (hp₀ 0)
    have hsum' : acc + p 0 + ∑ j : Fin (k + 1), p j.succ = 1 := by
      rw [add_assoc, ← Fin.sum_univ_succ (fun j : Fin (k + 2) ↦ p j)]
      exact hsum
    have hacc'₁ : acc + p 0 ≤ 1 := by
      have hsucc_nonneg : 0 ≤ ∑ j : Fin (k + 1), p j.succ := Finset.sum_nonneg fun j _ ↦ hp₀ j.succ
      linarith
    cases d using Fin.cases with
    | zero =>
      have hset : {ω : SamplePoint | acc < (ω : ℝ) ∧ sampleFinAux (k + 2) p acc ω = 0} =
          {ω : SamplePoint | acc < (ω : ℝ) ∧ (ω : ℝ) ≤ acc + p 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, sampleFinAux]
        split_ifs with hle
        · simp [hle]
        · constructor
          · rintro ⟨_, hEq⟩
            exact False.elim (Fin.succ_ne_zero _ hEq)
          · rintro ⟨_, hbad⟩
            exact False.elim (hle hbad)
      rw [hset, samplePointMeasure_real_Ioc hacc₀ (le_add_of_nonneg_right (hp₀ 0)) hacc'₁]
      ring
    | succ d' =>
      have hset :
          {ω : SamplePoint | acc < (ω : ℝ) ∧ sampleFinAux (k + 2) p acc ω = d'.succ} =
            {ω : SamplePoint | acc + p 0 < (ω : ℝ) ∧
              sampleFinAux (k + 1) (fun j ↦ p j.succ) (acc + p 0) ω = d'} := by
        ext ω
        simp only [Set.mem_ofPred_eq, sampleFinAux]
        split_ifs with hle
        · constructor
          · rintro ⟨_, hEq⟩
            exact False.elim (Fin.succ_ne_zero _ hEq.symm)
          · rintro ⟨hlt, _⟩
            linarith
        · constructor
          · rintro ⟨_, hEq⟩
            exact ⟨lt_of_not_ge hle, Fin.succ_injective _ hEq⟩
          · rintro ⟨hlt, hEq⟩
            exact ⟨by linarith [hp₀ 0], by rw [hEq]⟩
      rw [hset]
      exact sampleFinAux_gt_measureReal_eq (k + 1) (fun j ↦ p j.succ) (acc + p 0) hacc'₀
        (fun j ↦ hp₀ j.succ) hsum' d'

/-- Exact categorical sampling law: when `0 ≤ p` and `∑ d, p d = 1`, `sampleFin m p` selects each
decision `d : Fin m` with exact probability `p d`. -/
theorem samplePointMeasure_real_sampleFin {m : ℕ} [NeZero m] (p : Fin m → ℝ)
    (hp₀ : ∀ j : Fin m, 0 ≤ p j) (hp₁ : ∑ j : Fin m, p j = 1) (d : Fin m) :
    samplePointMeasure.real {ω : SamplePoint | sampleFin m p ω = d} = p d := by
  have hgt := sampleFinAux_gt_measureReal_eq m p 0 le_rfl hp₀ (by linarith) d
  have hdisj :
      {ω : SamplePoint | sampleFin m p ω = d} =
        {ω : SamplePoint | (0 : ℝ) < (ω : ℝ) ∧ sampleFinAux m p 0 ω = d} ∪
          {ω : SamplePoint | (ω : ℝ) = 0 ∧ sampleFinAux m p 0 ω = d} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, sampleFin]
    constructor
    · intro hEq
      rcases lt_or_eq_of_le ω.2.1 with hpos | hzero
      · exact Or.inl ⟨hpos, hEq⟩
      · exact Or.inr ⟨hzero.symm, hEq⟩
    · rintro (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> exact hEq
  have hnull :
      samplePointMeasure.real {ω : SamplePoint | (ω : ℝ) = 0 ∧ sampleFinAux m p 0 ω = d} = 0 := by
    refine measureReal_mono_null (s₂ := {⟨0, le_rfl, zero_le_one⟩}) ?_ ?_ (by finiteness)
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      exact Subtype.ext hω.1
    · simp [Measure.real, measure_singleton]
  have hunion :
      samplePointMeasure.real {ω : SamplePoint | sampleFin m p ω = d} =
        samplePointMeasure.real
          {ω : SamplePoint | (0 : ℝ) < (ω : ℝ) ∧ sampleFinAux m p 0 ω = d} := by
    rw [hdisj]
    refine le_antisymm ?_ (measureReal_mono Set.subset_union_left (by finiteness))
    calc
      samplePointMeasure.real
          ({ω : SamplePoint | (0 : ℝ) < (ω : ℝ) ∧ sampleFinAux m p 0 ω = d} ∪
            {ω : SamplePoint | (ω : ℝ) = 0 ∧ sampleFinAux m p 0 ω = d})
        ≤ samplePointMeasure.real
            {ω : SamplePoint | (0 : ℝ) < (ω : ℝ) ∧ sampleFinAux m p 0 ω = d} +
          samplePointMeasure.real
            {ω : SamplePoint | (ω : ℝ) = 0 ∧ sampleFinAux m p 0 ω = d} :=
          measureReal_union_le _ _
      _ = samplePointMeasure.real
            {ω : SamplePoint | (0 : ℝ) < (ω : ℝ) ∧ sampleFinAux m p 0 ω = d} := by
          rw [hnull, add_zero]
  rw [hunion, hgt]

/-! ### Expected Payoff, Game Values, Restriction Monotonicity, and Yao's Lemma -/

namespace RequestAnswerGame

/-- Expected payoff `𝔼_{ω}[f(I, A(I)(ω))]` of behavioral online algorithm `A` on instance `I`. -/
noncomputable def expectedPayoff {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) (I : List Req) : ℝ :=
  ∫ ω, G.payoff I (A.run I ω) ∂sampleStreamMeasure

theorem expectedPayoff_def {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) (I : List Req) :
    G.expectedPayoff A I = ∫ ω, G.payoff I (A.run I ω) ∂sampleStreamMeasure :=
  rfl

@[simp, grind =]
theorem expectedPayoff_restrict {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (S : Set (List Req))
    (A : BehavioralOnlineAlg Req Dec) (I : List Req) :
    (G.restrict S).expectedPayoff A I = G.expectedPayoff A I :=
  rfl

/-- Expected payoff of a deterministic algorithm embedded into `BehavioralOnlineAlg`. -/
@[simp, grind =]
theorem expectedPayoff_toBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq))
    (I : List Req) :
    G.expectedPayoff (A.toBehavioral hmeas) I = G.payoff I (A.run I) := by
  simp [expectedPayoff_def]

/-- Pointwise finite-indicator expansion of `ω ↦ G.payoff I (A.run I ω)` over
`D : Fin I.length → Dec`. -/
theorem payoff_run_eq_sum_indicator {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Fintype Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec)
    (I : List Req) (ω : SampleStream) :
    G.payoff I (A.run I ω) =
      ∑ D : Fin I.length → Dec,
        ({ω' : SampleStream | A.run I ω' = List.ofFn D}).indicator
          (fun _ ↦ G.payoff I (List.ofFn D)) ω := by
  classical
  let d₀ : Fin I.length → Dec := fun k ↦ (A.run I ω)[k.1]'(by rw [A.run_length]; exact k.2)
  have hd₀ : A.run I ω = List.ofFn d₀ := by
    apply List.ext_getElem
    · simp [A.run_length]
    · intro k _ _
      simp [d₀]
  rw [Finset.sum_eq_single d₀]
  · simp [Set.indicator_of_mem, hd₀]
  · intro D _ hD
    have hnot : ω ∉ {ω' : SampleStream | A.run I ω' = List.ofFn D} := by
      simp only [Set.mem_ofPred_eq]
      intro hEq
      apply hD
      funext k
      have h := congrArg (fun l ↦ l[k.1]?) hEq
      have h' : (A.run I ω)[k.1]? = (List.ofFn D)[k.1]? := h
      rw [hd₀, List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left k.2, dite_eq_left k.2] at h'
      exact (Option.some.inj h').symm
    exact Set.indicator_of_notMem hnot _
  · intro habs
    exact False.elim (habs (Finset.mem_univ d₀))

/-- For finite measurable decision spaces, `ω ↦ G.payoff I (A.run I ω)` is always integrable on
`sampleStreamMeasure`. -/
theorem integrable_payoff_run {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [MeasurableSingletonClass Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) (I : List Req) :
    Integrable (fun ω ↦ G.payoff I (A.run I ω)) sampleStreamMeasure := by
  let _ : Fintype Dec := Fintype.ofFinite Dec
  have hfun : (fun ω ↦ G.payoff I (A.run I ω)) =
      fun ω ↦ ∑ D : Fin I.length → Dec,
        ({ω' : SampleStream | A.run I ω' = List.ofFn D}).indicator
          (fun _ ↦ G.payoff I (List.ofFn D)) ω := by
    funext ω
    exact G.payoff_run_eq_sum_indicator A I ω
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun D _ ↦ ?_
  exact (integrable_const (G.payoff I (List.ofFn D))).indicator
    (A.measurableSet_run_eq I (List.ofFn D))

/-- Exact multilinear product-sum expansion of expected payoff:
`𝔼[f(I, A(I))] = ∑_{D ∈ Dec^{|I|}} (∏_{k < |I|} p_{k, (I|_{0..k}, D|_{0..k-1}), D_k}) * f(I, D)`. -/
theorem expectedPayoff_eq_sum_prod {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Fintype Dec] [MeasurableSingletonClass Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) (I : List Req) :
    G.expectedPayoff A I =
      ∑ D : Fin I.length → Dec,
        (∏ k : Fin I.length, A.stepProb k.1 (stepHistoryOfFn I D k) (D k)) *
          G.payoff I (List.ofFn D) := by
  have hfun : (fun ω ↦ G.payoff I (A.run I ω)) =
      fun ω ↦ ∑ D : Fin I.length → Dec,
        ({ω' : SampleStream | A.run I ω' = List.ofFn D}).indicator
          (fun _ ↦ G.payoff I (List.ofFn D)) ω := by
    funext ω
    exact G.payoff_run_eq_sum_indicator A I ω
  rw [expectedPayoff_def, hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [integral_indicator (A.measurableSet_run_eq I (List.ofFn D)), setIntegral_const,
      smul_eq_mul, A.sampleStreamMeasure_real_run_eq_ofFn I D]
  · intro D _
    exact (integrable_const (G.payoff I (List.ofFn D))).indicator
      (A.measurableSet_run_eq I (List.ofFn D))

/-- Deterministic worst-case payoff `sup_{I ∈ ℐ} f(I, A(I))`. -/
noncomputable def detWorstCase {Req Dec : Type*}
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec) : ℝ :=
  sSup ((fun I ↦ G.payoff I (A.run I)) '' G.instances)

/-- Deterministic minimax game value `v^*_{det} = inf_{A ∈ 𝒜_{det}} sup_{I ∈ ℐ} f(I, A(I))`. -/
noncomputable def detGameValue {Req Dec : Type*} (G : RequestAnswerGame Req Dec) : ℝ :=
  sInf (Set.range G.detWorstCase)

theorem detGameValue_def {Req Dec : Type*} (G : RequestAnswerGame Req Dec) :
    G.detGameValue = sInf (Set.range G.detWorstCase) :=
  rfl

/-- Competitiveness predicate for deterministic online algorithms: `∀ I ∈ ℐ, f(I, A(I)) ≤ c`. -/
def IsCompetitiveDet {Req Dec : Type*}
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec) (c : ℝ) : Prop :=
  ∀ I ∈ G.instances, G.payoff I (A.run I) ≤ c

/-- Randomized worst-case expected payoff `sup_{I ∈ ℐ} 𝔼[f(I, A(I))]`. -/
noncomputable def randWorstCase {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) : ℝ :=
  sSup ((fun I ↦ G.expectedPayoff A I) '' G.instances)

/-- Randomized minimax game value `v^*_{rand} = inf_{A ∈ 𝒜_{rand}} sup_{I ∈ ℐ} 𝔼[f(I, A(I))]`. -/
noncomputable def randGameValue {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) : ℝ :=
  sInf (Set.range G.randWorstCase)

/-- Competitiveness predicate for behavioral randomized online algorithms:
`∀ I ∈ ℐ, 𝔼[f(I, A(I))] ≤ c`. -/
def IsCompetitiveRand {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) (c : ℝ) : Prop :=
  ∀ I ∈ G.instances, G.expectedPayoff A I ≤ c

/-- Every `c`-competitive deterministic online algorithm on a nonempty game satisfies
`detWorstCase ≤ c`. -/
theorem detWorstCase_le {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (A : DetOnlineAlg Req Dec) {c : ℝ} (hne : G.instances.Nonempty)
    (hc : G.IsCompetitiveDet A c) : G.detWorstCase A ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨I, hI, rfl⟩
  exact hc I hI

/-- Upper bound `G.detGameValue ≤ G.detWorstCase A` whenever deterministic worst-case payoffs
are bounded below. -/
theorem detGameValue_le_detWorstCase {Req Dec : Type*} (G : RequestAnswerGame Req Dec)
    (A : DetOnlineAlg Req Dec) (hbdd : BddBelow (Set.range G.detWorstCase)) :
    G.detGameValue ≤ G.detWorstCase A :=
  csInf_le hbdd ⟨A, rfl⟩

/-- Lower bound `v ≤ G.detGameValue` if every deterministic online algorithm incurs at least
`v` on some valid instance. -/
theorem le_detGameValue {Req Dec : Type*} (G : RequestAnswerGame Req Dec) [Nonempty Dec]
    {v : ℝ}
    (hbdd : ∀ A : DetOnlineAlg Req Dec,
      BddAbove ((fun I ↦ G.payoff I (A.run I)) '' G.instances))
    (hlb : ∀ A : DetOnlineAlg Req Dec, ∃ I ∈ G.instances, v ≤ G.payoff I (A.run I)) :
    v ≤ G.detGameValue := by
  let A₀ : DetOnlineAlg Req Dec := ⟨fun _ _ _ ↦ Classical.arbitrary Dec⟩
  refine le_csInf ⟨G.detWorstCase A₀, A₀, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨I, hI, hle⟩ := hlb A
  exact hle.trans (le_csSup (hbdd A) ⟨I, hI, rfl⟩)

/-- Every `c`-competitive behavioral algorithm on a nonempty game satisfies `randWorstCase ≤ c`. -/
theorem randWorstCase_le {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec) {c : ℝ}
    (hne : G.instances.Nonempty) (hc : G.IsCompetitiveRand A c) :
    G.randWorstCase A ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨I, hI, rfl⟩
  exact hc I hI

/-- Upper bound `G.randGameValue ≤ G.randWorstCase A` whenever randomized worst-case payoffs
are bounded below. -/
theorem randGameValue_le_randWorstCase {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec)
    (hbdd : BddBelow (Set.range G.randWorstCase)) :
    G.randGameValue ≤ G.randWorstCase A :=
  csInf_le hbdd ⟨A, rfl⟩

/-- Lower bound `v ≤ G.randGameValue` if every behavioral algorithm incurs expected payoff at
least `v` on some valid instance. -/
theorem le_randGameValue {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Nonempty Dec]
    (G : RequestAnswerGame Req Dec) {v : ℝ}
    (hbdd : ∀ A : BehavioralOnlineAlg Req Dec,
      BddAbove ((fun I ↦ G.expectedPayoff A I) '' G.instances))
    (hlb : ∀ A : BehavioralOnlineAlg Req Dec, ∃ I ∈ G.instances, v ≤ G.expectedPayoff A I) :
    v ≤ G.randGameValue := by
  let A₀ : BehavioralOnlineAlg Req Dec :=
    ⟨fun _ _ ↦ Classical.arbitrary Dec, fun _ ↦ measurable_const⟩
  refine le_csInf ⟨G.randWorstCase A₀, A₀, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨I, hI, hle⟩ := hlb A
  exact hle.trans (le_csSup (hbdd A) ⟨I, hI, rfl⟩)

/-- Restriction monotonicity for randomized worst-case payoff: restricting instances to
`S ⊆ G.instances` can only decrease `randWorstCase`. -/
theorem randWorstCase_restrict_le {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) {S : Set (List Req)}
    (hne : S.Nonempty) (hsub : S ⊆ G.instances)
    (A : BehavioralOnlineAlg Req Dec)
    (hbdd : BddAbove ((fun I ↦ G.expectedPayoff A I) '' G.instances)) :
    (G.restrict S).randWorstCase A ≤ G.randWorstCase A :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

/-- Restriction monotonicity for randomized game value: if `S ⊆ G.instances`, then the minimax
value of `G.restrict S` is a lower bound on the minimax value of `G`. -/
theorem randGameValue_restrict_mono {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Nonempty Dec]
    (G : RequestAnswerGame Req Dec) {S : Set (List Req)}
    (hne : S.Nonempty) (hsub : S ⊆ G.instances)
    (hbdd_above : ∀ A : BehavioralOnlineAlg Req Dec,
      BddAbove ((fun I ↦ G.expectedPayoff A I) '' G.instances))
    (hbdd_below : BddBelow (Set.range (G.restrict S).randWorstCase)) :
    (G.restrict S).randGameValue ≤ G.randGameValue := by
  let A₀ : BehavioralOnlineAlg Req Dec :=
    ⟨fun _ _ ↦ Classical.arbitrary Dec, fun _ ↦ measurable_const⟩
  refine le_csInf ⟨G.randWorstCase A₀, A₀, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  exact (csInf_le hbdd_below ⟨A, rfl⟩).trans
    (G.randWorstCase_restrict_le hne hsub A (hbdd_above A))

/-- Distributional (Yao-style) lower bound principle for behavioral online algorithms: if a
finite distribution `w` supported on `S ⊆ G.instances` guarantees weighted payoff at least `v`
against every deterministic online algorithm, then every behavioral online algorithm achieves
weighted expected payoff at least `v` and hence incurs expected payoff at least `v` on some
instance `I ∈ S`. -/
theorem distributional_lower_bound {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [MeasurableSingletonClass Dec]
    (G : RequestAnswerGame Req Dec) (S : Finset (List Req)) (w : List Req → ℝ)
    (_ : ∀ I ∈ S, 0 ≤ w I) (_ : ∑ I ∈ S, w I = 1) (v : ℝ)
    (hdet : ∀ A_det : DetOnlineAlg Req Dec, v ≤ ∑ I ∈ S, w I * G.payoff I (A_det.run I))
    (A : BehavioralOnlineAlg Req Dec) :
    v ≤ ∑ I ∈ S, w I * G.expectedPayoff A I := by
  have hint : ∀ I ∈ S, Integrable (fun ω ↦ w I * G.payoff I (A.run I ω)) sampleStreamMeasure :=
    fun I _ ↦ (G.integrable_payoff_run A I).const_mul (w I)
  have hsum_eq :
      ∑ I ∈ S, w I * G.expectedPayoff A I =
        ∫ ω, ∑ I ∈ S, w I * G.payoff I (A.run I ω) ∂sampleStreamMeasure := by
    rw [integral_finsetSum S hint]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_const_mul, expectedPayoff_def]
  have hle_pt : ∀ ω : SampleStream, v ≤ ∑ I ∈ S, w I * G.payoff I (A.run I ω) := by
    intro ω
    have hdetω := hdet (A.toDetAt ω)
    simpa only [BehavioralOnlineAlg.toDetAt_run] using hdetω
  have hv : v = ∫ _ : SampleStream, v ∂sampleStreamMeasure := by
    simp [integral_const, smul_eq_mul]
  rw [hsum_eq]
  conv_lhs => rw [hv]
  exact integral_mono (integrable_const v) (integrable_finsetSum S hint) hle_pt

/-- Existence of a hard valid instance witnessing a distributional lower bound `v`. -/
theorem exists_hard_instance_of_distributional {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [MeasurableSingletonClass Dec]
    (G : RequestAnswerGame Req Dec) (S : Finset (List Req)) (w : List Req → ℝ)
    (hS : ∀ I ∈ S, I ∈ G.instances)
    (hw₀ : ∀ I ∈ S, 0 ≤ w I) (hw₁ : ∑ I ∈ S, w I = 1) (v : ℝ)
    (hdet : ∀ A_det : DetOnlineAlg Req Dec, v ≤ ∑ I ∈ S, w I * G.payoff I (A_det.run I))
    (A : BehavioralOnlineAlg Req Dec) :
    ∃ I ∈ S, I ∈ G.instances ∧ v ≤ G.expectedPayoff A I := by
  have havg := G.distributional_lower_bound S w hw₀ hw₁ v hdet A
  by_contra hnone
  push Not at hnone
  have hlt_sum : ∑ I ∈ S, w I * G.expectedPayoff A I < ∑ I ∈ S, w I * v := by
    have hle_all : ∀ I ∈ S, w I * G.expectedPayoff A I ≤ w I * v := by
      intro I hI
      exact mul_le_mul_of_nonneg_left (hnone I hI (hS I hI)).le (hw₀ I hI)
    have hpos : ∃ I ∈ S, 0 < w I := by
      by_contra hzero
      push Not at hzero
      have hsum0 : ∑ I ∈ S, w I = 0 :=
        Finset.sum_eq_zero fun I hI ↦ le_antisymm (hzero I hI) (hw₀ I hI)
      linarith
    obtain ⟨I₀, hI₀, hwI₀⟩ := hpos
    refine Finset.sum_lt_sum hle_all ⟨I₀, hI₀, ?_⟩
    exact mul_lt_mul_of_pos_left (hnone I₀ hI₀ (hS I₀ hI₀)) hwI₀
  have hsum_v : ∑ I ∈ S, w I * v = v := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  linarith

/-- Game-value corollary of Yao's distributional lower bound principle. -/
theorem le_randGameValue_of_distributional {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [MeasurableSingletonClass Dec]
    [Nonempty Dec]
    (G : RequestAnswerGame Req Dec) (S : Finset (List Req)) (w : List Req → ℝ)
    (hS : ∀ I ∈ S, I ∈ G.instances)
    (hw₀ : ∀ I ∈ S, 0 ≤ w I) (hw₁ : ∑ I ∈ S, w I = 1) (v : ℝ)
    (hdet : ∀ A_det : DetOnlineAlg Req Dec, v ≤ ∑ I ∈ S, w I * G.payoff I (A_det.run I))
    (hbdd : ∀ A : BehavioralOnlineAlg Req Dec,
      BddAbove ((fun I ↦ G.expectedPayoff A I) '' G.instances)) :
    v ≤ G.randGameValue := by
  refine G.le_randGameValue hbdd fun A ↦ ?_
  obtain ⟨I, _, hI, hle⟩ := G.exists_hard_instance_of_distributional S w hS hw₀ hw₁ v hdet A
  exact ⟨I, hI, hle⟩

end RequestAnswerGame

end Papers.arxiv_2405_19071
