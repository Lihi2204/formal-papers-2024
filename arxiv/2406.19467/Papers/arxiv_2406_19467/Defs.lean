module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.Resilience
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Circuits, and Foundational Facts

Formalizes the core definitions, Ajtai-Linial style monotone depth-3 circuits, and foundational
facts from Section 1 (`AL_june26.tex`, `arXiv:2406.19467`):

- Coalition influence (`Cslib.BitString.coalitionInfluence`) and `ρ`-tradeoff resilience
  (`IsTradeoffResilient`, `def:influence`).
- Biased product distributions `B_σ` (`bernoulliDist`) bridged to
  `Cslib.BitString.bernoulliAverage`.
- Shifted partition sets `S(y, j)` (`shiftedSet`) and the monotone depth-3 `AND_u-OR_v-AND_w`
  circuits `C_{G(i)}` (`subCircuit`) and `C_G` (`alCircuit`) in `Cslib.Circuits.Circuit`.
- Target quantities `p` (`tribeZeroProb`) and `bias(u, v, w, σ)` (`targetBias`), together with a
  counterexample to the literal statement of Fact 7 (`fact:bias_independent`) when `u` is large
  relative to `σ^(-w)` and the sharp repaired estimate (`fact_bias_independent_repaired`).
- Samplers (`IsSampler`, `def:sampler`), their nonzero characterization (`IsSamplerNonzero`,
  `claim:equivalent-definition`), `d`-designs (`IsDesign`), and independent binary exponential
  moment bounds (`fact_nonzero_to_zero`, `fact_identity_is_sampler`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset Real
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Biased Product Distributions and Tradeoff Resilience -/

/-- Single-bit Bernoulli distribution on `Bool` with parameter `σ ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliBitPMF (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => ENNReal.ofReal (if b then σ else 1 - σ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hσ0 (sub_nonneg.mpr hσ1)]
    norm_num)

/-- Point mass of `bernoulliBitPMF` coerced to `ℝ`. -/
theorem bernoulliBitPMF_apply_toReal {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (b : Bool) :
    (bernoulliBitPMF σ hσ0 hσ1 b).toReal = if b then σ else 1 - σ := by
  simp only [bernoulliBitPMF, PMF.ofFintype_apply]
  cases b
  · simpa using ENNReal.toReal_ofReal (sub_nonneg.mpr hσ1)
  · simpa using ENNReal.toReal_ofReal hσ0

/-- The `n`-bit product distribution `B_σ` setting each coordinate independently to `true` with
probability `σ ∈ [0, 1]` (Definition 3). -/
@[expose] noncomputable def bernoulliDist (n : ℕ) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliBitPMF σ hσ0 hσ1

/-- Each point mass of `bernoulliDist` equals `Cslib.BitString.bernoulliWeight σ`. -/
theorem bernoulliDist_apply_toReal {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (x : Fin n → Bool) :
    (bernoulliDist n σ hσ0 hσ1 x).toReal = bernoulliWeight σ x := by
  simp only [bernoulliDist, pi_apply, bernoulliWeight, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => bernoulliBitPMF_apply_toReal hσ0 hσ1 (x i)

/-- Expectations under `bernoulliDist` equal `Cslib.BitString.bernoulliAverage`. -/
theorem sum_bernoulliDist_mul {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, (bernoulliDist n σ hσ0 hσ1 x).toReal * f x =
      bernoulliAverage σ f := by
  simp only [bernoulliDist_apply_toReal, bernoulliAverage]

/-- At `σ = 1 / 2`, `bernoulliDist` is the uniform distribution on `Fin n → Bool`. -/
theorem bernoulliDist_one_half (n : ℕ) :
    bernoulliDist n (1 / 2) (by norm_num) (by norm_num) =
      uniformOfFintype (Fin n → Bool) := by
  ext x
  have hne : (bernoulliDist n (1 / 2) (by norm_num) (by norm_num) x) ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have hne' : (uniformOfFintype (Fin n → Bool) x) ≠ ⊤ :=
    PMF.apply_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_toReal hne']
  congr 1
  rw [bernoulliDist_apply_toReal, bernoulliWeight_one_half]
  simp [uniformOfFintype_apply, Fintype.card_bool, one_div, inv_pow]

/-- Coalition influence under `bernoulliDist` expressed via `bernoulliAverage`. -/
theorem coalitionInfluence_bernoulliDist {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    coalitionInfluence (bernoulliDist n σ hσ0 hσ1) Q f =
      bernoulliAverage σ fun x => if IsUndetermined Q f x then (1 : ℝ) else 0 :=
  sum_bernoulliDist_mul hσ0 hσ1 _

/-- A Boolean function `f` is `ρ`-tradeoff resilient under distribution `D` if every coalition
`Q` has influence `I_{Q, D}(f) ≤ |Q| · ρ` (Definition 1, `def:influence`). -/
@[expose] def IsTradeoffResilient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) (ρ : ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ Q : Finset ι, coalitionInfluence D Q f ≤ (#Q : ℝ) * ρ

/-- A Boolean function `f` is `ρ`-tradeoff resilient under the uniform distribution
(Definition 1, `def:influence`). -/
@[expose] def IsUniformTradeoffResilient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f : (ι → Bool) → Bool) : Prop :=
  IsTradeoffResilient (uniformOfFintype (ι → Bool)) ρ f

/-- `IsTradeoffResilient` holds if it holds for all coalitions satisfying `|Q| · ρ ≤ 1`. -/
theorem isTradeoffResilient_of_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : PMF (ι → Bool)} {ρ : ℝ} {f : (ι → Bool) → Bool}
    (h : ∀ Q : Finset ι, (#Q : ℝ) * ρ ≤ 1 → coalitionInfluence D Q f ≤ (#Q : ℝ) * ρ) :
    IsTradeoffResilient D ρ f := by
  intro Q
  by_cases hQ : (#Q : ℝ) * ρ ≤ 1
  · exact h Q hQ
  · exact (coalitionInfluence_le_one D Q f).trans (le_of_not_ge hQ)

/-- `IsTradeoffResilient` is monotone in the resilience parameter `ρ`. -/
theorem IsTradeoffResilient.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : PMF (ι → Bool)} {ρ₁ ρ₂ : ℝ} {f : (ι → Bool) → Bool}
    (hf : IsTradeoffResilient D ρ₁ f) (hρ : ρ₁ ≤ ρ₂) :
    IsTradeoffResilient D ρ₂ f :=
  fun Q => (hf Q).trans (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _))

/-! ### Shifted Partition Sets `S(y, j)` -/

/-- Cyclically shift row `r` by `j` modulo `v`. -/
@[expose] def shiftedRow {v : ℕ} (r j : Fin v) : Fin v :=
  ⟨(r.val + j.val) % v, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

/-- Value formula for cyclic row shift `shiftedRow r j`. -/
theorem shiftedRow_val {v : ℕ} (r j : Fin v) :
    (shiftedRow r j).val = (r.val + j.val) % v := rfl

/-- Cyclic row shifting is commutative. -/
theorem shiftedRow_comm {v : ℕ} (r j : Fin v) : shiftedRow r j = shiftedRow j r := by
  ext; simp only [shiftedRow_val, Nat.add_comm]

/-- Cyclic row shifting is injective in the shift parameter `j`. -/
theorem shiftedRow_injective_right {v : ℕ} (r : Fin v) :
    Function.Injective (shiftedRow r) := by
  intro j₁ j₂ h
  ext
  have hmod : (r.val + j₁.val) % v = (r.val + j₂.val) % v := congrArg Fin.val h
  have hv : 0 < v := Nat.zero_lt_of_lt r.isLt
  have h1 : j₁.val < v := j₁.isLt
  have h2 : j₂.val < v := j₂.isLt
  by_cases hc₁ : r.val + j₁.val < v <;> by_cases hc₂ : r.val + j₂.val < v
  · rw [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod; omega
  · have hlt : r.val + j₂.val - v < v := by omega
    rw [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt] at hmod
    omega
  · have hlt : r.val + j₁.val - v < v := by omega
    rw [Nat.mod_eq_of_lt hc₂, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt] at hmod
    omega
  · have hlt₁ : r.val + j₁.val - v < v := by omega
    have hlt₂ : r.val + j₂.val - v < v := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt₁,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt₂] at hmod
    omega

/-- Cyclic row shifting is injective in the row parameter `r`. -/
theorem shiftedRow_injective_left {v : ℕ} (j : Fin v) :
    Function.Injective (fun r : Fin v => shiftedRow r j) := by
  intro r₁ r₂ h
  apply shiftedRow_injective_right j
  ext
  simpa only [shiftedRow, Nat.add_comm] using congrArg Fin.val h

/-- For every `r, s : Fin v`, there is a unique shift `j : Fin v` with `shiftedRow r j = s`. -/
theorem shiftedRow_surjective_right {v : ℕ} (r : Fin v) :
    Function.Surjective (shiftedRow r) :=
  (Finite.injective_iff_surjective).mp (shiftedRow_injective_right r)

/-- Inverse cyclic row shift: `unshiftedRow r s` is the unique `j` with `shiftedRow r j = s`. -/
@[expose] def unshiftedRow {v : ℕ} (r s : Fin v) : Fin v :=
  ⟨(s.val + v - r.val) % v, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

/-- `shiftedRow r` and `unshiftedRow r` are right inverses. -/
theorem shiftedRow_unshiftedRow {v : ℕ} (r s : Fin v) :
    shiftedRow r (unshiftedRow r s) = s := by
  ext
  simp only [shiftedRow, unshiftedRow]
  have hr : r.val < v := r.isLt
  have hs : s.val < v := s.isLt
  have h1 : (r.val + (s.val + v - r.val) % v) % v = (r.val + (s.val + v - r.val)) % v := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show r.val + (s.val + v - r.val) = s.val + v by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hs]

/-- `shiftedRow r` and `unshiftedRow r` are left inverses. -/
theorem unshiftedRow_shiftedRow {v : ℕ} (r j : Fin v) :
    unshiftedRow r (shiftedRow r j) = j :=
  shiftedRow_injective_right r (shiftedRow_unshiftedRow r (shiftedRow r j))

/-- The shifted subset `S(y, j) ⊆ Fin (v * w)` associated to `y : Fin w → Fin v` and shift
`j : Fin v`, selecting entry `(shiftedRow (y k) j, k)` in each column `k`. -/
@[expose] def shiftedSet {v w : ℕ} (y : Fin w → Fin v) (j : Fin v) : Finset (Fin (v * w)) :=
  Finset.univ.image fun k : Fin w => finProdFinEquiv (shiftedRow (y k) j, k)

/-- Membership in `shiftedSet y j` in matrix coordinates. -/
theorem mem_shiftedSet_iff {v w : ℕ} (y : Fin w → Fin v) (j r : Fin v) (k : Fin w) :
    finProdFinEquiv (r, k) ∈ shiftedSet y j ↔ r = shiftedRow (y k) j := by
  simp only [shiftedSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k', hk'⟩
    have hpair := finProdFinEquiv.injective hk'
    cases congrArg Prod.snd hpair
    exact (congrArg Prod.fst hpair).symm
  · intro hr
    exact ⟨k, by rw [hr]⟩

/-- Every shifted set `S(y, j)` has exact cardinality `w`. -/
theorem card_shiftedSet {v w : ℕ} (y : Fin w → Fin v) (j : Fin v) :
    #(shiftedSet y j) = w := by
  rw [shiftedSet, card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Distinct shifts `j₁ ≠ j₂` produce disjoint subsets `S(y, j₁)` and `S(y, j₂)`. -/
theorem disjoint_shiftedSet {v w : ℕ} (y : Fin w → Fin v) {j₁ j₂ : Fin v} (h : j₁ ≠ j₂) :
    Disjoint (shiftedSet y j₁) (shiftedSet y j₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [mem_shiftedSet_iff] at ha₁ ha₂
  exact h (shiftedRow_injective_right (y k) (ha₁.symm.trans ha₂))

/-- The shifted sets `S(y, j)` for `j : Fin v` partition `Fin (v * w)`. -/
theorem biUnion_shiftedSet {v w : ℕ} (y : Fin w → Fin v) :
    Finset.univ.biUnion (shiftedSet y) = Finset.univ := by
  ext a
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  exact ⟨unshiftedRow (y k) r, (mem_shiftedSet_iff y _ r k).mpr (shiftedRow_unshiftedRow _ _).symm⟩

/-- Intersection cardinality between `shiftedSet y j` and any subset `Q ⊆ Fin (v * w)` equals the
sum of column indicators. -/
theorem card_inter_shiftedSet_eq_sum {v w : ℕ} (y : Fin w → Fin v) (j : Fin v)
    (Q : Finset (Fin (v * w))) :
    #(shiftedSet y j ∩ Q) =
      ∑ k : Fin w, if finProdFinEquiv (shiftedRow (y k) j, k) ∈ Q then 1 else 0 := by
  have hinj : Function.Injective (fun k : Fin w => finProdFinEquiv (shiftedRow (y k) j, k)) :=
    fun k₁ k₂ h => congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [Finset.sum_boole, Nat.cast_id]
  have hfilter :
      shiftedSet y j ∩ Q =
        (Finset.univ.filter fun k : Fin w =>
          finProdFinEquiv (shiftedRow (y k) j, k) ∈ Q).image
            (fun k : Fin w => finProdFinEquiv (shiftedRow (y k) j, k)) := by
    ext a
    simp only [shiftedSet, mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨k, rfl⟩, haQ⟩; exact ⟨k, haQ, rfl⟩
    · rintro ⟨k, haQ, rfl⟩; exact ⟨⟨k, rfl⟩, haQ⟩
  rw [hfilter, card_image_of_injective _ hinj]

/-- Intersection cardinality between two shifted sets `S(y₁, j₁)` and `S(y₂, j₂)`. -/
theorem card_inter_shiftedSet_shiftedSet {v w : ℕ} (y₁ y₂ : Fin w → Fin v) (j₁ j₂ : Fin v) :
    #(shiftedSet y₁ j₁ ∩ shiftedSet y₂ j₂) =
      ∑ k : Fin w, if shiftedRow (y₁ k) j₁ = shiftedRow (y₂ k) j₂ then 1 else 0 := by
  rw [card_inter_shiftedSet_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mem_shiftedSet_iff]

/-! ### Monotone Unbounded-Fan-In Circuits `C_{G(i)}` and `C_G` -/

/-- A straight-line program over the unbounded-fan-in Boolean basis is syntactically monotone if it
uses no negation gates. -/
def IsMonotoneProgram {n g : ℕ} (p : Program Unbounded.signature n g) : Prop :=
  p.foldl (fun acc line => acc ∧ line.op ≠ .not) True

/-- A circuit over the unbounded-fan-in Boolean basis is syntactically monotone if its underlying
program uses no negation gates. -/
def IsMonotoneUnbounded {n m : ℕ} (c : Circuit Unbounded.signature n m) : Prop :=
  IsMonotoneProgram c.program

/-- Appending two negation-free programs yields a negation-free program. -/
theorem isMonotoneProgram_append {n k g₁ g₂ : ℕ}
    {p : Program Unbounded.signature n g₁} {feed : Fin k → Wire n g₁}
    {q : Program Unbounded.signature k g₂}
    (hp : IsMonotoneProgram p) (hq : IsMonotoneProgram q) :
    IsMonotoneProgram (p.append feed q) := by
  induction q with
  | empty => exact hp
  | gate q line ih =>
    exact ⟨ih hq.1, hq.2⟩

/-- A single-gate circuit is syntactically monotone iff its operation is not negation. -/
theorem isMonotoneUnbounded_oneGate {n : ℕ} (op : Unbounded.Op)
    (args : Fin op.arity → Fin n) (hop : op ≠ .not) :
    IsMonotoneUnbounded (Circuit.oneGate (σ := Unbounded.signature) op args) :=
  ⟨trivial, hop⟩

/-- Parallel composition preserves syntactic monotonicity. -/
theorem isMonotoneUnbounded_pi {n m : ℕ} {cs : Fin m → Circuit Unbounded.signature n 1}
    (h : ∀ j, IsMonotoneUnbounded (cs j)) :
    IsMonotoneUnbounded (Circuit.pi cs) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    exact isMonotoneProgram_append (ih fun j => h j.castSucc) (h (Fin.last m))

/-- Sequential composition preserves syntactic monotonicity. -/
theorem isMonotoneUnbounded_comp {n m p : ℕ}
    {d : Circuit Unbounded.signature m p} {c : Circuit Unbounded.signature n m}
    (hd : IsMonotoneUnbounded d) (hc : IsMonotoneUnbounded c) :
    IsMonotoneUnbounded (d.comp c) :=
  isMonotoneProgram_append hc hd

/-- Every syntactically monotone unbounded-fan-in circuit computes a monotone Boolean function on
each output wire. -/
theorem IsMonotoneUnbounded.monotone {n m : ℕ} {c : Circuit Unbounded.signature n m}
    (hc : IsMonotoneUnbounded c) (o : Fin m) :
    Monotone (fun x : Fin n → Bool => c.eval Unbounded.interpretation x o) := by
  intro x y hxy
  have htrace : ∀ {g : ℕ} (p : Program Unbounded.signature n g),
      IsMonotoneProgram p →
      ∀ w : Wire n g, p.trace Unbounded.interpretation x w ≤
        p.trace Unbounded.interpretation y w := by
    intro g p hp
    induction p with
    | empty =>
      intro w
      cases w with
      | input i => exact hxy i
      | gate j => exact j.elim0
    | gate p line ih =>
      intro w
      cases w with
      | input i => exact hxy i
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Program.trace_gate_last]
          cases line with
          | mk op wires =>
            cases op with
            | not => exact absurd rfl hp.2
            | and ar =>
              simp only [Unbounded.interpretation_and, Bool.le_iff_imp, decide_eq_true_eq]
              intro hall a
              exact Bool.eq_true_of_true_le (hall a ▸ ih hp.1 (wires a))
            | or ar =>
              simp only [Unbounded.interpretation_or, Bool.le_iff_imp, decide_eq_true_eq]
              rintro ⟨a, ha⟩
              exact ⟨a, Bool.eq_true_of_true_le (ha ▸ ih hp.1 (wires a))⟩
        · change (p.gate line).trace Unbounded.interpretation x (Wire.castSucc (Wire.gate j')) ≤
            (p.gate line).trace Unbounded.interpretation y (Wire.castSucc (Wire.gate j'))
          rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
          exact ih hp.1 (.gate j')
  exact htrace c.program hc (c.outputs o)

/-- The `AND_w` gate evaluating the conjunction of inputs in `S(y, j)`. -/
@[expose] def andTermCircuit {v w : ℕ} (y : Fin w → Fin v) (j : Fin v) :
    Circuit Unbounded.signature (v * w) 1 :=
  Circuit.oneGate (Unbounded.Op.and w) fun k => finProdFinEquiv (shiftedRow (y k) j, k)

/-- Evaluation of `andTermCircuit y j`. -/
@[simp] theorem eval_andTermCircuit {v w : ℕ} (y : Fin w → Fin v) (j : Fin v)
    (x : Fin (v * w) → Bool) :
    (andTermCircuit y j).eval Unbounded.interpretation x 0 =
      decide (∀ k : Fin w, x (finProdFinEquiv (shiftedRow (y k) j, k)) = true) := by
  simp [andTermCircuit, Unbounded.interpretation_and]

/-- Alternative evaluation of `andTermCircuit y j` as a conjunction over `shiftedSet y j`. -/
theorem eval_andTermCircuit_eq_true_iff {v w : ℕ} (y : Fin w → Fin v) (j : Fin v)
    (x : Fin (v * w) → Bool) :
    (andTermCircuit y j).eval Unbounded.interpretation x 0 = true ↔
      ∀ a ∈ shiftedSet y j, x a = true := by
  rw [eval_andTermCircuit, decide_eq_true_iff]
  constructor
  · intro h a ha
    obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rw [mem_shiftedSet_iff] at ha
    rw [ha]
    exact h k
  · intro h k
    exact h _ ((mem_shiftedSet_iff y j (shiftedRow (y k) j) k).mpr rfl)

/-- The read-once `OR_v-AND_w` subcircuit `C_{y}` (Definition 5). -/
def subCircuit {v w : ℕ} (y : Fin w → Fin v) : Circuit Unbounded.signature (v * w) 1 :=
  (Circuit.oneGate (Unbounded.Op.or v) (id : Fin v → Fin v)).comp
    (Circuit.pi fun j => andTermCircuit y j)

/-- Evaluation of `subCircuit y`. -/
@[simp] theorem eval_subCircuit {v w : ℕ} (y : Fin w → Fin v) (x : Fin (v * w) → Bool) :
    (subCircuit y).eval Unbounded.interpretation x 0 =
      decide (∃ j : Fin v, ∀ k : Fin w,
        x (finProdFinEquiv (shiftedRow (y k) j, k)) = true) := by
  simp [subCircuit, Unbounded.interpretation_or]

/-- Size of `subCircuit y` is `v + 1`. -/
@[simp] theorem size_subCircuit {v w : ℕ} (y : Fin w → Fin v) :
    (subCircuit y).size = v + 1 := by
  simp [subCircuit, andTermCircuit]

/-- Depth of `subCircuit y` is at most `2`. -/
theorem depth_subCircuit_le {v w : ℕ} (y : Fin w → Fin v) :
    (subCircuit y).depth ≤ 2 := by
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or v)
      (id : Fin v → Fin v)).depth = 1 :=
    Circuit.depth_oneGate _ _
  have h2 : (Circuit.pi fun j : Fin v => andTermCircuit y j).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => le_of_eq (Circuit.depth_oneGate _ _)
  have hcomp := Circuit.depthWith_comp_le 1
    (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or v) (id : Fin v → Fin v))
    (Circuit.pi fun j => andTermCircuit y j)
  simp only [Circuit.depthWith_one] at hcomp
  unfold subCircuit
  omega

/-- `subCircuit y` is syntactically monotone. -/
theorem isMonotoneUnbounded_subCircuit {v w : ℕ} (y : Fin w → Fin v) :
    IsMonotoneUnbounded (subCircuit y) :=
  isMonotoneUnbounded_comp
    (isMonotoneUnbounded_oneGate (Unbounded.Op.or v) id (by simp))
    (isMonotoneUnbounded_pi fun _ => isMonotoneUnbounded_oneGate (Unbounded.Op.and w) _ (by simp))

/-- The monotone depth-3 `AND_u-OR_v-AND_w` circuit `C_G` associated to `G : Fin u → Fin w → Fin v`
(Definition 5). -/
def alCircuit {u v w : ℕ} (G : Fin u → Fin w → Fin v) :
    Circuit Unbounded.signature (v * w) 1 :=
  (Circuit.oneGate (Unbounded.Op.and u) (id : Fin u → Fin u)).comp
    (Circuit.pi fun i => subCircuit (G i))

/-- Evaluation of `alCircuit G`. -/
@[simp] theorem eval_alCircuit {u v w : ℕ} (G : Fin u → Fin w → Fin v)
    (x : Fin (v * w) → Bool) :
    (alCircuit G).eval Unbounded.interpretation x 0 =
      decide (∀ i : Fin u, (subCircuit (G i)).eval Unbounded.interpretation x 0 = true) := by
  simp [alCircuit, Unbounded.interpretation_and]

/-- Size of `alCircuit G` is `u * (v + 1) + 1`. -/
@[simp] theorem size_alCircuit {u v w : ℕ} (G : Fin u → Fin w → Fin v) :
    (alCircuit G).size = u * (v + 1) + 1 := by
  simp [alCircuit]

/-- Depth of `alCircuit G` is at most `3`. -/
theorem depth_alCircuit_le {u v w : ℕ} (G : Fin u → Fin w → Fin v) :
    (alCircuit G).depth ≤ 3 := by
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and u)
      (id : Fin u → Fin u)).depth = 1 :=
    Circuit.depth_oneGate _ _
  have h2 : (Circuit.pi fun i : Fin u => subCircuit (G i)).depth ≤ 2 :=
    Circuit.depth_pi_le _ fun i => depth_subCircuit_le (G i)
  have hcomp := Circuit.depthWith_comp_le 1
    (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and u) (id : Fin u → Fin u))
    (Circuit.pi fun i => subCircuit (G i))
  simp only [Circuit.depthWith_one] at hcomp
  unfold alCircuit
  omega

/-- `alCircuit G` is syntactically monotone. -/
theorem isMonotoneUnbounded_alCircuit {u v w : ℕ} (G : Fin u → Fin w → Fin v) :
    IsMonotoneUnbounded (alCircuit G) :=
  isMonotoneUnbounded_comp
    (isMonotoneUnbounded_oneGate (Unbounded.Op.and u) id (by simp))
    (isMonotoneUnbounded_pi fun i => isMonotoneUnbounded_subCircuit (G i))

/-- The Boolean function computed by `alCircuit G`. -/
@[expose] def alFun {u v w : ℕ} (G : Fin u → Fin w → Fin v) (x : Fin (v * w) → Bool) : Bool :=
  (alCircuit G).eval Unbounded.interpretation x 0

/-- The Boolean function computed by `subCircuit y`. -/
@[expose] def subFun {v w : ℕ} (y : Fin w → Fin v) (x : Fin (v * w) → Bool) : Bool :=
  (subCircuit y).eval Unbounded.interpretation x 0

/-- `alFun G x = true` iff every constituent subcircuit `subFun (G i)` evaluates to `true`. -/
theorem alFun_eq_true_iff {u v w : ℕ} (G : Fin u → Fin w → Fin v) (x : Fin (v * w) → Bool) :
    alFun G x = true ↔ ∀ i : Fin u, subFun (G i) x = true := by
  simp only [alFun, eval_alCircuit, subFun, decide_eq_true_eq]

/-- `subFun y x = true` iff some cyclic shift `j` makes all `w` inputs in `S(y, j)` equal `true`. -/
theorem subFun_eq_true_iff {v w : ℕ} (y : Fin w → Fin v) (x : Fin (v * w) → Bool) :
    subFun y x = true ↔
      ∃ j : Fin v, ∀ k : Fin w, x (finProdFinEquiv (shiftedRow (y k) j, k)) = true := by
  simp only [subFun, eval_subCircuit, decide_eq_true_eq]

/-- `subFun y x = false` iff no cyclic shift `j` has all `w` inputs in `S(y, j)` equal `true`. -/
theorem subFun_eq_false_iff {v w : ℕ} (y : Fin w → Fin v) (x : Fin (v * w) → Bool) :
    subFun y x = false ↔
      ∀ j : Fin v, ¬∀ k : Fin w, x (finProdFinEquiv (shiftedRow (y k) j, k)) = true := by
  simp only [subFun, eval_subCircuit, decide_eq_false_iff_not, not_exists]

/-- `alFun G` is monotone. -/
theorem monotone_alFun {u v w : ℕ} (G : Fin u → Fin w → Fin v) : Monotone (alFun G) :=
  (isMonotoneUnbounded_alCircuit G).monotone 0

/-- `subFun y` is monotone. -/
theorem monotone_subFun {v w : ℕ} (y : Fin w → Fin v) : Monotone (subFun y) :=
  (isMonotoneUnbounded_subCircuit y).monotone 0

/-! ### Target Quantities `p`, `bias`, and Fact 7 (`fact:bias_independent`) -/

/-- The probability `p = (1 - σ^w)^v` that a read-once `OR_v-AND_w` subcircuit evaluates to `0`
under `B_σ` (Definition 6). -/
@[expose] def tribeZeroProb (v w : ℕ) (σ : ℝ) : ℝ :=
  (1 - σ ^ w) ^ v

/-- Power formula for `tribeZeroProb v w σ`. -/
theorem tribeZeroProb_eq_pow (v w : ℕ) (σ : ℝ) : tribeZeroProb v w σ = (1 - σ ^ w) ^ v := rfl

/-- The independent target expectation `bias(u, v, w, σ) = (1 - p)^u` (Definition 6). -/
@[expose] def targetBias (u v w : ℕ) (σ : ℝ) : ℝ :=
  (1 - tribeZeroProb v w σ) ^ u

/-- Power formula for `targetBias u v w σ`. -/
theorem targetBias_eq_pow (u v w : ℕ) (σ : ℝ) :
    targetBias u v w σ = (1 - tribeZeroProb v w σ) ^ u := rfl

/-- Computable reindexing `Fin v × Fin w ≃ Fin (v * w)` via the shifted partition of `y`. -/
def shiftedEquiv {v w : ℕ} (y : Fin w → Fin v) : Fin v × Fin w ≃ Fin (v * w) where
  toFun p := finProdFinEquiv (shiftedRow (y p.2) p.1, p.2)
  invFun a :=
    let p := finProdFinEquiv.symm a
    (unshiftedRow (y p.2) p.1, p.2)
  left_inv p := by
    simp [unshiftedRow_shiftedRow]
  right_inv a := by
    dsimp only
    rw [shiftedRow_unshiftedRow]
    exact finProdFinEquiv.apply_symm_apply a

/-- Under `B_σ`, the probability that a read-once subcircuit `C_{y}` outputs `false` equals
`tribeZeroProb v w σ = (1 - σ^w)^v`. -/
theorem bernoulliAverage_subFun_eq_false {v w : ℕ} (y : Fin w → Fin v) (σ : ℝ) :
    bernoulliAverage σ (fun x => if subFun y x = false then (1 : ℝ) else 0) =
      tribeZeroProb v w σ := by
  have heq :
      (fun x : Fin (v * w) → Bool => if subFun y x = false then (1 : ℝ) else 0) =
        fun x => if ∀ j : Fin v, ¬∀ k : Fin w, x (shiftedEquiv y (j, k)) = true then 1 else 0 := by
    funext x
    have hiff : subFun y x = false ↔
        ∀ j : Fin v, ¬∀ k : Fin w, x (shiftedEquiv y (j, k)) = true := by
      simp [subFun, eval_subCircuit, shiftedEquiv]
    by_cases h : subFun y x = false
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [heq]
  have hreindex :
      bernoulliAverage σ
        (fun x : Fin (v * w) → Bool =>
          if ∀ j : Fin v, ¬∀ k : Fin w, x (shiftedEquiv y (j, k)) = true then (1 : ℝ) else 0) =
        bernoulliAverage σ
          (fun z : Fin v × Fin w → Bool =>
            if ∀ j : Fin v, ¬∀ k : Fin w, z (j, k) = true then (1 : ℝ) else 0) :=
    bernoulliAverage_reindex (shiftedEquiv y).symm σ
      (fun z : Fin v × Fin w → Bool =>
        if ∀ j : Fin v, ¬∀ k : Fin w, z (j, k) = true then (1 : ℝ) else 0)
  rw [hreindex]
  have hprod :
      ∀ (z : Fin v × Fin w → Bool),
        (if ∀ j : Fin v, ¬∀ k : Fin w, z (j, k) = true then (1 : ℝ) else 0) =
          ∏ j : Fin v, if ∀ k : Fin w, z (j, k) = true then (0 : ℝ) else 1 := by
    intro z
    by_cases h : ∀ j : Fin v, ¬∀ k : Fin w, z (j, k) = true
    · rw [ite_eq_left h]
      symm
      exact Finset.prod_eq_one fun j _ => ite_eq_right (h j)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      symm
      exact Finset.prod_eq_zero (mem_univ j) (ite_eq_left hj)
  have hsplit :
      bernoulliAverage σ
        (fun z : Fin v × Fin w → Bool =>
          ∏ j : Fin v, if ∀ k : Fin w, z (j, k) = true then (0 : ℝ) else 1) =
        ∏ _j : Fin v, bernoulliAverage σ
          (fun r : Fin w → Bool => if ∀ k : Fin w, r k = true then (0 : ℝ) else 1) := by
    simp only [bernoulliAverage, bernoulliWeight]
    let e : (Fin v × Fin w → Bool) ≃ (Fin v → Fin w → Bool) := Equiv.curry _ _ _
    rw [Fintype.sum_equiv e _
      (fun f : Fin v → Fin w → Bool =>
        (∏ j : Fin v, ∏ k : Fin w, if f j k then σ else 1 - σ) *
          ∏ j : Fin v, if ∀ k : Fin w, f j k = true then (0 : ℝ) else 1)
      (fun z => by
        congr 1
        rw [Fintype.prod_prod_type]
        rfl)]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun (_j : Fin v) (r : Fin w → Bool) =>
        (∏ k : Fin w, if r k then σ else 1 - σ) *
          if ∀ k : Fin w, r k = true then (0 : ℝ) else 1)]
  have hsingle :
      bernoulliAverage σ
        (fun r : Fin w → Bool => if ∀ k : Fin w, r k = true then (0 : ℝ) else 1) =
        1 - σ ^ w := by
    have h1 :
        (fun r : Fin w → Bool => if ∀ k : Fin w, r k = true then (0 : ℝ) else 1) =
          fun r => 1 - ∏ k : Fin w, if r k then (1 : ℝ) else 0 := by
      funext r
      by_cases hr : ∀ k : Fin w, r k = true
      · rw [ite_eq_left hr, Finset.prod_eq_one fun k _ => ite_eq_left (hr k), sub_self]
      · rw [ite_eq_right hr]
        push Not at hr
        obtain ⟨k, hk⟩ := hr
        rw [Finset.prod_eq_zero (mem_univ k) (ite_eq_right (by simpa using hk)), sub_zero]
    rw [h1, bernoulliAverage_sub, bernoulliAverage_const,
      bernoulliAverage_prod (g := fun _ b => if b = true then (1 : ℝ) else 0)]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one, prod_const,
      card_univ, Fintype.card_fin]
  simp_rw [hprod]
  rw [hsplit, hsingle, prod_const, card_univ, Fintype.card_fin, tribeZeroProb]

/-- Elementary inequality `log (1 - x) ≤ -x - x ^ 2 / 2` for `x ∈ [0, 1)`. -/
private theorem log_one_sub_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - Real.log (1 - t)
  have hderiv : ∀ t : ℝ, t < 1 → HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t ht1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht1)
    have h1 : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - t) t := by
      have ha : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        exact h.congr_deriv (by ring)
      exact ha.sub hb
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact hlin.log h1t
    exact (h1.sub h2).congr_deriv (by field_simp [h1t]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro t ht
      exact (hderiv t (lt_of_le_of_lt ht.2 hx1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans ht.2 hx1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := sub_pos.mpr (lt_trans ht.2 hx1)
      rw [(hderiv t (lt_trans ht.2 hx1)).deriv]
      positivity
  have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [g, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.log_one] at hle
  linarith

/-- **Counterexample to the literal statement of Fact 7 (`fact:bias_independent`,
`AL_june26.tex:348-352`)**: for every positive constant `c`, there exist `1 ≤ w ≤ v ≤ u` and
`σ ∈ (0, 1)` satisfying `σ^(-w) ln(u / ln 2) ≤ v ≤ σ^(-w) ln(u / ln 2) + 1` for which
`|bias(u, v, w, σ) - 1/2| > c · σ^w`. The discrepancy arises in `AL_june26.tex:1150`, where
expanding `(ln(u/ln 2) + σ^w)(1 + c σ^w)` omits the `c σ^w ln(u/ln 2)` cross term. -/
theorem fact_bias_independent_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ (u v w : ℕ) (σ : ℝ),
      1 ≤ w ∧ w ≤ v ∧ v ≤ u ∧ 0 < σ ∧ σ < 1 ∧
      σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ) ∧
      (v : ℝ) ≤ σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) + 1 ∧
      c * σ ^ w < |targetBias u v w σ - 1 / 2| := by
  obtain ⟨w, hw0⟩ := exists_nat_gt (4 * c)
  have hw1 : 1 ≤ w := by
    have hpos : (0 : ℝ) < w := by linarith
    exact_mod_cast (Nat.cast_pos.mp hpos)
  have hcw : c * (1 / 2 : ℝ) ^ w < 1 / 4 := by
    have h2w : (4 * c : ℝ) < (2 : ℝ) ^ w := by
      calc (4 * c : ℝ) < w := hw0
        _ < (2 : ℝ) ^ w := by exact_mod_cast Nat.lt_two_pow_self
    have h2pos : (0 : ℝ) < 2 ^ w := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ h2pos]
    linarith
  set M : ℝ := 4 * (2 : ℝ) ^ w
  set u : ℕ := Nat.ceil (Real.exp M) + 2
  have hu_ge_exp : Real.exp M ≤ (u : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp M)
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ u := by exact_mod_cast Nat.le_add_right _ 2
    linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt_one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL_ge : M ≤ Real.log ((u : ℝ) / Real.log 2) := by
    have hu_div : Real.exp M ≤ (u : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hln2_pos]
      calc Real.exp M * Real.log 2 ≤ Real.exp M * 1 :=
            mul_le_mul_of_nonneg_left hln2_lt_one.le (Real.exp_pos M).le
        _ = Real.exp M := mul_one _
        _ ≤ u := hu_ge_exp
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log ((u : ℝ) / Real.log 2) := Real.log_le_log (Real.exp_pos M) hu_div
  have hL_nonneg : 0 ≤ Real.log ((u : ℝ) / Real.log 2) :=
    le_trans (by positivity : (0 : ℝ) ≤ M) hL_ge
  set target : ℝ := (2 : ℝ) ^ w * Real.log ((u : ℝ) / Real.log 2)
  set v : ℕ := Nat.ceil target
  have hv_lo : target ≤ (v : ℝ) := Nat.le_ceil target
  have hv_hi : (v : ℝ) ≤ target + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hL_nonneg)).le
  have hwu : w ≤ v := by
    have h1 : (w : ℝ) ≤ target := by
      have hw_le : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.lt_two_pow_self.le
      have hL1 : 1 ≤ Real.log ((u : ℝ) / Real.log 2) := by
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
        linarith
      calc (w : ℝ) ≤ (2 : ℝ) ^ w * 1 := by linarith
        _ ≤ target := mul_le_mul_of_nonneg_left hL1 (by positivity)
    exact_mod_cast h1.trans hv_lo
  have hvu : v ≤ u := by
    have hu_pos : (0 : ℝ) < u := by positivity
    have hlog_u_le : Real.log ((u : ℝ) / Real.log 2) ≤ Real.sqrt (u : ℝ) := by
      have hln2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : (u : ℝ) / Real.log 2 ≤ 2 * u := by
        rw [div_le_iff₀ hln2_pos]
        nlinarith
      have hu_big : (64 : ℝ) ≤ u := by
        have hM8 : (8 : ℝ) ≤ M := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw1
          linarith
        have hexp8 : (64 : ℝ) ≤ Real.exp 8 := by
          have h : 1 + 8 + (8 : ℝ) ^ 2 / 2 + (8 : ℝ) ^ 3 / 6 ≤ Real.exp 8 := by
            simpa [Finset.sum_range_succ, Nat.factorial] using
              Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 4
          linarith
        exact hexp8.trans ((Real.exp_le_exp.mpr hM8).trans hu_ge_exp)
      have hlog_le : Real.log (2 * (u : ℝ)) ≤ Real.sqrt (u : ℝ) := by
        set s := Real.sqrt (u : ℝ)
        have hs8 : 8 ≤ s := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hexp : 2 * s ^ 2 ≤ Real.exp s := by
          have h5 : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 ≤ Real.exp s := by
            simpa [Finset.sum_range_succ, Nat.factorial] using
              Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ s) 5
          have hquad : 2 * s ^ 2 ≤ s ^ 4 / 24 := by
            have hs2 : 48 ≤ s ^ 2 := by nlinarith
            nlinarith [sq_nonneg s]
          have hpos3 : 0 ≤ s ^ 3 / 6 := by positivity
          nlinarith
        have hs2 : s ^ 2 = (u : ℝ) := Real.sq_sqrt hu_pos.le
        rw [hs2] at hexp
        calc Real.log (2 * (u : ℝ)) ≤ Real.log (Real.exp s) :=
              Real.log_le_log (by positivity) hexp
          _ = s := Real.log_exp s
      exact (Real.log_le_log (by positivity) hdiv).trans hlog_le
    have h2w_le : (2 : ℝ) ^ w ≤ Real.sqrt (u : ℝ) / 2 := by
      have hsq : (2 * (2 : ℝ) ^ w) ^ 2 ≤ (u : ℝ) := by
        have h3 : 1 + M + M ^ 2 / 2 ≤ Real.exp M := by
          simpa [Finset.sum_range_succ, Nat.factorial] using
            Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ M) 3
        have h4 : (2 * (2 : ℝ) ^ w) ^ 2 ≤ 1 + M + M ^ 2 / 2 := by
          dsimp only [M]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) w]
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      linarith
    have htarget_le : target + 1 ≤ (u : ℝ) := by
      have hu_ge2 : (2 : ℝ) ≤ u := by
        have h1 : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp (by positivity)
        have h2 : (Nat.ceil (Real.exp M) : ℝ) + 2 = (u : ℝ) := by push_cast [u]; ring
        have h3 := Nat.le_ceil (Real.exp M)
        linarith
      calc target + 1 = (2 : ℝ) ^ w * Real.log ((u : ℝ) / Real.log 2) + 1 := rfl
        _ ≤ (Real.sqrt (u : ℝ) / 2) * Real.sqrt (u : ℝ) + 1 := by
              have := mul_le_mul h2w_le hlog_u_le hL_nonneg (by positivity)
              linarith
        _ = (u : ℝ) / 2 + 1 := by
              rw [div_mul_eq_mul_div, Real.mul_self_sqrt hu_pos.le]
        _ ≤ (u : ℝ) := by linarith
    exact_mod_cast hv_hi.trans htarget_le
  refine ⟨u, v, w, 1 / 2, hw1, hwu, hvu, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simpa [target] using hv_lo
  · simpa [target] using hv_hi
  · set x : ℝ := (1 / 2 : ℝ) ^ w
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hp_le : tribeZeroProb v w (1 / 2) ≤ (Real.log 2 / u) * Real.exp (-2) := by
      rw [tribeZeroProb]
      have hlogp : Real.log ((1 - x) ^ v) ≤ Real.log ((Real.log 2 / u) * Real.exp (-2)) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_div hln2_pos.ne' (by positivity : (u : ℝ) ≠ 0), Real.log_exp]
        have hq := log_one_sub_le_quad hx0.le hx1
        have h2x : (2 : ℝ) ^ w * x = 1 := by
          simp only [x, one_div, inv_pow]
          exact mul_inv_cancel₀ (by positivity)
        have hvx : Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ) * x := by
          have htx : target * x = Real.log ((u : ℝ) / Real.log 2) := by
            calc target * x = ((2 : ℝ) ^ w * x) * Real.log ((u : ℝ) / Real.log 2) := by
                  simp only [target]; ring
              _ = Real.log ((u : ℝ) / Real.log 2) := by rw [h2x, one_mul]
          calc Real.log ((u : ℝ) / Real.log 2) = target * x := htx.symm
            _ ≤ (v : ℝ) * x := mul_le_mul_of_nonneg_right hv_lo hx0.le
        have hvx2 : 2 ≤ (v : ℝ) * (x ^ 2 / 2) := by
          have hM' : 4 ≤ x * Real.log ((u : ℝ) / Real.log 2) := by
            have hxm : x * M = 4 := by
              calc x * M = 4 * ((2 : ℝ) ^ w * x) := by simp only [M]; ring
                _ = 4 := by rw [h2x, mul_one]
            calc (4 : ℝ) = x * M := hxm.symm
              _ ≤ x * Real.log ((u : ℝ) / Real.log 2) :=
                mul_le_mul_of_nonneg_left hL_ge hx0.le
          have hmul : 4 ≤ (v : ℝ) * x ^ 2 := by
            calc (4 : ℝ) ≤ x * Real.log ((u : ℝ) / Real.log 2) := hM'
              _ ≤ x * ((v : ℝ) * x) := mul_le_mul_of_nonneg_left hvx hx0.le
              _ = (v : ℝ) * x ^ 2 := by ring
          linarith
        have hlog_inv : Real.log (Real.log 2) - Real.log (u : ℝ) =
            -Real.log ((u : ℝ) / Real.log 2) := by
          rw [Real.log_div (by positivity : (u : ℝ) ≠ 0) hln2_pos.ne']; ring
        rw [hlog_inv]
        have hstep : (v : ℝ) * Real.log (1 - x) ≤ (v : ℝ) * (-x - x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg v)
        linarith
      exact (Real.log_le_log_iff (pow_pos h1x v) (by positivity)).mp hlogp
    have hp0 : 0 ≤ tribeZeroProb v w (1 / 2) := pow_nonneg h1x.le v
    have hp1 : tribeZeroProb v w (1 / 2) ≤ 1 := pow_le_one₀ h1x.le (by linarith)
    have hbias_ge : 1 - (u : ℝ) * tribeZeroProb v w (1 / 2) ≤ targetBias u v w (1 / 2) := by
      rw [targetBias]
      have hber := one_add_mul_le_pow (a := -tribeZeroProb v w (1 / 2)) (by linarith) u
      simpa only [sub_eq_add_neg, mul_neg] using hber
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hup : (u : ℝ) * tribeZeroProb v w (1 / 2) ≤ 1 / 5 := by
      have hu_pos : (0 : ℝ) < u := by positivity
      calc (u : ℝ) * tribeZeroProb v w (1 / 2)
          ≤ (u : ℝ) * ((Real.log 2 / u) * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_left hp_le hu_pos.le
        _ = Real.log 2 * Real.exp (-2) := by field_simp [hu_pos.ne']
        _ ≤ 1 * (1 / 5) := mul_le_mul hln2_lt_one.le hexp_neg2 (Real.exp_pos _).le zero_le_one
        _ = 1 / 5 := one_mul _
    have hbias_ge' : 3 / 10 ≤ targetBias u v w (1 / 2) - 1 / 2 := by linarith
    calc c * (1 / 2 : ℝ) ^ w < 1 / 4 := hcw
      _ < 3 / 10 := by norm_num
      _ ≤ targetBias u v w (1 / 2) - 1 / 2 := hbias_ge'
      _ ≤ |targetBias u v w (1 / 2) - 1 / 2| := le_abs_self _

/-- **Repaired Fact 7 (`fact:bias_independent`, `AL_june26.tex:348-352`)**: for `1 ≤ w ≤ v ≤ u`
and `σ ∈ (0, 1)` with `σ^(-w) ln(u / ln 2) ≤ v ≤ σ^(-w) ln(u / ln 2) + 1`, we have the sharp
bound `|bias(u, v, w, σ) - 1/2| ≤ 3 σ^w (ln(u / ln 2) + 1)`. -/
theorem fact_bias_independent_repaired {u v w : ℕ} {σ : ℝ}
    (hw : 1 ≤ w) (hwv : w ≤ v) (hvu : v ≤ u) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hv_lo : σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ))
    (hv_hi : (v : ℝ) ≤ σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) + 1) :
    |targetBias u v w σ - 1 / 2| ≤
      3 * σ ^ w * (Real.log ((u : ℝ) / Real.log 2) + 1) := by
  set x : ℝ := σ ^ w
  set L : ℝ := Real.log ((u : ℝ) / Real.log 2)
  have hx0 : 0 < x := pow_pos hσ0 w
  have hx1 : x < 1 := pow_lt_one₀ hσ0.le hσ1 (by omega)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (hw.trans (hwv.trans hvu))
  have hL0 : 0 < L := by
    apply Real.log_pos
    rw [one_lt_div hln2_pos]
    linarith
  have hp0 : 0 ≤ tribeZeroProb v w σ := pow_nonneg (sub_nonneg.mpr hx1.le) v
  have hp1 : tribeZeroProb v w σ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1.le) (by linarith)
  have hbias_mem : targetBias u v w σ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hp1) u, pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)⟩
  have hbias_triv : |targetBias u v w σ - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hbias_mem.1, hbias_mem.2]
  by_cases hbig : 1 / 2 ≤ x ∨ 1 < 2 * x * (L + 1)
  · rcases hbig with hxbig | hbig2
    · calc |targetBias u v w σ - 1 / 2| ≤ 1 / 2 := hbias_triv
        _ ≤ 3 * x * (L + 1) := by nlinarith
    · calc |targetBias u v w σ - 1 / 2| ≤ 1 / 2 := hbias_triv
        _ ≤ 3 * x * (L + 1) := by linarith
  push Not at hbig
  obtain ⟨hx_half, hxL_le⟩ := hbig
  have hvx_lo : L ≤ (v : ℝ) * x := by
    have hinv : σ⁻¹ ^ w * x = 1 := by
      simp only [x, ← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
    calc L = σ⁻¹ ^ w * L * x := by rw [mul_right_comm, hinv, one_mul]
      _ ≤ (v : ℝ) * x := mul_le_mul_of_nonneg_right hv_lo hx0.le
  have hinv_u_le : 1 / (u : ℝ) ≤ 3 * x := by
    rcases Nat.eq_or_lt_of_le (hw.trans (hwv.trans hvu)) with hu_eq | hu2
    · have hv_eq : v = 1 := by omega
      have hL_eq : L = Real.log (1 / Real.log 2) := by
        simp only [L, ← hu_eq, Nat.cast_one]
      have hln_inv : 1 / 3 < Real.log (1 / Real.log 2) := by
        rw [Real.log_div one_ne_zero hln2_pos.ne', Real.log_one, zero_sub]
        have hlt : Real.log 2 < Real.exp (-1 / 3) := by
          have h3 : Real.exp 1 < (10 / 7 : ℝ) ^ 3 := by
            have := Real.exp_one_lt_d9
            norm_num at this ⊢; linarith
          have he13 : Real.exp (1 / 3 : ℝ) < 10 / 7 := by
            by_contra hge
            push Not at hge
            have hpow : (10 / 7 : ℝ) ^ 3 ≤ Real.exp (1 / 3 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by norm_num) hge 3
            rw [← Real.exp_nat_mul] at hpow
            norm_num at hpow
            linarith
          have hexp_inv : (7 / 10 : ℝ) < Real.exp (-1 / 3 : ℝ) := by
            rw [neg_div, Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            linarith
          linarith
        have hloglt := Real.log_lt_log hln2_pos hlt
        rw [Real.log_exp] at hloglt
        linarith
      rw [hL_eq, hv_eq, Nat.cast_one, one_mul] at hvx_lo
      rw [← hu_eq, Nat.cast_one, div_one]
      linarith
    · have hL_ge1 : 1 ≤ L := by
        have h2 : Real.exp 1 ≤ (u : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hln2_pos]
          have hu2' : (2 : ℝ) ≤ u := by exact_mod_cast hu2
          have he1 := Real.exp_one_lt_d9
          nlinarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ L := Real.log_le_log (Real.exp_pos 1) h2
      have hux : 1 ≤ (u : ℝ) * x := by
        calc (1 : ℝ) ≤ L := hL_ge1
          _ ≤ (v : ℝ) * x := hvx_lo
          _ ≤ (u : ℝ) * x := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvu) hx0.le
      rw [div_le_iff₀ (by positivity)]
      linarith
  have one_sub_ge_exp : ∀ {t : ℝ}, 0 ≤ t → t < 1 → Real.exp (-t / (1 - t)) ≤ 1 - t := by
    intro t _ ht1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have h := Real.add_one_le_exp (t / (1 - t))
    have hsum : t / (1 - t) + 1 = 1 / (1 - t) := by field_simp [h1t.ne']; ring
    rw [hsum, one_div] at h
    rw [neg_div, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) h1t).mpr h
  have hlower : 1 / 2 - 3 * x * (L + 1) ≤ targetBias u v w σ := by
    have hp_le : tribeZeroProb v w σ ≤ Real.log 2 / u := by
      calc tribeZeroProb v w σ = (1 - x) ^ v := rfl
        _ ≤ Real.exp (-x) ^ v :=
            pow_le_pow_left₀ (sub_nonneg.mpr hx1.le) (by linarith [Real.add_one_le_exp (-x)]) v
        _ = Real.exp (-(v : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.log 2 / u := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    set y : ℝ := Real.log 2 / u
    have hy0 : 0 ≤ y := by positivity
    have hy_lt : y < 0.7 := by
      calc y = Real.log 2 / u := rfl
        _ ≤ Real.log 2 / 1 := div_le_div_of_nonneg_left hln2_pos.le zero_lt_one hu1
        _ = Real.log 2 := div_one _
        _ < 0.7 := hln2_lt
    have h1y_ge : 0.3 < 1 - y := by linarith
    have hbias_ge : Real.exp (-(u : ℝ) * (y / (1 - y))) ≤ targetBias u v w σ := by
      calc Real.exp (-(u : ℝ) * (y / (1 - y)))
          = Real.exp (-y / (1 - y)) ^ u := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - y) ^ u :=
            pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp hy0 (by linarith)) u
        _ ≤ (1 - tribeZeroProb v w σ) ^ u :=
            pow_le_pow_left₀ (by linarith) (by linarith) u
    have hexp_arg : -(Real.log 2) - 2 / (u : ℝ) ≤ -(u : ℝ) * (y / (1 - y)) := by
      have hdecomp : y / (1 - y) = y + y ^ 2 / (1 - y) := by field_simp [h1y_ge.ne']; ring
      rw [hdecomp, mul_add]
      have huy : (u : ℝ) * y = Real.log 2 := mul_div_cancel₀ _ (by positivity)
      have huy2 : (u : ℝ) * (y ^ 2 / (1 - y)) ≤ 2 / (u : ℝ) := by
        have hsq : (u : ℝ) * y ^ 2 = (Real.log 2) ^ 2 / u := by
          simp only [y]; field_simp [show (u : ℝ) ≠ 0 by positivity]
        calc (u : ℝ) * (y ^ 2 / (1 - y))
            = ((u : ℝ) * y ^ 2) / (1 - y) := by ring
          _ = ((Real.log 2) ^ 2 / u) / (1 - y) := by rw [hsq]
          _ ≤ ((0.7 : ℝ) ^ 2 / u) / 0.3 := by gcongr
          _ ≤ 2 / (u : ℝ) := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      linarith
    have hstep : 1 / 2 - 1 / (u : ℝ) ≤ Real.exp (-(Real.log 2) - 2 / (u : ℝ)) := by
      rw [show -(Real.log 2) - 2 / (u : ℝ) = -(Real.log 2) + -(2 / (u : ℝ)) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div]
      have hlin : 1 - 2 / (u : ℝ) ≤ Real.exp (-(2 / (u : ℝ))) := by
        linarith [Real.add_one_le_exp (-(2 / (u : ℝ)))]
      have hhalf : (1 / 2 : ℝ) * (1 - 2 / (u : ℝ)) = 1 / 2 - 1 / (u : ℝ) := by ring
      linarith
    have h3 : 1 / (u : ℝ) ≤ 3 * x * (L + 1) := by
      calc 1 / (u : ℝ) ≤ 3 * x := hinv_u_le
        _ ≤ 3 * x * (L + 1) := by nlinarith
    linarith [hbias_ge, Real.exp_le_exp.mpr hexp_arg, hstep]
  have hupper : targetBias u v w σ ≤ 1 / 2 + 3 * x * (L + 1) := by
    have hvx_hi : (v : ℝ) * x ≤ L + x := by
      have hinv : σ⁻¹ ^ w * x = 1 := by
        simp only [x, ← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
      calc (v : ℝ) * x ≤ (σ⁻¹ ^ w * L + 1) * x := mul_le_mul_of_nonneg_right hv_hi hx0.le
        _ = (σ⁻¹ ^ w * x) * L + x := by ring
        _ = L + x := by rw [hinv, one_mul]
    have h1x_half : 1 / 2 < 1 - x := by linarith
    have hp_ge : (Real.log 2 / u) * (1 - 2 * x * (L + 1)) ≤ tribeZeroProb v w σ := by
      have harg : -L - 2 * x * (L + 1) ≤ -(v : ℝ) * (x / (1 - x)) := by
        have hfrac : x / (1 - x) ≤ x * (1 + 2 * x) := by
          rw [div_le_iff₀ (by linarith)]
          have : x * (1 + 2 * x) * (1 - x) - x = x ^ 2 * (1 - 2 * x) := by ring
          nlinarith [sq_nonneg x]
        have h1 : (v : ℝ) * (x / (1 - x)) ≤ (L + x) * (1 + 2 * x) := by
          calc (v : ℝ) * (x / (1 - x)) ≤ (v : ℝ) * (x * (1 + 2 * x)) :=
                mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg v)
            _ = ((v : ℝ) * x) * (1 + 2 * x) := by ring
            _ ≤ (L + x) * (1 + 2 * x) := mul_le_mul_of_nonneg_right hvx_hi (by positivity)
        nlinarith
      calc (Real.log 2 / u) * (1 - 2 * x * (L + 1))
          ≤ Real.exp (-L) * Real.exp (-(2 * x * (L + 1))) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            exact mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp (-(2 * x * (L + 1)))]) (by positivity)
        _ = Real.exp (-L - 2 * x * (L + 1)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(v : ℝ) * (x / (1 - x))) := Real.exp_le_exp.mpr harg
        _ = Real.exp (-x / (1 - x)) ^ v := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - x) ^ v := pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp hx0.le hx1) v
    have hup_ge : Real.log 2 * (1 - 2 * x * (L + 1)) ≤ (u : ℝ) * tribeZeroProb v w σ := by
      have hu_pos : (0 : ℝ) < u := by positivity
      calc Real.log 2 * (1 - 2 * x * (L + 1))
          = (u : ℝ) * ((Real.log 2 / u) * (1 - 2 * x * (L + 1))) := by
            field_simp [hu_pos.ne']
        _ ≤ (u : ℝ) * tribeZeroProb v w σ := mul_le_mul_of_nonneg_left hp_ge hu_pos.le
    have hbias_le : targetBias u v w σ ≤ Real.exp (-(u : ℝ) * tribeZeroProb v w σ) := by
      calc (1 - tribeZeroProb v w σ) ^ u
          ≤ Real.exp (-tribeZeroProb v w σ) ^ u :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp1)
              (by linarith [Real.add_one_le_exp (-tribeZeroProb v w σ)]) u
        _ = Real.exp (-(u : ℝ) * tribeZeroProb v w σ) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    set t : ℝ := 2 * Real.log 2 * x * (L + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have : t = Real.log 2 * (2 * x * (L + 1)) := by ring
      rw [this]
      nlinarith
    have hexp_t : Real.exp t ≤ 1 + 2 * t := by
      have hconv : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
        have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
        simpa [smul_eq_mul] using this
      simp only [Real.exp_zero, mul_one] at hconv
      nlinarith [Real.exp_one_lt_d9]
    calc targetBias u v w σ
        ≤ Real.exp (-(u : ℝ) * tribeZeroProb v w σ) := hbias_le
      _ ≤ Real.exp (-(Real.log 2) + t) := by
          apply Real.exp_le_exp.mpr
          have : -(Real.log 2 * (1 - 2 * x * (L + 1))) = -(Real.log 2) + t := by
            simp only [t]; ring
          linarith
      _ = (1 / 2) * Real.exp t := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ (1 / 2) * (1 + 2 * t) := by gcongr
      _ = 1 / 2 + t := by ring
      _ ≤ 1 / 2 + 3 * x * (L + 1) := by
          have : t = (2 * Real.log 2) * (x * (L + 1)) := by simp only [t]; ring
          rw [this]
          nlinarith [mul_nonneg hx0.le (by linarith : 0 ≤ L + 1)]
  rw [abs_le]
  constructor <;> linarith

/-! ### Samplers (`def:sampler`), Claim 9, Fact 10, Fact 11, and `d`-Designs -/

/-- The coordinate sum `F(y) = ∑ k, (f k (y k)).toNat` associated to binary functions
`f : Fin w → Fin v → Bool`. -/
@[expose] def coordSum {v w : ℕ} (f : Fin w → Fin v → Bool) (y : Fin w → Fin v) : ℕ :=
  ∑ k : Fin w, (f k (y k)).toNat

/-- Sum formula for `coordSum f y`. -/
theorem coordSum_eq_sum {v w : ℕ} (f : Fin w → Fin v → Bool) (y : Fin w → Fin v) :
    coordSum f y = ∑ k : Fin w, (f k (y k)).toNat := rfl

/-- `coordSum f y` counts the coordinates `k` where `f k (y k) = true`. -/
theorem coordSum_eq_card_filter {v w : ℕ} (f : Fin w → Fin v → Bool) (y : Fin w → Fin v) :
    coordSum f y = #(Finset.univ.filter fun k : Fin w => f k (y k) = true) := by
  simp only [coordSum, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => by cases f k (y k) <;> simp

/-- If `f` is identically `false`, then `coordSum f y = 0`. -/
theorem coordSum_eq_zero_of_eq_false {v w : ℕ} {f : Fin w → Fin v → Bool}
    (hf : ∀ k r, f k r = false) (y : Fin w → Fin v) : coordSum f y = 0 := by
  simp [coordSum, hf]

/-- The uniform expectation `μ = 𝔼_{y ∈ [v]^w}[F(y)] = (1 / v) ∑ k, ∑ r, (f k r).toNat`. -/
@[expose] noncomputable def coordMean {v w : ℕ} (f : Fin w → Fin v → Bool) : ℝ :=
  𝔼 y : Fin w → Fin v, (coordSum f y : ℝ)

/-- `coordMean f` equals the sum of the single-coordinate expectations `𝔼 r, (f k r).toNat`. -/
theorem coordMean_eq_sum_expect {v w : ℕ} [NeZero v] (f : Fin w → Fin v → Bool) :
    coordMean f = ∑ k : Fin w, 𝔼 r : Fin v, ((f k r).toNat : ℝ) := by
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  simp only [coordMean, coordSum, Nat.cast_sum, expect_sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Cslib.Probability.PMF.sum_pi_mul_eval
    (p := fun _ : Fin w => uniformOfFintype (Fin v)) k (fun r : Fin v => ((f k r).toNat : ℝ))
  rw [Cslib.Probability.PMF.sum_pi_uniformOfFintype_toReal_mul,
    Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul] at h
  exact h

/-- `coordMean f` is always nonnegative. -/
theorem coordMean_nonneg {v w : ℕ} (f : Fin w → Fin v → Bool) : 0 ≤ coordMean f :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

/-- `coordMean f` in explicit counting form `(∑ k, #{r | f k r = true}) / v`. -/
theorem coordMean_eq_sum_card_div {v w : ℕ} [NeZero v] (f : Fin w → Fin v → Bool) :
    coordMean f = (∑ k : Fin w, (#(Finset.univ.filter fun r : Fin v => f k r = true) : ℝ)) / v := by
  rw [coordMean_eq_sum_expect, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases f k r <;> simp

/-- `G : [u] → [v]^w` is an `(α, β)`-sampler with constant `c` (Definition 8, `def:sampler`) if
for all `f : Fin w → Fin v → Bool` with `μ = 𝔼[F] ≤ 1 / (α · β · ln u)`,
`𝔼_{i ∈ [u]}[α ^ F(G(i))] ≤ exp (c · β · α · μ)`. -/
@[expose] def IsSampler {u v w : ℕ} (G : Fin u → Fin w → Fin v) (α β c : ℝ) : Prop :=
  ∀ f : Fin w → Fin v → Bool,
    coordMean f ≤ 1 / (α * β * Real.log u) →
    𝔼 i : Fin u, α ^ coordSum f (G i) ≤ Real.exp (c * β * α * coordMean f)

/-- The nonzero-indicator sampler condition from Claim 9 (`claim:equivalent-definition`):
`𝔼_{i ∈ [u]}[α ^ F(G(i)) · 1_{F(G(i)) ≠ 0}] ≤ c · β · α · μ`. -/
@[expose] def IsSamplerNonzero {u v w : ℕ} (G : Fin u → Fin w → Fin v) (α β c : ℝ) : Prop :=
  ∀ f : Fin w → Fin v → Bool,
    coordMean f ≤ 1 / (α * β * Real.log u) →
    𝔼 i : Fin u, (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) ≤
      c * β * α * coordMean f

/-- **Claim 9, backward direction (`claim:equivalent-definition`, `AL_june26.tex:371-377`)**:
`IsSamplerNonzero` implies `IsSampler` with the same constant `c`. -/
theorem IsSamplerNonzero.to_isSampler {u v w : ℕ} {G : Fin u → Fin w → Fin v}
    {α β c : ℝ} (hu : 0 < u) (h : IsSamplerNonzero G α β c) :
    IsSampler G α β c := by
  have : Nonempty (Fin u) := ⟨⟨0, hu⟩⟩
  intro f hμ
  have hsplit : ∀ i : Fin u,
      α ^ coordSum f (G i) ≤ 1 + if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0 := by
    intro i
    by_cases h0 : coordSum f (G i) = 0
    · simp [h0]
    · simp [h0]
  calc 𝔼 i : Fin u, α ^ coordSum f (G i)
      ≤ 𝔼 i : Fin u, (1 + if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) :=
        Finset.expect_le_expect fun i _ => hsplit i
    _ = 1 + 𝔼 i : Fin u, (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ 1 + c * β * α * coordMean f := add_le_add_right (h f hμ) 1
    _ ≤ Real.exp (c * β * α * coordMean f) := by
        linarith [Real.add_one_le_exp (c * β * α * coordMean f)]

/-- **Claim 9, forward direction (`claim:equivalent-definition`, `AL_june26.tex:371-377`)**:
for `u ≥ 2` and `α > 1`, `IsSampler G α β c` implies `IsSamplerNonzero` with explicit constant
`(α / (α - 1)) * exp (c / ln 2) * c`. -/
theorem IsSampler.to_isSamplerNonzero {u v w : ℕ} {G : Fin u → Fin w → Fin v}
    {α β c : ℝ} (hu : 2 ≤ u) (hα : 1 < α) (hβ : 0 < β) (hc : 0 < c)
    (h : IsSampler G α β c) :
    IsSamplerNonzero G α β ((α / (α - 1)) * Real.exp (c / Real.log 2) * c) := by
  have : Nonempty (Fin u) := ⟨⟨0, by omega⟩⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlnu : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) (by exact_mod_cast hu)
  have hlnu_pos : 0 < Real.log u := hln2.trans_le hlnu
  intro f hμ
  have hpt : ∀ i : Fin u,
      ((α - 1) / α) * (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) ≤
        α ^ coordSum f (G i) - 1 := by
    intro i
    rcases Nat.eq_zero_or_pos (coordSum f (G i)) with h0 | hpos
    · simp [h0]
    · simp only [ne_eq, hpos.ne', not_false_eq_true, ↓reduceIte]
      have hge : 1 ≤ α ^ (coordSum f (G i) - 1) := one_le_pow₀ hα.le
      have hpow : α ^ coordSum f (G i) = α * α ^ (coordSum f (G i) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow]
      have heq : (α - 1) / α * (α * α ^ (coordSum f (G i) - 1)) =
          (α - 1) * α ^ (coordSum f (G i) - 1) := by
        field_simp [hα0.ne']
      rw [heq]
      nlinarith
  have hexp_sub :
      ((α - 1) / α) * 𝔼 i : Fin u,
        (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) ≤
      Real.exp (c * β * α * coordMean f) - 1 := by
    calc ((α - 1) / α) * 𝔼 i : Fin u,
            (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0)
        = 𝔼 i : Fin u, ((α - 1) / α) *
            (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0) :=
          Finset.mul_expect Finset.univ _ _
      _ ≤ 𝔼 i : Fin u, (α ^ coordSum f (G i) - 1) :=
          Finset.expect_le_expect fun i _ => hpt i
      _ = (𝔼 i : Fin u, α ^ coordSum f (G i)) - 1 := by
          rw [Finset.expect_sub_distrib, Fintype.expect_const]
      _ ≤ Real.exp (c * β * α * coordMean f) - 1 := sub_le_sub_right (h f hμ) 1
  set t : ℝ := c * β * α * coordMean f
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) (coordMean_nonneg f)
  have ht_le : t ≤ c / Real.log 2 := by
    have h1 : t ≤ c / Real.log u := by
      have hmul : α * β * coordMean f ≤ 1 / Real.log u := by
        have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ α * β)
        refine this.trans_eq ?_
        field_simp [hα0.ne', hβ.ne', hlnu_pos.ne']
      calc t = c * (α * β * coordMean f) := by ring
        _ ≤ c * (1 / Real.log u) := mul_le_mul_of_nonneg_left hmul hc.le
        _ = c / Real.log u := by ring
    exact h1.trans (div_le_div_of_nonneg_left hc.le hln2 hlnu)
  have hexp_lin : Real.exp t - 1 ≤ Real.exp (c / Real.log 2) * t := by
    have h1 := Real.add_one_le_exp (-t)
    have h2 : (1 - t) * Real.exp t ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have h3 : Real.exp t - 1 ≤ t * Real.exp t := by linarith
    calc Real.exp t - 1 ≤ t * Real.exp t := h3
      _ ≤ t * Real.exp (c / Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_le) ht0
      _ = Real.exp (c / Real.log 2) * t := mul_comm _ _
  have hmul_pos := mul_le_mul_of_nonneg_left (hexp_sub.trans hexp_lin) (div_nonneg hα0.le hα1.le)
  have hcancel : (α / (α - 1)) * ((α - 1) / α) = 1 := by field_simp [hα0.ne', hα1.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul_pos
  exact hmul_pos.trans_eq (by simp only [t]; ring)

/-- Specialization of Claim 9 (`claim:equivalent-definition`) for `α ≥ 2`, giving a constant
independent of `α`. -/
theorem IsSampler.to_isSamplerNonzero_of_two_le {u v w : ℕ} {G : Fin u → Fin w → Fin v}
    {α β c : ℝ} (hu : 2 ≤ u) (hα : 2 ≤ α) (hβ : 0 < β) (hc : 0 < c)
    (h : IsSampler G α β c) :
    IsSamplerNonzero G α β (2 * Real.exp (c / Real.log 2) * c) := by
  have hα1 : 1 < α := by linarith
  have h1 := h.to_isSamplerNonzero hu hα1 hβ hc
  intro f hμ
  have hratio : α / (α - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc 𝔼 i : Fin u, (if coordSum f (G i) ≠ 0 then α ^ coordSum f (G i) else 0)
      ≤ ((α / (α - 1)) * Real.exp (c / Real.log 2) * c) * β * α * coordMean f := h1 f hμ
    _ ≤ (2 * Real.exp (c / Real.log 2) * c) * β * α * coordMean f := by
        have hμ0 : 0 ≤ coordMean f := coordMean_nonneg f
        gcongr

/-- **Fact 11 (`fact:nonzero-to-zero`, `AL_june26.tex:386-390`)**: for independent `{0, 1}`-valued
random variables `X_k = f_k(y_k)` under any product PMF `pi p` with `μ = 𝔼[X]` and `α > 1`
satisfying `α μ ≤ 1`, we have `𝔼[α^X] ≤ exp(α μ)` and `𝔼[α^X · 1_{X ≠ 0}] ≤ 2 α μ`. -/
theorem fact_nonzero_to_zero {w : ℕ} {γ : Fin w → Type*} [∀ k, Fintype (γ k)]
    (p : ∀ k, PMF (γ k)) (f : ∀ k, γ k → Bool) {α : ℝ} (hα : 1 < α)
    (hαμ : α * (∑ k : Fin w, ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ)) ≤ 1) :
    let X : (∀ k, γ k) → ℕ := fun y => ∑ k : Fin w, (f k (y k)).toNat
    let μ : ℝ := ∑ k : Fin w, ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ)
    (∑ y, (pi p y).toReal * α ^ X y ≤ Real.exp (α * μ)) ∧
      (∑ y, (pi p y).toReal * (if X y ≠ 0 then α ^ X y else 0) ≤ 2 * α * μ) := by
  intro X μ
  have hμk_nonneg : ∀ k : Fin w, 0 ≤ ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ) :=
    fun k => Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun k _ => hμk_nonneg k
  have hfactor :
      ∑ y : ∀ k, γ k, (pi p y).toReal * α ^ X y =
        ∏ k : Fin w, (1 + (α - 1) * ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ)) := by
    have hpow : ∀ y : ∀ k, γ k,
        (pi p y).toReal * α ^ X y = ∏ k : Fin w, (p k (y k)).toReal * α ^ (f k (y k)).toNat := by
      intro y
      rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp_rw [hpow]
    rw [← Fintype.prod_sum fun k (a : γ k) => (p k a).toReal * α ^ (f k a).toNat]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpt : ∀ a : γ k,
        (p k a).toReal * α ^ (f k a).toNat =
          (p k a).toReal + (α - 1) * ((p k a).toReal * ((f k a).toNat : ℝ)) := by
      intro a
      cases f k a <;> simp
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal (p k)]
  have hmgf_sharp :
      ∑ y : ∀ k, γ k, (pi p y).toReal * α ^ X y ≤ Real.exp ((α - 1) * μ) := by
    rw [hfactor]
    calc ∏ k : Fin w, (1 + (α - 1) * ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ))
        ≤ ∏ k : Fin w, Real.exp ((α - 1) * ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ)) := by
          gcongr with k _
          linarith [Real.add_one_le_exp
            ((α - 1) * ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ))]
      _ = Real.exp (∑ k : Fin w, (α - 1) * ∑ a : γ k, (p k a).toReal * ((f k a).toNat : ℝ)) := by
          rw [Real.exp_sum]
      _ = Real.exp ((α - 1) * μ) := by rw [← Finset.mul_sum]
  constructor
  · exact hmgf_sharp.trans (Real.exp_le_exp.mpr (by nlinarith))
  · have hmarkov :
        ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then (1 : ℝ) else 0) ≤ μ := by
      have hmean : ∑ y : ∀ k, γ k, (pi p y).toReal * (X y : ℝ) = μ := by
        simp only [X, Nat.cast_sum]
        exact Cslib.Probability.PMF.sum_pi_mul_sum p (fun k a => ((f k a).toNat : ℝ))
      rw [← hmean]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases h0 : X y = 0
      · simp [h0]
      · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
        exact_mod_cast Nat.pos_of_ne_zero h0
    have hsplit :
        ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then α ^ X y else 0) =
          (∑ y : ∀ k, γ k, (pi p y).toReal * α ^ X y) - 1 +
            ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then (1 : ℝ) else 0) := by
      have h1 : (1 : ℝ) = ∑ y : ∀ k, γ k, (pi p y).toReal :=
        (Cslib.Probability.PMF.sum_toReal (pi p)).symm
      calc ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then α ^ X y else 0)
          = ∑ y : ∀ k, γ k, ((pi p y).toReal * α ^ X y - (pi p y).toReal +
              (pi p y).toReal * (if X y ≠ 0 then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h0 : X y = 0 <;> simp [h0]
        _ = (∑ y : ∀ k, γ k, (pi p y).toReal * α ^ X y) -
              (∑ y : ∀ k, γ k, (pi p y).toReal) +
              ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ y : ∀ k, γ k, (pi p y).toReal * α ^ X y) - 1 +
              ∑ y : ∀ k, γ k, (pi p y).toReal * (if X y ≠ 0 then (1 : ℝ) else 0) := by
            rw [← h1]
    set t : ℝ := (α - 1) * μ
    have ht0 : 0 ≤ t := mul_nonneg (by linarith) hμ_nonneg
    have ht1 : t ≤ 1 := by nlinarith
    have hexp_t : Real.exp t ≤ 1 + 2 * t := by
      have hconv : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
        have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
        simpa [smul_eq_mul] using this
      simp only [Real.exp_zero, mul_one] at hconv
      nlinarith [Real.exp_one_lt_d9]
    rw [hsplit]
    have : Real.exp t - 1 + μ ≤ 2 * α * μ := by
      have : 1 + 2 * t - 1 + μ = (2 * α - 1) * μ := by simp only [t]; ring
      nlinarith
    linarith

/-- **Fact 10 (`thm:sampler-intro-1-1`, `AL_june26.tex:380-383`)**: the identity map
`I : [v]^w → [v]^w` (indexed by `Fin (v ^ w)` via an equivalence `e`) is an `(α, 1)`-sampler
with constant `1` for every `α > 1` (in particular, a `(2, 1)`-sampler). -/
theorem fact_identity_is_sampler {v w : ℕ} [NeZero v] {α : ℝ} (hα : 1 < α)
    (e : Fin (v ^ w) ≃ (Fin w → Fin v)) :
    IsSampler (fun i => e i) α 1 1 := by
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  intro f _
  have heq :
      𝔼 i : Fin (v ^ w), α ^ coordSum f (e i) =
        𝔼 y : Fin w → Fin v, α ^ coordSum f y :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [heq]
  have hpi :
      𝔼 y : Fin w → Fin v, α ^ coordSum f y =
        ∑ y : Fin w → Fin v,
          (pi (fun _ : Fin w => uniformOfFintype (Fin v)) y).toReal *
            α ^ coordSum f y :=
    (Cslib.Probability.PMF.sum_pi_uniformOfFintype_toReal_mul _).symm
  rw [hpi]
  have hpow : ∀ y : Fin w → Fin v,
      (pi (fun _ : Fin w => uniformOfFintype (Fin v)) y).toReal * α ^ coordSum f y =
        ∏ k : Fin w, (uniformOfFintype (Fin v) (y k)).toReal * α ^ (f k (y k)).toNat := by
    intro y
    rw [coordSum, pi_apply, ENNReal.toReal_prod, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
  simp_rw [hpow]
  rw [← Fintype.prod_sum fun k (r : Fin v) =>
    (uniformOfFintype (Fin v) r).toReal * α ^ (f k r).toNat]
  have hterm : ∀ k : Fin w,
      ∑ r : Fin v, (uniformOfFintype (Fin v) r).toReal * α ^ (f k r).toNat =
        1 + (α - 1) * 𝔼 r : Fin v, ((f k r).toNat : ℝ) := by
    intro k
    have hpt : ∀ r : Fin v,
        (uniformOfFintype (Fin v) r).toReal * α ^ (f k r).toNat =
          (uniformOfFintype (Fin v) r).toReal +
            (α - 1) * ((uniformOfFintype (Fin v) r).toReal * ((f k r).toNat : ℝ)) := by
      intro r; cases f k r <;> simp
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      Cslib.Probability.PMF.sum_toReal (uniformOfFintype (Fin v)),
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
  simp_rw [hterm]
  calc ∏ k : Fin w, (1 + (α - 1) * 𝔼 r : Fin v, ((f k r).toNat : ℝ))
      ≤ ∏ k : Fin w, Real.exp ((α - 1) * 𝔼 r : Fin v, ((f k r).toNat : ℝ)) := by
        gcongr with k _
        linarith [Real.add_one_le_exp ((α - 1) * 𝔼 r : Fin v, ((f k r).toNat : ℝ))]
    _ = Real.exp (∑ k : Fin w, (α - 1) * 𝔼 r : Fin v, ((f k r).toNat : ℝ)) := by
        rw [Real.exp_sum]
    _ = Real.exp ((α - 1) * coordMean f) := by
        rw [← Finset.mul_sum, coordMean_eq_sum_expect]
    _ ≤ Real.exp (1 * 1 * α * coordMean f) := by
        apply Real.exp_le_exp.mpr
        nlinarith [coordMean_nonneg f]

/-- `G : [u] → [v]^w` is a `d`-design (Definition 13, `AL_june26.tex:411-414`) if
`|S(G(i), j) ∩ S(G(i'), j')| ≤ w - d` whenever `(i, j) ≠ (i', j')`. -/
@[expose] def IsDesign {u v w : ℕ} (G : Fin u → Fin w → Fin v) (d : ℝ) : Prop :=
  ∀ (i i' : Fin u) (j j' : Fin v), (i, j) ≠ (i', j') →
    (#(shiftedSet (G i) j ∩ shiftedSet (G i') j') : ℝ) ≤ (w : ℝ) - d

/-- `IsDesign` is antitone in the design parameter `d`. -/
theorem IsDesign.mono {u v w : ℕ} {G : Fin u → Fin w → Fin v} {d₁ d₂ : ℝ}
    (h : IsDesign G d₁) (hd : d₂ ≤ d₁) : IsDesign G d₂ :=
  fun i i' j j' hne => (h i i' j j' hne).trans (by linarith)

end Papers.arxiv_2406_19467
