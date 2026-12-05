module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.RandomProcess
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithms 1–5, Derivation-Path Consistency (Lemma 2), and Layer-Partitioned Repair

Formalizes Section 3 (`section:algorithm`, Algorithms 1–5, `main.tex:273-376`), **Lemma 2**
(`algoConsistentWithDerivationPath`, `main.tex:398-407`), and the sharp layer-partitioned
algorithmic repair restoring exact inter-layer independence between probability estimates and
downstream sample sets.

## Main definitions

* `Papers.arxiv_2406_16515.pmfIID`: `m` independent identically distributed draws from an
  arbitrary `PMF α`.
* `Papers.arxiv_2406_16515.NormalNFBDD.batchMean`, `NormalNFBDD.estOrProb`,
  `NormalNFBDD.updateOddTable`, `NormalNFBDD.updateEvenTable`: deterministic rational table
  updates for decision and `∨`-nodes (Algorithms 1 & 4).
* `Papers.arxiv_2406_16515.NormalNFBDD.unpartRun`,
  `NormalNFBDD.approxMCnFBDDcoreUnpart`: the original unpartitioned algorithm (Algorithms 1–5).
* `Papers.arxiv_2406_16515.NormalNFBDD.layeredTableLaw`, `NormalNFBDD.layeredRun`,
  `NormalNFBDD.approxMCnFBDDcoreLayered`: the repaired layer-partitioned algorithm using fresh
  independent sample-set groups at each even layer.

## Main results

* `Papers.arxiv_2406_16515.NormalNFBDD.algoConsistentWithDerivationPath_unpart` and
  `NormalNFBDD.algoConsistentWithDerivationPath_layered`: **Lemma 2**
  (`algoConsistentWithDerivationPath`, `main.tex:398-407`).
* `Papers.arxiv_2406_16515.NormalNFBDD.layeredRun_marginal_eq`: exact layer-independence
  invariant proving that the remaining `rem` sample-set groups at layer `2k` are conditionally
  i.i.d. draws of `B.rpLayer h (2k)` given the table `h ~ layeredTableLaw k`.
* `Papers.arxiv_2406_16515.NormalNFBDD.layeredRun_overflow_step_le`: one-step overflow
  decomposition bounding the step-`(k+1)` overflow probability via `layeredTableLaw`.
-/

public section

namespace Papers.arxiv_2406_16515

open Finset
open scoped ENNReal

/-! ### General `PMF` probability bounds (without `[Finite]` restrictions) and `pmfIID` -/

/-- Every event under a `PMF` has finite outer measure (`≤ 1 < ⊤`). -/
theorem toOuterMeasure_apply_ne_top {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≠ ⊤ := by
  have hle : p.toOuterMeasure E ≤ 1 := by
    calc p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ E)
      _ = 1 := by simp [PMF.toOuterMeasure_apply, p.tsum_coe]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private theorem pmf_map_pure {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private theorem pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  simp only [PMF.map, Function.comp_def, PMF.bind_const]

/-- Real outer-measure probability under `PMF.map` for arbitrary types. -/
theorem toOuterMeasure_map_apply_toReal {α β : Type*} (p : PMF α) (f : α → β) (E : Set β) :
    ((p.map f).toOuterMeasure E).toReal = (p.toOuterMeasure (f ⁻¹' E)).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_map_apply f p E)

/-- Real outer-measure probability under `PMF.pure` for arbitrary types. -/
theorem toOuterMeasure_pure_apply_toReal {α : Type*} (a : α) (E : Set α) [Decidable (a ∈ E)] :
    ((PMF.pure a).toOuterMeasure E).toReal = if a ∈ E then 1 else 0 := by
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : a ∈ E <;> simp [ha]

/-- Real finite union bound for `PMF.toOuterMeasure` on arbitrary types. -/
theorem toOuterMeasure_union_toReal_le {α : Type*} (p : PMF α) (E F : Set α) :
    (p.toOuterMeasure (E ∪ F)).toReal ≤
      (p.toOuterMeasure E).toReal + (p.toOuterMeasure F).toReal := by
  rw [← ENNReal.toReal_add (toOuterMeasure_apply_ne_top p E) (toOuterMeasure_apply_ne_top p F)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_apply_ne_top p E, toOuterMeasure_apply_ne_top p F⟩)
    (MeasureTheory.measure_union_le E F)

/-- Support-restricted monotonicity of `PMF.toOuterMeasure` on arbitrary types. -/
theorem toOuterMeasure_mono_support_any {α : Type*} (p : PMF α) {E F : Set α}
    (h : ∀ a ∈ p.support, a ∈ E → a ∈ F) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure F).toReal := by
  refine ENNReal.toReal_mono (toOuterMeasure_apply_ne_top p F) ?_
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · by_cases hE : a ∈ E
    · simp [Set.indicator, hE, h a ha hE]
    · simp [Set.indicator, hE]
  · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [Set.indicator, hz]

/-- Uniform bound on a `PMF.bind` event probability over `p.support` for arbitrary types. -/
theorem toOuterMeasure_bind_toReal_le {α β : Type*} (p : PMF α) (k : α → PMF β)
    (E : Set β) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ p.support, ((k a).toOuterMeasure E).toReal ≤ c) :
    ((p.bind k).toOuterMeasure E).toReal ≤ c := by
  have hle : (p.bind k).toOuterMeasure E ≤ ENNReal.ofReal c := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, p a * (k a).toOuterMeasure E
        ≤ ∑' a, p a * ENNReal.ofReal c := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ p.support
          · exact mul_le_mul_of_nonneg_left
              ((ENNReal.le_ofReal_iff_toReal_le
                (toOuterMeasure_apply_ne_top (k a) E) hc).mpr (h a ha)) zero_le
          · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
            simp [hz]
      _ = (∑' a, p a) * ENNReal.ofReal c := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal c := by rw [p.tsum_coe, one_mul]
  calc ((p.bind k).toOuterMeasure E).toReal
      ≤ (ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = c := ENNReal.toReal_ofReal hc

/-- Split bound on a `PMF.bind` event: mass on a bad event `A` plus a uniform bound `c` off `A`. -/
theorem toOuterMeasure_bind_split_le {α β : Type*} (p : PMF α) (k : α → PMF β)
    (A : Set α) (E : Set β) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ p.support, a ∉ A → ((k a).toOuterMeasure E).toReal ≤ c) :
    ((p.bind k).toOuterMeasure E).toReal ≤ (p.toOuterMeasure A).toReal + c := by
  have hle : (p.bind k).toOuterMeasure E ≤ p.toOuterMeasure A + ENNReal.ofReal c := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    have hmul : ENNReal.ofReal c = ∑' a, p a * ENNReal.ofReal c := by
      rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
    rw [hmul, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ p.support
    · by_cases hA : a ∈ A
      · have h1 : (k a).toOuterMeasure E ≤ 1 := by
          calc (k a).toOuterMeasure E ≤ (k a).toOuterMeasure Set.univ :=
                (k a).toOuterMeasure.mono (Set.subset_univ E)
            _ = 1 := by simp [PMF.toOuterMeasure_apply, (k a).tsum_coe]
        calc p a * (k a).toOuterMeasure E ≤ p a * 1 := mul_le_mul_of_nonneg_left h1 zero_le
          _ = A.indicator p a := by simp [Set.indicator, hA]
          _ ≤ A.indicator p a + p a * ENNReal.ofReal c := le_self_add
      · have hk : (k a).toOuterMeasure E ≤ ENNReal.ofReal c :=
          (ENNReal.le_ofReal_iff_toReal_le
            (toOuterMeasure_apply_ne_top (k a) E) hc).mpr (h a ha hA)
        calc p a * (k a).toOuterMeasure E
            ≤ p a * ENNReal.ofReal c := mul_le_mul_of_nonneg_left hk zero_le
          _ ≤ A.indicator p a + p a * ENNReal.ofReal c := le_add_self
    · have hz : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hz]
  calc ((p.bind k).toOuterMeasure E).toReal
      ≤ (p.toOuterMeasure A + ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_apply_ne_top p A, ENNReal.ofReal_ne_top⟩) hle
    _ = (p.toOuterMeasure A).toReal + c := by
        rw [ENNReal.toReal_add (toOuterMeasure_apply_ne_top p A) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hc]

/-- `m` independent identically distributed draws from an arbitrary `PMF α`. -/
noncomputable def pmfIID {α : Type*} : (m : ℕ) → PMF α → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, p => p.bind fun x => (pmfIID m p).map (Fin.cons x)

/-- Mapping each coordinate of `pmfIID m p` into a finite type yields `Cslib.Probability.PMF.pi`. -/
theorem pmfIID_map_eq_pi {α β : Type*} [Finite β] (m : ℕ) (p : PMF α) (f : α → β) :
    (pmfIID m p).map (fun xs i => f (xs i)) =
      Cslib.Probability.PMF.pi (fun _ : Fin m => p.map f) := by
  induction m with
  | zero =>
    ext g
    simp only [pmfIID, pmf_map_pure, Cslib.Probability.PMF.pi_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    have hEq : g = fun i => f (Fin.elim0 i) := funext fun i => Fin.elim0 i
    simp [hEq]
  | succ m ih =>
    rw [pmfIID, Cslib.Probability.PMF.pi_fin_succ m (p.map f), PMF.map_bind, PMF.bind_map]
    congr 1; funext x
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, ← ih, PMF.map_comp]
    congr 1; funext xs; funext i
    refine Fin.cases ?_ ?_ i <;> simp

namespace NormalNFBDD

variable {n : ℕ}

/-! ### Batch means, rational probability estimation, and table updates (Algorithms 1 & 4) -/

/-- Batch mean estimator `M_j = (1 / (ρ · n_s)) ∑_s |Ŝ^{j,s}(q)|` (Algorithm 4, `main.tex:325`). -/
@[expose]
def batchMean (n_s : ℕ) (ρ : ℚ) (sets : Fin n_s → Finset (PartialAssign n)) : ℚ :=
  (∑ s : Fin n_s, ((sets s).card : ℚ)) / (ρ * (n_s : ℚ))

/-- `batchMean` cast to `ℝ` as a scaled sum of sample-set cardinalities. -/
theorem batchMean_cast_eq (n_s : ℕ) (ρ : ℚ) (sets : Fin n_s → Finset (PartialAssign n)) :
    (batchMean n_s ρ sets : ℝ) =
      ((ρ : ℝ) * (n_s : ℝ))⁻¹ * ∑ s : Fin n_s, ((sets s).card : ℝ) := by
  unfold batchMean
  push_cast
  rw [div_eq_inv_mul]

/-- `batchMean` is always nonnegative when `0 ≤ ρ`. -/
theorem batchMean_nonneg (n_s : ℕ) {ρ : ℚ} (hρ : 0 ≤ ρ)
    (sets : Fin n_s → Finset (PartialAssign n)) : 0 ≤ batchMean n_s ρ sets := by
  unfold batchMean
  have hnum : (0 : ℚ) ≤ ∑ s : Fin n_s, ((sets s).card : ℚ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hden : (0 : ℚ) ≤ ρ * (n_s : ℚ) := mul_nonneg hρ (Nat.cast_nonneg _)
  exact div_nonneg hnum hden

/-- Rational probability estimate `p(q) = min(ρ, median(M_j)⁻¹)` for a `∨`-node (Algorithm 4,
`main.tex:327-328`), handling the zero-median case `m = 0` as `∞` (`min(ρ, ∞) = ρ`). -/
@[expose]
def estOrProb (n_t n_s : ℕ) (ρ : ℚ)
    (hats : Fin n_t × Fin n_s → Finset (PartialAssign n)) : ℚ :=
  let M : Fin n_t → ℚ := fun j => batchMean n_s ρ (fun s => hats (j, s))
  let m : ℚ := medianRat M
  if m = 0 then ρ else min ρ m⁻¹

/-- When the batch median `m` is positive, `estOrProb = min ρ m⁻¹`. -/
theorem estOrProb_eq_min_of_pos (n_t n_s : ℕ) (ρ : ℚ)
    (hats : Fin n_t × Fin n_s → Finset (PartialAssign n))
    (hpos : 0 < medianRat (fun j : Fin n_t => batchMean n_s ρ (fun s => hats (j, s)))) :
    estOrProb n_t n_s ρ hats =
      min ρ (medianRat (fun j : Fin n_t => batchMean n_s ρ (fun s => hats (j, s))))⁻¹ := by
  unfold estOrProb
  simp [hpos.ne']

/-- Positivity and upper bounds `0 < estOrProb ≤ ρ ≤ 1` for `0 < ρ ≤ 1` and `n_t > 0`. -/
theorem estOrProb_bounds {n_t n_s : ℕ} (hnt : 0 < n_t) {ρ : ℚ} (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hats : Fin n_t × Fin n_s → Finset (PartialAssign n)) :
    0 < estOrProb n_t n_s ρ hats ∧ estOrProb n_t n_s ρ hats ≤ ρ ∧
      estOrProb n_t n_s ρ hats ≤ 1 := by
  unfold estOrProb
  dsimp only
  set M : Fin n_t → ℚ := fun j => batchMean n_s ρ (fun s => hats (j, s))
  set m : ℚ := medianRat M
  have hm_nonneg : (0 : ℚ) ≤ m := by
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by
      refine le_medianRat (v := M) (a := (0 : ℝ)) ?_
      have hfilt : (Finset.univ.filter fun j : Fin n_t => (0 : ℝ) ≤ (M j : ℝ)) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact_mod_cast batchMean_nonneg n_s hρ_pos.le (fun s => hats (j, s))
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      omega
    exact_mod_cast hmR
  split_ifs with hm0
  · exact ⟨hρ_pos, le_rfl, hρ_le1⟩
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
    have hmin_pos : 0 < min ρ m⁻¹ := lt_min hρ_pos (inv_pos.mpr hm_pos)
    have hmin_le : min ρ m⁻¹ ≤ ρ := min_le_left _ _
    exact ⟨hmin_pos, hmin_le, hmin_le.trans hρ_le1⟩

/-- Initial rational table `h(q) = 1` (Algorithm 5, `main.tex:343`, `p(1-sink) = 1`). -/
@[expose]
def initTable (B : NormalNFBDD n) : Fin B.numNodes → ℚ :=
  fun _ => 1

/-- Value of `initTable` at any node is `1`. -/
theorem initTable_eq_one (B : NormalNFBDD n) (q : Fin B.numNodes) : B.initTable q = 1 := rfl

/-- Deterministic odd-layer update setting `h(q) = decProb h q₁ q₀` for all decision nodes at
layer `2k + 1` (Algorithm 1, `main.tex:286`). -/
@[expose]
def updateOddTable (B : NormalNFBDD n) (k : ℕ) (h : Fin B.numNodes → ℚ) : Fin B.numNodes → ℚ :=
  fun q =>
    if B.layer q = 2 * k + 1 then
      match B.kind q with
      | .decision _ q1 q0 => B.decProb h q1 q0
      | _ => h q
    else h q

/-- Value of `updateOddTable k h` at a decision node in layer `2k + 1`. -/
theorem updateOddTable_decision (B : NormalNFBDD n) (k : ℕ) (h : Fin B.numNodes → ℚ)
    {q q1 q0 : Fin B.numNodes} {x : Fin n} (hl : B.layer q = 2 * k + 1)
    (hk : B.kind q = .decision x q1 q0) :
    B.updateOddTable k h q = B.decProb h q1 q0 := by
  simp [updateOddTable, hl, hk]

/-- Even-layer update setting `h(q) = estOrProb n_t n_s (minChildProb h cs) (hats · q)` for all
`∨`-nodes at layer `2k + 2` (Algorithm 4, `main.tex:319-328`). -/
@[expose]
def updateEvenTable (B : NormalNFBDD n) (n_t n_s k : ℕ) (h : Fin B.numNodes → ℚ)
    (hats : Fin n_t × Fin n_s → SampleState B) : Fin B.numNodes → ℚ :=
  fun q =>
    if B.layer q = 2 * k + 2 then
      match B.kind q with
      | .orNode cs => estOrProb n_t n_s (B.minChildProb h cs) (fun r => hats r q)
      | _ => h q
    else h q

/-- Value of `updateEvenTable n_t n_s k h hats` at a `∨`-node in layer `2k + 2`. -/
theorem updateEvenTable_orNode (B : NormalNFBDD n) (n_t n_s k : ℕ) (h : Fin B.numNodes → ℚ)
    (hats : Fin n_t × Fin n_s → SampleState B) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs) :
    B.updateEvenTable n_t n_s k h hats q =
      estOrProb n_t n_s (B.minChildProb h cs) (fun r => hats r q) := by
  simp [updateEvenTable, hl, hk]

/-- `initTable` is valid up to layer `0`. -/
theorem validTableUpTo_initTable (B : NormalNFBDD n) : B.ValidTableUpTo 0 B.initTable := by
  refine ⟨rfl, fun q _ _ => ⟨by norm_num [initTable], by norm_num [initTable]⟩, ?_, ?_⟩
  · intro q x q1 q0 hl hk
    have hpos := B.card_var_pos_of_decision hk
    have : B.layer q = 2 * (B.var q).card - 1 := B.layer_decision hk
    omega
  · intro q cs hl hk
    have hpos := B.card_var_pos_of_orNode hk
    have : B.layer q = 2 * (B.var q).card := B.layer_orNode hk
    omega

/-- `updateOddTable k h` agrees with `h` on all nodes in layers `≤ 2k`. -/
theorem updateOddTable_eq_of_layer_le (B : NormalNFBDD n) (k : ℕ) (h : Fin B.numNodes → ℚ)
    {q : Fin B.numNodes} (hl : B.layer q ≤ 2 * k) :
    B.updateOddTable k h q = h q := by
  unfold updateOddTable
  have hne : B.layer q ≠ 2 * k + 1 := by omega
  simp [hne]

/-- `updateEvenTable n_t n_s k h hats` agrees with `h` on all nodes in layers `≤ 2k + 1`. -/
theorem updateEvenTable_eq_of_layer_le (B : NormalNFBDD n) (n_t n_s k : ℕ)
    (h : Fin B.numNodes → ℚ) (hats : Fin n_t × Fin n_s → SampleState B)
    {q : Fin B.numNodes} (hl : B.layer q ≤ 2 * k + 1) :
    B.updateEvenTable n_t n_s k h hats q = h q := by
  unfold updateEvenTable
  have hne : B.layer q ≠ 2 * k + 2 := by omega
  simp [hne]

/-- `updateOddTable` preserves validity from layer `2k` to layer `2k + 1`. -/
theorem validTableUpTo_updateOddTable (B : NormalNFBDD n) (k : ℕ) {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTableUpTo (2 * k) h) :
    B.ValidTableUpTo (2 * k + 1) (B.updateOddTable k h) := by
  have heq : ∀ q, B.layer q ≤ 2 * k → B.updateOddTable k h q = h q :=
    fun q hl => B.updateOddTable_eq_of_layer_le k h hl
  refine ⟨by rw [heq B.oneSink (by simp [B.layer_oneSink])]; exact hV.1, ?_, ?_, ?_⟩
  · intro q hq0 hl
    by_cases htop : B.layer q = 2 * k + 1
    · obtain ⟨x, q1, q0, hk⟩ := B.exists_decision_of_layer_odd htop
      simp only [updateOddTable, htop, ↓reduceIte, hk]
      have hbnd := B.decProb_bounds (B.isZeroReduced.1 q x q1 q0 hk)
        (fun hz => hV.2.1 q1 hz (by have := B.layer_child_of_decision hk (Or.inl rfl) hz; omega))
        (fun hz => hV.2.1 q0 hz (by have := B.layer_child_of_decision hk (Or.inr rfl) hz; omega))
      exact ⟨hbnd.1, hbnd.2.1⟩
    · rw [heq q (by omega)]
      exact hV.2.1 q hq0 (by omega)
  · intro q x q1 q0 hl hk
    have hq1_eq : B.updateOddTable k h q1 = h q1 := by
      by_cases hz : q1 = B.zeroSink
      · subst hz; exact heq B.zeroSink (by simp [B.layer_zeroSink])
      · exact heq q1 (by have := B.layer_child_of_decision hk (Or.inl rfl) hz; omega)
    have hq0_eq : B.updateOddTable k h q0 = h q0 := by
      by_cases hz : q0 = B.zeroSink
      · subst hz; exact heq B.zeroSink (by simp [B.layer_zeroSink])
      · exact heq q0 (by have := B.layer_child_of_decision hk (Or.inr rfl) hz; omega)
    have hdec_eq : B.decProb (B.updateOddTable k h) q1 q0 = B.decProb h q1 q0 :=
      B.decProb_congr hq1_eq hq0_eq
    rw [hdec_eq]
    by_cases htop : B.layer q = 2 * k + 1
    · simp only [updateOddTable, htop, ↓reduceIte, hk]
    · rw [heq q (by omega)]
      exact hV.2.2.1 q x q1 q0 (by omega) hk
  · intro q cs hl hk
    have hne : B.layer q ≠ 2 * k + 1 := by
      have : B.layer q = 2 * (B.var q).card := B.layer_orNode hk
      omega
    rw [heq q (by omega), B.minChildProb_congr fun c hc => heq c (by
      have := B.layer_child_of_orNode hk hc; omega)]
    exact hV.2.2.2 q cs (by omega) hk

/-- `updateEvenTable` preserves validity from layer `2k + 1` to layer `2k + 2` for `n_t > 0`. -/
theorem validTableUpTo_updateEvenTable (B : NormalNFBDD n) {n_t : ℕ} (hnt : 0 < n_t) (n_s k : ℕ)
    {h : Fin B.numNodes → ℚ} (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hats : Fin n_t × Fin n_s → SampleState B) :
    B.ValidTableUpTo (2 * k + 2) (B.updateEvenTable n_t n_s k h hats) := by
  have heq : ∀ q, B.layer q ≤ 2 * k + 1 → B.updateEvenTable n_t n_s k h hats q = h q :=
    fun q hl => B.updateEvenTable_eq_of_layer_le n_t n_s k h hats hl
  refine ⟨by rw [heq B.oneSink (by simp [B.layer_oneSink])]; exact hV.1, ?_, ?_, ?_⟩
  · intro q hq0 hl
    by_cases htop : B.layer q = 2 * k + 2
    · obtain ⟨cs, hk⟩ := B.exists_orNode_of_layer_even_pos htop
      obtain ⟨hne_cs, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
      have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
      have hρ_le1 : B.minChildProb h cs ≤ 1 := B.minChildProb_le_one h hne_cs fun c hc =>
        (hV.2.1 c (fun h0 => hno0_cs (h0 ▸ hc)) (by
          have := B.layer_child_of_orNode hk hc; omega)).2
      simp only [updateEvenTable, htop, ↓reduceIte, hk]
      have hbnd := estOrProb_bounds hnt hρ_pos hρ_le1 (fun r => hats r q)
      exact ⟨hbnd.1, hbnd.2.2⟩
    · rw [heq q (by omega)]
      exact hV.2.1 q hq0 (by omega)
  · intro q x q1 q0 hl hk
    have hne : B.layer q ≠ 2 * k + 2 := by
      have hpos := B.card_var_pos_of_decision hk
      have : B.layer q = 2 * (B.var q).card - 1 := B.layer_decision hk
      omega
    have hq1_eq : B.updateEvenTable n_t n_s k h hats q1 = h q1 := by
      by_cases hz : q1 = B.zeroSink
      · subst hz; exact heq B.zeroSink (by simp [B.layer_zeroSink])
      · exact heq q1 (by have := B.layer_child_of_decision hk (Or.inl rfl) hz; omega)
    have hq0_eq : B.updateEvenTable n_t n_s k h hats q0 = h q0 := by
      by_cases hz : q0 = B.zeroSink
      · subst hz; exact heq B.zeroSink (by simp [B.layer_zeroSink])
      · exact heq q0 (by have := B.layer_child_of_decision hk (Or.inr rfl) hz; omega)
    rw [heq q (by omega), B.decProb_congr hq1_eq hq0_eq]
    exact hV.2.2.1 q x q1 q0 (by omega) hk
  · intro q cs hl hk
    have hmin_eq : B.minChildProb (B.updateEvenTable n_t n_s k h hats) cs =
        B.minChildProb h cs :=
      B.minChildProb_congr fun c hc => heq c (by
        have := B.layer_child_of_orNode hk hc; omega)
    rw [hmin_eq]
    by_cases htop : B.layer q = 2 * k + 2
    · obtain ⟨hne_cs, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
      have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
      have hρ_le1 : B.minChildProb h cs ≤ 1 := B.minChildProb_le_one h hne_cs fun c hc =>
        (hV.2.1 c (fun h0 => hno0_cs (h0 ▸ hc)) (by
          have := B.layer_child_of_orNode hk hc; omega)).2
      simp only [updateEvenTable, htop, ↓reduceIte, hk]
      exact (estOrProb_bounds hnt hρ_pos hρ_le1 (fun r => hats r q)).2.1
    · rw [heq q (by omega)]
      exact hV.2.2.2 q cs (by omega) hk

/-- Validity up to layer `2n` is full validity across all nodes of `B`. -/
theorem validTable_of_validTableUpTo_two_mul (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTableUpTo (2 * n) h) : B.ValidTable h :=
  ⟨hV.1,
    fun q hq => hV.2.1 q hq (B.layer_le_two_mul_n q),
    fun q x q1 q0 hk => hV.2.2.1 q x q1 q0 (B.layer_le_two_mul_n q) hk,
    fun q cs hk => hV.2.2.2 q cs (B.layer_le_two_mul_n q) hk⟩

/-! ### Lemma 2 (`algoConsistentWithDerivationPath`, `main.tex:398-407`) -/

/-- A sample state `st` is derivation-path consistent up to layer `L` if every `st q ⊆ mod(q)` and
for every `q` with `layer(q) ≤ L` and `α ∈ st q`, every prefix node `q_j` on `path(α, q)` holds
the restricted assignment `α|_{var(q_j)} ∈ st q_j`. -/
@[expose]
def DerivationConsistentUpTo (B : NormalNFBDD n) (L : ℕ) (st : SampleState B) : Prop :=
  (∀ q, st q ⊆ B.mods q) ∧
  ∀ q α, B.layer q ≤ L → α ∈ B.mods q → α ∈ st q →
    let P := B.derivationPath q α
    ∀ j ≤ B.layer q,
      restrictAssign α (B.var (P.verts.getD j B.oneSink)) ∈ st (P.verts.getD j B.oneSink)

/-- `rpInit` is derivation-path consistent up to layer `0`. -/
theorem derivationConsistentUpTo_rpInit (B : NormalNFBDD n) :
    B.DerivationConsistentUpTo 0 B.rpInit := by
  refine ⟨fun q => ?_, fun q α hl hα hmem j hj => ?_⟩
  · by_cases h1 : q = B.oneSink
    · subst h1; simp [B.mods_oneSink]
    · rw [B.rpInit_of_ne_oneSink h1]; exact Finset.empty_subset _
  · have hq1 : q = B.oneSink := by
      rcases (B.layer_eq_zero_iff q).mp (Nat.le_zero.mp hl) with rfl | rfl
      · rw [B.mods_zeroSink] at hα; simp at hα
      · rfl
    subst hq1
    rw [B.mods_oneSink, Finset.mem_singleton] at hα
    subst hα
    rw [B.layer_oneSink] at hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp [B.derivationPath_oneSink]

/-- Top-vertex case shared by the three `DerivationConsistentUpTo` transition lemmas. -/
private theorem derivationPath_top_mem (B : NormalNFBDD n) {q : Fin B.numNodes}
    {α : PartialAssign n} {st : SampleState B} (hα : α ∈ B.mods q) (hα_st : α ∈ st q) :
    restrictAssign α (B.var ((B.derivationPath q α).verts.getD (B.layer q) B.oneSink)) ∈
      st ((B.derivationPath q α).verts.getD (B.layer q) B.oneSink) := by
  have hspec := B.derivationPath_spec q hα
  have hq_spec := hspec.2.2.2 (B.layer q) le_rfl
  have hv : B.layer q < (B.derivationPath q α).verts.length := hq_spec.choose
  have hget : (B.derivationPath q α).verts.getD (B.layer q) B.oneSink = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact hq_spec.choose_spec.2.2.1 rfl
  have hres : restrictAssign α (B.var q) = α := by
    rw [← (B.mem_mods.mp hα).1]; exact restrictAssign_assignDomain α
  rw [hget, hres]; exact hα_st

/-- Helper: `rpStepOdd` leaves all nodes outside layer `2k + 1` untouched. -/
private theorem rpStepOdd_eq_of_layer_ne (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hmem : st' ∈ (B.rpStepOdd h k st).support)
    {q : Fin B.numNodes} (hne : B.layer q ≠ 2 * k + 1) : st' q = st q := by
  have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
  simpa [hne, PMF.mem_support_pure_iff] using hq

/-- Helper: `rpStepEvenHat` leaves all nodes outside layer `2k + 2` untouched. -/
private theorem rpStepEvenHat_eq_of_layer_ne (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hmem : st' ∈ (B.rpStepEvenHat h k st).support)
    {q : Fin B.numNodes} (hne : B.layer q ≠ 2 * k + 2) : st' q = st q := by
  have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
  simpa [hne, PMF.mem_support_pure_iff] using hq

/-- Helper: `rpStepEvenFinal` leaves nodes outside layer `2k + 2` untouched and shrinks layer
`2k + 2` subsets. -/
private theorem rpStepEvenFinal_subset_and_eq (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hmem : st' ∈ (B.rpStepEvenFinal h k st).support) :
    (∀ q, B.layer q ≠ 2 * k + 2 → st' q = st q) ∧ (∀ q, st' q ⊆ st q) := by
  constructor
  · intro q hne
    have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
    simpa [hne, PMF.mem_support_pure_iff] using hq
  · intro q
    have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
    split_ifs at hq with hl
    · exact B.rpOrFinalNode_support_subset h st q hq
    · simp only [PMF.mem_support_pure_iff] at hq; rw [hq]

/-- `rpStepOdd` preserves `DerivationConsistentUpTo` from layer `2k` to layer `2k + 1`. -/
theorem derivationConsistentUpTo_rpStepOdd (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hC : B.DerivationConsistentUpTo (2 * k) st)
    (hmem : st' ∈ (B.rpStepOdd h k st).support) :
    B.DerivationConsistentUpTo (2 * k + 1) st' := by
  refine ⟨B.rpStepOdd_support_subset h k hC.1 hmem, fun q α hl hα hα_st j hj => ?_⟩
  have hspec := B.derivationPath_spec q hα
  by_cases htop : B.layer q = 2 * k + 1
  · by_cases hjeq : j = B.layer q
    · subst hjeq; exact B.derivationPath_top_mem hα hα_st
    · obtain ⟨x, q1, q0, hk⟩ := B.exists_decision_of_layer_odd htop
      obtain ⟨hαx, hch_ne0, hβ_mod⟩ := B.eraseAssign_mem_mods_child hk hα
      set b := toTotalAssign α x
      set child := if b then q1 else q0
      set β := eraseAssign α x
      have hch_mem : child = q1 ∨ child = q0 := by dsimp only [child]; cases b <;> simp
      have hch_layer : B.layer child = 2 * k := by
        have := B.layer_child_of_decision hk hch_mem hch_ne0; omega
      have hβ_st : β ∈ st child := by
        have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
        simp only [htop, ↓reduceIte, B.rpDecNode_decision h st hk, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff] at hq
        obtain ⟨s1, hs1, s0, hs0, hEq⟩ := hq
        rw [← hEq] at hα_st
        have h1 := (mem_support_reducePMF_subset hs1).trans (hC.1 q1)
        have h0 := (mem_support_reducePMF_subset hs0).trans (hC.1 q0)
        have hfree := B.isFree q x q1 q0 hk
        rw [Finset.mem_union,
          mem_tensorAssign_iff (fun γ hγ => by rw [(B.mem_mods.mp (h1 hγ)).1]; exact hfree.1),
          mem_tensorAssign_iff (fun γ hγ => by rw [(B.mem_mods.mp (h0 hγ)).1]; exact hfree.2)]
          at hα_st
        rcases hα_st with ⟨hx1, hm1⟩ | ⟨hx0, hm0⟩
        · have hb : b = true := toTotalAssign_of_some hx1
          have hch : child = q1 := by simp [child, hb]
          rw [hch]; exact mem_support_reducePMF_subset hs1 hm1
        · have hb : b = false := toTotalAssign_of_some hx0
          have hch : child = q0 := by simp [child, hb]
          rw [hch]; exact mem_support_reducePMF_subset hs0 hm0
      have hspec_c := B.derivationPath_spec child hβ_mod
      have hj_le : j ≤ B.layer child := by omega
      have hget : (B.derivationPath q α).verts.getD j B.oneSink =
          (B.derivationPath child β).verts.getD j B.oneSink := by
        rw [B.derivationPath_decision hk α, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hspec_c.1]; omega)]
      set qj := (B.derivationPath child β).verts.getD j B.oneSink
      have hqj_spec := hspec_c.2.2.2 j hj_le
      have hv_c : j < (B.derivationPath child β).verts.length := hqj_spec.choose
      have hqj_eq : qj = (B.derivationPath child β).verts[j]'hv_c := by
        simp [qj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_c]
      have hqj_layer : B.layer qj = j := hqj_eq ▸ hqj_spec.choose_spec.1
      have hqj_var : B.var qj ⊆ B.var child := hqj_eq ▸ hqj_spec.choose_spec.2.2.2.2.1
      have hx_not_qj : x ∉ B.var qj := fun hx => by
        have hx_ch := hqj_var hx
        have hfree := B.isFree q x q1 q0 hk
        rcases hch_mem with h' | h' <;> rw [h'] at hx_ch
        · exact hfree.1 hx_ch
        · exact hfree.2 hx_ch
      have hres_eq : restrictAssign α (B.var qj) = restrictAssign β (B.var qj) := by
        funext y
        by_cases hy : y ∈ B.var qj
        · have hyx : y ≠ x := fun h => hx_not_qj (h ▸ hy)
          simp [hy, β, hyx]
        · simp [hy]
      rw [hget, B.rpStepOdd_eq_of_layer_ne h k hmem (by omega), hres_eq]
      exact hC.2 child β (by omega) hβ_mod hβ_st j hj_le
  · have hq_le : B.layer q ≤ 2 * k := by omega
    have hqj_spec := hspec.2.2.2 j hj
    have hv : j < (B.derivationPath q α).verts.length := hqj_spec.choose
    have hqj_layer : B.layer ((B.derivationPath q α).verts.getD j B.oneSink) = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact hqj_spec.choose_spec.1
    rw [B.rpStepOdd_eq_of_layer_ne h k hmem (by omega)]
    rw [B.rpStepOdd_eq_of_layer_ne h k hmem (by omega)] at hα_st
    exact hC.2 q α hq_le hα hα_st j hj

/-- `rpStepEvenHat` preserves `DerivationConsistentUpTo` from layer `2k + 1` to layer `2k + 2`. -/
theorem derivationConsistentUpTo_rpStepEvenHat (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (k : ℕ) {st st' : SampleState B} (hC : B.DerivationConsistentUpTo (2 * k + 1) st)
    (hmem : st' ∈ (B.rpStepEvenHat h k st).support) :
    B.DerivationConsistentUpTo (2 * k + 2) st' := by
  refine ⟨B.rpStepEvenHat_support_subset h k hC.1 hmem, fun q α hl hα hα_st j hj => ?_⟩
  have hspec := B.derivationPath_spec q hα
  by_cases htop : B.layer q = 2 * k + 2
  · by_cases hjeq : j = B.layer q
    · subst hjeq; exact B.derivationPath_top_mem hα hα_st
    · obtain ⟨cs, hk⟩ := B.exists_orNode_of_layer_even_pos htop
      obtain ⟨hlt, hP_eq⟩ := B.derivationPath_orNode hk hα
      set c := cs[B.firstChildIdx cs α]'hlt
      have hc_mod : α ∈ B.mods c :=
        (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose_spec.1
      have hc_mem : c ∈ cs := List.getElem_mem hlt
      have hc_layer : B.layer c = 2 * k + 1 := by
        have := B.layer_child_of_orNode hk hc_mem; omega
      have hα_c : α ∈ st c := by
        have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
        simp only [htop, ↓reduceIte, B.rpOrHatNode_orNode h st hk, PMF.mem_support_map_iff] at hq
        obtain ⟨childSets, hcs, hEq⟩ := hq
        rw [← hEq] at hα_st
        have hsub_cs : ∀ i : Fin cs.length, childSets i ⊆ B.mods (cs[i.val]'i.isLt) := fun i =>
          (mem_support_reducePMF_subset
            ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hcs i)).trans (hC.1 _)
        have hmem_idx := (B.mem_unionOp_iff_firstChild hk childSets hsub_cs hα).mp hα_st
        exact mem_support_reducePMF_subset
          ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hcs ⟨B.firstChildIdx cs α, hlt⟩)
          hmem_idx
      have hspec_c := B.derivationPath_spec c hc_mod
      have hj_le : j ≤ B.layer c := by omega
      have hget : (B.derivationPath q α).verts.getD j B.oneSink =
          (B.derivationPath c α).verts.getD j B.oneSink := by
        rw [hP_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hspec_c.1]; omega)]
      have hqj_spec := hspec_c.2.2.2 j hj_le
      have hv_c : j < (B.derivationPath c α).verts.length := hqj_spec.choose
      have hqj_layer : B.layer ((B.derivationPath c α).verts.getD j B.oneSink) = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_c, Option.getD_some]
        exact hqj_spec.choose_spec.1
      rw [hget, B.rpStepEvenHat_eq_of_layer_ne h k hmem (by omega)]
      exact hC.2 c α (by omega) hc_mod hα_c j hj_le
  · have hq_le : B.layer q ≤ 2 * k + 1 := by omega
    have hqj_spec := hspec.2.2.2 j hj
    have hv : j < (B.derivationPath q α).verts.length := hqj_spec.choose
    have hqj_layer : B.layer ((B.derivationPath q α).verts.getD j B.oneSink) = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact hqj_spec.choose_spec.1
    rw [B.rpStepEvenHat_eq_of_layer_ne h k hmem (by omega)]
    rw [B.rpStepEvenHat_eq_of_layer_ne h k hmem (by omega)] at hα_st
    exact hC.2 q α hq_le hα hα_st j hj

/-- `rpStepEvenFinal` preserves `DerivationConsistentUpTo` at layer `2k + 2`. -/
theorem derivationConsistentUpTo_rpStepEvenFinal (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (k : ℕ) {st st' : SampleState B} (hC : B.DerivationConsistentUpTo (2 * k + 2) st)
    (hmem : st' ∈ (B.rpStepEvenFinal h k st).support) :
    B.DerivationConsistentUpTo (2 * k + 2) st' := by
  obtain ⟨heq_ne, hsub⟩ := B.rpStepEvenFinal_subset_and_eq h k hmem
  refine ⟨B.rpStepEvenFinal_support_subset h k hC.1 hmem, fun q α hl hα hα_st j hj => ?_⟩
  have hspec := B.derivationPath_spec q hα
  by_cases hjeq : j = B.layer q
  · subst hjeq; exact B.derivationPath_top_mem hα hα_st
  · have hqj_spec := hspec.2.2.2 j hj
    have hv : j < (B.derivationPath q α).verts.length := hqj_spec.choose
    have hqj_layer : B.layer ((B.derivationPath q α).verts.getD j B.oneSink) = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact hqj_spec.choose_spec.1
    rw [heq_ne _ (by omega)]
    exact hC.2 q α hl hα (hsub q hα_st) j hj

/-- Every state in the support of `rpLayer B h i` is derivation-path consistent up to layer `i`. -/
theorem derivationConsistentUpTo_rpLayer (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) :
    ∀ (i : ℕ) {st : SampleState B}, st ∈ (B.rpLayer h i).support →
      B.DerivationConsistentUpTo i st
  | 0, st, hst => by
    simp only [rpLayer, PMF.mem_support_pure_iff] at hst
    subst hst; exact B.derivationConsistentUpTo_rpInit
  | i + 1, st, hst => by
    simp only [rpLayer] at hst
    split_ifs at hst with hmod
    · rw [PMF.mem_support_bind_iff] at hst
      obtain ⟨st0, hst0, hstep⟩ := hst
      have hi : i = 2 * (i / 2) := by omega
      exact hi ▸ B.derivationConsistentUpTo_rpStepOdd h (i / 2)
        (hi ▸ B.derivationConsistentUpTo_rpLayer h i hst0) hstep
    · rw [PMF.mem_support_bind_iff] at hst
      obtain ⟨st1, hst1, hstep2⟩ := hst
      rw [PMF.mem_support_bind_iff] at hst1
      obtain ⟨st0, hst0, hstep1⟩ := hst1
      have hi : i = 2 * (i / 2) + 1 := by omega
      have hC1 := B.derivationConsistentUpTo_rpStepEvenHat h (i / 2)
        (hi ▸ B.derivationConsistentUpTo_rpLayer h i hst0) hstep1
      have hC2 := B.derivationConsistentUpTo_rpStepEvenFinal h (i / 2) hC1 hstep2
      have hi2 : i + 1 = 2 * (i / 2) + 2 := by omega
      exact hi2 ▸ hC2

/-! ### Original unpartitioned algorithm (Algorithms 1–5, `main.tex:285-357`) -/

/-- Original unpartitioned bottom-up run `ApproxMCnFBDDcore*` after `k` pairs of layers
(Algorithms 1–5 without interruption, `main.tex:285-357`), returning the probability table and
`n_t * n_s` sample states. -/
@[expose] noncomputable def unpartRun (B : NormalNFBDD n) (n_t n_s : ℕ) :
    ℕ → PMF ((Fin B.numNodes → ℚ) × (Fin n_t × Fin n_s → SampleState B))
  | 0 => PMF.pure (B.initTable, fun _ => B.rpInit)
  | k + 1 =>
    (unpartRun B n_t n_s k).bind fun p =>
      let h_odd := B.updateOddTable k p.1
      (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        B.rpStepOdd h_odd k (p.2 r)).bind fun sts_odd =>
        (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          B.rpStepEvenHat h_odd k (sts_odd r)).bind fun hats =>
          let h_even := B.updateEvenTable n_t n_s k h_odd hats
          (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            B.rpStepEvenFinal h_even k (hats r)).map fun sts_even =>
            (h_even, sts_even)

/-- Every state in the support of `unpartRun B n_t n_s k` has a valid table up to layer `2k` and
derivation-path consistent sample states (**Lemma 2** for the original unpartitioned algorithm,
`main.tex:398-407`). -/
theorem algoConsistentWithDerivationPath_unpart (B : NormalNFBDD n) {n_t : ℕ} (hnt : 0 < n_t)
    (n_s : ℕ) :
    ∀ (k : ℕ) {p : (Fin B.numNodes → ℚ) × (Fin n_t × Fin n_s → SampleState B)},
      p ∈ (B.unpartRun n_t n_s k).support →
      B.ValidTableUpTo (2 * k) p.1 ∧ ∀ r, B.DerivationConsistentUpTo (2 * k) (p.2 r)
  | 0, p, hp => by
    simp only [unpartRun, PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨B.validTableUpTo_initTable, fun _ => B.derivationConsistentUpTo_rpInit⟩
  | k + 1, p, hp => by
    simp only [unpartRun, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨p0, hp0, sts_odd, hodd, hats, hhat, sts_even, heven, hEq⟩ := hp
    obtain ⟨hV0, hC0⟩ := B.algoConsistentWithDerivationPath_unpart hnt n_s k hp0
    have hV_odd := B.validTableUpTo_updateOddTable k hV0
    have hV_even := B.validTableUpTo_updateEvenTable hnt n_s k hV_odd hats
    rw [← hEq]
    refine ⟨hV_even, fun r => ?_⟩
    have hC1 := B.derivationConsistentUpTo_rpStepOdd (B.updateOddTable k p0.1) k (hC0 r)
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hodd r)
    have hC2 := B.derivationConsistentUpTo_rpStepEvenHat (B.updateOddTable k p0.1) k hC1
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hhat r)
    exact B.derivationConsistentUpTo_rpStepEvenFinal
      (B.updateEvenTable n_t n_s k (B.updateOddTable k p0.1) hats) k hC2
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp heven r)

/-! ### Repaired layer-partitioned algorithm (`layeredTableLaw`, `layeredRun`) -/

/-- Exact law of the probability table `h` after `k` even layers in the repaired layer-partitioned
algorithm: each even layer `2k + 2` consumes a fresh batch of `n_t * n_s` independent `rpOrHat`
sample states. -/
@[expose] noncomputable def layeredTableLaw (B : NormalNFBDD n) (n_t n_s : ℕ) :
    ℕ → PMF (Fin B.numNodes → ℚ)
  | 0 => PMF.pure B.initTable
  | k + 1 =>
    (layeredTableLaw B n_t n_s k).bind fun h =>
      let h_odd := B.updateOddTable k h
      (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h_odd k).map fun hats =>
        B.updateEvenTable n_t n_s k h_odd hats

/-- Base case `k = 0` of `layeredTableLaw`. -/
@[simp]
theorem layeredTableLaw_zero (B : NormalNFBDD n) (n_t n_s : ℕ) :
    B.layeredTableLaw n_t n_s 0 = PMF.pure B.initTable := rfl

/-- Step equation `k + 1` of `layeredTableLaw`. -/
theorem layeredTableLaw_succ (B : NormalNFBDD n) (n_t n_s k : ℕ) :
    B.layeredTableLaw n_t n_s (k + 1) =
      (B.layeredTableLaw n_t n_s k).bind fun h =>
        let h_odd := B.updateOddTable k h
        (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h_odd k).map
          (B.updateEvenTable n_t n_s k h_odd) := rfl

/-- Repaired layer-partitioned core execution maintaining `rem` active independent groups of
`n_t * n_s` sample states after `k` layer pairs, plus a Boolean overflow flag `ov` set whenever
any active sample set reaches cardinality `≥ θ`. Starting at `(0, n)` and stepping to `(n, 0)`
consumes one fresh group per even layer while leaving downstream groups strictly independent of
earlier table estimates. -/
@[expose] noncomputable def layeredRun (B : NormalNFBDD n) (n_t n_s θ : ℕ) :
    (k : ℕ) → (rem : ℕ) →
      PMF ((Fin B.numNodes → ℚ) × Bool × (Fin rem → Fin n_t × Fin n_s → SampleState B))
  | 0, _ => PMF.pure (B.initTable, false, fun _ _ => B.rpInit)
  | k + 1, rem =>
    (layeredRun B n_t n_s θ k (rem + 1)).bind fun state =>
      let h := state.1
      let ov := state.2.1
      let groups := state.2.2
      let h_odd := B.updateOddTable k h
      (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
        Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          B.rpStepOdd h_odd k (groups g r)).bind fun oddGroups =>
        let ovOdd : Bool :=
          ov || decide (∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (oddGroups g r q).card)
        (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            B.rpStepEvenHat h_odd k (oddGroups g r)).bind fun hatGroups =>
          let h_even := B.updateEvenTable n_t n_s k h_odd (hatGroups 0)
          (Cslib.Probability.PMF.pi fun g : Fin rem =>
            Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
              B.rpStepEvenFinal h_even k (hatGroups g.succ r)).map fun finGroups =>
            let ovEven : Bool :=
              ovOdd || decide (∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (finGroups g r q).card)
            (h_even, ovEven, finGroups)

/-- Uninterrupted repaired core estimator returning `p(q_source)⁻¹`. -/
@[expose] noncomputable def approxMCnFBDDcoreLayeredStar (B : NormalNFBDD n) (n_t n_s : ℕ) :
    PMF ℝ :=
  (B.layeredTableLaw n_t n_s n).map fun h => ((h B.source : ℝ)⁻¹)

/-- Repaired core estimator `approxMCnFBDDcoreLayered` returning `0` on sample-size overflow `≥ θ`
and `p(q_source)⁻¹` otherwise (repaired Algorithm 5, `main.tex:342-357`). -/
@[expose] noncomputable def approxMCnFBDDcoreLayered (B : NormalNFBDD n) (n_t n_s θ : ℕ) : PMF ℝ :=
  (B.layeredRun n_t n_s θ n 0).map fun state =>
    if state.2.1 then (0 : ℝ) else ((state.1 B.source : ℝ)⁻¹)

/-- Event probability under `approxMCnFBDDcoreLayered` pulled back to `layeredRun`. -/
theorem approxMCnFBDDcoreLayered_toOuterMeasure (B : NormalNFBDD n) (n_t n_s θ : ℕ) (E : Set ℝ) :
    ((B.approxMCnFBDDcoreLayered n_t n_s θ).toOuterMeasure E).toReal =
      ((B.layeredRun n_t n_s θ n 0).toOuterMeasure
        ((fun state : (Fin B.numNodes → ℚ) × Bool ×
            (Fin 0 → Fin n_t × Fin n_s → SampleState B) =>
          if state.2.1 then (0 : ℝ) else ((state.1 B.source : ℝ)⁻¹)) ⁻¹' E)).toReal :=
  toOuterMeasure_map_apply_toReal _ _ E

/-- Every table in the support of `layeredTableLaw B n_t n_s k` is valid up to layer `2k`. -/
theorem layeredTableLaw_support_valid (B : NormalNFBDD n) {n_t : ℕ} (hnt : 0 < n_t) (n_s : ℕ) :
    ∀ (k : ℕ) {h : Fin B.numNodes → ℚ}, h ∈ (B.layeredTableLaw n_t n_s k).support →
      B.ValidTableUpTo (2 * k) h
  | 0, h, hh => by
    simp only [layeredTableLaw, PMF.mem_support_pure_iff] at hh
    subst hh; exact B.validTableUpTo_initTable
  | k + 1, h, hh => by
    simp only [layeredTableLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hh
    obtain ⟨h0, hh0, hats, _, rfl⟩ := hh
    exact B.validTableUpTo_updateEvenTable hnt n_s k
      (B.validTableUpTo_updateOddTable k (B.layeredTableLaw_support_valid hnt n_s k hh0)) hats

/-- Every state in the support of `layeredRun B n_t n_s θ k rem` has a valid table up to layer `2k`
and derivation-path consistent sample states (**Lemma 2** for the repaired layer-partitioned
algorithm, `main.tex:398-407`). -/
theorem algoConsistentWithDerivationPath_layered (B : NormalNFBDD n) {n_t : ℕ} (hnt : 0 < n_t)
    (n_s θ : ℕ) :
    ∀ (k rem : ℕ)
      {state : (Fin B.numNodes → ℚ) × Bool × (Fin rem → Fin n_t × Fin n_s → SampleState B)},
      state ∈ (B.layeredRun n_t n_s θ k rem).support →
      B.ValidTableUpTo (2 * k) state.1 ∧ ∀ g r, B.DerivationConsistentUpTo (2 * k) (state.2.2 g r)
  | 0, rem, state, hst => by
    simp only [layeredRun, PMF.mem_support_pure_iff] at hst
    subst hst
    exact ⟨B.validTableUpTo_initTable, fun _ _ => B.derivationConsistentUpTo_rpInit⟩
  | k + 1, rem, state, hst => by
    simp only [layeredRun, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hst
    obtain ⟨st0, hst0, oddG, hodd, hatG, hhat, finG, hfin, hEq⟩ := hst
    obtain ⟨hV0, hC0⟩ := B.algoConsistentWithDerivationPath_layered hnt n_s θ k (rem + 1) hst0
    have hV_odd := B.validTableUpTo_updateOddTable k hV0
    have hV_even := B.validTableUpTo_updateEvenTable hnt n_s k hV_odd (hatG 0)
    rw [← hEq]
    refine ⟨hV_even, fun g r => ?_⟩
    have hodd_gr := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hodd g.succ) r
    have hhat_gr := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hhat g.succ) r
    have hfin_gr := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp
      ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hfin g) r
    have hC1 := B.derivationConsistentUpTo_rpStepOdd (B.updateOddTable k st0.1) k (hC0 g.succ r)
      hodd_gr
    have hC2 := B.derivationConsistentUpTo_rpStepEvenHat (B.updateOddTable k st0.1) k hC1 hhat_gr
    exact B.derivationConsistentUpTo_rpStepEvenFinal
      (B.updateEvenTable n_t n_s k (B.updateOddTable k st0.1) (hatG 0)) k hC2 hfin_gr

/-! ### Exact Layer-Independence Invariant and one-step overflow decomposition -/

private theorem pi_pi_bind {ι₁ ι₂ α β : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α] [Finite β]
    (p : PMF α) (K : α → PMF β) :
    (Cslib.Probability.PMF.pi fun _ : ι₁ =>
      Cslib.Probability.PMF.pi fun _ : ι₂ => p).bind
      (fun g => Cslib.Probability.PMF.pi fun i =>
        Cslib.Probability.PMF.pi fun j => K (g i j)) =
    Cslib.Probability.PMF.pi fun _ : ι₁ =>
      Cslib.Probability.PMF.pi fun _ : ι₂ => p.bind K := by
  have h1 := Cslib.Probability.PMF.pi_bind
    (fun _ : ι₁ => Cslib.Probability.PMF.pi fun _ : ι₂ => p)
    (fun _ g => Cslib.Probability.PMF.pi fun j => K (g j))
  rw [← h1]
  congr 1; funext _
  exact (Cslib.Probability.PMF.pi_bind (fun _ : ι₂ => p) (fun _ => K)).symm

/-- **Exact Layer-Independence Invariant**: forgetting the Boolean overflow flag, the joint
distribution of `(h, groups)` after `k` layer pairs in `layeredRun B n_t n_s θ k rem` equals
drawing `h ~ layeredTableLaw k` and then drawing `rem * n_t * n_s` conditionally independent
sample states from `B.rpLayer h (2 * k)`. -/
theorem layeredRun_marginal_eq (B : NormalNFBDD n) (n_t n_s θ : ℕ) :
    ∀ (k rem : ℕ),
      (B.layeredRun n_t n_s θ k rem).map (fun state => (state.1, state.2.2)) =
      (B.layeredTableLaw n_t n_s k).bind fun h =>
        (Cslib.Probability.PMF.pi fun _ : Fin rem =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
            B.rpLayer h (2 * k)).map (h, ·)
  | 0, rem => by
    simp only [layeredRun, layeredTableLaw, pmf_map_pure, PMF.pure_bind, rpLayer]
    have hpi : (Cslib.Probability.PMF.pi fun _ : Fin rem =>
        Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => PMF.pure B.rpInit) =
        PMF.pure (fun _ _ => B.rpInit) := by
      ext gs
      simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
      by_cases hEq : gs = fun _ _ => B.rpInit
      · subst hEq; simp
      · simp only [hEq, ↓reduceIte]
        obtain ⟨g, hg⟩ : ∃ g, gs g ≠ fun _ => B.rpInit := by
          by_contra hall; push Not at hall; exact hEq (funext hall)
        obtain ⟨r, hr⟩ : ∃ r, gs g r ≠ B.rpInit := by
          by_contra hall; push Not at hall; exact hg (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ g)
          (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]))
    rw [hpi, pmf_map_pure]
  | k + 1, rem => by
    have hdrop :
        (B.layeredRun n_t n_s θ (k + 1) rem).map (fun state => (state.1, state.2.2)) =
        ((B.layeredRun n_t n_s θ k (rem + 1)).map (fun state => (state.1, state.2.2))).bind
          fun p =>
            let h_odd := B.updateOddTable k p.1
            (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
              Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                B.rpStepOdd h_odd k (p.2 g r)).bind fun oddGroups =>
              (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
                Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                  B.rpStepEvenHat h_odd k (oddGroups g r)).bind fun hatGroups =>
                let h_even := B.updateEvenTable n_t n_s k h_odd (hatGroups 0)
                (Cslib.Probability.PMF.pi fun g : Fin rem =>
                  Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                    B.rpStepEvenFinal h_even k (hatGroups g.succ r)).map (h_even, ·) := by
      simp only [layeredRun, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
    rw [hdrop, B.layeredRun_marginal_eq n_t n_s θ k (rem + 1)]
    simp only [layeredTableLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext h
    set h_odd := B.updateOddTable k h
    have hcongr1 : B.rpLayer h (2 * k) = B.rpLayer h_odd (2 * k) :=
      B.rpLayer_congr (2 * k) fun q hl => (B.updateOddTable_eq_of_layer_le k h hl).symm
    rw [hcongr1]
    have hstep1 :
        (Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h_odd (2 * k)).bind
          (fun groups =>
            (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
              Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                B.rpStepOdd h_odd k (groups g r)).bind fun oddGroups =>
              Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
                Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                  B.rpStepEvenHat h_odd k (oddGroups g r)) =
        Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpOrHat h_odd k := by
      rw [← PMF.bind_bind, pi_pi_bind, ← B.rpLayer_odd h_odd k, pi_pi_bind]
      rfl
    have hassoc :
        (Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h_odd (2 * k)).bind
          (fun groups =>
            (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
              Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                B.rpStepOdd h_odd k (groups g r)).bind fun oddGroups =>
              (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
                Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                  B.rpStepEvenHat h_odd k (oddGroups g r)).bind fun hatGroups =>
                let h_even := B.updateEvenTable n_t n_s k h_odd (hatGroups 0)
                (Cslib.Probability.PMF.pi fun g : Fin rem =>
                  Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                    B.rpStepEvenFinal h_even k (hatGroups g.succ r)).map (h_even, ·)) =
        ((Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => B.rpLayer h_odd (2 * k)).bind
          (fun groups =>
            (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
              Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                B.rpStepOdd h_odd k (groups g r)).bind fun oddGroups =>
              Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
                Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
                  B.rpStepEvenHat h_odd k (oddGroups g r))).bind fun hatGroups =>
          let h_even := B.updateEvenTable n_t n_s k h_odd (hatGroups 0)
          (Cslib.Probability.PMF.pi fun g : Fin rem =>
            Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
              B.rpStepEvenFinal h_even k (hatGroups g.succ r)).map (h_even, ·) := by
      simp only [PMF.bind_bind]
    rw [hassoc, hstep1, Cslib.Probability.PMF.pi_fin_succ rem]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    congr 1; funext hat0
    set h_even := B.updateEvenTable n_t n_s k h_odd hat0
    have hcongr2 : B.rpOrHat h_odd k = B.rpOrHat h_even k :=
      B.rpOrHat_congr k fun q hl => (B.updateEvenTable_eq_of_layer_le n_t n_s k h_odd hat0 hl).symm
    rw [hcongr2, ← PMF.map_bind, pi_pi_bind, ← B.rpLayer_even h_even k]
    simp only [Nat.mul_add, Nat.mul_one]

/-- The table marginal of `layeredRun B n_t n_s θ k rem` is `layeredTableLaw B n_t n_s k`. -/
theorem layeredRun_table_marginal_eq (B : NormalNFBDD n) (n_t n_s θ k rem : ℕ) :
    (B.layeredRun n_t n_s θ k rem).map Prod.fst = B.layeredTableLaw n_t n_s k := by
  have h1 : (B.layeredRun n_t n_s θ k rem).map Prod.fst =
      ((B.layeredRun n_t n_s θ k rem).map (fun state => (state.1, state.2.2))).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [h1, B.layeredRun_marginal_eq]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, PMF.bind_pure]

/-- One-step decomposition of the joint `(good table ∧ overflow)` probability in `layeredRun`,
splitting step-`(k+1)` overflow into previous overflow, odd-layer overflow at `2k + 1`, and
even-layer overflow at `2k + 2`. -/
theorem layeredRun_overflow_step_le (B : NormalNFBDD n) (n_t n_s θ k rem : ℕ)
    (G : ℕ → (Fin B.numNodes → ℚ) → Prop)
    (hG_odd : ∀ h, G (2 * k + 2) h → G (2 * k + 1) h)
    (hG_even : ∀ h, G (2 * k + 1) h → G (2 * k) h)
    (hG_congr : ∀ L h₁ h₂, (∀ q, B.layer q ≤ L → h₁ q = h₂ q) → G L h₁ → G L h₂) :
    ((B.layeredRun n_t n_s θ (k + 1) rem).toOuterMeasure
      {st | st.2.1 = true ∧ G (2 * (k + 1)) st.1}).toReal ≤
    ((B.layeredRun n_t n_s θ k (rem + 1)).toOuterMeasure
      {st | st.2.1 = true ∧ G (2 * k) st.1}).toReal +
    (((B.layeredTableLaw n_t n_s k).bind fun h =>
        let h_odd := B.updateOddTable k h
        (Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
            B.rpLayer h_odd (2 * k + 1)).map (h_odd, ·)).toOuterMeasure
      {p | G (2 * k + 1) p.1 ∧
        ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (p.2 g r q).card}).toReal +
    (((B.layeredTableLaw n_t n_s (k + 1)).bind fun h =>
        (Cslib.Probability.PMF.pi fun _ : Fin rem =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
            B.rpLayer h (2 * k + 2)).map (h, ·)).toOuterMeasure
      {p | G (2 * k + 2) p.1 ∧
        ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (p.2 g r q).card}).toReal := by
  let joint := (B.layeredRun n_t n_s θ k (rem + 1)).bind fun state =>
    let h_odd := B.updateOddTable k state.1
    (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
      Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        B.rpStepOdd h_odd k (state.2.2 g r)).bind fun oddGroups =>
      (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
        Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          B.rpStepEvenHat h_odd k (oddGroups g r)).bind fun hatGroups =>
        let h_even := B.updateEvenTable n_t n_s k h_odd (hatGroups 0)
        (Cslib.Probability.PMF.pi fun g : Fin rem =>
          Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            B.rpStepEvenFinal h_even k (hatGroups g.succ r)).map fun finGroups =>
          (state, oddGroups, h_even, finGroups)
  let projFinal := fun x :
      ((Fin B.numNodes → ℚ) × Bool × (Fin (rem + 1) → Fin n_t × Fin n_s → SampleState B)) ×
      (Fin (rem + 1) → Fin n_t × Fin n_s → SampleState B) ×
      (Fin B.numNodes → ℚ) ×
      (Fin rem → Fin n_t × Fin n_s → SampleState B) =>
    let ovOdd := x.1.2.1 || decide (∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (x.2.1 g r q).card)
    let ovEven := ovOdd || decide (∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (x.2.2.2 g r q).card)
    (x.2.2.1, ovEven, x.2.2.2)
  have hrun_eq : B.layeredRun n_t n_s θ (k + 1) rem = joint.map projFinal := by
    simp only [layeredRun, joint, projFinal, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hproj1 : joint.map Prod.fst = B.layeredRun n_t n_s θ k (rem + 1) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const, PMF.bind_const,
      PMF.bind_pure]
  have hproj2 : joint.map (fun x => (B.updateOddTable k x.1.1, x.2.1)) =
      (B.layeredTableLaw n_t n_s k).bind fun h =>
        let h_odd := B.updateOddTable k h
        (Cslib.Probability.PMF.pi fun _ : Fin (rem + 1) =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
            B.rpLayer h_odd (2 * k + 1)).map (h_odd, ·) := by
    have hstep : joint.map (fun x => (B.updateOddTable k x.1.1, x.2.1)) =
        ((B.layeredRun n_t n_s θ k (rem + 1)).map (fun s => (s.1, s.2.2))).bind fun p =>
          let h_odd := B.updateOddTable k p.1
          (Cslib.Probability.PMF.pi fun g : Fin (rem + 1) =>
            Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
              B.rpStepOdd h_odd k (p.2 g r)).map (h_odd, ·) := by
      simp only [joint, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def,
        pmf_map_const, PMF.bind_const]
      rfl
    rw [hstep, B.layeredRun_marginal_eq]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext h
    set h_odd := B.updateOddTable k h
    have hc : B.rpLayer h (2 * k) = B.rpLayer h_odd (2 * k) :=
      B.rpLayer_congr (2 * k) fun q hl => (B.updateOddTable_eq_of_layer_le k h hl).symm
    rw [hc, ← PMF.map_bind, pi_pi_bind, ← B.rpLayer_odd h_odd k]
  have hproj3 : joint.map (fun x => (x.2.2.1, x.2.2.2)) =
      (B.layeredTableLaw n_t n_s (k + 1)).bind fun h =>
        (Cslib.Probability.PMF.pi fun _ : Fin rem =>
          Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
            B.rpLayer h (2 * k + 2)).map (h, ·) := by
    have h1 : joint.map (fun x => (x.2.2.1, x.2.2.2)) =
        (B.layeredRun n_t n_s θ (k + 1) rem).map (fun s => (s.1, s.2.2)) := by
      rw [hrun_eq, PMF.map_comp]; rfl
    rw [h1, B.layeredRun_marginal_eq]
    simp only [Nat.mul_add, Nat.mul_one]
  rw [hrun_eq, toOuterMeasure_map_apply_toReal]
  let JointTy :=
    ((Fin B.numNodes → ℚ) × Bool × (Fin (rem + 1) → Fin n_t × Fin n_s → SampleState B)) ×
    (Fin (rem + 1) → Fin n_t × Fin n_s → SampleState B) ×
    (Fin B.numNodes → ℚ) ×
    (Fin rem → Fin n_t × Fin n_s → SampleState B)
  let E1 : Set JointTy := (Prod.fst : JointTy → _) ⁻¹'
    {st | st.2.1 = true ∧ G (2 * k) st.1}
  let E2 : Set JointTy := (fun x : JointTy => (B.updateOddTable k x.1.1, x.2.1)) ⁻¹'
    {p | G (2 * k + 1) p.1 ∧ ∃ g r q, B.layer q = 2 * k + 1 ∧ θ ≤ (p.2 g r q).card}
  let E3 : Set JointTy := (fun x : JointTy => (x.2.2.1, x.2.2.2)) ⁻¹'
    {p | G (2 * k + 2) p.1 ∧ ∃ g r q, B.layer q = 2 * k + 2 ∧ θ ≤ (p.2 g r q).card}
  have hsub : ∀ x ∈ joint.support,
      x ∈ projFinal ⁻¹' {st | st.2.1 = true ∧ G (2 * (k + 1)) st.1} →
      x ∈ (E1 ∪ E2) ∪ E3 := by
    intro x hx hmem
    simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨st0, _, oddG, _, hatG, _, finG, _, rfl⟩ := hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, projFinal, Bool.or_eq_true,
      decide_eq_true_eq] at hmem
    obtain ⟨hov, hG2⟩ := hmem
    have hG2' : G (2 * k + 2) (B.updateEvenTable n_t n_s k (B.updateOddTable k st0.1) (hatG 0)) :=
      by simpa [Nat.mul_add] using hG2
    have hG1 : G (2 * k + 1) (B.updateOddTable k st0.1) :=
      hG_congr (2 * k + 1) _ _
        (fun q hl => B.updateEvenTable_eq_of_layer_le n_t n_s k _ (hatG 0) hl) (hG_odd _ hG2')
    have hG0 : G (2 * k) st0.1 :=
      hG_congr (2 * k) _ _
        (fun q hl => B.updateOddTable_eq_of_layer_le k st0.1 hl) (hG_even _ hG1)
    rcases hov with (hov0 | hovOdd) | hovEven
    · exact Or.inl (Or.inl ⟨hov0, hG0⟩)
    · exact Or.inl (Or.inr ⟨hG1, hovOdd⟩)
    · exact Or.inr ⟨hG2', hovEven⟩
  refine le_trans (toOuterMeasure_mono_support_any joint hsub) ?_
  refine le_trans (toOuterMeasure_union_toReal_le joint (E1 ∪ E2) E3) ?_
  refine le_trans (add_le_add (toOuterMeasure_union_toReal_le joint E1 E2) le_rfl) ?_
  dsimp only [E1, E2, E3]
  rw [← toOuterMeasure_map_apply_toReal joint Prod.fst, hproj1,
    ← toOuterMeasure_map_apply_toReal joint (fun x => (B.updateOddTable k x.1.1, x.2.1)),
    hproj2,
    ← toOuterMeasure_map_apply_toReal joint (fun x => (x.2.2.1, x.2.2.2)), hproj3]

end NormalNFBDD

end Papers.arxiv_2406_16515
