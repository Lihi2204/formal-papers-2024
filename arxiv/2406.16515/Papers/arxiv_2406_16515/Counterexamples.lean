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

public import Papers.arxiv_2406_16515.Algorithm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Lemma 4 Eq. 1, Lemma 9 Expectation Step, and Lemma 8 Bounds

Constructs the concrete 1-variable `NormalNFBDD 1` witness `counterexB1` and proves `0`-sorry
counterexamples under standard Lean axioms for:

1. **Mutual contradiction of Lemma 4 Eq. 1 (`main.tex:480-482`) and Fact 1 (`main.tex:491-493`)**
   for every `n_t ≥ 1, n_s ≥ 1` (`not_lemma4_and_fact1_eq1`).
2. **Failure of the Lemma 9 expectation-factorization step (`main.tex:801-803`)** on `counterexB1`
   for `n_t = n_s = 1` (`not_lemma9_expectation_step`: `1 / 4 ≠ 1 / 8`).
3. **Failure of the Lemma 8 Chebyshev parameter inequality (`main.tex:744-748`) and layer-count
   bound (`main.tex:721-725`)** (`not_chebyshev_bound_paper_ns`,
   `not_chebyshev_bound_paper_ns_nat`, `not_variance_sum_layer_bound`).

See `CounterexamplesEq2.lean` for the companion 2-variable refutation of Lemma 4 Eq. 2 + Fact 1.

## Main definitions

* `Papers.arxiv_2406_16515.counterexB1`: 1-variable `NormalNFBDD 1` with `|mod(q_source)| = 2`.

## Main results

* `Papers.arxiv_2406_16515.not_lemma4_and_fact1_eq1`
* `Papers.arxiv_2406_16515.not_lemma9_expectation_step`
* `Papers.arxiv_2406_16515.not_chebyshev_bound_paper_ns`
* `Papers.arxiv_2406_16515.not_chebyshev_bound_paper_ns_nat`
* `Papers.arxiv_2406_16515.not_variance_sum_layer_bound`
-/

public section

namespace Papers.arxiv_2406_16515

open Finset NormalNFBDD
open scoped unitInterval ENNReal

/-! ### Shared finite-`PMF` evaluation helpers -/

/-- A product of point-mass `PMF.pure` distributions is the point mass on the tuple. -/
theorem pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (f : ∀ i, α i) :
    Cslib.Probability.PMF.pi (fun i => PMF.pure (f i)) = PMF.pure f := by
  ext g
  simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
  by_cases hEq : g = f
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ f i := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Retaining every element with probability `1` under `reducePMF` is deterministic. -/
theorem reducePMF_one {α : Type*} [Fintype α] (S : Finset α) :
    reducePMF S (1 : I) = PMF.pure S := by
  classical
  have hsupp : ∀ T ∈ (reducePMF S (1 : I)).support, T = S := by
    intro T hT
    refine Finset.Subset.antisymm (mem_support_reducePMF_subset hT) fun a ha => ?_
    by_contra hna
    have hprob : ((reducePMF S (1 : I)).toOuterMeasure {U | a ∈ U}).toReal = 1 := by
      rw [prob_mem_reducePMF]; simp [ha]
    have hcompl : ((reducePMF S (1 : I)).toOuterMeasure ({U | a ∈ U})ᶜ).toReal = 0 := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (reducePMF S (1 : I)) {U | a ∈ U}
      linarith
    have hpos : 0 < (reducePMF S (1 : I) T).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hT) (PMF.apply_ne_top _ _)
    have hle : (reducePMF S (1 : I) T).toReal ≤
        ((reducePMF S (1 : I)).toOuterMeasure ({U | a ∈ U})ᶜ).toReal := by
      have hsingle : (reducePMF S (1 : I) T).toReal =
          ((reducePMF S (1 : I)).toOuterMeasure {T}).toReal := by
        simp
      rw [hsingle]
      exact toOuterMeasure_mono_support (reducePMF S (1 : I)) fun U _ hUT => by
        rw [Set.mem_singleton_iff] at hUT
        subst hUT
        exact hna
    linarith
  have h1 : reducePMF S (1 : I) S = 1 := by
    have htot := (reducePMF S (1 : I)).tsum_coe
    rw [tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_eq_single S] at htot
    · exact htot
    · intro T _ hTne
      by_contra hnz
      exact hTne (hsupp T ((PMF.mem_support_iff _ _).mpr hnz))
    · intro h; exact absurd (Finset.mem_univ _) h
  ext T
  by_cases hT : T = S
  · subst hT; simp [h1]
  · have hz : reducePMF S (1 : I) T = 0 := by
      by_contra hnz; exact hT (hsupp T ((PMF.mem_support_iff _ _).mpr hnz))
    simp [hz, PMF.pure_apply, hT]

/-- Point probabilities of `reducePMF {a} p` on `{a}` and `∅`. -/
theorem reducePMF_singleton_apply {α : Type*} [Fintype α] (a : α) (p : I) :
    reducePMF ({a} : Finset α) p {a} = ENNReal.ofReal (p : ℝ) ∧
    reducePMF ({a} : Finset α) p ∅ = ENNReal.ofReal (1 - (p : ℝ)) := by
  classical
  have hmem : ((reducePMF ({a} : Finset α) p).toOuterMeasure {S | a ∈ S}).toReal = (p : ℝ) := by
    rw [prob_mem_reducePMF]; simp
  have hsupp : ∀ S ∈ (reducePMF ({a} : Finset α) p).support, S = {a} ∨ S = ∅ := fun S hS =>
    (Finset.subset_singleton_iff.mp (mem_support_reducePMF_subset hS)).symm
  have hfull_eq : (reducePMF ({a} : Finset α) p).toOuterMeasure {S | a ∈ S} =
      reducePMF ({a} : Finset α) p {a} := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype (L := SummationFilter.unconditional _),
      Finset.sum_eq_single ({a} : Finset α)]
    · simp [Set.indicator]
    · intro S _ hSne
      by_cases hS : S ∈ (reducePMF ({a} : Finset α) p).support
      · rcases hsupp S hS with rfl | rfl
        · exact absurd rfl hSne
        · simp [Set.indicator]
      · have hz : reducePMF ({a} : Finset α) p S = 0 := by simpa [PMF.mem_support_iff] using hS
        simp [Set.indicator, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : reducePMF ({a} : Finset α) p {a} = ENNReal.ofReal (p : ℝ) := by
    rw [← hfull_eq, ← hmem, ENNReal.ofReal_toReal (toOuterMeasure_apply_ne_top _ _)]
  have hsum : reducePMF ({a} : Finset α) p {a} + reducePMF ({a} : Finset α) p ∅ = 1 := by
    have htot := (reducePMF ({a} : Finset α) p).tsum_coe
    rw [tsum_fintype (L := SummationFilter.unconditional _)] at htot
    rw [← htot]
    have hpair : ∑ S : Finset α, reducePMF ({a} : Finset α) p S =
        ∑ S ∈ ({({a} : Finset α), (∅ : Finset α)} : Finset (Finset α)),
          reducePMF ({a} : Finset α) p S := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
      by_contra hnz
      rcases hsupp S ((PMF.mem_support_iff _ _).mpr hnz) with rfl | rfl <;> simp at hSnot
    rw [hpair, Finset.sum_pair (by simp)]
  have h2 : reducePMF ({a} : Finset α) p ∅ = ENNReal.ofReal (1 - (p : ℝ)) := by
    have hge : 0 ≤ (p : ℝ) := p.2.1
    have hne : reducePMF ({a} : Finset α) p ∅ ≠ ⊤ := PMF.apply_ne_top _ _
    have hreal : (reducePMF ({a} : Finset α) p ∅).toReal = 1 - (p : ℝ) := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne, h1, ENNReal.toReal_ofReal hge,
        ENNReal.toReal_one] at this
      linarith
    rw [← hreal, ENNReal.ofReal_toReal hne]
  exact ⟨h1, h2⟩

/-- Probability of a coordinatewise conjunction under an i.i.d. finite product `PMF.pi`. -/
theorem prob_pi_forall {ι α : Type*} [Fintype ι] [Finite α]
    (p : PMF α) (P : α → Prop) :
    ((Cslib.Probability.PMF.pi fun _ : ι => p).toOuterMeasure {f | ∀ i, P (f i)}).toReal =
      ((p.toOuterMeasure {a | P a}).toReal) ^ (Fintype.card ι) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_pred_toReal]
  have h1 : ∀ f : ι → α,
      (Cslib.Probability.PMF.pi (fun _ : ι => p) f).toReal *
          (if ∀ i, P (f i) then (1 : ℝ) else 0) =
        ∏ i : ι, ((p (f i)).toReal * if P (f i) then (1 : ℝ) else 0) := by
    intro f
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, P (f i)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) => (p a).toReal * if P a then (1 : ℝ) else 0)]
  simp only [← toOuterMeasure_pred_toReal p P, Finset.prod_const, Finset.card_univ]

/-! ### Counterexample 1: `counterexB1 : NormalNFBDD 1` -/

/-- Underlying 1-variable `NBDD` with `zeroSink = 0`, `oneSink = 1`, `q₁ = ite(x₀, 1, 1)` (`2`),
and `source = orNode [2]` (`3`). -/
@[expose]
def counterexNBDD1 : NBDD 1 where
  numNodes := 4
  kind
    | ⟨0, _⟩ => .sink0
    | ⟨1, _⟩ => .sink1
    | ⟨2, _⟩ => .decision ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    | ⟨3, _⟩ => .orNode [⟨2, by decide⟩]
  zeroSink := ⟨0, by decide⟩
  oneSink := ⟨1, by decide⟩
  source := ⟨3, by decide⟩
  sink0_iff := by intro q; fin_cases q <;> simp
  sink1_iff := by intro q; fin_cases q <;> simp
  isDag := by
    intro q c hc
    fin_cases q
    · cases hc
    · cases hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · cases hc'

/-- Concrete 1-variable `NormalNFBDD 1` with `|mod(source)| = 2`. -/
@[expose]
def counterexB1 : NormalNFBDD 1 where
  toNBDD := counterexNBDD1
  n_pos := by decide
  isFree := by
    intro q x q1 q0 hk
    fin_cases q <;> cases hk
    change ⟨0, by decide⟩ ∉ counterexNBDD1.var counterexNBDD1.oneSink ∧
      ⟨0, by decide⟩ ∉ counterexNBDD1.var counterexNBDD1.oneSink
    simp [counterexNBDD1.var_oneSink]
  isZeroReduced := by
    refine ⟨?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      simp [counterexNBDD1]
    · intro q cs hk
      fin_cases q <;> cases hk
      simp only [counterexNBDD1, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      intro h; exact absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)
  isAlternating := by
    refine ⟨rfl, ?_, ?_⟩
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      rcases List.mem_cons.mp hc with rfl | hc'
      · rfl
      · cases hc'
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      decide
  isOneComplete := by
    have hvar1 : counterexNBDD1.var ⟨1, by decide⟩ = ∅ := counterexNBDD1.var_oneSink
    have hvar2 : counterexNBDD1.var ⟨2, by decide⟩ = Finset.univ := by
      have h := counterexNBDD1.var_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl
      ext x; fin_cases x; simp [h]
    have hvar3 : counterexNBDD1.var ⟨3, by decide⟩ = Finset.univ := by
      have h := counterexNBDD1.var_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl
      simp [h, hvar2]
    refine ⟨hvar3, ?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      constructor <;> intro _ <;>
        (ext y; fin_cases y; simp [show counterexNBDD1.var (1 : Fin 4) = ∅ from hvar1])
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hvar2.trans hvar3.symm
      · cases hc'

/-- Node `0` (`0`-sink) of `counterexB1`. -/
abbrev c1N0 : Fin counterexB1.numNodes := ⟨0, by decide⟩
/-- Node `1` (`1`-sink) of `counterexB1`. -/
abbrev c1N1 : Fin counterexB1.numNodes := ⟨1, by decide⟩
/-- Node `2` (`ite(x₀, 1, 1)`) of `counterexB1`. -/
abbrev c1N2 : Fin counterexB1.numNodes := ⟨2, by decide⟩
/-- Node `3` (`source = orNode [2]`) of `counterexB1`. -/
abbrev c1N3 : Fin counterexB1.numNodes := ⟨3, by decide⟩

/-- The `x₀ ↦ true` model of `counterexB1`. -/
@[expose] def c1True : PartialAssign 1 := fun _ => some true
/-- The `x₀ ↦ false` model of `counterexB1`. -/
@[expose] def c1False : PartialAssign 1 := fun _ => some false

/-- `c1True ≠ c1False`. -/
theorem c1True_ne_c1False : c1True ≠ c1False := by
  intro h; have := congrFun h ⟨0, by decide⟩; simp [c1True, c1False] at this

private theorem counterexB1_mods_q1 : counterexB1.mods c1N2 = {c1True, c1False} := by
  have hk : counterexB1.kind c1N2 = .decision ⟨0, by decide⟩ c1N1 c1N1 := rfl
  rw [counterexB1.mods_decision hk]
  have h1 : counterexB1.mods c1N1 = {emptyAssign 1} := counterexB1.mods_oneSink
  rw [h1]
  have heT : extendAssign (emptyAssign 1) (0 : Fin 1) true = c1True := by
    funext x; fin_cases x; rfl
  have heF : extendAssign (emptyAssign 1) (0 : Fin 1) false = c1False := by
    funext x; fin_cases x; rfl
  ext α
  simp only [tensorAssign_singleton, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  change (α = extendAssign (emptyAssign 1) (0 : Fin 1) true ∨
      α = extendAssign (emptyAssign 1) (0 : Fin 1) false) ↔ α = c1True ∨ α = c1False
  rw [heT, heF]

/-- `counterexB1.mods counterexB1.source = {c1True, c1False}`. -/
theorem counterexB1_mods_source :
    counterexB1.mods counterexB1.source = {c1True, c1False} := by
  ext α
  have hk : counterexB1.kind counterexB1.source = .orNode [c1N2] := rfl
  rw [counterexB1.mem_mods_orNode hk]
  simp only [List.mem_singleton, exists_eq_left, counterexB1_mods_q1]

/-- Exact layer numbers of all four nodes of `counterexB1`. -/
theorem counterexB1_layers :
    counterexB1.layer c1N0 = 0 ∧ counterexB1.layer c1N1 = 0 ∧
    counterexB1.layer c1N2 = 1 ∧ counterexB1.layer c1N3 = 2 := by
  have h0 : counterexB1.layer c1N0 = 0 := counterexB1.layer_zeroSink
  have h1 : counterexB1.layer c1N1 = 0 := counterexB1.layer_oneSink
  have h3 : counterexB1.layer c1N3 = 2 := counterexB1.layer_source
  have h2 : counterexB1.layer c1N2 = 1 := by
    have := counterexB1.layer_child_of_orNode (q := c1N3) (cs := [c1N2]) rfl List.mem_cons_self
    omega
  exact ⟨h0, h1, h2, h3⟩

/-- Table `h_odd` at layer `1` for `counterexB1`. -/
@[expose] def c1TableOdd : Fin counterexB1.numNodes → ℚ :=
  counterexB1.updateOddTable 0 counterexB1.initTable

/-- Table `h_quarter` fixing `h(source) = 1/4` for `counterexB1`. -/
@[expose] def c1TableQuarter : Fin counterexB1.numNodes → ℚ :=
  Function.update c1TableOdd counterexB1.source (1 / 4)

/-- Values of `c1TableOdd` on `c1N1` (`1`) and `c1N2` (`1/2`). -/
theorem c1TableOdd_vals : c1TableOdd c1N1 = 1 ∧ c1TableOdd c1N2 = 1 / 2 := by
  obtain ⟨_, h1, h2, _⟩ := counterexB1_layers
  constructor
  · simp [c1TableOdd, updateOddTable, h1, initTable]
  · simp only [c1TableOdd, updateOddTable, h2, ↓reduceIte]
    change counterexB1.decProb counterexB1.initTable c1N1 c1N1 = 1 / 2
    simp [decProb, initTable, c1N1, counterexB1, counterexNBDD1]
    norm_num

private theorem c1TableQuarter_valid : counterexB1.ValidTableUpTo 2 c1TableQuarter := by
  obtain ⟨h1v, h2v⟩ := c1TableOdd_vals
  have h1q : c1TableQuarter c1N1 = 1 := by
    rw [c1TableQuarter, Function.update_of_ne (by decide)]; exact h1v
  have h2q : c1TableQuarter c1N2 = 1 / 2 := by
    rw [c1TableQuarter, Function.update_of_ne (by decide)]; exact h2v
  have h3q : c1TableQuarter c1N3 = 1 / 4 := by
    change Function.update c1TableOdd counterexB1.source (1 / 4) counterexB1.source = 1 / 4
    exact Function.update_self _ _ _
  refine ⟨h1q, ?_, ?_, ?_⟩
  · intro q hq0 _
    fin_cases q
    · exact absurd rfl hq0
    · change 0 < c1TableQuarter c1N1 ∧ c1TableQuarter c1N1 ≤ 1; norm_num [h1q]
    · change 0 < c1TableQuarter c1N2 ∧ c1TableQuarter c1N2 ≤ 1; norm_num [h2q]
    · change 0 < c1TableQuarter c1N3 ∧ c1TableQuarter c1N3 ≤ 1; norm_num [h3q]
  · intro q x q1 q0 _ hk
    fin_cases q <;> cases hk
    change c1TableQuarter c1N2 = counterexB1.decProb c1TableQuarter c1N1 c1N1
    unfold decProb
    have hne : c1N1 ≠ counterexB1.zeroSink := by decide
    simp only [hne, ↓reduceIte]
    norm_num [h1q, h2q]
  · intro q cs _ hk
    fin_cases q <;> cases hk
    change c1TableQuarter c1N3 ≤ counterexB1.minChildProb c1TableQuarter [c1N2]
    simp only [minChildProb, List.foldl_nil]
    norm_num [h2q, h3q]

private theorem rpDecNode_counterexB1_probs :
    counterexB1.rpDecNode c1TableOdd counterexB1.rpInit c1N2 {c1True, c1False} =
      ENNReal.ofReal (1 / 4) ∧
    counterexB1.rpDecNode c1TableOdd counterexB1.rpInit c1N2 ∅ =
      ENNReal.ofReal (1 / 4) := by
  obtain ⟨h1v, h2v⟩ := c1TableOdd_vals
  have hrat : (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1) : ℝ) = 1 / 2 := by
    rw [ratUnitInterval_coe (by norm_num [h2v]) (by norm_num [h1v]) (by norm_num [h1v, h2v])]
    norm_num [h1v, h2v]
  have hred := reducePMF_singleton_apply (emptyAssign 1)
    (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1))
  rw [hrat] at hred
  have hrp : counterexB1.rpInit c1N1 = {emptyAssign 1} := by
    change (if counterexB1.oneSink = counterexB1.oneSink then {emptyAssign 1} else ∅) = _
    simp
  have heT : extendAssign (emptyAssign 1) (0 : Fin 1) true = c1True := by
    funext x; fin_cases x; rfl
  have heF : extendAssign (emptyAssign 1) (0 : Fin 1) false = c1False := by
    funext x; fin_cases x; rfl
  have hT : tensorAssign ({emptyAssign 1} : Finset (PartialAssign 1)) (0 : Fin 1) true =
      {c1True} := by simp [heT]
  have hF : tensorAssign ({emptyAssign 1} : Finset (PartialAssign 1)) (0 : Fin 1) false =
      {c1False} := by simp [heF]
  have hT0 : tensorAssign (∅ : Finset (PartialAssign 1)) (0 : Fin 1) true = ∅ :=
    tensorAssign_empty _ _
  have hF0 : tensorAssign (∅ : Finset (PartialAssign 1)) (0 : Fin 1) false = ∅ :=
    tensorAssign_empty _ _
  have hsupp : ∀ s ∈ (reducePMF ({emptyAssign 1} : Finset (PartialAssign 1))
      (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1))).support,
      s = {emptyAssign 1} ∨ s = ∅ := fun s hs =>
    (Finset.subset_singleton_iff.mp (mem_support_reducePMF_subset hs)).symm
  have hcalc : ∀ target : Finset (PartialAssign 1),
      counterexB1.rpDecNode c1TableOdd counterexB1.rpInit c1N2 target =
      ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal (1 / 2) * (if target = {c1True, c1False} then 1 else 0) +
         ENNReal.ofReal (1 - 1 / 2) * (if target = {c1True} then 1 else 0)) +
      ENNReal.ofReal (1 - 1 / 2) *
        (ENNReal.ofReal (1 / 2) * (if target = {c1False} then 1 else 0) +
         ENNReal.ofReal (1 - 1 / 2) * (if target = ∅ then 1 else 0)) := by
    intro target
    unfold rpDecNode
    change ((reducePMF (counterexB1.rpInit c1N1)
        (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1))).bind fun s1 =>
      (reducePMF (counterexB1.rpInit c1N1)
        (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1))).map fun s0 =>
        tensorAssign s1 (0 : Fin 1) true ∪ tensorAssign s0 (0 : Fin 1) false) target = _
    rw [hrp, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _)]
    have hsum2 : ∀ (f : Finset (PartialAssign 1) → ℝ≥0∞),
        ∑ s : Finset (PartialAssign 1),
          reducePMF ({emptyAssign 1} : Finset (PartialAssign 1))
            (ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1)) s * f s =
        ENNReal.ofReal (1 / 2) * f {emptyAssign 1} +
        ENNReal.ofReal (1 - 1 / 2) * f ∅ := by
      intro f
      set pI := ratUnitInterval (c1TableOdd c1N2) (c1TableOdd c1N1)
      rw [← Finset.sum_subset (s₁ := {({emptyAssign 1} : Finset (PartialAssign 1)), ∅})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by simp), hred.1, hred.2]
      · intro s _ hs
        by_cases hsup : s ∈ (reducePMF ({emptyAssign 1} : Finset (PartialAssign 1)) pI).support
        · rcases hsupp s hsup with rfl | rfl <;> simp at hs
        · have hz : reducePMF ({emptyAssign 1} : Finset (PartialAssign 1)) pI s = 0 := by
            simpa [PMF.mem_support_iff] using hsup
          simp [hz]
    rw [hsum2]
    congr 1
    · congr 1
      rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
      have h1' := hsum2 (fun s0 => if target = tensorAssign ({emptyAssign 1} : Finset _)
        (0 : Fin 1) true ∪ tensorAssign s0 (0 : Fin 1) false then (1 : ℝ≥0∞) else 0)
      simpa [hT, hF, hF0, mul_comm] using h1'
    · congr 1
      rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
      have h2' := hsum2 (fun s0 => if target = tensorAssign (∅ : Finset _)
        (0 : Fin 1) true ∪ tensorAssign s0 (0 : Fin 1) false then (1 : ℝ≥0∞) else 0)
      simpa [hT0, hF, hF0, mul_comm] using h2'
  have hne1 : ({c1True, c1False} : Finset (PartialAssign 1)) ≠ {c1True} := by
    intro h
    have : c1False ∈ ({c1True} : Finset (PartialAssign 1)) := h ▸ by simp
    simp [c1True_ne_c1False.symm] at this
  have hne2 : ({c1True, c1False} : Finset (PartialAssign 1)) ≠ {c1False} := by
    intro h
    have : c1True ∈ ({c1False} : Finset (PartialAssign 1)) := h ▸ by simp
    simp [c1True_ne_c1False] at this
  have hne3 : ({c1True, c1False} : Finset (PartialAssign 1)) ≠ ∅ := by simp
  constructor
  · rw [hcalc {c1True, c1False}]
    simp only [↓reduceIte, hne1, hne2, hne3, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [hcalc ∅]
    simp only [↓reduceIte, hne3.symm, Finset.empty_ne_singleton, mul_one, mul_zero,
      add_zero, zero_add]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

private theorem counterexB1_hat_deterministic (st : SampleState counterexB1) :
    counterexB1.rpStepEvenHat c1TableOdd 0 st =
      PMF.pure (Function.update st counterexB1.source (st c1N2)) := by
  obtain ⟨h0, h1, h2, h3⟩ := counterexB1_layers
  obtain ⟨_, h2v⟩ := c1TableOdd_vals
  have hnode : counterexB1.rpOrHatNode c1TableOdd st counterexB1.source = PMF.pure (st c1N2) := by
    unfold rpOrHatNode
    change ((Cslib.Probability.PMF.pi fun _ : Fin 1 =>
      reducePMF (st c1N2)
        (ratUnitInterval (counterexB1.minChildProb c1TableOdd [c1N2]) (c1TableOdd c1N2))).map
      (counterexB1.unionOp [c1N2])) = PMF.pure (st c1N2)
    have hrat1 : ratUnitInterval (counterexB1.minChildProb c1TableOdd [c1N2])
        (c1TableOdd c1N2) = (1 : I) := by
      ext
      simp only [minChildProb, List.foldl_nil]
      rw [ratUnitInterval_coe (by norm_num [h2v]) (by norm_num [h2v]) le_rfl]
      norm_num [h2v]
    simp_rw [hrat1, reducePMF_one, pi_pure]
    have hmp : (PMF.pure (fun _ : Fin 1 => st c1N2)).map (counterexB1.unionOp [c1N2]) =
        PMF.pure (counterexB1.unionOp [c1N2] (fun _ => st c1N2)) := by simp [PMF.map]
    rw [hmp]
    congr 1; ext α; simp [unionOp]
  unfold rpStepEvenHat
  have hcoord : (fun q : Fin counterexB1.numNodes =>
      if counterexB1.layer q = 2 * 0 + 2 then counterexB1.rpOrHatNode c1TableOdd st q
      else PMF.pure (st q)) =
      fun q => PMF.pure (Function.update st counterexB1.source (st c1N2) q) := by
    funext q; fin_cases q
    · change (if counterexB1.layer c1N0 = 2 then _ else _) =
        PMF.pure (Function.update st counterexB1.source (st c1N2) c1N0)
      rw [h0, Function.update_of_ne (by decide)]; simp
    · change (if counterexB1.layer c1N1 = 2 then _ else _) =
        PMF.pure (Function.update st counterexB1.source (st c1N2) c1N1)
      rw [h1, Function.update_of_ne (by decide)]; simp
    · change (if counterexB1.layer c1N2 = 2 then _ else _) =
        PMF.pure (Function.update st counterexB1.source (st c1N2) c1N2)
      rw [h2, Function.update_of_ne (by decide)]; simp
    · change (if counterexB1.layer c1N3 = 2 then _ else _) =
        PMF.pure (Function.update st counterexB1.source (st c1N2) counterexB1.source)
      rw [h3, Function.update_self]; simp only [↓reduceIte]; exact hnode
  rw [hcoord, pi_pure]

private theorem counterexB1_rpOrHat_probs :
    ((counterexB1.rpOrHat c1TableOdd 0).toOuterMeasure
      {st | st counterexB1.source = {c1True, c1False}}).toReal = 1 / 4 ∧
    ((counterexB1.rpOrHat c1TableOdd 0).toOuterMeasure
      {st | st counterexB1.source = ∅}).toReal = 1 / 4 := by
  have hstep : counterexB1.rpOrHat c1TableOdd 0 =
      (counterexB1.rpStepOdd c1TableOdd 0 counterexB1.rpInit).map
        (fun st => Function.update st counterexB1.source (st c1N2)) := by
    unfold rpOrHat
    rw [counterexB1.rpLayer_odd, show counterexB1.rpLayer c1TableOdd 0 =
      PMF.pure counterexB1.rpInit from rfl, PMF.pure_bind]
    change (counterexB1.rpStepOdd c1TableOdd 0 counterexB1.rpInit).bind
        (fun st => counterexB1.rpStepEvenHat c1TableOdd 0 st) = _
    simp_rw [counterexB1_hat_deterministic]
    rfl
  obtain ⟨hpFull, hpEmpty⟩ := rpDecNode_counterexB1_probs
  constructor
  · rw [hstep, toOuterMeasure_map_apply_toReal]
    have hpre : (fun st : SampleState counterexB1 =>
        Function.update st counterexB1.source (st c1N2)) ⁻¹'
        {st | st counterexB1.source = {c1True, c1False}} =
        {st | st c1N2 = {c1True, c1False}} := by ext; simp
    rw [hpre, rpStepOdd]
    rw [prob_pi_coord (f := fun q => if counterexB1.layer q = 2 * 0 + 1 then
      counterexB1.rpDecNode c1TableOdd counterexB1.rpInit q else PMF.pure (counterexB1.rpInit q))
      c1N2 (fun S => S = {c1True, c1False})]
    simp only [counterexB1_layers.2.2.1, ↓reduceIte]
    rw [toOuterMeasure_pred_toReal,
      Finset.sum_eq_single ({c1True, c1False} : Finset (PartialAssign 1))]
    · simp [hpFull]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hstep, toOuterMeasure_map_apply_toReal]
    have hpre : (fun st : SampleState counterexB1 =>
        Function.update st counterexB1.source (st c1N2)) ⁻¹'
        {st | st counterexB1.source = ∅} = {st | st c1N2 = ∅} := by ext; simp
    rw [hpre, rpStepOdd]
    rw [prob_pi_coord (f := fun q => if counterexB1.layer q = 2 * 0 + 1 then
      counterexB1.rpDecNode c1TableOdd counterexB1.rpInit q else PMF.pure (counterexB1.rpInit q))
      c1N2 (fun S => S = ∅)]
    simp only [counterexB1_layers.2.2.1, ↓reduceIte]
    rw [toOuterMeasure_pred_toReal, Finset.sum_eq_single (∅ : Finset (PartialAssign 1))]
    · simp [hpEmpty]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem c1TableQuarter_ratUnitInterval :
    (ratUnitInterval (c1TableQuarter counterexB1.source)
      (counterexB1.minChildProb c1TableQuarter [c1N2]) : ℝ) = 1 / 2 := by
  have h2q : c1TableQuarter c1N2 = 1 / 2 := by
    rw [c1TableQuarter, Function.update_of_ne (by decide)]; exact c1TableOdd_vals.2
  have h3q : c1TableQuarter counterexB1.source = 1 / 4 := by simp [c1TableQuarter]
  simp only [minChildProb, List.foldl_nil, h2q, h3q]
  rw [ratUnitInterval_coe (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Under `counterexB1.rpLayer c1TableQuarter 2`, the full model set `{c1True, c1False}` appears at
the source with probability `1/16`. -/
theorem counterexB1_rpLayer_quarter_full :
    ((counterexB1.rpLayer c1TableQuarter 2).toOuterMeasure
      {st | st counterexB1.source = {c1True, c1False}}).toReal = 1 / 16 := by
  have h1 := counterexB1.rpOrHat_congr 0 (h₁ := c1TableQuarter) (h₂ := c1TableOdd) fun q hl => by
    have hne : q ≠ counterexB1.source := by
      intro h; subst h; rw [counterexB1.layer_source] at hl; omega
    simp [c1TableQuarter, Function.update, hne]
  rw [counterexB1.rpLayer_even c1TableQuarter 0, h1, toOuterMeasure_bind_toReal]
  have hrat := c1TableQuarter_ratUnitInterval
  have hterm : ∀ st ∈ (counterexB1.rpOrHat c1TableOdd 0).support,
      ((counterexB1.rpStepEvenFinal c1TableQuarter 0 st).toOuterMeasure
        {st' | st' counterexB1.source = {c1True, c1False}}).toReal =
      if st counterexB1.source = {c1True, c1False} then 1 / 4 else 0 := by
    intro st hst
    rw [rpStepEvenFinal, prob_pi_coord (f := fun q => if counterexB1.layer q = 2 * 0 + 2 then
      counterexB1.rpOrFinalNode c1TableQuarter st q else PMF.pure (st q))
      counterexB1.source (fun S => S = {c1True, c1False})]
    simp only [counterexB1.layer_source, ↓reduceIte]
    unfold rpOrFinalNode
    change ((reducePMF (st counterexB1.source)
      (ratUnitInterval (c1TableQuarter counterexB1.source)
        (counterexB1.minChildProb c1TableQuarter [c1N2]))).toOuterMeasure
      {S | S = {c1True, c1False}}).toReal = _
    have hsub := (counterexB1.rpOrHat_support_subset c1TableOdd 0 hst counterexB1.source).trans_eq
      counterexB1_mods_source
    by_cases hfull : st counterexB1.source = {c1True, c1False}
    · simp only [hfull, ↓reduceIte]
      rw [toOuterMeasure_congr_support _ (F := {S | c1True ∈ S ∧ c1False ∈ S}) fun S hS => by
        have hSsub := mem_support_reducePMF_subset hS
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro rfl; simp
        · intro ⟨hT, hF⟩
          refine Finset.Subset.antisymm hSsub ?_
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption]
      rw [prob_mem_both_reducePMF _ _ c1True_ne_c1False]
      simp [hrat]; norm_num
    · simp only [hfull, ↓reduceIte]
      rw [toOuterMeasure_congr_support _ (F := ∅) fun S hS => by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hfull (Finset.Subset.antisymm hsub (hEq ▸ mem_support_reducePMF_subset hS))]
      exact toOuterMeasure_empty_toReal _
  have hsum : ∑ st, ((counterexB1.rpOrHat c1TableOdd 0) st).toReal *
        ((counterexB1.rpStepEvenFinal c1TableQuarter 0 st).toOuterMeasure
          {st' | st' counterexB1.source = {c1True, c1False}}).toReal =
      ((counterexB1.rpOrHat c1TableOdd 0).toOuterMeasure
        {st | st counterexB1.source = {c1True, c1False}}).toReal * (1 / 4 : ℝ) := by
    rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases hst : st ∈ (counterexB1.rpOrHat c1TableOdd 0).support
    · rw [hterm st hst]; split_ifs <;> ring
    · have hz : counterexB1.rpOrHat c1TableOdd 0 st = 0 := by
        simpa [PMF.mem_support_iff] using hst
      simp [hz]
  rw [hsum, counterexB1_rpOrHat_probs.1]; norm_num

private theorem unpartRun_counterexB1_eq (n_t n_s : ℕ) :
    counterexB1.unpartRun n_t n_s 1 =
      (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
        counterexB1.rpOrHat c1TableOdd 0).bind fun hats =>
        let h_even := counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats
        (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB1.rpStepEvenFinal h_even 0 (hats r)).map (h_even, ·) := by
  simp only [unpartRun, PMF.pure_bind, c1TableOdd]
  have hbind :
      (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
        counterexB1.rpStepOdd c1TableOdd 0 counterexB1.rpInit).bind
        (fun sts_odd => Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB1.rpStepEvenHat c1TableOdd 0 (sts_odd r)) =
      Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
        counterexB1.rpOrHat c1TableOdd 0 := by
    rw [← Cslib.Probability.PMF.pi_bind
      (fun _ : Fin n_t × Fin n_s => counterexB1.rpStepOdd c1TableOdd 0 counterexB1.rpInit)
      (fun _ st => counterexB1.rpStepEvenHat c1TableOdd 0 st)]
    congr 1; funext _
    unfold rpOrHat
    rw [counterexB1.rpLayer_odd, show counterexB1.rpLayer c1TableOdd 0 =
      PMF.pure counterexB1.rpInit from rfl, PMF.pure_bind]
  change ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
      counterexB1.rpStepOdd c1TableOdd 0 counterexB1.rpInit).bind fun sts_odd =>
      (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        counterexB1.rpStepEvenHat c1TableOdd 0 (sts_odd r)).bind fun hats => _) = _
  rw [← PMF.bind_bind, hbind]
  rfl

private theorem estOrProb_counterexB1_all_full {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s)
    (hats : Fin n_t × Fin n_s → SampleState counterexB1)
    (hfull : ∀ r, hats r counterexB1.source = {c1True, c1False}) :
    counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats counterexB1.source = 1 / 4 := by
  simp only [updateEvenTable, counterexB1.layer_source, ↓reduceIte]
  change estOrProb n_t n_s (counterexB1.minChildProb c1TableOdd [c1N2])
    (fun r => hats r counterexB1.source) = 1 / 4
  have hρ : counterexB1.minChildProb c1TableOdd [c1N2] = 1 / 2 := by
    simp [minChildProb, c1TableOdd_vals.2]
  have hM : (fun j : Fin n_t => batchMean n_s (1 / 2)
      (fun s => hats (j, s) counterexB1.source)) = fun _ => (4 : ℚ) := by
    funext j
    unfold batchMean
    have hcard : ∀ s : Fin n_s, ((hats (j, s) counterexB1.source).card : ℚ) = 2 := by
      intro s; rw [hfull (j, s), Finset.card_pair c1True_ne_c1False]; norm_num
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hns0 : (n_s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hns.ne'
    field_simp [hns0]; norm_num
  have : Nonempty (Fin n_t) := ⟨⟨0, hnt⟩⟩
  rw [hρ]; unfold estOrProb; dsimp only
  rw [hM, medianRat_const]; norm_num

private theorem estOrProb_counterexB1_all_empty {n_t n_s : ℕ} (hnt : 0 < n_t)
    (hats : Fin n_t × Fin n_s → SampleState counterexB1)
    (hempty : ∀ r, hats r counterexB1.source = ∅) :
    counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats counterexB1.source = 1 / 2 := by
  simp only [updateEvenTable, counterexB1.layer_source, ↓reduceIte]
  change estOrProb n_t n_s (counterexB1.minChildProb c1TableOdd [c1N2])
    (fun r => hats r counterexB1.source) = 1 / 2
  have hρ : counterexB1.minChildProb c1TableOdd [c1N2] = 1 / 2 := by
    simp [minChildProb, c1TableOdd_vals.2]
  have hM : (fun j : Fin n_t => batchMean n_s (1 / 2)
      (fun s => hats (j, s) counterexB1.source)) = fun _ => (0 : ℚ) := by
    funext j; simp [batchMean, hempty]
  have : Nonempty (Fin n_t) := ⟨⟨0, hnt⟩⟩
  rw [hρ]; unfold estOrProb; dsimp only
  rw [hM, medianRat_const]; simp

/-- Exact probability of `(h(source) = 1/4 ∧ ∀ r, S^r(source) = mod(source))` under
`unpartRun counterexB1 n_t n_s 1`. -/
theorem unpartRun_counterexB1_all_full {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s) :
    ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4 ∧
        ∀ r, p.2 r counterexB1.source = counterexB1.mods counterexB1.source}).toReal =
      (1 / 16 : ℝ) ^ (n_t * n_s) := by
  rw [counterexB1_mods_source, unpartRun_counterexB1_eq]
  set P := Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => counterexB1.rpOrHat c1TableOdd 0
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
    ENNReal.toReal_sum fun hats _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (toOuterMeasure_apply_ne_top _ _)]
  have hterm : ∀ hats ∈ P.support,
      (((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB1.rpStepEvenFinal
            (counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats) 0 (hats r)).map
          (counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats, ·)).toOuterMeasure
        {p | p.1 counterexB1.source = 1 / 4 ∧
          ∀ r, p.2 r counterexB1.source = {c1True, c1False}}).toReal =
      if ∀ r, hats r counterexB1.source = {c1True, c1False} then
        (1 / 4 : ℝ) ^ (n_t * n_s)
      else 0 := by
    intro hats hhats
    rw [toOuterMeasure_map_apply_toReal]
    set h_even := counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats
    by_cases hfull : ∀ r, hats r counterexB1.source = {c1True, c1False}
    · rw [ite_eq_left_iff.mpr fun h => absurd hfull h]
      have hq : h_even counterexB1.source = 1 / 4 :=
        estOrProb_counterexB1_all_full hnt hns hats hfull
      have hpre : (fun sts : Fin n_t × Fin n_s → SampleState counterexB1 => (h_even, sts)) ⁻¹'
          {p | p.1 counterexB1.source = 1 / 4 ∧
            ∀ r, p.2 r counterexB1.source = {c1True, c1False}} =
          {sts | ∀ r, sts r counterexB1.source = {c1True, c1False}} := by
        ext sts; simp [hq]
      rw [hpre]
      have hcongr : ∀ r : Fin n_t × Fin n_s,
          counterexB1.rpStepEvenFinal h_even 0 (hats r) =
          counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r) := fun r =>
        counterexB1.rpStepEvenFinal_congr 0 (fun q _ => by
          by_cases hqs : q = counterexB1.source
          · subst hqs; simp [hq, c1TableQuarter]
          · have hle : counterexB1.layer q ≤ 1 := by
              fin_cases q
              · change counterexB1.layer c1N0 ≤ 1; rw [counterexB1_layers.1]; omega
              · change counterexB1.layer c1N1 ≤ 1; rw [counterexB1_layers.2.1]; omega
              · change counterexB1.layer c1N2 ≤ 1; rw [counterexB1_layers.2.2.1]
              · exact absurd rfl hqs
            simp [h_even, counterexB1.updateEvenTable_eq_of_layer_le n_t n_s 0 c1TableOdd hats hle,
              c1TableQuarter, Function.update, hqs]) (hats r)
      simp_rw [hcongr]
      have hrat := c1TableQuarter_ratUnitInterval
      have heach : ∀ r : Fin n_t × Fin n_s,
          ((counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r)).toOuterMeasure
            {st | st counterexB1.source = {c1True, c1False}}).toReal = 1 / 4 := by
        intro r
        rw [rpStepEvenFinal, prob_pi_coord (f := fun q => if counterexB1.layer q = 2 * 0 + 2 then
          counterexB1.rpOrFinalNode c1TableQuarter (hats r) q else PMF.pure (hats r q))
          counterexB1.source (fun S => S = {c1True, c1False})]
        simp only [counterexB1.layer_source, ↓reduceIte]
        unfold rpOrFinalNode
        change ((reducePMF (hats r counterexB1.source)
          (ratUnitInterval (c1TableQuarter counterexB1.source)
            (counterexB1.minChildProb c1TableQuarter [c1N2]))).toOuterMeasure
          {S | S = {c1True, c1False}}).toReal = 1 / 4
        rw [hfull r, toOuterMeasure_congr_support _ (F := {S | c1True ∈ S ∧ c1False ∈ S})
          fun S hS => by
            have hSsub := mem_support_reducePMF_subset hS
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro rfl; simp
            · intro ⟨hT, hF⟩
              refine Finset.Subset.antisymm hSsub ?_
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption]
        rw [prob_mem_both_reducePMF _ _ c1True_ne_c1False]
        simp [hrat]; norm_num
      have hprod : ((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r)).toOuterMeasure
            {sts | ∀ r, sts r counterexB1.source = {c1True, c1False}}).toReal =
          ∏ r : Fin n_t × Fin n_s,
            ((counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r)).toOuterMeasure
              {st | st counterexB1.source = {c1True, c1False}}).toReal := by
        classical
        rw [toOuterMeasure_pred_toReal]
        have h1 : ∀ f : Fin n_t × Fin n_s → SampleState counterexB1,
            (Cslib.Probability.PMF.pi (fun r => counterexB1.rpStepEvenFinal c1TableQuarter 0
              (hats r)) f).toReal *
                (if ∀ r, f r counterexB1.source = {c1True, c1False} then (1 : ℝ) else 0) =
              ∏ r, ((counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r) (f r)).toReal *
                if f r counterexB1.source = {c1True, c1False} then (1 : ℝ) else 0) := by
          intro f
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
          congr 1
          by_cases hf : ∀ r, f r counterexB1.source = {c1True, c1False}
          · simp [hf]
          · simp only [hf, ↓reduceIte]
            push Not at hf; obtain ⟨r, hr⟩ := hf
            exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun (r : Fin n_t × Fin n_s) (st : SampleState counterexB1) =>
          (counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r) st).toReal *
            if st counterexB1.source = {c1True, c1False} then (1 : ℝ) else 0)]
        refine Finset.prod_congr rfl fun r _ => (toOuterMeasure_pred_toReal _ _).symm
      rw [hprod]
      simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hfull]
      push Not at hfull
      obtain ⟨r0, hr0⟩ := hfull
      have hhats_r0 := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hhats r0
      have hsub_r0 :=
        (counterexB1.rpOrHat_support_subset c1TableOdd 0 hhats_r0 counterexB1.source).trans_eq
          counterexB1_mods_source
      rw [toOuterMeasure_congr_support _ (F := ∅) fun sts hsts => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨_, hall⟩
        have hsts_r0 := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsts r0
        have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsts_r0 counterexB1.source
        simp only [counterexB1.layer_source, ↓reduceIte, rpOrFinalNode] at hq
        have hsub2 : sts r0 counterexB1.source ⊆ hats r0 counterexB1.source :=
          mem_support_reducePMF_subset hq
        exact hr0 (Finset.Subset.antisymm hsub_r0 ((hall r0) ▸ hsub2))]
      exact toOuterMeasure_empty_toReal _
  have hsum : ∑ hats, (P hats * ((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        counterexB1.rpStepEvenFinal
          (counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats) 0 (hats r)).map
        (counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats, ·)).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4 ∧
        ∀ r, p.2 r counterexB1.source = {c1True, c1False}}).toReal =
      (P.toOuterMeasure {hats | ∀ r, hats r counterexB1.source = {c1True, c1False}}).toReal *
        (1 / 4 : ℝ) ^ (n_t * n_s) := by
    rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun hats _ => ?_
    rw [ENNReal.toReal_mul]
    by_cases hh : hats ∈ P.support
    · rw [hterm hats hh]; split_ifs <;> ring
    · have hz : P hats = 0 := by simpa [PMF.mem_support_iff] using hh
      simp [hz]
  rw [hsum]
  dsimp only [P]
  rw [prob_pi_forall (counterexB1.rpOrHat c1TableOdd 0)
      (fun st => st counterexB1.source = {c1True, c1False}),
    counterexB1_rpOrHat_probs.1]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

/-- `Pr[p(source) = 1/4] < 1` under `unpartRun counterexB1 n_t n_s 1` for all `n_t ≥ 1`. -/
theorem unpartRun_counterexB1_prob_quarter_lt_one {n_t n_s : ℕ} (hnt : 0 < n_t) :
    ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4}).toReal < 1 := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => counterexB1.rpOrHat c1TableOdd 0
  have hmap : (counterexB1.unpartRun n_t n_s 1).map Prod.fst =
      P.map (fun hats => counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats) := by
    rw [unpartRun_counterexB1_eq, PMF.map_bind, PMF.map]
    congr 1; funext hats
    rw [PMF.map_comp]
    simp only [Function.comp_def, PMF.map, PMF.bind_const]
  have h1 : ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4}).toReal =
      (P.toOuterMeasure {hats |
        counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats
          counterexB1.source = 1 / 4}).toReal := by
    have hpre : {p : (Fin counterexB1.numNodes → ℚ) ×
        (Fin n_t × Fin n_s → SampleState counterexB1) | p.1 counterexB1.source = 1 / 4} =
        Prod.fst ⁻¹' {h | h counterexB1.source = 1 / 4} := rfl
    rw [hpre, ← toOuterMeasure_map_apply_toReal, hmap, toOuterMeasure_map_apply_toReal]
    rfl
  rw [h1]
  have hsub : {hats : Fin n_t × Fin n_s → SampleState counterexB1 |
      counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats counterexB1.source = 1 / 4} ⊆
      ({hats | ∀ r, hats r counterexB1.source = ∅})ᶜ := by
    intro hats hq hempty
    rw [Set.mem_ofPred_eq] at hq
    have hhalf := estOrProb_counterexB1_all_empty hnt hats hempty
    rw [hhalf] at hq; norm_num at hq
  have hle : (P.toOuterMeasure {hats |
      counterexB1.updateEvenTable n_t n_s 0 c1TableOdd hats counterexB1.source = 1 / 4}).toReal ≤
      (P.toOuterMeasure ({hats | ∀ r, hats r counterexB1.source = ∅})ᶜ).toReal :=
    toOuterMeasure_mono_support_any P fun hats _ hmem => hsub hmem
  have hcompl : (P.toOuterMeasure ({hats | ∀ r, hats r counterexB1.source = ∅})ᶜ).toReal =
      1 - (P.toOuterMeasure {hats | ∀ r, hats r counterexB1.source = ∅}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P
      {hats | ∀ r, hats r counterexB1.source = ∅}
    linarith
  have hempty_pos : 0 < (P.toOuterMeasure {hats | ∀ r, hats r counterexB1.source = ∅}).toReal := by
    dsimp only [P]
    rw [prob_pi_forall (counterexB1.rpOrHat c1TableOdd 0)
        (fun st => st counterexB1.source = ∅),
      counterexB1_rpOrHat_probs.2]
    positivity
  linarith

/-- **Refutation of Lemma 4 Eq. 1 (`main.tex:480-482`) + Fact 1 (`main.tex:491-493`)**:
for every `n_t ≥ 1` and `n_s ≥ 1`, on `counterexB1` with `q = source`, `t = 1/4`, and
`A^r = mod(q)` for all `r`, the joint probability under `unpartRun` equals `(1/16)^(n_t * n_s)`,
strictly exceeding the factorized probability `Pr[p(q) = 1/4] * Pr[∀ r, 𝔖^r_{h,1/4}(q) = mod(q)]`
claimed by Lemma 4 Eq. 1 together with Fact 1. -/
theorem not_lemma4_and_fact1_eq1 {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s) :
    ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4 ∧
        ∀ r, p.2 r counterexB1.source = counterexB1.mods counterexB1.source}).toReal ≠
    ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4}).toReal *
    ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
      counterexB1.rpLayer c1TableQuarter 2).toOuterMeasure
      {sts | ∀ r, sts r counterexB1.source = counterexB1.mods counterexB1.source}).toReal := by
  rw [unpartRun_counterexB1_all_full hnt hns, counterexB1_mods_source,
    prob_pi_forall (counterexB1.rpLayer c1TableQuarter 2)
      (fun st => st counterexB1.source = {c1True, c1False}),
    counterexB1_rpLayer_quarter_full, Fintype.card_prod, Fintype.card_fin]
  have hlt := unpartRun_counterexB1_prob_quarter_lt_one (n_s := n_s) hnt
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (n_t * n_s) := by positivity
  intro hEq
  have h1 : (1 : ℝ) * (1 / 16 : ℝ) ^ (n_t * n_s) =
      ((counterexB1.unpartRun n_t n_s 1).toOuterMeasure
        {p | p.1 counterexB1.source = 1 / 4}).toReal * (1 / 16 : ℝ) ^ (n_t * n_s) := by
    simpa [one_mul] using hEq
  have h2 := mul_right_cancel₀ hpos.ne' h1
  linarith

/-- **Refutation of the Lemma 9 expectation-factorization step (`main.tex:801-803`)**:
for `n_t = n_s = 1` on `counterexB1`, `E[|S¹(q)| · 1(p(q) = 1/4)] = 1/4`, whereas the factorized
quantity `E[|𝔖_{h,1/4}(q)|] · Pr[p(q) = 1/4]` equals `(1/2) * (1/4) = 1/8`. -/
theorem not_lemma9_expectation_step :
    let r0 : Fin 1 × Fin 1 := (⟨0, by decide⟩, ⟨0, by decide⟩)
    let μ : PMF (Bool × Finset (PartialAssign 1)) :=
      (counterexB1.unpartRun 1 1 1).map fun p =>
        (decide (p.1 counterexB1.source = 1 / 4), p.2 r0 counterexB1.source)
    pmfExpect μ (fun x => if x.1 then (x.2.card : ℝ) else 0) ≠
      pmfExpect (counterexB1.rpLayer c1TableQuarter 2)
        (fun st => ((st counterexB1.source).card : ℝ)) *
      ((counterexB1.unpartRun 1 1 1).toOuterMeasure
        {p | p.1 counterexB1.source = 1 / 4}).toReal := by
  intro r0 μ
  set P := Cslib.Probability.PMF.pi fun _ : Fin 1 × Fin 1 => counterexB1.rpOrHat c1TableOdd 0
  have hiff_quarter : ∀ hats ∈ P.support,
      counterexB1.updateEvenTable 1 1 0 c1TableOdd hats counterexB1.source = 1 / 4 ↔
        hats r0 counterexB1.source = {c1True, c1False} := by
    intro hats hhats
    constructor
    · intro hq
      have hr0 := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hhats r0
      have hsub :=
        (counterexB1.rpOrHat_support_subset c1TableOdd 0 hr0 counterexB1.source).trans_eq
          counterexB1_mods_source
      have hcard_le : (hats r0 counterexB1.source).card ≤ 2 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_pair c1True_ne_c1False)
      have hρ : counterexB1.minChildProb c1TableOdd [c1N2] = 1 / 2 := by
        simp [minChildProb, c1TableOdd_vals.2]
      simp only [updateEvenTable, counterexB1.layer_source, ↓reduceIte] at hq
      change estOrProb 1 1 (counterexB1.minChildProb c1TableOdd [c1N2])
        (fun r => hats r counterexB1.source) = 1 / 4 at hq
      rw [hρ] at hq
      have hM : (fun j : Fin 1 => batchMean 1 (1 / 2)
          (fun s => hats (j, s) counterexB1.source)) =
          fun _ => ((hats r0 counterexB1.source).card : ℚ) * 2 := by
        funext j; have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega); subst hj
        simp [batchMean, r0]
      have hmed : medianRat (fun j : Fin 1 => batchMean 1 (1 / 2)
          (fun s => hats (j, s) counterexB1.source)) =
          ((hats r0 counterexB1.source).card : ℚ) * 2 := by rw [hM, medianRat_const]
      unfold estOrProb at hq; dsimp only at hq; rw [hmed] at hq
      by_cases hc2 : (hats r0 counterexB1.source).card = 2
      · exact Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair c1True_ne_c1False])
      · have hlt : (hats r0 counterexB1.source).card = 0 ∨
            (hats r0 counterexB1.source).card = 1 := by omega
        rcases hlt with h0 | h1
        · rw [h0] at hq; norm_num at hq
        · rw [h1] at hq; norm_num at hq
    · intro hfull
      refine estOrProb_counterexB1_all_full (by decide) (by decide) hats fun r => ?_
      have hr : r = r0 := by rcases r with ⟨a, b⟩; ext <;> simp [r0]
      rw [hr, hfull]
  have hprob_q : ((counterexB1.unpartRun 1 1 1).toOuterMeasure
      {p | p.1 counterexB1.source = 1 / 4}).toReal = 1 / 4 := by
    have hmap : (counterexB1.unpartRun 1 1 1).map Prod.fst =
        P.map (fun hats => counterexB1.updateEvenTable 1 1 0 c1TableOdd hats) := by
      rw [unpartRun_counterexB1_eq, PMF.map_bind, PMF.map]
      congr 1; funext hats
      rw [PMF.map_comp]
      simp only [Function.comp_def, PMF.map, PMF.bind_const]
    have hpre : {p : (Fin counterexB1.numNodes → ℚ) ×
        (Fin 1 × Fin 1 → SampleState counterexB1) | p.1 counterexB1.source = 1 / 4} =
        Prod.fst ⁻¹' {h | h counterexB1.source = 1 / 4} := rfl
    rw [hpre, ← toOuterMeasure_map_apply_toReal, hmap, toOuterMeasure_map_apply_toReal]
    rw [toOuterMeasure_congr_support P
      (F := {hats | hats r0 counterexB1.source = {c1True, c1False}})
      fun hats hhats => hiff_quarter hats hhats]
    dsimp only [P]
    rw [prob_pi_coord (f := fun _ : Fin 1 × Fin 1 => counterexB1.rpOrHat c1TableOdd 0) r0
        (fun st => st counterexB1.source = {c1True, c1False}),
      counterexB1_rpOrHat_probs.1]
  have hRHS : pmfExpect (counterexB1.rpLayer c1TableQuarter 2)
      (fun st => ((st counterexB1.source).card : ℝ)) *
      ((counterexB1.unpartRun 1 1 1).toOuterMeasure
        {p | p.1 counterexB1.source = 1 / 4}).toReal = 1 / 8 := by
    rw [counterexB1.expect_card_rpLayer c1TableQuarter_valid counterexB1.layer_source,
      counterexB1_mods_source, Finset.card_pair c1True_ne_c1False, hprob_q]
    have h3q : (c1TableQuarter counterexB1.source : ℝ) = 1 / 4 := by simp [c1TableQuarter]
    rw [h3q]; norm_num
  have hLHS : pmfExpect μ (fun x => if x.1 then (x.2.card : ℝ) else 0) = 1 / 4 := by
    have hμ_eq : μ = P.bind fun hats =>
        let h_even := counterexB1.updateEvenTable 1 1 0 c1TableOdd hats
        (counterexB1.rpStepEvenFinal h_even 0 (hats r0)).map fun st =>
          (decide (h_even counterexB1.source = 1 / 4), st counterexB1.source) := by
      simp only [μ, unpartRun_counterexB1_eq, PMF.map_bind]
      congr 1; funext hats
      set h_even := counterexB1.updateEvenTable 1 1 0 c1TableOdd hats
      rw [PMF.map_comp]
      have hcomp_eq : ((fun p : (Fin counterexB1.numNodes → ℚ) ×
          (Fin 1 × Fin 1 → SampleState counterexB1) =>
            (decide (p.1 counterexB1.source = 1 / 4), p.2 r0 counterexB1.source)) ∘ (h_even, ·)) =
          fun sts : Fin 1 × Fin 1 → SampleState counterexB1 =>
            (decide (h_even counterexB1.source = 1 / 4), sts r0 counterexB1.source) := rfl
      have hfactor : ((Cslib.Probability.PMF.pi fun r : Fin 1 × Fin 1 =>
          counterexB1.rpStepEvenFinal h_even 0 (hats r)).map fun sts =>
            (decide (h_even counterexB1.source = 1 / 4), sts r0 counterexB1.source)) =
          (((Cslib.Probability.PMF.pi fun r : Fin 1 × Fin 1 =>
            counterexB1.rpStepEvenFinal h_even 0 (hats r)).map fun sts => sts r0).map fun st =>
              (decide (h_even counterexB1.source = 1 / 4), st counterexB1.source)) := by
        rw [PMF.map_comp]; rfl
      rw [hcomp_eq, hfactor, Cslib.Probability.PMF.pi_map_eval]
    rw [hμ_eq, pmfExpect_bind]
    have hinner : ∀ hats ∈ P.support,
        pmfExpect
          ((counterexB1.rpStepEvenFinal
            (counterexB1.updateEvenTable 1 1 0 c1TableOdd hats) 0 (hats r0)).map fun st =>
              (decide (counterexB1.updateEvenTable 1 1 0 c1TableOdd hats
                counterexB1.source = 1 / 4),
                st counterexB1.source))
          (fun x => if x.1 then (x.2.card : ℝ) else 0) =
        if hats r0 counterexB1.source = {c1True, c1False} then (1 : ℝ) else 0 := by
      intro hats hhats
      rw [pmfExpect_map]
      set h_even := counterexB1.updateEvenTable 1 1 0 c1TableOdd hats
      by_cases hfull : hats r0 counterexB1.source = {c1True, c1False}
      · have hq : h_even counterexB1.source = 1 / 4 := (hiff_quarter hats hhats).mpr hfull
        simp only [hfull, hq, decide_true, ↓reduceIte]
        have hcongr : counterexB1.rpStepEvenFinal h_even 0 (hats r0) =
            counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r0) :=
          counterexB1.rpStepEvenFinal_congr 0 (fun q _ => by
            by_cases hqs : q = counterexB1.source
            · subst hqs; simp [hq, c1TableQuarter]
            · have hle : counterexB1.layer q ≤ 1 := by
                fin_cases q
                · change counterexB1.layer c1N0 ≤ 1; rw [counterexB1_layers.1]; omega
                · change counterexB1.layer c1N1 ≤ 1; rw [counterexB1_layers.2.1]; omega
                · change counterexB1.layer c1N2 ≤ 1; rw [counterexB1_layers.2.2.1]
                · exact absurd rfl hqs
              simp [h_even,
                counterexB1.updateEvenTable_eq_of_layer_le 1 1 0 c1TableOdd hats hle,
                c1TableQuarter, Function.update, hqs]) (hats r0)
        rw [hcongr]
        have hstep_coord : (counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r0)).map
            (fun st => st counterexB1.source) =
            reducePMF ({c1True, c1False} : Finset (PartialAssign 1))
              (ratUnitInterval (c1TableQuarter counterexB1.source)
                (counterexB1.minChildProb c1TableQuarter [c1N2])) := by
          rw [rpStepEvenFinal, Cslib.Probability.PMF.pi_map_eval]
          simp only [counterexB1.layer_source, ↓reduceIte]
          unfold rpOrFinalNode; rw [hfull]; rfl
        have hrat := c1TableQuarter_ratUnitInterval
        rw [← pmfExpect_map (counterexB1.rpStepEvenFinal c1TableQuarter 0 (hats r0))
          (fun st => st counterexB1.source) (fun S => (S.card : ℝ)), hstep_coord]
        set R := reducePMF ({c1True, c1False} : Finset (PartialAssign 1))
          (ratUnitInterval (c1TableQuarter counterexB1.source)
            (counterexB1.minChildProb c1TableQuarter [c1N2]))
        rw [pmfExpect_card_eq_sum_prob R (fun S => S) ({c1True, c1False} : Finset (PartialAssign 1))
          (fun S hS => mem_support_reducePMF_subset hS), Finset.sum_pair c1True_ne_c1False,
          prob_mem_reducePMF, prob_mem_reducePMF]
        simp [hrat]; norm_num
      · have hnq : h_even counterexB1.source ≠ 1 / 4 := fun hq =>
          hfull ((hiff_quarter hats hhats).mp hq)
        simp only [hfull, hnq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hz : pmfExpect (counterexB1.rpStepEvenFinal h_even 0 (hats r0)) (fun _ => (0 : ℝ)) =
            0 := by
          simpa only [zero_mul] using pmfExpect_const_mul
            (counterexB1.rpStepEvenFinal h_even 0 (hats r0)) 0 (fun _ => (1 : ℝ))
        exact hz
    have hsum : pmfExpect P (fun hats =>
          pmfExpect
            ((counterexB1.rpStepEvenFinal
              (counterexB1.updateEvenTable 1 1 0 c1TableOdd hats) 0 (hats r0)).map fun st =>
                (decide (counterexB1.updateEvenTable 1 1 0 c1TableOdd hats counterexB1.source =
                  1 / 4), st counterexB1.source))
            (fun x => if x.1 then (x.2.card : ℝ) else 0)) =
        (P.toOuterMeasure {hats | hats r0 counterexB1.source = {c1True, c1False}}).toReal := by
      rw [pmfExpect_congr_support P hinner, pmfExpect_indicator]
    rw [hsum]
    dsimp only [P]
    rw [prob_pi_coord (f := fun _ : Fin 1 × Fin 1 => counterexB1.rpOrHat c1TableOdd 0) r0
        (fun st => st counterexB1.source = {c1True, c1False}),
      counterexB1_rpOrHat_probs.1]
  rw [hLHS, hRHS]; norm_num

/-! ### Algebraic refutations of the Lemma 8 Chebyshev & layer-count slips (`main.tex:721-748`) -/

/-- **Refutation of `main.tex:744-748`**: for every `n ≥ 1` and every `ε > 0`, setting
`κ = ε / (1 + ε)` and `n_s = 4 * n / κ ^ 2` gives a Chebyshev upper bound strictly greater than
`1 / 4` (because `(1 + κ)^2 / (1 - κ) > 1` on `(0, 1)` and `(n + 1)/(4n) > 1/4`). -/
theorem not_chebyshev_bound_paper_ns {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let κ : ℝ := ε / (1 + ε)
    let n_s : ℝ := 4 * (n : ℝ) / κ ^ 2
    (1 / 4 : ℝ) < ((1 + κ) ^ 2 / (κ ^ 2 * n_s)) * (1 / (1 - κ) + (n : ℝ) / (1 - κ)) := by
  intro κ n_s
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt1 : κ < 1 := by
    dsimp only [κ]; rw [div_lt_one (by linarith)]; linarith
  have h1mκ : 0 < 1 - κ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heval : ((1 + κ) ^ 2 / (κ ^ 2 * n_s)) * (1 / (1 - κ) + (n : ℝ) / (1 - κ)) =
      ((1 + κ) ^ 2 / (1 - κ)) * (((n : ℝ) + 1) / (4 * (n : ℝ))) := by
    dsimp only [n_s]
    field_simp [hκ_pos.ne', h1mκ.ne', hn_pos.ne']; ring
  rw [heval]
  have hfac1 : (1 : ℝ) < (1 + κ) ^ 2 / (1 - κ) := by rw [lt_div_iff₀ h1mκ]; nlinarith
  have hfac2 : (1 / 4 : ℝ) < ((n : ℝ) + 1) / (4 * (n : ℝ)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  nlinarith

/-- **Refutation of `main.tex:744-748` with integer ceiling `n_s = ⌈4n / κ²⌉₊`**: at `ε = 1`
(`κ = 1/2`), `⌈4n / κ²⌉₊ = 16n` for every `n ≥ 1`, yet the Chebyshev expression at `main.tex:744`
strictly exceeds `1` (and hence `1 / 4`). -/
theorem not_chebyshev_bound_paper_ns_nat {n : ℕ} (hn : 1 ≤ n) :
    let κ : ℝ := (1 : ℝ) / (1 + 1)
    let n_s : ℕ := Nat.ceil (4 * (n : ℝ) / κ ^ 2)
    (1 : ℝ) < ((1 + κ) ^ 2 / (κ ^ 2 * (n_s : ℝ))) * (1 / (1 - κ) + (n : ℝ) / (1 - κ)) := by
  intro κ n_s
  have hκ : κ = 1 / 2 := by norm_num [κ]
  have hns : n_s = 16 * n := by
    dsimp only [n_s]; rw [hκ]
    have hEq : 4 * (n : ℝ) / ((1 / 2 : ℝ) ^ 2) = ((16 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hEq, Nat.ceil_natCast]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hκ, hns]; push_cast
  have hval : ((1 + (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) ^ 2 * (16 * (n : ℝ)))) *
      (1 / (1 - (1 / 2 : ℝ)) + (n : ℝ) / (1 - (1 / 2 : ℝ))) =
      9 * ((n : ℝ) + 1) / (8 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  rw [hval, one_lt_div (by positivity)]; linarith

/-- **Refutation of the layer-count bound at `main.tex:721-725`**: for any `n ≥ 1`, `μ > 0`, and
`κ ∈ (0, 1)`, summing over all `2n` layers `j ∈ [0, 2n - 1]` below `q_source` yields
`2n · μ² / (1 - κ)`, which strictly exceeds the claimed `n · μ² / (1 - κ)`. -/
theorem not_variance_sum_layer_bound {n : ℕ} (hn : 1 ≤ n) {μ κ : ℝ}
    (hμ : 0 < μ) (hκ : κ < 1) :
    (n : ℝ) * μ ^ 2 / (1 - κ) <
      ∑ _j ∈ Finset.range (2 * n), μ ^ 2 / (1 - κ) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1mκ : 0 < 1 - κ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : 0 < μ ^ 2 / (1 - κ) := by positivity
  push_cast
  have hrew : (n : ℝ) * μ ^ 2 / (1 - κ) = (n : ℝ) * (μ ^ 2 / (1 - κ)) := by ring
  rw [hrew]; nlinarith

end Papers.arxiv_2406_16515
