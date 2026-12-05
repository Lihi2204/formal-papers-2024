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

public import Papers.arxiv_2406_16515.Counterexamples
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample for Lemma 4 Eq. 2 + Fact 1

Constructs the concrete 2-variable `NormalNFBDD 2` witness `counterexB2` (extending `counterexB1`
by a deterministic layer-3/layer-4 wrapper `x₁ ∧ q₃`) and proves a `0`-sorry counterexample under
standard Lean axioms refuting the mutual consistency of **Lemma 4 Equation (2)**
(`main.tex:480-482`) and **Fact 1** (`main.tex:491-493`) for every `n_t ≥ 1` and `n_s ≥ 1`.

## Main definitions

* `Papers.arxiv_2406_16515.counterexB2`: 2-variable `NormalNFBDD 2` with `|mod(q_source)| = 2`.
* `Papers.arxiv_2406_16515.unpartRunEvenHat`: unpartitioned run paused at the hat-set stage of
  even layer `2k + 2` (before `updateEvenTable`).

## Main results

* `Papers.arxiv_2406_16515.not_lemma4_and_fact1_eq2`
-/

public section

namespace Papers.arxiv_2406_16515

open Finset NormalNFBDD
open scoped unitInterval ENNReal

/-- `reducePMF ∅ p = PMF.pure ∅` for every retention probability `p`. -/
private theorem reducePMF_empty {α : Type*} [Fintype α] (p : I) :
    reducePMF (∅ : Finset α) p = PMF.pure ∅ := by
  have hsupp : ∀ T ∈ (reducePMF (∅ : Finset α) p).support, T = ∅ := fun T hT =>
    Finset.subset_empty.mp (mem_support_reducePMF_subset hT)
  have h1 : reducePMF (∅ : Finset α) p ∅ = 1 := by
    have htot := (reducePMF (∅ : Finset α) p).tsum_coe
    rw [tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_eq_single (∅ : Finset α)]
      at htot
    · exact htot
    · intro T _ hTne
      by_contra hnz
      exact hTne (hsupp T ((PMF.mem_support_iff _ _).mpr hnz))
    · intro h; exact absurd (Finset.mem_univ _) h
  ext T
  by_cases hT : T = ∅
  · subst hT; simp [h1]
  · have hz : reducePMF (∅ : Finset α) p T = 0 := by
      by_contra hnz; exact hT (hsupp T ((PMF.mem_support_iff _ _).mpr hnz))
    simp [hz, PMF.pure_apply, hT]

/-- Unpartitioned algorithm paused at the hat-set stage `Ŝ^r(q)` of even layer `2k + 2`
(immediately after `rpStepOdd` and `rpStepEvenHat`, before `updateEvenTable` at layer `2k + 2`),
modeling the left-hand side of Lemma 4 Equation (2) (`main.tex:480-482`). -/
@[expose] noncomputable def unpartRunEvenHat {n : ℕ} (B : NormalNFBDD n) (n_t n_s k : ℕ) :
    PMF ((Fin B.numNodes → ℚ) × (Fin n_t × Fin n_s → SampleState B)) :=
  (B.unpartRun n_t n_s k).bind fun p =>
    let h_odd := B.updateOddTable k p.1
    (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
      B.rpStepOdd h_odd k (p.2 r)).bind fun sts_odd =>
      (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        B.rpStepEvenHat h_odd k (sts_odd r)).map fun hats =>
        (h_odd, hats)

/-! ### Counterexample 2: `counterexB2 : NormalNFBDD 2` -/

/-- Underlying 2-variable `NBDD` extending `counterexNBDD1`:
`0 = sink0`, `1 = sink1`, `2 = dec x₀ 1 1`, `3 = or [2]`, `4 = dec x₁ 3 0`, `5 = or [4]`. -/
@[expose]
def counterexNBDD2 : NBDD 2 where
  numNodes := 6
  kind
    | ⟨0, _⟩ => .sink0
    | ⟨1, _⟩ => .sink1
    | ⟨2, _⟩ => .decision ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    | ⟨3, _⟩ => .orNode [⟨2, by decide⟩]
    | ⟨4, _⟩ => .decision ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩
    | ⟨5, _⟩ => .orNode [⟨4, by decide⟩]
  zeroSink := ⟨0, by decide⟩
  oneSink := ⟨1, by decide⟩
  source := ⟨5, by decide⟩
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
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · decide
        · cases hc''
    · rcases List.mem_cons.mp hc with rfl | hc'
      · decide
      · cases hc'

/-- Concrete 2-variable `NormalNFBDD 2` with `|mod(source)| = 2`. -/
@[expose]
def counterexB2 : NormalNFBDD 2 where
  toNBDD := counterexNBDD2
  n_pos := by decide
  isFree := by
    have hvar0 : counterexNBDD2.var ⟨0, by decide⟩ = ∅ := counterexNBDD2.var_zeroSink
    have hvar1 : counterexNBDD2.var ⟨1, by decide⟩ = ∅ := counterexNBDD2.var_oneSink
    have hvar2 : counterexNBDD2.var ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
      have h := counterexNBDD2.var_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl
      rw [h, hvar1]; simp
    have hvar3 : counterexNBDD2.var ⟨3, by decide⟩ = {⟨0, by decide⟩} := by
      have h := counterexNBDD2.var_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl
      rw [h]; simp [hvar2]
    intro q x q1 q0 hk
    fin_cases q <;> cases hk
    · change ⟨0, by decide⟩ ∉ counterexNBDD2.var ⟨1, by decide⟩ ∧
        ⟨0, by decide⟩ ∉ counterexNBDD2.var ⟨1, by decide⟩
      simp [hvar1]
    · change ⟨1, by decide⟩ ∉ counterexNBDD2.var ⟨3, by decide⟩ ∧
        ⟨1, by decide⟩ ∉ counterexNBDD2.var ⟨0, by decide⟩
      rw [hvar3, hvar0]; simp
  isZeroReduced := by
    refine ⟨?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      · simp [counterexNBDD2]
      · simp [counterexNBDD2]
    · intro q cs hk
      fin_cases q <;> cases hk
      · simp only [counterexNBDD2, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        intro h; exact absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)
      · simp only [counterexNBDD2, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        intro h; exact absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)
  isAlternating := by
    refine ⟨rfl, ?_, ?_⟩
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · cases hc'
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      · decide
      · decide
  isOneComplete := by
    have hvar0 : counterexNBDD2.var ⟨0, by decide⟩ = ∅ := counterexNBDD2.var_zeroSink
    have hvar1 : counterexNBDD2.var ⟨1, by decide⟩ = ∅ := counterexNBDD2.var_oneSink
    have hvar2 : counterexNBDD2.var ⟨2, by decide⟩ = {⟨0, by decide⟩} := by
      have h := counterexNBDD2.var_decision (q := ⟨2, by decide⟩) (x := ⟨0, by decide⟩)
        (q1 := ⟨1, by decide⟩) (q0 := ⟨1, by decide⟩) rfl
      rw [h, hvar1]; simp
    have hvar3 : counterexNBDD2.var ⟨3, by decide⟩ = {⟨0, by decide⟩} := by
      have h := counterexNBDD2.var_orNode (q := ⟨3, by decide⟩) (cs := [⟨2, by decide⟩]) rfl
      rw [h]; simp [hvar2]
    have hvar4 : counterexNBDD2.var ⟨4, by decide⟩ = Finset.univ := by
      have h := counterexNBDD2.var_decision (q := ⟨4, by decide⟩) (x := ⟨1, by decide⟩)
        (q1 := ⟨3, by decide⟩) (q0 := ⟨0, by decide⟩) rfl
      rw [h, hvar3, hvar0]
      ext y; fin_cases y <;> simp
    have hvar5 : counterexNBDD2.var ⟨5, by decide⟩ = Finset.univ := by
      have h := counterexNBDD2.var_orNode (q := ⟨5, by decide⟩) (cs := [⟨4, by decide⟩]) rfl
      rw [h]; simp [hvar4]
    refine ⟨hvar5, ?_, ?_⟩
    · intro q x q1 q0 hk
      fin_cases q <;> cases hk
      · constructor <;> intro _ <;>
          (ext y; fin_cases y <;> simp [show counterexNBDD2.var (1 : Fin 6) = ∅ from hvar1, hvar2])
      · refine ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩
        ext y; fin_cases y <;>
          simp [show counterexNBDD2.var (3 : Fin 6) = {⟨0, by decide⟩} from hvar3, hvar4]
    · intro q cs hk c hc
      fin_cases q <;> cases hk
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hvar2.trans hvar3.symm
        · cases hc'
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hvar4.trans hvar5.symm
        · cases hc'

/-- Node `0` (`0`-sink) of `counterexB2`. -/
abbrev c2N0 : Fin counterexB2.numNodes := ⟨0, by decide⟩
/-- Node `1` (`1`-sink) of `counterexB2`. -/
abbrev c2N1 : Fin counterexB2.numNodes := ⟨1, by decide⟩
/-- Node `2` (`ite(x₀, 1, 1)`) of `counterexB2`. -/
abbrev c2N2 : Fin counterexB2.numNodes := ⟨2, by decide⟩
/-- Node `3` (`orNode [2]`) of `counterexB2`. -/
abbrev c2N3 : Fin counterexB2.numNodes := ⟨3, by decide⟩
/-- Node `4` (`ite(x₁, 3, 0)`) of `counterexB2`. -/
abbrev c2N4 : Fin counterexB2.numNodes := ⟨4, by decide⟩
/-- Node `5` (`source = orNode [4]`) of `counterexB2`. -/
abbrev c2N5 : Fin counterexB2.numNodes := ⟨5, by decide⟩

/-- Partial assignment `x₀ ↦ true` on `Fin 2`. -/
@[expose] def c2T : PartialAssign 2
  | ⟨0, _⟩ => some true
  | ⟨1, _⟩ => none

/-- Partial assignment `x₀ ↦ false` on `Fin 2`. -/
@[expose] def c2F : PartialAssign 2
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => none

/-- Full assignment `x₀ ↦ true, x₁ ↦ true` on `Fin 2`. -/
@[expose] def c2TT : PartialAssign 2
  | ⟨0, _⟩ => some true
  | ⟨1, _⟩ => some true

/-- Full assignment `x₀ ↦ false, x₁ ↦ true` on `Fin 2`. -/
@[expose] def c2FT : PartialAssign 2
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true

private theorem c2T_ne_c2F : c2T ≠ c2F := by
  intro h; have := congrFun h ⟨0, by decide⟩; simp [c2T, c2F] at this

private theorem c2TT_ne_c2FT : c2TT ≠ c2FT := by
  intro h; have := congrFun h ⟨0, by decide⟩; simp [c2TT, c2FT] at this

private theorem extend_c2T : extendAssign c2T ⟨1, by decide⟩ true = c2TT := by
  funext x; fin_cases x <;> rfl

private theorem extend_c2F : extendAssign c2F ⟨1, by decide⟩ true = c2FT := by
  funext x; fin_cases x <;> rfl

private theorem extend_empty2_T : extendAssign (emptyAssign 2) (0 : Fin 2) true = c2T := by
  funext x; fin_cases x <;> rfl

private theorem extend_empty2_F : extendAssign (emptyAssign 2) (0 : Fin 2) false = c2F := by
  funext x; fin_cases x <;> rfl

/-- Exact layer numbers of all six nodes of `counterexB2`. -/
theorem counterexB2_layers :
    counterexB2.layer c2N0 = 0 ∧ counterexB2.layer c2N1 = 0 ∧
    counterexB2.layer c2N2 = 1 ∧ counterexB2.layer c2N3 = 2 ∧
    counterexB2.layer c2N4 = 3 ∧ counterexB2.layer c2N5 = 4 := by
  have h0 : counterexB2.layer c2N0 = 0 := counterexB2.layer_zeroSink
  have h1 : counterexB2.layer c2N1 = 0 := counterexB2.layer_oneSink
  have h5 : counterexB2.layer c2N5 = 4 := counterexB2.layer_source
  have h4 : counterexB2.layer c2N4 = 3 := by
    have := counterexB2.layer_child_of_orNode (q := c2N5) (cs := [c2N4]) rfl List.mem_cons_self
    omega
  have h3 : counterexB2.layer c2N3 = 2 := by
    have := counterexB2.layer_child_of_decision (q := c2N4) (x := ⟨1, by decide⟩)
      (q1 := c2N3) (q0 := c2N0) rfl (Or.inl rfl) (by decide)
    omega
  have h2 : counterexB2.layer c2N2 = 1 := by
    have := counterexB2.layer_child_of_orNode (q := c2N3) (cs := [c2N2]) rfl List.mem_cons_self
    omega
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem counterexB2_mods_c2N2 : counterexB2.mods c2N2 = {c2T, c2F} := by
  have hk : counterexB2.kind c2N2 = .decision ⟨0, by decide⟩ c2N1 c2N1 := rfl
  have h1 : counterexB2.mods c2N1 = {emptyAssign 2} := counterexB2.mods_oneSink
  rw [counterexB2.mods_decision hk, h1]
  ext α
  simp only [tensorAssign_singleton, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  change (α = extendAssign (emptyAssign 2) (0 : Fin 2) true ∨
      α = extendAssign (emptyAssign 2) (0 : Fin 2) false) ↔ α = c2T ∨ α = c2F
  rw [extend_empty2_T, extend_empty2_F]

private theorem counterexB2_mods_c2N3 : counterexB2.mods c2N3 = {c2T, c2F} := by
  ext α
  have hk : counterexB2.kind c2N3 = .orNode [c2N2] := rfl
  rw [counterexB2.mem_mods_orNode hk]
  simp only [List.mem_singleton, exists_eq_left, counterexB2_mods_c2N2]

private theorem counterexB2_mods_c2N4 : counterexB2.mods c2N4 = {c2TT, c2FT} := by
  have hk : counterexB2.kind c2N4 = .decision ⟨1, by decide⟩ c2N3 c2N0 := rfl
  have h0 : counterexB2.mods c2N0 = ∅ := counterexB2.mods_zeroSink
  rw [counterexB2.mods_decision hk, counterexB2_mods_c2N3, h0]
  ext α
  simp only [tensorAssign_empty, Finset.union_empty, tensorAssign_insert, tensorAssign_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  rw [extend_c2T, extend_c2F]

/-- `counterexB2.mods counterexB2.source = {c2TT, c2FT}`. -/
theorem counterexB2_mods_source :
    counterexB2.mods counterexB2.source = {c2TT, c2FT} := by
  ext α
  have hk : counterexB2.kind counterexB2.source = .orNode [c2N4] := rfl
  rw [counterexB2.mem_mods_orNode hk]
  simp only [List.mem_singleton, exists_eq_left, counterexB2_mods_c2N4]

/-- Layer-1 odd table for `counterexB2`. -/
@[expose] def c2TableOdd0 : Fin counterexB2.numNodes → ℚ :=
  counterexB2.updateOddTable 0 counterexB2.initTable

/-- Layer-2 table fixing `h(c2N3) = 1/4`. -/
@[expose] def c2TableQuarter0 : Fin counterexB2.numNodes → ℚ :=
  Function.update c2TableOdd0 c2N3 (1 / 4)

/-- Layer-3 odd table obtained from `c2TableQuarter0` (giving `h(c2N3) = h(c2N4) = 1/4`). -/
@[expose] def c2TableQuarter1 : Fin counterexB2.numNodes → ℚ :=
  counterexB2.updateOddTable 1 c2TableQuarter0

private theorem c2TableOdd0_vals : c2TableOdd0 c2N1 = 1 ∧ c2TableOdd0 c2N2 = 1 / 2 := by
  obtain ⟨_, h1, h2, _, _, _⟩ := counterexB2_layers
  constructor
  · simp [c2TableOdd0, updateOddTable, h1, initTable]
  · simp only [c2TableOdd0, updateOddTable, h2, ↓reduceIte]
    change counterexB2.decProb counterexB2.initTable c2N1 c2N1 = 1 / 2
    simp [decProb, initTable, c2N1, counterexB2, counterexNBDD2]
    norm_num

private theorem c2TableQuarter1_vals :
    c2TableQuarter1 c2N1 = 1 ∧ c2TableQuarter1 c2N2 = 1 / 2 ∧
    c2TableQuarter1 c2N3 = 1 / 4 ∧ c2TableQuarter1 c2N4 = 1 / 4 := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := counterexB2_layers
  obtain ⟨hv1, hv2⟩ := c2TableOdd0_vals
  have hq1 : c2TableQuarter0 c2N1 = 1 := by
    rw [c2TableQuarter0, Function.update_of_ne (by decide)]; exact hv1
  have hq2 : c2TableQuarter0 c2N2 = 1 / 2 := by
    rw [c2TableQuarter0, Function.update_of_ne (by decide)]; exact hv2
  have hq3 : c2TableQuarter0 c2N3 = 1 / 4 := Function.update_self _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c2TableQuarter1, counterexB2.updateOddTable_eq_of_layer_le 1 _ (by omega)]; exact hq1
  · rw [c2TableQuarter1, counterexB2.updateOddTable_eq_of_layer_le 1 _ (by omega)]; exact hq2
  · rw [c2TableQuarter1, counterexB2.updateOddTable_eq_of_layer_le 1 _ (by omega)]; exact hq3
  · simp only [c2TableQuarter1, updateOddTable, h4, ↓reduceIte]
    change counterexB2.decProb c2TableQuarter0 c2N3 c2N0 = 1 / 4
    unfold decProb
    have hne : c2N3 ≠ counterexB2.zeroSink := by decide
    have hz : c2N0 = counterexB2.zeroSink := rfl
    simp only [hne, hz, ↓reduceIte, hq3]

private theorem updateOddTable1_c2N4 (h : Fin counterexB2.numNodes → ℚ) :
    counterexB2.updateOddTable 1 h c2N4 = h c2N3 := by
  obtain ⟨_, _, _, _, h4, _⟩ := counterexB2_layers
  simp only [updateOddTable, h4, ↓reduceIte]
  change counterexB2.decProb h c2N3 c2N0 = h c2N3
  unfold decProb
  have hne : c2N3 ≠ counterexB2.zeroSink := by decide
  have hz : c2N0 = counterexB2.zeroSink := rfl
  simp only [hne, hz, ↓reduceIte]

/-! ### Deterministic lift from layer `2` (`c2N3`) to layer `4` hat (`c2N5`) -/

private def liftStep12 (st : SampleState counterexB2) : SampleState counterexB2 :=
  let s := tensorAssign (st c2N3) ⟨1, by decide⟩ true
  Function.update (Function.update st c2N4 s) c2N5 s

private theorem counterexB2_step1_deterministic {h : Fin counterexB2.numNodes → ℚ}
    (hpos : 0 < h c2N3) (h4eq : h c2N4 = h c2N3)
    {st : SampleState counterexB2} (hz0 : st c2N0 = ∅) :
    (counterexB2.rpStepOdd h 1 st).bind (counterexB2.rpStepEvenHat h 1) =
      PMF.pure (liftStep12 st) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := counterexB2_layers
  have hrat4 : ratUnitInterval (h c2N4) (h c2N3) = (1 : I) := by
    ext
    rw [h4eq, ratUnitInterval_coe hpos.le hpos le_rfl]
    exact div_self (by exact_mod_cast hpos.ne')
  have hdec : counterexB2.rpDecNode h st c2N4 =
      PMF.pure (tensorAssign (st c2N3) ⟨1, by decide⟩ true) := by
    unfold rpDecNode
    change (reducePMF (st c2N3) (ratUnitInterval (h c2N4) (h c2N3))).bind (fun s1 =>
      (reducePMF (st c2N0) (ratUnitInterval (h c2N4) (h c2N0))).map fun s0 =>
        tensorAssign s1 ⟨1, by decide⟩ true ∪ tensorAssign s0 ⟨1, by decide⟩ false) = _
    rw [hrat4, hz0, reducePMF_one, reducePMF_empty, PMF.pure_bind]
    have hmp : (PMF.pure (∅ : Finset (PartialAssign 2))).map (fun s0 =>
        tensorAssign (st c2N3) ⟨1, by decide⟩ true ∪ tensorAssign s0 ⟨1, by decide⟩ false) =
        PMF.pure (tensorAssign (st c2N3) ⟨1, by decide⟩ true ∪
          tensorAssign (∅ : Finset (PartialAssign 2)) ⟨1, by decide⟩ false) := by simp [PMF.map]
    rw [hmp]
    congr 1; simp
  have hodd : counterexB2.rpStepOdd h 1 st =
      PMF.pure (Function.update st c2N4 (tensorAssign (st c2N3) ⟨1, by decide⟩ true)) := by
    unfold rpStepOdd
    have hcoord : (fun q : Fin counterexB2.numNodes =>
        if counterexB2.layer q = 2 * 1 + 1 then counterexB2.rpDecNode h st q else PMF.pure (st q)) =
        fun q => PMF.pure
          (Function.update st c2N4 (tensorAssign (st c2N3) ⟨1, by decide⟩ true) q) := by
      funext q
      fin_cases q
      · change (if counterexB2.layer c2N0 = 3 then _ else _) = _; simp [h0]
      · change (if counterexB2.layer c2N1 = 3 then _ else _) = _; simp [h1]
      · change (if counterexB2.layer c2N2 = 3 then _ else _) = _; simp [h2]
      · change (if counterexB2.layer c2N3 = 3 then _ else _) = _; simp [h3]
      · change (if counterexB2.layer c2N4 = 3 then _ else _) = _; simp [h4, hdec]
      · change (if counterexB2.layer c2N5 = 3 then _ else _) = _
        rw [h5]; simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        exact congrArg PMF.pure (Function.update_of_ne (by decide) _ _).symm
    rw [hcoord, pi_pure]
  rw [hodd, PMF.pure_bind]
  set st1 := Function.update st c2N4 (tensorAssign (st c2N3) ⟨1, by decide⟩ true)
  have hrat5 : ratUnitInterval (counterexB2.minChildProb h [c2N4]) (h c2N4) = (1 : I) := by
    ext
    simp only [minChildProb, List.foldl_nil]
    have h4pos : 0 < h c2N4 := h4eq ▸ hpos
    rw [ratUnitInterval_coe h4pos.le h4pos le_rfl]
    exact div_self (by exact_mod_cast h4pos.ne')
  have hhat5 : counterexB2.rpOrHatNode h st1 c2N5 = PMF.pure (st1 c2N4) := by
    unfold rpOrHatNode
    change ((Cslib.Probability.PMF.pi fun _ : Fin 1 =>
      reducePMF (st1 c2N4) (ratUnitInterval (counterexB2.minChildProb h [c2N4]) (h c2N4))).map
      (counterexB2.unionOp [c2N4])) = PMF.pure (st1 c2N4)
    simp_rw [hrat5, reducePMF_one, pi_pure]
    have hmp : (PMF.pure (fun _ : Fin 1 => st1 c2N4)).map (counterexB2.unionOp [c2N4]) =
        PMF.pure (counterexB2.unionOp [c2N4] (fun _ => st1 c2N4)) := by simp [PMF.map]
    rw [hmp]
    congr 1; ext α; simp [unionOp]
  unfold rpStepEvenHat
  have hcoord2 : (fun q : Fin counterexB2.numNodes =>
      if counterexB2.layer q = 2 * 1 + 2 then counterexB2.rpOrHatNode h st1 q
      else PMF.pure (st1 q)) =
      fun q => PMF.pure (liftStep12 st q) := by
    funext q
    fin_cases q
    · change (if counterexB2.layer c2N0 = 4 then _ else _) = _; simp [h0, liftStep12, st1]
    · change (if counterexB2.layer c2N1 = 4 then _ else _) = _; simp [h1, liftStep12, st1]
    · change (if counterexB2.layer c2N2 = 4 then _ else _) = _; simp [h2, liftStep12, st1]
    · change (if counterexB2.layer c2N3 = 4 then _ else _) = _; simp [h3, liftStep12, st1]
    · change (if counterexB2.layer c2N4 = 4 then _ else _) = _; simp [h4, liftStep12, st1]
    · change (if counterexB2.layer c2N5 = 4 then _ else _) = _
      simp only [h5, ↓reduceIte, hhat5]
      change PMF.pure (st1 c2N4) = PMF.pure (liftStep12 st c2N5)
      simp [liftStep12, st1]
  rw [hcoord2, pi_pure]

private theorem tensor_eq_c2TT_c2FT_iff {S : Finset (PartialAssign 2)}
    (hsub : S ⊆ {c2T, c2F}) :
    tensorAssign S ⟨1, by decide⟩ true = {c2TT, c2FT} ↔ S = {c2T, c2F} := by
  constructor
  · intro hEq
    refine Finset.Subset.antisymm hsub fun α hα => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · have hmem : c2TT ∈ tensorAssign S ⟨1, by decide⟩ true := hEq ▸ by simp
      rw [mem_tensorAssign] at hmem
      obtain ⟨β, hβ, hβEq⟩ := hmem
      have hβmem := hsub hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβmem
      rcases hβmem with rfl | rfl
      · exact hβ
      · rw [extend_c2F] at hβEq; exact absurd hβEq.symm c2TT_ne_c2FT
    · have hmem : c2FT ∈ tensorAssign S ⟨1, by decide⟩ true := hEq ▸ by simp
      rw [mem_tensorAssign] at hmem
      obtain ⟨β, hβ, hβEq⟩ := hmem
      have hβmem := hsub hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβmem
      rcases hβmem with rfl | rfl
      · rw [extend_c2T] at hβEq; exact absurd hβEq c2TT_ne_c2FT
      · exact hβ
  · rintro rfl
    ext α
    simp only [tensorAssign_insert, tensorAssign_singleton, extend_c2T, extend_c2F]

/-! ### Exact layer-2 probabilities on `counterexB2` -/

private theorem rpDecNode_counterexB2_probs :
    counterexB2.rpDecNode c2TableOdd0 counterexB2.rpInit c2N2 {c2T, c2F} =
      ENNReal.ofReal (1 / 4) ∧
    counterexB2.rpDecNode c2TableOdd0 counterexB2.rpInit c2N2 ∅ =
      ENNReal.ofReal (1 / 4) := by
  obtain ⟨h1v, h2v⟩ := c2TableOdd0_vals
  have hrat : (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1) : ℝ) = 1 / 2 := by
    rw [ratUnitInterval_coe (by norm_num [h2v]) (by norm_num [h1v]) (by norm_num [h1v, h2v])]
    norm_num [h1v, h2v]
  have hred := reducePMF_singleton_apply (emptyAssign 2)
    (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1))
  rw [hrat] at hred
  have hrp : counterexB2.rpInit c2N1 = {emptyAssign 2} := by
    change (if counterexB2.oneSink = counterexB2.oneSink then {emptyAssign 2} else ∅) = _
    simp
  have hT : tensorAssign ({emptyAssign 2} : Finset (PartialAssign 2)) (0 : Fin 2) true =
      {c2T} := by simp [extend_empty2_T]
  have hF : tensorAssign ({emptyAssign 2} : Finset (PartialAssign 2)) (0 : Fin 2) false =
      {c2F} := by simp [extend_empty2_F]
  have hT0 : tensorAssign (∅ : Finset (PartialAssign 2)) (0 : Fin 2) true = ∅ :=
    tensorAssign_empty _ _
  have hF0 : tensorAssign (∅ : Finset (PartialAssign 2)) (0 : Fin 2) false = ∅ :=
    tensorAssign_empty _ _
  have hsupp : ∀ s ∈ (reducePMF ({emptyAssign 2} : Finset (PartialAssign 2))
      (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1))).support,
      s = {emptyAssign 2} ∨ s = ∅ := fun s hs =>
    (Finset.subset_singleton_iff.mp (mem_support_reducePMF_subset hs)).symm
  have hcalc : ∀ target : Finset (PartialAssign 2),
      counterexB2.rpDecNode c2TableOdd0 counterexB2.rpInit c2N2 target =
      ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal (1 / 2) * (if target = {c2T, c2F} then 1 else 0) +
         ENNReal.ofReal (1 - 1 / 2) * (if target = {c2T} then 1 else 0)) +
      ENNReal.ofReal (1 - 1 / 2) *
        (ENNReal.ofReal (1 / 2) * (if target = {c2F} then 1 else 0) +
         ENNReal.ofReal (1 - 1 / 2) * (if target = ∅ then 1 else 0)) := by
    intro target
    unfold rpDecNode
    change ((reducePMF (counterexB2.rpInit c2N1)
        (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1))).bind fun s1 =>
      (reducePMF (counterexB2.rpInit c2N1)
        (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1))).map fun s0 =>
        tensorAssign s1 (0 : Fin 2) true ∪ tensorAssign s0 (0 : Fin 2) false) target = _
    rw [hrp, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _)]
    have hsum2 : ∀ (f : Finset (PartialAssign 2) → ℝ≥0∞),
        ∑ s : Finset (PartialAssign 2),
          reducePMF ({emptyAssign 2} : Finset (PartialAssign 2))
            (ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1)) s * f s =
        ENNReal.ofReal (1 / 2) * f {emptyAssign 2} +
        ENNReal.ofReal (1 - 1 / 2) * f ∅ := by
      intro f
      set pI := ratUnitInterval (c2TableOdd0 c2N2) (c2TableOdd0 c2N1)
      rw [← Finset.sum_subset (s₁ := {({emptyAssign 2} : Finset (PartialAssign 2)), ∅})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by simp), hred.1, hred.2]
      · intro s _ hs
        by_cases hsup : s ∈ (reducePMF ({emptyAssign 2} : Finset (PartialAssign 2)) pI).support
        · rcases hsupp s hsup with rfl | rfl <;> simp at hs
        · have hz : reducePMF ({emptyAssign 2} : Finset (PartialAssign 2)) pI s = 0 := by
            simpa [PMF.mem_support_iff] using hsup
          simp [hz]
    rw [hsum2]
    congr 1
    · congr 1
      rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
      have h1' := hsum2 (fun s0 => if target = tensorAssign ({emptyAssign 2} : Finset _)
        (0 : Fin 2) true ∪ tensorAssign s0 (0 : Fin 2) false then (1 : ℝ≥0∞) else 0)
      simpa [hT, hF, hF0, mul_comm] using h1'
    · congr 1
      rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
      have h2' := hsum2 (fun s0 => if target = tensorAssign (∅ : Finset _)
        (0 : Fin 2) true ∪ tensorAssign s0 (0 : Fin 2) false then (1 : ℝ≥0∞) else 0)
      simpa [hT0, hF, hF0, mul_comm] using h2'
  have hne1 : ({c2T, c2F} : Finset (PartialAssign 2)) ≠ {c2T} := by
    intro h; have : c2F ∈ ({c2T} : Finset (PartialAssign 2)) := h ▸ by simp
    simp [c2T_ne_c2F.symm] at this
  have hne2 : ({c2T, c2F} : Finset (PartialAssign 2)) ≠ {c2F} := by
    intro h; have : c2T ∈ ({c2F} : Finset (PartialAssign 2)) := h ▸ by simp
    simp [c2T_ne_c2F] at this
  have hne3 : ({c2T, c2F} : Finset (PartialAssign 2)) ≠ ∅ := by simp
  constructor
  · rw [hcalc {c2T, c2F}]
    simp only [↓reduceIte, hne1, hne2, hne3, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [hcalc ∅]
    simp only [↓reduceIte, hne3.symm, Finset.empty_ne_singleton, mul_one, mul_zero,
      add_zero, zero_add]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

private theorem counterexB2_hat0_deterministic (st : SampleState counterexB2) :
    counterexB2.rpStepEvenHat c2TableOdd0 0 st =
      PMF.pure (Function.update st c2N3 (st c2N2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := counterexB2_layers
  obtain ⟨_, h2v⟩ := c2TableOdd0_vals
  have hnode : counterexB2.rpOrHatNode c2TableOdd0 st c2N3 = PMF.pure (st c2N2) := by
    unfold rpOrHatNode
    change ((Cslib.Probability.PMF.pi fun _ : Fin 1 =>
      reducePMF (st c2N2)
        (ratUnitInterval (counterexB2.minChildProb c2TableOdd0 [c2N2]) (c2TableOdd0 c2N2))).map
      (counterexB2.unionOp [c2N2])) = PMF.pure (st c2N2)
    have hrat1 : ratUnitInterval (counterexB2.minChildProb c2TableOdd0 [c2N2])
        (c2TableOdd0 c2N2) = (1 : I) := by
      ext; simp only [minChildProb, List.foldl_nil]
      rw [ratUnitInterval_coe (by norm_num [h2v]) (by norm_num [h2v]) le_rfl]; norm_num [h2v]
    simp_rw [hrat1, reducePMF_one, pi_pure]
    have hmp : (PMF.pure (fun _ : Fin 1 => st c2N2)).map (counterexB2.unionOp [c2N2]) =
        PMF.pure (counterexB2.unionOp [c2N2] (fun _ => st c2N2)) := by simp [PMF.map]
    rw [hmp]; congr 1; ext α; simp [unionOp]
  unfold rpStepEvenHat
  have hcoord : (fun q : Fin counterexB2.numNodes =>
      if counterexB2.layer q = 2 * 0 + 2 then counterexB2.rpOrHatNode c2TableOdd0 st q
      else PMF.pure (st q)) =
      fun q => PMF.pure (Function.update st c2N3 (st c2N2) q) := by
    funext q
    fin_cases q
    · change (if counterexB2.layer c2N0 = 2 then _ else _) = _; simp [h0]
    · change (if counterexB2.layer c2N1 = 2 then _ else _) = _; simp [h1]
    · change (if counterexB2.layer c2N2 = 2 then _ else _) = _; simp [h2]
    · change (if counterexB2.layer c2N3 = 2 then _ else _) = _; simp [h3, hnode]
    · change (if counterexB2.layer c2N4 = 2 then _ else _) = _; simp [h4]
    · change (if counterexB2.layer c2N5 = 2 then _ else _) = _
      rw [h5]; simp only [show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
      exact congrArg PMF.pure (Function.update_of_ne (by decide) _ _).symm
  rw [hcoord, pi_pure]

private theorem counterexB2_rpOrHat0_probs :
    ((counterexB2.rpOrHat c2TableOdd0 0).toOuterMeasure
      {st | st c2N3 = {c2T, c2F}}).toReal = 1 / 4 ∧
    ((counterexB2.rpOrHat c2TableOdd0 0).toOuterMeasure
      {st | st c2N3 = ∅}).toReal = 1 / 4 := by
  have hstep : counterexB2.rpOrHat c2TableOdd0 0 =
      (counterexB2.rpStepOdd c2TableOdd0 0 counterexB2.rpInit).map
        (fun st => Function.update st c2N3 (st c2N2)) := by
    unfold rpOrHat
    rw [counterexB2.rpLayer_odd, show counterexB2.rpLayer c2TableOdd0 0 =
      PMF.pure counterexB2.rpInit from rfl, PMF.pure_bind]
    change (counterexB2.rpStepOdd c2TableOdd0 0 counterexB2.rpInit).bind
        (fun st => counterexB2.rpStepEvenHat c2TableOdd0 0 st) = _
    simp_rw [counterexB2_hat0_deterministic]; rfl
  obtain ⟨hpFull, hpEmpty⟩ := rpDecNode_counterexB2_probs
  constructor
  · rw [hstep, toOuterMeasure_map_apply_toReal]
    have hpre : (fun st : SampleState counterexB2 =>
        Function.update st c2N3 (st c2N2)) ⁻¹' {st | st c2N3 = {c2T, c2F}} =
        {st | st c2N2 = {c2T, c2F}} := by ext; simp
    rw [hpre, rpStepOdd, prob_pi_coord (f := fun q => if counterexB2.layer q = 2 * 0 + 1 then
      counterexB2.rpDecNode c2TableOdd0 counterexB2.rpInit q else PMF.pure (counterexB2.rpInit q))
      c2N2 (fun S => S = {c2T, c2F})]
    simp only [counterexB2_layers.2.2.1, ↓reduceIte]
    rw [toOuterMeasure_pred_toReal, Finset.sum_eq_single ({c2T, c2F} : Finset (PartialAssign 2))]
    · simp [hpFull]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hstep, toOuterMeasure_map_apply_toReal]
    have hpre : (fun st : SampleState counterexB2 =>
        Function.update st c2N3 (st c2N2)) ⁻¹' {st | st c2N3 = ∅} = {st | st c2N2 = ∅} := by
      ext; simp
    rw [hpre, rpStepOdd, prob_pi_coord (f := fun q => if counterexB2.layer q = 2 * 0 + 1 then
      counterexB2.rpDecNode c2TableOdd0 counterexB2.rpInit q else PMF.pure (counterexB2.rpInit q))
      c2N2 (fun S => S = ∅)]
    simp only [counterexB2_layers.2.2.1, ↓reduceIte]
    rw [toOuterMeasure_pred_toReal, Finset.sum_eq_single (∅ : Finset (PartialAssign 2))]
    · simp [hpEmpty]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem counterexB2_rpLayer_quarter1_full :
    ((counterexB2.rpLayer c2TableQuarter1 2).toOuterMeasure
      {st | st c2N3 = {c2T, c2F}}).toReal = 1 / 16 := by
  obtain ⟨hv1, hv2, hv3, _⟩ := c2TableQuarter1_vals
  have h1 := counterexB2.rpOrHat_congr 0 (h₁ := c2TableQuarter1) (h₂ := c2TableOdd0) fun q hl => by
    obtain ⟨h0, h1l, h2l, h3l, h4l, h5l⟩ := counterexB2_layers
    fin_cases q
    · have : c2N0 ≠ c2N3 := by decide
      rw [c2TableQuarter1, counterexB2.updateOddTable_eq_of_layer_le 1 _ (by omega),
        c2TableQuarter0, Function.update_of_ne this]
    · change c2TableQuarter1 c2N1 = c2TableOdd0 c2N1; rw [hv1, c2TableOdd0_vals.1]
    · change c2TableQuarter1 c2N2 = c2TableOdd0 c2N2; rw [hv2, c2TableOdd0_vals.2]
    · change counterexB2.layer c2N3 ≤ 1 at hl; omega
    · change counterexB2.layer c2N4 ≤ 1 at hl; omega
    · change counterexB2.layer c2N5 ≤ 1 at hl; omega
  rw [counterexB2.rpLayer_even c2TableQuarter1 0, h1, toOuterMeasure_bind_toReal]
  have hrat : (ratUnitInterval (c2TableQuarter1 c2N3)
      (counterexB2.minChildProb c2TableQuarter1 [c2N2]) : ℝ) = 1 / 2 := by
    simp only [minChildProb, List.foldl_nil, hv2, hv3]
    rw [ratUnitInterval_coe (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hterm : ∀ st ∈ (counterexB2.rpOrHat c2TableOdd0 0).support,
      ((counterexB2.rpStepEvenFinal c2TableQuarter1 0 st).toOuterMeasure
        {st' | st' c2N3 = {c2T, c2F}}).toReal =
      if st c2N3 = {c2T, c2F} then 1 / 4 else 0 := by
    intro st hst
    rw [rpStepEvenFinal, prob_pi_coord (f := fun q => if counterexB2.layer q = 2 * 0 + 2 then
      counterexB2.rpOrFinalNode c2TableQuarter1 st q else PMF.pure (st q))
      c2N3 (fun S => S = {c2T, c2F})]
    simp only [counterexB2_layers.2.2.2.1, ↓reduceIte]
    unfold rpOrFinalNode
    change ((reducePMF (st c2N3)
      (ratUnitInterval (c2TableQuarter1 c2N3)
        (counterexB2.minChildProb c2TableQuarter1 [c2N2]))).toOuterMeasure
      {S | S = {c2T, c2F}}).toReal = _
    have hsub := (counterexB2.rpOrHat_support_subset c2TableOdd0 0 hst c2N3).trans_eq
      counterexB2_mods_c2N3
    by_cases hfull : st c2N3 = {c2T, c2F}
    · simp only [hfull, ↓reduceIte]
      rw [toOuterMeasure_congr_support _ (F := {S | c2T ∈ S ∧ c2F ∈ S}) fun S hS => by
        have hSsub := mem_support_reducePMF_subset hS
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro rfl; simp
        · intro ⟨hT, hF⟩
          refine Finset.Subset.antisymm hSsub ?_
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption]
      rw [prob_mem_both_reducePMF _ _ c2T_ne_c2F]
      simp [hrat]; norm_num
    · simp only [hfull, ↓reduceIte]
      rw [toOuterMeasure_congr_support _ (F := ∅) fun S hS => by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hfull (Finset.Subset.antisymm hsub (hEq ▸ mem_support_reducePMF_subset hS))]
      exact toOuterMeasure_empty_toReal _
  have hsum : ∑ st, ((counterexB2.rpOrHat c2TableOdd0 0) st).toReal *
        ((counterexB2.rpStepEvenFinal c2TableQuarter1 0 st).toOuterMeasure
          {st' | st' c2N3 = {c2T, c2F}}).toReal =
      ((counterexB2.rpOrHat c2TableOdd0 0).toOuterMeasure
        {st | st c2N3 = {c2T, c2F}}).toReal * (1 / 4 : ℝ) := by
    rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases hst : st ∈ (counterexB2.rpOrHat c2TableOdd0 0).support
    · rw [hterm st hst]; split_ifs <;> ring
    · have hz : counterexB2.rpOrHat c2TableOdd0 0 st = 0 := by simpa [PMF.mem_support_iff] using hst
      simp [hz]
  rw [hsum, counterexB2_rpOrHat0_probs.1]; norm_num

private theorem counterexB2_rpOrHat1_quarter_full :
    ((counterexB2.rpOrHat c2TableQuarter1 1).toOuterMeasure
      {st | st counterexB2.source = {c2TT, c2FT}}).toReal = 1 / 16 := by
  obtain ⟨_, _, hv3, hv4⟩ := c2TableQuarter1_vals
  have hstep : counterexB2.rpOrHat c2TableQuarter1 1 =
      (counterexB2.rpLayer c2TableQuarter1 2).bind fun st =>
        (counterexB2.rpStepOdd c2TableQuarter1 1 st).bind
          (counterexB2.rpStepEvenHat c2TableQuarter1 1) := by
    unfold rpOrHat; rw [counterexB2.rpLayer_odd, PMF.bind_bind]
  rw [hstep, toOuterMeasure_bind_toReal]
  have hterm : ∀ st ∈ (counterexB2.rpLayer c2TableQuarter1 2).support,
      (((counterexB2.rpStepOdd c2TableQuarter1 1 st).bind
        (counterexB2.rpStepEvenHat c2TableQuarter1 1)).toOuterMeasure
          {st' | st' counterexB2.source = {c2TT, c2FT}}).toReal =
      if st c2N3 = {c2T, c2F} then 1 else 0 := by
    intro st hst
    have hsub0 := (counterexB2.rpLayer_support_subset c2TableQuarter1 2 hst c2N0).trans_eq
      counterexB2.mods_zeroSink
    have hz0 : st c2N0 = ∅ := Finset.subset_empty.mp hsub0
    have hsub3 := (counterexB2.rpLayer_support_subset c2TableQuarter1 2 hst c2N3).trans_eq
      counterexB2_mods_c2N3
    rw [counterexB2_step1_deterministic (by norm_num [hv3]) (by rw [hv3, hv4]) hz0,
      toOuterMeasure_pure_apply_toReal]
    have hsrc : liftStep12 st counterexB2.source = tensorAssign (st c2N3) ⟨1, by decide⟩ true := by
      unfold liftStep12; exact Function.update_self _ _ _
    simp only [Set.mem_ofPred_eq, hsrc, tensor_eq_c2TT_c2FT_iff hsub3]
  have hsum : ∑ st, ((counterexB2.rpLayer c2TableQuarter1 2) st).toReal *
        (((counterexB2.rpStepOdd c2TableQuarter1 1 st).bind
          (counterexB2.rpStepEvenHat c2TableQuarter1 1)).toOuterMeasure
            {st' | st' counterexB2.source = {c2TT, c2FT}}).toReal =
      ((counterexB2.rpLayer c2TableQuarter1 2).toOuterMeasure
        {st | st c2N3 = {c2T, c2F}}).toReal := by
    rw [toOuterMeasure_pred_toReal]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases hst : st ∈ (counterexB2.rpLayer c2TableQuarter1 2).support
    · rw [hterm st hst]
    · have hz : counterexB2.rpLayer c2TableQuarter1 2 st = 0 := by
        simpa [PMF.mem_support_iff] using hst
      simp [hz]
  rw [hsum, counterexB2_rpLayer_quarter1_full]

/-! ### Exact `unpartRun` and `unpartRunEvenHat` probabilities on `counterexB2` -/

private theorem unpartRun_counterexB2_1_eq (n_t n_s : ℕ) :
    counterexB2.unpartRun n_t n_s 1 =
      (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
        counterexB2.rpOrHat c2TableOdd0 0).bind fun hats =>
        let h_even := counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats
        (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB2.rpStepEvenFinal h_even 0 (hats r)).map (h_even, ·) := by
  have hhat : (Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
      counterexB2.rpStepOdd c2TableOdd0 0 counterexB2.rpInit).bind (fun sts_odd =>
        Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB2.rpStepEvenHat c2TableOdd0 0 (sts_odd r)) =
      Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
        counterexB2.rpOrHat c2TableOdd0 0 := by
    rw [← Cslib.Probability.PMF.pi_bind]
    congr 1; funext _; simp [rpOrHat, rpLayer]
  simp only [unpartRun, PMF.pure_bind]
  change ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
      counterexB2.rpStepOdd c2TableOdd0 0 counterexB2.rpInit).bind fun sts_odd =>
    (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
      counterexB2.rpStepEvenHat c2TableOdd0 0 (sts_odd r)).bind fun hats =>
      let h_even := counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats
      (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        counterexB2.rpStepEvenFinal h_even 0 (hats r)).map (h_even, ·)) = _
  rw [← PMF.bind_bind, hhat]

private theorem estOrProb_counterexB2_all_full {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s)
    (hats : Fin n_t × Fin n_s → SampleState counterexB2)
    (hfull : ∀ r, hats r c2N3 = {c2T, c2F}) :
    counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats c2N3 = 1 / 4 := by
  have hρ : counterexB2.minChildProb c2TableOdd0 [c2N2] = 1 / 2 := by
    simp [minChildProb, c2TableOdd0_vals.2]
  simp only [updateEvenTable, counterexB2_layers.2.2.2.1, ↓reduceIte]
  change estOrProb n_t n_s (counterexB2.minChildProb c2TableOdd0 [c2N2])
    (fun r => hats r c2N3) = 1 / 4
  rw [hρ]
  have hmean : ∀ j : Fin n_t,
      batchMean n_s (1 / 2) (fun s => hats (j, s) c2N3) = 4 := by
    intro j
    unfold batchMean
    have hcard : ∀ s : Fin n_s, ((hats (j, s) c2N3).card : ℚ) = 2 := fun s => by
      rw [hfull (j, s), Finset.card_pair c2T_ne_c2F]; norm_num
    simp_rw [hcard]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnsQ : (n_s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hns.ne'
    field_simp [hnsQ]; ring
  have : Nonempty (Fin n_t) := ⟨⟨0, hnt⟩⟩
  have hmed : medianRat (fun j : Fin n_t =>
      batchMean n_s (1 / 2) (fun s => hats (j, s) c2N3)) = 4 := by
    simp_rw [hmean]; exact medianRat_const 4
  dsimp only [estOrProb]; rw [hmed]; norm_num

private theorem estOrProb_counterexB2_all_empty {n_t n_s : ℕ} (hnt : 0 < n_t)
    (hats : Fin n_t × Fin n_s → SampleState counterexB2)
    (hempty : ∀ r, hats r c2N3 = ∅) :
    counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats c2N3 = 1 / 2 := by
  have hρ : counterexB2.minChildProb c2TableOdd0 [c2N2] = 1 / 2 := by
    simp [minChildProb, c2TableOdd0_vals.2]
  simp only [updateEvenTable, counterexB2_layers.2.2.2.1, ↓reduceIte]
  change estOrProb n_t n_s (counterexB2.minChildProb c2TableOdd0 [c2N2])
    (fun r => hats r c2N3) = 1 / 2
  rw [hρ]
  have hmean : ∀ j : Fin n_t,
      batchMean n_s (1 / 2) (fun s => hats (j, s) c2N3) = 0 := fun j => by
    unfold batchMean; simp [hempty]
  have : Nonempty (Fin n_t) := ⟨⟨0, hnt⟩⟩
  have hmed : medianRat (fun j : Fin n_t =>
      batchMean n_s (1 / 2) (fun s => hats (j, s) c2N3)) = 0 := by
    simp_rw [hmean]; exact medianRat_const 0
  dsimp only [estOrProb]; rw [hmed]; simp

private theorem unpartRun_counterexB2_1_all_full {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s) :
    ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
      {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}}).toReal =
      (1 / 16 : ℝ) ^ (n_t * n_s) := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => counterexB2.rpOrHat c2TableOdd0 0
  rw [unpartRun_counterexB2_1_eq, PMF.toOuterMeasure_bind_apply,
    tsum_fintype (L := SummationFilter.unconditional _),
    ENNReal.toReal_sum (fun hats _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (toOuterMeasure_apply_ne_top _ _))]
  have hterm : ∀ hats ∈ P.support,
      (((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB2.rpStepEvenFinal
            (counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats) 0 (hats r)).map
          (counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats, ·)).toOuterMeasure
        {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}}).toReal =
      if ∀ r, hats r c2N3 = {c2T, c2F} then (1 / 4 : ℝ) ^ (n_t * n_s) else 0 := by
    intro hats hhats
    set h_even := counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats
    rw [toOuterMeasure_map_apply_toReal]
    by_cases hfull : ∀ r, hats r c2N3 = {c2T, c2F}
    · rw [ite_eq_left_iff.mpr fun h => absurd hfull h]
      have hq : h_even c2N3 = 1 / 4 := estOrProb_counterexB2_all_full hnt hns hats hfull
      have hpre : (fun sts : Fin n_t × Fin n_s → SampleState counterexB2 => (h_even, sts)) ⁻¹'
          {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}} =
          {sts | ∀ r, sts r c2N3 = {c2T, c2F}} := by ext sts; simp [hq]
      rw [hpre]
      have hcongr : ∀ r : Fin n_t × Fin n_s,
          counterexB2.rpStepEvenFinal h_even 0 (hats r) =
          counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r) := fun r =>
        counterexB2.rpStepEvenFinal_congr 0 (fun q hl => by
          obtain ⟨h0, h1l, h2l, h3l, h4l, h5l⟩ := counterexB2_layers
          fin_cases q
          · change h_even c2N0 = c2TableQuarter1 c2N0
            have hle : counterexB2.layer c2N0 ≤ 1 := by omega
            have hne : c2N0 ≠ c2N3 := by decide
            dsimp only [h_even]
            rw [counterexB2.updateEvenTable_eq_of_layer_le n_t n_s 0 c2TableOdd0 hats hle,
              c2TableQuarter1, counterexB2.updateOddTable_eq_of_layer_le 1 _ (by omega),
              c2TableQuarter0, Function.update_of_ne hne]
          · change h_even c2N1 = c2TableQuarter1 c2N1
            have hle : counterexB2.layer c2N1 ≤ 1 := by omega
            dsimp only [h_even]
            rw [counterexB2.updateEvenTable_eq_of_layer_le n_t n_s 0 c2TableOdd0 hats hle,
              c2TableOdd0_vals.1, c2TableQuarter1_vals.1]
          · change h_even c2N2 = c2TableQuarter1 c2N2
            have hle : counterexB2.layer c2N2 ≤ 1 := by omega
            dsimp only [h_even]
            rw [counterexB2.updateEvenTable_eq_of_layer_le n_t n_s 0 c2TableOdd0 hats hle,
              c2TableOdd0_vals.2, c2TableQuarter1_vals.2.1]
          · change h_even c2N3 = c2TableQuarter1 c2N3; rw [hq, c2TableQuarter1_vals.2.2.1]
          · change counterexB2.layer c2N4 ≤ 2 at hl; omega
          · change counterexB2.layer c2N5 ≤ 2 at hl; omega) (hats r)
      simp_rw [hcongr]
      have hrat : (ratUnitInterval (c2TableQuarter1 c2N3)
          (counterexB2.minChildProb c2TableQuarter1 [c2N2]) : ℝ) = 1 / 2 := by
        simp only [minChildProb, List.foldl_nil, c2TableQuarter1_vals.2.1,
          c2TableQuarter1_vals.2.2.1]
        rw [ratUnitInterval_coe (by norm_num) (by norm_num) (by norm_num)]; norm_num
      have heach : ∀ r : Fin n_t × Fin n_s,
          ((counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r)).toOuterMeasure
            {st | st c2N3 = {c2T, c2F}}).toReal = 1 / 4 := by
        intro r
        rw [rpStepEvenFinal, prob_pi_coord (f := fun q => if counterexB2.layer q = 2 * 0 + 2 then
          counterexB2.rpOrFinalNode c2TableQuarter1 (hats r) q else PMF.pure (hats r q))
          c2N3 (fun S => S = {c2T, c2F})]
        simp only [counterexB2_layers.2.2.2.1, ↓reduceIte]
        unfold rpOrFinalNode
        change ((reducePMF (hats r c2N3)
          (ratUnitInterval (c2TableQuarter1 c2N3)
            (counterexB2.minChildProb c2TableQuarter1 [c2N2]))).toOuterMeasure
          {S | S = {c2T, c2F}}).toReal = 1 / 4
        rw [hfull r, toOuterMeasure_congr_support _ (F := {S | c2T ∈ S ∧ c2F ∈ S})
          fun S hS => by
            have hSsub := mem_support_reducePMF_subset hS
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro rfl; simp
            · intro ⟨hT, hF⟩
              refine Finset.Subset.antisymm hSsub ?_
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption]
        rw [prob_mem_both_reducePMF _ _ c2T_ne_c2F]; simp [hrat]; norm_num
      have hprod : ((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
          counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r)).toOuterMeasure
            {sts | ∀ r, sts r c2N3 = {c2T, c2F}}).toReal =
          ∏ r : Fin n_t × Fin n_s,
            ((counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r)).toOuterMeasure
              {st | st c2N3 = {c2T, c2F}}).toReal := by
        classical
        rw [toOuterMeasure_pred_toReal]
        have h1 : ∀ f : Fin n_t × Fin n_s → SampleState counterexB2,
            (Cslib.Probability.PMF.pi (fun r => counterexB2.rpStepEvenFinal c2TableQuarter1 0
              (hats r)) f).toReal *
                (if ∀ r, f r c2N3 = {c2T, c2F} then (1 : ℝ) else 0) =
              ∏ r, ((counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r) (f r)).toReal *
                if f r c2N3 = {c2T, c2F} then (1 : ℝ) else 0) := by
          intro f
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
          congr 1
          by_cases hf : ∀ r, f r c2N3 = {c2T, c2F}
          · simp [hf]
          · simp only [hf, ↓reduceIte]
            push Not at hf; obtain ⟨r, hr⟩ := hf
            exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])).symm
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun (r : Fin n_t × Fin n_s) (st : SampleState counterexB2) =>
          (counterexB2.rpStepEvenFinal c2TableQuarter1 0 (hats r) st).toReal *
            if st c2N3 = {c2T, c2F} then (1 : ℝ) else 0)]
        refine Finset.prod_congr rfl fun r _ => (toOuterMeasure_pred_toReal _ _).symm
      rw [hprod]
      simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hfull]
      push Not at hfull; obtain ⟨r0, hr0⟩ := hfull
      have hhats_r0 := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hhats r0
      have hsub_r0 :=
        (counterexB2.rpOrHat_support_subset c2TableOdd0 0 hhats_r0 c2N3).trans_eq
          counterexB2_mods_c2N3
      rw [toOuterMeasure_congr_support _ (F := ∅) fun sts hsts => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨_, hall⟩
        have hsts_r0 := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsts r0
        have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsts_r0 c2N3
        simp only [counterexB2_layers.2.2.2.1, ↓reduceIte, rpOrFinalNode] at hq
        exact hr0 (Finset.Subset.antisymm hsub_r0 ((hall r0) ▸ mem_support_reducePMF_subset hq))]
      exact toOuterMeasure_empty_toReal _
  have hsum : ∑ hats, (P hats * ((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
        counterexB2.rpStepEvenFinal
          (counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats) 0 (hats r)).map
        (counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats, ·)).toOuterMeasure
      {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}}).toReal =
      (P.toOuterMeasure {hats | ∀ r, hats r c2N3 = {c2T, c2F}}).toReal *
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
  rw [prob_pi_forall (counterexB2.rpOrHat c2TableOdd0 0) (fun st => st c2N3 = {c2T, c2F}),
    counterexB2_rpOrHat0_probs.1]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← mul_pow]; norm_num

private theorem unpartRun_counterexB2_1_prob_quarter_lt_one {n_t n_s : ℕ} (hnt : 0 < n_t) :
    ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure {p | p.1 c2N3 = 1 / 4}).toReal < 1 := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s => counterexB2.rpOrHat c2TableOdd0 0
  have hmap : (counterexB2.unpartRun n_t n_s 1).map Prod.fst =
      P.map (fun hats => counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats) := by
    rw [unpartRun_counterexB2_1_eq, PMF.map_bind, PMF.map]
    congr 1; funext hats
    rw [PMF.map_comp]; simp only [Function.comp_def, PMF.map, PMF.bind_const]
  have h1 : ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure {p | p.1 c2N3 = 1 / 4}).toReal =
      (P.toOuterMeasure {hats |
        counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats c2N3 = 1 / 4}).toReal := by
    have hpre : {p : (Fin counterexB2.numNodes → ℚ) ×
        (Fin n_t × Fin n_s → SampleState counterexB2) | p.1 c2N3 = 1 / 4} =
        Prod.fst ⁻¹' {h | h c2N3 = 1 / 4} := rfl
    rw [hpre, ← toOuterMeasure_map_apply_toReal, hmap, toOuterMeasure_map_apply_toReal]; rfl
  rw [h1]
  have hsub : {hats : Fin n_t × Fin n_s → SampleState counterexB2 |
      counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats c2N3 = 1 / 4} ⊆
      ({hats | ∀ r, hats r c2N3 = ∅})ᶜ := by
    intro hats hq hempty
    rw [Set.mem_ofPred_eq] at hq
    have hhalf := estOrProb_counterexB2_all_empty hnt hats hempty
    rw [hhalf] at hq; norm_num at hq
  have hle : (P.toOuterMeasure {hats |
      counterexB2.updateEvenTable n_t n_s 0 c2TableOdd0 hats c2N3 = 1 / 4}).toReal ≤
      (P.toOuterMeasure ({hats | ∀ r, hats r c2N3 = ∅})ᶜ).toReal :=
    toOuterMeasure_mono_support_any P fun hats _ hmem => hsub hmem
  have hcompl : (P.toOuterMeasure ({hats | ∀ r, hats r c2N3 = ∅})ᶜ).toReal =
      1 - (P.toOuterMeasure {hats | ∀ r, hats r c2N3 = ∅}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P
      {hats | ∀ r, hats r c2N3 = ∅}
    linarith
  have hempty_pos : 0 < (P.toOuterMeasure {hats | ∀ r, hats r c2N3 = ∅}).toReal := by
    dsimp only [P]
    rw [prob_pi_forall (counterexB2.rpOrHat c2TableOdd0 0) (fun st => st c2N3 = ∅),
      counterexB2_rpOrHat0_probs.2]
    positivity
  linarith

private theorem unpartRunEvenHat_counterexB2_eq_map {n_t n_s : ℕ} (hnt : 0 < n_t) :
    unpartRunEvenHat counterexB2 n_t n_s 1 =
      (counterexB2.unpartRun n_t n_s 1).map fun p =>
        (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r)) := by
  unfold unpartRunEvenHat
  rw [PMF.map]
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ (counterexB2.unpartRun n_t n_s 1).support
  · congr 1
    obtain ⟨hV, hC⟩ := counterexB2.algoConsistentWithDerivationPath_unpart hnt n_s 1 hp
    set h_odd := counterexB2.updateOddTable 1 p.1
    have hpos3 : 0 < h_odd c2N3 := by
      have h3le : counterexB2.layer c2N3 ≤ 2 := by rw [counterexB2_layers.2.2.2.1]
      dsimp only [h_odd]
      rw [counterexB2.updateOddTable_eq_of_layer_le 1 p.1 h3le]
      exact (hV.2.1 c2N3 (by decide) h3le).1
    have h4eq : h_odd c2N4 = h_odd c2N3 := by
      have h3le : counterexB2.layer c2N3 ≤ 2 := by rw [counterexB2_layers.2.2.2.1]
      dsimp only [h_odd]
      rw [updateOddTable1_c2N4, counterexB2.updateOddTable_eq_of_layer_le 1 p.1 h3le]
    have hstep_eq :
        ((Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            counterexB2.rpStepOdd h_odd 1 (p.2 r)).bind fun sts_odd =>
          (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            counterexB2.rpStepEvenHat h_odd 1 (sts_odd r)).map (h_odd, ·)) =
        PMF.pure (h_odd, fun r => liftStep12 (p.2 r)) := by
      rw [← PMF.map_bind, ← Cslib.Probability.PMF.pi_bind]
      have hpi : (Cslib.Probability.PMF.pi fun r : Fin n_t × Fin n_s =>
            (counterexB2.rpStepOdd h_odd 1 (p.2 r)).bind (counterexB2.rpStepEvenHat h_odd 1)) =
          PMF.pure (fun r => liftStep12 (p.2 r)) := by
        have hfn : (fun r : Fin n_t × Fin n_s =>
            (counterexB2.rpStepOdd h_odd 1 (p.2 r)).bind (counterexB2.rpStepEvenHat h_odd 1)) =
            fun r => PMF.pure (liftStep12 (p.2 r)) := by
          funext r
          have hz0 : p.2 r c2N0 = ∅ :=
            Finset.subset_empty.mp ((hC r).1 c2N0 |>.trans_eq counterexB2.mods_zeroSink)
          exact counterexB2_step1_deterministic hpos3 h4eq hz0
        rw [hfn, pi_pure]
      rw [hpi]; simp [PMF.map]
    exact congrFun (congrArg DFunLike.coe hstep_eq) x
  · have hz : counterexB2.unpartRun n_t n_s 1 p = 0 := by simpa [PMF.mem_support_iff] using hp
    simp [hz]

/-- **Refutation of Lemma 4 Eq. 2 (`main.tex:480-482`) + Fact 1 (`main.tex:491-493`)**:
for every `n_t ≥ 1` and `n_s ≥ 1`, on `counterexB2` at even layer `4` (`q = source = c2N5`,
child `c2N4` at layer `3`) with `h(c2N4) = 1/4` and `A^r = mod(q)` for all `r`, the joint
hat-set probability under `unpartRunEvenHat` equals `(1/16)^(n_t * n_s)`, strictly exceeding the
factorized probability `Pr[p(c2N4) = 1/4] * Pr[∀ r, 𝔖̂^r_h(source) = mod(source)]` claimed by
Lemma 4 Eq. 2 together with Fact 1. -/
theorem not_lemma4_and_fact1_eq2 {n_t n_s : ℕ} (hnt : 0 < n_t) (hns : 0 < n_s) :
    ((unpartRunEvenHat counterexB2 n_t n_s 1).toOuterMeasure
      {p | p.1 c2N4 = 1 / 4 ∧
        ∀ r, p.2 r counterexB2.source = counterexB2.mods counterexB2.source}).toReal ≠
    ((unpartRunEvenHat counterexB2 n_t n_s 1).toOuterMeasure
      {p | p.1 c2N4 = 1 / 4}).toReal *
    ((Cslib.Probability.PMF.pi fun _ : Fin n_t × Fin n_s =>
      counterexB2.rpOrHat c2TableQuarter1 1).toOuterMeasure
      {sts | ∀ r, sts r counterexB2.source = counterexB2.mods counterexB2.source}).toReal := by
  rw [unpartRunEvenHat_counterexB2_eq_map hnt, counterexB2_mods_source,
    toOuterMeasure_map_apply_toReal, toOuterMeasure_map_apply_toReal,
    prob_pi_forall (counterexB2.rpOrHat c2TableQuarter1 1)
      (fun st => st counterexB2.source = {c2TT, c2FT}),
    counterexB2_rpOrHat1_quarter_full, Fintype.card_prod, Fintype.card_fin]
  have hLHS : ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
      ((fun p : (Fin counterexB2.numNodes → ℚ) × (Fin n_t × Fin n_s → SampleState counterexB2) =>
        (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
        {p | p.1 c2N4 = 1 / 4 ∧ ∀ r, p.2 r counterexB2.source = {c2TT, c2FT}})).toReal =
      (1 / 16 : ℝ) ^ (n_t * n_s) := by
    have hcongr := toOuterMeasure_mono_support_any (counterexB2.unpartRun n_t n_s 1)
      (E := (fun p => (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
        {p | p.1 c2N4 = 1 / 4 ∧ ∀ r, p.2 r counterexB2.source = {c2TT, c2FT}})
      (F := {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}})
    have hle1 : ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
          ((fun p : (Fin counterexB2.numNodes → ℚ) ×
              (Fin n_t × Fin n_s → SampleState counterexB2) =>
            (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
            {p | p.1 c2N4 = 1 / 4 ∧ ∀ r, p.2 r counterexB2.source = {c2TT, c2FT}})).toReal ≤
        ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
          {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}}).toReal :=
      hcongr fun p hp ⟨hq4, hall⟩ => by
        obtain ⟨_, hC⟩ := counterexB2.algoConsistentWithDerivationPath_unpart hnt n_s 1 hp
        dsimp only at hq4 hall
        rw [updateOddTable1_c2N4] at hq4
        refine ⟨hq4, fun r => ?_⟩
        have hsub3 := ((hC r).1 c2N3).trans_eq counterexB2_mods_c2N3
        have hr := hall r
        have hsrc : liftStep12 (p.2 r) counterexB2.source =
            tensorAssign (p.2 r c2N3) ⟨1, by decide⟩ true := by
          unfold liftStep12; exact Function.update_self _ _ _
        rw [hsrc, tensor_eq_c2TT_c2FT_iff hsub3] at hr
        exact hr
    have hle2 : ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
          {p | p.1 c2N3 = 1 / 4 ∧ ∀ r, p.2 r c2N3 = {c2T, c2F}}).toReal ≤
        ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
          ((fun p : (Fin counterexB2.numNodes → ℚ) ×
              (Fin n_t × Fin n_s → SampleState counterexB2) =>
            (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
            {p | p.1 c2N4 = 1 / 4 ∧ ∀ r, p.2 r counterexB2.source = {c2TT, c2FT}})).toReal :=
      toOuterMeasure_mono_support_any (counterexB2.unpartRun n_t n_s 1) fun p hp ⟨hq3, hall⟩ => by
        obtain ⟨_, hC⟩ := counterexB2.algoConsistentWithDerivationPath_unpart hnt n_s 1 hp
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        refine ⟨by rw [updateOddTable1_c2N4]; exact hq3, fun r => ?_⟩
        have hsub3 := ((hC r).1 c2N3).trans_eq counterexB2_mods_c2N3
        have hsrc : liftStep12 (p.2 r) counterexB2.source =
            tensorAssign (p.2 r c2N3) ⟨1, by decide⟩ true := by
          unfold liftStep12; exact Function.update_self _ _ _
        rw [hsrc, tensor_eq_c2TT_c2FT_iff hsub3]
        exact hall r
    rw [le_antisymm hle1 hle2, unpartRun_counterexB2_1_all_full hnt hns]
  have hmarg : ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure
      ((fun p : (Fin counterexB2.numNodes → ℚ) × (Fin n_t × Fin n_s → SampleState counterexB2) =>
        (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
        {p | p.1 c2N4 = 1 / 4})).toReal =
      ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure {p | p.1 c2N3 = 1 / 4}).toReal := by
    have hset : ((fun p : (Fin counterexB2.numNodes → ℚ) ×
          (Fin n_t × Fin n_s → SampleState counterexB2) =>
        (counterexB2.updateOddTable 1 p.1, fun r => liftStep12 (p.2 r))) ⁻¹'
        {p | p.1 c2N4 = 1 / 4}) = {p | p.1 c2N3 = 1 / 4} := by
      ext p; simp [updateOddTable1_c2N4]
    rw [hset]
  rw [hLHS, hmarg]
  have hlt := unpartRun_counterexB2_1_prob_quarter_lt_one (n_s := n_s) hnt
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (n_t * n_s) := by positivity
  intro hEq
  have h1 : (1 : ℝ) * (1 / 16 : ℝ) ^ (n_t * n_s) =
      ((counterexB2.unpartRun n_t n_s 1).toOuterMeasure {p | p.1 c2N3 = 1 / 4}).toReal *
        (1 / 16 : ℝ) ^ (n_t * n_s) := by simpa [one_mul] using hEq
  have h2 := mul_right_cancel₀ hpos.ne' h1
  linarith

end Papers.arxiv_2406_16515
