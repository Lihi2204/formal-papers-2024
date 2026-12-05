module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, Nic Wilson, Barry
   O'Sullivan, "Towards Fast Algorithms for the Preference Consistency Problem Based on
   Hierarchical Models", arXiv:2410.23934, https://arxiv.org/abs/2410.23934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23934.Algorithm
public import Papers.arxiv_2410_23934.Deduction
public import Papers.arxiv_2410_23934.MILP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Formalization-Note Witnesses, and Non-Vacuity Witnesses

This module formalizes the worked examples and concrete non-degenerate witnesses from
`arXiv:2410.23934`:

* **Example 1 & Example 1 continued** (`main.tex:224-247, 275-282`): the dessert choice
  instance (AP, CC, IC rated by calories `c`, sugar `s`, fat `f` over `ℚ≥0`), verifying
  `H = ({f, s}, {c}) ∈ C(2) \ C(1)`, `IC ≺ CC ≺ AP`, and `C(2)`-consistency of
  `{IC < AP, CC ≤ AP}`, together with the disproof witness `example1_printed_model_fails_cc_le_ap`
  for the misprinted model `({c, s}, {f})` at `main.tex:281`;
* **Strict monotonicity of multiplication** (`main.tex:205`): disproof witness
  `mul_not_strictMono_nnrat` on `ℚ≥0` (at `y = 0`) together with the positive-rational
  construction `HCLPStructure.ofMulPosRat` on `{q : ℚ≥0 // 0 < q}`;
* **Example 2** (`main.tex:556-576`): the 5-evaluation `C(3)`-PCP instance on `{α, β, γ, δ}`,
  verifying the maximal singleton sequence `(c_2, c_1)`, violation of `Γ^(≤)` by `{c_3, c_4}`,
  `{c_4, c_5}`, `{c_3, c_4, c_5}`, non-extendability of `(c_2, c_1, {c_3, c_5})`, and
  `C(3)`-inconsistency;
* **Joint-hypothesis non-vacuity witnesses** for the MILP formulation (`example1_milp_feasible`),
  extreme weights (`example1_extremeWeights_feasible`), deduction (`example1_deduces_ic_le_ap`),
  and conflicting-set pruning (`example2_c35_no_extension`).

## Main results

* `Papers.«arxiv-2410.23934».example1_consistent_two`: `C(2)`-consistency of Example 1.
* `Papers.«arxiv-2410.23934».example1_printed_model_fails_cc_le_ap`: counterexample for the
  printed model `({c, s}, {f})` at `main.tex:281`.
* `Papers.«arxiv-2410.23934».mul_not_strictMono_nnrat`: counterexample for multiplication on
  `ℚ≥0` at `main.tex:205`.
* `Papers.«arxiv-2410.23934».example2_inconsistent`: `C(3)`-inconsistency of Example 2.
-/

public section

namespace Papers.arxiv_2410_23934

/-! ### Example 1: Desserts (`main.tex:224-247, 275-282`) -/

/-- Alternatives in Example 1 (`main.tex:225`): Apple Pie (`ap`), Chocolate Cake (`cc`),
and Ice Cream (`ic`). -/
inductive Dessert
  | ap
  | cc
  | ic
  deriving DecidableEq

/-- Evaluation criteria in Example 1 (`main.tex:225`): calories (`cal`), sugar (`sug`),
and fat (`fat`). -/
inductive DessertEval
  | cal
  | sug
  | fat
  deriving DecidableEq

/-- Evaluation table for Example 1 in `ℤ` (Table 1, `main.tex:231-239`). -/
def ex1EvalInt : DessertEval → Dessert → ℤ
  | .cal, .ap => 10
  | .cal, .cc => 13
  | .cal, .ic => 11
  | .sug, .ap => 23
  | .sug, .cc => 23
  | .sug, .ic => 16
  | .fat, .ap => 20
  | .fat, .cc => 17
  | .fat, .ic => 24

/-- Evaluation table for Example 1 in `ℚ≥0` (Table 1, `main.tex:231-239`). -/
def ex1Eval : DessertEval → Dessert → NNRat
  | .cal, .ap => 10
  | .cal, .cc => 13
  | .cal, .ic => 11
  | .sug, .ap => 23
  | .sug, .cc => 23
  | .sug, .ic => 16
  | .fat, .ap => 20
  | .fat, .cc => 17
  | .fat, .ic => 24

/-- `Fintype` instance on `DessertEval` (used for Table 1 MILP witness). -/
instance instFintypeDessertEval : Fintype DessertEval where
  elems := {.cal, .sug, .fat}
  complete x := by cases x <;> simp

/-- The HCLP structure of Example 1 over `ℚ≥0` with standard addition (`main.tex:225`). -/
def example1Struct : NNRatHCLPStructure Dessert DessertEval :=
  HCLPStructure.ofAdd {.cal, .sug, .fat} ex1Eval

/-- The HCLP model `H = ({f, s}, {c})` from Example 1 (`main.tex:245`). -/
def example1Model : HCLPModel DessertEval where
  levels := [{.fat, .sug}, {.cal}]
  pairwise_disjoint := by
    rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro C hC
    rw [List.mem_singleton.mp hC]
    decide

/-- The preference statements `Γ = {IC < AP, CC ≤ AP}` from Example 1 (continued)
(`main.tex:276-280`). -/
def example1Gamma : Set (PrefStmt Dessert) :=
  {PrefStmt.lt .ic .ap, PrefStmt.le .cc .ap}

/-- `H = ({f, s}, {c})` belongs to `C(2)` (`main.tex:245`). -/
theorem example1Model_inClass_two : example1Model.InClass example1Struct 2 := by
  rw [HCLPModel.inClass_iff_inClassOn, HCLPModel.inClassOn_iff]
  refine ⟨fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · simp only [example1Struct, HCLPStructure.ofAdd_evals, example1Model,
      List.mem_cons, List.not_mem_nil, or_false] at hC ⊢
    rcases hC with rfl | rfl <;> decide
  · simp only [example1Model, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> decide

/-- `H = ({f, s}, {c})` does not belong to `C(1)` (`main.tex:245`). -/
theorem example1Model_not_inClass_one : ¬ example1Model.InClass example1Struct 1 := by
  intro h
  have hcard := ((example1Model.inClass_iff_inClassOn example1Struct 1).mp h).card_le
    (show ({DessertEval.fat, DessertEval.sug} : Finset DessertEval) ∈ example1Model.levels by
      simp [example1Model])
  have h2 : ({DessertEval.fat, DessertEval.sug} : Finset DessertEval).card = 2 := by decide
  omega

/-- `IC ≺_H^⊕ CC` in Example 1 (`main.tex:246`). -/
theorem example1_ic_prec_cc : example1Model.prec example1Struct .ic .cc := by
  rw [HCLPModel.prec_iff_listLt]
  simp only [example1Model, HCLPModel.listLt_cons_iff, HCLPModel.listLt_nil_iff,
    example1Struct, HCLPStructure.levelLt_ofAdd_iff, HCLPStructure.levelEquiv_ofAdd_iff]
  right
  refine ⟨?_, Or.inl ?_⟩
  · have hne : (DessertEval.fat : DessertEval) ≠ .sug := by decide
    simp only [Finset.sum_pair hne, ex1Eval]
    norm_num
  · simp only [Finset.sum_singleton, ex1Eval]
    norm_num

/-- `IC ≺_H^⊕ AP` in Example 1 (`main.tex:246`). -/
theorem example1_ic_prec_ap : example1Model.prec example1Struct .ic .ap := by
  rw [HCLPModel.prec_iff_listLt]
  simp only [example1Model, HCLPModel.listLt_cons_iff, example1Struct,
    HCLPStructure.levelLt_ofAdd_iff]
  left
  have hne : (DessertEval.fat : DessertEval) ≠ .sug := by decide
  simp only [Finset.sum_pair hne, ex1Eval]
  norm_num

/-- `CC ≺_H^⊕ AP` in Example 1 (`main.tex:246`). -/
theorem example1_cc_prec_ap : example1Model.prec example1Struct .cc .ap := by
  rw [HCLPModel.prec_iff_listLt]
  simp only [example1Model, HCLPModel.listLt_cons_iff, example1Struct,
    HCLPStructure.levelLt_ofAdd_iff]
  left
  have hne : (DessertEval.fat : DessertEval) ≠ .sug := by decide
  simp only [Finset.sum_pair hne, ex1Eval]
  norm_num

/-- `H = ({f, s}, {c})` satisfies `Γ = {IC < AP, CC ≤ AP}` (`main.tex:281-282`). -/
theorem example1Model_satisfies_gamma :
    example1Model.SatisfiesSet example1Struct example1Gamma := by
  rw [HCLPModel.satisfiesSet_iff]
  intro φ hφ
  rcases hφ with rfl | rfl
  · exact (example1Model.satisfies_lt_iff example1Struct .ic .ap).mpr example1_ic_prec_ap
  · exact (example1Model.satisfies_le_iff example1Struct .cc .ap).mpr
      ((example1Model.preceq_iff_prec_or_equiv example1Struct .cc .ap).mpr
        (Or.inl example1_cc_prec_ap))

/-- Example 1's preference statements `{IC < AP, CC ≤ AP}` are `C(2)`-consistent
(`main.tex:281-282`). -/
theorem example1_consistent_two : example1Struct.Consistent 2 example1Gamma :=
  (example1Struct.consistent_iff 2 example1Gamma).mpr
    ⟨example1Model, example1Model_inClass_two, example1Model_satisfies_gamma⟩

/-- The misprinted model `({c, s}, {f})` appearing at `main.tex:281`. -/
def example1PrintedModel : HCLPModel DessertEval where
  levels := [{.cal, .sug}, {.fat}]
  pairwise_disjoint := by
    rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro C hC
    rw [List.mem_singleton.mp hC]
    decide

/-- **Formalization-note counterexample (`main.tex:281`)**: for the misprinted model
`({c, s}, {f})` at `main.tex:281`, `c(AP) + s(AP) = 33 < 36 = c(CC) + s(CC)`, so
`AP ≺ CC` and the model does **not** satisfy `CC ≤ AP` (unlike `({f, s}, {c})` from
`main.tex:245`, proved in `example1Model_satisfies_gamma`). -/
theorem example1_printed_model_fails_cc_le_ap :
    ¬ example1PrintedModel.Satisfies example1Struct (PrefStmt.le .cc .ap) := by
  rw [HCLPModel.satisfies_le_iff, ← example1PrintedModel.prec_iff_not_preceq,
    HCLPModel.prec_iff_listLt]
  simp only [example1PrintedModel, HCLPModel.listLt_cons_iff, example1Struct,
    HCLPStructure.levelLt_ofAdd_iff]
  left
  have hne : (DessertEval.cal : DessertEval) ≠ .sug := by decide
  simp only [Finset.sum_pair hne, ex1Eval]
  norm_num

/-- Non-vacuity witness for the MILP formulation (`Section 3`): the integer version of
Example 1 admits a feasible MILP solution for `t = 2`. -/
theorem example1_milp_feasible :
    Nonempty (MILPSolution ex1EvalInt 2 example1Gamma) := by
  rw [milp_feasible_iff_consistent]
  let S := HCLPStructure.ofAdd (Finset.univ : Finset DessertEval) ex1EvalInt
  refine (S.consistent_iff 2 example1Gamma).mpr ⟨example1Model, ?_, ?_⟩
  · rw [HCLPModel.inClass_iff_inClassOn, HCLPModel.inClassOn_iff, HCLPStructure.ofAdd_evals]
    refine ⟨fun C _ ↦ Finset.subset_univ C, fun C hC ↦ ?_⟩
    simp only [example1Model, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> decide
  · rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hne : (DessertEval.fat : DessertEval) ≠ .sug := by decide
    rcases hφ with rfl | rfl
    · rw [HCLPModel.satisfies_lt_iff, HCLPModel.prec_iff_listLt]
      simp only [example1Model, HCLPModel.listLt_cons_iff, S, HCLPStructure.levelLt_ofAdd_iff]
      left
      simp [Finset.sum_pair hne, ex1EvalInt]
    · rw [HCLPModel.satisfies_le_iff, HCLPModel.preceq_iff_listLe]
      simp only [example1Model, HCLPModel.listLe_cons_iff, S, HCLPStructure.levelLt_ofAdd_iff]
      left
      simp [Finset.sum_pair hne, ex1EvalInt]

/-- Non-vacuity witness for the extreme-weights formulation (`Equations (10)–(11)`):
taking `L = 100` on Example 1 yields a feasible `ExtremeWeightsSolution`. -/
theorem example1_extremeWeights_feasible :
    Nonempty (ExtremeWeightsSolution ex1EvalInt 2 example1Gamma 100) := by
  have hL : (1 : ℚ) < 100 := by norm_num
  have hbound : ∀ φ ∈ example1Gamma,
      max (milpUpperBound ex1EvalInt φ : ℚ) (-(milpLowerBound ex1EvalInt φ : ℚ)) ≤ 100 - 1 := by
    intro φ hφ
    obtain ⟨E_u, hEu⟩ := exists_subset_sum_eq_milpUpperBound ex1EvalInt φ
    obtain ⟨E_l, hEl⟩ := exists_subset_sum_eq_milpLowerBound ex1EvalInt φ
    have hsum_le : ∀ (a b : Dessert) (E : Finset DessertEval),
        ∑ c ∈ E, (ex1EvalInt c a - ex1EvalInt c b) ≤ 99 ∧
          -(∑ c ∈ E, (ex1EvalInt c a - ex1EvalInt c b)) ≤ 99 := by
      intro a b E
      have hterm : ∀ c ∈ E, ex1EvalInt c a - ex1EvalInt c b ≤ 24 ∧
          -(ex1EvalInt c a - ex1EvalInt c b) ≤ 24 := fun c _ ↦ by
        cases c <;> cases a <;> cases b <;> decide
      have hcard : E.card ≤ 3 := Finset.card_le_univ E
      have h1 : ∑ c ∈ E, (ex1EvalInt c a - ex1EvalInt c b) ≤ ∑ _c ∈ E, (24 : ℤ) :=
        Finset.sum_le_sum fun c hc ↦ (hterm c hc).1
      have h2 : -(∑ c ∈ E, (ex1EvalInt c a - ex1EvalInt c b)) ≤ ∑ _c ∈ E, (24 : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun c hc ↦ (hterm c hc).2
      simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
      omega
    have hU : milpUpperBound ex1EvalInt φ ≤ 99 := hEu ▸ (hsum_le φ.lhs φ.rhs E_u).1
    have hL' : -milpLowerBound ex1EvalInt φ ≤ 99 := hEl ▸ (hsum_le φ.lhs φ.rhs E_l).2
    have hUq : (milpUpperBound ex1EvalInt φ : ℚ) ≤ 99 := by exact_mod_cast hU
    have hLq : -(milpLowerBound ex1EvalInt φ : ℚ) ≤ 99 := by exact_mod_cast hL'
    have h99 : (99 : ℚ) = 100 - 1 := by norm_num
    rw [← h99]
    exact max_le hUq hLq
  rw [extremeWeights_feasible_iff_consistent ex1EvalInt 2 example1Gamma hL hbound,
    ← milp_feasible_iff_consistent]
  exact example1_milp_feasible

/-- Non-vacuity witness for Proposition 2.5 (`deduction_iff_inconsistent`): in Example 1,
`{IC < AP, CC ≤ AP}` deduces `IC ≤ AP` in `C(2)`. -/
theorem example1_deduces_ic_le_ap :
    Deduces example1Struct 2 example1Gamma (PrefStmt.le .ic .ap) := by
  rw [deduces_iff]
  intro H _ hsat
  have hlt : H.prec example1Struct .ic .ap :=
    (H.satisfies_lt_iff example1Struct .ic .ap).mp
      ((H.satisfiesSet_iff example1Struct example1Gamma).mp hsat (PrefStmt.lt .ic .ap)
        (Or.inl rfl))
  exact (H.satisfies_le_iff example1Struct .ic .ap).mpr
    ((H.preceq_iff_prec_or_equiv example1Struct .ic .ap).mpr (Or.inl hlt))

/-! ### Formalization-note witness: Multiplication on `ℚ≥0` vs. `ℚ>0` (`main.tex:205`) -/

/-- **Formalization-note counterexample (`main.tex:205`)**: multiplication on `ℚ≥0` is **not**
strictly monotonic at `y = 0`, since `0 * 0 = 1 * 0` while `0 < 1`. -/
theorem mul_not_strictMono_nnrat :
    ¬ (∀ x y z : NNRat, x * y < z * y ↔ x < z) := by
  intro h
  have h01 := (h 0 0 1).mpr (by norm_num : (0 : NNRat) < 1)
  simp at h01

/-- Positive rational numbers `{q : ℚ≥0 // 0 < q}`, on which multiplication is associative,
commutative, and strictly monotonic (repairing the remark at `main.tex:205`). -/
abbrev PosRat := {q : NNRat // 0 < q}

/-- Construct a multiplicative HCLP structure on positive rationals `ℚ>0`. -/
def HCLPStructure.ofMulPosRat {A : Type*} {I : Type*}
    (evals : Finset I) (eval : I → A → PosRat) : HCLPStructure A I PosRat where
  evals := evals
  eval := eval
  op x y := ⟨x.val * y.val, mul_pos x.property y.property⟩
  assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  comm x y := Subtype.ext (mul_comm x.val y.val)
  strictMono_left {x y z} := by
    change x.val * y.val < z.val * y.val ↔ x.val < z.val
    rw [mul_comm x.val y.val, mul_comm z.val y.val]
    exact mul_lt_mul_iff_right₀ y.property

/-! ### Example 2: `C(3)`-inconsistent 5-evaluation instance (`main.tex:556-576`) -/

/-- Alternatives in Example 2 (`main.tex:557`): `α, β, γ, δ`. -/
inductive Ex2Alt
  | alpha
  | beta
  | gamma
  | delta
  deriving DecidableEq

/-- Evaluation table for Example 2 (`main.tex:561-570`), indexing `c_1, ..., c_5` by
`Fin 5` (`0` = `c_1`, ..., `4` = `c_5`). -/
def ex2Eval : Fin 5 → Ex2Alt → ℤ
  | ⟨0, _⟩, .alpha => 1
  | ⟨0, _⟩, .beta  => 0
  | ⟨0, _⟩, .gamma => 0
  | ⟨0, _⟩, .delta => 0
  | ⟨1, _⟩, .alpha => 0
  | ⟨1, _⟩, .beta  => 2
  | ⟨1, _⟩, .gamma => 2
  | ⟨1, _⟩, .delta => 2
  | ⟨2, _⟩, .alpha => 1
  | ⟨2, _⟩, .beta  => 1
  | ⟨2, _⟩, .gamma => 0
  | ⟨2, _⟩, .delta => 1
  | ⟨3, _⟩, .alpha => 0
  | ⟨3, _⟩, .beta  => 2
  | ⟨3, _⟩, .gamma => 1
  | ⟨3, _⟩, .delta => 1
  | ⟨4, _⟩, .alpha => 2
  | ⟨4, _⟩, .beta  => 0
  | ⟨4, _⟩, .gamma => 1
  | ⟨4, _⟩, .delta => 0

/-- The HCLP structure of Example 2 under integer addition (`main.tex:575`). -/
def example2Struct : HCLPStructure Ex2Alt (Fin 5) ℤ :=
  HCLPStructure.ofAdd Finset.univ ex2Eval

/-- The preference statements `Γ = {α ≤ β, β ≤ γ, γ < δ}` of Example 2 (`main.tex:562`). -/
def example2Gamma : Finset (PrefStmt Ex2Alt) :=
  {PrefStmt.le .alpha .beta, PrefStmt.le .beta .gamma, PrefStmt.lt .gamma .delta}

/-- The singleton sequence `(c_2, c_1)` from Example 2 (`main.tex:575`). -/
def example2Prefix : HCLPModel (Fin 5) where
  levels := [{1}, {0}]
  pairwise_disjoint := by
    rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro C hC
    rw [List.mem_singleton.mp hC]
    decide

private theorem example2Prefix_prec_ab :
    example2Prefix.prec example2Struct .alpha .beta := by
  rw [HCLPModel.prec_iff_listLt]
  simp only [example2Prefix, HCLPModel.listLt_cons_iff, example2Struct,
    HCLPStructure.levelLt_ofAdd_iff]
  left
  simp [ex2Eval]

private theorem example2Prefix_equiv_bg :
    example2Prefix.equiv example2Struct .beta .gamma := by
  rw [HCLPModel.equiv_iff_listEquiv]
  simp only [example2Prefix, HCLPModel.listEquiv_cons_iff, HCLPModel.listEquiv_nil_iff,
    example2Struct, HCLPStructure.levelEquiv_ofAdd_iff, and_true]
  simp [ex2Eval]

private theorem example2Prefix_equiv_gd :
    example2Prefix.equiv example2Struct .gamma .delta := by
  rw [HCLPModel.equiv_iff_listEquiv]
  simp only [example2Prefix, HCLPModel.listEquiv_cons_iff, HCLPModel.listEquiv_nil_iff,
    example2Struct, HCLPStructure.levelEquiv_ofAdd_iff, and_true]
  simp [ex2Eval]

/-- `(c_2, c_1)` is a maximal `Γ^(≤)`-satisfying singleton sequence in Example 2
(`main.tex:575`). -/
theorem example2_c2_c1_maximal :
    IsMaximalSingletonSeq example2Struct example2Struct.evals
      (example2Gamma : Set (PrefStmt Ex2Alt)) example2Prefix := by
  rw [show example2Struct.evals = Finset.univ from HCLPStructure.ofAdd_evals _ _]
  rw [isMaximalSingletonSeq_iff_inclusion, isInclusionMaximalSingletonSeq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSingletonModel_iff]
    intro C hC
    simp only [example2Prefix, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> decide
  · rw [HCLPModel.inClassOn_iff]
    refine ⟨fun C _ ↦ Finset.subset_univ C, fun C hC ↦ ?_⟩
    simp only [example2Prefix, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> decide
  · rw [HCLPModel.satisfiesSet_destrict_iff]
    intro φ hφ
    simp only [Finset.mem_coe, example2Gamma, Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl
    · simp only [PrefStmt.le_lhs, PrefStmt.le_rhs]
      exact (example2Prefix.preceq_iff_prec_or_equiv example2Struct .alpha .beta).mpr
        (Or.inl example2Prefix_prec_ab)
    · simp only [PrefStmt.le_lhs, PrefStmt.le_rhs]
      exact (example2Prefix.preceq_iff_prec_or_equiv example2Struct .beta .gamma).mpr
        (Or.inr example2Prefix_equiv_bg)
    · simp only [PrefStmt.lt_lhs, PrefStmt.lt_rhs]
      exact (example2Prefix.preceq_iff_prec_or_equiv example2Struct .gamma .delta).mpr
        (Or.inr example2Prefix_equiv_gd)
  · intro c hc hdisj hsat
    have hnot_supp : c ∉ example2Prefix.support := (Finset.mem_sdiff.mp hc).2
    have hc_ne0 : c ≠ 0 := fun h0 ↦ hnot_supp (example2Prefix.mem_support_iff.mpr
      ⟨{0}, by simp [example2Prefix], by simp [h0]⟩)
    have hc_ne1 : c ≠ 1 := fun h1 ↦ hnot_supp (example2Prefix.mem_support_iff.mpr
      ⟨{1}, by simp [example2Prefix], by simp [h1]⟩)
    rw [HCLPModel.satisfiesSet_destrict_iff] at hsat
    have hbg := hsat (PrefStmt.le .beta .gamma) (by simp [example2Gamma])
    have hgd := hsat (PrefStmt.lt .gamma .delta) (by simp [example2Gamma])
    simp only [PrefStmt.le_lhs, PrefStmt.le_rhs, PrefStmt.lt_lhs, PrefStmt.lt_rhs] at hbg hgd
    rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff,
      example2Struct.levelLe_singleton_iff] at hbg hgd
    have hnot_bg : ¬ example2Prefix.prec example2Struct .beta .gamma := by
      rw [example2Prefix.prec_iff_not_preceq]
      exact not_not.mpr
        ((example2Prefix.equiv_iff_preceq_and_preceq example2Struct .beta .gamma).mp
          example2Prefix_equiv_bg).2
    have hnot_gd : ¬ example2Prefix.prec example2Struct .gamma .delta := by
      rw [example2Prefix.prec_iff_not_preceq]
      exact not_not.mpr
        ((example2Prefix.equiv_iff_preceq_and_preceq example2Struct .gamma .delta).mp
          example2Prefix_equiv_gd).2
    have hle_bg : ex2Eval c .beta ≤ ex2Eval c .gamma := by
      have h := (hbg.resolve_left hnot_bg).2
      simpa only [example2Struct, HCLPStructure.ofAdd_eval] using h
    have hle_gd : ex2Eval c .gamma ≤ ex2Eval c .delta := by
      have h := (hgd.resolve_left hnot_gd).2
      simpa only [example2Struct, HCLPStructure.ofAdd_eval] using h
    fin_cases c
    · exact hc_ne0 rfl
    · exact hc_ne1 rfl
    · simp [ex2Eval] at hle_bg
    · simp [ex2Eval] at hle_bg
    · simp [ex2Eval] at hle_gd

/-- `{c_3, c_4}` violates `β ≤ γ` (hence `(c_2, c_1, {c_3, c_4})` violates `Γ^(≤)`,
`main.tex:575`). -/
theorem example2_c34_violates : ¬ example2Struct.levelLe {2, 3} .beta .gamma := by
  simp only [example2Struct, HCLPStructure.levelLe_ofAdd_iff]
  have hne : (2 : Fin 5) ≠ 3 := by decide
  simp [Finset.sum_pair hne, ex2Eval]

/-- `{c_4, c_5}` violates `γ ≤ δ` (hence `(c_2, c_1, {c_4, c_5})` violates `Γ^(≤)`,
`main.tex:575`). -/
theorem example2_c45_violates : ¬ example2Struct.levelLe {3, 4} .gamma .delta := by
  simp only [example2Struct, HCLPStructure.levelLe_ofAdd_iff]
  have hne : (3 : Fin 5) ≠ 4 := by decide
  simp [Finset.sum_pair hne, ex2Eval]

/-- `{c_3, c_4, c_5}` violates `β ≤ γ` (`main.tex:575`). -/
theorem example2_c345_violates : ¬ example2Struct.levelLe {2, 3, 4} .beta .gamma := by
  simp only [example2Struct, HCLPStructure.levelLe_ofAdd_iff]
  have h234 : ∑ c ∈ ({2, 3, 4} : Finset (Fin 5)), ex2Eval c .beta = 3 := by decide
  have h234' : ∑ c ∈ ({2, 3, 4} : Finset (Fin 5)), ex2Eval c .gamma = 2 := by decide
  omega

/-- Disjointness of `(c_2, c_1)` and `{c_3, c_5}`. -/
theorem example2_disj_c35 :
    ∀ C₁ ∈ example2Prefix.levels,
      ∀ C₂ ∈ (HCLPModel.singletonLevel ({2, 4} : Finset (Fin 5))).levels, Disjoint C₁ C₂ := by
  intro C₁ hC₁ C₂ hC₂
  rw [HCLPModel.singletonLevel_levels] at hC₂
  rw [List.mem_singleton.mp hC₂]
  simp only [example2Prefix, List.mem_cons, List.not_mem_nil, or_false] at hC₁
  rcases hC₁ with rfl | rfl <;> decide

/-- `(c_2, c_1, {c_3, c_5})` satisfies `Γ^(≤)` (`main.tex:575`). -/
theorem example2_c35_satisfies_destrict :
    (example2Prefix.append (HCLPModel.singletonLevel {2, 4}) example2_disj_c35).SatisfiesSet
      example2Struct (destrict (example2Gamma : Set (PrefStmt Ex2Alt))) := by
  rw [HCLPModel.satisfiesSet_destrict_iff]
  intro φ hφ
  simp only [Finset.mem_coe, example2Gamma, Finset.mem_insert, Finset.mem_singleton] at hφ
  rw [HCLPModel.preceq_append_iff, HCLPModel.preceq_singletonLevel_iff]
  have hne : (2 : Fin 5) ≠ 4 := by decide
  rcases hφ with rfl | rfl | rfl
  · simp only [PrefStmt.le_lhs, PrefStmt.le_rhs]
    exact Or.inl example2Prefix_prec_ab
  · simp only [PrefStmt.le_lhs, PrefStmt.le_rhs]
    refine Or.inr ⟨example2Prefix_equiv_bg, ?_⟩
    simp [example2Struct, HCLPStructure.levelLe_ofAdd_iff, Finset.sum_pair hne, ex2Eval]
  · simp only [PrefStmt.lt_lhs, PrefStmt.lt_rhs]
    refine Or.inr ⟨example2Prefix_equiv_gd, ?_⟩
    simp [example2Struct, HCLPStructure.levelLe_ofAdd_iff, Finset.sum_pair hne, ex2Eval]

/-- `(c_2, c_1, {c_3, c_5})` cannot be extended in `C(3)` to satisfy `Γ` (`main.tex:575`),
making `{c_3, c_5}` a concrete non-degenerate conflicting set for Proposition 4.5. -/
theorem example2_c35_no_extension :
    ∀ (R : HCLPModel (Fin 5))
      (hdisj : ∀ C₁ ∈ (example2Prefix.append (HCLPModel.singletonLevel {2, 4})
        example2_disj_c35).levels, ∀ C₂ ∈ R.levels, Disjoint C₁ C₂),
      ((example2Prefix.append (HCLPModel.singletonLevel {2, 4}) example2_disj_c35).append R
        hdisj).InClass example2Struct 3 →
      ¬ ((example2Prefix.append (HCLPModel.singletonLevel {2, 4}) example2_disj_c35).append R
        hdisj).SatisfiesSet example2Struct (example2Gamma : Set (PrefStmt Ex2Alt)) := by
  intro R hdisj _ hsat
  let H₁ := example2Prefix.append (HCLPModel.singletonLevel {2, 4}) example2_disj_c35
  have hne24 : (2 : Fin 5) ≠ 4 := by decide
  have hH₁_equiv_gd : H₁.equiv example2Struct .gamma .delta := by
    rw [HCLPModel.equiv_append_iff, HCLPModel.equiv_singletonLevel_iff]
    refine ⟨example2Prefix_equiv_gd, ?_⟩
    simp [example2Struct, HCLPStructure.levelEquiv_ofAdd_iff, Finset.sum_pair hne24, ex2Eval]
  have hH₁_not_gd : ¬ H₁.prec example2Struct .gamma .delta := by
    rw [H₁.prec_iff_not_preceq]
    exact not_not.mpr
      ((H₁.equiv_iff_preceq_and_preceq example2Struct .gamma .delta).mp hH₁_equiv_gd).2
  have hR_gd : R.prec example2Struct .gamma .delta := by
    have hgd := (HCLPModel.satisfiesSet_iff _ _ _).mp hsat (PrefStmt.lt .gamma .delta)
      (by simp [example2Gamma])
    rw [HCLPModel.satisfies_lt_iff, H₁.prec_append_iff R hdisj] at hgd
    exact (hgd.resolve_left hH₁_not_gd).2
  have hR_sub : ∀ C ∈ R.levels, C ⊆ ({3} : Finset (Fin 5)) := by
    intro C hC x hx
    have hx_not_H₁ : x ∉ H₁.support := by
      intro hxH₁
      obtain ⟨E, hE, hxE⟩ := H₁.mem_support_iff.mp hxH₁
      exact Finset.disjoint_left.mp (hdisj E hE C hC) hxE hx
    have hH₁_supp : H₁.support = {0, 1, 2, 4} := by
      simp only [H₁, HCLPModel.append_support, HCLPModel.singletonLevel_support]
      ext y
      simp only [HCLPModel.mem_support_iff, example2Prefix, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨C', rfl | rfl, hy⟩ | hy)
        · simp only [Finset.mem_singleton] at hy; simp [hy]
        · simp only [Finset.mem_singleton] at hy; simp [hy]
        · rcases hy with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨{0}, Or.inr rfl, Finset.mem_singleton_self 0⟩
        · exact Or.inl ⟨{1}, Or.inl rfl, Finset.mem_singleton_self 1⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [hH₁_supp] at hx_not_H₁
    fin_cases x <;> simp at hx_not_H₁ ⊢
  have hR_equiv_gd : R.equiv example2Struct .gamma .delta := by
    rw [HCLPModel.equiv_iff_listEquiv, HCLPModel.listEquiv_iff_forall]
    intro C hC
    exact example2Struct.levelEquiv_of_forall_eval_eq fun c hc ↦ by
      have hc3 : c = 3 := Finset.mem_singleton.mp (hR_sub C hC hc)
      subst hc3
      simp [example2Struct, HCLPStructure.ofAdd_eval, ex2Eval]
  exact (R.prec_iff_not_preceq example2Struct .gamma .delta).mp hR_gd
    ((R.equiv_iff_preceq_and_preceq example2Struct .gamma .delta).mp hR_equiv_gd).2

/-- **Example 2 (`main.tex:556-576`)**: the 5-evaluation `C(3)`-PCP instance is
`C(3)`-inconsistent. -/
theorem example2_inconsistent :
    ¬ example2Struct.Consistent 3 (example2Gamma : Set (PrefStmt Ex2Alt)) := by
  intro hcons
  obtain ⟨H', hH'3, hH'sat, hpref⟩ :=
    pref_max_singleton_sequences (by decide : 1 ≤ 3) example2_c2_c1_maximal
      ((example2Struct.consistent_iff 3 _).mpr ((example2Struct.consistent_iff 3 _).mp hcons))
  obtain ⟨tailLevels, hH'eq⟩ := hpref
  let T : HCLPModel (Fin 5) := {
    levels := tailLevels.filter (fun C ↦ decide C.Nonempty)
    pairwise_disjoint := by
      have hpw := H'.pairwise_disjoint
      rw [← hH'eq, List.pairwise_append] at hpw
      exact hpw.2.1.filter _
  }
  have hPT : ∀ C₁ ∈ example2Prefix.levels, ∀ C₂ ∈ T.levels, Disjoint C₁ C₂ := by
    have hpw := H'.pairwise_disjoint
    rw [← hH'eq, List.pairwise_append] at hpw
    intro C₁ hC₁ C₂ hC₂
    exact hpw.2.2 C₁ hC₁ C₂ (List.mem_of_mem_filter hC₂)
  have hT_sub : ∀ C ∈ T.levels, C ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
    intro C hC x hx
    have hdisj0 : Disjoint ({0} : Finset (Fin 5)) C :=
      hPT {0} (by simp [example2Prefix]) C hC
    have hdisj1 : Disjoint ({1} : Finset (Fin 5)) C :=
      hPT {1} (by simp [example2Prefix]) C hC
    have hx0 : x ≠ 0 := fun h0 ↦
      Finset.disjoint_left.mp hdisj0 (by simp [h0]) hx
    have hx1 : x ≠ 1 := fun h1 ↦
      Finset.disjoint_left.mp hdisj1 (by simp [h1]) hx
    fin_cases x <;> simp_all
  have hApp_sat : (example2Prefix.append T hPT).SatisfiesSet example2Struct
      (example2Gamma : Set (PrefStmt Ex2Alt)) := by
    rw [HCLPModel.satisfiesSet_iff]
    intro φ hφ
    have hH'φ := (H'.satisfiesSet_iff example2Struct _).mp hH'sat φ hφ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      ← hH'eq, HCLPModel.listLt_append, HCLPModel.listLe_append] at hH'φ
    rw [HCLPModel.satisfies_iff, HCLPModel.prec_iff_listLt, HCLPModel.preceq_iff_listLe,
      HCLPModel.append_levels, HCLPModel.listLt_append, HCLPModel.listLe_append]
    split_ifs at hH'φ ⊢
    · rcases hH'φ with hlt | ⟨heq, htail⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (HCLPModel.listLt_filter_nonempty example2Struct tailLevels
          φ.lhs φ.rhs).mpr htail⟩
    · rcases hH'φ with hlt | ⟨heq, htail⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, (HCLPModel.listLe_filter_nonempty example2Struct tailLevels
          φ.lhs φ.rhs).mpr htail⟩
  cases hTeq : T.levels with
  | nil =>
    have hgd := (HCLPModel.satisfiesSet_iff _ _ _).mp hApp_sat (PrefStmt.lt .gamma .delta)
      (by simp [example2Gamma])
    rw [HCLPModel.satisfies_lt_iff, HCLPModel.prec_iff_listLt, HCLPModel.append_levels,
      hTeq, List.append_nil, ← example2Prefix.prec_iff_listLt,
      example2Prefix.prec_iff_not_preceq] at hgd
    exact hgd ((example2Prefix.equiv_iff_preceq_and_preceq example2Struct .gamma .delta).mp
      example2Prefix_equiv_gd).2
  | cons C₁ rest =>
    have hC₁_mem : C₁ ∈ T.levels := by rw [hTeq]; exact List.mem_cons_self ..
    have hC₁_ne : C₁.Nonempty := of_decide_eq_true (List.mem_filter.mp hC₁_mem).2
    have hC₁_sub : C₁ ⊆ ({2, 3, 4} : Finset (Fin 5)) := hT_sub C₁ hC₁_mem
    have hC₁_le_bg : example2Struct.levelLe C₁ .beta .gamma := by
      have hbg := (example2Prefix.append T hPT).preceq_of_satisfies example2Struct
        ((HCLPModel.satisfiesSet_iff _ _ _).mp hApp_sat (PrefStmt.le .beta .gamma)
          (by simp [example2Gamma]))
      simp only [PrefStmt.le_lhs, PrefStmt.le_rhs] at hbg
      rw [HCLPModel.preceq_iff_listLe, HCLPModel.append_levels, hTeq, HCLPModel.listLe_append,
        HCLPModel.listLe_cons_iff] at hbg
      have hnot : ¬ HCLPModel.listLt example2Struct example2Prefix.levels .beta .gamma := by
        rw [← example2Prefix.prec_iff_listLt, example2Prefix.prec_iff_not_preceq]
        exact not_not.mpr
          ((example2Prefix.equiv_iff_preceq_and_preceq example2Struct .beta .gamma).mp
            example2Prefix_equiv_bg).2
      rcases hbg with hlt | ⟨_, hlt | ⟨heq, _⟩⟩
      · exact absurd hlt hnot
      · exact (example2Struct.levelLe_iff_lt_or_equiv C₁ .beta .gamma).mpr (Or.inl hlt)
      · exact (example2Struct.levelLe_iff_lt_or_equiv C₁ .beta .gamma).mpr (Or.inr heq)
    have hC₁_le_gd : example2Struct.levelLe C₁ .gamma .delta := by
      have hgd := (example2Prefix.append T hPT).preceq_of_satisfies example2Struct
        ((HCLPModel.satisfiesSet_iff _ _ _).mp hApp_sat (PrefStmt.lt .gamma .delta)
          (by simp [example2Gamma]))
      simp only [PrefStmt.lt_lhs, PrefStmt.lt_rhs] at hgd
      rw [HCLPModel.preceq_iff_listLe, HCLPModel.append_levels, hTeq, HCLPModel.listLe_append,
        HCLPModel.listLe_cons_iff] at hgd
      have hnot : ¬ HCLPModel.listLt example2Struct example2Prefix.levels .gamma .delta := by
        rw [← example2Prefix.prec_iff_listLt, example2Prefix.prec_iff_not_preceq]
        exact not_not.mpr
          ((example2Prefix.equiv_iff_preceq_and_preceq example2Struct .gamma .delta).mp
            example2Prefix_equiv_gd).2
      rcases hgd with hlt | ⟨_, hlt | ⟨heq, _⟩⟩
      · exact absurd hlt hnot
      · exact (example2Struct.levelLe_iff_lt_or_equiv C₁ .gamma .delta).mpr (Or.inl hlt)
      · exact (example2Struct.levelLe_iff_lt_or_equiv C₁ .gamma .delta).mpr (Or.inr heq)
    have hC₁_eq : C₁ = ({2, 4} : Finset (Fin 5)) := by
      have hcases : C₁ = {2} ∨ C₁ = {3} ∨ C₁ = {4} ∨ C₁ = {2, 3} ∨ C₁ = {2, 4} ∨
          C₁ = {3, 4} ∨ C₁ = {2, 3, 4} := by
        have hnot0 : (0 : Fin 5) ∉ C₁ := fun h0 ↦ by
          have := hC₁_sub h0; simp at this
        have hnot1 : (1 : Fin 5) ∉ C₁ := fun h1 ↦ by
          have := hC₁_sub h1; simp at this
        by_cases h2 : (2 : Fin 5) ∈ C₁ <;>
        by_cases h3 : (3 : Fin 5) ∈ C₁ <;>
        by_cases h4 : (4 : Fin 5) ∈ C₁
        · right; right; right; right; right; right
          ext x; fin_cases x <;> simp_all
        · right; right; right; left
          ext x; fin_cases x <;> simp_all
        · right; right; right; right; left
          ext x; fin_cases x <;> simp_all
        · left
          ext x; fin_cases x <;> simp_all
        · right; right; right; right; right; left
          ext x; fin_cases x <;> simp_all
        · right; left
          ext x; fin_cases x <;> simp_all
        · right; right; left
          ext x; fin_cases x <;> simp_all
        · exfalso
          obtain ⟨x, hx⟩ := hC₁_ne
          fin_cases x <;> contradiction
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        simp [example2Struct, ex2Eval] at hC₁_le_bg
      · exfalso
        simp [example2Struct, ex2Eval] at hC₁_le_bg
      · exfalso
        simp [example2Struct, ex2Eval] at hC₁_le_gd
      · exact absurd hC₁_le_bg example2_c34_violates
      · rfl
      · exact absurd hC₁_le_gd example2_c45_violates
      · exact absurd hC₁_le_bg example2_c345_violates
    have hApp_class : (example2Prefix.append T hPT).InClass example2Struct 3 := by
      rw [HCLPModel.inClass_iff_inClassOn, HCLPModel.inClassOn_iff,
        show example2Struct.evals = Finset.univ from HCLPStructure.ofAdd_evals _ _]
      refine ⟨fun C _ ↦ Finset.subset_univ C, fun C hC ↦ ?_⟩
      rw [HCLPModel.append_levels] at hC
      rcases List.mem_append.mp hC with hC | hC
      · exact ((H'.inClass_iff_inClassOn example2Struct 3).mp hH'3).card_le
          (hH'eq ▸ List.mem_append_left _ hC)
      · exact ((H'.inClass_iff_inClassOn example2Struct 3).mp hH'3).card_le
          (hH'eq ▸ List.mem_append_right _ (List.mem_of_mem_filter hC))
    have hH₁_class : (example2Prefix.append (HCLPModel.singletonLevel {2, 4})
        example2_disj_c35).InClass example2Struct 3 := by
      rw [HCLPModel.inClass_iff_inClassOn, HCLPModel.inClassOn_iff,
        show example2Struct.evals = Finset.univ from HCLPStructure.ofAdd_evals _ _]
      refine ⟨fun C _ ↦ Finset.subset_univ C, fun C hC ↦ ?_⟩
      simp only [HCLPModel.append_levels, HCLPModel.singletonLevel_levels, example2Prefix,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;> decide
    have hnot_sub := conf_sets example2_disj_c35 hH₁_class example2_c35_satisfies_destrict
      example2_c35_no_extension hPT hApp_class hApp_sat C₁ hC₁_mem
    exact hnot_sub (hC₁_eq ▸ Finset.Subset.rfl)

/-- Both recursive `PC-check` algorithms return `none` on Example 2 (`main.tex:575`). -/
theorem example2_pcCheck_none (s : ℕ) :
    pcCheck example2Struct example2Gamma 3 s = none := by
  by_contra hne
  have hsome : (pcCheck example2Struct example2Gamma 3 s).isSome = true :=
    Option.isSome_iff_ne_none.mpr hne
  exact example2_inconsistent
    ((pcCheck_isSome_iff_consistent example2Struct example2Gamma (by decide : 1 ≤ 3) s).mp hsome)

end Papers.arxiv_2410_23934
