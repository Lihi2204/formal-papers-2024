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

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2410_23934.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Integer Linear Programming (MILP) Formulation for `C(t)`-PCP

This module formalizes Section 3 of `arXiv:2410.23934` (`main.tex:309-401`):

* The exact subset-sum bounds `m_φ` and `M_φ` (`main.tex:326-334`);
* The MILP formulation (`MILPSolution`, Equations (1)–(9), `main.tex:314-385`) for integral
  evaluations under integer addition;
* The sign-variable equivalences from Equations (3)–(7) (`main.tex:340-366`);
* The lexicographic satisfaction equivalence for Equations (8)–(9) (`main.tex:370-385`);
* The full soundness and completeness theorem (`milp_feasible_iff_consistent`): MILP (1)–(9)
  is feasible if and only if `Γ` is `C(t)`-consistent;
* The extreme-weights linear inequality formulation (`ExtremeWeightsSolution`, Equations
  (10)–(11), `main.tex:388-395`) and its equivalence (`extremeWeights_feasible_iff_consistent`),
  together with the weighted-sum representation of additive HCLP models (`main.tex:270-273`).

## Main definitions

* `Papers.«arxiv-2410.23934».milpLowerBound`: the tight lower bound `m_φ` on level-set
  evaluation differences.
* `Papers.«arxiv-2410.23934».milpUpperBound`: the tight upper bound `M_φ` on level-set
  evaluation differences.
* `Papers.«arxiv-2410.23934».MILPSolution`: a feasible solution `(Y, X, s^<, s^>, s^=)` to
  Equations (1)–(9).
* `Papers.«arxiv-2410.23934».ExtremeWeightsSolution`: a feasible solution `(Y, X)` to
  Equations (1)–(2) and (10)–(11) with weight base `L`.

## Main results

* `Papers.«arxiv-2410.23934».milp_feasible_iff_consistent`: Equations (1)–(9) have a feasible
  solution if and only if `Γ` is `C(t)`-consistent.
* `Papers.«arxiv-2410.23934».extremeWeights_feasible_iff_consistent`: Equations (1)–(2) and
  (10)–(11) have a feasible solution (for `L > 1` with `max(M_φ, -m_φ) ≤ L - 1`) if and only
  if `Γ` is `C(t)`-consistent.
-/

public section

namespace Papers.arxiv_2410_23934

universe u v

/-! ### Padding helpers (independent of finiteness of `I`) -/

section Padding

variable {A : Type u} {I : Type v} {D : Type*} [LinearOrder D]

private theorem listEquiv_append_replicate_empty (S : HCLPStructure A I D)
    (L : List (Finset I)) (k : ℕ) (a b : A) :
    HCLPModel.listEquiv S (L ++ List.replicate k ∅) a b ↔ HCLPModel.listEquiv S L a b := by
  rw [HCLPModel.listEquiv_append]
  have hrep : HCLPModel.listEquiv S (List.replicate k ∅) a b := by
    rw [HCLPModel.listEquiv_iff_forall]
    intro C hC
    rw [(List.mem_replicate.mp hC).2]
    exact S.levelEquiv_empty a b
  exact and_iff_left hrep

private theorem listLt_append_replicate_empty (S : HCLPStructure A I D)
    (L : List (Finset I)) (k : ℕ) (a b : A) :
    HCLPModel.listLt S (L ++ List.replicate k ∅) a b ↔ HCLPModel.listLt S L a b := by
  rw [HCLPModel.listLt_append]
  have hrep : ¬ HCLPModel.listLt S (List.replicate k ∅) a b := by
    induction k with
    | zero => exact HCLPModel.listLt_nil_iff S a b |>.mp
    | succ k ih =>
      rw [List.replicate_succ, HCLPModel.listLt_cons_iff]
      simp [ih]
  simp [hrep]

private theorem listLe_append_replicate_empty (S : HCLPStructure A I D)
    (L : List (Finset I)) (k : ℕ) (a b : A) :
    HCLPModel.listLe S (L ++ List.replicate k ∅) a b ↔ HCLPModel.listLe S L a b := by
  rw [HCLPModel.listLe_iff_lt_or_equiv, HCLPModel.listLe_iff_lt_or_equiv,
    listLt_append_replicate_empty, listEquiv_append_replicate_empty]

end Padding

section MILP

variable {A : Type u} {I : Type v} [Fintype I]

/-- The lower bound `m_φ = ∑_{c ∈ C, c(α_φ) < c(β_φ)} (c(α_φ) - c(β_φ))` (`main.tex:328-329`). -/
def milpLowerBound (eval : I → A → ℤ) (φ : PrefStmt A) : ℤ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ eval c φ.lhs < eval c φ.rhs),
    (eval c φ.lhs - eval c φ.rhs)

/-- The upper bound `M_φ = ∑_{c ∈ C, c(α_φ) > c(β_φ)} (c(α_φ) - c(β_φ))` (`main.tex:332-333`). -/
def milpUpperBound (eval : I → A → ℤ) (φ : PrefStmt A) : ℤ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ eval c φ.rhs < eval c φ.lhs),
    (eval c φ.lhs - eval c φ.rhs)

/-- For every subset `E ⊆ C`, `m_φ ≤ ∑_{c ∈ E} (c(α_φ) - c(β_φ))` (`main.tex:328-329`). -/
theorem milpLowerBound_le_sum (eval : I → A → ℤ) (φ : PrefStmt A) (E : Finset I) :
    milpLowerBound eval φ ≤ ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) := by
  classical
  unfold milpLowerBound
  let negSet := Finset.univ.filter (fun c ↦ eval c φ.lhs < eval c φ.rhs)
  have h1 : ∑ c ∈ negSet, (eval c φ.lhs - eval c φ.rhs) ≤
      ∑ c ∈ E ∩ negSet, (eval c φ.lhs - eval c φ.rhs) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := E) (s₂ := negSet))]
    have hnonpos : ∑ c ∈ negSet \ (E ∩ negSet), (eval c φ.lhs - eval c φ.rhs) ≤ 0 := by
      refine Finset.sum_nonpos fun c hc ↦ ?_
      have hlt : eval c φ.lhs < eval c φ.rhs :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
      linarith
    linarith
  have h2 : ∑ c ∈ E ∩ negSet, (eval c φ.lhs - eval c φ.rhs) ≤
      ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := E) (s₂ := negSet))]
    have hnonneg : 0 ≤ ∑ c ∈ E \ (E ∩ negSet), (eval c φ.lhs - eval c φ.rhs) := by
      refine Finset.sum_nonneg fun c hc ↦ ?_
      have hnot : ¬ (eval c φ.lhs < eval c φ.rhs) := by
        intro hlt
        exact (Finset.mem_sdiff.mp hc).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hc).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩⟩)
      linarith
    linarith
  exact le_trans h1 h2

/-- The lower bound `m_φ` is attained by a subset `E ⊆ C`, proving
`m_φ = min_{E ⊆ C} ∑_{c ∈ E} (c(α_φ) - c(β_φ))` (`main.tex:328-329`). -/
theorem exists_subset_sum_eq_milpLowerBound (eval : I → A → ℤ) (φ : PrefStmt A) :
    ∃ E : Finset I, ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) = milpLowerBound eval φ :=
  ⟨Finset.univ.filter (fun c ↦ eval c φ.lhs < eval c φ.rhs), rfl⟩

/-- For every subset `E ⊆ C`, `∑_{c ∈ E} (c(α_φ) - c(β_φ)) ≤ M_φ` (`main.tex:332-333`). -/
theorem sum_le_milpUpperBound (eval : I → A → ℤ) (φ : PrefStmt A) (E : Finset I) :
    ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) ≤ milpUpperBound eval φ := by
  classical
  unfold milpUpperBound
  let posSet := Finset.univ.filter (fun c ↦ eval c φ.rhs < eval c φ.lhs)
  have h1 : ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) ≤
      ∑ c ∈ E ∩ posSet, (eval c φ.lhs - eval c φ.rhs) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := E) (s₂ := posSet))]
    have hnonpos : ∑ c ∈ E \ (E ∩ posSet), (eval c φ.lhs - eval c φ.rhs) ≤ 0 := by
      refine Finset.sum_nonpos fun c hc ↦ ?_
      have hnot : ¬ (eval c φ.rhs < eval c φ.lhs) := by
        intro hlt
        exact (Finset.mem_sdiff.mp hc).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hc).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩⟩)
      linarith
    linarith
  have h2 : ∑ c ∈ E ∩ posSet, (eval c φ.lhs - eval c φ.rhs) ≤
      ∑ c ∈ posSet, (eval c φ.lhs - eval c φ.rhs) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := E) (s₂ := posSet))]
    have hnonneg : 0 ≤ ∑ c ∈ posSet \ (E ∩ posSet), (eval c φ.lhs - eval c φ.rhs) := by
      refine Finset.sum_nonneg fun c hc ↦ ?_
      have hlt : eval c φ.rhs < eval c φ.lhs :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
      linarith
    linarith
  exact le_trans h1 h2

/-- The upper bound `M_φ` is attained by a subset `E ⊆ C`, proving
`M_φ = max_{E ⊆ C} ∑_{c ∈ E} (c(α_φ) - c(β_φ))` (`main.tex:332-333`). -/
theorem exists_subset_sum_eq_milpUpperBound (eval : I → A → ℤ) (φ : PrefStmt A) :
    ∃ E : Finset I, ∑ c ∈ E, (eval c φ.lhs - eval c φ.rhs) = milpUpperBound eval φ :=
  ⟨Finset.univ.filter (fun c ↦ eval c φ.rhs < eval c φ.lhs), rfl⟩

/-- `m_φ ≤ 0` (taking `E = ∅`). -/
theorem milpLowerBound_nonpos (eval : I → A → ℤ) (φ : PrefStmt A) :
    milpLowerBound eval φ ≤ 0 := by
  simpa using milpLowerBound_le_sum eval φ ∅

/-- `0 ≤ M_φ` (taking `E = ∅`). -/
theorem milpUpperBound_nonneg (eval : I → A → ℤ) (φ : PrefStmt A) :
    0 ≤ milpUpperBound eval φ := by
  simpa using sum_le_milpUpperBound eval φ ∅

/-! ### MILP Formulation (Equations (1)–(9), `main.tex:314-385`) -/

/-- A feasible solution to the MILP formulation (Equations (1)–(9), `main.tex:314-385`) for
`C(t)`-PCP with integral evaluations `eval : I → A → ℤ` and integer addition. -/
structure MILPSolution (eval : I → A → ℤ) (t : ℕ) (Γ : Set (PrefStmt A)) where
  /-- Binary assignment matrix `Y ∈ {0, 1}^{n × n}` (`main.tex:313`). -/
  y : I → Fin (Fintype.card I) → ℤ
  /-- Integrality/Booleanity of `y_{i, j} ∈ {0, 1}`. -/
  y_bool : ∀ i j, y i j = 0 ∨ y i j = 1
  /-- Level-set evaluation difference matrix `X ∈ ℚ^{n × |Γ|}` (`main.tex:321`). -/
  x : Fin (Fintype.card I) → PrefStmt A → ℚ
  /-- Sign indicator `s^{<0}_{j, φ} ∈ {0, 1}` (`main.tex:339`). -/
  sLt : Fin (Fintype.card I) → PrefStmt A → ℤ
  /-- Sign indicator `s^{>0}_{j, φ} ∈ {0, 1}`. -/
  sGt : Fin (Fintype.card I) → PrefStmt A → ℤ
  /-- Sign indicator `s^{=0}_{j, φ} ∈ {0, 1}`. -/
  sEq : Fin (Fintype.card I) → PrefStmt A → ℤ
  /-- Booleanity of `s^{<0}_{j, φ}`. -/
  sLt_bool : ∀ j, ∀ φ ∈ Γ, sLt j φ = 0 ∨ sLt j φ = 1
  /-- Booleanity of `s^{>0}_{j, φ}`. -/
  sGt_bool : ∀ j, ∀ φ ∈ Γ, sGt j φ = 0 ∨ sGt j φ = 1
  /-- Booleanity of `s^{=0}_{j, φ}`. -/
  sEq_bool : ∀ j, ∀ φ ∈ Γ, sEq j φ = 0 ∨ sEq j φ = 1
  /-- Equation (1a) (`main.tex:315`): each evaluation belongs to at most one level set. -/
  eq1_row : ∀ i : I, ∑ j : Fin (Fintype.card I), y i j ≤ 1
  /-- Equation (1b) (`main.tex:316`): each level set has cardinality at most `t`. -/
  eq1_col : ∀ j : Fin (Fintype.card I), ∑ i : I, y i j ≤ (t : ℤ)
  /-- Equation (2) (`main.tex:323`): definition of `x_{j, φ}`. -/
  eq2 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    ∑ i : I, (y i j : ℚ) * ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ)) = x j φ
  /-- Equation (3) (`main.tex:343`): exactly one sign indicator equals `1`. -/
  eq3 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ, sLt j φ + sGt j φ + sEq j φ = 1
  /-- Equation (4) (`main.tex:350`): `s^{<0}_{j, φ} = 1 → x_{j, φ} ≤ -1`. -/
  eq4 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    x j φ + (sLt j φ : ℚ) * ((milpUpperBound eval φ : ℚ) + 1) ≤ (milpUpperBound eval φ : ℚ)
  /-- Equation (5) (`main.tex:355`): `s^{>0}_{j, φ} = 1 → x_{j, φ} ≥ 1`. -/
  eq5 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    (milpLowerBound eval φ : ℚ) ≤ x j φ + (sGt j φ : ℚ) * ((milpLowerBound eval φ : ℚ) - 1)
  /-- Equation (6) (`main.tex:360`): `s^{=0}_{j, φ} = 1 → x_{j, φ} ≥ 0`. -/
  eq6 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    0 ≤ x j φ - (1 - (sEq j φ : ℚ)) * (milpLowerBound eval φ : ℚ)
  /-- Equation (7) (`main.tex:363`): `s^{=0}_{j, φ} = 1 → x_{j, φ} ≤ 0`. -/
  eq7 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    x j φ - (1 - (sEq j φ : ℚ)) * (milpUpperBound eval φ : ℚ) ≤ 0
  /-- Equation (8) (`main.tex:379`): non-strict satisfaction of `Γ^(≤)`. -/
  eq8 : ∀ i : Fin (Fintype.card I), ∀ φ ∈ Γ,
    sGt i φ ≤ ∑ j ∈ Finset.univ.filter (· < i), sLt j φ
  /-- Equation (9) (`main.tex:384`): strict satisfaction of `Γ ∩ L_<^A`. -/
  eq9 : ∀ φ ∈ Γ, φ.isStrict = true → 1 ≤ ∑ j : Fin (Fintype.card I), sLt j φ

namespace MILPSolution

variable {eval : I → A → ℤ} {t : ℕ} {Γ : Set (PrefStmt A)}

/-- The `j`-th level set extracted from the binary assignment matrix `Y`. -/
def levelSet (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I)) : Finset I :=
  Finset.univ.filter (fun i ↦ sol.y i j = 1)

/-- Each `x_{j, φ}` equals the integer difference sum over the `j`-th level set. -/
theorem x_eq_levelSum (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    sol.x j φ = ((∑ i ∈ sol.levelSet j, (eval i φ.lhs - eval i φ.rhs) : ℤ) : ℚ) := by
  rw [← sol.eq2 j φ hφ, Int.cast_sum, levelSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases sol.y_bool i j with hy | hy <;> simp [hy]

private theorem sign_trichotomy (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    (sol.sLt j φ = 1 ∧ sol.sGt j φ = 0 ∧ sol.sEq j φ = 0 ∧ sol.x j φ < 0) ∨
    (sol.sLt j φ = 0 ∧ sol.sGt j φ = 1 ∧ sol.sEq j φ = 0 ∧ 0 < sol.x j φ) ∨
    (sol.sLt j φ = 0 ∧ sol.sGt j φ = 0 ∧ sol.sEq j φ = 1 ∧ sol.x j φ = 0) := by
  have h3 := sol.eq3 j φ hφ
  have h4 := sol.eq4 j φ hφ
  have h5 := sol.eq5 j φ hφ
  have h6 := sol.eq6 j φ hφ
  have h7 := sol.eq7 j φ hφ
  rcases sol.sLt_bool j φ hφ with hLt | hLt <;>
    rcases sol.sGt_bool j φ hφ with hGt | hGt <;>
    rcases sol.sEq_bool j φ hφ with hEq | hEq
  all_goals try omega
  · simp only [hEq, Int.cast_one, sub_self, zero_mul, sub_zero] at h6 h7
    exact Or.inr (Or.inr ⟨hLt, hGt, hEq, by linarith⟩)
  · simp only [hGt, Int.cast_one, one_mul] at h5
    exact Or.inr (Or.inl ⟨hLt, hGt, hEq, by linarith⟩)
  · simp only [hLt, Int.cast_one, one_mul] at h4
    exact Or.inl ⟨hLt, hGt, hEq, by linarith⟩

/-- Sign equivalence from Equations (3)–(7) (`main.tex:340-366`):
`s^{<0}_{j, φ} = 1 ↔ x_{j, φ} < 0`. -/
theorem sLt_eq_one_iff (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    sol.sLt j φ = 1 ↔ sol.x j φ < 0 := by
  rcases sol.sign_trichotomy j hφ with ⟨h1, _, _, hx⟩ | ⟨h1, _, _, hx⟩ | ⟨h1, _, _, hx⟩
  · exact ⟨fun _ ↦ hx, fun _ ↦ h1⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩

/-- Sign equivalence from Equations (3)–(7) (`main.tex:340-366`):
`s^{>0}_{j, φ} = 1 ↔ x_{j, φ} > 0`. -/
theorem sGt_eq_one_iff (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    sol.sGt j φ = 1 ↔ 0 < sol.x j φ := by
  rcases sol.sign_trichotomy j hφ with ⟨_, h2, _, hx⟩ | ⟨_, h2, _, hx⟩ | ⟨_, h2, _, hx⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ hx, fun _ ↦ h2⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩

/-- Sign equivalence from Equations (3)–(7) (`main.tex:340-366`):
`s^{=0}_{j, φ} = 1 ↔ x_{j, φ} = 0`. -/
theorem sEq_eq_one_iff (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    sol.sEq j φ = 1 ↔ sol.x j φ = 0 := by
  rcases sol.sign_trichotomy j hφ with ⟨_, _, h3, hx⟩ | ⟨_, _, h3, hx⟩ | ⟨_, _, h3, hx⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ hx, fun _ ↦ h3⟩

/-- The extracted level sets are pairwise disjoint (from Equation (1a)). -/
theorem levelSet_disjoint (sol : MILPSolution eval t Γ) {j₁ j₂ : Fin (Fintype.card I)}
    (hne : j₁ ≠ j₂) : Disjoint (sol.levelSet j₁) (sol.levelSet j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have hy₁ : sol.y i j₁ = 1 := (Finset.mem_filter.mp hi₁).2
  have hy₂ : sol.y i j₂ = 1 := (Finset.mem_filter.mp hi₂).2
  have hnonneg : ∀ j : Fin (Fintype.card I), 0 ≤ sol.y i j := fun j ↦ by
    rcases sol.y_bool i j with h | h <;> omega
  have hpair : ({j₁, j₂} : Finset (Fin (Fintype.card I))) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun j _ _ ↦ hnonneg j)
  rw [Finset.sum_pair hne, hy₁, hy₂] at hsum
  have hrow := sol.eq1_row i
  omega

/-- Each extracted level set has cardinality at most `t` (from Equation (1b)). -/
theorem card_levelSet_le (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I)) :
    (sol.levelSet j).card ≤ t := by
  have hcard : ((sol.levelSet j).card : ℤ) = ∑ i : I, sol.y i j := by
    rw [levelSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases sol.y_bool i j with hy | hy <;> simp [hy]
  have hcol := sol.eq1_col j
  omega

/-- The HCLP model induced by a feasible MILP solution. -/
def toModel (sol : MILPSolution eval t Γ) : HCLPModel I where
  levels := List.ofFn sol.levelSet
  pairwise_disjoint := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact sol.levelSet_disjoint (Fin.ne_of_val_ne (Nat.ne_of_lt hab))

/-- The model induced by `sol` belongs to `C(t)`. -/
theorem toModel_inClass (sol : MILPSolution eval t Γ) :
    sol.toModel.InClass (HCLPStructure.ofAdd Finset.univ eval) t := by
  rw [HCLPModel.inClass_iff_inClassOn, HCLPModel.inClassOn_iff, HCLPStructure.ofAdd_evals]
  refine ⟨fun C _ ↦ Finset.subset_univ C, fun C hC ↦ ?_⟩
  have hC' : C ∈ List.ofFn sol.levelSet := hC
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hC'
  exact sol.card_levelSet_le j

private theorem levelLt_iff_sLt (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    (HCLPStructure.ofAdd Finset.univ eval).levelLt (sol.levelSet j) φ.lhs φ.rhs ↔
      sol.sLt j φ = 1 := by
  rw [HCLPStructure.levelLt_ofAdd_iff, sol.sLt_eq_one_iff j hφ, sol.x_eq_levelSum j hφ,
    Finset.sum_sub_distrib]
  exact_mod_cast (sub_neg (a := ∑ i ∈ sol.levelSet j, eval i φ.lhs)
    (b := ∑ i ∈ sol.levelSet j, eval i φ.rhs)).symm

private theorem levelEquiv_iff_sEq (sol : MILPSolution eval t Γ) (j : Fin (Fintype.card I))
    {φ : PrefStmt A} (hφ : φ ∈ Γ) :
    (HCLPStructure.ofAdd Finset.univ eval).levelEquiv (sol.levelSet j) φ.lhs φ.rhs ↔
      sol.sEq j φ = 1 := by
  rw [HCLPStructure.levelEquiv_ofAdd_iff, sol.sEq_eq_one_iff j hφ, sol.x_eq_levelSum j hφ,
    Finset.sum_sub_distrib]
  exact_mod_cast (sub_eq_zero (a := ∑ i ∈ sol.levelSet j, eval i φ.lhs)
    (b := ∑ i ∈ sol.levelSet j, eval i φ.rhs)).symm

/-- Equation (8) (`main.tex:379`) is equivalent to Conditions (I') ∨ (II') (`main.tex:371-375`)
for any triple of Boolean sign sequences satisfying Equation (3). -/
theorem eq8_iff_lex {n : ℕ} (sLt sGt sEq : Fin n → ℤ)
    (hLtB : ∀ j, sLt j = 0 ∨ sLt j = 1) (hGtB : ∀ j, sGt j = 0 ∨ sGt j = 1)
    (hEqB : ∀ j, sEq j = 0 ∨ sEq j = 1) (hsum : ∀ j, sLt j + sGt j + sEq j = 1) :
    (∀ i : Fin n, sGt i ≤ ∑ j ∈ Finset.univ.filter (· < i), sLt j) ↔
      (∀ i : Fin n, sEq i = 1) ∨
      (∃ i : Fin n, sLt i = 1 ∧ ∀ j : Fin n, j < i → sEq j = 1) := by
  have hLt_nonneg : ∀ j, 0 ≤ sLt j := fun j ↦ by rcases hLtB j with h | h <;> omega
  constructor
  · intro heq8
    by_cases hex : ∃ i : Fin n, sLt i = 1
    · right
      let S := Finset.univ.filter (fun i : Fin n ↦ sLt i = 1)
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := S.min' hSne
      have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
      refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, fun j hj ↦ ?_⟩
      have hLt_zero : ∀ k : Fin n, k < i₀ → sLt k = 0 := by
        intro k hk
        rcases hLtB k with h0 | h1
        · exact h0
        · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
          exact absurd (Finset.min'_le S k hkS) (not_le_of_gt hk)
      have hsum_zero : ∑ k ∈ Finset.univ.filter (· < j), sLt k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ hLt_zero k (lt_trans (Finset.mem_filter.mp hk).2 hj)
      have hGt_le := heq8 j
      rw [hsum_zero] at hGt_le
      have hLtj := hLt_zero j hj
      have hGtB_j := hGtB j
      have hEqB_j := hEqB j
      have hsum_j := hsum j
      omega
    · left
      push Not at hex
      intro i
      have hLt_zero : ∀ k : Fin n, sLt k = 0 := fun k ↦ by
        rcases hLtB k with h0 | h1
        · exact h0
        · exact absurd h1 (hex k)
      have hsum_zero : ∑ k ∈ Finset.univ.filter (· < i), sLt k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hLt_zero k
      have hGt_le := heq8 i
      rw [hsum_zero] at hGt_le
      have hLti := hLt_zero i
      have hGtB_i := hGtB i
      have hEqB_i := hEqB i
      have hsum_i := hsum i
      omega
  · rintro (hAllEq | ⟨i₀, hi₀Lt, hprev⟩) i
    · have hsum_i := hsum i
      have hLtB_i := hLtB i
      have hGtB_i := hGtB i
      have hEqi := hAllEq i
      have hGti : sGt i = 0 := by omega
      rw [hGti]
      exact Finset.sum_nonneg fun j _ ↦ hLt_nonneg j
    · by_cases hi : i₀ < i
      · have hmem : i₀ ∈ Finset.univ.filter (· < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi⟩
        have hle : sLt i₀ ≤ ∑ j ∈ Finset.univ.filter (· < i), sLt j :=
          Finset.single_le_sum (fun j _ ↦ hLt_nonneg j) hmem
        have hGtB_i := hGtB i
        omega
      · rcases eq_or_lt_of_le (not_lt.mp hi) with heqi | hlt
        · subst heqi
          have hsum_i := hsum i
          have hGtB_i := hGtB i
          have hEqB_i := hEqB i
          have hGti : sGt i = 0 := by omega
          rw [hGti]
          exact Finset.sum_nonneg fun j _ ↦ hLt_nonneg j
        · have hEqi := hprev i hlt
          have hsum_i := hsum i
          have hLtB_i := hLtB i
          have hGtB_i := hGtB i
          have hGti : sGt i = 0 := by omega
          rw [hGti]
          exact Finset.sum_nonneg fun j _ ↦ hLt_nonneg j

/-- The model extracted from any feasible MILP solution satisfies `Γ`. -/
theorem toModel_satisfiesSet (sol : MILPSolution eval t Γ) :
    sol.toModel.SatisfiesSet (HCLPStructure.ofAdd Finset.univ eval) Γ := by
  rw [HCLPModel.satisfiesSet_iff]
  intro φ hφ
  have hlex := (eq8_iff_lex (fun j ↦ sol.sLt j φ) (fun j ↦ sol.sGt j φ) (fun j ↦ sol.sEq j φ)
    (fun j ↦ sol.sLt_bool j φ hφ) (fun j ↦ sol.sGt_bool j φ hφ)
    (fun j ↦ sol.sEq_bool j φ hφ) (fun j ↦ sol.eq3 j φ hφ)).mp (fun i ↦ sol.eq8 i φ hφ)
  have hget : ∀ (k : Fin sol.toModel.levels.length),
      sol.toModel.levels[k] = sol.levelSet ⟨k.val, by simpa [toModel] using k.isLt⟩ := fun k ↦ by
    change (List.ofFn sol.levelSet)[k.val]'(k.isLt) = _
    exact List.getElem_ofFn (h := k.isLt)
  have hprec_iff : sol.toModel.prec (HCLPStructure.ofAdd Finset.univ eval) φ.lhs φ.rhs ↔
      ∃ i : Fin (Fintype.card I), sol.sLt i φ = 1 ∧ ∀ j : Fin (Fintype.card I), j < i →
        sol.sEq j φ = 1 := by
    rw [HCLPModel.prec_iff_listLt, HCLPModel.listLt_iff_indexed]
    constructor
    · rintro ⟨i, hlt, hprev⟩
      let i' : Fin (Fintype.card I) := ⟨i.val, by simpa [toModel] using i.isLt⟩
      refine ⟨i', (sol.levelLt_iff_sLt i' hφ).mp (hget i ▸ hlt), fun j hj ↦ ?_⟩
      let j₀ : Fin sol.toModel.levels.length := ⟨j.val, by simp [toModel]⟩
      exact (sol.levelEquiv_iff_sEq j hφ).mp (hget j₀ ▸ hprev j₀ hj)
    · rintro ⟨i, hlt, hprev⟩
      let i₀ : Fin sol.toModel.levels.length := ⟨i.val, by simp [toModel]⟩
      refine ⟨i₀, (hget i₀).symm ▸ (sol.levelLt_iff_sLt i hφ).mpr hlt, fun j hj ↦ ?_⟩
      let j' : Fin (Fintype.card I) := ⟨j.val, by simpa [toModel] using j.isLt⟩
      exact (hget j).symm ▸ (sol.levelEquiv_iff_sEq j' hφ).mpr (hprev j' hj)
  have hequiv_iff : sol.toModel.equiv (HCLPStructure.ofAdd Finset.univ eval) φ.lhs φ.rhs ↔
      ∀ i : Fin (Fintype.card I), sol.sEq i φ = 1 := by
    rw [HCLPModel.equiv_iff_listEquiv, HCLPModel.listEquiv_iff_indexed]
    constructor
    · intro h i
      let i₀ : Fin sol.toModel.levels.length := ⟨i.val, by simp [toModel]⟩
      exact (sol.levelEquiv_iff_sEq i hφ).mp (hget i₀ ▸ h i₀)
    · intro h i
      let i' : Fin (Fintype.card I) := ⟨i.val, by simpa [toModel] using i.isLt⟩
      exact (hget i).symm ▸ (sol.levelEquiv_iff_sEq i' hφ).mpr (h i')
  rw [HCLPModel.satisfies_iff]
  cases hstrict : φ.isStrict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [HCLPModel.preceq_iff_prec_or_equiv, hprec_iff, hequiv_iff]
    exact hlex.symm
  · simp only [↓reduceIte]
    rw [hprec_iff]
    rcases hlex with hAllEq | hStrict
    · exfalso
      have hLt_zero : ∀ j : Fin (Fintype.card I), sol.sLt j φ = 0 := fun j ↦ by
        have h3 := sol.eq3 j φ hφ
        have hEqj := hAllEq j
        have hLtB := sol.sLt_bool j φ hφ
        have hGtB := sol.sGt_bool j φ hφ
        omega
      have h9 := sol.eq9 φ hφ hstrict
      simp [hLt_zero] at h9
    · exact hStrict

end MILPSolution

/-- Helper: a list of pairwise disjoint nonempty `Finset I` has length at most `Fintype.card I`. -/
private theorem length_le_card_of_pairwise_disjoint_nonempty (L : List (Finset I))
    (hdisj : L.Pairwise Disjoint) (hne : ∀ C ∈ L, C.Nonempty) :
    L.length ≤ Fintype.card I := by
  classical
  have hcard_fold : L.length ≤ (L.foldr (· ∪ ·) (∅ : Finset I)).card := by
    induction L with
    | nil => simp
    | cons C rest ih =>
      rw [List.pairwise_cons] at hdisj
      have hCne : 1 ≤ C.card := Finset.one_le_card.mpr (hne C (List.mem_cons_self ..))
      have hdisj_fold : Disjoint C (rest.foldr (· ∪ ·) (∅ : Finset I)) := by
        rw [Finset.disjoint_left]
        intro x hxC hxF
        have hex : ∀ r : List (Finset I), x ∈ r.foldr (· ∪ ·) (∅ : Finset I) →
            ∃ D ∈ r, x ∈ D := by
          intro r
          induction r with
          | nil => simp
          | cons D r' ih2 =>
            intro hx
            rcases Finset.mem_union.mp hx with h | h
            · exact ⟨D, List.mem_cons_self .., h⟩
            · obtain ⟨E, hE, hxE⟩ := ih2 h
              exact ⟨E, List.mem_cons_of_mem _ hE, hxE⟩
        obtain ⟨D, hD, hxD⟩ := hex rest hxF
        exact Finset.disjoint_left.mp (hdisj.1 D hD) hxC hxD
      have hih := ih hdisj.2 fun D hD ↦ hne D (List.mem_cons_of_mem _ hD)
      simp only [List.foldr_cons, List.length_cons]
      rw [Finset.card_union_of_disjoint hdisj_fold]
      omega
  exact hcard_fold.trans (Finset.card_le_univ _)

/-- **Main MILP Equivalence Theorem** (Section 3, Equations (1)–(9), `main.tex:309-387`):
For an HCLP structure with integral evaluations `eval : I → A → ℤ` and integer addition,
the MILP system (1)–(9) has a feasible solution if and only if `Γ` is `C(t)`-consistent. -/
theorem milp_feasible_iff_consistent (eval : I → A → ℤ) (t : ℕ) (Γ : Set (PrefStmt A)) :
    Nonempty (MILPSolution eval t Γ) ↔
      (HCLPStructure.ofAdd (Finset.univ : Finset I) eval).Consistent t Γ := by
  classical
  let S := HCLPStructure.ofAdd (Finset.univ : Finset I) eval
  constructor
  · rintro ⟨sol⟩
    exact (S.consistent_iff t Γ).mpr ⟨sol.toModel, sol.toModel_inClass, sol.toModel_satisfiesSet⟩
  · intro hcons
    obtain ⟨H, hHclass, hHsat⟩ := (S.consistent_iff t Γ).mp hcons
    have hHclassOn : H.InClassOn Finset.univ t := by
      simpa [S, HCLPModel.inClass_iff_inClassOn] using hHclass
    let H' := H.removeEmpty
    have hH'class : H'.InClassOn Finset.univ t := H.removeEmpty_inClassOn hHclassOn
    have hH'sat : H'.SatisfiesSet S Γ := (H.satisfiesSet_removeEmpty_iff S Γ).mpr hHsat
    have hlen : H'.levels.length ≤ Fintype.card I :=
      length_le_card_of_pairwise_disjoint_nonempty H'.levels H'.pairwise_disjoint
        (fun C hC ↦ H.removeEmpty_nonempty hC)
    let pad := Fintype.card I - H'.levels.length
    let L : List (Finset I) := H'.levels ++ List.replicate pad ∅
    have hLlen : L.length = Fintype.card I := by
      simp only [L, List.length_append, List.length_replicate, pad]
      omega
    let C : Fin (Fintype.card I) → Finset I := fun j ↦ L[j.val]'(by rw [hLlen]; exact j.isLt)
    have hCdisj : ∀ j₁ j₂ : Fin (Fintype.card I), j₁ ≠ j₂ → Disjoint (C j₁) (C j₂) := by
      have hLdisj : L.Pairwise Disjoint := by
        refine List.pairwise_append.mpr ⟨H'.pairwise_disjoint, ?_, ?_⟩
        · rw [List.pairwise_replicate]
          exact Or.inr (Finset.disjoint_empty_left ∅)
        · intro C₁ _ C₂ hC₂
          rw [(List.mem_replicate.mp hC₂).2]
          exact Finset.disjoint_empty_right C₁
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hLdisj) j₁.val j₂.val
          (by rw [hLlen]; exact j₁.isLt) (by rw [hLlen]; exact j₂.isLt) hlt
      · exact ((List.pairwise_iff_getElem.mp hLdisj) j₂.val j₁.val
          (by rw [hLlen]; exact j₂.isLt) (by rw [hLlen]; exact j₁.isLt) hgt).symm
    have hCcard : ∀ j : Fin (Fintype.card I), (C j).card ≤ t := by
      intro j
      have hmem : C j ∈ L := List.getElem_mem (by rw [hLlen]; exact j.isLt)
      rcases List.mem_append.mp hmem with hmem' | hmem'
      · exact hH'class.card_le hmem'
      · rw [(List.mem_replicate.mp hmem').2]
        simp
    let y : I → Fin (Fintype.card I) → ℤ := fun i j ↦ if i ∈ C j then 1 else 0
    let d : Fin (Fintype.card I) → PrefStmt A → ℤ :=
      fun j φ ↦ ∑ i ∈ C j, (eval i φ.lhs - eval i φ.rhs)
    let x : Fin (Fintype.card I) → PrefStmt A → ℚ := fun j φ ↦ (d j φ : ℚ)
    let sLt : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if d j φ < 0 then 1 else 0
    let sGt : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if 0 < d j φ then 1 else 0
    let sEq : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if d j φ = 0 then 1 else 0
    have hy_bool : ∀ i j, y i j = 0 ∨ y i j = 1 := fun i j ↦ by
      dsimp only [y]; split_ifs <;> simp
    have hsLt_bool : ∀ j, ∀ φ ∈ Γ, sLt j φ = 0 ∨ sLt j φ = 1 := fun j φ _ ↦ by
      dsimp only [sLt]; split_ifs <;> simp
    have hsGt_bool : ∀ j, ∀ φ ∈ Γ, sGt j φ = 0 ∨ sGt j φ = 1 := fun j φ _ ↦ by
      dsimp only [sGt]; split_ifs <;> simp
    have hsEq_bool : ∀ j, ∀ φ ∈ Γ, sEq j φ = 0 ∨ sEq j φ = 1 := fun j φ _ ↦ by
      dsimp only [sEq]; split_ifs <;> simp
    have heq3 : ∀ j, ∀ φ ∈ Γ, sLt j φ + sGt j φ + sEq j φ = 1 := fun j φ _ ↦ by
      dsimp only [sLt, sGt, sEq]
      rcases lt_trichotomy (d j φ) 0 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]
    refine ⟨{
      y := y
      y_bool := hy_bool
      x := x
      sLt := sLt
      sGt := sGt
      sEq := sEq
      sLt_bool := hsLt_bool
      sGt_bool := hsGt_bool
      sEq_bool := hsEq_bool
      eq1_row := fun i ↦ by
        by_cases hex : ∃ j : Fin (Fintype.card I), i ∈ C j
        · obtain ⟨j₀, hj₀⟩ := hex
          have hzero : ∀ j : Fin (Fintype.card I), j ≠ j₀ → y i j = 0 := fun j hne ↦ by
            have hni : i ∉ C j := fun hij ↦
              Finset.disjoint_left.mp (hCdisj j₀ j hne.symm) hj₀ hij
            simp [y, hni]
          rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ hzero j hne) (by simp)]
          simp [y, hj₀]
        · push Not at hex
          have hzero : ∀ j : Fin (Fintype.card I), y i j = 0 := fun j ↦ by simp [y, hex j]
          simp [hzero]
      eq1_col := fun j ↦ by
        have hsum : ∑ i : I, y i j = ((C j).card : ℤ) := by
          dsimp only [y]
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun i ↦ i ∈ C j) = C j := by ext i; simp
          rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        exact_mod_cast hCcard j
      eq2 := fun j φ _ ↦ by
        dsimp only [x, d, y]
        rw [Int.cast_sum]
        have hflt : Finset.univ.filter (fun i ↦ i ∈ C j) = C j := by ext i; simp
        calc
          ∑ i : I, ((if i ∈ C j then (1 : ℤ) else 0 : ℤ) : ℚ) *
              ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ))
            = ∑ i : I, if i ∈ C j then ((eval i φ.lhs - eval i φ.rhs : ℤ) : ℚ) else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs <;> simp
          _ = ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ C j),
                ((eval i φ.lhs - eval i φ.rhs : ℤ) : ℚ) := by
                rw [Finset.sum_filter]
          _ = ∑ i ∈ C j, ((eval i φ.lhs - eval i φ.rhs : ℤ) : ℚ) := by rw [hflt]
      eq3 := heq3
      eq4 := fun j φ _ ↦ by
        have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (C j)
        dsimp only [x, sLt]
        split_ifs with hlt
        · have hd : d j φ ≤ -1 := by omega
          have hdq : (d j φ : ℚ) ≤ -1 := by exact_mod_cast hd
          simp only [Int.cast_one, one_mul]
          linarith
        · have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
          simp only [Int.cast_zero, zero_mul, add_zero]
          linarith
      eq5 := fun j φ _ ↦ by
        have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (C j)
        dsimp only [x, sGt]
        split_ifs with hgt
        · have hd : 1 ≤ d j φ := by omega
          have hdq : (1 : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hd
          simp only [Int.cast_one, one_mul]
          linarith
        · have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
          simp only [Int.cast_zero, zero_mul, add_zero]
          linarith
      eq6 := fun j φ _ ↦ by
        have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (C j)
        dsimp only [x, sEq]
        split_ifs with heq
        · simp [heq]
        · have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
          simp only [Int.cast_zero, sub_zero, one_mul]
          linarith
      eq7 := fun j φ _ ↦ by
        have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (C j)
        dsimp only [x, sEq]
        split_ifs with heq
        · simp [heq]
        · have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
          simp only [Int.cast_zero, sub_zero, one_mul]
          linarith
      eq8 := fun i φ hφ ↦ by
        have hpre : H'.preceq S φ.lhs φ.rhs :=
          H'.preceq_of_satisfies S ((H'.satisfiesSet_iff S Γ).mp hH'sat φ hφ)
        have hLle : HCLPModel.listLe S L φ.lhs φ.rhs :=
          (listLe_append_replicate_empty S H'.levels pad φ.lhs φ.rhs).mpr
            ((H'.preceq_iff_listLe S φ.lhs φ.rhs).mp hpre)
        have hlex : (∀ k : Fin (Fintype.card I), sEq k φ = 1) ∨
            (∃ k : Fin (Fintype.card I), sLt k φ = 1 ∧
              ∀ j : Fin (Fintype.card I), j < k → sEq j φ = 1) := by
          rcases (HCLPModel.listLe_iff_lt_or_equiv S L φ.lhs φ.rhs).mp hLle with hLt | hEq
          · right
            obtain ⟨k, hkLt, hkPrev⟩ := (HCLPModel.listLt_iff_indexed S L φ.lhs φ.rhs).mp hLt
            let k' : Fin (Fintype.card I) := ⟨k.val, by rw [← hLlen]; exact k.isLt⟩
            refine ⟨k', ?_, fun j hj ↦ ?_⟩
            · have : ∑ i ∈ C k', eval i φ.lhs < ∑ i ∈ C k', eval i φ.rhs :=
                (HCLPStructure.levelLt_ofAdd_iff Finset.univ eval (C k') φ.lhs φ.rhs).mp hkLt
              have hdk : d k' φ < 0 := by
                dsimp only [d]; rw [Finset.sum_sub_distrib]; omega
              simp [sLt, hdk]
            · have : ∑ i ∈ C j, eval i φ.lhs = ∑ i ∈ C j, eval i φ.rhs :=
                (HCLPStructure.levelEquiv_ofAdd_iff Finset.univ eval (C j) φ.lhs φ.rhs).mp
                  (hkPrev ⟨j.val, by rw [hLlen]; exact j.isLt⟩ hj)
              have hdj : d j φ = 0 := by
                dsimp only [d]; rw [Finset.sum_sub_distrib]; omega
              simp [sEq, hdj]
          · left
            have hAll := (HCLPModel.listEquiv_iff_indexed S L φ.lhs φ.rhs).mp hEq
            intro k
            have : ∑ i ∈ C k, eval i φ.lhs = ∑ i ∈ C k, eval i φ.rhs :=
              (HCLPStructure.levelEquiv_ofAdd_iff Finset.univ eval (C k) φ.lhs φ.rhs).mp
                (hAll ⟨k.val, by rw [hLlen]; exact k.isLt⟩)
            have hdk : d k φ = 0 := by
              dsimp only [d]; rw [Finset.sum_sub_distrib]; omega
            simp [sEq, hdk]
        exact (MILPSolution.eq8_iff_lex (fun j ↦ sLt j φ) (fun j ↦ sGt j φ) (fun j ↦ sEq j φ)
          (fun j ↦ hsLt_bool j φ hφ) (fun j ↦ hsGt_bool j φ hφ)
          (fun j ↦ hsEq_bool j φ hφ) (fun j ↦ heq3 j φ hφ)).mpr hlex i
      eq9 := fun φ hφ hstrict ↦ by
        have hsat := (H'.satisfiesSet_iff S Γ).mp hH'sat φ hφ
        rw [HCLPModel.satisfies_iff] at hsat
        simp only [hstrict, ↓reduceIte] at hsat
        have hLlt : HCLPModel.listLt S L φ.lhs φ.rhs :=
          (listLt_append_replicate_empty S H'.levels pad φ.lhs φ.rhs).mpr
            ((H'.prec_iff_listLt S φ.lhs φ.rhs).mp hsat)
        obtain ⟨k, hkLt, _⟩ := (HCLPModel.listLt_iff_indexed S L φ.lhs φ.rhs).mp hLlt
        let k' : Fin (Fintype.card I) := ⟨k.val, by rw [← hLlen]; exact k.isLt⟩
        have hlt_sum : ∑ i ∈ C k', eval i φ.lhs < ∑ i ∈ C k', eval i φ.rhs :=
          (HCLPStructure.levelLt_ofAdd_iff Finset.univ eval (C k') φ.lhs φ.rhs).mp hkLt
        have hdk : d k' φ < 0 := by
          dsimp only [d]; rw [Finset.sum_sub_distrib]; omega
        have hsLt_k' : sLt k' φ = 1 := by simp [sLt, hdk]
        have hnonneg : ∀ j : Fin (Fintype.card I), 0 ≤ sLt j φ := fun j ↦ by
          dsimp only [sLt]; split_ifs <;> omega
        calc
          (1 : ℤ) = sLt k' φ := hsLt_k'.symm
          _ ≤ ∑ j : Fin (Fintype.card I), sLt j φ :=
            Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k')
    }⟩

/-! ### Extreme-Weights Linear Inequality Formulation (Equations (10)–(11), `main.tex:388-395`) -/

/-- A feasible solution to Equations (1)–(2) and the extreme-weights inequalities (10)–(11)
(`main.tex:388-395`) with base parameter `L : ℚ`. -/
structure ExtremeWeightsSolution (eval : I → A → ℤ) (t : ℕ) (Γ : Set (PrefStmt A)) (L : ℚ) where
  /-- Binary assignment matrix `Y ∈ {0, 1}^{n × n}`. -/
  y : I → Fin (Fintype.card I) → ℤ
  /-- Booleanity of `y_{i, j} ∈ {0, 1}`. -/
  y_bool : ∀ i j, y i j = 0 ∨ y i j = 1
  /-- Level-set evaluation differences `X ∈ ℚ^{n × |Γ|}`. -/
  x : Fin (Fintype.card I) → PrefStmt A → ℚ
  /-- Equation (1a): each evaluation belongs to at most one level set. -/
  eq1_row : ∀ i : I, ∑ j : Fin (Fintype.card I), y i j ≤ 1
  /-- Equation (1b): each level set has cardinality at most `t`. -/
  eq1_col : ∀ j : Fin (Fintype.card I), ∑ i : I, y i j ≤ (t : ℤ)
  /-- Equation (2): definition of `x_{j, φ}`. -/
  eq2 : ∀ j : Fin (Fintype.card I), ∀ φ ∈ Γ,
    ∑ i : I, (y i j : ℚ) * ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ)) = x j φ
  /-- Equation (10) (`main.tex:391`): non-strict statements satisfy `∑ x_{j, φ} / L^{j+1} ≤ 0`. -/
  eq10 : ∀ φ ∈ Γ, φ.isStrict = false →
    ∑ j : Fin (Fintype.card I), x j φ / L ^ (j.val + 1) ≤ 0
  /-- Equation (11) (`main.tex:394`): strict statements satisfy `∑ x_{j, φ} / L^{j+1} < 0`. -/
  eq11 : ∀ φ ∈ Γ, φ.isStrict = true →
    ∑ j : Fin (Fintype.card I), x j φ / L ^ (j.val + 1) < 0

/-- Geometric-series identity over `ℚ`: for `L > 1`,
`(L - 1) * ∑_{r=0}^{m-1} L^{-(r+1)} = 1 - L^{-m}`. -/
private theorem geom_tail_bound {L : ℚ} (hL : 1 < L) (m : ℕ) :
    (L - 1) * ∑ r ∈ Finset.range m, (1 : ℚ) / L ^ (r + 1) = 1 - 1 / L ^ m := by
  have hL0 : L ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : L ^ (m + 1) = L ^ m * L := pow_succ L m
    have hpm : L ^ m ≠ 0 := pow_ne_zero m hL0
    have hpm1 : L ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hL0
    field_simp [hL0, hpm, hpm1]
    rw [hpow]
    ring

/-- Lexicographic sign lemma for extreme-weight base-`L` sums of bounded integer sequences. -/
theorem extremeWeights_sum_lt_zero_iff {n : ℕ} {v : Fin n → ℤ} {L : ℚ}
    (hL : 1 < L) (hbound : ∀ j : Fin n, |(v j : ℚ)| ≤ L - 1) :
    (∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) < 0) ↔
      ∃ i : Fin n, v i < 0 ∧ ∀ j : Fin n, j < i → v j = 0 := by
  have hLpos : 0 < L := by linarith
  have htail_lt : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (i < ·), |(v j : ℚ)| / L ^ (j.val + 1) < 1 / L ^ (i.val + 1) := by
    intro i
    have h1 : ∑ j ∈ Finset.univ.filter (i < ·), |(v j : ℚ)| / L ^ (j.val + 1) ≤
        ∑ j ∈ Finset.univ.filter (i < ·), (L - 1) / L ^ (j.val + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_right (hbound j) (le_of_lt (pow_pos hLpos _))
    have h2 : ∑ j ∈ Finset.univ.filter (i < ·), (L - 1) / L ^ (j.val + 1) =
        ((L - 1) * ∑ r ∈ Finset.range (n - (i.val + 1)), (1 : ℚ) / L ^ (r + 1)) /
          L ^ (i.val + 1) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_nbij' (fun j ↦ j.val - (i.val + 1))
        (fun r ↦ if h : i.val + 1 + r < n then ⟨i.val + 1 + r, h⟩ else i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        have hjlt : j.val < n := j.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro r hr
        have hrlt : r < n - (i.val + 1) := Finset.mem_range.mp hr
        have hlt : i.val + 1 + r < n := by omega
        simp only [hlt, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change i.val < i.val + 1 + r
        omega
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        have hjlt : j.val < n := j.isLt
        have hcond : i.val + 1 + (j.val - (i.val + 1)) < n := by omega
        simp only [hcond, ↓reduceDIte]
        ext
        dsimp
        omega
      · intro r hr
        have hrlt : r < n - (i.val + 1) := Finset.mem_range.mp hr
        have hcond : i.val + 1 + r < n := by omega
        simp only [hcond, ↓reduceDIte]
        omega
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        have hexp : j.val + 1 = (i.val + 1) + (j.val - (i.val + 1) + 1) := by omega
        have hpow : L ^ (j.val + 1) = L ^ (i.val + 1) * L ^ (j.val - (i.val + 1) + 1) := by
          rw [hexp, pow_add]
        rw [hpow]
        ring
    rw [h2, geom_tail_bound hL] at h1
    have hpos_pow : (0 : ℚ) < 1 / L ^ (n - (i.val + 1)) :=
      div_pos zero_lt_one (pow_pos hLpos _)
    have hlt_num : 1 - 1 / L ^ (n - (i.val + 1)) < 1 := by linarith
    exact lt_of_le_of_lt h1 (div_lt_div_of_pos_right hlt_num (pow_pos hLpos _))
  have hsplit : ∀ i : Fin n, (∀ j : Fin n, j < i → v j = 0) →
      ∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) =
        (v i : ℚ) / L ^ (i.val + 1) +
        ∑ j ∈ Finset.univ.filter (i < ·), (v j : ℚ) / L ^ (j.val + 1) := by
    intro i hprev
    have hunion : Finset.univ =
        insert i (Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl heq
      · exact Or.inr (Or.inr hgt)
    have hni : i ∉ Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by simp
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hzero : ∑ j ∈ Finset.univ.filter (· < i), (v j : ℚ) / L ^ (j.val + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hprev j (Finset.mem_filter.mp hj).2]
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert hni, Finset.sum_union hdisj, hzero, zero_add]
  have hneg_of : ∀ i : Fin n, v i < 0 → (∀ j : Fin n, j < i → v j = 0) →
      ∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) < 0 := by
    intro i hvi hprev
    rw [hsplit i hprev]
    have hvi_le : (v i : ℚ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hvi)
    have hfirst : (v i : ℚ) / L ^ (i.val + 1) ≤ -1 / L ^ (i.val + 1) :=
      div_le_div_of_nonneg_right hvi_le (le_of_lt (pow_pos hLpos _))
    have htail_le : ∑ j ∈ Finset.univ.filter (i < ·), (v j : ℚ) / L ^ (j.val + 1) ≤
        ∑ j ∈ Finset.univ.filter (i < ·), |(v j : ℚ)| / L ^ (j.val + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt (pow_pos hLpos _))
    have htail := htail_lt i
    linarith [neg_div (L ^ (i.val + 1)) (1 : ℚ)]
  have hpos_of : ∀ i : Fin n, 0 < v i → (∀ j : Fin n, j < i → v j = 0) →
      0 < ∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) := by
    intro i hvi hprev
    rw [hsplit i hprev]
    have hvi_ge : (1 : ℚ) ≤ (v i : ℚ) := by exact_mod_cast (Int.add_one_le_of_lt hvi)
    have hfirst : 1 / L ^ (i.val + 1) ≤ (v i : ℚ) / L ^ (i.val + 1) :=
      div_le_div_of_nonneg_right hvi_ge (le_of_lt (pow_pos hLpos _))
    have htail_ge : -(∑ j ∈ Finset.univ.filter (i < ·), |(v j : ℚ)| / L ^ (j.val + 1)) ≤
        ∑ j ∈ Finset.univ.filter (i < ·), (v j : ℚ) / L ^ (j.val + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) (le_of_lt (pow_pos hLpos _))
    have htail := htail_lt i
    linarith
  constructor
  · intro hlt
    by_cases hzero : ∀ j : Fin n, v j = 0
    · simp [hzero] at hlt
    · push Not at hzero
      let S := Finset.univ.filter (fun j : Fin n ↦ v j ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hzero
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let i₀ := S.min' hSne
      have hi₀_ne : v i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hprev : ∀ j : Fin n, j < i₀ → v j = 0 := by
        intro j hj
        by_contra hne
        exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
          (not_le_of_gt hj)
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · exact ⟨i₀, hneg, hprev⟩
      · exact absurd hlt (not_lt_of_gt (hpos_of i₀ hpos hprev))
  · rintro ⟨i, hvi, hprev⟩
    exact hneg_of i hvi hprev

/-- Lexicographic non-strict sign lemma for extreme-weight base-`L` sums. -/
theorem extremeWeights_sum_le_zero_iff {n : ℕ} {v : Fin n → ℤ} {L : ℚ}
    (hL : 1 < L) (hbound : ∀ j : Fin n, |(v j : ℚ)| ≤ L - 1) :
    (∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) ≤ 0) ↔
      (∀ j : Fin n, v j = 0) ∨ ∃ i : Fin n, v i < 0 ∧ ∀ j : Fin n, j < i → v j = 0 := by
  have hneg_v : ∀ j : Fin n, |((-v j : ℤ) : ℚ)| ≤ L - 1 := fun j ↦ by
    simpa [Int.cast_neg, abs_neg] using hbound j
  have hgt_iff : 0 < ∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1) ↔
      ∃ i : Fin n, 0 < v i ∧ ∀ j : Fin n, j < i → v j = 0 := by
    have h := extremeWeights_sum_lt_zero_iff (v := fun j ↦ -v j) hL hneg_v
    have hsum : ∑ j : Fin n, ((-v j : ℤ) : ℚ) / L ^ (j.val + 1) =
        -(∑ j : Fin n, (v j : ℚ) / L ^ (j.val + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [neg_div]
    rw [hsum, neg_lt_zero] at h
    simpa [neg_lt_zero, neg_eq_zero] using h
  rw [← not_lt, hgt_iff]
  constructor
  · intro hnot
    by_cases hzero : ∀ j : Fin n, v j = 0
    · exact Or.inl hzero
    · right
      push Not at hzero
      let S := Finset.univ.filter (fun j : Fin n ↦ v j ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hzero
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let i₀ := S.min' hSne
      have hi₀_ne : v i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hprev : ∀ j : Fin n, j < i₀ → v j = 0 := by
        intro j hj
        by_contra hne
        exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
          (not_le_of_gt hj)
      rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
      · exact ⟨i₀, hneg, hprev⟩
      · exact absurd ⟨i₀, hpos, hprev⟩ hnot
  · rintro (hzero | ⟨i, hvi, hprev⟩) ⟨k, hvk, hprevk⟩
    · exact absurd (hzero k) (ne_of_gt hvk)
    · rcases lt_trichotomy i k with hlt | rfl | hgt
      · exact absurd (hprevk i hlt) (ne_of_lt hvi)
      · omega
      · exact absurd (hprev k hgt) (ne_of_gt hvk)

/-- **Extreme-Weights Formulation Equivalence** (Section 3, Equations (10)–(11),
`main.tex:388-395`): For any rational `L > 1` with `max(M_φ, -m_φ) ≤ L - 1` for all `φ ∈ Γ`,
Equations (1)–(2) together with Equations (10)–(11) have a feasible solution if and only if
`Γ` is `C(t)`-consistent. -/
theorem extremeWeights_feasible_iff_consistent (eval : I → A → ℤ) (t : ℕ)
    (Γ : Set (PrefStmt A)) {L : ℚ} (hL : 1 < L)
    (hLbound : ∀ φ ∈ Γ,
      max (milpUpperBound eval φ : ℚ) (-(milpLowerBound eval φ : ℚ)) ≤ L - 1) :
    Nonempty (ExtremeWeightsSolution eval t Γ L) ↔
      (HCLPStructure.ofAdd (Finset.univ : Finset I) eval).Consistent t Γ := by
  rw [← milp_feasible_iff_consistent eval t Γ]
  constructor
  · rintro ⟨sol⟩
    let C : Fin (Fintype.card I) → Finset I :=
      fun j ↦ Finset.univ.filter (fun i ↦ sol.y i j = 1)
    let d : Fin (Fintype.card I) → PrefStmt A → ℤ :=
      fun j φ ↦ ∑ i ∈ C j, (eval i φ.lhs - eval i φ.rhs)
    have hx_eq : ∀ j, ∀ φ ∈ Γ, sol.x j φ = (d j φ : ℚ) := fun j φ hφ ↦ by
      rw [← sol.eq2 j φ hφ]
      dsimp only [d, C]
      rw [Int.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases sol.y_bool i j with hy | hy <;> simp [hy]
    have hd_bound : ∀ φ ∈ Γ, ∀ j, |(d j φ : ℚ)| ≤ L - 1 := fun φ hφ j ↦ by
      have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (C j)
      have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (C j)
      have ⟨hM_le, hm_le⟩ := max_le_iff.mp (hLbound φ hφ)
      have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
      have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    let sLt : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if d j φ < 0 then 1 else 0
    let sGt : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if 0 < d j φ then 1 else 0
    let sEq : Fin (Fintype.card I) → PrefStmt A → ℤ := fun j φ ↦ if d j φ = 0 then 1 else 0
    have hsLt_bool : ∀ j, ∀ φ ∈ Γ, sLt j φ = 0 ∨ sLt j φ = 1 := fun j φ _ ↦ by
      dsimp only [sLt]; split_ifs <;> simp
    have hsGt_bool : ∀ j, ∀ φ ∈ Γ, sGt j φ = 0 ∨ sGt j φ = 1 := fun j φ _ ↦ by
      dsimp only [sGt]; split_ifs <;> simp
    have hsEq_bool : ∀ j, ∀ φ ∈ Γ, sEq j φ = 0 ∨ sEq j φ = 1 := fun j φ _ ↦ by
      dsimp only [sEq]; split_ifs <;> simp
    have heq3 : ∀ j, ∀ φ ∈ Γ, sLt j φ + sGt j φ + sEq j φ = 1 := fun j φ _ ↦ by
      dsimp only [sLt, sGt, sEq]
      rcases lt_trichotomy (d j φ) 0 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
      · simp [heq]
      · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]
    refine ⟨{
      y := sol.y
      y_bool := sol.y_bool
      x := sol.x
      sLt := sLt
      sGt := sGt
      sEq := sEq
      sLt_bool := hsLt_bool
      sGt_bool := hsGt_bool
      sEq_bool := hsEq_bool
      eq1_row := sol.eq1_row
      eq1_col := sol.eq1_col
      eq2 := sol.eq2
      eq3 := heq3
      eq4 := fun j φ hφ ↦ by
        rw [hx_eq j φ hφ]
        have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (C j)
        dsimp only [sLt]
        split_ifs with hlt
        · have hd : d j φ ≤ -1 := by omega
          have hdq : (d j φ : ℚ) ≤ -1 := by exact_mod_cast hd
          simp only [Int.cast_one, one_mul]
          linarith
        · have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
          simp only [Int.cast_zero, zero_mul, add_zero]
          linarith
      eq5 := fun j φ hφ ↦ by
        rw [hx_eq j φ hφ]
        have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (C j)
        dsimp only [sGt]
        split_ifs with hgt
        · have hd : 1 ≤ d j φ := by omega
          have hdq : (1 : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hd
          simp only [Int.cast_one, one_mul]
          linarith
        · have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
          simp only [Int.cast_zero, zero_mul, add_zero]
          linarith
      eq6 := fun j φ hφ ↦ by
        rw [hx_eq j φ hφ]
        have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (C j)
        dsimp only [sEq]
        split_ifs with heq
        · simp [heq]
        · have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
          simp only [Int.cast_zero, sub_zero, one_mul]
          linarith
      eq7 := fun j φ hφ ↦ by
        rw [hx_eq j φ hφ]
        have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (C j)
        dsimp only [sEq]
        split_ifs with heq
        · simp [heq]
        · have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
          simp only [Int.cast_zero, sub_zero, one_mul]
          linarith
      eq8 := fun i φ hφ ↦ by
        have hle0 : ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) ≤ 0 := by
          have hsum_eq : ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) =
              ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j φ hφ]
          rw [hsum_eq]
          cases hs : φ.isStrict
          · exact sol.eq10 φ hφ hs
          · exact le_of_lt (sol.eq11 φ hφ hs)
        have hlex := (extremeWeights_sum_le_zero_iff hL (hd_bound φ hφ)).mp hle0
        have hlex' : (∀ k : Fin (Fintype.card I), sEq k φ = 1) ∨
            (∃ k : Fin (Fintype.card I), sLt k φ = 1 ∧
              ∀ j : Fin (Fintype.card I), j < k → sEq j φ = 1) := by
          rcases hlex with hAll | ⟨k, hdk, hprev⟩
          · exact Or.inl fun j ↦ by simp [sEq, hAll j]
          · exact Or.inr ⟨k, by simp [sLt, hdk], fun j hj ↦ by simp [sEq, hprev j hj]⟩
        exact (MILPSolution.eq8_iff_lex (fun j ↦ sLt j φ) (fun j ↦ sGt j φ) (fun j ↦ sEq j φ)
          (fun j ↦ hsLt_bool j φ hφ) (fun j ↦ hsGt_bool j φ hφ)
          (fun j ↦ hsEq_bool j φ hφ) (fun j ↦ heq3 j φ hφ)).mpr hlex' i
      eq9 := fun φ hφ hstrict ↦ by
        have hlt0 : ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) < 0 := by
          have hsum_eq : ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) =
              ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j φ hφ]
          rw [hsum_eq]
          exact sol.eq11 φ hφ hstrict
        obtain ⟨k, hdk, _⟩ := (extremeWeights_sum_lt_zero_iff hL (hd_bound φ hφ)).mp hlt0
        have hnonneg : ∀ j : Fin (Fintype.card I), 0 ≤ sLt j φ := fun j ↦ by
          dsimp only [sLt]; split_ifs <;> omega
        calc
          (1 : ℤ) = sLt k φ := by simp [sLt, hdk]
          _ ≤ ∑ j : Fin (Fintype.card I), sLt j φ :=
            Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)
    }⟩
  · rintro ⟨sol⟩
    let d : Fin (Fintype.card I) → PrefStmt A → ℤ :=
      fun j φ ↦ ∑ i ∈ sol.levelSet j, (eval i φ.lhs - eval i φ.rhs)
    have hd_bound : ∀ φ ∈ Γ, ∀ j, |(d j φ : ℚ)| ≤ L - 1 := fun φ hφ j ↦ by
      have hm : milpLowerBound eval φ ≤ d j φ := milpLowerBound_le_sum eval φ (sol.levelSet j)
      have hM : d j φ ≤ milpUpperBound eval φ := sum_le_milpUpperBound eval φ (sol.levelSet j)
      have ⟨hM_le, hm_le⟩ := max_le_iff.mp (hLbound φ hφ)
      have hMq : (d j φ : ℚ) ≤ (milpUpperBound eval φ : ℚ) := by exact_mod_cast hM
      have hmq : (milpLowerBound eval φ : ℚ) ≤ (d j φ : ℚ) := by exact_mod_cast hm
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    refine ⟨{
      y := sol.y
      y_bool := sol.y_bool
      x := sol.x
      eq1_row := sol.eq1_row
      eq1_col := sol.eq1_col
      eq2 := sol.eq2
      eq10 := fun φ hφ _ ↦ by
        have hsum_eq : ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) =
            ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sol.x_eq_levelSum j hφ]
        rw [hsum_eq, extremeWeights_sum_le_zero_iff hL (hd_bound φ hφ)]
        have hlex := (MILPSolution.eq8_iff_lex (fun j ↦ sol.sLt j φ) (fun j ↦ sol.sGt j φ)
          (fun j ↦ sol.sEq j φ) (fun j ↦ sol.sLt_bool j φ hφ) (fun j ↦ sol.sGt_bool j φ hφ)
          (fun j ↦ sol.sEq_bool j φ hφ) (fun j ↦ sol.eq3 j φ hφ)).mp (fun i ↦ sol.eq8 i φ hφ)
        rcases hlex with hAllEq | ⟨k, hkLt, hprev⟩
        · left
          intro j
          have hx0 : sol.x j φ = 0 := (sol.sEq_eq_one_iff j hφ).mp (hAllEq j)
          rw [sol.x_eq_levelSum j hφ] at hx0
          exact_mod_cast hx0
        · right
          refine ⟨k, ?_, fun j hj ↦ ?_⟩
          · have hxlt : sol.x k φ < 0 := (sol.sLt_eq_one_iff k hφ).mp hkLt
            rw [sol.x_eq_levelSum k hφ] at hxlt
            exact_mod_cast hxlt
          · have hx0 : sol.x j φ = 0 := (sol.sEq_eq_one_iff j hφ).mp (hprev j hj)
            rw [sol.x_eq_levelSum j hφ] at hx0
            exact_mod_cast hx0
      eq11 := fun φ hφ hstrict ↦ by
        have hsum_eq : ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) =
            ∑ j : Fin (Fintype.card I), (d j φ : ℚ) / L ^ (j.val + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sol.x_eq_levelSum j hφ]
        rw [hsum_eq, extremeWeights_sum_lt_zero_iff hL (hd_bound φ hφ)]
        have hlex := (MILPSolution.eq8_iff_lex (fun j ↦ sol.sLt j φ) (fun j ↦ sol.sGt j φ)
          (fun j ↦ sol.sEq j φ) (fun j ↦ sol.sLt_bool j φ hφ) (fun j ↦ sol.sGt_bool j φ hφ)
          (fun j ↦ sol.sEq_bool j φ hφ) (fun j ↦ sol.eq3 j φ hφ)).mp (fun i ↦ sol.eq8 i φ hφ)
        rcases hlex with hAllEq | ⟨k, hkLt, hprev⟩
        · exfalso
          have hLt_zero : ∀ j : Fin (Fintype.card I), sol.sLt j φ = 0 := fun j ↦ by
            have h3 := sol.eq3 j φ hφ
            have hEqj := hAllEq j
            have hLtB := sol.sLt_bool j φ hφ
            have hGtB := sol.sGt_bool j φ hφ
            omega
          have h9 := sol.eq9 φ hφ hstrict
          simp [hLt_zero] at h9
        · refine ⟨k, ?_, fun j hj ↦ ?_⟩
          · have hxlt : sol.x k φ < 0 := (sol.sLt_eq_one_iff k hφ).mp hkLt
            rw [sol.x_eq_levelSum k hφ] at hxlt
            exact_mod_cast hxlt
          · have hx0 : sol.x j φ = 0 := (sol.sEq_eq_one_iff j hφ).mp (hprev j hj)
            rw [sol.x_eq_levelSum j hφ] at hx0
            exact_mod_cast hx0
    }⟩

/-- Weighted-sum representation (`main.tex:270-273`): if a finite set of preference statements
`Γ` is `C(t)`-consistent for an integer additive HCLP structure, then there exist non-negative
rational weights `w : I → ℚ` such that the weighted sum `a ↦ ∑ i, w i * eval i a` satisfies
all statements in `Γ`. -/
theorem exists_weighted_sum_of_consistent (eval : I → A → ℤ) (t : ℕ)
    (Γ : Finset (PrefStmt A))
    (hcons : (HCLPStructure.ofAdd (Finset.univ : Finset I) eval).Consistent t
      (Γ : Set (PrefStmt A))) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧
      ∀ φ ∈ Γ,
        (φ.isStrict = false → ∑ i : I, w i * (eval i φ.lhs : ℚ) ≤
          ∑ i : I, w i * (eval i φ.rhs : ℚ)) ∧
        (φ.isStrict = true → ∑ i : I, w i * (eval i φ.lhs : ℚ) <
          ∑ i : I, w i * (eval i φ.rhs : ℚ)) := by
  let B : ℤ := Γ.fold max 0 (fun φ ↦ max (milpUpperBound eval φ) (-milpLowerBound eval φ))
  have hB_nonneg : 0 ≤ B := by
    have h := Finset.le_fold_max (s := Γ) (b := (0 : ℤ))
      (f := fun φ ↦ max (milpUpperBound eval φ) (-milpLowerBound eval φ)) (c := 0)
    exact h.mpr (Or.inl le_rfl)
  let L : ℚ := (B : ℚ) + 2
  have hL : 1 < L := by
    have hBq : (0 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB_nonneg
    dsimp only [L]
    linarith
  have hLbound : ∀ φ ∈ (Γ : Set (PrefStmt A)),
      max (milpUpperBound eval φ : ℚ) (-(milpLowerBound eval φ : ℚ)) ≤ L - 1 := by
    intro φ hφ
    have hle : max (milpUpperBound eval φ) (-milpLowerBound eval φ) ≤ B := by
      have h := Finset.le_fold_max (s := Γ) (b := (0 : ℤ))
        (f := fun ψ ↦ max (milpUpperBound eval ψ) (-milpLowerBound eval ψ))
        (c := max (milpUpperBound eval φ) (-milpLowerBound eval φ))
      exact h.mpr (Or.inr ⟨φ, hφ, le_rfl⟩)
    have hM_le : (milpUpperBound eval φ : ℚ) ≤ (B : ℚ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hle)
    have hm_le : -(milpLowerBound eval φ : ℚ) ≤ (B : ℚ) := by
      have : -milpLowerBound eval φ ≤ B := le_trans (le_max_right _ _) hle
      exact_mod_cast this
    dsimp only [L]
    exact max_le (by linarith) (by linarith)
  obtain ⟨sol⟩ := (extremeWeights_feasible_iff_consistent eval t Γ hL hLbound).mpr hcons
  let w : I → ℚ := fun i ↦ ∑ j : Fin (Fintype.card I), (sol.y i j : ℚ) / L ^ (j.val + 1)
  have hLpos : 0 < L := by linarith
  refine ⟨w, fun i ↦ Finset.sum_nonneg fun j _ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hy : 0 ≤ (sol.y i j : ℚ) := by
      rcases sol.y_bool i j with h | h <;> simp [h]
    exact div_nonneg hy (le_of_lt (pow_pos hLpos _))
  · have hdiff :
        ∑ i : I, w i * (eval i φ.lhs : ℚ) - ∑ i : I, w i * (eval i φ.rhs : ℚ) =
          ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) := by
      calc
        ∑ i : I, w i * (eval i φ.lhs : ℚ) - ∑ i : I, w i * (eval i φ.rhs : ℚ)
          = ∑ i : I, w i * ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : I, ∑ j : Fin (Fintype.card I),
              ((sol.y i j : ℚ) * ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ))) /
                L ^ (j.val + 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [w]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin (Fintype.card I), ∑ i : I,
              ((sol.y i j : ℚ) * ((eval i φ.lhs : ℚ) - (eval i φ.rhs : ℚ))) /
                L ^ (j.val + 1) := Finset.sum_comm
        _ = ∑ j : Fin (Fintype.card I), sol.x j φ / L ^ (j.val + 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_div, sol.eq2 j φ hφ]
    constructor
    · intro hns
      have hle := sol.eq10 φ hφ hns
      linarith
    · intro hst
      have hlt := sol.eq11 φ hφ hst
      linarith

end MILP

end Papers.arxiv_2410_23934
