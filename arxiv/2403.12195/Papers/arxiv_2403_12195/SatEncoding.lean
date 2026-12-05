module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Papers.arxiv_2403_12195.Defs

import Papers.arxiv_2403_12195.Arithmetic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming and $O(n^3)$ SAT Encoding for PackIt! (`arXiv:2403.12195v1`)

Formalizes Section 5 (`sat.tex`) of Garrison–Heule–Subercaseaux under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): Stage (i) (`rectDP`, `rectDP_eq_true_iff`,
`rectDP_table_size_le`, `rectDP_five`), written SAT counterexamples (`writtenHorizCNF`), and
Stage (ii) repaired $O(n^3)$ `repairedPackingCNF`, `repairedPackingCNF_satisfiable_iff`, and
`admitsPerfectPacking_iff_exists_rectDP_and_sat`.

## Formalization Notes
1. `sat.tex` (line 112, `arXiv:2403.12195v1`): writes $m^x_{t,i} \implies M^x_{t,i-1}$ instead
   of $m^x_{t,i} \implies m^x_{t,i-1}$ (`writtenHorizCNF_nonMonotone_counterexample`).
2. `sat.tex` (lines 113--145, `arXiv:2403.12195v1`): omits reverse implications and boundary
   units $m^x_{t,h_t-1}, M^x_{t,n-h_t}$ (`writtenHorizCNF_emptyWidth_counterexample`), repaired
   in `repairedPackingCNF`.
-/

@[expose] public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid

/-! ### Section 1: Dynamic Programming for Rectangle Selection (`sat.tex:47-65`) -/

/-- Decides whether some `h × v` integer rectangle of area `a` fits in `n × n` (`R(a, n)`). -/
def rectAvail (a n : ℕ) : Bool :=
  (List.range n).any fun h0 ↦
    let h := h0 + 1; (a % h == 0) && decide (1 ≤ a / h) && decide (a / h ≤ n)
lemma rectAvail_def (a n : ℕ) : rectAvail a n = (List.range n).any fun h0 ↦
    let h := h0 + 1; (a % h == 0) && decide (1 ≤ a / h) && decide (a / h ≤ n) := rfl

/-- Exact factorization characterization of `rectAvail a n = true`. -/
theorem rectAvail_eq_true_iff (a n : ℕ) :
    rectAvail a n = true ↔ ∃ h v : ℕ, 1 ≤ h ∧ 1 ≤ v ∧ h ≤ n ∧ v ≤ n ∧ h * v = a := by
  rw [rectAvail_def, List.any_eq_true]; constructor
  · rintro ⟨h0, hh0, hc⟩; rw [List.mem_range] at hh0
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨h0 + 1, a / (h0 + 1), by omega, hc.1.2, by omega, hc.2,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.1.1)⟩
  · rintro ⟨h, v, hh1, hv1, hhn, hvn, hmul⟩; refine ⟨h - 1, List.mem_range.mpr (by omega), ?_⟩
    simp only [show h - 1 + 1 = h by omega, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [show a / h = v by rw [← hmul, Nat.mul_div_right _ (by omega)],
      show a % h = 0 by rw [← hmul, Nat.mul_mod_right]]; exact ⟨⟨rfl, hv1⟩, hvn⟩

/-- Valid `(t, T, n)`-rectangle selection: `t` positive dimensions fitting in `n × n` with
`L[i]` having area `i + 1` or `i + 2` and total area `T`. -/
def IsValidRectSelection (t T n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.length = t ∧ (∀ i (hi : i < L.length), let p := L[i]'hi
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 * p.2 = i + 1 ∨ p.1 * p.2 = i + 2)) ∧
    (L.map fun p ↦ p.1 * p.2).sum = T
lemma isValidRectSelection_def (t T n : ℕ) (L : List (ℕ × ℕ)) :
    IsValidRectSelection t T n L = (L.length = t ∧ (∀ i (hi : i < L.length), let p := L[i]'hi
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 * p.2 = i + 1 ∨ p.1 * p.2 = i + 2)) ∧
      (L.map fun p ↦ p.1 * p.2).sum = T) := rfl
@[simp, grind =] lemma isValidRectSelection_iff {t T n : ℕ} {L : List (ℕ × ℕ)} :
    IsValidRectSelection t T n L ↔ L.length = t ∧ (∀ i (hi : i < L.length), let p := L[i]'hi
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 * p.2 = i + 1 ∨ p.1 * p.2 = i + 2)) ∧
      (L.map fun p ↦ p.1 * p.2).sum = T := Iff.rfl

/-- Dynamic programming table `dp(t, T)` (`sat.tex:58-63`). -/
def rectDP (n t T : ℕ) : Bool :=
  match t, T with
  | 0, 0 => true | 0, _ + 1 => false
  | t + 1, T => (decide (t + 1 ≤ T) && rectDP n t (T - (t + 1)) && rectAvail (t + 1) n) ||
      (decide (t + 2 ≤ T) && rectDP n t (T - (t + 2)) && rectAvail (t + 2) n)
@[simp] lemma rectDP_zero_zero (n : ℕ) : rectDP n 0 0 = true := rfl
@[simp] lemma rectDP_zero_succ (n T : ℕ) : rectDP n 0 (T + 1) = false := rfl
lemma rectDP_succ (n t T : ℕ) : rectDP n (t + 1) T =
    ((decide (t + 1 ≤ T) && rectDP n t (T - (t + 1)) && rectAvail (t + 1) n) ||
      (decide (t + 2 ≤ T) && rectDP n t (T - (t + 2)) && rectAvail (t + 2) n)) := rfl
private lemma isValidRectSelection_append {t T n h v : ℕ} {L : List (ℕ × ℕ)}
    (hle : h * v ≤ T) (hL : IsValidRectSelection t (T - h * v) n L) (hh1 : 1 ≤ h) (hv1 : 1 ≤ v)
    (hhn : h ≤ n) (hvn : v ≤ n) (harea : h * v = t + 1 ∨ h * v = t + 2) :
    IsValidRectSelection (t + 1) T n (L ++ [(h, v)]) := by
  obtain ⟨hlen, hrect, hsum⟩ := hL
  refine ⟨by simp [hlen], fun i hi ↦ ?_, by simp [List.map_append, hsum]; omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [hlen] using hi : i < t + 1) with hlt | heq
  · exact (List.getElem_append_left (by omega : i < L.length)).symm ▸ hrect i (by omega)
  · rw [show (L ++ [(h, v)])[i]'hi = (h, v) by simp [show i = L.length by omega], heq]
    exact ⟨hh1, hv1, hhn, hvn, harea⟩

/-- Correctness of the rectangle-selection dynamic program (`sat.tex:50-63`). -/
theorem rectDP_eq_true_iff (n t T : ℕ) :
    rectDP n t T = true ↔ ∃ L, IsValidRectSelection t T n L := by
  induction t generalizing T with
  | zero => cases T with
    | zero => exact ⟨fun _ ↦ ⟨[], rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, rfl⟩, fun _ ↦ rfl⟩
    | succ _ => simp only [rectDP_zero_succ, Bool.false_eq_true, false_iff, not_exists]
                rintro L ⟨hl, _, hs⟩; rw [List.eq_nil_of_length_eq_zero hl] at hs; simp at hs
  | succ t ih =>
    rw [rectDP_succ, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ih, ih, rectAvail_eq_true_iff,
      rectAvail_eq_true_iff]; constructor
    · rintro (⟨⟨hle, L, hL⟩, h, v, h1, v1, hn, vn, hm⟩ |
          ⟨⟨hle, L, hL⟩, h, v, h1, v1, hn, vn, hm⟩) <;>
        exact ⟨_, isValidRectSelection_append (hm.symm ▸ hle) (hm ▸ hL) h1 v1 hn vn
          (by first | exact Or.inl hm | exact Or.inr hm)⟩
    · rintro ⟨L', hlen', hrect', hsum'⟩; rcases List.eq_nil_or_concat L' with rfl | ⟨L, p, rfl⟩
      · simp at hlen'
      · rw [List.concat_eq_append] at hlen' hrect' hsum'
        have hlen : L.length = t := by simpa using hlen'
        have hp := hrect' t (by simp [hlen])
        rw [show (L ++ [p])[t]'(by simp [hlen]) = p by simp [hlen]] at hp
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, add_zero] at hsum'
        have hL : IsValidRectSelection t (T - p.1 * p.2) n L := ⟨hlen, fun i hi ↦
          (List.getElem_append_left hi).symm ▸ hrect' i (by simp; omega), by omega⟩
        rcases hp with ⟨hp1, hp2, hpn1, hpn2, h1 | h2⟩
        · exact Or.inl ⟨⟨h1 ▸ by omega, L, h1 ▸ hL⟩, p.1, p.2, hp1, hp2, hpn1, hpn2, h1⟩
        · exact Or.inr ⟨⟨h2 ▸ by omega, L, h2 ▸ hL⟩, p.1, p.2, hp1, hp2, hpn1, hpn2, h2⟩

/-- Dynamic programming table-size bound (`sat.tex:65`, via `K_sq_le_two_mul`). -/
theorem rectDP_table_size_le (n : ℕ) :
    (K n n + 1) * (n ^ 2 + 1) ≤ (2 * n + 1) * (n ^ 2 + 1) :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ (K_sq_le_two_mul n))

/-- Concrete DP verification for `n = 5` (`K 5 5 = 6`, `5^2 = 25`). -/
theorem rectDP_five : rectDP 5 (K 5 5) 25 = true := by
  rw [(K_def 5 5).trans ((tau_eq_iff (5 * 5) 6).mpr (by decide))]; decide

/-! ### Section 2: Variable Indexing and Written SAT Encoding Counterexamples (`sat.tex:107-145`) -/

/-- Block-indexed SAT variable layout helper (`slot ∈ {0..5}`). -/
def satGridVar (n K slot t i : ℕ) : ℕ := slot * (K * n) + (t * n + i)
/-- Variable `x_{t,i}` indicating rectangle `t` occupies column `i`. -/
def satXVar (n K t i : ℕ) : ℕ := satGridVar n K 0 t i
/-- Variable `y_{t,j}` indicating rectangle `t` occupies row `j`. -/
def satYVar (n K t j : ℕ) : ℕ := satGridVar n K 1 t j
/-- Prefix auxiliary variable `m^x_{t,i}` for rectangle `t` at column `i`. -/
def satmxVar (n K t i : ℕ) : ℕ := satGridVar n K 2 t i
/-- Suffix auxiliary variable `M^x_{t,i}` for rectangle `t` at column `i`. -/
def satMxVar (n K t i : ℕ) : ℕ := satGridVar n K 3 t i
/-- Prefix auxiliary variable `m^y_{t,j}` for rectangle `t` at row `j`. -/
def satmyVar (n K t j : ℕ) : ℕ := satGridVar n K 4 t j
/-- Suffix auxiliary variable `M^y_{t,j}` for rectangle `t` at row `j`. -/
def satMyVar (n K t j : ℕ) : ℕ := satGridVar n K 5 t j
/-- Rotation variable `r_t` for rectangle `t` (`false` = `(h_t, v_t)`, `true` = `(v_t, h_t)`). -/
def satRotVar (n K t : ℕ) : ℕ := 6 * (K * n) + t
/-- Separating axis variable `c_{t₁, t₂}` forbidding simultaneous `x`- and `y`-overlap. -/
def satCVar (n K t₁ t₂ : ℕ) : ℕ := 6 * (K * n) + K + (t₁ * K + t₂)
lemma satXVar_def (n K t i : ℕ) : satXVar n K t i = 0 * (K * n) + (t * n + i) := rfl
lemma satYVar_def (n K t j : ℕ) : satYVar n K t j = 1 * (K * n) + (t * n + j) := rfl
lemma satmxVar_def (n K t i : ℕ) : satmxVar n K t i = 2 * (K * n) + (t * n + i) := rfl
lemma satMxVar_def (n K t i : ℕ) : satMxVar n K t i = 3 * (K * n) + (t * n + i) := rfl
lemma satmyVar_def (n K t j : ℕ) : satmyVar n K t j = 4 * (K * n) + (t * n + j) := rfl
lemma satMyVar_def (n K t j : ℕ) : satMyVar n K t j = 5 * (K * n) + (t * n + j) := rfl
lemma satRotVar_def (n K t : ℕ) : satRotVar n K t = 6 * (K * n) + t := rfl
lemma satCVar_def (n K t₁ t₂ : ℕ) : satCVar n K t₁ t₂ = 6 * (K * n) + K + (t₁ * K + t₂) := rfl
private lemma mul_add_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by nlinarith
private lemma mul_add_div_mod {a b m : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [Nat.mul_comm a m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero],
    by rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

/-- Injectivity and pairwise slot disjointness of `satGridVar` across all six grid slots. -/
theorem satGridVar_inj {n K s₁ s₂ t₁ t₂ i₁ i₂ : ℕ} (ht₁ : t₁ < K) (hi₁ : i₁ < n)
    (ht₂ : t₂ < K) (hi₂ : i₂ < n) (heq : satGridVar n K s₁ t₁ i₁ = satGridVar n K s₂ t₂ i₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ i₁ = i₂ := by
  rw [satGridVar, satGridVar] at heq
  have h1 := mul_add_div_mod (a := s₁) (mul_add_lt ht₁ hi₁)
  have h2 := mul_add_div_mod (a := s₂) (mul_add_lt ht₂ hi₂)
  have hu : t₁ * n + i₁ = t₂ * n + i₂ := by rw [← h1.2, ← h2.2, heq]
  have g1 := mul_add_div_mod (a := t₁) hi₁; have g2 := mul_add_div_mod (a := t₂) hi₂
  exact ⟨by rw [← h1.1, ← h2.1, heq], by rw [← g1.1, ← g2.1, hu], by rw [← g1.2, ← g2.2, hu]⟩

/-- Strict separation of `satGridVar` (`slot < 6`) below `satRotVar`. -/
theorem satGridVar_lt_rot {n K s t i t' : ℕ} (hs : s < 6) (ht : t < K) (hi : i < n) :
    satGridVar n K s t i < satRotVar n K t' :=
  Nat.lt_of_lt_of_le (mul_add_lt hs (mul_add_lt ht hi)) (Nat.le_add_right _ _)

/-- Strict separation of `satRotVar` below `satCVar`. -/
theorem satRotVar_lt_c {n K t t₁ t₂ : ℕ} (ht : t < K) :
    satRotVar n K t < satCVar n K t₁ t₂ :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) (Nat.le_add_right _ _)

/-- Injectivity of `satRotVar`. -/
theorem satRotVar_inj {n K t₁ t₂ : ℕ} (h : satRotVar n K t₁ = satRotVar n K t₂) : t₁ = t₂ :=
  Nat.add_left_cancel h

/-- Injectivity of `satCVar`. -/
theorem satCVar_inj {n K t₁ t₂ t₁' t₂' : ℕ} (ht₂ : t₂ < K) (ht₂' : t₂' < K)
    (h : satCVar n K t₁ t₂ = satCVar n K t₁' t₂') : t₁ = t₁' ∧ t₂ = t₂' := by
  have hsub : t₁ * K + t₂ = t₁' * K + t₂' := Nat.add_left_cancel h
  have g1 := mul_add_div_mod (a := t₁) ht₂; have g2 := mul_add_div_mod (a := t₁') ht₂'
  exact ⟨by rw [← g1.1, ← g2.1, hsub], by rw [← g1.2, ← g2.2, hsub]⟩

/-- Computable Boolean evaluator for `Computability.CNFFormula`. -/
def evalCNF (σ : ℕ → Bool) (φ : Computability.CNFFormula) : Bool :=
  φ.all fun c ↦ c.any fun lit ↦ σ lit.1 == lit.2
lemma evalCNF_eq_true_iff (σ : ℕ → Bool) (φ : Computability.CNFFormula) :
    evalCNF σ φ = true ↔ Computability.CNFFormula.Satisfies σ φ := by
  simp only [evalCNF, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Computability.CNFFormula.satisfies_iff, Computability.Clause.satisfies_iff,
    Computability.Literal.satisfies_iff]

/-- Literal clausal translation of the written horizontal encoding in `sat.tex:107-124`. -/
def writtenHorizCNF (n K t h : ℕ) : Computability.CNFFormula :=
  (List.range n).flatMap (fun i ↦
    [ [(satXVar n K t i, false), (satmxVar n K t i, true)],
      [(satXVar n K t i, false), (satMxVar n K t i, true)],
      [(satmxVar n K t i, false), (satMxVar n K t i, false), (satXVar n K t i, true)] ]) ++
  (List.range (n - 1)).map (fun i ↦ [(satMxVar n K t i, false), (satMxVar n K t (i + 1), true)]) ++
  (List.range (n - 1)).map (fun j ↦ [(satmxVar n K t (j + 1), false), (satMxVar n K t j, true)]) ++
  (List.range (n - h)).map (fun j ↦ [(satmxVar n K t (j + h), false), (satMxVar n K t j, false)]) ++
  (List.range (n - h)).map (fun i ↦ [(satMxVar n K t i, false), (satmxVar n K t (i + h), false)])
lemma writtenHorizCNF_def (n K t h : ℕ) : writtenHorizCNF n K t h =
  (List.range n).flatMap (fun i ↦
    [ [(satXVar n K t i, false), (satmxVar n K t i, true)],
      [(satXVar n K t i, false), (satMxVar n K t i, true)],
      [(satmxVar n K t i, false), (satMxVar n K t i, false), (satXVar n K t i, true)] ]) ++
  (List.range (n - 1)).map (fun i ↦ [(satMxVar n K t i, false), (satMxVar n K t (i + 1), true)]) ++
  (List.range (n - 1)).map (fun j ↦ [(satmxVar n K t (j + 1), false), (satMxVar n K t j, true)]) ++
  (List.range (n - h)).map (fun j ↦ [(satmxVar n K t (j + h), false), (satMxVar n K t j, false)]) ++
  (List.range (n - h)).map (fun i ↦ [(satMxVar n K t i, false), (satmxVar n K t (i + h), false)]) :=
  rfl

/-- Counterexample 1 (`sat.tex:112, 114`): for `n = 4, K = 1, t = 0, h = 2`, the written clauses
are satisfied with non-prefix `m^x = [false, true, false, false]`, `M^x = [true, true, true, true]`,
and width `1 ≠ 2` in `x`. -/
theorem writtenHorizCNF_nonMonotone_counterexample :
    let σ : ℕ → Bool := fun v ↦ (v == 1) || (v == 9) || decide (12 ≤ v ∧ v < 16)
    Computability.CNFFormula.Satisfies σ (writtenHorizCNF 4 1 0 2) ∧
      σ (satmxVar 4 1 0 0) = false ∧ σ (satmxVar 4 1 0 1) = true ∧
      (∀ i : Fin 4, σ (satMxVar 4 1 0 i.1) = true) ∧
      ((List.finRange 4).countP fun i ↦ σ (satXVar 4 1 0 i.1)) = 1 := by
  intro σ; rw [← evalCNF_eq_true_iff]; decide

/-- Counterexample 2 (`sat.tex:125-145`): even after fixing `m^x_{t,i} → m^x_{t,i-1}` and adding
boundary units `m^x_{t,0} = true` and `M^x_{t,n-1} = true`, `m^x = [true, false, false, false]` and
`M^x = [false, false, false, true]` satisfy all forward clauses while leaving `x` all `false`. -/
theorem writtenHorizCNF_emptyWidth_counterexample :
    let σ : ℕ → Bool := fun v ↦ (v == 8) || (v == 15)
    Computability.CNFFormula.Satisfies σ (writtenHorizCNF 4 1 0 2) ∧
      (∀ i : Fin 3, σ (satmxVar 4 1 0 (i.1 + 1)) = true → σ (satmxVar 4 1 0 i.1) = true) ∧
      σ (satmxVar 4 1 0 0) = true ∧ σ (satMxVar 4 1 0 3) = true ∧
      (∀ i : Fin 4, σ (satXVar 4 1 0 i.1) = false) := by
  intro σ; rw [← evalCNF_eq_true_iff]; decide

/-! ### Section 3: Repaired Bidirectional Rotation-Aware SAT Encoding (`sat.tex:82-196`) -/

/-- Unguarded axis interval definition and monotonicity clauses (`x ↔ m ∧ M`, `M` increasing,
`m` decreasing). -/
def axisIntervalBaseClauses (n : ℕ) (xVar mVar MVar : ℕ → ℕ) : Computability.CNFFormula :=
  (List.range n).flatMap (fun i ↦
    [ [(xVar i, false), (mVar i, true)], [(xVar i, false), (MVar i, true)],
      [(mVar i, false), (MVar i, false), (xVar i, true)] ]) ++
  (List.range (n - 1)).flatMap (fun i ↦
    [ [(MVar i, false), (MVar (i + 1), true)], [(mVar (i + 1), false), (mVar i, true)] ])
/-- Rotation-guarded exact width-`w` bidirectional clauses (emitting `[[(satRotVar, !b)]]` if
`¬(1 ≤ w ∧ w ≤ n)`). -/
def guardedWidthClauses (n K t : ℕ) (b : Bool) (mVar MVar : ℕ → ℕ) (w : ℕ) :
    Computability.CNFFormula :=
  let g : Computability.Literal := (satRotVar n K t, !b)
  if 1 ≤ w ∧ w ≤ n then
    [ [g, (mVar (w - 1), true)], [g, (MVar (n - w), true)] ] ++
      ((List.range (n - w)).flatMap fun j ↦
        [ [g, (mVar (j + w), false), (MVar j, false)],
          [g, (mVar (j + w), true), (MVar j, true)] ]) ++
      ((List.range (n - w)).flatMap fun i ↦
        [ [g, (MVar i, false), (mVar (i + w), false)],
          [g, (MVar i, true), (mVar (i + w), true)] ])
  else [[g]]
/-- All placement and rotation-guarded interval clauses for rectangle `t` with `(h, v)`. -/
def rectClauses (n K t h v : ℕ) : Computability.CNFFormula :=
  axisIntervalBaseClauses n (satXVar n K t) (satmxVar n K t) (satMxVar n K t) ++
  axisIntervalBaseClauses n (satYVar n K t) (satmyVar n K t) (satMyVar n K t) ++
  guardedWidthClauses n K t false (satmxVar n K t) (satMxVar n K t) h ++
  guardedWidthClauses n K t false (satmyVar n K t) (satMyVar n K t) v ++
  guardedWidthClauses n K t true (satmxVar n K t) (satMxVar n K t) v ++
  guardedWidthClauses n K t true (satmyVar n K t) (satMyVar n K t) h
/-- Non-overlap clauses for rectangle pair `(t₁, t₂)` via separating variable `c_{t₁, t₂}`. -/
def pairOverlapClauses (n K t₁ t₂ : ℕ) : Computability.CNFFormula :=
  (List.range n).flatMap fun i ↦
    [ [(satXVar n K t₁ i, false), (satXVar n K t₂ i, false), (satCVar n K t₁ t₂, true)],
      [(satYVar n K t₁ i, false), (satYVar n K t₂ i, false), (satCVar n K t₁ t₂, false)] ]
/-- All pairwise non-overlap clauses for `0 ≤ t₁ < t₂ < K`. -/
def allOverlapClauses (n K : ℕ) : Computability.CNFFormula :=
  (List.range K).flatMap fun t₂ ↦ (List.range t₂).flatMap fun t₁ ↦ pairOverlapClauses n K t₁ t₂
/-- Repaired `O(n^3)` rotation-aware CNF formula encoding valid non-overlapping placement of
rectangles `dims` in an `n × n` grid (`sat.tex:82-196`). -/
def repairedPackingCNF (n : ℕ) (dims : List (ℕ × ℕ)) : Computability.CNFFormula :=
  ((List.finRange dims.length).flatMap fun t ↦
    rectClauses n dims.length t.1 dims[t.1].1 dims[t.1].2) ++ allOverlapClauses n dims.length

lemma repairedPackingCNF_def (n : ℕ) (dims : List (ℕ × ℕ)) :
    repairedPackingCNF n dims = ((List.finRange dims.length).flatMap fun t ↦
      rectClauses n dims.length t.1 dims[t.1].1 dims[t.1].2) ++
      allOverlapClauses n dims.length := rfl

private lemma length_flatMap_le {α : Type*} (L : List α) (f : α → List Computability.Clause)
    (M : ℕ) (hf : ∀ a ∈ L, (f a).length ≤ M) : (L.flatMap f).length ≤ L.length * M := by
  induction L with | nil => simp | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith [hf a List.mem_cons_self, ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)]
private lemma length_rectClauses_le (n K t h v : ℕ) :
    (rectClauses n K t h v).length ≤ 28 * n + 8 := by
  have hb (x m M : ℕ → ℕ) : (axisIntervalBaseClauses n x m M).length ≤ 5 * n := by
    rw [axisIntervalBaseClauses, List.length_append]
    exact Nat.le_trans (Nat.add_le_add (length_flatMap_le _ _ 3 (by simp))
      (length_flatMap_le _ _ 2 (by simp))) (by simp only [List.length_range]; omega)
  have hg (b) (m M : ℕ → ℕ) (w) : (guardedWidthClauses n K t b m M w).length ≤ 4 * n + 2 := by
    rw [guardedWidthClauses]; split_ifs
    · simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add le_rfl (length_flatMap_le _ _ 2 (by simp)))
        (length_flatMap_le _ _ 2 (by simp))) (by simp only [List.length_range]; omega)
    · simp
  simp only [rectClauses, List.length_append]
  linarith [hb (satXVar n K t) (satmxVar n K t) (satMxVar n K t),
    hb (satYVar n K t) (satmyVar n K t) (satMyVar n K t),
    hg false (satmxVar n K t) (satMxVar n K t) h, hg false (satmyVar n K t) (satMyVar n K t) v,
    hg true (satmxVar n K t) (satMxVar n K t) v, hg true (satmyVar n K t) (satMyVar n K t) h]
private lemma length_allOverlapClauses_le (n K : ℕ) :
    (allOverlapClauses n K).length ≤ K ^ 2 * n := by
  have hpair (t₁ t₂) : (pairOverlapClauses n K t₁ t₂).length ≤ 2 * n := by
    rw [pairOverlapClauses]
    exact Nat.le_trans (length_flatMap_le _ _ 2 (by simp)) (by rw [List.length_range]; omega)
  have hsum (k : ℕ) : ((List.range k).flatMap fun t₂ ↦
      (List.range t₂).flatMap fun t₁ ↦ pairOverlapClauses n K t₁ t₂).length ≤ k ^ 2 * n := by
    induction k with | zero => simp | succ k ihk =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
      have htk := length_flatMap_le (List.range k) (fun t₁ ↦ pairOverlapClauses n K t₁ k)
        (2 * n) fun t₁ _ ↦ hpair t₁ k
      rw [List.length_range] at htk; nlinarith
  exact hsum K

/-- Clause-count bound for `repairedPackingCNF n dims` (`O(n * K^2 + n * K)`). -/
theorem length_repairedPackingCNF_le (n : ℕ) (dims : List (ℕ × ℕ)) :
    (repairedPackingCNF n dims).length ≤ dims.length * (28 * n + 8) + dims.length ^ 2 * n := by
  rw [repairedPackingCNF_def, List.length_append]
  exact Nat.add_le_add (Nat.le_trans (length_flatMap_le _ _ (28 * n + 8)
    fun t _ ↦ length_rectClauses_le n dims.length t.1 dims[t.1].1 dims[t.1].2)
    (by rw [List.length_finRange])) (length_allOverlapClauses_le n dims.length)

/-- Cubic `O(n^3)` clause-count specialization when `dims.length ≤ 2 * n` (`sat.tex:42`). -/
theorem length_repairedPackingCNF_le_of_le_two_mul {n : ℕ} {dims : List (ℕ × ℕ)}
    (hK : dims.length ≤ 2 * n) :
    (repairedPackingCNF n dims).length ≤ 4 * n ^ 3 + 56 * n ^ 2 + 16 * n := by
  have hlen := length_repairedPackingCNF_le n dims
  have := Nat.mul_le_mul_right (28 * n + 8) hK
  have := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hK 2); nlinarith

private lemma sat_append {σ : ℕ → Bool} {φ₁ φ₂ : Computability.CNFFormula} :
    Computability.CNFFormula.Satisfies σ (φ₁ ++ φ₂) ↔
      Computability.CNFFormula.Satisfies σ φ₁ ∧ Computability.CNFFormula.Satisfies σ φ₂ := by
  simp only [Computability.CNFFormula.satisfies_iff, List.mem_append, or_imp, forall_and]
private lemma sat_lit {σ : ℕ → Bool} {c : Computability.Clause} (lit : Computability.Literal)
    (hm : lit ∈ c) (hs : σ lit.1 = lit.2) : Computability.Clause.Satisfies σ c :=
  Computability.Clause.satisfies_iff.mpr ⟨lit, hm, Computability.Literal.satisfies_iff.mpr hs⟩
private lemma sat_dt {σ : ℕ → Bool} {c : Computability.Clause} {v : ℕ} {p : Prop} [Decidable p]
    (hm : (v, true) ∈ c) (h1 : σ v = decide p) (hp : p) : Computability.Clause.Satisfies σ c :=
  sat_lit (v, true) hm (h1.trans (decide_eq_true hp))
private lemma sat_df {σ : ℕ → Bool} {c : Computability.Clause} {v : ℕ} {p : Prop} [Decidable p]
    (hm : (v, false) ∈ c) (h1 : σ v = decide p) (hp : ¬ p) : Computability.Clause.Satisfies σ c :=
  sat_lit (v, false) hm (h1.trans (decide_eq_false hp))
private lemma sat_pair {σ : ℕ → Bool} {a b : Computability.Literal}
    (h : Computability.Clause.Satisfies σ [a, b]) : σ a.1 = a.2 ∨ σ b.1 = b.2 := by
  simpa [Computability.Clause.satisfies_iff, Computability.Literal.satisfies_iff] using h
private lemma sat_triple {σ : ℕ → Bool} {a b c : Computability.Literal}
    (h : Computability.Clause.Satisfies σ [a, b, c]) :
    σ a.1 = a.2 ∨ σ b.1 = b.2 ∨ σ c.1 = c.2 := by
  simpa [Computability.Clause.satisfies_iff, Computability.Literal.satisfies_iff] using h
private lemma satisfies_axisIntervalBase {n : ℕ} {σ : ℕ → Bool} (xVar mVar MVar : ℕ → ℕ)
    (hbase : Computability.CNFFormula.Satisfies σ (axisIntervalBaseClauses n xVar mVar MVar)) :
    (∀ i < n, σ (xVar i) = true ↔ σ (mVar i) = true ∧ σ (MVar i) = true) ∧
      (∀ i, i + 1 < n → σ (MVar i) = true → σ (MVar (i + 1)) = true) ∧
      (∀ i, i + 1 < n → σ (mVar (i + 1)) = true → σ (mVar i) = true) := by
  simp only [axisIntervalBaseClauses, Computability.CNFFormula.satisfies_iff, List.mem_append,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hbase
  refine ⟨fun i hi ↦ ?_, fun i hi hM ↦ ?_, fun i hi hm ↦ ?_⟩
  · have h1 := sat_pair (hbase _ (Or.inl ⟨i, hi, Or.inl rfl⟩))
    have h2 := sat_pair (hbase _ (Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩))
    have h3 := sat_triple (hbase _ (Or.inl ⟨i, hi, Or.inr (Or.inr rfl)⟩))
    cases hx : σ (xVar i) <;> cases hm' : σ (mVar i) <;> cases hM' : σ (MVar i) <;> simp_all
  · rcases sat_pair (hbase _ (Or.inr ⟨i, by omega, Or.inl rfl⟩)) with h | h <;> simp_all
  · rcases sat_pair (hbase _ (Or.inr ⟨i, by omega, Or.inr rfl⟩)) with h | h <;> simp_all
private lemma interval_of_clauses {n w : ℕ} {x m M : ℕ → Bool} (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (hx : ∀ i < n, x i = true ↔ m i = true ∧ M i = true)
    (hM_mono : ∀ i, i + 1 < n → M i = true → M (i + 1) = true)
    (hm_mono : ∀ i, i + 1 < n → m (i + 1) = true → m i = true) (hm_bd : m (w - 1) = true)
    (hM_bd : M (n - w) = true) (hmM : ∀ j < n - w, m (j + w) = true ↔ M j = false) :
    ∃ L : ℕ, L + w ≤ n ∧ ∀ i < n, x i = true ↔ L ≤ i ∧ i < L + w := by
  have hM_up i j (hij : i ≤ j) (hjn : j < n) (hMi : M i = true) : M j = true := by
    induction j with | zero => exact (show i = 0 by omega) ▸ hMi | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | _ <;>
        [exact hMi; exact hM_mono j hjn (ih (by omega) (by omega))]
  have hm_dn i j (hij : i ≤ j) (hjn : j < n) (hmj : m j = true) : m i = true := by
    induction j with | zero => exact (show i = 0 by omega) ▸ hmj | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | _ <;>
        [exact hmj; exact ih (by omega) (by omega) (hm_mono j hjn hmj)]
  have hex : ∃ L < n, M L = true := ⟨n - w, by omega, hM_bd⟩; classical
  let L := Nat.find hex; have hL_spec := Nat.find_spec hex
  have hL_le : L ≤ n - w := by by_contra h; exact Nat.find_min hex (by omega) ⟨by omega, hM_bd⟩
  have hM_iff i (hi : i < n) : M i = true ↔ L ≤ i :=
    ⟨fun hMi ↦ by by_contra h; exact Nat.find_min hex (by omega) ⟨hi, hMi⟩,
      fun hLi ↦ hM_up L i hLi hi hL_spec.2⟩
  have hm_iff i (hi : i < n) : m i = true ↔ i < L + w := by
    by_cases hiw : i < w
    · exact ⟨fun _ ↦ by omega, fun _ ↦ hm_dn i (w - 1) (by omega) (by omega) hm_bd⟩
    · rw [← show i - w + w = i by omega, hmM (i - w) (by omega)]
      have := hM_iff (i - w) (by omega); cases hMi : M (i - w) <;> simp_all <;> omega
  refine ⟨L, by omega, fun i hi ↦ ?_⟩; rw [hx i hi, hm_iff i hi, hM_iff i hi]; omega
private lemma satisfies_guardedWidth_extract {n K t w : ℕ} {b : Bool}
    {σ : ℕ → Bool} {mVar MVar : ℕ → ℕ} (hb : σ (satRotVar n K t) = b)
    (hsat : Computability.CNFFormula.Satisfies σ (guardedWidthClauses n K t b mVar MVar w)) :
    (1 ≤ w ∧ w ≤ n) ∧ σ (mVar (w - 1)) = true ∧ σ (MVar (n - w)) = true ∧
      (∀ j < n - w, σ (mVar (j + w)) = true ↔ σ (MVar j) = false) := by
  rw [guardedWidthClauses] at hsat; split_ifs at hsat with hw
  · simp only [Computability.CNFFormula.satisfies_iff, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hsat
    have hg : ¬ σ (satRotVar n K t) = !b := by rw [hb]; cases b <;> simp
    refine ⟨hw, (sat_pair (hsat _ (Or.inl (Or.inl (Or.inl rfl))))).resolve_left hg,
      (sat_pair (hsat _ (Or.inl (Or.inl (Or.inr rfl))))).resolve_left hg, fun j hj ↦ ?_⟩
    have h1 := (sat_triple (hsat _ (Or.inl (Or.inr ⟨j, hj, Or.inl rfl⟩)))).resolve_left hg
    have h2 := (sat_triple (hsat _ (Or.inl (Or.inr ⟨j, hj, Or.inr rfl⟩)))).resolve_left hg
    dsimp only at h1 h2; cases hm : σ (mVar (j + w)) <;> cases hM : σ (MVar j) <;> simp_all
  · obtain ⟨l, hl, hs⟩ := Computability.Clause.satisfies_iff.mp
      ((Computability.CNFFormula.satisfies_iff.mp hsat) _ List.mem_cons_self)
    rw [List.mem_singleton] at hl; subst hl; rw [Computability.Literal.satisfies_iff, hb] at hs
    cases b <;> cases hs
private lemma extract_axis_interval {n K t w : ℕ} {b : Bool} {σ : ℕ → Bool}
    {xVar mVar MVar : ℕ → ℕ} (hb : σ (satRotVar n K t) = b)
    (hbase : Computability.CNFFormula.Satisfies σ (axisIntervalBaseClauses n xVar mVar MVar))
    (hw : Computability.CNFFormula.Satisfies σ (guardedWidthClauses n K t b mVar MVar w)) :
    1 ≤ w ∧ ∃ L : ℕ, L + w ≤ n ∧ ∀ i < n, σ (xVar i) = true ↔ L ≤ i ∧ i < L + w :=
  have hb' := satisfies_axisIntervalBase xVar mVar MVar hbase
  have hw' := satisfies_guardedWidth_extract hb hw
  ⟨hw'.1.1, interval_of_clauses hw'.1.1 hw'.1.2 hb'.1 hb'.2.1 hb'.2.2 hw'.2.1 hw'.2.2.1 hw'.2.2.2⟩
private lemma extract_rect_of_sat {n K t h v : ℕ} {σ : ℕ → Bool}
    (hsat : Computability.CNFFormula.Satisfies σ (rectClauses n K t h v)) :
    ∃ R : GenIntRect 2, rectFits n n R ∧
      ((R.sideCard 0 = h ∧ R.sideCard 1 = v) ∨ (R.sideCard 0 = v ∧ R.sideCard 1 = h)) ∧
      (∀ i < n, σ (satXVar n K t i) = true ↔ R.lower 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ R.upper 0) ∧
      (∀ j < n, σ (satYVar n K t j) = true ↔ R.lower 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ R.upper 1) := by
  rw [rectClauses, sat_append, sat_append, sat_append, sat_append, sat_append] at hsat
  rcases hsat with ⟨⟨⟨⟨⟨hxb, hyb⟩, hxf⟩, hyf⟩, hxt⟩, hyt⟩
  have mk (w₁ w₂ : ℕ) (hdim : (w₁ = h ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = h))
      (hx : 1 ≤ w₁ ∧ ∃ Lx, Lx + w₁ ≤ n ∧ ∀ i < n,
        σ (satXVar n K t i) = true ↔ Lx ≤ i ∧ i < Lx + w₁)
      (hy : 1 ≤ w₂ ∧ ∃ Ly, Ly + w₂ ≤ n ∧ ∀ j < n,
        σ (satYVar n K t j) = true ↔ Ly ≤ j ∧ j < Ly + w₂) : ∃ R : GenIntRect 2, rectFits n n R ∧
        ((R.sideCard 0 = h ∧ R.sideCard 1 = v) ∨ (R.sideCard 0 = v ∧ R.sideCard 1 = h)) ∧
        (∀ i < n, σ (satXVar n K t i) = true ↔ R.lower 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ R.upper 0) ∧
        (∀ j < n, σ (satYVar n K t j) = true ↔ R.lower 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ R.upper 1) := by
    obtain ⟨hw1, Lx, hLx_bd, hLx_iff⟩ := hx; obtain ⟨hw2, Ly, hLy_bd, hLy_iff⟩ := hy
    exact ⟨mkGridRect Lx Ly w₁ w₂ hw1 hw2, (rectFits_mkGridRect_iff hw1 hw2).mpr ⟨hLx_bd, hLy_bd⟩,
      by simpa [mkGridRect_sideCard_zero, mkGridRect_sideCard_one] using hdim,
      fun i hi ↦ by rw [hLx_iff i hi]; simp; omega,
      fun j hj ↦ by rw [hLy_iff j hj]; simp; omega⟩
  cases hrot : σ (satRotVar n K t)
  · exact mk h v (Or.inl ⟨rfl, rfl⟩)
      (extract_axis_interval hrot hxb hxf) (extract_axis_interval hrot hyb hyf)
  · exact mk v h (Or.inr ⟨rfl, rfl⟩)
      (extract_axis_interval hrot hxb hxt) (extract_axis_interval hrot hyb hyt)
private lemma satisfies_guardedWidth_of_ne {n K t w : ℕ} {b : Bool}
    {σ : ℕ → Bool} {mVar MVar : ℕ → ℕ} (hne : σ (satRotVar n K t) ≠ b) :
    Computability.CNFFormula.Satisfies σ (guardedWidthClauses n K t b mVar MVar w) := by
  have hg : σ (satRotVar n K t) = !b := by cases hb : σ (satRotVar n K t) <;> cases b <;> simp_all
  rw [Computability.CNFFormula.satisfies_iff]; intro c hc; rw [guardedWidthClauses] at hc
  split_ifs at hc
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hc
    rcases hc with ((rfl | rfl) | ⟨j, _, rfl | rfl⟩) | ⟨i, _, rfl | rfl⟩ <;>
      exact sat_lit (satRotVar n K t, !b) List.mem_cons_self hg
  · rw [List.mem_singleton] at hc; subst hc; exact sat_lit (satRotVar n K t, !b) (by simp) hg
private lemma satisfies_guardedWidth_of_interval {n K t w L : ℕ} {b : Bool}
    {σ : ℕ → Bool} {mVar MVar : ℕ → ℕ} (hw1 : 1 ≤ w) (hLn : L + w ≤ n)
    (hm : ∀ i < n, σ (mVar i) = decide (i < L + w))
    (hM : ∀ i < n, σ (MVar i) = decide (L ≤ i)) :
    Computability.CNFFormula.Satisfies σ (guardedWidthClauses n K t b mVar MVar w) := by
  rw [guardedWidthClauses, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw1, by omega⟩ h,
    Computability.CNFFormula.satisfies_iff]; intro c hc
  have sat2 i (hi : i < n - w) b0 (h1 : (mVar (i + w), b0) ∈ c) (h2 : (MVar i, b0) ∈ c) := by
    by_cases h : i < L <;> cases b0 <;> [exact sat_df h2 (hM i (by omega)) (by omega);
      exact sat_dt h1 (hm (i + w) (by omega)) (by omega);
      exact sat_df h1 (hm (i + w) (by omega)) (by omega);
      exact sat_dt h2 (hM i (by omega)) (by omega)]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hc
  rcases hc with ((rfl | rfl) | ⟨j, hj, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩
  · exact sat_dt (by simp) (hm (w - 1) (by omega)) (by omega)
  · exact sat_dt (by simp) (hM (n - w) (by omega)) (by omega)
  · exact sat2 j hj false (by simp) (by simp)
  · exact sat2 j hj true (by simp) (by simp)
  · exact sat2 i hi false (by simp) (by simp)
  · exact sat2 i hi true (by simp) (by simp)
private lemma satisfies_axisIntervalBase_of_interval {n L w : ℕ}
    {σ : ℕ → Bool} {xVar mVar MVar : ℕ → ℕ}
    (hx : ∀ i < n, σ (xVar i) = decide (L ≤ i ∧ i < L + w))
    (hm : ∀ i < n, σ (mVar i) = decide (i < L + w))
    (hM : ∀ i < n, σ (MVar i) = decide (L ≤ i)) :
    Computability.CNFFormula.Satisfies σ (axisIntervalBaseClauses n xVar mVar MVar) := by
  rw [Computability.CNFFormula.satisfies_iff]; intro c hc
  have imp {u v : ℕ} {P Q : Prop} [Decidable P] [Decidable Q] (hu : σ u = decide P)
      (hv : σ v = decide Q) (hpq : P → Q) (h1 : (u, false) ∈ c) (h2 : (v, true) ∈ c) :=
    if h : P then sat_dt h2 hv (hpq h) else sat_df h1 hu h
  simp only [axisIntervalBaseClauses, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · exact imp (hx i hi) (hm i hi) And.right (by simp) (by simp)
  · exact imp (hx i hi) (hM i hi) And.left (by simp) (by simp)
  · by_cases h1 : i < L + w
    · by_cases h2 : L ≤ i <;>
        [exact sat_dt (by simp) (hx i hi) ⟨h2, h1⟩; exact sat_df (by simp) (hM i hi) h2]
    · exact sat_df (by simp) (hm i hi) h1
  · exact imp (hM i (by omega)) (hM (i + 1) (by omega)) (by omega) (by simp) (by simp)
  · exact imp (hm (i + 1) (by omega)) (hm i (by omega)) (by omega) (by simp) (by simp)
private def packGridCell (Lx Ly wx hy : ℕ → ℕ) (s t i : ℕ) : Bool :=
  match s with
  | 0 => decide (Lx t ≤ i ∧ i < Lx t + wx t) | 1 => decide (Ly t ≤ i ∧ i < Ly t + hy t)
  | 2 => decide (i < Lx t + wx t) | 3 => decide (Lx t ≤ i)
  | 4 => decide (i < Ly t + hy t) | _ => decide (Ly t ≤ i)
private lemma packAssign_satisfies_rectClauses {n K t h v : ℕ} (Lx Ly wx hy : ℕ → ℕ)
    (hwx : 1 ≤ wx t) (hhy : 1 ≤ hy t) (hLx : Lx t + wx t ≤ n) (hLy : Ly t + hy t ≤ n)
    (hdim : (wx t = h ∧ hy t = v) ∨ (wx t = v ∧ hy t = h))
    {σ : ℕ → Bool} (hrot : σ (satRotVar n K t) = !decide (wx t = h ∧ hy t = v))
    (hslot : ∀ s < 6, ∀ i < n, σ (satGridVar n K s t i) = packGridCell Lx Ly wx hy s t i) :
    Computability.CNFFormula.Satisfies σ (rectClauses n K t h v) := by
  have hbx := satisfies_axisIntervalBase_of_interval (fun i hi ↦ hslot 0 (by omega) i hi)
    (fun i hi ↦ hslot 2 (by omega) i hi) (fun i hi ↦ hslot 3 (by omega) i hi)
  have hby := satisfies_axisIntervalBase_of_interval (fun j hj ↦ hslot 1 (by omega) j hj)
    (fun j hj ↦ hslot 4 (by omega) j hj) (fun j hj ↦ hslot 5 (by omega) j hj)
  have gw_x (b : Bool) := satisfies_guardedWidth_of_interval (K := K) (t := t) (b := b) hwx hLx
    (fun i hi ↦ hslot 2 (by omega) i hi) (fun i hi ↦ hslot 3 (by omega) i hi)
  have gw_y (b : Bool) := satisfies_guardedWidth_of_interval (K := K) (t := t) (b := b) hhy hLy
    (fun j hj ↦ hslot 4 (by omega) j hj) (fun j hj ↦ hslot 5 (by omega) j hj)
  rw [rectClauses, sat_append, sat_append, sat_append, sat_append, sat_append]
  cases hrot_val : σ (satRotVar n K t)
  · obtain ⟨rfl, rfl⟩ : wx t = h ∧ hy t = v := by rw [hrot] at hrot_val; simpa using hrot_val
    exact ⟨⟨⟨⟨⟨hbx, hby⟩, gw_x false⟩, gw_y false⟩,
      satisfies_guardedWidth_of_ne (by simp [hrot_val])⟩,
      satisfies_guardedWidth_of_ne (by simp [hrot_val])⟩
  · obtain ⟨rfl, rfl⟩ : wx t = v ∧ hy t = h :=
      hdim.resolve_left fun ha ↦ by rw [hrot, decide_eq_true ha] at hrot_val; cases hrot_val
    exact ⟨⟨⟨⟨⟨hbx, hby⟩, satisfies_guardedWidth_of_ne (by simp [hrot_val])⟩,
      satisfies_guardedWidth_of_ne (by simp [hrot_val])⟩, gw_x true⟩, gw_y true⟩
private def packAssign (n K : ℕ) (Lx Ly wx hy : ℕ → ℕ) (rot : ℕ → Bool) (v : ℕ) : Bool :=
  let B := K * n
  if v < 6 * B then packGridCell Lx Ly wx hy (v / B) ((v % B) / n) ((v % B) % n)
  else if v < 6 * B + K then rot (v - 6 * B)
  else let r := v - (6 * B + K); decide (∃ i < n,
    Lx (r / K) ≤ i ∧ i < Lx (r / K) + wx (r / K) ∧ Lx (r % K) ≤ i ∧ i < Lx (r % K) + wx (r % K))
private lemma packAssign_slot {n K s t i : ℕ} (Lx Ly wx hy : ℕ → ℕ) (rot : ℕ → Bool)
    (hs : s < 6) (ht : t < K) (hi : i < n) :
    packAssign n K Lx Ly wx hy rot (satGridVar n K s t i) = packGridCell Lx Ly wx hy s t i := by
  have hu := mul_add_lt ht hi
  obtain ⟨h1, h2⟩ := mul_add_div_mod (a := s) hu; obtain ⟨h3, h4⟩ := mul_add_div_mod (a := t) hi
  rw [satGridVar, packAssign]; dsimp only
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (mul_add_lt hs hu) hn), h1, h2, h3, h4]
private lemma packAssign_rot {n K t : ℕ} (Lx Ly wx hy : ℕ → ℕ) (rot : ℕ → Bool) (ht : t < K) :
    packAssign n K Lx Ly wx hy rot (satRotVar n K t) = rot t := by
  rw [satRotVar, packAssign]; dsimp only
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
    show 6 * (K * n) + t - 6 * (K * n) = t by omega]
private lemma packAssign_c {n K t₁ t₂ : ℕ} (Lx Ly wx hy : ℕ → ℕ) (rot : ℕ → Bool) (ht₂ : t₂ < K) :
    packAssign n K Lx Ly wx hy rot (satCVar n K t₁ t₂) =
      decide (∃ i < n, Lx t₁ ≤ i ∧ i < Lx t₁ + wx t₁ ∧ Lx t₂ ≤ i ∧ i < Lx t₂ + wx t₂) := by
  obtain ⟨hd, hm⟩ := mul_add_div_mod (a := t₁) ht₂; rw [satCVar, packAssign]; dsimp only
  rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega),
    show 6 * (K * n) + K + (t₁ * K + t₂) - (6 * (K * n) + K) = t₁ * K + t₂ by omega, hd, hm]
private lemma mem_rect_toFinset_of_pack {n ix iy : ℕ} {R : GenIntRect 2}
    (hb : 0 ≤ R.lower 0 ∧ R.upper 0 < n ∧ 0 ≤ R.lower 1 ∧ R.upper 1 < n)
    (hx1 : (R.lower 0).toNat ≤ ix) (hx2 : ix < (R.lower 0).toNat + R.sideCard 0)
    (hy1 : (R.lower 1).toNat ≤ iy) (hy2 : iy < (R.lower 1).toNat + R.sideCard 1) :
    (![(ix : ℤ), (iy : ℤ)] : Fin 2 → ℤ) ∈ R.toFinset := by
  rw [GenIntRect.mem_toFinset]; have := R.natCast_sideCard 0; have := R.natCast_sideCard 1
  intro k; fin_cases k <;> simp <;> omega

/-- Main SAT encoding correctness theorem (`sat.tex:82-196`): `repairedPackingCNF n dims` is
satisfiable iff `dims` admits a non-overlapping (possibly `90°`-rotated) placement of rectangles in
the `n × n` grid. -/
theorem repairedPackingCNF_satisfiable_iff (n : ℕ) (dims : List (ℕ × ℕ)) :
    (∃ σ : ℕ → Bool, Computability.CNFFormula.Satisfies σ (repairedPackingCNF n dims)) ↔
      ∃ rects : List (GenIntRect 2), rects.length = dims.length ∧
        (∀ i (hi : i < dims.length) (hir : i < rects.length), rectFits n n (rects[i]'hir) ∧
          (((rects[i]'hir).sideCard 0 = dims[i].1 ∧ (rects[i]'hir).sideCard 1 = dims[i].2) ∨
            ((rects[i]'hir).sideCard 0 = dims[i].2 ∧ (rects[i]'hir).sideCard 1 = dims[i].1))) ∧
        rects.Pairwise (fun A B ↦ Disjoint A.toFinset B.toFinset) := by
  constructor
  · rintro ⟨σ, hsat⟩; rw [repairedPackingCNF_def, Computability.CNFFormula.satisfies_iff] at hsat
    have hrect (t : Fin dims.length) := extract_rect_of_sat
      (Computability.CNFFormula.satisfies_iff.mpr fun c hc ↦
        hsat c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hc⟩)))
    choose R_fn hR_fit hR_dim hR_x hR_y using hrect
    refine ⟨(List.finRange dims.length).map R_fn, by simp, fun i hi _ ↦ by
      simpa using ⟨hR_fit ⟨i, hi⟩, hR_dim ⟨i, hi⟩⟩, ?_⟩
    rw [List.pairwise_iff_getElem]; intro t₁ t₂ ht₁ ht₂ h12
    simp only [List.length_map, List.length_finRange] at ht₁ ht₂
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Finset.disjoint_left]
    intro p hp₁ hp₂
    have hbox := mem_gridBoxFinset_iff.mp ((rectFits_iff.mp (hR_fit ⟨t₁, ht₁⟩)) hp₁)
    rw [GenIntRect.mem_toFinset] at hp₁ hp₂
    have hx₁ := (hR_x ⟨t₁, ht₁⟩ (p 0).toNat (by omega)).mpr (by have := hp₁ 0; omega)
    have hx₂ := (hR_x ⟨t₂, ht₂⟩ (p 0).toNat (by omega)).mpr (by have := hp₂ 0; omega)
    have hy₁ := (hR_y ⟨t₁, ht₁⟩ (p 1).toNat (by omega)).mpr (by have := hp₁ 1; omega)
    have hy₂ := (hR_y ⟨t₂, ht₂⟩ (p 1).toNat (by omega)).mpr (by have := hp₂ 1; omega)
    have hov : Computability.CNFFormula.Satisfies σ (pairOverlapClauses n dims.length t₁ t₂) :=
      Computability.CNFFormula.satisfies_iff.mpr fun c hc ↦ hsat c (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t₂, List.mem_range.mpr ht₂, List.mem_flatMap.mpr
          ⟨t₁, List.mem_range.mpr h12, hc⟩⟩))
    simp only [pairOverlapClauses, Computability.CNFFormula.satisfies_iff, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hov
    rcases sat_triple (hov _ ⟨(p 0).toNat, by omega, Or.inl rfl⟩) with h | h | h <;>
      rcases sat_triple (hov _ ⟨(p 1).toNat, by omega, Or.inr rfl⟩) with k | k | k <;> simp_all
  · rintro ⟨rects, hlen, hprops, hpair⟩
    let Lx (t : ℕ) := rects[t]?.elim 0 fun R ↦ (R.lower 0).toNat
    let Ly (t : ℕ) := rects[t]?.elim 0 fun R ↦ (R.lower 1).toNat
    let wx (t : ℕ) := rects[t]?.elim 0 fun R ↦ R.sideCard 0
    let hy (t : ℕ) := rects[t]?.elim 0 fun R ↦ R.sideCard 1
    let rot (t : ℕ) := !decide (wx t = (dims[t]?.getD (0, 0)).1 ∧ hy t = (dims[t]?.getD (0, 0)).2)
    have hσ s t i (hs : s < 6) (ht : t < dims.length) (hi : i < n) :=
      packAssign_slot Lx Ly wx hy rot hs ht hi
    have hbounds t (ht : t < dims.length) := rectFits_iff_bounds.mp (hprops t ht (by omega)).1
    have hxy_eq t (ht : t < dims.length) : Lx t = ((rects[t]'(by omega)).lower 0).toNat ∧
        wx t = (rects[t]'(by omega)).sideCard 0 ∧ Ly t = ((rects[t]'(by omega)).lower 1).toNat ∧
        hy t = (rects[t]'(by omega)).sideCard 1 := by
      simp [Lx, Ly, wx, hy, List.getElem?_eq_getElem (by omega : t < rects.length)]
    refine ⟨packAssign n dims.length Lx Ly wx hy rot,
      Computability.CNFFormula.satisfies_iff.mpr fun c hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨t, _, hct⟩ := List.mem_flatMap.mp hc
      have hbd := hbounds t.1 t.2; have heq := hxy_eq t.1 t.2
      have := (rects[t.1]'(by omega)).natCast_sideCard 0
      have := (rects[t.1]'(by omega)).natCast_sideCard 1
      exact Computability.CNFFormula.satisfies_iff.mp (packAssign_satisfies_rectClauses Lx Ly wx hy
        (heq.2.1 ▸ (rects[t.1]'(by omega)).one_le_sideCard 0)
        (heq.2.2.2 ▸ (rects[t.1]'(by omega)).one_le_sideCard 1) (by omega) (by omega)
        (by rw [heq.2.1, heq.2.2.2]; exact (hprops t.1 t.2 (by omega)).2)
        (by rw [packAssign_rot Lx Ly wx hy rot t.2]; simp [rot])
        fun s hs i hi ↦ hσ s t.1 i hs t.2 hi) c hct
    · simp only [allOverlapClauses, List.mem_flatMap, List.mem_range, pairOverlapClauses,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨t₂, ht₂, t₁, ht₁, i, hi, rfl | rfl⟩ := hc
      · by_cases hx1 : Lx t₁ ≤ i ∧ i < Lx t₁ + wx t₁
        · by_cases hx2 : Lx t₂ ≤ i ∧ i < Lx t₂ + wx t₂ <;>
            [exact sat_dt (by simp) (packAssign_c Lx Ly wx hy rot ht₂)
              ⟨i, hi, hx1.1, hx1.2, hx2.1, hx2.2⟩;
             exact sat_df (by simp [satXVar]) (hσ 0 t₂ i (by omega) ht₂ hi) hx2]
        · exact sat_df (by simp [satXVar]) (hσ 0 t₁ i (by omega) (ht₁.trans ht₂) hi) hx1
      · by_cases hy1 : Ly t₁ ≤ i ∧ i < Ly t₁ + hy t₁
        · by_cases hy2 : Ly t₂ ≤ i ∧ i < Ly t₂ + hy t₂
          · refine sat_lit (satCVar n dims.length t₁ t₂, false) (by simp) ?_
            rw [packAssign_c Lx Ly wx hy rot ht₂, decide_eq_false_iff_not]
            rintro ⟨ix, _, hix1, hix1', hix2, hix2'⟩
            simp only [hxy_eq t₁ (ht₁.trans ht₂), hxy_eq t₂ ht₂] at hix1 hix1' hix2 hix2' hy1 hy2
            exact Finset.disjoint_left.mp
              (List.pairwise_iff_getElem.mp hpair t₁ t₂ (by omega) (by omega) ht₁)
              (mem_rect_toFinset_of_pack (hbounds t₁ (ht₁.trans ht₂)) hix1 hix1' hy1.1 hy1.2)
              (mem_rect_toFinset_of_pack (hbounds t₂ ht₂) hix2 hix2' hy2.1 hy2.2)
          · exact sat_df (by simp [satYVar]) (hσ 1 t₂ i (by omega) ht₂ hi) hy2
        · exact sat_df (by simp [satYVar]) (hσ 1 t₁ i (by omega) (ht₁.trans ht₂) hi) hy1
private lemma sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L[i.1]) := by
  induction L with | nil => simp | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (as.length + 1) ↦ f ((a :: as)[i.1])).symm
private lemma isValidSequence_of_pairwise {n : ℕ} (ms : List (GenIntRect 2))
    (hfit : ∀ i (hi : i < ms.length), rectFits n n (ms[i]'hi)) (harea : ∀ i (hi : i < ms.length),
      (ms[i]'hi).toFinset.card = 1 + i ∨ (ms[i]'hi).toFinset.card = 1 + i + 1)
    (hpair : ms.Pairwise fun A B ↦ Disjoint A.toFinset B.toFinset) :
    IsValidSequenceFrom n n (Matrix.of fun _ _ ↦ false) 1 ms := by
  intro i hi; refine ⟨by omega, hfit i hi, harea i hi, Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  simp only [mem_usedAfter_iff, matrixUsedCells_false, Finset.notMem_empty, false_or] at hx2
  obtain ⟨S, hSm, hxS⟩ := hx2; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hSm
  have hj_lt : j < i := by rw [List.length_take] at hj; omega
  rw [List.getElem_take] at hxS
  exact Finset.disjoint_left.mp
    (List.pairwise_iff_getElem.mp hpair j i (hj_lt.trans hi) hi hj_lt) hxS hx1

/-- Two-stage characterization of `AdmitsPerfectPacking n n` (`sat.tex:33-41`): an `n × n` grid
admits a perfect packing iff Stage (i) (`rectDP`) accepts and some valid `(K n n, n^2, n)`-rectangle
selection yields a satisfiable `repairedPackingCNF`. -/
theorem admitsPerfectPacking_iff_exists_rectDP_and_sat (n : ℕ) :
    AdmitsPerfectPacking n n ↔ rectDP n (K n n) (n ^ 2) = true ∧
      ∃ dims : List (ℕ × ℕ), IsValidRectSelection (K n n) (n ^ 2) n dims ∧
        ∃ σ : ℕ → Bool, Computability.CNFFormula.Satisfies σ (repairedPackingCNF n dims) := by
  constructor
  · rintro ⟨moves, hpack⟩
    have hlen : moves.length = K n n := K_eq_of_isPerfectPacking hpack
    obtain ⟨hval, hcov⟩ := isPerfectPackingFrom_iff.mp (isPerfectPacking_iff.mp hpack)
    let dims : List (ℕ × ℕ) := moves.map fun R ↦ (R.sideCard 0, R.sideCard 1)
    have hdims_len : dims.length = K n n := by simp [dims, hlen]
    have hsum_eq : (dims.map fun p ↦ p.1 * p.2).sum = n ^ 2 := by
      have hcard := card_usedAfter_of_valid hval
      rw [hcov, card_gridBoxFinset, matrixUsedCells_false, Finset.card_empty, zero_add] at hcard
      rw [show (dims.map fun p ↦ p.1 * p.2) = moves.map fun R ↦ R.toFinset.card by
        simp [dims, GenIntRect.card_toFinset, Fin.prod_univ_two], sum_map_eq_sum_fin, ← hcard]; ring
    have hsel : IsValidRectSelection (K n n) (n ^ 2) n dims := ⟨hdims_len, fun i hi ↦ by
      have hi' : i < moves.length := by simpa [dims] using hi
      obtain ⟨_, hfit, _, _⟩ := hval i hi'; have hs := sideCard_le_of_rectFits hfit
      have := (moves[i]'hi').card_toFinset; simp only [Fin.prod_univ_two] at this
      simpa [dims] using ⟨(moves[i]'hi').one_le_sideCard 0, (moves[i]'hi').one_le_sideCard 1,
        hs.1, hs.2, by omega⟩, hsum_eq⟩
    have hpair : moves.Pairwise (fun A B ↦ Disjoint A.toFinset B.toFinset) :=
      List.pairwise_iff_getElem.mpr fun j i hj hi hji ↦ Finset.disjoint_left.mpr fun x hxj hxi ↦
        Finset.disjoint_left.mp (hval i hi).2.2.2 hxi ((mem_usedAfter_iff _ _ _).mpr (Or.inr
          ⟨moves[j], List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by simp⟩, hxj⟩))
    obtain ⟨σ, hsat⟩ := (repairedPackingCNF_satisfiable_iff n dims).mpr
      ⟨moves, hdims_len ▸ hlen, fun i hi hir ↦ ⟨(hval i hir).2.1, Or.inl (by simp [dims])⟩, hpair⟩
    exact ⟨(rectDP_eq_true_iff n (K n n) (n ^ 2)).mpr ⟨dims, hsel⟩, dims, hsel, σ, hsat⟩
  · rintro ⟨_, dims, hsel, σ, hsat⟩
    obtain ⟨rects, hlen, hprops, hpair⟩ := (repairedPackingCNF_satisfiable_iff n dims).mp ⟨σ, hsat⟩
    have harea_eq i (hi : i < rects.length) :
        (rects[i]'hi).toFinset.card = dims[i].1 * dims[i].2 := by
      rw [GenIntRect.card_toFinset, Fin.prod_univ_two]
      rcases (hprops i (by omega) hi).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        [rw [h0, h1]; rw [h0, h1, mul_comm]]
    have hval := isValidSequence_of_pairwise rects (fun i hi ↦ (hprops i (by omega) hi).1)
      (fun i hi ↦ by have := harea_eq i hi; rcases (hsel.2.1 i (by omega)).2.2.2.2 with ha | ha <;>
        [left; right] <;> omega) hpair
    refine ⟨rects, hval, Finset.eq_of_subset_of_card_le
      (usedAfter_subset_gridBoxFinset _ rects fun R hR ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR; exact (hprops i (by omega) hi).1) ?_⟩
    have hcard_used := card_usedAfter_of_valid hval
    rw [matrixUsedCells_false, Finset.card_empty, zero_add] at hcard_used
    have hcard_list : rects.map (fun R ↦ R.toFinset.card) = dims.map (fun p ↦ p.1 * p.2) :=
      List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ by simpa using harea_eq i (by simpa using hi₁)
    rw [hcard_used, ← sum_map_eq_sum_fin (L := rects) (f := fun R ↦ R.toFinset.card),
      hcard_list, hsel.2.2, card_gridBoxFinset]; nlinarith

end Papers.arxiv_2403_12195
