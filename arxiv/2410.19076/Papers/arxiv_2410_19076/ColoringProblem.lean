module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19076.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# The Support-Restricted Linear Program, $g^*(r)$, and Structural Lemmas

Formalizes the support-restricted linear programs $h_r(P_1, P_2)$, the asymptotic extremal value
$g^*(r) = \min_{(P_1, P_2)} h_r(P_1, P_2)$, its equivalence with the nonlinear coloring problem,
and the foundational structural lemmas (Lemmas 1, 2, and 5; Definitions 7 and 8) used across
Sections 4–8.

## Main declarations

- **LP formulation and $g^*(r)$**: `LPIndex`, `lpA`, `lpB`, `lpM`, `lpPack`, `lpFeasibleSet`,
  `lpFeasibleSet_empty_left`, `lpFeasibleSet_empty_right`, `isCompact_lpFeasibleSet`,
  `supportLPValue`, `exists_min_lpFeasibleSet`, `bipartiteAsymptoticMonoTouch`,
  `IsOptimalColoringSolution`, `exists_optimal_coloringSolution`,
  `bipartiteAsymptoticMonoTouch_eq_sInf`, `bipartiteAsymptoticMonoTouch_le_of_solution`,
  `le_bipartiteAsymptoticMonoTouch_of_forall`, `le_bipartiteAsymptoticMonoTouch_of_le_imp`, and
  `bipartiteAsymptoticMonoTouch_le_three_halves`.
- **Symmetry and structural lemmas**: `IsColoringSolution.swap`, `IsColoringSolution.perm`,
  `colorMarginal_perm`, `IsColoringSolution.apply_empty_eq_zero`,
  `IsColoringSolution.one_le_sum_colorMarginal_right_of_pos`,
  `IsColoringSolution.one_le_sum_colorMarginal_left_of_pos`, `sum_mul_colorMarginal_ge_one`
  (Lemma 1), `sum_colorMarginal_eq_sum_card_mul` (Lemma 2), `sum_add_colorMarginal_eq`,
  `familyWeight`, `upwardClosure`, `familyWeight_upwardClosure_singleton`, and
  `IsColoringSolution.eq_zero_of_card_le_of_add_lt_inv` (Lemma 5).

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 3, Definition 6 and equivalence proof (lines 321–334): `lpFeasibleSet`,
  `supportLPValue`, `bipartiteAsymptoticMonoTouch`, `bipartiteAsymptoticMonoTouch_eq_sInf`.
- Section 4, Lemma 1 (lines 407–436): `sum_mul_colorMarginal_ge_one`.
- Section 5, Lemma 2 (lines 595–616): `sum_colorMarginal_eq_sum_card_mul`,
  `sum_add_colorMarginal_eq`.
- Section 5, Definitions 7–8 (lines 620–634): `familyWeight`, `upwardClosure`,
  `familyWeight_upwardClosure_singleton`.
- Section 5, Lemma 5 (lines 831–842): `IsColoringSolution.eq_zero_of_card_le_of_add_lt_inv`.

## Formalization Notes

In Section 3 (line 321), the definition of $h_r(P_1, P_2)$ states that the support-restricted
linear program is feasible whenever no $R_1 \in P_1$ and $R_2 \in P_2$ are disjoint; however,
when $P_1 = \emptyset$ or $P_2 = \emptyset$, the support constraints force $\sum a(R)^* = 0$ or
$\sum b(R)^* = 0$, contradicting constraint (2) (`lpFeasibleSet_empty_left`,
`lpFeasibleSet_empty_right`). Including `P₁ = ∅ ∨ P₂ = ∅` in the `2`-valued branch of
`supportLPValue` repairs $h_r$ without changing $g^*(r)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Support-Restricted Linear Programs, $h_r(P_1, P_2)$, and $g^*(r)$ -/

/-- Coordinate index type for the variables `(a(R), b(R), m)` of the coloring LP. -/
abbrev LPIndex (r : ℕ) : Type := Finset (Fin r) ⊕ Finset (Fin r) ⊕ Unit

/-- Extract the column-weight coordinate `a(R)` from an LP vector `x`. -/
def lpA {r : ℕ} (x : LPIndex r → ℝ) (R : Finset (Fin r)) : ℝ :=
  x (Sum.inl R)

/-- Unfolding identity for `lpA`. -/
theorem lpA_def {r : ℕ} (x : LPIndex r → ℝ) (R : Finset (Fin r)) :
    lpA x R = x (Sum.inl R) := by
  unfold lpA
  rfl

/-- Extract the row-weight coordinate `b(R)` from an LP vector `x`. -/
def lpB {r : ℕ} (x : LPIndex r → ℝ) (R : Finset (Fin r)) : ℝ :=
  x (Sum.inr (Sum.inl R))

/-- Unfolding identity for `lpB`. -/
theorem lpB_def {r : ℕ} (x : LPIndex r → ℝ) (R : Finset (Fin r)) :
    lpB x R = x (Sum.inr (Sum.inl R)) := by
  unfold lpB
  rfl

/-- Extract the objective coordinate `m` from an LP vector `x`. -/
def lpM {r : ℕ} (x : LPIndex r → ℝ) : ℝ :=
  x (Sum.inr (Sum.inr ()))

/-- Unfolding identity for `lpM`. -/
theorem lpM_def {r : ℕ} (x : LPIndex r → ℝ) :
    lpM x = x (Sum.inr (Sum.inr ())) := by
  unfold lpM
  rfl

/-- Pack `(a, b, m)` into an LP vector in `LPIndex r → ℝ`. -/
def lpPack {r : ℕ} (a b : Finset (Fin r) → ℝ) (m : ℝ) : LPIndex r → ℝ :=
  Sum.elim a (Sum.elim b (fun _ ↦ m))

/-- Unfolding identity for `lpPack`. -/
theorem lpPack_def {r : ℕ} (a b : Finset (Fin r) → ℝ) (m : ℝ) :
    lpPack a b m = Sum.elim a (Sum.elim b (fun _ ↦ m)) := by
  unfold lpPack
  rfl

@[simp, grind =]
theorem lpA_lpPack {r : ℕ} (a b : Finset (Fin r) → ℝ) (m : ℝ) (R : Finset (Fin r)) :
    lpA (lpPack a b m) R = a R := by
  rw [lpA_def, lpPack_def]
  rfl

@[simp, grind =]
theorem lpB_lpPack {r : ℕ} (a b : Finset (Fin r) → ℝ) (m : ℝ) (R : Finset (Fin r)) :
    lpB (lpPack a b m) R = b R := by
  rw [lpB_def, lpPack_def]
  rfl

@[simp, grind =]
theorem lpM_lpPack {r : ℕ} (a b : Finset (Fin r) → ℝ) (m : ℝ) :
    lpM (lpPack a b m) = m := by
  rw [lpM_def, lpPack_def]
  rfl

@[simp]
theorem lpPack_lpA_lpB_lpM {r : ℕ} (x : LPIndex r → ℝ) :
    lpPack (lpA x) (lpB x) (lpM x) = x := by
  ext k
  rcases k with R | R | ⟨⟩
  · rw [lpPack_def, Sum.elim_inl, lpA_def]
  · rw [lpPack_def, Sum.elim_inr, Sum.elim_inl, lpB_def]
  · rw [lpPack_def, Sum.elim_inr, Sum.elim_inr, lpM_def]

/-- Feasible polytope of the support-restricted linear program for `(P₁, P₂)`: weights
`a(R), b(R) ∈ [0, 1]` with `∑ R, a(R) = ∑ R, b(R) = 1`, objective bound `m ∈ [0, 2]` with
`a_i + b_i ≤ m` for every color `i`, and support restrictions `a(R) = 0` for `R ∉ P₁`, `b(R) = 0`
for `R ∉ P₂`. -/
def lpFeasibleSet (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) : Set (LPIndex r → ℝ) :=
  {x | (∀ R, 0 ≤ lpA x R ∧ lpA x R ≤ 1) ∧
    (∀ R, 0 ≤ lpB x R ∧ lpB x R ≤ 1) ∧
    (0 ≤ lpM x ∧ lpM x ≤ 2) ∧
    (∑ R, lpA x R = 1) ∧
    (∑ R, lpB x R = 1) ∧
    (∀ i : Fin r, colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x) ∧
    (∀ R, R ∉ P₁ → lpA x R = 0) ∧
    (∀ R, R ∉ P₂ → lpB x R = 0)}

/-- Unfolding identity for `lpFeasibleSet`. -/
theorem lpFeasibleSet_def (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) :
    lpFeasibleSet r P₁ P₂ =
      {x | (∀ R, 0 ≤ lpA x R ∧ lpA x R ≤ 1) ∧
        (∀ R, 0 ≤ lpB x R ∧ lpB x R ≤ 1) ∧
        (0 ≤ lpM x ∧ lpM x ≤ 2) ∧
        (∑ R, lpA x R = 1) ∧
        (∑ R, lpB x R = 1) ∧
        (∀ i : Fin r, colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x) ∧
        (∀ R, R ∉ P₁ → lpA x R = 0) ∧
        (∀ R, R ∉ P₂ → lpB x R = 0)} := by
  unfold lpFeasibleSet
  rfl

@[simp, grind =]
theorem mem_lpFeasibleSet_iff {r : ℕ} {P₁ P₂ : Finset (Finset (Fin r))} {x : LPIndex r → ℝ} :
    x ∈ lpFeasibleSet r P₁ P₂ ↔
      (∀ R, 0 ≤ lpA x R ∧ lpA x R ≤ 1) ∧
      (∀ R, 0 ≤ lpB x R ∧ lpB x R ≤ 1) ∧
      (0 ≤ lpM x ∧ lpM x ≤ 2) ∧
      (∑ R, lpA x R = 1) ∧
      (∑ R, lpB x R = 1) ∧
      (∀ i : Fin r, colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x) ∧
      (∀ R, R ∉ P₁ → lpA x R = 0) ∧
      (∀ R, R ∉ P₂ → lpB x R = 0) := by
  rw [lpFeasibleSet_def]
  rfl

/-- Empty-support infeasibility witness on the left: when `P₁ = ∅`, no pair `(R₁, R₂) ∈ P₁ × P₂`
is disjoint, yet the support-restricted linear program `lpFeasibleSet r ∅ P₂` is empty. -/
theorem lpFeasibleSet_empty_left (r : ℕ) (P₂ : Finset (Finset (Fin r))) :
    (∀ R₁ ∈ (∅ : Finset (Finset (Fin r))), ∀ R₂ ∈ P₂, ¬ Disjoint R₁ R₂) ∧
      lpFeasibleSet r ∅ P₂ = ∅ := by
  refine ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  rw [mem_lpFeasibleSet_iff] at hx
  have hsum : ∑ R : Finset (Fin r), lpA x R = 0 :=
    Finset.sum_eq_zero fun R _ ↦ hx.2.2.2.2.2.2.1 R (Finset.notMem_empty R)
  linarith [hx.2.2.2.1]

/-- Symmetric empty-support witness when `P₂ = ∅`. -/
theorem lpFeasibleSet_empty_right (r : ℕ) (P₁ : Finset (Finset (Fin r))) :
    (∀ R₁ ∈ P₁, ∀ R₂ ∈ (∅ : Finset (Finset (Fin r))), ¬ Disjoint R₁ R₂) ∧
      lpFeasibleSet r P₁ ∅ = ∅ := by
  refine ⟨fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h), Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  rw [mem_lpFeasibleSet_iff] at hx
  have hsum : ∑ R : Finset (Fin r), lpB x R = 0 :=
    Finset.sum_eq_zero fun R _ ↦ hx.2.2.2.2.2.2.2 R (Finset.notMem_empty R)
  linarith [hx.2.2.2.2.1]

/-- `lpFeasibleSet r P₁ P₂` is nonempty whenever both `P₁` and `P₂` are nonempty. -/
theorem lpFeasibleSet_nonempty {r : ℕ} {P₁ P₂ : Finset (Finset (Fin r))}
    (h₁ : P₁.Nonempty) (h₂ : P₂.Nonempty) :
    (lpFeasibleSet r P₁ P₂).Nonempty := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  let a : Finset (Fin r) → ℝ := fun R ↦ if R = R₁ then 1 else 0
  let b : Finset (Fin r) → ℝ := fun R ↦ if R = R₂ then 1 else 0
  refine ⟨lpPack a b 2, ?_⟩
  rw [mem_lpFeasibleSet_iff]
  have ha_eq : lpA (lpPack a b 2) = a := funext fun R ↦ lpA_lpPack a b 2 R
  have hb_eq : lpB (lpPack a b 2) = b := funext fun R ↦ lpB_lpPack a b 2 R
  rw [ha_eq, hb_eq, lpM_lpPack]
  refine ⟨fun R ↦ ?_, fun R ↦ ?_, by norm_num, ?_, ?_, fun i ↦ ?_, fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · dsimp only [a]
    split_ifs <;> norm_num
  · dsimp only [b]
    split_ifs <;> norm_num
  · simp [a]
  · simp [b]
  · have ha1 : colorMarginal a i ≤ 1 := by
      rw [colorMarginal_def]
      calc
        ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R ≤ ∑ R, a R :=
          Finset.sum_le_univ_sum_of_nonneg fun R ↦ by dsimp only [a]; split_ifs <;> norm_num
        _ = 1 := by simp [a]
    have hb1 : colorMarginal b i ≤ 1 := by
      rw [colorMarginal_def]
      calc
        ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), b R ≤ ∑ R, b R :=
          Finset.sum_le_univ_sum_of_nonneg fun R ↦ by dsimp only [b]; split_ifs <;> norm_num
        _ = 1 := by simp [b]
    linarith
  · simp only [a, ite_eq_right_iff]
    rintro rfl
    exact False.elim (hR hR₁)
  · simp only [b, ite_eq_right_iff]
    rintro rfl
    exact False.elim (hR hR₂)

/-- `lpFeasibleSet r P₁ P₂` is compact. -/
theorem isCompact_lpFeasibleSet (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) :
    IsCompact (lpFeasibleSet r P₁ P₂) := by
  let box : Set (LPIndex r → ℝ) :=
    Set.univ.pi fun k ↦ match k with
      | Sum.inl _ => Set.Icc 0 1
      | Sum.inr (Sum.inl _) => Set.Icc 0 1
      | Sum.inr (Sum.inr ()) => Set.Icc 0 2
  have hbox : IsCompact box :=
    isCompact_univ_pi fun k ↦ by
      rcases k with R | R | ⟨⟩ <;> exact isCompact_Icc
  have hsub : lpFeasibleSet r P₁ P₂ ⊆ box := by
    intro x hx k _
    rw [mem_lpFeasibleSet_iff] at hx
    rcases k with R | R | ⟨⟩
    · exact hx.1 R
    · exact hx.2.1 R
    · exact hx.2.2.1
  have hclosed : IsClosed (lpFeasibleSet r P₁ P₂) := by
    have hcontA : ∀ R, Continuous (fun x : LPIndex r → ℝ ↦ lpA x R) := fun R ↦ by
      simp_rw [lpA_def]; exact continuous_apply _
    have hcontB : ∀ R, Continuous (fun x : LPIndex r → ℝ ↦ lpB x R) := fun R ↦ by
      simp_rw [lpB_def]; exact continuous_apply _
    have hcontM : Continuous (fun x : LPIndex r → ℝ ↦ lpM x) := by
      simp_rw [lpM_def]; exact continuous_apply _
    have h1 : IsClosed {x : LPIndex r → ℝ | ∀ R, 0 ≤ lpA x R ∧ lpA x R ≤ 1} := by
      have heq : {x : LPIndex r → ℝ | ∀ R, 0 ≤ lpA x R ∧ lpA x R ≤ 1} =
          ⋂ R, ({x : LPIndex r → ℝ | 0 ≤ lpA x R} ∩ {x : LPIndex r → ℝ | lpA x R ≤ 1}) := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun R ↦
        (isClosed_le continuous_const (hcontA R)).inter (isClosed_le (hcontA R) continuous_const)
    have h2 : IsClosed {x : LPIndex r → ℝ | ∀ R, 0 ≤ lpB x R ∧ lpB x R ≤ 1} := by
      have heq : {x : LPIndex r → ℝ | ∀ R, 0 ≤ lpB x R ∧ lpB x R ≤ 1} =
          ⋂ R, ({x : LPIndex r → ℝ | 0 ≤ lpB x R} ∩ {x : LPIndex r → ℝ | lpB x R ≤ 1}) := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun R ↦
        (isClosed_le continuous_const (hcontB R)).inter (isClosed_le (hcontB R) continuous_const)
    have h3 : IsClosed {x : LPIndex r → ℝ | 0 ≤ lpM x ∧ lpM x ≤ 2} :=
      (isClosed_le continuous_const hcontM).inter (isClosed_le hcontM continuous_const)
    have hsum_cont : ∀ (s : Finset (Finset (Fin r))) (g : Finset (Fin r) → (LPIndex r → ℝ) → ℝ),
        (∀ R ∈ s, Continuous (g R)) → Continuous (fun x ↦ ∑ R ∈ s, g R x) := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih =>
        have : (fun x ↦ ∑ R ∈ Finset.cons a t ha, g R x) = fun x ↦ g a x + ∑ R ∈ t, g R x := by
          ext x; exact Finset.sum_cons ha
        rw [this]
        exact (hg a (Finset.mem_cons_self a t)).add
          (ih fun R hR ↦ hg R (Finset.mem_cons_of_mem hR))
    have h4 : IsClosed {x : LPIndex r → ℝ | ∑ R, lpA x R = 1} :=
      isClosed_eq (hsum_cont _ _ fun R _ ↦ hcontA R) continuous_const
    have h5 : IsClosed {x : LPIndex r → ℝ | ∑ R, lpB x R = 1} :=
      isClosed_eq (hsum_cont _ _ fun R _ ↦ hcontB R) continuous_const
    have h6 : IsClosed {x : LPIndex r → ℝ |
        ∀ i : Fin r, colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x} := by
      have heq : {x : LPIndex r → ℝ |
          ∀ i : Fin r, colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x} =
          ⋂ i : Fin r, {x : LPIndex r → ℝ |
            colorMarginal (lpA x) i + colorMarginal (lpB x) i ≤ lpM x} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter fun i ↦ ?_
      have hcont_mA : Continuous (fun x : LPIndex r → ℝ ↦ colorMarginal (lpA x) i) := by
        simp_rw [colorMarginal_def]
        exact hsum_cont _ _ fun R _ ↦ hcontA R
      have hcont_mB : Continuous (fun x : LPIndex r → ℝ ↦ colorMarginal (lpB x) i) := by
        simp_rw [colorMarginal_def]
        exact hsum_cont _ _ fun R _ ↦ hcontB R
      exact isClosed_le (hcont_mA.add hcont_mB) hcontM
    have h7 : IsClosed {x : LPIndex r → ℝ | ∀ R, R ∉ P₁ → lpA x R = 0} := by
      have heq : {x : LPIndex r → ℝ | ∀ R, R ∉ P₁ → lpA x R = 0} =
          ⋂ R, ⋂ (_ : R ∉ P₁), {x : LPIndex r → ℝ | lpA x R = 0} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun R ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcontA R) continuous_const
    have h8 : IsClosed {x : LPIndex r → ℝ | ∀ R, R ∉ P₂ → lpB x R = 0} := by
      have heq : {x : LPIndex r → ℝ | ∀ R, R ∉ P₂ → lpB x R = 0} =
          ⋂ R, ⋂ (_ : R ∉ P₂), {x : LPIndex r → ℝ | lpB x R = 0} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun R ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcontB R) continuous_const
    simpa [lpFeasibleSet_def, Set.ofPred_and] using
      h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  exact hbox.of_isClosed_subset hclosed hsub

/-- Optimal value $h_r(P_1, P_2)$ of the support-restricted linear program on
`lpFeasibleSet r P₁ P₂`, returning `2` when `P₁` or `P₂` is empty or contains a disjoint pair
`(R₁, R₂)`. -/
noncomputable def supportLPValue (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) : ℝ :=
  if P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂ then 2
  else sInf (lpM '' lpFeasibleSet r P₁ P₂)

/-- Unfolding identity for `supportLPValue`. -/
theorem supportLPValue_def (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) :
    supportLPValue r P₁ P₂ =
      if P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂ then 2
      else sInf (lpM '' lpFeasibleSet r P₁ P₂) := by
  unfold supportLPValue
  rfl

/-- Every feasible LP vector for a non-disjoint support pair satisfies `IsColoringSolution`. -/
theorem isColoringSolution_of_mem_lpFeasibleSet {r : ℕ} {P₁ P₂ : Finset (Finset (Fin r))}
    (hnd : ∀ R₁ ∈ P₁, ∀ R₂ ∈ P₂, ¬ Disjoint R₁ R₂)
    {x : LPIndex r → ℝ} (hx : x ∈ lpFeasibleSet r P₁ P₂) :
    IsColoringSolution (lpA x) (lpB x) := by
  rw [mem_lpFeasibleSet_iff] at hx
  rw [isColoringSolution_iff]
  refine ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1, fun R₁ R₂ hdisj ↦ ?_⟩
  by_cases h1 : R₁ ∈ P₁
  · by_cases h2 : R₂ ∈ P₂
    · exact False.elim (hnd R₁ h1 R₂ h2 hdisj)
    · exact Or.inr (hx.2.2.2.2.2.2.2 R₂ h2)
  · exact Or.inl (hx.2.2.2.2.2.2.1 R₁ h1)

/-- For any nonempty, pairwise-intersecting support pair `(P₁, P₂)`, `lpM` attains its minimum
`supportLPValue r P₁ P₂` on `lpFeasibleSet r P₁ P₂`. -/
theorem exists_min_lpFeasibleSet {r : ℕ} {P₁ P₂ : Finset (Finset (Fin r))}
    (h₁ : P₁.Nonempty) (h₂ : P₂.Nonempty)
    (hnd : ∀ R₁ ∈ P₁, ∀ R₂ ∈ P₂, ¬ Disjoint R₁ R₂) :
    ∃ x ∈ lpFeasibleSet r P₁ P₂, lpM x = supportLPValue r P₁ P₂ ∧
      IsMinOn lpM (lpFeasibleSet r P₁ P₂) x := by
  have hcond : ¬ (P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂) := by
    push Not
    exact ⟨h₁, h₂, hnd⟩
  have hcomp : IsCompact (lpFeasibleSet r P₁ P₂) := isCompact_lpFeasibleSet r P₁ P₂
  have hne : (lpFeasibleSet r P₁ P₂).Nonempty := lpFeasibleSet_nonempty h₁ h₂
  have hcont : ContinuousOn (lpM (r := r)) (lpFeasibleSet r P₁ P₂) := by
    have hc : Continuous (lpM (r := r)) := by
      change Continuous fun x : LPIndex r → ℝ ↦ lpM x
      simp_rw [lpM_def]
      exact continuous_apply _
    exact hc.continuousOn
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨x, hx, ?_, hmin⟩
  rw [supportLPValue_def, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
  refine le_antisymm ?_ ?_
  · exact le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
  · exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (mem_lpFeasibleSet_iff.mp hy).2.2.1.1⟩
      ⟨x, hx, rfl⟩

/-- `supportLPValue r P₁ P₂` lies in `[0, 2]`. -/
theorem supportLPValue_mem_Icc (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) :
    0 ≤ supportLPValue r P₁ P₂ ∧ supportLPValue r P₁ P₂ ≤ 2 := by
  by_cases hcond : P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂
  · rw [supportLPValue_def, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    norm_num
  · push Not at hcond
    obtain ⟨h1, h2, hnd⟩ := hcond
    obtain ⟨x, hx, hxeq, _⟩ := exists_min_lpFeasibleSet h1 h2 hnd
    rw [← hxeq]
    exact (mem_lpFeasibleSet_iff.mp hx).2.2.1

/-- The asymptotic extremal constant $g^*(r) = \min_{(P_1, P_2)} h_r(P_1, P_2)$, minimized over all
pairs of support families `(P₁, P₂)` on `Finset (Fin r)`. -/
noncomputable def bipartiteAsymptoticMonoTouch (r : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun P : Finset (Finset (Fin r)) × Finset (Finset (Fin r)) ↦ supportLPValue r P.1 P.2)

/-- Unfolding identity for `bipartiteAsymptoticMonoTouch`. -/
theorem bipartiteAsymptoticMonoTouch_def (r : ℕ) :
    bipartiteAsymptoticMonoTouch r =
      Finset.univ.inf' Finset.univ_nonempty
        (fun P : Finset (Finset (Fin r)) × Finset (Finset (Fin r)) ↦ supportLPValue r P.1 P.2) := by
  unfold bipartiteAsymptoticMonoTouch
  rfl

/-- `bipartiteAsymptoticMonoTouch r` is at most `supportLPValue r P₁ P₂` for every `(P₁, P₂)`. -/
theorem bipartiteAsymptoticMonoTouch_le_supportLPValue (r : ℕ)
    (P₁ P₂ : Finset (Finset (Fin r))) :
    bipartiteAsymptoticMonoTouch r ≤ supportLPValue r P₁ P₂ := by
  rw [bipartiteAsymptoticMonoTouch_def]
  exact Finset.inf'_le
    (f := fun P : Finset (Finset (Fin r)) × Finset (Finset (Fin r)) ↦ supportLPValue r P.1 P.2)
    (Finset.mem_univ (P₁, P₂))

/-- Some support pair `(P₁, P₂)` attains `bipartiteAsymptoticMonoTouch r`. -/
theorem exists_supportLPValue_eq_bipartiteAsymptoticMonoTouch (r : ℕ) :
    ∃ P₁ P₂ : Finset (Finset (Fin r)),
      supportLPValue r P₁ P₂ = bipartiteAsymptoticMonoTouch r := by
  rw [bipartiteAsymptoticMonoTouch_def]
  obtain ⟨⟨P₁, P₂⟩, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun P : Finset (Finset (Fin r)) × Finset (Finset (Fin r)) ↦ supportLPValue r P.1 P.2)
  exact ⟨P₁, P₂, h.symm⟩

/-- `bipartiteAsymptoticMonoTouch r` lies in `[0, 2]`. -/
theorem bipartiteAsymptoticMonoTouch_mem_Icc (r : ℕ) :
    0 ≤ bipartiteAsymptoticMonoTouch r ∧ bipartiteAsymptoticMonoTouch r ≤ 2 := by
  obtain ⟨P₁, P₂, h⟩ := exists_supportLPValue_eq_bipartiteAsymptoticMonoTouch r
  rw [← h]
  exact supportLPValue_mem_Icc r P₁ P₂

/-- Any valid coloring solution `(a, b)` with `a_i + b_i ≤ m` for all `i` yields `g*(r) ≤ m`. -/
theorem bipartiteAsymptoticMonoTouch_le_of_solution {r : ℕ}
    {a b : Finset (Fin r) → ℝ} {m : ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ m) :
    bipartiteAsymptoticMonoTouch r ≤ m := by
  rw [isColoringSolution_iff] at hsol
  by_cases hm2 : 2 ≤ m
  · exact (bipartiteAsymptoticMonoTouch_mem_Icc r).2.trans hm2
  push Not at hm2
  classical
  let P₁ : Finset (Finset (Fin r)) := Finset.univ.filter (fun R ↦ a R ≠ 0)
  let P₂ : Finset (Finset (Fin r)) := Finset.univ.filter (fun R ↦ b R ≠ 0)
  have hP₁ : P₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ R, a R = 0 := Finset.sum_eq_zero fun R _ ↦ by
      by_contra hne
      have : R ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hne⟩
      rw [hemp] at this
      exact Finset.notMem_empty R this
    linarith [hsol.2.2.1]
  have hP₂ : P₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ R, b R = 0 := Finset.sum_eq_zero fun R _ ↦ by
      by_contra hne
      have : R ∈ P₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hne⟩
      rw [hemp] at this
      exact Finset.notMem_empty R this
    linarith [hsol.2.2.2.1]
  have hnd : ∀ R₁ ∈ P₁, ∀ R₂ ∈ P₂, ¬ Disjoint R₁ R₂ := by
    intro R₁ hR₁ R₂ hR₂ hdisj
    rw [Finset.mem_filter] at hR₁ hR₂
    rcases hsol.2.2.2.2 R₁ R₂ hdisj with h0 | h0
    · exact hR₁.2 h0
    · exact hR₂.2 h0
  have hm0 : 0 ≤ m := by
    by_cases hr : 0 < r
    · have i0 : Fin r := ⟨0, hr⟩
      have ha0 : 0 ≤ colorMarginal a i0 := by
        rw [colorMarginal_def]
        exact Finset.sum_nonneg fun R _ ↦ (hsol.1 R).1
      have hb0 : 0 ≤ colorMarginal b i0 := by
        rw [colorMarginal_def]
        exact Finset.sum_nonneg fun R _ ↦ (hsol.2.1 R).1
      linarith [hm i0]
    · have hr0 : r = 0 := by omega
      subst hr0
      have hdisj : Disjoint (∅ : Finset (Fin 0)) (∅ : Finset (Fin 0)) :=
        Finset.disjoint_empty_left _
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext R
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim R ∅), fun _ ↦ Finset.mem_univ R⟩
      have ha_eq : a ∅ = 1 := by
        have := hsol.2.2.1
        rw [huniv, Finset.sum_singleton] at this
        exact this
      have hb_eq : b ∅ = 1 := by
        have := hsol.2.2.2.1
        rw [huniv, Finset.sum_singleton] at this
        exact this
      rcases hsol.2.2.2.2 ∅ ∅ hdisj with h0 | h0 <;> linarith
  have ha_eq : lpA (lpPack a b m) = a := funext fun R ↦ lpA_lpPack a b m R
  have hb_eq : lpB (lpPack a b m) = b := funext fun R ↦ lpB_lpPack a b m R
  have hx : lpPack a b m ∈ lpFeasibleSet r P₁ P₂ := by
    rw [mem_lpFeasibleSet_iff, ha_eq, hb_eq, lpM_lpPack]
    refine ⟨hsol.1, hsol.2.1, ⟨hm0, hm2.le⟩, hsol.2.2.1, hsol.2.2.2.1, hm, ?_, ?_⟩
    · intro R hR
      simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hR
      exact hR
    · intro R hR
      simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hR
      exact hR
  obtain ⟨y, _, hyeq, hymin⟩ := exists_min_lpFeasibleSet hP₁ hP₂ hnd
  calc
    bipartiteAsymptoticMonoTouch r ≤ supportLPValue r P₁ P₂ :=
      bipartiteAsymptoticMonoTouch_le_supportLPValue r P₁ P₂
    _ = lpM y := hyeq.symm
    _ ≤ lpM (lpPack a b m) := hymin hx
    _ = m := lpM_lpPack a b m

/-- An optimal coloring solution for `r` colors achieves `a_i + b_i ≤ g*(r)` for every `i`. -/
def IsOptimalColoringSolution {r : ℕ} (a b : Finset (Fin r) → ℝ) : Prop :=
  IsColoringSolution a b ∧ ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤
    bipartiteAsymptoticMonoTouch r

/-- Unfolding identity for `IsOptimalColoringSolution`. -/
theorem isOptimalColoringSolution_def {r : ℕ} (a b : Finset (Fin r) → ℝ) :
    IsOptimalColoringSolution a b =
      (IsColoringSolution a b ∧
        ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ bipartiteAsymptoticMonoTouch r) := by
  unfold IsOptimalColoringSolution
  rfl

@[simp, grind =]
theorem isOptimalColoringSolution_iff {r : ℕ} {a b : Finset (Fin r) → ℝ} :
    IsOptimalColoringSolution a b ↔
      IsColoringSolution a b ∧
        ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ bipartiteAsymptoticMonoTouch r := by
  rw [isOptimalColoringSolution_def]

/-- For `0 < r`, there exists an optimal coloring solution `(a, b)` attaining
`bipartiteAsymptoticMonoTouch r`. -/
theorem exists_optimal_coloringSolution {r : ℕ} (hr : 0 < r) :
    ∃ a b : Finset (Fin r) → ℝ, IsOptimalColoringSolution a b := by
  obtain ⟨P₁, P₂, hP⟩ := exists_supportLPValue_eq_bipartiteAsymptoticMonoTouch r
  by_cases hcond : P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂
  · have hg2 : bipartiteAsymptoticMonoTouch r = 2 := by
      rw [← hP, supportLPValue_def, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    let i0 : Fin r := ⟨0, hr⟩
    let a : Finset (Fin r) → ℝ := fun R ↦ if R = {i0} then 1 else 0
    refine ⟨a, a, ?_⟩
    rw [isOptimalColoringSolution_iff]
    refine ⟨?_, ?_⟩
    · refine isColoringSolution_of_nonneg (fun R ↦ by dsimp only [a]; split_ifs <;> norm_num)
        (fun R ↦ by dsimp only [a]; split_ifs <;> norm_num) (by simp [a]) (by simp [a]) ?_
      intro R₁ R₂ hdisj
      by_cases h1 : R₁ = {i0}
      · by_cases h2 : R₂ = {i0}
        · subst h1 h2
          exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self i0)
            (Finset.mem_singleton_self i0))
        · exact Or.inr (by simp [a, h2])
      · exact Or.inl (by simp [a, h1])
    · intro i
      rw [hg2]
      have ha1 : colorMarginal a i ≤ 1 := by
        rw [colorMarginal_def]
        calc
          ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R ≤ ∑ R, a R :=
            Finset.sum_le_univ_sum_of_nonneg fun R ↦ by dsimp only [a]; split_ifs <;> norm_num
          _ = 1 := by simp [a]
      linarith
  · push Not at hcond
    obtain ⟨h1, h2, hnd⟩ := hcond
    obtain ⟨x, hx, hxeq, _⟩ := exists_min_lpFeasibleSet h1 h2 hnd
    refine ⟨lpA x, lpB x, ?_⟩
    rw [isOptimalColoringSolution_iff]
    refine ⟨isColoringSolution_of_mem_lpFeasibleSet hnd hx, fun i ↦ ?_⟩
    rw [← hP, ← hxeq]
    exact (mem_lpFeasibleSet_iff.mp hx).2.2.2.2.2.1 i

/-- For `0 < r`, $g^*(r)$ equals the infimum of upper bounds `m` on `a_i + b_i` over all valid
coloring solutions `IsColoringSolution a b`. -/
theorem bipartiteAsymptoticMonoTouch_eq_sInf {r : ℕ} (hr : 0 < r) :
    bipartiteAsymptoticMonoTouch r =
      sInf {m : ℝ | ∃ a b : Finset (Fin r) → ℝ,
        IsColoringSolution a b ∧ ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ m} := by
  obtain ⟨a₀, b₀, hopt₀⟩ := exists_optimal_coloringSolution hr
  rw [isOptimalColoringSolution_iff] at hopt₀
  obtain ⟨hsol₀, hm₀⟩ := hopt₀
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨bipartiteAsymptoticMonoTouch r, a₀, b₀, hsol₀, hm₀⟩ fun m ⟨a, b, hsol, hm⟩ ↦
      bipartiteAsymptoticMonoTouch_le_of_solution hsol hm
  · exact csInf_le ⟨0, fun m ⟨a, b, hsol, hm⟩ ↦ by
      rw [isColoringSolution_iff] at hsol
      have i0 : Fin r := ⟨0, hr⟩
      have ha0 : 0 ≤ colorMarginal a i0 := by
        rw [colorMarginal_def]; exact Finset.sum_nonneg fun R _ ↦ (hsol.1 R).1
      have hb0 : 0 ≤ colorMarginal b i0 := by
        rw [colorMarginal_def]; exact Finset.sum_nonneg fun R _ ↦ (hsol.2.1 R).1
      linarith [hm i0]⟩ ⟨a₀, b₀, hsol₀, hm₀⟩

/-- Lower-bound principle for `g*(r)`: if every coloring solution has some color with
`c ≤ a_i + b_i`, then `c ≤ g*(r)`. -/
theorem le_bipartiteAsymptoticMonoTouch_of_forall {r : ℕ} (hr : 0 < r) {c : ℝ}
    (h : ∀ a b : Finset (Fin r) → ℝ, IsColoringSolution a b →
      ∃ i : Fin r, c ≤ colorMarginal a i + colorMarginal b i) :
    c ≤ bipartiteAsymptoticMonoTouch r := by
  obtain ⟨a, b, hopt⟩ := exists_optimal_coloringSolution hr
  rw [isOptimalColoringSolution_iff] at hopt
  obtain ⟨i, hi⟩ := h a b hopt.1
  exact hi.trans (hopt.2 i)

/-- Contrapositive lower-bound principle: if assuming `∀ i, a_i + b_i ≤ c` implies
`∃ i, c ≤ a_i + b_i`, then `c ≤ g*(r)`. -/
theorem le_bipartiteAsymptoticMonoTouch_of_le_imp {r : ℕ} (hr : 0 < r) {c : ℝ}
    (h : ∀ a b : Finset (Fin r) → ℝ, IsColoringSolution a b →
      (∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ c) →
      ∃ i : Fin r, c ≤ colorMarginal a i + colorMarginal b i) :
    c ≤ bipartiteAsymptoticMonoTouch r := by
  refine le_bipartiteAsymptoticMonoTouch_of_forall hr fun a b hsol ↦ ?_
  by_cases hle : ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ c
  · exact h a b hsol hle
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    exact ⟨i, hi.le⟩

/-- For `2 ≤ r`, $g^*(r) \le \frac{3}{2}$ (hence strictly less than `2`). -/
theorem bipartiteAsymptoticMonoTouch_le_three_halves {r : ℕ} (hr : 2 ≤ r) :
    bipartiteAsymptoticMonoTouch r ≤ 3 / 2 := by
  let c₀ : Fin r := ⟨0, by omega⟩
  let c₁ : Fin r := ⟨1, by omega⟩
  have hne : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
  let a : Finset (Fin r) → ℝ := fun R ↦ if R = {c₀} ∨ R = {c₁} then 1 / 2 else 0
  let b : Finset (Fin r) → ℝ := fun R ↦ if R = {c₀, c₁} then 1 else 0
  have hsol : IsColoringSolution a b := by
    refine isColoringSolution_of_nonneg
      (fun R ↦ by dsimp only [a]; split_ifs <;> norm_num)
      (fun R ↦ by dsimp only [b]; split_ifs <;> norm_num) ?_ (by simp [b]) ?_
    · have hpair : ({({c₀} : Finset (Fin r)), {c₁}} : Finset (Finset (Fin r))).card = 2 := by
        rw [Finset.card_pair]
        intro heq
        exact hne (Finset.singleton_injective heq)
      have hsum : ∑ R : Finset (Fin r), a R =
          ∑ _R ∈ ({({c₀} : Finset (Fin r)), {c₁}} : Finset (Finset (Fin r))), (1 / 2 : ℝ) := by
        rw [← Finset.sum_filter (s := Finset.univ) (p := fun R : Finset (Fin r) ↦
          R = {c₀} ∨ R = {c₁}) (f := fun _ ↦ (1 / 2 : ℝ))]
        have hfilt : Finset.univ.filter (fun R : Finset (Fin r) ↦ R = {c₀} ∨ R = {c₁}) =
            {({c₀} : Finset (Fin r)), {c₁}} := by
          ext R
          simp
        rw [hfilt]
      rw [hsum, Finset.sum_const, hpair, nsmul_eq_mul]
      norm_num
    · intro R₁ R₂ hdisj
      by_cases h2 : R₂ = {c₀, c₁}
      · left
        subst h2
        simp only [a, ite_eq_right_iff]
        rintro (rfl | rfl)
        · exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self c₀)
            (Finset.mem_insert_self c₀ {c₁}))
        · exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self c₁)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)))
      · exact Or.inr (by simp [b, h2])
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  have hb_le : colorMarginal b i ≤ 1 := by
    rw [colorMarginal_def]
    calc
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), b R ≤ ∑ R, b R :=
        Finset.sum_le_univ_sum_of_nonneg fun R ↦ ((isColoringSolution_iff.mp hsol).2.1 R).1
      _ = 1 := (isColoringSolution_iff.mp hsol).2.2.2.1
  have ha_le : colorMarginal a i ≤ 1 / 2 := by
    rw [colorMarginal_eq_sum_ite]
    by_cases hi0 : i = c₀
    · subst hi0
      have hsingle : ∀ R : Finset (Fin r), (if c₀ ∈ R then a R else 0) =
          if R = {c₀} then 1 / 2 else 0 := by
        intro R
        by_cases hR : R = {c₀}
        · subst hR; simp [a]
        · by_cases hR1 : R = {c₁}
          · subst hR1; simp [hne, hR]
          · simp [a, hR, hR1]
      simp [hsingle]
    · by_cases hi1 : i = c₁
      · subst hi1
        have hsingle : ∀ R : Finset (Fin r), (if c₁ ∈ R then a R else 0) =
            if R = {c₁} then 1 / 2 else 0 := by
          intro R
          by_cases hR : R = {c₁}
          · subst hR; simp [a]
          · by_cases hR0 : R = {c₀}
            · subst hR0; simp [hne.symm, hR]
            · simp [a, hR, hR0]
        simp [hsingle]
      · have hzero : ∀ R : Finset (Fin r), (if i ∈ R then a R else 0) = 0 := by
          intro R
          by_cases hR0 : R = {c₀}
          · subst hR0; simp [hi0]
          · by_cases hR1 : R = {c₁}
            · subst hR1; simp [hi1]
            · simp [a, hR0, hR1]
        simp [hzero]
  linarith

/-! ### Symmetry and Structural Lemmas on Coloring Solutions -/

/-- Swapping `a` and `b` preserves `IsColoringSolution`. -/
theorem IsColoringSolution.swap {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) : IsColoringSolution b a := by
  rw [isColoringSolution_iff] at hsol ⊢
  exact ⟨hsol.2.1, hsol.1, hsol.2.2.2.1, hsol.2.2.1, fun R₁ R₂ hdisj ↦
    (hsol.2.2.2.2 R₂ R₁ hdisj.symm).symm⟩

/-- Relabeling colors by a permutation `σ : Equiv.Perm (Fin r)` preserves `IsColoringSolution`. -/
theorem IsColoringSolution.perm {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (σ : Equiv.Perm (Fin r)) :
    IsColoringSolution (fun R ↦ a (R.map σ.toEmbedding)) (fun R ↦ b (R.map σ.toEmbedding)) := by
  rw [isColoringSolution_iff] at hsol ⊢
  let e : Finset (Fin r) ≃ Finset (Fin r) := Equiv.finsetCongr σ
  have he_apply : ∀ R, e R = R.map σ.toEmbedding := fun _ ↦ rfl
  refine ⟨fun R ↦ hsol.1 _, fun R ↦ hsol.2.1 _, ?_, ?_, fun R₁ R₂ hdisj ↦ ?_⟩
  · simpa only [← he_apply] using (Equiv.sum_comp e a).trans hsol.2.2.1
  · simpa only [← he_apply] using (Equiv.sum_comp e b).trans hsol.2.2.2.1
  · exact hsol.2.2.2.2 _ _ ((Finset.disjoint_map σ.toEmbedding).mpr hdisj)

/-- Marginals transform equivariantly under color permutations. -/
theorem colorMarginal_perm {r : ℕ} (a : Finset (Fin r) → ℝ) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    colorMarginal (fun R ↦ a (R.map σ.toEmbedding)) i = colorMarginal a (σ i) := by
  rw [colorMarginal_eq_sum_ite, colorMarginal_eq_sum_ite]
  let e : Finset (Fin r) ≃ Finset (Fin r) := Equiv.finsetCongr σ
  have hmem : ∀ R : Finset (Fin r), i ∈ R ↔ σ i ∈ e R := by
    intro R
    simp [e, Equiv.finsetCongr_apply]
  calc
    ∑ R : Finset (Fin r), (if i ∈ R then a (R.map σ.toEmbedding) else 0) =
        ∑ R : Finset (Fin r), (if σ i ∈ e R then a (e R) else 0) :=
      Finset.sum_congr rfl fun R _ ↦ by simp only [hmem R]; rfl
    _ = ∑ R : Finset (Fin r), (if σ i ∈ R then a R else 0) :=
      Equiv.sum_comp e (fun R ↦ if σ i ∈ R then a R else 0)

/-- Nonnegativity of `colorMarginal` for a coloring solution. -/
theorem IsColoringSolution.colorMarginal_nonneg_left {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (i : Fin r) : 0 ≤ colorMarginal a i := by
  rw [colorMarginal_def]
  exact Finset.sum_nonneg fun R _ ↦ ((isColoringSolution_iff.mp hsol).1 R).1

/-- Nonnegativity of the right marginal for a coloring solution. -/
theorem IsColoringSolution.colorMarginal_nonneg_right {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (i : Fin r) : 0 ≤ colorMarginal b i :=
  hsol.swap.colorMarginal_nonneg_left i

/-- Upper bound `colorMarginal a i ≤ 1` for a coloring solution. -/
theorem IsColoringSolution.colorMarginal_le_one_left {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (i : Fin r) : colorMarginal a i ≤ 1 := by
  rw [isColoringSolution_iff] at hsol
  rw [colorMarginal_def]
  calc
    ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R ≤ ∑ R, a R :=
      Finset.sum_le_univ_sum_of_nonneg fun R ↦ (hsol.1 R).1
    _ = 1 := hsol.2.2.1

/-- Upper bound `colorMarginal b i ≤ 1` for a coloring solution. -/
theorem IsColoringSolution.colorMarginal_le_one_right {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (i : Fin r) : colorMarginal b i ≤ 1 :=
  hsol.swap.colorMarginal_le_one_left i

/-- Every coloring solution satisfies $a(\emptyset) = 0$ and $b(\emptyset) = 0$. -/
theorem IsColoringSolution.apply_empty_eq_zero {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) : a ∅ = 0 ∧ b ∅ = 0 := by
  rw [isColoringSolution_iff] at hsol
  constructor
  · by_contra hne
    have hb0 : ∀ R, b R = 0 := fun R ↦
      (hsol.2.2.2.2 ∅ R (Finset.disjoint_empty_left R)).resolve_left hne
    have hsum : ∑ R, b R = 0 := Finset.sum_eq_zero fun R _ ↦ hb0 R
    linarith [hsol.2.2.2.1]
  · by_contra hne
    have ha0 : ∀ R, a R = 0 := fun R ↦
      (hsol.2.2.2.2 R ∅ (Finset.disjoint_empty_right R)).resolve_right hne
    have hsum : ∑ R, a R = 0 := Finset.sum_eq_zero fun R _ ↦ ha0 R
    linarith [hsol.2.2.1]

/-- If `0 < a R`, then every `T` with `b T ≠ 0` intersects `R`, so `1 ≤ ∑ i ∈ R, b_i`. -/
theorem IsColoringSolution.one_le_sum_colorMarginal_right_of_pos {r : ℕ}
    {a b : Finset (Fin r) → ℝ} (hsol : IsColoringSolution a b) {R : Finset (Fin r)}
    (hpos : 0 < a R) : 1 ≤ ∑ i ∈ R, colorMarginal b i := by
  rw [isColoringSolution_iff] at hsol
  calc
    (1 : ℝ) = ∑ T : Finset (Fin r), b T := hsol.2.2.2.1.symm
    _ ≤ ∑ T : Finset (Fin r), ∑ i ∈ R, if i ∈ T then b T else 0 := by
      refine Finset.sum_le_sum fun T _ ↦ ?_
      by_cases hdisj : Disjoint R T
      · have hb0 : b T = 0 := (hsol.2.2.2.2 R T hdisj).resolve_left hpos.ne'
        rw [hb0]
        exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨i, hiR, hiT⟩ := hdisj
        have hle := Finset.single_le_sum (f := fun j ↦ if j ∈ T then b T else 0)
          (fun j _ ↦ by
            split_ifs
            · exact (hsol.2.1 T).1
            · exact le_rfl) hiR
        simpa [hiT] using hle
    _ = ∑ i ∈ R, ∑ T : Finset (Fin r), if i ∈ T then b T else 0 := Finset.sum_comm
    _ = ∑ i ∈ R, colorMarginal b i := by simp_rw [colorMarginal_eq_sum_ite]

/-- Symmetric version: if `0 < b R`, then `1 ≤ ∑ i ∈ R, a_i`. -/
theorem IsColoringSolution.one_le_sum_colorMarginal_left_of_pos {r : ℕ}
    {a b : Finset (Fin r) → ℝ} (hsol : IsColoringSolution a b) {R : Finset (Fin r)}
    (hpos : 0 < b R) : 1 ≤ ∑ i ∈ R, colorMarginal a i :=
  hsol.swap.one_le_sum_colorMarginal_right_of_pos hpos

/-- For any nonnegative weight functions $a, b : \mathcal{P}([r]) \to \mathbb{R}_{\ge 0}$ with
$\sum_R a(R) = \sum_R b(R) = 1$ such that $a(R_1) = 0$ or $b(R_2) = 0$ whenever
$R_1 \cap R_2 = \emptyset$, their marginals satisfy $\sum_{i \in [r]} a_i b_i \ge 1$. -/
theorem sum_mul_colorMarginal_ge_one {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (ha0 : ∀ R, 0 ≤ a R) (hb0 : ∀ R, 0 ≤ b R)
    (hasum : ∑ R, a R = 1) (hbsum : ∑ R, b R = 1)
    (hdisj : ∀ R₁ R₂, Disjoint R₁ R₂ → a R₁ = 0 ∨ b R₂ = 0) :
    1 ≤ ∑ i : Fin r, colorMarginal a i * colorMarginal b i := by
  have hexp : ∑ i : Fin r, colorMarginal a i * colorMarginal b i =
      ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r),
        ((R₁ ∩ R₂).card : ℝ) * (a R₁ * b R₂) := by
    calc
      ∑ i : Fin r, colorMarginal a i * colorMarginal b i =
          ∑ i : Fin r, (∑ R₁ : Finset (Fin r), if i ∈ R₁ then a R₁ else 0) *
            (∑ R₂ : Finset (Fin r), if i ∈ R₂ then b R₂ else 0) := by
        simp_rw [colorMarginal_eq_sum_ite]
      _ = ∑ i : Fin r, ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r),
            if i ∈ R₁ ∩ R₂ then a R₁ * b R₂ else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
        by_cases h1 : i ∈ R₁ <;> by_cases h2 : i ∈ R₂ <;> simp [h1, h2]
      _ = ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r),
            ∑ i : Fin r, if i ∈ R₁ ∩ R₂ then a R₁ * b R₂ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_comm
      _ = ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r),
            ((R₁ ∩ R₂).card : ℝ) * (a R₁ * b R₂) := by
        refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_congr rfl fun R₂ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : Finset.univ.filter (fun i : Fin r ↦ i ∈ R₁ ∩ R₂) = R₁ ∩ R₂ := by
          ext i; simp
        rw [hfilt]
  rw [hexp]
  calc
    (1 : ℝ) = (∑ R₁ : Finset (Fin r), a R₁) * (∑ R₂ : Finset (Fin r), b R₂) := by
      rw [hasum, hbsum, mul_one]
    _ = ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r), a R₁ * b R₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.mul_sum ..
    _ ≤ ∑ R₁ : Finset (Fin r), ∑ R₂ : Finset (Fin r),
          ((R₁ ∩ R₂).card : ℝ) * (a R₁ * b R₂) := by
      refine Finset.sum_le_sum fun R₁ _ ↦ Finset.sum_le_sum fun R₂ _ ↦ ?_
      by_cases h : Disjoint R₁ R₂
      · rcases hdisj R₁ R₂ h with h0 | h0 <;> simp [h0]
      · have hpos : (1 : ℝ) ≤ ((R₁ ∩ R₂).card : ℝ) := by
          have hne : (R₁ ∩ R₂).Nonempty := Finset.not_disjoint_iff.mp h |> fun ⟨i, h1, h2⟩ ↦
            ⟨i, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
          exact_mod_cast hne.card_pos
        nlinarith [mul_nonneg (ha0 R₁) (hb0 R₂)]

/-- Area lower bound $\sum_{i \in [r]} a_i b_i \ge 1$ for any `IsColoringSolution a b`. -/
theorem IsColoringSolution.one_le_sum_mul_colorMarginal {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) :
    1 ≤ ∑ i : Fin r, colorMarginal a i * colorMarginal b i := by
  rw [isColoringSolution_iff] at hsol
  exact sum_mul_colorMarginal_ge_one (fun R ↦ (hsol.1 R).1) (fun R ↦ (hsol.2.1 R).1)
    hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2

/-- Double-counting identity for marginals: for any $a : \mathcal{P}([r]) \to \mathbb{R}$,
$\sum_{i \in [r]} a_i = \sum_{R \subseteq [r]} |R| \cdot a(R)$. -/
theorem sum_colorMarginal_eq_sum_card_mul {r : ℕ} (a : Finset (Fin r) → ℝ) :
    ∑ i : Fin r, colorMarginal a i = ∑ R : Finset (Fin r), (R.card : ℝ) * a R := by
  simp_rw [colorMarginal_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : Finset.univ.filter (fun i : Fin r ↦ i ∈ R) = R := by ext i; simp
  rw [hfilt]

/-- Combined double-counting identity for arbitrary $a, b : \mathcal{P}([r]) \to \mathbb{R}$:
$\sum_{i \in [r]} (a_i + b_i) = \sum_{R \subseteq [r]} |R| \cdot (a(R) + b(R))$. -/
theorem sum_add_colorMarginal_eq {r : ℕ} (a b : Finset (Fin r) → ℝ) :
    ∑ i : Fin r, (colorMarginal a i + colorMarginal b i) =
      ∑ R : Finset (Fin r), (R.card : ℝ) * (a R + b R) := by
  rw [Finset.sum_add_distrib, sum_colorMarginal_eq_sum_card_mul,
    sum_colorMarginal_eq_sum_card_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ ↦ by ring

/-! ### Section 5 Definitions 7–8 and Lemma 5 -/

/-- Total weight $a'(P) = \sum_{R \in P} a(R)$ of a family $P \subseteq \mathcal{P}([r])$. -/
def familyWeight {r : ℕ} (a : Finset (Fin r) → ℝ) (P : Finset (Finset (Fin r))) : ℝ :=
  ∑ R ∈ P, a R

/-- Unfolding identity for `familyWeight`. -/
theorem familyWeight_def {r : ℕ} (a : Finset (Fin r) → ℝ) (P : Finset (Finset (Fin r))) :
    familyWeight a P = ∑ R ∈ P, a R := by
  unfold familyWeight
  rfl

/-- Upward closure $R^{\uparrow} = \{T \subseteq [r] : R \subseteq T\}$ of a color set `R`. -/
def upwardClosure {r : ℕ} (R : Finset (Fin r)) : Finset (Finset (Fin r)) :=
  Finset.univ.filter fun T : Finset (Fin r) ↦ R ⊆ T

/-- Unfolding identity for `upwardClosure`. -/
theorem upwardClosure_def {r : ℕ} (R : Finset (Fin r)) :
    upwardClosure R = Finset.univ.filter fun T : Finset (Fin r) ↦ R ⊆ T := by
  unfold upwardClosure
  rfl

@[simp, grind =]
theorem mem_upwardClosure_iff {r : ℕ} {R T : Finset (Fin r)} :
    T ∈ upwardClosure R ↔ R ⊆ T := by
  simp [upwardClosure_def]

/-- `a'({i}↑) = a_i`. -/
@[simp, grind =]
theorem familyWeight_upwardClosure_singleton {r : ℕ} (a : Finset (Fin r) → ℝ) (i : Fin r) :
    familyWeight a (upwardClosure {i}) = colorMarginal a i := by
  rw [familyWeight_def, upwardClosure_def, colorMarginal_def]
  congr 1
  ext T
  simp

/-- Small-set vanishing criterion: for `0 < t` and a coloring solution `(a, b)` satisfying
$a_i + b_i < \frac{1}{t}$ for every $i \in [r]$, we have $a(R) = b(R) = 0$ for every
$R \subseteq [r]$ with $|R| \le t$. -/
theorem IsColoringSolution.eq_zero_of_card_le_of_add_lt_inv {r t : ℕ} (ht : 0 < t)
    {a b : Finset (Fin r) → ℝ} (hsol : IsColoringSolution a b)
    (hlt : ∀ i : Fin r, colorMarginal a i + colorMarginal b i < 1 / (t : ℝ))
    {R : Finset (Fin r)} (hcard : R.card ≤ t) :
    a R = 0 ∧ b R = 0 := by
  have hside : ∀ (u v : Finset (Fin r) → ℝ), IsColoringSolution u v →
      (∀ i : Fin r, colorMarginal u i + colorMarginal v i < 1 / (t : ℝ)) → u R = 0 := by
    intro u v hsuv hltuv
    rcases Nat.eq_zero_or_pos R.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      exact hsuv.apply_empty_eq_zero.1
    · by_contra hne
      have hu_pos : 0 < u R := lt_of_le_of_ne ((isColoringSolution_iff.mp hsuv).1 R).1 (Ne.symm hne)
      have hsum := hsuv.one_le_sum_colorMarginal_right_of_pos hu_pos
      have hlt_sum : ∑ i ∈ R, colorMarginal v i < (R.card : ℝ) * (1 / (t : ℝ)) := by
        calc
          ∑ i ∈ R, colorMarginal v i < ∑ _i ∈ R, (1 / (t : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos) fun i _ ↦ ?_
            linarith [hltuv i, hsuv.colorMarginal_nonneg_left i]
          _ = (R.card : ℝ) * (1 / (t : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle_one : (R.card : ℝ) * (1 / (t : ℝ)) ≤ 1 := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
        have hcr : (R.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hcard
        rw [mul_one_div, div_le_one ht_pos]
        exact hcr
      linarith
  refine ⟨hside a b hsol hlt, hside b a hsol.swap fun i ↦ ?_⟩
  rw [add_comm]
  exact hlt i

end Papers.arxiv_2410_19076

end
