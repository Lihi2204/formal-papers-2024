module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19164.PolyhedralComparison

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Terminal-Set Equivalence for Unweighted `2`-Spanner LP Relaxations

Extension of the unweighted `α = 2` polyhedral equivalence from adjacent terminal pairs `K = E`
to arbitrary reachable terminal-pair sets `K ⊇ E` (including `K = allTerminalPairs V` on
preconnected graphs) under standard Lean axioms:

1. **Maximal-diagonal coupling and Markov coupling chains**: private maximal-diagonal coupling
   for pairs of finite probability distributions and Markov extension along geodesic steps
   `Fin r → Option V` preserving single-coordinate marginals and consecutive-step XOR bounds.
2. **Path-based extension to arbitrary reachable terminal pairs**:
   `isPBFractionalFeasible_of_adjTerminalPairs_two` extends any unweighted `α = 2` fractional
   `(PB)` solution on `adjTerminalPairs G` to any `K` whose pairs are `G`-reachable, without
   modifying `x`.
3. **Full `(AB_fixed) = (PB)` equivalence on general terminal sets `K`**:
   `isPBFractionalFeasible_of_isABFractionalFeasible_two_of_subset`,
   `ab_fixed_opt_eq_pb_opt_two_of_subset`, and
   `ab_fixed_opt_eq_pb_opt_two_allTerminalPairs`.

## Main declarations

* `Papers.arxiv_2406_19164.isPBFractionalFeasible_of_adjTerminalPairs_two`
* `Papers.arxiv_2406_19164.isPBFractionalFeasible_of_isABFractionalFeasible_two_of_subset`
* `Papers.arxiv_2406_19164.ab_fixed_opt_eq_pb_opt_two_of_subset`
* `Papers.arxiv_2406_19164.ab_fixed_opt_eq_pb_opt_two_allTerminalPairs`

## Source correspondence

Formalizes the unweighted `α = 2` observation in Section 4, line 407 of
`paper.tex` (`arXiv:2406.19164v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

variable {V : Type*}

/-! ### Step 1: Discrete Maximal-Diagonal Coupling on Finite Types -/

section MaximalCoupling

private noncomputable def maxDiagMass {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, min (p a) (q a)

private noncomputable def maxDiagCoupling {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) : α × α → ℝ := fun ab ↦
  let m : α → ℝ := fun a ↦ min (p a) (q a)
  let S : ℝ := maxDiagMass p q
  if S = 1 then
    if ab.1 = ab.2 then p ab.1 else 0
  else
    (if ab.1 = ab.2 then m ab.1 else 0) + (p ab.1 - m ab.1) * (q ab.2 - m ab.2) / (1 - S)

private lemma maxDiagMass_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp1 : ∑ a : α, p a = 1) : maxDiagMass p q ≤ 1 :=
  (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq hp1

private lemma eq_of_maxDiagMass_eq_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1) (hS : maxDiagMass p q = 1) : p = q := by
  have hsp : ∑ a : α, (p a - min (p a) (q a)) = 0 := by
    rw [Finset.sum_sub_distrib, hp1]; change 1 - maxDiagMass p q = 0; linarith
  have hsq : ∑ a : α, (q a - min (p a) (q a)) = 0 := by
    rw [Finset.sum_sub_distrib, hq1]; change 1 - maxDiagMass p q = 0; linarith
  ext a
  have hp_eq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sub_nonneg.mpr (min_le_left _ _)).mp
    hsp a (Finset.mem_univ a)
  have hq_eq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sub_nonneg.mpr (min_le_right _ _)).mp
    hsq a (Finset.mem_univ a)
  linarith

private lemma maxDiagCoupling_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ a, 0 ≤ q a) :
    ∀ ab : α × α, 0 ≤ maxDiagCoupling p q ab := by
  intro ⟨a, b⟩
  dsimp only [maxDiagCoupling]
  by_cases hS : maxDiagMass p q = 1
  · simp only [hS, ↓reduceIte]; split_ifs <;> [exact hp0 a; exact le_rfl]
  · simp only [hS, ↓reduceIte]
    have hden : 0 < 1 - maxDiagMass p q :=
      sub_pos.mpr (lt_of_le_of_ne (maxDiagMass_le_one hp1) hS)
    have hrem : 0 ≤ (p a - min (p a) (q a)) * (q b - min (p b) (q b)) / (1 - maxDiagMass p q) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
        (sub_nonneg.mpr (min_le_right _ _))) hden.le
    split_ifs <;> exact add_nonneg (by first | exact le_min (hp0 a) (hq0 a) | exact le_rfl) hrem

private lemma maxDiagCoupling_fst_marginal {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hq1 : ∑ a, q a = 1) (a : α) :
    (∑ b : α, maxDiagCoupling p q (a, b)) = p a := by
  dsimp only [maxDiagCoupling]
  by_cases hS : maxDiagMass p q = 1
  · simp only [hS, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
  · have hden : 1 - maxDiagMass p q ≠ 0 := sub_ne_zero.mpr (Ne.symm hS)
    have hsum_q : (∑ b : α, (q b - min (p b) (q b))) = 1 - maxDiagMass p q := by
      rw [Finset.sum_sub_distrib, hq1]; rfl
    simp only [hS, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    have hprod : (∑ b : α, (p a - min (p a) (q a)) * (q b - min (p b) (q b)) /
        (1 - maxDiagMass p q)) = p a - min (p a) (q a) := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, hsum_q,
        mul_inv_cancel₀ hden, mul_one]
    rw [hprod]; ring

private lemma maxDiagCoupling_snd_marginal {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (b : α) :
    (∑ a : α, maxDiagCoupling p q (a, b)) = q b := by
  dsimp only [maxDiagCoupling]
  by_cases hS : maxDiagMass p q = 1
  · simp only [hS, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    exact congrFun (eq_of_maxDiagMass_eq_one hp1 hq1 hS) b
  · have hden : 1 - maxDiagMass p q ≠ 0 := sub_ne_zero.mpr (Ne.symm hS)
    have hsum_p : (∑ a : α, (p a - min (p a) (q a))) = 1 - maxDiagMass p q := by
      rw [Finset.sum_sub_distrib, hp1]; rfl
    simp only [hS, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    have hprod : (∑ a : α, (p a - min (p a) (q a)) * (q b - min (p b) (q b)) /
        (1 - maxDiagMass p q)) = q b - min (p b) (q b) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_p]
      rw [mul_comm (1 - maxDiagMass p q), mul_assoc, mul_inv_cancel₀ hden, mul_one]
    rw [hprod]; ring

private lemma maxDiagCoupling_diag {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (z : α) :
    maxDiagCoupling p q (z, z) = min (p z) (q z) := by
  dsimp only [maxDiagCoupling]
  by_cases hS : maxDiagMass p q = 1
  · rw [ite_eq_left hS, ite_eq_left rfl, eq_of_maxDiagMass_eq_one hp1 hq1 hS, min_self]
  · rw [ite_eq_right hS, ite_eq_left rfl]
    have hzero : (p z - min (p z) (q z)) * (q z - min (p z) (q z)) = 0 := by
      rcases le_total (p z) (q z) with h | h <;>
        [rw [min_eq_left h, sub_self, zero_mul]; rw [min_eq_right h, sub_self, mul_zero]]
    rw [hzero, zero_div, add_zero]

private lemma maxDiagCoupling_xor_le {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (z : α) :
    (∑ ab ∈ Finset.univ.filter (fun ab : α × α ↦ (ab.1 = z) ≠ (ab.2 = z)),
      maxDiagCoupling p q ab) ≤ max (p z) (q z) := by
  let γ := maxDiagCoupling p q
  have hfst := maxDiagCoupling_fst_marginal (p := p) hq1 z
  have hsnd := maxDiagCoupling_snd_marginal hp1 hq1 z
  have hdiag := maxDiagCoupling_diag hp1 hq1 z
  have hpart1 : (∑ b with b ≠ z, γ (z, b)) = p z - min (p z) (q z) := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset α)
      (fun b ↦ γ (z, b)) (Finset.mem_univ z)
    rw [show (Finset.univ : Finset α).erase z = Finset.univ.filter (· ≠ z) by
      ext; simp [Finset.mem_erase]] at hs; linarith
  have hpart2 : (∑ a with a ≠ z, γ (a, z)) = q z - min (p z) (q z) := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset α)
      (fun a ↦ γ (a, z)) (Finset.mem_univ z)
    rw [show (Finset.univ : Finset α).erase z = Finset.univ.filter (· ≠ z) by
      ext; simp [Finset.mem_erase]] at hs; linarith
  let S₁ : Finset (α × α) := Finset.univ.filter (fun ab ↦ ab.1 = z ∧ ab.2 ≠ z)
  let S₂ : Finset (α × α) := Finset.univ.filter (fun ab ↦ ab.1 ≠ z ∧ ab.2 = z)
  have hfilt_eq : Finset.univ.filter (fun ab : α × α ↦ (ab.1 = z) ≠ (ab.2 = z)) = S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hsum1 : (∑ ab ∈ S₁, γ ab) = ∑ b with b ≠ z, γ (z, b) :=
    Finset.sum_nbij' (·.2) (z, ·) (fun _ h ↦ by simp [(Finset.mem_filter.mp h).2.2])
      (fun _ h ↦ by simp [S₁, (Finset.mem_filter.mp h).2])
      (fun _ h ↦ Prod.ext (Finset.mem_filter.mp h).2.1.symm rfl) (fun _ _ ↦ rfl)
      (fun _ h ↦ congrArg γ (Prod.ext (Finset.mem_filter.mp h).2.1 rfl))
  have hsum2 : (∑ ab ∈ S₂, γ ab) = ∑ a with a ≠ z, γ (a, z) :=
    Finset.sum_nbij' (·.1) (·, z) (fun _ h ↦ by simp [(Finset.mem_filter.mp h).2.1])
      (fun _ h ↦ by simp [S₂, (Finset.mem_filter.mp h).2])
      (fun _ h ↦ Prod.ext rfl (Finset.mem_filter.mp h).2.2.symm) (fun _ _ ↦ rfl)
      (fun _ h ↦ congrArg γ (Prod.ext rfl (Finset.mem_filter.mp h).2.2))
  rw [hfilt_eq, Finset.sum_union hdisj, hsum1, hsum2, hpart1, hpart2]
  rcases le_total (p z) (q z) with h | h
  · rw [min_eq_left h, max_eq_right h]; linarith [hp0 z]
  · rw [min_eq_right h, max_eq_left h]; linarith [hq0 z]

end MaximalCoupling

/-! ### Step 2: Markov Coupling Chain on `Fin r → Option V` -/

section MarkovCouplingChain

private noncomputable def markovCoupling [Fintype V] [DecidableEq V] :
    ∀ {r : ℕ} (_μ : Fin r → Option V → ℝ), (Fin r → Option V) → ℝ
  | 0, _, _ => 1
  | 1, μ, ω => μ 0 (ω 0)
  | m + 2, μ, ω =>
      let prev := Fin.init ω
      let μ_prev : Fin (m + 1) → Option V → ℝ := fun i ↦ μ i.castSucc
      let p := μ (Fin.last m).castSucc
      let q := μ (Fin.last (m + 1))
      if p (ω (Fin.last m).castSucc) = 0 then 0
      else markovCoupling μ_prev prev *
        (maxDiagCoupling p q (ω (Fin.last m).castSucc, ω (Fin.last (m + 1))) /
          p (ω (Fin.last m).castSucc))

private lemma markovCoupling_snoc [Fintype V] [DecidableEq V]
    {m : ℕ} (μ : Fin (m + 2) → Option V → ℝ) (ω₀ : Fin (m + 1) → Option V) (o : Option V) :
    markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) =
      if μ (Fin.last m).castSucc (ω₀ (Fin.last m)) = 0 then 0
      else markovCoupling (fun i ↦ μ i.castSucc) ω₀ *
        (maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1)))
          (ω₀ (Fin.last m), o) / μ (Fin.last m).castSucc (ω₀ (Fin.last m))) := by
  have h1 := Fin.snoc_castSucc (α := fun _ ↦ Option V) o ω₀ (Fin.last m)
  have h2 := Fin.snoc_last (α := fun _ ↦ Option V) o ω₀
  have h3 := Fin.init_snoc (α := fun _ ↦ Option V) o ω₀
  change (if μ (Fin.last m).castSucc
        (Fin.snoc (α := fun _ ↦ Option V) ω₀ o (Fin.last m).castSucc) = 0 then 0
      else markovCoupling (fun i ↦ μ i.castSucc)
          (Fin.init (Fin.snoc (α := fun _ ↦ Option V) ω₀ o)) *
        (maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1)))
          (Fin.snoc (α := fun _ ↦ Option V) ω₀ o (Fin.last m).castSucc,
            Fin.snoc (α := fun _ ↦ Option V) ω₀ o (Fin.last (m + 1))) /
          μ (Fin.last m).castSucc
            (Fin.snoc (α := fun _ ↦ Option V) ω₀ o (Fin.last m).castSucc))) = _
  rw [h1, h2, h3]

private lemma markovCoupling_nonneg [Fintype V] [DecidableEq V] :
    ∀ {r : ℕ} {μ : Fin r → Option V → ℝ}
      (_hμ0 : ∀ t o, 0 ≤ μ t o) (_hμ1 : ∀ t, ∑ o, μ t o = 1) (ω : Fin r → Option V),
      0 ≤ markovCoupling μ ω
  | 0, _, _, _, _ => zero_le_one
  | 1, μ, hμ0, _, ω => hμ0 0 (ω 0)
  | m + 2, μ, hμ0, hμ1, ω => by
    dsimp only [markovCoupling]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg
        (markovCoupling_nonneg (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc) (Fin.init ω))
        (div_nonneg (maxDiagCoupling_nonneg (hμ0 (Fin.last m).castSucc)
          (hμ1 (Fin.last m).castSucc) (hμ0 (Fin.last (m + 1))) _) (hμ0 _ _))

private lemma snoc_sum_eq [Fintype V] {m : ℕ} (f : (Fin (m + 2) → Option V) → ℝ) :
    (∑ ω : Fin (m + 2) → Option V, f ω) =
      ∑ ω₀ : Fin (m + 1) → Option V, ∑ o : Option V,
        f (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Option V)),
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma maxDiag_zero_of_fst_zero {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) {a : α} (ha : p a = 0) (b : α) : maxDiagCoupling p q (a, b) = 0 := by
  have hle := Finset.single_le_sum (fun y _ ↦ maxDiagCoupling_nonneg hp0 hp1 hq0 (a, y))
    (Finset.mem_univ b)
  rw [maxDiagCoupling_fst_marginal hq1 a, ha] at hle
  exact le_antisymm hle (maxDiagCoupling_nonneg hp0 hp1 hq0 (a, b))

private lemma markovCoupling_marginal_and_snoc_aux [Fintype V] [DecidableEq V]
    {m : ℕ} {μ : Fin (m + 2) → Option V → ℝ}
    (hμ0 : ∀ t o, 0 ≤ μ t o) (hμ1 : ∀ t, ∑ o, μ t o = 1)
    (ih : ∀ t o₀, (∑ ω ∈ Finset.univ.filter (fun ω ↦ ω t = o₀),
      markovCoupling (fun i ↦ μ i.castSucc) ω) = μ t.castSucc o₀)
    (ω₀ : Fin (m + 1) → Option V) :
    (∑ o : Option V, markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o)) =
      markovCoupling (fun i ↦ μ i.castSucc) ω₀ := by
  simp_rw [markovCoupling_snoc]
  by_cases hp0 : μ (Fin.last m).castSucc (ω₀ (Fin.last m)) = 0
  · simp only [hp0, ↓reduceIte, Finset.sum_const_zero]
    have hnn : ∀ ω' ∈ Finset.univ.filter (fun ω' : Fin (m + 1) → Option V ↦
        ω' (Fin.last m) = ω₀ (Fin.last m)), 0 ≤ markovCoupling (fun i ↦ μ i.castSucc) ω' :=
      fun ω' _ ↦ markovCoupling_nonneg (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc) ω'
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      ((ih (Fin.last m) (ω₀ (Fin.last m))).trans hp0) ω₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).symm
  · simp only [hp0, ↓reduceIte, ← Finset.mul_sum]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [maxDiagCoupling_fst_marginal (hμ1 (Fin.last (m + 1))) (ω₀ (Fin.last m)),
      mul_inv_cancel₀ hp0, mul_one]

private lemma markovCoupling_marginal [Fintype V] [DecidableEq V] :
    ∀ {r : ℕ} {μ : Fin r → Option V → ℝ}
      (_hμ0 : ∀ t o, 0 ≤ μ t o) (_hμ1 : ∀ t, ∑ o, μ t o = 1)
      (t : Fin r) (o₀ : Option V),
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ ω t = o₀), markovCoupling μ ω) = μ t o₀
  | 0, _, _, _, t, _ => Fin.elim0 t
  | 1, μ, _, _, t, o₀ => by
    have ht0 : t = 0 := Fin.eq_zero t; subst ht0
    have hfilt : (Finset.univ.filter (fun ω : Fin 1 → Option V ↦ ω 0 = o₀)) = {fun _ ↦ o₀} := by
      ext ω; simp [funext_iff, Fin.forall_fin_one]
    rw [hfilt, Finset.sum_singleton]; rfl
  | m + 2, μ, hμ0, hμ1, t, o₀ => by
    let μ_prev : Fin (m + 1) → Option V → ℝ := fun i ↦ μ i.castSucc
    have ih := markovCoupling_marginal (r := m + 1) (μ := μ_prev)
      (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc)
    rw [Finset.sum_filter, snoc_sum_eq]
    induction t using Fin.lastCases with
    | last =>
      have hinner : ∀ ω₀ : Fin (m + 1) → Option V,
          (∑ o : Option V,
            if Fin.snoc (α := fun _ ↦ Option V) ω₀ o (Fin.last (m + 1)) = o₀ then
              markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) else 0) =
          if μ (Fin.last m).castSucc (ω₀ (Fin.last m)) = 0 then 0
          else markovCoupling μ_prev ω₀ *
            (maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1)))
              (ω₀ (Fin.last m), o₀) / μ (Fin.last m).castSucc (ω₀ (Fin.last m))) := by
        intro ω₀; simp only [Fin.snoc_last]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ o₀), markovCoupling_snoc]
      simp_rw [hinner]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (m + 1) → Option V)))
        (t := (Finset.univ : Finset (Option V)))
        (g := fun ω₀ : Fin (m + 1) → Option V ↦ ω₀ (Fin.last m)) (fun _ _ ↦ Finset.mem_univ _)]
      have hterm : ∀ a ∈ (Finset.univ : Finset (Option V)),
          (∑ ω₀ ∈ Finset.univ.filter
            (fun ω₀ : Fin (m + 1) → Option V ↦ ω₀ (Fin.last m) = a),
            (if μ (Fin.last m).castSucc (ω₀ (Fin.last m)) = 0 then 0
            else markovCoupling μ_prev ω₀ *
              (maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1)))
                (ω₀ (Fin.last m), o₀) / μ (Fin.last m).castSucc (ω₀ (Fin.last m))))) =
          maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1))) (a, o₀) := by
        intro a _
        rw [Finset.sum_congr rfl fun ω₀ hω₀ ↦ by rw [(Finset.mem_filter.mp hω₀).2]]
        by_cases ha : μ (Fin.last m).castSucc a = 0
        · simp only [ha, ↓reduceIte, Finset.sum_const_zero]
          exact (maxDiag_zero_of_fst_zero (hμ0 _) (hμ1 _) (hμ0 _) (hμ1 _) ha o₀).symm
        · simp only [ha, ↓reduceIte, ← Finset.sum_mul, ih (Fin.last m) a]
          change μ (Fin.last m).castSucc a *
            (maxDiagCoupling (μ (Fin.last m).castSucc) (μ (Fin.last (m + 1))) (a, o₀) /
              μ (Fin.last m).castSucc a) = _
          rw [mul_div_cancel₀ _ ha]
      rw [Finset.sum_congr rfl hterm]
      exact maxDiagCoupling_snd_marginal (hμ1 (Fin.last m).castSucc) (hμ1 (Fin.last (m + 1))) o₀
    | cast j =>
      have hinner : ∀ ω₀ : Fin (m + 1) → Option V,
          (∑ o : Option V,
            if Fin.snoc (α := fun _ ↦ Option V) ω₀ o j.castSucc = o₀ then
              markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) else 0) =
          if ω₀ j = o₀ then markovCoupling μ_prev ω₀ else 0 := fun ω₀ ↦ by
        simp only [Fin.snoc_castSucc]; split_ifs
        · exact markovCoupling_marginal_and_snoc_aux hμ0 hμ1 ih ω₀
        · exact Finset.sum_const_zero
      simp_rw [hinner, ← Finset.sum_filter]; exact ih j o₀

private lemma markovCoupling_snoc_sum [Fintype V] [DecidableEq V]
    {m : ℕ} {μ : Fin (m + 2) → Option V → ℝ}
    (hμ0 : ∀ t o, 0 ≤ μ t o) (hμ1 : ∀ t, ∑ o, μ t o = 1) (ω₀ : Fin (m + 1) → Option V) :
    (∑ o : Option V, markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o)) =
      markovCoupling (fun i ↦ μ i.castSucc) ω₀ :=
  markovCoupling_marginal_and_snoc_aux hμ0 hμ1
    (markovCoupling_marginal (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc)) ω₀

private lemma markovCoupling_consec_marginal [Fintype V] [DecidableEq V] :
    ∀ {r : ℕ} {μ : Fin r → Option V → ℝ}
      (_hμ0 : ∀ t o, 0 ≤ μ t o) (_hμ1 : ∀ t, ∑ o, μ t o = 1)
      (t : Fin r) (ht : t.val + 1 < r) (a b : Option V),
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ ω t = a ∧ ω ⟨t.val + 1, ht⟩ = b),
        markovCoupling μ ω) = maxDiagCoupling (μ t) (μ ⟨t.val + 1, ht⟩) (a, b)
  | 0, _, _, _, t, _, _, _ => Fin.elim0 t
  | 1, _, _, _, _, ht, _, _ => by omega
  | m + 2, μ, hμ0, hμ1, t, ht, a, b => by
    let μ_prev : Fin (m + 1) → Option V → ℝ := fun i ↦ μ i.castSucc
    let i₀ : Fin (m + 2) := (Fin.last m).castSucc
    let i₁ : Fin (m + 2) := Fin.last (m + 1)
    rw [Finset.sum_filter, snoc_sum_eq]
    by_cases hlast : t.val = m
    · have ht_eq : t = i₀ := Fin.ext hlast
      have htp_eq : (⟨t.val + 1, ht⟩ : Fin (m + 2)) = i₁ := Fin.ext (by simp [i₁, hlast])
      have hcongr_idx : ∀ ω₀ : Fin (m + 1) → Option V, ∀ o : Option V,
          (Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = a ∧
            Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = b) ↔
          (ω₀ (Fin.last m) = a ∧ o = b) := fun ω₀ o ↦ by
        have h1 : Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = ω₀ (Fin.last m) := by
          rw [ht_eq]; exact Fin.snoc_castSucc (α := fun _ ↦ Option V) o ω₀ (Fin.last m)
        have h2 : Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = o := by
          rw [htp_eq]; exact Fin.snoc_last (α := fun _ ↦ Option V) o ω₀
        rw [h1, h2]
      have hinner : ∀ ω₀ : Fin (m + 1) → Option V,
          (∑ o : Option V,
            if Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = a ∧
                Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = b then
              markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) else 0) =
          if ω₀ (Fin.last m) = a then
            if μ i₀ a = 0 then 0
            else markovCoupling μ_prev ω₀ * (maxDiagCoupling (μ i₀) (μ i₁) (a, b) / μ i₀ a)
          else 0 := fun ω₀ ↦ by
        simp_rw [hcongr_idx ω₀]
        by_cases ha : ω₀ (Fin.last m) = a
        · simp only [ha, true_and, ↓reduceIte]
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b), markovCoupling_snoc, ha]
        · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hinner, ← Finset.sum_filter, congrArg μ ht_eq, congrArg μ htp_eq]
      by_cases ha0 : μ i₀ a = 0
      · simp only [ha0, ↓reduceIte, Finset.sum_const_zero]
        exact (maxDiag_zero_of_fst_zero (hμ0 i₀) (hμ1 i₀) (hμ0 i₁) (hμ1 i₁) ha0 b).symm
      · have hmarg := markovCoupling_marginal (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc)
          (Fin.last m) a
        simp only [ha0, ↓reduceIte, ← Finset.sum_mul]; rw [hmarg]; exact mul_div_cancel₀ _ ha0
    · have hlt : t.val + 1 < m + 1 := by omega
      let t₀ : Fin (m + 1) := ⟨t.val, by omega⟩
      let t₀' : Fin (m + 1) := ⟨t₀.val + 1, hlt⟩
      have hcongr_idx : ∀ ω₀ : Fin (m + 1) → Option V, ∀ o : Option V,
          (Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = a ∧
            Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = b) ↔
          (ω₀ t₀ = a ∧ ω₀ t₀' = b) := fun ω₀ o ↦ by
        have ht_eq : t = t₀.castSucc := rfl
        have htp_eq : (⟨t.val + 1, ht⟩ : Fin (m + 2)) = t₀'.castSucc := rfl
        have h1 : Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = ω₀ t₀ := by
          rw [ht_eq]; exact Fin.snoc_castSucc (α := fun _ ↦ Option V) o ω₀ t₀
        have h2 : Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = ω₀ t₀' := by
          rw [htp_eq]; exact Fin.snoc_castSucc (α := fun _ ↦ Option V) o ω₀ t₀'
        rw [h1, h2]
      have hinner : ∀ ω₀ : Fin (m + 1) → Option V,
          (∑ o : Option V,
            if Fin.snoc (α := fun _ ↦ Option V) ω₀ o t = a ∧
                Fin.snoc (α := fun _ ↦ Option V) ω₀ o ⟨t.val + 1, ht⟩ = b then
              markovCoupling μ (Fin.snoc (α := fun _ ↦ Option V) ω₀ o) else 0) =
          if ω₀ t₀ = a ∧ ω₀ t₀' = b then markovCoupling μ_prev ω₀ else 0 := fun ω₀ ↦ by
        simp_rw [hcongr_idx ω₀]
        split_ifs <;> [exact markovCoupling_snoc_sum hμ0 hμ1 ω₀; exact Finset.sum_const_zero]
      simp_rw [hinner, ← Finset.sum_filter]
      exact markovCoupling_consec_marginal (fun i ↦ hμ0 i.castSucc) (fun i ↦ hμ1 i.castSucc)
        t₀ hlt a b

private lemma markovCoupling_sum_eq_one [Fintype V] [DecidableEq V]
    {r : ℕ} {μ : Fin r → Option V → ℝ}
    (hμ0 : ∀ t o, 0 ≤ μ t o) (hμ1 : ∀ t, ∑ o, μ t o = 1) (hr : 0 < r) :
    (∑ ω : Fin r → Option V, markovCoupling μ ω) = 1 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin r → Option V))) (t := (Finset.univ : Finset (Option V)))
    (g := fun ω : Fin r → Option V ↦ ω ⟨0, hr⟩) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [markovCoupling_marginal hμ0 hμ1 ⟨0, hr⟩]; exact hμ1 ⟨0, hr⟩

private lemma markovCoupling_consec_xor_le [Fintype V] [DecidableEq V]
    {r : ℕ} {μ : Fin r → Option V → ℝ}
    (hμ0 : ∀ t o, 0 ≤ μ t o) (hμ1 : ∀ t, ∑ o, μ t o = 1)
    (t : Fin r) (ht : t.val + 1 < r) (z : V) :
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ (ω t = some z) ≠ (ω ⟨t.val + 1, ht⟩ = some z)),
      markovCoupling μ ω) ≤ max (μ t (some z)) (μ ⟨t.val + 1, ht⟩ (some z)) := by
  let t' : Fin r := ⟨t.val + 1, ht⟩
  have hfw := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ω : Fin r → Option V ↦ (ω t = some z) ≠ (ω t' = some z)))
    (t := Finset.univ.filter (fun ab : Option V × Option V ↦ (ab.1 = some z) ≠ (ab.2 = some z)))
    (g := fun ω ↦ (ω t, ω t')) (f := fun ω ↦ markovCoupling μ ω)
    (fun _ hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
  rw [← hfw]
  have hm : ∀ ab ∈ Finset.univ.filter (fun ab : Option V × Option V ↦
      (ab.1 = some z) ≠ (ab.2 = some z)),
      (∑ ω ∈ (Finset.univ.filter (fun ω : Fin r → Option V ↦
        (ω t = some z) ≠ (ω t' = some z))).filter (fun ω ↦ (ω t, ω t') = ab),
        markovCoupling μ ω) = maxDiagCoupling (μ t) (μ t') ab := fun ab hab ↦ by
    have hflt : (Finset.univ.filter (fun ω : Fin r → Option V ↦
        (ω t = some z) ≠ (ω t' = some z))).filter (fun ω ↦ (ω t, ω t') = ab) =
        Finset.univ.filter (fun ω : Fin r → Option V ↦ ω t = ab.1 ∧ ω t' = ab.2) := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; exact (Finset.mem_filter.mp hab).2,
        h1, h2⟩⟩
    rw [hflt]; exact markovCoupling_consec_marginal hμ0 hμ1 t ht ab.1 ab.2
  rw [Finset.sum_congr rfl hm]
  exact maxDiagCoupling_xor_le (hμ0 t) (hμ1 t) (hμ0 t') (hμ1 t') (some z)

end MarkovCouplingChain

/-! ### Step 3: Geodesic Spliced Walks and Edge-Usage Bounds -/

section GeodesicSplicing

private lemma dist_getVert_eq_of_length_eq_dist {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i : ℕ} (hi : i ≤ p.length) : G.dist u (p.getVert i) = i := by
  have hdist := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, min_eq_left hi] at hdist; exact hdist.symm

private def ValidStepChoice (G : SimpleGraph V) (u v : V) (p : G.Walk u v)
    (o : ℕ → Option V) : Prop :=
  ∀ i : ℕ, i < p.length → match o i with
    | none => True
    | some z => G.Adj (p.getVert i) z ∧ G.Adj z (p.getVert (i + 1))

private lemma validStepChoice_adj_fst {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {o : ℕ → Option V} (ho : ValidStepChoice G u v p o) {i : ℕ} (hi : i < p.length)
    {z : V} (hoz : o i = some z) : G.Adj (p.getVert i) z := by
  have h := ho i hi; rw [hoz] at h; exact h.1

private lemma validStepChoice_adj_snd {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {o : ℕ → Option V} (ho : ValidStepChoice G u v p o) {i : ℕ} (hi : i < p.length)
    {z : V} (hoz : o i = some z) : G.Adj z (p.getVert (i + 1)) := by
  have h := ho i hi; rw [hoz] at h; exact h.2

private def chainWalk [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) :
    ∀ k : ℕ, k ≤ p.length → G.Walk (p.getVert k) v
  | k, _ =>
    if hk0 : k = p.length then Walk.nil.copy rfl (by rw [hk0, Walk.getVert_length])
    else if hk1 : k + 1 = p.length then
      match hok : o k with
      | none => (Walk.cons (p.adj_getVert_succ (by omega)) Walk.nil).copy rfl
          (by rw [hk1, Walk.getVert_length])
      | some z => (Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
          (Walk.cons (validStepChoice_adj_snd ho (by omega) hok) Walk.nil)).copy rfl
          (by rw [hk1, Walk.getVert_length])
    else
      match hok : o k with
      | none =>
        Walk.cons (p.adj_getVert_succ (by omega)) (chainWalk p o ho (k + 1) (by omega))
      | some z =>
        if hok1 : o (k + 1) = some z then
          Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
            (Walk.cons (validStepChoice_adj_snd ho (by omega) hok1)
              (chainWalk p o ho (k + 2) (by omega)))
        else
          Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
            (Walk.cons (validStepChoice_adj_snd ho (by omega) hok)
              (chainWalk p o ho (k + 1) (by omega)))
termination_by k _ => p.length - k

private lemma chainWalk_eq_end [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk : k ≤ p.length)
    (hk0 : k = p.length) :
    chainWalk p o ho k hk = Walk.nil.copy rfl (by rw [hk0, Walk.getVert_length]) := by
  rw [chainWalk]; simp only [hk0, ↓reduceDIte]

private lemma chainWalk_last_none [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk : k ≤ p.length)
    (hk1 : k + 1 = p.length) (hok : o k = none) :
    chainWalk p o ho k hk =
      (Walk.cons (p.adj_getVert_succ (by omega)) Walk.nil).copy rfl
        (by rw [hk1, Walk.getVert_length]) := by
  rw [chainWalk]; have hk0 : k ≠ p.length := by omega
  simp only [hk0, hk1, ↓reduceDIte]; split <;> [rfl; (rename_i h; rw [hok] at h; simp at h)]

private lemma chainWalk_last_some [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk : k ≤ p.length)
    (hk1 : k + 1 = p.length) {z : V} (hok : o k = some z) :
    chainWalk p o ho k hk =
      (Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
        (Walk.cons (validStepChoice_adj_snd ho (by omega) hok) Walk.nil)).copy rfl
          (by rw [hk1, Walk.getVert_length]) := by
  rw [chainWalk]; have hk0 : k ≠ p.length := by omega
  simp only [hk0, hk1, ↓reduceDIte]
  split
  · rename_i h; rw [hok] at h; simp at h
  · rename_i z' h; obtain rfl := Option.some.inj (h.symm.trans hok); rfl

private lemma chainWalk_step_none [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk2 : k + 2 ≤ p.length)
    (hok : o k = none) :
    chainWalk p o ho k (by omega) =
      Walk.cons (p.adj_getVert_succ (by omega)) (chainWalk p o ho (k + 1) (by omega)) := by
  rw [chainWalk]
  have hk0 : k ≠ p.length := by omega
  have hk1 : k + 1 ≠ p.length := by omega
  simp only [hk0, hk1, ↓reduceDIte]; split <;> [rfl; (rename_i h; rw [hok] at h; simp at h)]

private lemma chainWalk_step_merge [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk2 : k + 2 ≤ p.length)
    {z : V} (hok : o k = some z) (hok1 : o (k + 1) = some z) :
    chainWalk p o ho k (by omega) =
      Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
        (Walk.cons (validStepChoice_adj_snd ho (by omega) hok1)
          (chainWalk p o ho (k + 2) hk2)) := by
  rw [chainWalk]
  have hk0 : k ≠ p.length := by omega
  have hk1 : k + 1 ≠ p.length := by omega
  simp only [hk0, hk1, ↓reduceDIte]
  split
  · rename_i h; rw [hok] at h; simp at h
  · rename_i z' h; obtain rfl := Option.some.inj (h.symm.trans hok); simp only [hok1, ↓reduceDIte]

private lemma chainWalk_step_some [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) {k : ℕ} (hk2 : k + 2 ≤ p.length)
    {z : V} (hok : o k = some z) (hne : o (k + 1) ≠ some z) :
    chainWalk p o ho k (by omega) =
      Walk.cons (validStepChoice_adj_fst ho (by omega) hok)
        (Walk.cons (validStepChoice_adj_snd ho (by omega) hok)
          (chainWalk p o ho (k + 1) (by omega))) := by
  rw [chainWalk]
  have hk0 : k ≠ p.length := by omega
  have hk1 : k + 1 ≠ p.length := by omega
  simp only [hk0, hk1, ↓reduceDIte]
  split
  · rename_i h; rw [hok] at h; simp at h
  · rename_i z' h; obtain rfl := Option.some.inj (h.symm.trans hok); simp only [hne, ↓reduceDIte]

private lemma chainWalk_length_le [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (o : ℕ → Option V) (ho : ValidStepChoice G u v p o) :
    ∀ k (hk : k ≤ p.length), (chainWalk p o ho k hk).length ≤ 2 * (p.length - k)
  | k, hk => by
    by_cases hk0 : k = p.length
    · rw [chainWalk_eq_end p o ho hk hk0, Walk.length_copy, Walk.length_nil]; omega
    · by_cases hk1 : k + 1 = p.length
      · cases hok : o k with
        | none => rw [chainWalk_last_none p o ho hk hk1 hok, Walk.length_copy, Walk.length_cons,
            Walk.length_nil]; omega
        | some z => rw [chainWalk_last_some p o ho hk hk1 hok, Walk.length_copy, Walk.length_cons,
            Walk.length_cons, Walk.length_nil]; omega
      · have hk2 : k + 2 ≤ p.length := by omega
        cases hok : o k with
        | none => rw [chainWalk_step_none p o ho hk2 hok, Walk.length_cons]
                  have := chainWalk_length_le p o ho (k + 1) (by omega); omega
        | some z =>
          by_cases hok1 : o (k + 1) = some z
          · rw [chainWalk_step_merge p o ho hk2 hok hok1, Walk.length_cons, Walk.length_cons]
            have := chainWalk_length_le p o ho (k + 2) hk2; omega
          · rw [chainWalk_step_some p o ho hk2 hok hok1, Walk.length_cons, Walk.length_cons]
            have := chainWalk_length_le p o ho (k + 1) (by omega); omega
termination_by k _ => p.length - k

private lemma mem_edges_chainWalk [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (o : ℕ → Option V) (ho : ValidStepChoice G u v p o)
    {e : Sym2 V} : ∀ k (hk : k ≤ p.length)
      (_hprev : ∀ z, k ≠ 0 → k < p.length → o (k - 1) = some z → o k ≠ some z),
      e ∈ (chainWalk p o ho k hk).edges →
      ∃ s : ℕ, k ≤ s ∧ s < p.length ∧
        ((o s = none ∧ e = s(p.getVert s, p.getVert (s + 1))) ∨
         (∃ z, o s = some z ∧
           ((e = s(p.getVert s, z) ∧ (s = 0 ∨ o (s - 1) ≠ some z)) ∨
            (e = s(z, p.getVert (s + 1)) ∧ (s + 1 = p.length ∨ o (s + 1) ≠ some z)))))
  | k, hk, hprev, he => by
    by_cases hk0 : k = p.length
    · rw [chainWalk_eq_end p o ho hk hk0, Walk.edges_copy, Walk.edges_nil] at he; simp at he
    · by_cases hk1 : k + 1 = p.length
      · cases hok : o k with
        | none =>
          rw [chainWalk_last_none p o ho hk hk1 hok, Walk.edges_copy, Walk.edges_cons,
            Walk.edges_nil, List.mem_singleton] at he
          exact ⟨k, le_rfl, by omega, Or.inl ⟨hok, he⟩⟩
        | some z =>
          rw [chainWalk_last_some p o ho hk hk1 hok, Walk.edges_copy, Walk.edges_cons,
            Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_singleton] at he
          rcases he with rfl | rfl
          · refine ⟨k, le_rfl, by omega, Or.inr ⟨z, hok, Or.inl ⟨rfl, ?_⟩⟩⟩
            by_cases hk_z : k = 0 <;>
              [exact Or.inl hk_z; exact Or.inr fun h ↦ hprev z hk_z (by omega) h hok]
          · exact ⟨k, le_rfl, by omega, Or.inr ⟨z, hok, Or.inr ⟨rfl, Or.inl hk1⟩⟩⟩
      · have hk2 : k + 2 ≤ p.length := by omega
        cases hok : o k with
        | none =>
          rw [chainWalk_step_none p o ho hk2 hok, Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨k, le_rfl, by omega, Or.inl ⟨hok, rfl⟩⟩
          · obtain ⟨s, hks, hsl, hs⟩ := mem_edges_chainWalk p hp o ho (k + 1) (by omega)
              (fun z _ _ hz ↦ by simp [hok] at hz) he'
            exact ⟨s, by omega, hsl, hs⟩
        | some z =>
          by_cases hok1 : o (k + 1) = some z
          · rw [chainWalk_step_merge p o ho hk2 hok hok1, Walk.edges_cons, Walk.edges_cons,
              List.mem_cons, List.mem_cons] at he
            have hprev2 :
                ∀ w, k + 2 ≠ 0 → k + 2 < p.length → o (k + 1) = some w → o (k + 2) ≠ some w := by
              intro w _ hk3 hw hbad
              obtain rfl := Option.some.inj (hw.symm.trans hok1)
              have h1 := validStepChoice_adj_fst ho (by omega) hok
              have h2 := validStepChoice_adj_snd ho hk3 hbad
              have hr_k : G.Reachable u (p.getVert k) := ⟨p.take k⟩
              have htri1 := hr_k.dist_triangle_left w
              have htri2 := (hr_k.trans h1.reachable).dist_triangle_left (p.getVert (k + 3))
              rw [dist_getVert_eq_of_length_eq_dist p hp (by omega),
                G.dist_eq_one_iff_adj.mpr h1] at htri1
              rw [dist_getVert_eq_of_length_eq_dist p hp (by omega),
                G.dist_eq_one_iff_adj.mpr h2] at htri2
              omega
            rcases he with rfl | rfl | he'
            · refine ⟨k, le_rfl, by omega, Or.inr ⟨z, hok, Or.inl ⟨rfl, ?_⟩⟩⟩
              by_cases hk_z : k = 0 <;>
                [exact Or.inl hk_z; exact Or.inr fun h ↦ hprev z hk_z (by omega) h hok]
            · refine ⟨k + 1, by omega, by omega, Or.inr ⟨z, hok1, Or.inr ⟨rfl, ?_⟩⟩⟩
              by_cases hk2_eq : k + 2 = p.length <;>
                [exact Or.inl hk2_eq; exact Or.inr (hprev2 z (by omega) (by omega) hok1)]
            · obtain ⟨s, hks, hsl, hs⟩ := mem_edges_chainWalk p hp o ho (k + 2) hk2 hprev2 he'
              exact ⟨s, by omega, hsl, hs⟩
          · rw [chainWalk_step_some p o ho hk2 hok hok1, Walk.edges_cons, Walk.edges_cons,
              List.mem_cons, List.mem_cons] at he
            rcases he with rfl | rfl | he'
            · refine ⟨k, le_rfl, by omega, Or.inr ⟨z, hok, Or.inl ⟨rfl, ?_⟩⟩⟩
              by_cases hk_z : k = 0 <;>
                [exact Or.inl hk_z; exact Or.inr fun h ↦ hprev z hk_z (by omega) h hok]
            · exact ⟨k, le_rfl, by omega, Or.inr ⟨z, hok, Or.inr ⟨rfl, Or.inr hok1⟩⟩⟩
            · obtain ⟨s, hks, hsl, hs⟩ := mem_edges_chainWalk p hp o ho (k + 1) (by omega)
                (fun w _ _ hw ↦ (Option.some.inj (hw.symm.trans hok)) ▸ hok1) he'
              exact ⟨s, by omega, hsl, hs⟩
termination_by k _ _ _ => p.length - k

private lemma dist_step_bounds {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {o : ℕ → Option V} (ho : ValidStepChoice G u v p o)
    {s : ℕ} (hs : s < p.length) {z : V} (hoz : o s = some z) :
    s ≤ G.dist u z ∧ G.dist u z ≤ s + 1 := by
  have h1 := validStepChoice_adj_fst ho hs hoz; have h2 := validStepChoice_adj_snd ho hs hoz
  have hr_s : G.Reachable u (p.getVert s) := ⟨p.take s⟩
  have htri1 := hr_s.dist_triangle_left z
  have htri2 := (hr_s.trans h1.reachable).dist_triangle_left (p.getVert (s + 1))
  rw [dist_getVert_eq_of_length_eq_dist p hp (by omega), G.dist_eq_one_iff_adj.mpr h1] at htri1
  rw [dist_getVert_eq_of_length_eq_dist p hp (by omega), G.dist_eq_one_iff_adj.mpr h2] at htri2
  omega

private lemma sym2_dist_cases {G : SimpleGraph V} {u a b c d : V}
    (h1 : G.dist u a = G.dist u b) (heq : s(a, b) = s(c, d)) :
    G.dist u c = G.dist u a ∧ G.dist u d = G.dist u a := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, h1.symm⟩
  · exact ⟨h1.symm, rfl⟩

private lemma sym2_eq_left_ne {a b z : V} (hne : z ≠ a) (heq : s(b, a) = s(z, a)) : b = z := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; exact absurd h2.symm hne]

private lemma chainWalk_edge_event [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {a b : V} (hab : G.Adj a b)
    (hr_ua : G.Reachable u a) (hr_ub : G.Reachable u b) :
    (∀ o (ho : ValidStepChoice G u v p o), s(a, b) ∉ (chainWalk p o ho 0 (Nat.zero_le _)).edges) ∨
    (∃ t : Fin p.length, ∀ o (ho : ValidStepChoice G u v p o),
      s(a, b) ∈ (chainWalk p o ho 0 (Nat.zero_le _)).edges →
        (s(a, b) = s(p.getVert t, p.getVert (t.val + 1)) ∧ o t = none) ∨
        (∃ z, (s(a, b) = s(p.getVert t, z) ∨ s(a, b) = s(z, p.getVert (t.val + 1))) ∧
          o t = some z)) ∨
    (∃ (t : Fin p.length) (_ : t.val + 1 < p.length) (z : V),
      s(a, b) = s(z, p.getVert (t.val + 1)) ∧
      G.Adj (p.getVert t) z ∧ G.Adj z (p.getVert (t.val + 1)) ∧
      G.Adj (p.getVert (t.val + 1)) z ∧ G.Adj z (p.getVert (t.val + 2)) ∧
      ∀ o (ho : ValidStepChoice G u v p o),
        s(a, b) ∈ (chainWalk p o ho 0 (Nat.zero_le _)).edges →
          (o t = some z ∧ o (t.val + 1) ≠ some z) ∨
          (o t ≠ some z ∧ o (t.val + 1) = some z)) := by
  have hd : ∀ m ≤ p.length, G.dist u (p.getVert m) = m :=
    fun m hm ↦ dist_getVert_eq_of_length_eq_dist p hp hm
  have hne_ab : a ≠ b := G.ne_of_adj hab
  by_cases hdist_eq : G.dist u a = G.dist u b
  · let d := G.dist u a; have hdb : G.dist u b = d := hdist_eq.symm
    by_cases hcase : d = 0 ∨ p.length < d ∨ (p.getVert d ≠ a ∧ p.getVert d ≠ b)
    · refine Or.inl fun o ho hmem ↦ ?_
      obtain ⟨s, _, hsl, hs⟩ :=
        mem_edges_chainWalk p hp o ho 0 (Nat.zero_le _) (fun _ h0 _ _ _ ↦ absurd rfl h0) hmem
      rcases hs with ⟨_, heq⟩ | ⟨z, hoz, ⟨heq, _⟩ | ⟨heq, _⟩⟩
      · obtain ⟨h1, h2⟩ := sym2_dist_cases hdist_eq heq
        have := hd s (by omega); have := hd (s + 1) (by omega); omega
      · obtain ⟨h1, _⟩ := sym2_dist_cases hdist_eq heq
        have hsd : s = d := (hd s (by omega)).symm.trans h1
        rcases hcase with hd0 | hgt | ⟨hna, hnb⟩
        · exact hne_ab ((hr_ua.dist_eq_zero_iff.mp hd0).symm.trans
            (hr_ub.dist_eq_zero_iff.mp (hdb.trans hd0)))
        · omega
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hna (hsd ▸ rfl)
          · exact hnb (hsd ▸ rfl)
      · obtain ⟨_, h2⟩ := sym2_dist_cases hdist_eq heq
        have hs1d : s + 1 = d := (hd (s + 1) (by omega)).symm.trans h2
        rcases hcase with hd0 | hgt | ⟨hna, hnb⟩
        · omega
        · omega
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hnb (hs1d ▸ rfl)
          · exact hna (hs1d ▸ rfl)
    · push Not at hcase; rcases hcase with ⟨hd_pos, hd_le, hvd⟩
      let z : V := if p.getVert d = a then b else a
      have he_eq : s(a, b) = s(z, p.getVert d) := by
        dsimp only [z]
        by_cases hva : p.getVert d = a
        · rw [ite_eq_left hva, hva, Sym2.eq_swap]
        · rw [ite_eq_right hva, hvd hva]
      have hadj_z_vd : G.Adj z (p.getVert d) := by
        rw [← mem_edgeSet, ← he_eq, mem_edgeSet]; exact hab
      have hne_z_vd : z ≠ p.getVert d := G.ne_of_adj hadj_z_vd
      have hmem_elim : ∀ {o : ℕ → Option V} (ho : ValidStepChoice G u v p o),
          s(a, b) ∈ (chainWalk p o ho 0 (Nat.zero_le _)).edges →
          (o d = some z ∧ d < p.length ∧ (d = 0 ∨ o (d - 1) ≠ some z)) ∨
          (o (d - 1) = some z ∧ (d = p.length ∨ o d ≠ some z)) := by
        intro o ho hmem
        obtain ⟨s, _, hsl, hs⟩ :=
          mem_edges_chainWalk p hp o ho 0 (Nat.zero_le _) (fun _ h0 _ _ _ ↦ absurd rfl h0) hmem
        rcases hs with ⟨_, heq⟩ | ⟨w, how, ⟨heq, hprev⟩ | ⟨heq, hnext⟩⟩
        · obtain ⟨h1, h2⟩ := sym2_dist_cases hdist_eq heq
          have := hd s (by omega); have := hd (s + 1) (by omega); omega
        · obtain ⟨h1, _⟩ := sym2_dist_cases hdist_eq heq
          have hsd : s = d := (hd s (by omega)).symm.trans h1; subst hsd
          have hwz : w = z := sym2_eq_left_ne hne_z_vd (by rw [Sym2.eq_swap, ← heq, he_eq])
          exact hwz ▸ Or.inl ⟨how, hsl, hprev⟩
        · obtain ⟨_, h2⟩ := sym2_dist_cases hdist_eq heq
          have hs1d : s + 1 = d := (hd (s + 1) (by omega)).symm.trans h2
          have hsd : s = d - 1 := by omega
          subst hsd
          have hwz : w = z := sym2_eq_left_ne hne_z_vd (by rw [← he_eq, heq, hs1d])
          subst hwz; exact Or.inr ⟨how, by simpa [hs1d] using hnext⟩
      by_cases hd_end : d = p.length
      · refine Or.inr (Or.inl ⟨⟨d - 1, by omega⟩, fun o ho hmem ↦ ?_⟩)
        rcases hmem_elim ho hmem with ⟨_, hlt, _⟩ | ⟨how, _⟩
        · exact absurd hd_end (by omega)
        · exact Or.inr ⟨z, Or.inr (by rw [he_eq]; dsimp; rw [Nat.sub_add_cancel (by omega)]), how⟩
      · have hd_lt : d < p.length := by omega
        by_cases hall4 : G.Adj (p.getVert (d - 1)) z ∧ G.Adj z (p.getVert (d + 1))
        · refine Or.inr (Or.inr ⟨⟨d - 1, by omega⟩, by dsimp; omega, z,
            by rw [he_eq]; dsimp; rw [Nat.sub_add_cancel (by omega)],
            hall4.1, by dsimp; rw [Nat.sub_add_cancel (by omega)]; exact hadj_z_vd,
            by dsimp; rw [Nat.sub_add_cancel (by omega)]; exact hadj_z_vd.symm,
            by dsimp; rw [show d - 1 + 2 = d + 1 by omega]; exact hall4.2,
            fun o ho hmem ↦ ?_⟩)
          rw [show (⟨d - 1, by omega⟩ : Fin p.length).val + 1 = d by dsimp; omega]
          rcases hmem_elim ho hmem with ⟨how, _, hprev⟩ | ⟨how, hnext⟩
          · exact Or.inr ⟨hprev.resolve_left (by omega), how⟩
          · exact Or.inl ⟨how, hnext.resolve_left hd_end⟩
        · by_cases hstep1 : G.Adj (p.getVert (d - 1)) z
          · refine Or.inr (Or.inl ⟨⟨d - 1, by omega⟩, fun o ho hmem ↦ ?_⟩)
            rcases hmem_elim ho hmem with ⟨how, hlt, _⟩ | ⟨how, _⟩
            · exact absurd (validStepChoice_adj_snd ho hlt how) fun h ↦ hall4 ⟨hstep1, h⟩
            · exact Or.inr ⟨z, Or.inr (by rw [he_eq]; dsimp; rw [Nat.sub_add_cancel (by omega)]),
                how⟩
          · refine Or.inr (Or.inl ⟨⟨d, hd_lt⟩, fun o ho hmem ↦ ?_⟩)
            rcases hmem_elim ho hmem with ⟨how, _, _⟩ | ⟨how, _⟩
            · exact Or.inr ⟨z, Or.inl (by rw [he_eq, Sym2.eq_swap]), how⟩
            · exact absurd (validStepChoice_adj_fst ho (by omega) how) hstep1
  · have htri1 := hr_ua.dist_triangle_left b; have htri2 := hr_ub.dist_triangle_left a
    rw [G.dist_eq_one_iff_adj.mpr hab] at htri1
    rw [G.dist_eq_one_iff_adj.mpr hab.symm] at htri2
    let s₀ := min (G.dist u a) (G.dist u b)
    have hmax : max (G.dist u a) (G.dist u b) = s₀ + 1 := by omega
    have hs_find : ∀ {o : ℕ → Option V} (ho : ValidStepChoice G u v p o),
        s(a, b) ∈ (chainWalk p o ho 0 (Nat.zero_le _)).edges → ∃ s < p.length, s = s₀ ∧
          ((s(a, b) = s(p.getVert s, p.getVert (s + 1)) ∧ o s = none) ∨
          (∃ w, (s(a, b) = s(p.getVert s, w) ∨ s(a, b) = s(w, p.getVert (s + 1))) ∧
            o s = some w)) := by
      intro o ho hmem
      obtain ⟨s, _, hsl, hs⟩ :=
        mem_edges_chainWalk p hp o ho 0 (Nat.zero_le _) (fun _ h0 _ _ _ ↦ absurd rfl h0) hmem
      rcases hs with ⟨hos, heq⟩ | ⟨w, how, ⟨heq, _⟩ | ⟨heq, _⟩⟩
      · have hs_eq : s = s₀ := by
          rcases Sym2.eq_iff.mp heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
            have h1 := hd s (by omega) <;> have h2 := hd (s + 1) (by omega) <;>
            [ (rw [← ha1] at h1; rw [← hb1] at h2);
              (rw [← hb1] at h1; rw [← ha1] at h2) ] <;> omega
        exact ⟨s, hsl, hs_eq, Or.inl ⟨heq, hos⟩⟩
      · have hwb := dist_step_bounds p hp ho hsl how
        have hs_eq : s = s₀ := by
          rcases Sym2.eq_iff.mp heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
            have h1 := hd s (by omega) <;>
            [ (rw [← ha1] at h1; rw [← hb1] at hwb);
              (rw [← hb1] at h1; rw [← ha1] at hwb) ] <;> omega
        exact ⟨s, hsl, hs_eq, Or.inr ⟨w, Or.inl heq, how⟩⟩
      · have hwb := dist_step_bounds p hp ho hsl how
        have hs_eq : s = s₀ := by
          rcases Sym2.eq_iff.mp heq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
            have h2 := hd (s + 1) (by omega) <;>
            [ (rw [← hb1] at h2; rw [← ha1] at hwb);
              (rw [← ha1] at h2; rw [← hb1] at hwb) ] <;> omega
        exact ⟨s, hsl, hs_eq, Or.inr ⟨w, Or.inr heq, how⟩⟩
    by_cases hs₀_lt : s₀ < p.length
    · refine Or.inr (Or.inl ⟨⟨s₀, hs₀_lt⟩, fun o ho hmem ↦ ?_⟩)
      obtain ⟨s, _, rfl, hs⟩ := hs_find ho hmem; exact hs
    · refine Or.inl fun o ho hmem ↦ ?_
      obtain ⟨_, hsl, rfl, _⟩ := hs_find ho hmem; exact hs₀_lt hsl

end GeodesicSplicing

/-! ### Step 4: General Terminal-Set Equivalence for Unweighted `α = 2` -/

section TwoSpannerEquivalence

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma exists_edge_step_dist
    {x : Sym2 V → ℝ} {y₀ : Sym2 V → Finset (Sym2 V) → ℝ}
    (hpb : IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y₀)
    {a b : V} (hab : G.Adj a b) :
    ∃ μ : Option V → ℝ,
      (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o = 1) ∧
      (∀ z, μ (some z) ≠ 0 → G.Adj a z ∧ G.Adj z b) ∧
      (∀ c d, G.Adj c d → s(c, d) = s(a, b) →
        (μ none + ∑ z with s(c, d) = s(a, z) ∨ s(c, d) = s(z, b), μ (some z)) ≤ x s(c, d)) ∧
      (∀ c d, G.Adj c d → s(c, d) ≠ s(a, b) →
        (∑ z with s(c, d) = s(a, z) ∨ s(c, d) = s(z, b), μ (some z)) ≤ x s(c, d)) ∧
      (∀ z, G.Adj a z → G.Adj z b → μ (some z) ≤ x s(a, z) ∧ μ (some z) ≤ x s(z, b)) := by
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  obtain ⟨f, hab_feas, hfix⟩ := isABFractionalFeasible_of_isPBFractionalFeasible G hw₁ hpb
  have hk : s(a, b) ∈ adjTerminalPairs G :=
    (mem_adjTerminalPairs G _).mpr (mem_edgeFinset.mpr hab)
  have hflow_out : IsABCommodityFlow G w₁ hw₁.symm 2 x (s(a, b).out.1) (s(a, b).out.2)
      (f s(a, b)) :=
    (isABFractionalFeasible_iff_commodityFlows G).mp hab_feas |>.2 s(a, b) hk
  have hfix_out : IsABCommodityUnreachableFixed G w₁ 2 (s(a, b).out.1) (s(a, b).out.2)
      (f s(a, b)) := hfix s(a, b) hk
  have hg_ex : ∃ g : V → V → ℝ,
      IsABCommodityFlow G w₁ hw₁.symm 2 x a b g ∧
      IsABCommodityUnreachableFixed G w₁ 2 a b g := by
    have hswap : ∀ (p₁ p₂ : V) (g₀ : V → V → ℝ), s(p₁, p₂) = s(a, b) →
        IsABCommodityFlow G w₁ hw₁.symm 2 x p₁ p₂ g₀ →
        IsABCommodityUnreachableFixed G w₁ 2 p₁ p₂ g₀ →
        ∃ g : V → V → ℝ, IsABCommodityFlow G w₁ hw₁.symm 2 x a b g ∧
          IsABCommodityUnreachableFixed G w₁ 2 a b g := by
      intro p₁ p₂ g₀ hpq hf hx
      rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨g₀, hf, hx⟩
      · exact ⟨fun i j ↦ g₀ j i, hf.reverse, hx.reverse hw₁.symm⟩
    exact hswap _ _ (f s(a, b)) (Quot.out_eq s(a, b)) hflow_out hfix_out
  obtain ⟨g, hflow, hgfix⟩ := hg_ex
  have hdist_ab : G.weightedDist w₁ a b = 1 := by
    rw [weightedDist_const_one_eq_dist hab.reachable, G.dist_eq_one_iff_adj.mpr hab, Nat.cast_one]
  let N : Finset V := G.neighborFinset a ∩ G.neighborFinset b
  have hunfixed : ∀ u₁ u₂, G.Adj u₁ u₂ → g u₁ u₂ ≠ 0 →
      (u₁ = a ∧ u₂ = b) ∨ (u₁ = a ∧ u₂ ∈ N) ∨ (u₁ ∈ N ∧ u₂ = b) := by
    intro u₁ u₂ hu hne0
    have hcond : ¬ (¬ G.Reachable a u₁ ∨ ¬ G.Reachable u₂ b ∨
        G.weightedDist w₁ a u₁ + w₁ u₁ u₂ + G.weightedDist w₁ u₂ b >
          2 * G.weightedDist w₁ a b) := fun hc ↦ hne0 (hgfix u₁ u₂ hu hc)
    push Not at hcond
    rcases hcond with ⟨hr1, hr2, hle⟩
    rw [hdist_ab, weightedDist_const_one_eq_dist hr1, weightedDist_const_one_eq_dist hr2] at hle
    have hd_le : G.dist a u₁ + G.dist u₂ b ≤ 1 :=
      Nat.cast_le (α := ℝ).mp (by push_cast; dsimp [w₁] at hle; linarith)
    by_cases hd1 : G.dist a u₁ = 0
    · obtain rfl := (hr1.dist_eq_zero_iff.mp hd1).symm
      by_cases hd2 : G.dist u₂ b = 0
      · exact Or.inl ⟨rfl, hr2.dist_eq_zero_iff.mp hd2⟩
      · have hd2' : G.dist u₂ b = 1 := by omega
        exact Or.inr (Or.inl ⟨rfl, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ u₂).mpr hu,
          (mem_neighborFinset G b u₂).mpr (G.dist_eq_one_iff_adj.mp hd2').symm⟩⟩)
    · have hd1' : G.dist a u₁ = 1 := by omega
      obtain rfl := hr2.dist_eq_zero_iff.mp (by omega : G.dist u₂ b = 0)
      exact Or.inr (Or.inr ⟨Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G a u₁).mpr (G.dist_eq_one_iff_adj.mp hd1'),
          (mem_neighborFinset G u₂ u₁).mpr hu.symm⟩, rfl⟩)
  have hN_adj : ∀ z ∈ N, G.Adj a z ∧ G.Adj z b := fun z hz ↦
    ⟨(mem_neighborFinset G a z).mp (Finset.mem_inter.mp hz).1,
      ((mem_neighborFinset G b z).mp (Finset.mem_inter.mp hz).2).symm⟩
  have hkirch_z : ∀ z ∈ N, g z b = g a z := fun z hz ↦ by
    have ⟨haz, hzb⟩ := hN_adj z hz
    have hza : z ≠ a := G.ne_of_adj haz.symm; have hzb_ne : z ≠ b := G.ne_of_adj hzb
    have hk_eq := hflow.2.1 z; rw [ite_eq_right hza, ite_eq_right hzb_ne, sub_self] at hk_eq
    have hout : (∑ j ∈ G.neighborFinset z, g z j) = g z b :=
      Finset.sum_eq_single b (fun j hj hjb ↦ by
        by_contra hne0
        rcases hunfixed z j ((mem_neighborFinset G z j).mp hj) hne0 with
          ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ <;> [exact hza h1; exact hza h1; exact hjb rfl])
        (fun h ↦ absurd ((mem_neighborFinset G z b).mpr hzb) h)
    have hin : (∑ j ∈ G.neighborFinset z, g j z) = g a z :=
      Finset.sum_eq_single a (fun j hj hja ↦ by
        by_contra hne0
        rcases hunfixed j z ((mem_neighborFinset G z j).mp hj).symm hne0 with
          ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ <;> [exact hzb_ne h2; exact hja rfl; exact hzb_ne h2])
        (fun h ↦ absurd ((mem_neighborFinset G z a).mpr haz.symm) h)
    rw [Finset.sum_sub_distrib, hout, hin] at hk_eq; linarith
  have hkirch_a : g a b + ∑ z ∈ N, g a z = 1 := by
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hk_eq := hflow.2.1 a; rw [ite_eq_left rfl, ite_eq_right hab_ne, sub_zero] at hk_eq
    have hin0 : (∑ j ∈ G.neighborFinset a, g j a) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hne0
      rcases hunfixed j a ((mem_neighborFinset G a j).mp hj).symm hne0 with
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact hab_ne h
      · exact G.loopless.irrefl a ((mem_neighborFinset G a a).mp (Finset.mem_inter.mp h).1)
      · exact hab_ne h
    have hb_not_N : b ∉ N := fun h ↦
      G.loopless.irrefl b ((mem_neighborFinset G b b).mp (Finset.mem_inter.mp h).2)
    have hsub : insert b N ⊆ G.neighborFinset a :=
      Finset.insert_subset_iff.mpr ⟨(mem_neighborFinset G a b).mpr hab, Finset.inter_subset_left⟩
    have hout : (∑ j ∈ G.neighborFinset a, g a j) = g a b + ∑ z ∈ N, g a z := by
      rw [← Finset.sum_subset hsub, Finset.sum_insert hb_not_N]
      intro j hj hnot; by_contra hne0
      rcases hunfixed a j ((mem_neighborFinset G a j).mp hj) hne0 with
        ⟨_, rfl⟩ | ⟨_, hjN⟩ | ⟨haN, _⟩
      · exact hnot (Finset.mem_insert_self _ _)
      · exact hnot (Finset.mem_insert_of_mem hjN)
      · exact G.loopless.irrefl a ((mem_neighborFinset G a a).mp (Finset.mem_inter.mp haN).1)
    rw [Finset.sum_sub_distrib, hout, hin0, sub_zero] at hk_eq; exact hk_eq
  let μ : Option V → ℝ := fun o ↦ match o with
    | none => g a b
    | some z => if z ∈ N then g a z else 0
  have hμ_ge0 : ∀ z ∈ N, 0 ≤ g a z := fun z hz ↦ (hflow.1 a z (hN_adj z hz).1).1
  have hsum_single_N : ∀ (c d z₀ : V), z₀ ∈ N →
      (∀ z ∈ N, s(c, d) = s(a, z) ∨ s(c, d) = s(z, b) → z = z₀) →
      (∑ z with s(c, d) = s(a, z) ∨ s(c, d) = s(z, b), μ (some z)) ≤ g a z₀ := by
    intro c d z₀ hz₀ huniq
    let F := Finset.univ.filter (fun z ↦ s(c, d) = s(a, z) ∨ s(c, d) = s(z, b))
    have hsub0 : ∀ z ∈ F, z ≠ z₀ → μ (some z) = 0 := fun z hz hne ↦ by
      dsimp only [μ]
      by_cases hzN : z ∈ N
      · exact absurd (huniq z hzN (Finset.mem_filter.mp hz).2) hne
      · exact ite_eq_right hzN
    by_cases hmem₀ : z₀ ∈ F
    · rw [Finset.sum_eq_single z₀ hsub0 (fun h ↦ absurd hmem₀ h)]
      dsimp only [μ]; rw [ite_eq_left hz₀]
    · rw [Finset.sum_eq_zero fun z hz ↦ hsub0 z hz (fun h ↦ hmem₀ (h ▸ hz))]
      exact hμ_ge0 z₀ hz₀
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o; cases o with
    | none => exact (hflow.1 a b hab).1
    | some z => dsimp only [μ]; split_ifs with hz <;> [exact hμ_ge0 z hz; exact le_rfl]
  · rw [Fintype.sum_option]; dsimp only [μ]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun z : V ↦ z ∈ N) = N by ext; simp]
    exact hkirch_a
  · intro z hne; dsimp only [μ] at hne
    by_cases hz : z ∈ N
    · exact hN_adj z hz
    · rw [ite_eq_right hz] at hne; exact absurd rfl hne
  · intro c d _ hcd_eq; rw [hcd_eq]
    have hzero : (∑ z with s(a, b) = s(a, z) ∨ s(a, b) = s(z, b), μ (some z)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_; dsimp only [μ]
      by_cases hzN : z ∈ N
      · exfalso
        have hza : z ≠ a := G.ne_of_adj (hN_adj z hzN).1.symm
        have hzb : z ≠ b := G.ne_of_adj (hN_adj z hzN).2
        rcases (Finset.mem_filter.mp hz).2 with he1 | he2 <;>
          rcases Sym2.eq_iff.mp (by assumption) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          [ exact hzb h2.symm; exact hza h1.symm; exact hza h1.symm; exact hzb h2.symm ]
      · exact ite_eq_right hzN
    rw [hzero, add_zero]; dsimp only [μ]
    have := hflow.2.2.1 a b hab; have := (hflow.1 b a hab.symm).1; linarith
  · intro c d hcd _; have hab_ne : a ≠ b := G.ne_of_adj hab
    by_cases hex1 : ∃ z₀ ∈ N, s(c, d) = s(a, z₀)
    · obtain ⟨z₀, hz₀, heq₀⟩ := hex1
      have hsum := hsum_single_N c d z₀ hz₀ fun z hzN hdisj ↦ by
        have hz_a : z ≠ a := G.ne_of_adj (hN_adj z hzN).1.symm
        rcases hdisj with he1 | he2
        · rcases Sym2.eq_iff.mp (heq₀.symm.trans he1) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
            [exact h2.symm; exact absurd h1.symm hz_a]
        · rcases Sym2.eq_iff.mp (heq₀.symm.trans he2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            [exact absurd h1.symm hz_a; exact absurd h1 hab_ne]
      have haz₀ := (hN_adj z₀ hz₀).1
      have := hflow.2.2.1 a z₀ haz₀; have := (hflow.1 z₀ a haz₀.symm).1
      exact hsum.trans (heq₀ ▸ by linarith)
    · by_cases hex2 : ∃ z₀ ∈ N, s(c, d) = s(z₀, b)
      · obtain ⟨z₀, hz₀, heq₀⟩ := hex2
        have hsum := hsum_single_N c d z₀ hz₀ fun z hzN hdisj ↦ by
          have hz₀_a : z₀ ≠ a := G.ne_of_adj (hN_adj z₀ hz₀).1.symm
          have hz_b : z ≠ b := G.ne_of_adj (hN_adj z hzN).2
          rcases hdisj with he1 | he2
          · rcases Sym2.eq_iff.mp (heq₀.symm.trans he1) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
              [exact absurd h1 hz₀_a; exact absurd h2.symm hab_ne]
          · rcases Sym2.eq_iff.mp (heq₀.symm.trans he2) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
              [exact h1.symm; exact absurd h2.symm hz_b]
        have hzb₀ := (hN_adj z₀ hz₀).2
        have := hflow.2.2.1 z₀ b hzb₀; have := (hflow.1 b z₀ hzb₀.symm).1
        have := hkirch_z z₀ hz₀; exact hsum.trans (heq₀ ▸ by linarith)
      · push Not at hex1 hex2
        have hzero : (∑ z with s(c, d) = s(a, z) ∨ s(c, d) = s(z, b), μ (some z)) = 0 := by
          refine Finset.sum_eq_zero fun z hz ↦ ?_; dsimp only [μ]
          by_cases hzN : z ∈ N
          · rcases (Finset.mem_filter.mp hz).2 with he1 | he2 <;>
              [exact absurd he1 (hex1 z hzN); exact absurd he2 (hex2 z hzN)]
          · exact ite_eq_right hzN
        rw [hzero]; exact (hpb.1 s(c, d) (mem_edgeFinset.mpr hcd)).1
  · intro z haz hzb; dsimp only [μ]
    have hz : z ∈ N := Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G a z).mpr haz, (mem_neighborFinset G b z).mpr hzb.symm⟩
    rw [ite_eq_left hz]
    have := hflow.2.2.1 a z haz; have := hflow.2.2.1 z b hzb
    have := (hflow.1 z a haz.symm).1; have := (hflow.1 b z hzb.symm).1
    have := hkirch_z z hz; exact ⟨by linarith, by linarith⟩

private lemma exists_pbPairDist_of_adjTerminalPairs_two
    {x : Sym2 V → ℝ} {y₀ : Sym2 V → Finset (Sym2 V) → ℝ}
    (hpb : IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y₀)
    {u v : V} (hr : G.Reachable u v) :
    ∃ yk : Finset (Sym2 V) → ℝ,
      (∀ P ∈ pbPaths G (fun _ _ ↦ (1 : ℝ)) 2 u v, 0 ≤ yk P ∧ yk P ≤ 1) ∧
      (1 ≤ ∑ P ∈ pbPaths G (fun _ _ ↦ (1 : ℝ)) 2 u v, yk P) ∧
      (∀ e ∈ G.edgeFinset,
        (∑ P ∈ (pbPaths G (fun _ _ ↦ (1 : ℝ)) 2 u v).filter (fun P ↦ e ∈ P), yk P) ≤ x e) := by
  classical
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  by_cases huv : u = v
  · subst huv
    have hmem0 : (∅ : Finset (Sym2 V)) ∈ pbPaths G w₁ 2 u u := by
      rw [mem_pbPaths_iff]
      exact ⟨⟨Walk.nil, Walk.IsPath.nil⟩, by simp [w₁, weightedDist_self], by simp⟩
    refine ⟨fun P ↦ if P = ∅ then 1 else 0,
      fun P _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · calc (1 : ℝ) = ∑ P ∈ ({∅} : Finset (Finset (Sym2 V))),
            if P = ∅ then (1 : ℝ) else 0 := by simp
        _ ≤ ∑ P ∈ pbPaths G w₁ 2 u u, if P = ∅ then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hmem0)
              fun P _ _ ↦ by split_ifs <;> norm_num
    · intro e he
      have hzero : (∑ P ∈ (pbPaths G w₁ 2 u u).filter (fun P ↦ e ∈ P),
          if P = ∅ then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun P hP ↦
        ite_eq_right fun h ↦ by have := (Finset.mem_filter.mp hP).2; rw [h] at this; simp at this
      rw [hzero]; exact (hpb.1 e he).1
  · obtain ⟨p, hp_len⟩ := hr.exists_walk_length_eq_dist
    have hr_pos : 0 < p.length := by
      by_contra h0; exact huv (hr.dist_eq_zero_iff.mp (hp_len.symm.trans (by omega)))
    let hstep := fun (t : Fin p.length) ↦ exists_edge_step_dist G hpb (p.adj_getVert_succ t.2)
    let μ : Fin p.length → Option V → ℝ := fun t ↦ Classical.choose (hstep t)
    have hμ0 : ∀ t o, 0 ≤ μ t o := fun t ↦ (Classical.choose_spec (hstep t)).1
    have hμ1 : ∀ t, ∑ o, μ t o = 1 := fun t ↦ (Classical.choose_spec (hstep t)).2.1
    have hμ_adj : ∀ (t : Fin p.length) z, μ t (some z) ≠ 0 →
        G.Adj (p.getVert t) z ∧ G.Adj z (p.getVert (t.val + 1)) :=
      fun t ↦ (Classical.choose_spec (hstep t)).2.2.1
    have hμ_same : ∀ (t : Fin p.length) c d,
        G.Adj c d → s(c, d) = s(p.getVert t, p.getVert (t.val + 1)) →
        (μ t none + ∑ z with s(c, d) = s(p.getVert t, z) ∨
          s(c, d) = s(z, p.getVert (t.val + 1)), μ t (some z)) ≤ x s(c, d) :=
      fun t ↦ (Classical.choose_spec (hstep t)).2.2.2.1
    have hμ_diff : ∀ (t : Fin p.length) c d,
        G.Adj c d → s(c, d) ≠ s(p.getVert t, p.getVert (t.val + 1)) →
        (∑ z with s(c, d) = s(p.getVert t, z) ∨
          s(c, d) = s(z, p.getVert (t.val + 1)), μ t (some z)) ≤ x s(c, d) :=
      fun t ↦ (Classical.choose_spec (hstep t)).2.2.2.2.1
    have hμ_bnd : ∀ (t : Fin p.length) z,
        G.Adj (p.getVert t) z → G.Adj z (p.getVert (t.val + 1)) →
        μ t (some z) ≤ x s(p.getVert t, z) ∧ μ t (some z) ≤ x s(z, p.getVert (t.val + 1)) :=
      fun t ↦ (Classical.choose_spec (hstep t)).2.2.2.2.2
    let Γ : (Fin p.length → Option V) → ℝ := markovCoupling μ
    have hΓ0 : ∀ ω, 0 ≤ Γ ω := fun ω ↦ markovCoupling_nonneg hμ0 hμ1 ω
    have hΓ1 : ∑ ω, Γ ω = 1 := markovCoupling_sum_eq_one hμ0 hμ1 hr_pos
    let extO : (Fin p.length → Option V) → ℕ → Option V := fun ω i ↦
      if hi : i < p.length then ω ⟨i, hi⟩ else none
    have hext_eq : ∀ ω (t : Fin p.length), extO ω t = ω t := fun ω t ↦ by
      dsimp only [extO]; simp [t.2]
    let validω : (Fin p.length → Option V) → Prop := fun ω ↦ ValidStepChoice G u v p (extO ω)
    have hvalid_of_pos : ∀ ω, Γ ω ≠ 0 → validω ω := by
      intro ω hΓne i hi; dsimp only [extO]; simp only [hi, ↓reduceDIte]
      cases hω : ω ⟨i, hi⟩ with
      | none => trivial
      | some z =>
        refine hμ_adj ⟨i, hi⟩ z fun h0 ↦ hΓne ?_
        have hzs := (markovCoupling_marginal hμ0 hμ1 ⟨i, hi⟩ (some z)).trans h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ hΓ0 ω').mp hzs ω
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)
    let pathEdges : ∀ ω, validω ω → Finset (Sym2 V) := fun ω hω ↦
      (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).bypass.edges.toFinset
    have hpath_mem : ∀ ω (hω : validω ω), pathEdges ω hω ∈ pbPaths G w₁ 2 u v := by
      intro ω hω; rw [mem_pbPaths_iff]
      let q := (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).bypass
      refine ⟨⟨q.copy p.getVert_zero rfl, Walk.IsPath.mk' (by
          rw [Walk.support_copy]
          exact Walk.IsPath.support_nodup
            (Walk.bypass_isPath (chainWalk p (extO ω) hω 0 (Nat.zero_le _))))⟩, ?_, ?_⟩
      · have hwt : ∀ {a b : V} (r₀ : G.Walk a b), r₀.weight w₁ = (r₀.length : ℝ) := by
          intro a b r₀; induction r₀ with
          | nil => simp
          | cons _ _ ih => simp [w₁, ih, add_comm]
        rw [hwt, Walk.length_copy, weightedDist_const_one_eq_dist hr, ← hp_len]
        have hlen1 := Walk.length_bypass_le_length (chainWalk p (extO ω) hω 0 (Nat.zero_le _))
        have hlen2 : (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).length ≤ 2 * p.length := by
          simpa using chainWalk_length_le p (extO ω) hω 0 (Nat.zero_le _)
        exact_mod_cast hlen1.trans hlen2
      · simp [pathEdges, q]
    let yk : Finset (Sym2 V) → ℝ := fun P ↦
      ∑ ω : Fin p.length → Option V,
        if hω : validω ω then if pathEdges ω hω = P then Γ ω else 0 else 0
    have hyk_nonneg : ∀ P, 0 ≤ yk P := fun P ↦ Finset.sum_nonneg fun ω _ ↦ by
      split_ifs <;> [exact hΓ0 ω; exact le_rfl; exact le_rfl]
    have hsum_all : ∑ P ∈ pbPaths G w₁ 2 u v, yk P = 1 := by
      dsimp only [yk]; rw [Finset.sum_comm]
      have hinner : ∀ ω, (∑ P ∈ pbPaths G w₁ 2 u v,
            if hω : validω ω then if pathEdges ω hω = P then Γ ω else 0 else 0) = Γ ω := by
        intro ω; by_cases hω : validω ω
        · simp only [hω, ↓reduceDIte]
          rw [Finset.sum_eq_single (pathEdges ω hω)
            (fun _ _ hne ↦ ite_eq_right hne.symm) (fun h ↦ absurd (hpath_mem ω hω) h)]
          simp
        · have h0 : Γ ω = 0 := by_contra fun hne ↦ hω (hvalid_of_pos ω hne)
          simp only [hω, ↓reduceDIte, Finset.sum_const_zero, h0]
      rw [Finset.sum_congr rfl fun ω _ ↦ hinner ω]; exact hΓ1
    refine ⟨yk, fun P _ ↦ ⟨hyk_nonneg P, ?_⟩, hsum_all.ge, fun e he ↦ ?_⟩
    · by_cases hP : P ∈ pbPaths G w₁ 2 u v
      · exact (Finset.single_le_sum (fun Q _ ↦ hyk_nonneg Q) hP).trans_eq hsum_all
      · have hz : yk P = 0 := Finset.sum_eq_zero fun ω _ ↦ by
          split_ifs with hω heq <;> [exact absurd (heq ▸ hpath_mem ω hω) hP; rfl; rfl]
        rw [hz]; exact zero_le_one
    · induction e using Sym2.ind with
      | _ c d =>
        have hcd : G.Adj c d := mem_edgeFinset.mp he
        have hsplit_sum :
            (∑ P ∈ (pbPaths G w₁ 2 u v).filter (fun P ↦ s(c, d) ∈ P), yk P) ≤
              ∑ ω : Fin p.length → Option V,
                if hω : validω ω then
                  if s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges then Γ ω else 0
                else 0 := by
          dsimp only [yk]; rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          by_cases hω : validω ω
          · simp only [hω, ↓reduceDIte]
            by_cases hmem : s(c, d) ∈ pathEdges ω hω
            · rw [ite_eq_left (Walk.edges_bypass_subset_edges _ (List.mem_toFinset.mp hmem)),
                Finset.sum_eq_single (pathEdges ω hω) (fun _ _ hne ↦ ite_eq_right hne.symm)
                  (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hpath_mem ω hω, hmem⟩) h)]
              simp
            · rw [Finset.sum_eq_zero fun P hP ↦
                ite_eq_right fun heq ↦ hmem (by rw [heq]; exact (Finset.mem_filter.mp hP).2)]
              split_ifs <;> [exact hΓ0 ω; exact le_rfl]
          · simp only [hω, ↓reduceDIte, Finset.sum_const_zero, le_rfl]
        refine hsplit_sum.trans ?_
        by_cases hrc : G.Reachable u c ∧ G.Reachable u d
        · rcases chainWalk_edge_event p hp_len hcd hrc.1 hrc.2 with
            hnever | ⟨t, hsingle⟩ | ⟨t, ht, z, hcd_eq, hadj1, hadj2, hadj3, hadj4, hxor⟩
          · rw [Finset.sum_eq_zero fun ω _ ↦ by
              split_ifs with hω hmem <;> [exact absurd hmem (hnever (extO ω) hω); rfl; rfl]]
            exact (hpb.1 s(c, d) he).1
          · have hle_ind :
                (∑ ω : Fin p.length → Option V,
                  if hω : validω ω then
                    if s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges then Γ ω else 0
                  else 0) ≤
                (if s(c, d) = s(p.getVert t, p.getVert (t.val + 1)) then
                    ∑ ω with ω t = none, Γ ω else 0) +
                  ∑ z with s(c, d) = s(p.getVert t, z) ∨ s(c, d) = s(z, p.getVert (t.val + 1)),
                    ∑ ω with ω t = some z, Γ ω := by
              have hterm : ∀ ω : Fin p.length → Option V,
                  (if hω : validω ω then
                    if s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges then Γ ω else 0
                  else 0) ≤
                  (if s(c, d) = s(p.getVert t, p.getVert (t.val + 1)) ∧ ω t = none then
                    Γ ω else 0) +
                    ∑ z with s(c, d) = s(p.getVert t, z) ∨
                        s(c, d) = s(z, p.getVert (t.val + 1)),
                      if ω t = some z then Γ ω else 0 := fun ω ↦ by
                have hite0 : ∀ P : Prop, ∀ [Decidable P], 0 ≤ if P then Γ ω else 0 := fun _ _ ↦ by
                  split_ifs <;> [exact hΓ0 ω; exact le_rfl]
                by_cases hω : validω ω
                · simp only [hω, ↓reduceDIte]
                  by_cases hmem : s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges
                  · simp only [hmem, ↓reduceIte]
                    rcases hsingle (extO ω) hω hmem with ⟨heq, hnone⟩ | ⟨z, heq, hsome⟩
                    · rw [hext_eq] at hnone; rw [ite_eq_left ⟨heq, hnone⟩]
                      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hite0 _)
                    · rw [hext_eq] at hsome
                      let Fz := Finset.univ.filter (fun z' ↦
                        s(c, d) = s(p.getVert t, z') ∨ s(c, d) = s(z', p.getVert (t.val + 1)))
                      have hsingle_z :
                          Γ ω ≤ ∑ z' ∈ Fz, (if ω t = some z' then Γ ω else 0) := by
                        calc Γ ω = if ω t = some z then Γ ω else 0 := (ite_eq_left hsome).symm
                          _ ≤ _ := Finset.single_le_sum (f := fun z' ↦
                              if ω t = some z' then Γ ω else 0) (fun _ _ ↦ hite0 _)
                              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
                      exact hsingle_z.trans (le_add_of_nonneg_left (hite0 _))
                  · simp only [hmem, ↓reduceIte]
                    exact add_nonneg (hite0 _) (Finset.sum_nonneg fun _ _ ↦ hite0 _)
                · simp only [hω, ↓reduceDIte]
                  exact add_nonneg (hite0 _) (Finset.sum_nonneg fun _ _ ↦ hite0 _)
              refine (Finset.sum_le_sum fun ω _ ↦ hterm ω).trans_eq ?_
              rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
              · by_cases heq : s(c, d) = s(p.getVert t, p.getVert (t.val + 1))
                · simp only [heq, true_and, ↓reduceIte, Finset.sum_filter]
                · simp only [heq, false_and, ↓reduceIte, Finset.sum_const_zero]
              · exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_filter _ _).symm
            refine hle_ind.trans ?_
            dsimp only [Γ]; simp_rw [markovCoupling_marginal hμ0 hμ1 t]
            by_cases heq : s(c, d) = s(p.getVert t, p.getVert (t.val + 1))
            · rw [ite_eq_left heq]; exact hμ_same t c d hcd heq
            · rw [ite_eq_right heq, zero_add]; exact hμ_diff t c d hcd heq
          · have hle_xor :
                (∑ ω : Fin p.length → Option V,
                  if hω : validω ω then
                    if s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges then Γ ω else 0
                  else 0) ≤
                ∑ ω with (ω t = some z) ≠ (ω ⟨t.val + 1, ht⟩ = some z), Γ ω := by
              let t' : Fin p.length := ⟨t.val + 1, ht⟩
              rw [Finset.sum_filter]; refine Finset.sum_le_sum fun ω _ ↦ ?_
              by_cases hω : validω ω
              · simp only [hω, ↓reduceDIte]
                by_cases hmem : s(c, d) ∈ (chainWalk p (extO ω) hω 0 (Nat.zero_le _)).edges
                · simp only [hmem, ↓reduceIte]
                  have hext_t : extO ω t = ω t := hext_eq ω t
                  have hext_t' : extO ω (t.val + 1) = ω t' := hext_eq ω t'
                  have hne_xor : (ω t = some z) ≠ (ω t' = some z) := by
                    rcases hxor (extO ω) hω hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                      (rw [hext_t] at h1; rw [hext_t'] at h2; simp [h1, h2])
                  rw [ite_eq_left hne_xor]
                · simp only [hmem, ↓reduceIte]; split_ifs <;> [exact hΓ0 ω; exact le_rfl]
              · simp only [hω, ↓reduceDIte]; split_ifs <;> [exact hΓ0 ω; exact le_rfl]
            have hxor_le := markovCoupling_consec_xor_le hμ0 hμ1 t ht z
            let t' : Fin p.length := ⟨t.val + 1, ht⟩
            have h1' : μ t (some z) ≤ x s(c, d) := by
              rw [hcd_eq]; exact (hμ_bnd t z hadj1 hadj2).2
            have h2' : μ t' (some z) ≤ x s(c, d) := by
              rw [hcd_eq.trans Sym2.eq_swap]; exact (hμ_bnd t' z hadj3 hadj4).1
            exact hle_xor.trans (hxor_le.trans (max_le h1' h2'))
        · rw [Finset.sum_eq_zero fun ω _ ↦ by
            split_ifs with hω hmem
            · exfalso
              have hr_c : G.Reachable u c := by
                rcases (mem_edges_iff_dirEdgeInWalk _).mp hmem with hd1 | hd2
                · have h := reachable_of_dirEdgeInWalk _ hd1; rwa [p.getVert_zero] at h
                · have h := reachable_of_dirEdgeInWalk _ hd2; rw [p.getVert_zero] at h
                  exact h.trans hcd.symm.reachable
              exact hrc ⟨hr_c, hr_c.trans hcd.reachable⟩
            · rfl
            · rfl]
          exact (hpb.1 s(c, d) he).1

private lemma pb_const_one_bddBelow {K : Finset (Sym2 V)} :
    BddBelow {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 K x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, y, hfeas, rfl⟩
  rw [pbObjective_def]
  refine Finset.sum_nonneg fun e he ↦ mul_nonneg ?_ (hfeas.1 e he).1
  induction e using Sym2.ind with | _ a b => simp

/-- **Arbitrary reachable terminal-pair extension for `(PB)` at `α = 2`**: for an unweighted
graph (`w ≡ 1`), every fractional `(PB)` solution `(x, y₀)` on `adjTerminalPairs G` extends
(with the identical `x` variables) to a fractional `(PB)` solution `(x, y)` on any terminal set
`K` whose pairs are `G`-reachable. -/
theorem isPBFractionalFeasible_of_adjTerminalPairs_two
    {K : Finset (Sym2 V)} (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2)
    {x : Sym2 V → ℝ} {y₀ : Sym2 V → Finset (Sym2 V) → ℝ}
    (hpb : IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y₀) :
    ∃ y : Sym2 V → Finset (Sym2 V) → ℝ,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 K x y := by
  classical
  have hchoose : ∀ k : Sym2 V, ∃ yk : Finset (Sym2 V) → ℝ,
      (k ∈ K →
        (∀ P ∈ pbPairPaths G (fun _ _ ↦ (1 : ℝ)) 2 k, 0 ≤ yk P ∧ yk P ≤ 1) ∧
        (1 ≤ ∑ P ∈ pbPairPaths G (fun _ _ ↦ (1 : ℝ)) 2 k, yk P) ∧
        (∀ e ∈ G.edgeFinset,
          (∑ P ∈ (pbPairPaths G (fun _ _ ↦ (1 : ℝ)) 2 k).filter (fun P ↦ e ∈ P), yk P) ≤
            x e)) := by
    intro k; by_cases hk : k ∈ K
    · obtain ⟨yk, hyk⟩ := exists_pbPairDist_of_adjTerminalPairs_two G hpb (hreach k hk)
      exact ⟨yk, fun _ ↦ hyk⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hk⟩
  refine ⟨fun k ↦ Classical.choose (hchoose k), hpb.1,
    fun k hk ↦ (Classical.choose_spec (hchoose k) hk).1,
    fun k hk ↦ (Classical.choose_spec (hchoose k) hk).2.1,
    fun k hk ↦ (Classical.choose_spec (hchoose k) hk).2.2⟩

/-- **Unweighted `α = 2` LP feasibility equivalence on arbitrary reachable terminal sets
`K ⊇ E`**: every fractional `(AB)` solution `(x, f)` satisfying `IsABUnreachableFixed` on `K`
induces a fractional `(PB)` solution `(x, y)` on `K` with the identical `x` variables. -/
theorem isPBFractionalFeasible_of_isABFractionalFeasible_two_of_subset
    {K : Finset (Sym2 V)} (hEK : adjTerminalPairs G ⊆ K)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2)
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hab : IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2 K x f)
    (hfix : IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 K f) :
    ∃ y : Sym2 V → Finset (Sym2 V) → ℝ,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 K x y := by
  have habE : IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2
      (adjTerminalPairs G) x f :=
    ⟨hab.1, fun k hk ↦ hab.2.1 k (hEK hk), fun k hk ↦ hab.2.2.1 k (hEK hk),
      fun k hk ↦ hab.2.2.2.1 k (hEK hk), fun k hk ↦ hab.2.2.2.2.1 k (hEK hk),
      fun k hk ↦ hab.2.2.2.2.2 k (hEK hk)⟩
  obtain ⟨y₀, hy₀⟩ :=
    isPBFractionalFeasible_of_isABFractionalFeasible_two G habE (fun k hk ↦ hfix k (hEK hk))
  exact isPBFractionalFeasible_of_adjTerminalPairs_two G hreach hy₀

/-- **Unweighted `α = 2` LP-relaxation equivalence on arbitrary reachable terminal sets `K ⊇ E`**:
the LP relaxation optimal objective of `(AB)` with `IsABUnreachableFixed` equals both that of
`(PB)` and that of `(AB)` with both `IsABUnreachableFixed` and `IsABMandatoryFixed`. -/
theorem ab_fixed_opt_eq_pb_opt_two_of_subset
    {K : Finset (Sym2 V)} (hEK : adjTerminalPairs G ⊆ K)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) :
    sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2 K x f ∧
      IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 K f ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 K x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} ∧
    sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2 K x f ∧
      IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 K f ∧
      IsABMandatoryFixed G (fun _ _ ↦ (1 : ℝ)) 2 K x f ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 K x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  obtain ⟨_, x₀, y₀, _, hrmp₀, _⟩ := kSP1Init_feasible G hw₁ (by norm_num : (1 : ℝ) ≤ 2) hreach
  have hpb_ne : ∃ x y, IsPBFractionalFeasible G w₁ 2 K x y :=
    ⟨x₀, fun k P ↦ if P ∈ _ then y₀ k P else 0, isPBFractionalFeasible_extendRMPY G hrmp₀.1⟩
  have hle₁ := abObjective_inf_le_pbObjective_inf G hw₁ hpb_ne
  have hle₂ := ab_both_fixed_opt_le_pb_opt G hw₁ hpb_ne
  obtain ⟨x_init, y_init, hpb_init⟩ := hpb_ne
  obtain ⟨f_init, hab_init, hfix_init, hmand_init⟩ :=
    isABFractionalFeasible_with_fixing_of_isPBFractionalFeasible G hw₁ hpb_init
  have hpb_bdd := pb_const_one_bddBelow G (K := K)
  have hge₁ :
      sInf {c : ℝ | ∃ x y,
          IsPBFractionalFeasible G w₁ 2 K x y ∧ pbObjective G w₁ hw₁.symm x = c} ≤
      sInf {c : ℝ | ∃ x f,
        IsABFractionalFeasible G w₁ hw₁.symm 2 K x f ∧
        IsABUnreachableFixed G w₁ 2 K f ∧ pbObjective G w₁ hw₁.symm x = c} := by
    refine le_csInf ⟨_, x_init, f_init, hab_init, hfix_init, rfl⟩ ?_
    rintro _ ⟨x, f, hab, hfix, rfl⟩
    obtain ⟨y, hy⟩ := isPBFractionalFeasible_of_isABFractionalFeasible_two_of_subset G hEK hreach
      hab hfix
    exact csInf_le hpb_bdd ⟨x, y, hy, rfl⟩
  have hge₂ :
      sInf {c : ℝ | ∃ x y,
          IsPBFractionalFeasible G w₁ 2 K x y ∧ pbObjective G w₁ hw₁.symm x = c} ≤
      sInf {c : ℝ | ∃ x f,
        IsABFractionalFeasible G w₁ hw₁.symm 2 K x f ∧
        IsABUnreachableFixed G w₁ 2 K f ∧
        IsABMandatoryFixed G w₁ 2 K x f ∧ pbObjective G w₁ hw₁.symm x = c} := by
    refine le_csInf ⟨_, x_init, f_init, hab_init, hfix_init, hmand_init, rfl⟩ ?_
    rintro _ ⟨x, f, hab, hfix, _, rfl⟩
    obtain ⟨y, hy⟩ := isPBFractionalFeasible_of_isABFractionalFeasible_two_of_subset G hEK hreach
      hab hfix
    exact csInf_le hpb_bdd ⟨x, y, hy, rfl⟩
  exact ⟨le_antisymm hle₁ hge₁, le_antisymm hle₂ hge₂⟩

/-- **Unweighted `α = 2` LP-relaxation equivalence for `K = allTerminalPairs V` vs
`K = adjTerminalPairs G`**: on any preconnected finite graph, `(AB_fixed)` and `(PB)` share the
exact same LP relaxation optimal value across both `allTerminalPairs V` and `adjTerminalPairs G`.
-/
theorem ab_fixed_opt_eq_pb_opt_two_allTerminalPairs (hG : G.Preconnected) :
    sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2
        (allTerminalPairs V) x f ∧
      IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 (allTerminalPairs V) f ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (allTerminalPairs V) x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} ∧
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (allTerminalPairs V) x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} ∧
    sInf {c : ℝ | ∃ x f,
      IsABFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) 2
        (adjTerminalPairs G) x f ∧
      IsABUnreachableFixed G (fun _ _ ↦ (1 : ℝ)) 2 (adjTerminalPairs G) f ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} =
    sInf {c : ℝ | ∃ x y,
      IsPBFractionalFeasible G (fun _ _ ↦ (1 : ℝ)) 2 (allTerminalPairs V) x y ∧
      pbObjective G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) x = c} := by
  let w₁ : V → V → ℝ := fun _ _ ↦ 1
  have hw₁ : G.IsPosEdgeWeight w₁ := isPosEdgeWeight_const G zero_lt_one
  have hEK : adjTerminalPairs G ⊆ allTerminalPairs V := adjTerminalPairs_subset_allTerminalPairs G
  have hreachK : ∀ k ∈ allTerminalPairs V, G.Reachable k.out.1 k.out.2 :=
    fun k _ ↦ hG k.out.1 k.out.2
  have hmain := (ab_fixed_opt_eq_pb_opt_two_of_subset G hEK hreachK).1
  have hE := ab_fixed_opt_eq_pb_opt_two G
  obtain ⟨_, x₀, y₀, _, hrmp₀, _⟩ := kSP1Init_feasible G hw₁ (by norm_num : (1 : ℝ) ≤ 2) hreachK
  have hpbK_ne : ∃ x y, IsPBFractionalFeasible G w₁ 2 (allTerminalPairs V) x y :=
    ⟨x₀, fun k P ↦ if P ∈ _ then y₀ k P else 0, isPBFractionalFeasible_extendRMPY G hrmp₀.1⟩
  obtain ⟨_, x₁, y₁, _, hrmp₁, _⟩ := kSP1Init_feasible G hw₁ (by norm_num : (1 : ℝ) ≤ 2)
    (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk)
  have hpbE_ne : ∃ x y, IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y :=
    ⟨x₁, fun k P ↦ if P ∈ _ then y₁ k P else 0, isPBFractionalFeasible_extendRMPY G hrmp₁.1⟩
  have hpbK_le_pbE :
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w₁ 2 (allTerminalPairs V) x y ∧
          pbObjective G w₁ hw₁.symm x = c} ≤
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y ∧
          pbObjective G w₁ hw₁.symm x = c} := by
    obtain ⟨x_init, y_init, hpb_init⟩ := hpbE_ne
    refine le_csInf ⟨_, x_init, y_init, hpb_init, rfl⟩ ?_
    rintro _ ⟨x, y, hy, rfl⟩
    obtain ⟨yK, hyK⟩ := isPBFractionalFeasible_of_adjTerminalPairs_two G hreachK hy
    exact csInf_le (pb_const_one_bddBelow G) ⟨x, yK, hyK, rfl⟩
  have hpbE_le_pbK :
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w₁ 2 (adjTerminalPairs G) x y ∧
          pbObjective G w₁ hw₁.symm x = c} ≤
      sInf {c : ℝ | ∃ x y, IsPBFractionalFeasible G w₁ 2 (allTerminalPairs V) x y ∧
          pbObjective G w₁ hw₁.symm x = c} := by
    obtain ⟨x_init, y_init, hpb_init⟩ := hpbK_ne
    refine le_csInf ⟨_, x_init, y_init, hpb_init, rfl⟩ ?_
    rintro _ ⟨x, y, hy, rfl⟩
    exact csInf_le (pb_const_one_bddBelow G) ⟨x, y,
      ⟨hy.1, fun k hk ↦ hy.2.1 k (hEK hk), fun k hk ↦ hy.2.2.1 k (hEK hk),
        fun k hk ↦ hy.2.2.2 k (hEK hk)⟩, rfl⟩
  have hpb_eq := le_antisymm hpbK_le_pbE hpbE_le_pbK
  exact ⟨hmain, hpb_eq, hE.trans hpb_eq.symm⟩

end TwoSpannerEquivalence

end Papers.arxiv_2406_19164
