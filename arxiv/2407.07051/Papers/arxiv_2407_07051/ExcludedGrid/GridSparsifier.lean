module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridLinkage

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Excluded Grid Theorem Helper: `GridSparsifier`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

open Finset

/-! ### Edge cuts and Rademacher random-projection bounds -/

section EdgeCut

variable {V : Type*}

/-- The finset of edges of `G` with one endpoint in `X` and the other outside `X`. -/
@[expose] def edgeCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ (decide (u ∈ X) != decide (v ∈ X)),
      fun u v ↦ by dsimp only; cases decide (u ∈ X) <;> cases decide (v ∈ X) <;> rfl⟩ e = true

@[simp]
theorem mem_edgeCut [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {u v : V} :
    s(u, v) ∈ edgeCut G X ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) := by
  simp only [edgeCut, Finset.mem_filter, mem_edgeFinset, Sym2.lift_mk]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

theorem edgeCut_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    edgeCut G Xᶜ = edgeCut G X := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeCut, Finset.mem_compl]
  tauto

/-- Every walk from `X` to `Xᶜ` uses at least one edge of `edgeCut G X`. -/
theorem exists_mem_edges_mem_edgeCut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {u v : V} (hu : u ∈ X) (hv : v ∉ X) (p : G.Walk u v) :
    ∃ e ∈ p.edges, e ∈ edgeCut G X := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ X
    · obtain ⟨e, he, hcut⟩ := ih hb hv
      exact ⟨e, List.mem_cons_of_mem _ he, hcut⟩
    · exact ⟨s(a, b), List.mem_cons_self, mem_edgeCut.mpr ⟨hab, Or.inl ⟨hu, hb⟩⟩⟩

end EdgeCut

section Rademacher

/-- The Rademacher sign `±1` associated to a Boolean assignment `r : α → Bool`. -/
private def rSign {α : Type*} (r : α → Bool) (v : α) : ℝ :=
  if r v then 1 else -1

private lemma rSign_mul_self {α : Type*} (r : α → Bool) (v : α) :
    rSign r v * rSign r v = 1 := by
  unfold rSign; cases r v <;> norm_num

/-- Flipping coordinate `v` of `r` negates `rSign r v` and leaves all other coordinates fixed. -/
private lemma sum_rSign_prod_eq_zero_of_odd {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) {v : α} (hodd : Odd (l.count v)) :
    ∑ r : α → Bool, (l.map (rSign r)).prod = 0 := by
  let flip : (α → Bool) → (α → Bool) := fun r w ↦ if w = v then !(r v) else r w
  have hinv : Function.Involutive flip := by
    intro r; ext w; simp only [flip]; split_ifs with h <;> simp [h]
  have hneg : ∀ r : α → Bool, (l.map (rSign (flip r))).prod = -(l.map (rSign r)).prod := by
    intro r
    have hpow : ∀ m : List α,
        (m.map (rSign (flip r))).prod = (-1 : ℝ) ^ (m.count v) * (m.map (rSign r)).prod := by
      intro m
      induction m with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.prod_cons, List.count_cons, ih]
        by_cases hav : a = v
        · subst hav
          simp only [beq_self_eq_true, ↓reduceIte, rSign, flip]
          cases r a <;> simp <;> ring
        · have hne : (a == v) = false := beq_false_of_ne hav
          simp only [hne, Bool.false_eq_true, ↓reduceIte, rSign, flip, hav]
          ring
    rw [hpow l, hodd.neg_one_pow]
    ring
  have hsum : ∑ r : α → Bool, (l.map (rSign (flip r))).prod =
      ∑ r : α → Bool, (l.map (rSign r)).prod :=
    Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl
  have hsum2 : ∑ r : α → Bool, (l.map (rSign (flip r))).prod =
      -(∑ r : α → Bool, (l.map (rSign r)).prod) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ hneg r
  linarith

/-- Moment-generating function bound for Rademacher linear forms via `Real.cosh_le_exp_half_sq`. -/
private lemma sum_exp_rSign_le {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℝ) (t : ℝ) :
    ∑ r : α → Bool, Real.exp (t * ∑ v : α, z v * rSign r v) ≤
      (2 : ℝ) ^ Fintype.card α * Real.exp (t ^ 2 * (∑ v : α, (z v) ^ 2) / 2) := by
  have hprod : ∑ r : α → Bool, Real.exp (t * ∑ v : α, z v * rSign r v) =
      ∏ v : α, (Real.exp (t * z v) + Real.exp (-(t * z v))) := by
    have h1 : ∀ r : α → Bool, Real.exp (t * ∑ v : α, z v * rSign r v) =
        ∏ v : α, Real.exp (t * z v * if r v then 1 else -1) := by
      intro r
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ ↦ by unfold rSign; ring_nf
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (v : α) (b : Bool) ↦ Real.exp (t * z v * if b then 1 else -1))]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp
  rw [hprod]
  have hbound : ∏ v : α, (Real.exp (t * z v) + Real.exp (-(t * z v))) ≤
      ∏ v : α, (2 * Real.exp ((t * z v) ^ 2 / 2)) := by
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    have hc := Real.cosh_le_exp_half_sq (t * z v)
    rw [Real.cosh_eq] at hc
    linarith
  refine hbound.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 1
  simp_rw [div_eq_mul_inv, mul_pow]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Exact second moment of a Rademacher linear form. -/
private lemma sum_sq_rSign_eq {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℝ) :
    ∑ r : α → Bool, (∑ v : α, z v * rSign r v) ^ 2 =
      (2 : ℝ) ^ Fintype.card α * ∑ v : α, (z v) ^ 2 := by
  have hexp : ∀ r : α → Bool, (∑ v : α, z v * rSign r v) ^ 2 =
      ∑ v : α, ∑ w : α, z v * z w * (rSign r v * rSign r w) := by
    intro r
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ v : α, ∑ r : α → Bool, ∑ w : α, z v * z w * (rSign r v * rSign r w) =
      (2 : ℝ) ^ Fintype.card α * (z v) ^ 2 := by
    intro v
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single v]
    · simp_rw [rSign_mul_self, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · intro w _ hwv
      rw [← Finset.mul_sum]
      have hzero : ∑ r : α → Bool, rSign r v * rSign r w = 0 := by
        have hodd : Odd (([v, w] : List α).count v) := by
          simp [hwv.symm]
        simpa [List.map_cons, List.prod_cons] using sum_rSign_prod_eq_zero_of_odd [v, w] hodd
      rw [hzero, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  simp_rw [hinner, ← Finset.mul_sum]

/-- Fourth-moment bound `E[⟨z, r⟩^4] ≤ 3 ‖z‖_2^4` for a Rademacher linear form. -/
private lemma sum_pow_four_rSign_le {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℝ) :
    ∑ r : α → Bool, (∑ v : α, z v * rSign r v) ^ 4 ≤
      3 * (2 : ℝ) ^ Fintype.card α * (∑ v : α, (z v) ^ 2) ^ 2 := by
  let S (r : α → Bool) : ℝ := ∑ v : α, z v * rSign r v
  have h4 : ∀ r, (S r) ^ 4 =
      ∑ p : (α × α) × (α × α),
        (z p.1.1 * z p.1.2 * z p.2.1 * z p.2.2) *
          (rSign r p.1.1 * rSign r p.1.2 * rSign r p.2.1 * rSign r p.2.2) := by
    intro r
    have hsq : (S r) ^ 2 = ∑ q : α × α, (z q.1 * z q.2) * (rSign r q.1 * rSign r q.2) := by
      rw [Fintype.sum_prod_type]
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h4' : (S r) ^ 4 = ((S r) ^ 2) ^ 2 := by ring
    rw [h4', hsq, sq, Finset.sum_mul]
    symm
    rw [Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun (q₁ : α × α) _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (q₂ : α × α) _ ↦ by ring
  change ∑ r : α → Bool, (S r) ^ 4 ≤ _
  simp_rw [h4]
  rw [Finset.sum_comm]
  have hterm : ∀ p : (α × α) × (α × α),
      ∑ r : α → Bool, (z p.1.1 * z p.1.2 * z p.2.1 * z p.2.2) *
          (rSign r p.1.1 * rSign r p.1.2 * rSign r p.2.1 * rSign r p.2.2) ≤
        (2 : ℝ) ^ Fintype.card α *
          ((if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then (z p.1.1) ^ 2 * (z p.2.1) ^ 2 else 0) +
           (if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then (z p.1.1) ^ 2 * (z p.1.2) ^ 2 else 0) +
           (if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then (z p.1.1) ^ 2 * (z p.1.2) ^ 2 else 0)) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [← Finset.mul_sum]
    have hcard : (∑ _r : α → Bool, (1 : ℝ)) = (2 : ℝ) ^ Fintype.card α := by
      simp [Fintype.card_bool]
    have hpair (heq : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
        (z a * z b * z c * z d) * (∑ r : α → Bool, rSign r a * rSign r b * rSign r c * rSign r d) ≤
          (2 : ℝ) ^ Fintype.card α *
            ((if a = b ∧ c = d then (z a) ^ 2 * (z c) ^ 2 else 0) +
             (if a = c ∧ b = d then (z a) ^ 2 * (z b) ^ 2 else 0) +
             (if a = d ∧ b = c then (z a) ^ 2 * (z b) ^ 2 else 0)) := by
      have hprod1 : ∀ r : α → Bool, rSign r a * rSign r b * rSign r c * rSign r d = 1 := by
        intro r
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc rSign r a * rSign r a * rSign r c * rSign r c
              = (rSign r a * rSign r a) * (rSign r c * rSign r c) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
        · calc rSign r a * rSign r b * rSign r a * rSign r b
              = (rSign r a * rSign r a) * (rSign r b * rSign r b) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
        · calc rSign r a * rSign r b * rSign r b * rSign r a
              = (rSign r a * rSign r a) * (rSign r b * rSign r b) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
      simp_rw [hprod1, hcard]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by positivity
      have h1 : 0 ≤ if a = b ∧ c = d then (z a) ^ 2 * (z c) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h2 : 0 ≤ if a = c ∧ b = d then (z a) ^ 2 * (z b) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h3 : 0 ≤ if a = d ∧ b = c then (z a) ^ 2 * (z b) ^ 2 else 0 := by
        split_ifs <;> positivity
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : z a * z a * z c * z c = (z a) ^ 2 * (z c) ^ 2 := by ring
        rw [this, mul_comm]
        have hif : (if a = a ∧ c = c then (z a) ^ 2 * (z c) ^ 2 else 0) =
            (z a) ^ 2 * (z c) ^ 2 := by simp
        nlinarith
      · have : z a * z b * z a * z b = (z a) ^ 2 * (z b) ^ 2 := by ring
        rw [this, mul_comm]
        have hif : (if a = a ∧ b = b then (z a) ^ 2 * (z b) ^ 2 else 0) =
            (z a) ^ 2 * (z b) ^ 2 := by simp
        nlinarith
      · have : z a * z b * z b * z a = (z a) ^ 2 * (z b) ^ 2 := by ring
        rw [this, mul_comm]
        have hif : (if a = a ∧ b = b then (z a) ^ 2 * (z b) ^ 2 else 0) =
            (z a) ^ 2 * (z b) ^ 2 := by simp
        nlinarith
    by_cases h : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · exact hpair h
    · have hodd_ex : ∃ v : α, Odd (([a, b, c, d] : List α).count v) := by
        push Not at h
        have hcnt (x : α) : ([a, b, c, d] : List α).count x =
            (if a = x then 1 else 0) + (if b = x then 1 else 0) +
            (if c = x then 1 else 0) + (if d = x then 1 else 0) := by
          simp only [List.count_cons, List.count_nil, beq_iff_eq]
          omega
        by_cases hab : a = b
        · subst hab
          have hcd : c ≠ d := h.1 rfl
          by_cases hac : a = c
          · subst hac
            exact ⟨d, ⟨0, by rw [hcnt]; simp [hcd]⟩⟩
          · exact ⟨c, ⟨0, by rw [hcnt]; simp [hac, hcd.symm]⟩⟩
        · by_cases hac : a = c
          · subst hac
            have hbd : b ≠ d := h.2.1 rfl
            by_cases had : a = d
            · subst had
              exact ⟨b, ⟨0, by rw [hcnt]; simp [hab]⟩⟩
            · exact ⟨b, ⟨0, by rw [hcnt]; simp [hab, hbd.symm]⟩⟩
          · by_cases had : a = d
            · subst had
              have hbc : b ≠ c := h.2.2 rfl
              exact ⟨b, ⟨0, by rw [hcnt]; simp [hab, hbc.symm]⟩⟩
            · exact ⟨a, ⟨0, by rw [hcnt]; simp [Ne.symm hab, Ne.symm hac, Ne.symm had]⟩⟩
      obtain ⟨v, hv⟩ := hodd_ex
      have hzero : ∑ r : α → Bool, rSign r a * rSign r b * rSign r c * rSign r d = 0 := by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using
          sum_rSign_prod_eq_zero_of_odd [a, b, c, d] hv
      rw [hzero, mul_zero]
      have h1 : 0 ≤ if a = b ∧ c = d then (z a) ^ 2 * (z c) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h2 : 0 ≤ if a = c ∧ b = d then (z a) ^ 2 * (z b) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h3 : 0 ≤ if a = d ∧ b = c then (z a) ^ 2 * (z b) ^ 2 else 0 := by
        split_ifs <;> positivity
      positivity
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ p : (α × α) × (α × α),
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then (z p.1.1) ^ 2 * (z p.2.1) ^ 2 else 0) =
      (∑ v : α, (z v) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single c]
      · simp [mul_comm]
      · intro d _ hdc; simp [hdc.symm]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs2 : (∑ p : (α × α) × (α × α),
      if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then (z p.1.1) ^ 2 * (z p.1.2) ^ 2 else 0) =
      (∑ v : α, (z v) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro d _ hdb; simp [hdb.symm]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs3 : (∑ p : (α × α) × (α × α),
      if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then (z p.1.1) ^ 2 * (z p.1.2) ^ 2 else 0) =
      (∑ v : α, (z v) ^ 2) ^ 2 := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro d _ hda; simp [hda.symm]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · intro c _ hcb; simp [hcb.symm]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  rw [hs1, hs2, hs3]
  ring

/-- Existence of a Rademacher sign vector `r : α → Bool` preserving at least half the squared
Frobenius norm of `x : α → α → ℝ` while stretching no pairwise difference by more than `s`. -/
private lemma exists_rademacher_good_projection {α : Type*} [Fintype α]
    (x : α → α → ℝ) (s : ℝ) (hs : 0 < s)
    (hΦ : 0 < ∑ u : α, ∑ v : α, (x u v) ^ 2)
    (hsmall : 2 * (Fintype.card α : ℝ) ^ 2 * Real.exp (-(s ^ 2 / 2)) < 1 / 12) :
    ∃ r : α → Bool,
      (∑ u : α, ∑ v : α, (x u v) ^ 2) / 2 ≤ ∑ u : α, (∑ v : α, x u v * rSign r v) ^ 2 ∧
      ∀ u w : α, (∑ v : α, (x u v - x w v) * rSign r v) ^ 2 ≤
        s ^ 2 * ∑ v : α, (x u v - x w v) ^ 2 := by
  classical
  let N : ℝ := (2 : ℝ) ^ Fintype.card α
  have hNpos : 0 < N := by positivity
  let Φ : ℝ := ∑ u : α, ∑ v : α, (x u v) ^ 2
  let Y (r : α → Bool) (u : α) : ℝ := ∑ v : α, x u v * rSign r v
  let Z (r : α → Bool) : ℝ := ∑ u : α, (Y r u) ^ 2
  have hcardR : (Fintype.card (α → Bool) : ℝ) = N := by
    simp [N, Fintype.card_bool]
  have hEZ : ∑ r : α → Bool, Z r = N * Φ := by
    simp only [Z, Y, Φ]
    rw [Finset.sum_comm]
    simp_rw [sum_sq_rSign_eq]
    rw [← Finset.mul_sum]
  have hEZ2 : ∑ r : α → Bool, (Z r) ^ 2 ≤ 3 * N * Φ ^ 2 := by
    have hpair (u w : α) : ∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2 ≤
        3 * N * (∑ v : α, (x u v) ^ 2) * (∑ v : α, (x w v) ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α → Bool))
        (fun r ↦ (Y r u) ^ 2) (fun r ↦ (Y r w) ^ 2)
      have h4u : ∑ r : α → Bool, ((Y r u) ^ 2) ^ 2 ≤ 3 * N * (∑ v : α, (x u v) ^ 2) ^ 2 := by
        simpa only [Y, N, ← pow_mul] using sum_pow_four_rSign_le (x u)
      have h4w : ∑ r : α → Bool, ((Y r w) ^ 2) ^ 2 ≤ 3 * N * (∑ v : α, (x w v) ^ 2) ^ 2 := by
        simpa only [Y, N, ← pow_mul] using sum_pow_four_rSign_le (x w)
      have hmul : (∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2) ^ 2 ≤
          (3 * N * (∑ v : α, (x u v) ^ 2) * (∑ v : α, (x w v) ^ 2)) ^ 2 := by
        calc (∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2) ^ 2
            ≤ (∑ r : α → Bool, ((Y r u) ^ 2) ^ 2) * (∑ r : α → Bool, ((Y r w) ^ 2) ^ 2) := hcs
          _ ≤ (3 * N * (∑ v : α, (x u v) ^ 2) ^ 2) * (3 * N * (∑ v : α, (x w v) ^ 2) ^ 2) :=
              mul_le_mul h4u h4w (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = (3 * N * (∑ v : α, (x u v) ^ 2) * (∑ v : α, (x w v) ^ 2)) ^ 2 := by ring
      have hL : 0 ≤ ∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hR : 0 ≤ 3 * N * (∑ v : α, (x u v) ^ 2) * (∑ v : α, (x w v) ^ 2) := by
        have : 0 ≤ ∑ v : α, (x u v) ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
        have : 0 ≤ ∑ v : α, (x w v) ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
        positivity
      nlinarith
    have hexp : ∑ r : α → Bool, (Z r) ^ 2 =
        ∑ u : α, ∑ w : α, ∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2 := by
      have h1 (r : α → Bool) : (Z r) ^ 2 = ∑ u : α, ∑ w : α, (Y r u) ^ 2 * (Y r w) ^ 2 := by
        simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [hexp]
    calc ∑ u : α, ∑ w : α, ∑ r : α → Bool, (Y r u) ^ 2 * (Y r w) ^ 2
        ≤ ∑ u : α, ∑ w : α, (3 * N * (∑ v : α, (x u v) ^ 2) * (∑ v : α, (x w v) ^ 2)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ hpair u w
      _ = ∑ u : α, (3 * N * (∑ v : α, (x u v) ^ 2)) * Φ := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = 3 * N * Φ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          change 3 * N * Φ * Φ = 3 * N * Φ ^ 2
          ring
  let G : Finset (α → Bool) := Finset.univ.filter fun r ↦ Φ / 2 ≤ Z r
  have hGcard : N / 12 ≤ (#G : ℝ) := by
    have hsplit : ∑ r : α → Bool, Z r = (∑ r ∈ G, Z r) + ∑ r ∈ Gᶜ, Z r := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hcompl : ∑ r ∈ Gᶜ, Z r ≤ N * (Φ / 2) := by
      calc ∑ r ∈ Gᶜ, Z r ≤ ∑ _r ∈ Gᶜ, (Φ / 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            simp only [G, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hr
            exact hr.le
        _ = (#Gᶜ : ℝ) * (Φ / 2) := by simp
        _ ≤ N * (Φ / 2) := by
            gcongr
            rw [← hcardR]
            exact_mod_cast Finset.card_le_univ Gᶜ
    have hsumG : N * (Φ / 2) ≤ ∑ r ∈ G, Z r := by linarith
    have hcsG := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ)) Z
    have hsumZ2G : ∑ r ∈ G, (Z r) ^ 2 ≤ 3 * N * Φ ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg (Z r)).trans hEZ2
    have hsqG : (N * (Φ / 2)) ^ 2 ≤ (#G : ℝ) * (3 * N * Φ ^ 2) := by
      have h1 : (N * (Φ / 2)) ^ 2 ≤ (∑ r ∈ G, (1 : ℝ) * Z r) ^ 2 := by
        have hpos : 0 ≤ N * (Φ / 2) := by positivity
        simp only [one_mul]
        nlinarith
      have h2 : (∑ r ∈ G, (1 : ℝ) ^ 2) = (#G : ℝ) := by simp
      calc (N * (Φ / 2)) ^ 2 ≤ (∑ r ∈ G, (1 : ℝ) * Z r) ^ 2 := h1
        _ ≤ (#G : ℝ) * ∑ r ∈ G, (Z r) ^ 2 := by simpa [h2] using hcsG
        _ ≤ (#G : ℝ) * (3 * N * Φ ^ 2) := by gcongr
    have hΦ2 : 0 < Φ ^ 2 := by positivity
    nlinarith [mul_pos hNpos hΦ2]
  let B (u w : α) : Finset (α → Bool) :=
    Finset.univ.filter fun r ↦
      s ^ 2 * (∑ v : α, (x u v - x w v) ^ 2) < (∑ v : α, (x u v - x w v) * rSign r v) ^ 2
  have hBcard (u w : α) : (#(B u w) : ℝ) ≤ 2 * N * Real.exp (-(s ^ 2 / 2)) := by
    let z (v : α) : ℝ := x u v - x w v
    let S₂ : ℝ := ∑ v : α, (z v) ^ 2
    by_cases hS₂ : S₂ = 0
    · have hz0 : ∀ v : α, z v = 0 := by
        intro v
        have hle : (z v) ^ 2 ≤ S₂ :=
          Finset.single_le_sum (fun a _ ↦ sq_nonneg (z a)) (Finset.mem_univ v)
        have : (z v) ^ 2 = 0 := le_antisymm (hS₂ ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hBe : B u w = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have h0 : ∑ v : α, (x u v - x w v) * rSign r v = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by rw [show x u v - x w v = z v from rfl, hz0 v, zero_mul]
        rw [h0] at hr
        have hnn : 0 ≤ s ^ 2 * ∑ v : α, (x u v - x w v) ^ 2 :=
          mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
      rw [hBe, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hS₂pos : 0 < S₂ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS₂)
      let t : ℝ := s / Real.sqrt S₂
      have htpos : 0 < t := div_pos hs (Real.sqrt_pos.mpr hS₂pos)
      have ht2 : t ^ 2 * S₂ = s ^ 2 := by
        simp only [t, div_pow, Real.sq_sqrt hS₂pos.le]
        field_simp [hS₂pos.ne']
      have hpt : ∀ r ∈ B u w, Real.exp (s ^ 2) ≤
          Real.exp (t * ∑ v : α, z v * rSign r v) + Real.exp ((-t) * ∑ v : α, z v * rSign r v) := by
        intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        set L : ℝ := ∑ v : α, z v * rSign r v
        have hL2 : (s * Real.sqrt S₂) ^ 2 < L ^ 2 := by
          have : (s * Real.sqrt S₂) ^ 2 = s ^ 2 * S₂ := by
            rw [mul_pow, Real.sq_sqrt hS₂pos.le]
          simpa [this, S₂, z] using hr
        have habs : s * Real.sqrt S₂ < |L| := by
          nlinarith [sq_abs L, abs_nonneg L, mul_nonneg hs.le (Real.sqrt_nonneg S₂)]
        have htL : s ^ 2 < t * |L| := by
          have : t * (s * Real.sqrt S₂) = s ^ 2 := by
            simp only [t]; field_simp [(Real.sqrt_pos.mpr hS₂pos).ne']
          nlinarith [mul_lt_mul_of_pos_left habs htpos]
        rcases le_or_gt 0 L with hL0 | hL0
        · rw [abs_of_nonneg hL0] at htL
          have h1 : Real.exp (s ^ 2) ≤ Real.exp (t * L) := Real.exp_le_exp.mpr htL.le
          have h2 : 0 ≤ Real.exp ((-t) * L) := by positivity
          linarith
        · rw [abs_of_neg hL0] at htL
          have h1 : Real.exp (s ^ 2) ≤ Real.exp ((-t) * L) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : 0 ≤ Real.exp (t * L) := by positivity
          linarith
      have hsumB : (#(B u w) : ℝ) * Real.exp (s ^ 2) ≤ 2 * N * Real.exp (s ^ 2 / 2) := by
        calc (#(B u w) : ℝ) * Real.exp (s ^ 2)
            = ∑ _r ∈ B u w, Real.exp (s ^ 2) := by simp
          _ ≤ ∑ r ∈ B u w, (Real.exp (t * ∑ v : α, z v * rSign r v) +
                Real.exp ((-t) * ∑ v : α, z v * rSign r v)) := Finset.sum_le_sum hpt
          _ ≤ ∑ r : α → Bool, (Real.exp (t * ∑ v : α, z v * rSign r v) +
                Real.exp ((-t) * ∑ v : α, z v * rSign r v)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
          _ = (∑ r : α → Bool, Real.exp (t * ∑ v : α, z v * rSign r v)) +
                (∑ r : α → Bool, Real.exp ((-t) * ∑ v : α, z v * rSign r v)) :=
              Finset.sum_add_distrib
          _ ≤ N * Real.exp (t ^ 2 * S₂ / 2) + N * Real.exp ((-t) ^ 2 * S₂ / 2) :=
              add_le_add (sum_exp_rSign_le z t) (sum_exp_rSign_le z (-t))
          _ = 2 * N * Real.exp (s ^ 2 / 2) := by rw [neg_sq, ht2]; ring
      have hexp_pos : 0 < Real.exp (s ^ 2) := Real.exp_pos _
      calc (#(B u w) : ℝ)
          = (#(B u w) : ℝ) * Real.exp (s ^ 2) * Real.exp (-(s ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (2 * N * Real.exp (s ^ 2 / 2)) * Real.exp (-(s ^ 2)) := by
            gcongr
        _ = 2 * N * Real.exp (-(s ^ 2 / 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let Ball : Finset (α → Bool) := (Finset.univ : Finset (α × α)).biUnion fun p ↦ B p.1 p.2
  have hBall_lt : (#Ball : ℝ) < (#G : ℝ) := by
    have h1 : (#Ball : ℝ) ≤ ∑ p : α × α, (#(B p.1 p.2) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ p : α × α, (#(B p.1 p.2) : ℝ) ≤
        (Fintype.card α : ℝ) ^ 2 * (2 * N * Real.exp (-(s ^ 2 / 2))) := by
      calc ∑ p : α × α, (#(B p.1 p.2) : ℝ)
          ≤ ∑ _p : α × α, (2 * N * Real.exp (-(s ^ 2 / 2))) :=
            Finset.sum_le_sum fun p _ ↦ hBcard p.1 p.2
        _ = (Fintype.card (α × α) : ℝ) * (2 * N * Real.exp (-(s ^ 2 / 2))) := by simp
        _ = (Fintype.card α : ℝ) ^ 2 * (2 * N * Real.exp (-(s ^ 2 / 2))) := by
            rw [Fintype.card_prod, Nat.cast_mul]; ring
    have h3 : (Fintype.card α : ℝ) ^ 2 * (2 * N * Real.exp (-(s ^ 2 / 2))) < N / 12 := by
      have hmul := mul_lt_mul_of_pos_right hsmall hNpos
      linarith
    linarith
  have hdiff : (G \ Ball).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : G ⊆ Ball := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle : (#G : ℝ) ≤ (#Ball : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    linarith
  obtain ⟨r, hr⟩ := hdiff
  rw [Finset.mem_sdiff] at hr
  refine ⟨r, ?_, fun u w ↦ ?_⟩
  · simpa [G, Φ, Z, Y] using hr.1
  · have hrB : r ∉ B u w := fun h ↦
      hr.2 (Finset.mem_biUnion.mpr ⟨(u, w), Finset.mem_univ _, h⟩)
    simpa [B] using hrB

/-- Splitting a zero-mean real vector of length `2 k` (`1 ≤ k`) into bottom `k` and top `k`
coordinates guarantees that every perfect matching between the two halves has squared edge-length
sum at least the total squared norm. -/
private lemma bisection_sq_sum_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k) (y : α → ℝ) (hzero : ∑ v : α, y v = 0) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = Finset.univ ∧ #A = k ∧ #B = k ∧
      ∀ (a b : Fin k → α), Function.Injective a → Function.Injective b →
        (∀ i, a i ∈ A) → (∀ i, b i ∈ B) →
        ∑ v : α, (y v) ^ 2 ≤ ∑ i : Fin k, (y (b i) - y (a i)) ^ 2 := by
  have hneP : ((Finset.univ : Finset α).powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp [hcard]; omega
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image _ (fun S : Finset α ↦ ∑ v ∈ S, y v) hneP
  rw [Finset.mem_powersetCard] at hBmem
  have hBcard : #B = k := hBmem.2
  let A : Finset α := Bᶜ
  have hdisj : Disjoint A B := disjoint_compl_left
  have hunion : A ∪ B = Finset.univ := by rw [Finset.union_comm]; exact Finset.union_compl B
  have hAcard : #A = k := by
    change #Bᶜ = k
    rw [Finset.card_compl]
    omega
  have hle : ∀ u ∈ A, ∀ v ∈ B, y u ≤ y v := by
    intro u hu v hv
    have huB : u ∉ B := Finset.mem_compl.mp hu
    let B' : Finset α := insert u (B.erase v)
    have hB'mem : B' ∈ (Finset.univ : Finset α).powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hu_er : u ∉ B.erase v := fun h ↦ huB (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hu_er, Finset.card_erase_of_mem hv, hBcard]
      omega
    have hsum_le := hBmax B' hB'mem
    have hsumB' : ∑ w ∈ B', y w = (∑ w ∈ B, y w) - y v + y u := by
      have hu_er : u ∉ B.erase v := fun h ↦ huB (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hu_er, ← Finset.add_sum_erase _ _ hv]
      ring
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀A, hu₀max⟩ := Finset.exists_max_image A y hAne
  obtain ⟨v₀, hv₀B, hv₀min⟩ := Finset.exists_min_image B y hBne
  let m : ℝ := (y u₀ + y v₀) / 2
  have hAm : ∀ u ∈ A, y u ≤ m := fun u hu ↦ by
    have h1 := hu₀max u hu
    have h2 := hle u₀ hu₀A v₀ hv₀B
    change y u ≤ (y u₀ + y v₀) / 2
    linarith
  have hmB : ∀ v ∈ B, m ≤ y v := fun v hv ↦ by
    have h1 := hv₀min v hv
    have h2 := hle u₀ hu₀A v₀ hv₀B
    change (y u₀ + y v₀) / 2 ≤ y v
    linarith
  refine ⟨A, B, hdisj, hunion, hAcard, hBcard, fun a b ha_inj hb_inj haA hbB ↦ ?_⟩
  have himgA : Finset.univ.image a = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact haA i
    · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin, hAcard]
  have himgB : Finset.univ.image b = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hbB i
    · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin, hBcard]
  have hstep (i : Fin k) :
      (y (a i) - m) ^ 2 + (y (b i) - m) ^ 2 ≤ (y (b i) - y (a i)) ^ 2 := by
    have h1 : y (a i) ≤ m := hAm _ (haA i)
    have h2 : m ≤ y (b i) := hmB _ (hbB i)
    nlinarith
  have hsumA : ∑ i : Fin k, (y (a i) - m) ^ 2 = ∑ u ∈ A, (y u - m) ^ 2 := by
    rw [← himgA, Finset.sum_image fun _ _ _ _ h ↦ ha_inj h]
  have hsumB : ∑ i : Fin k, (y (b i) - m) ^ 2 = ∑ v ∈ B, (y v - m) ^ 2 := by
    rw [← himgB, Finset.sum_image fun _ _ _ _ h ↦ hb_inj h]
  have hshift : ∑ v : α, (y v) ^ 2 ≤ ∑ v : α, (y v - m) ^ 2 := by
    have hexp : ∑ v : α, (y v - m) ^ 2 =
        (∑ v : α, (y v) ^ 2) - 2 * m * (∑ v : α, y v) + (Fintype.card α : ℝ) * m ^ 2 := by
      have h1 : ∀ v : α, (y v - m) ^ 2 = (y v) ^ 2 - 2 * m * y v + m ^ 2 := fun v ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hzero]
    have : 0 ≤ (Fintype.card α : ℝ) * m ^ 2 := by positivity
    linarith
  calc ∑ v : α, (y v) ^ 2
      ≤ ∑ v : α, (y v - m) ^ 2 := hshift
    _ = (∑ u ∈ A, (y u - m) ^ 2) + ∑ v ∈ B, (y v - m) ^ 2 := by
        rw [← Finset.sum_union hdisj, hunion]
    _ = ∑ i : Fin k, ((y (a i) - m) ^ 2 + (y (b i) - m) ^ 2) := by
        rw [Finset.sum_add_distrib, hsumA, hsumB]
    _ ≤ ∑ i : Fin k, (y (b i) - y (a i)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hstep i

end Rademacher

/-! ### Rademacher Cut-Matching Sparsifier -/

section Sparsifier

variable {V : Type*}

/-- The simple graph formed by the edges of a walk `p` in `G`. -/
private def pathSubgraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : SimpleGraph V where
  Adj x y := s(x, y) ∈ p.edges
  symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x (p.adj_of_mem_edges h)⟩

private lemma pathSubgraph_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    pathSubgraph p ≤ G :=
  fun _ _ h ↦ p.adj_of_mem_edges h

private lemma mem_support_of_mem_edges_path {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} (h : s(x, y) ∈ p.edges) : x ∈ p.support ∧ y ∈ p.support :=
  ⟨p.fst_mem_support_of_mem_edges h, p.snd_mem_support_of_mem_edges h⟩

/-- Every vertex has degree at most `1` (at the start vertex) or `2` (elsewhere) in `pathSubgraph p`
for a simple path `p`. -/
private lemma card_filter_mem_edges_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (x : V) :
    #(Finset.univ.filter fun y : V ↦ s(x, y) ∈ p.edges) ≤ if x = u then 1 else 2 := by
  induction p with
  | nil =>
    simp
  | @cons a b c hab rest ih =>
    have hnodup : (a :: rest.support).Nodup := hp.support_nodup
    rw [List.nodup_cons] at hnodup
    have ha_not : a ∉ rest.support := hnodup.1
    have hrest : rest.IsPath := hp.of_cons
    have hsub : (Finset.univ.filter fun y : V ↦ s(x, y) ∈ (Walk.cons hab rest).edges) ⊆
        (Finset.univ.filter fun y : V ↦ s(x, y) = s(a, b)) ∪
        (Finset.univ.filter fun y : V ↦ s(x, y) ∈ rest.edges) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.edges_cons,
        List.mem_cons, Finset.mem_union] at hy ⊢
      exact hy
    by_cases hxa : x = a
    · subst hxa
      have hsub1 : (Finset.univ.filter fun y : V ↦ s(x, y) ∈ (Walk.cons hab rest).edges) ⊆ {b} := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.edges_cons,
          List.mem_cons] at hy
        rcases hy with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, hyb⟩ | ⟨hxb, -⟩
          · exact Finset.mem_singleton.mpr hyb
          · exact (hab.ne hxb).elim
        · exact (ha_not (rest.fst_mem_support_of_mem_edges hmem)).elim
      simpa using (Finset.card_le_card hsub1)
    · by_cases hxb : x = b
      · subst hxb
        have hsub1 : (Finset.univ.filter fun y : V ↦ s(x, y) = s(a, x)) ⊆ {a} := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at hy
          rcases hy with ⟨hxa', -⟩ | hya
          · exact (hxa hxa').elim
          · exact Finset.mem_singleton.mpr hya
        have hcard1 : #(Finset.univ.filter fun y : V ↦ s(x, y) = s(a, x)) ≤ 1 := by
          simpa using Finset.card_le_card hsub1
        have hcard2 : #(Finset.univ.filter fun y : V ↦ s(x, y) ∈ rest.edges) ≤ 1 := by
          simpa using ih hrest
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simp only [hxa, ↓reduceIte]
        omega
      · have hsub2 : (Finset.univ.filter fun y : V ↦ s(x, y) ∈ (Walk.cons hab rest).edges) ⊆
            (Finset.univ.filter fun y : V ↦ s(x, y) ∈ rest.edges) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.edges_cons,
            List.mem_cons] at hy ⊢
          rcases hy with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact (hxa rfl).elim
            · exact (hxb rfl).elim
          · exact hmem
        have hih := ih hrest
        simp only [hxa, ↓reduceIte]
        have hle := Finset.card_le_card hsub2
        split_ifs at hih; omega

/-- One round of the Rademacher cut-matching game on an externally `k`-connected `2k`-set `T`:
updates a doubly-stochastic matrix `P` by a degree-`≤ 2` path-matching subgraph `Hstep ≤ G`,
shrinking the Frobenius potential `Φ` by a factor `1 - 1 / (64 L)` while increasing every `X`-cut
flow `F(X)` by at most `#(edgeCut Hstep X) / 2`. -/
private lemma cutMatching_step [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTcard : #T = 2 * k)
    (hT : IsExternallyConnected G T k)
    (P : {v : V // v ∈ T} → {v : V // v ∈ T} → ℝ)
    (hnn : ∀ u v, 0 ≤ P u v)
    (hrow : ∀ u, ∑ v, P u v = 1)
    (hcol : ∀ v, ∑ u, P u v = 1) :
    let L : ℕ := Nat.log 2 (4 * k) + 3
    let n : ℝ := ((2 * k : ℕ) : ℝ)
    ∃ (P' : {v : V // v ∈ T} → {v : V // v ∈ T} → ℝ) (Hstep : SimpleGraph V),
      (∀ u v, 0 ≤ P' u v) ∧
      (∀ u, ∑ v, P' u v = 1) ∧
      (∀ v, ∑ u, P' u v = 1) ∧
      Hstep ≤ G ∧
      (∀ [DecidableRel Hstep.Adj] (x : V), #(Hstep.neighborFinset x) ≤ 2) ∧
      (∑ u, ∑ v, (P' u v - 1 / n) ^ 2 ≤
        (1 - 1 / (64 * (L : ℝ))) * ∑ u, ∑ v, (P u v - 1 / n) ^ 2) ∧
      (∀ [DecidableRel Hstep.Adj] (X : Finset V),
        let S : Finset {v : V // v ∈ T} := Finset.univ.filter fun u ↦ u.1 ∈ X
        ∑ u ∈ S, ∑ v ∈ Sᶜ, P' u v ≤
          (∑ u ∈ S, ∑ v ∈ Sᶜ, P u v) + (#(edgeCut Hstep X) : ℝ) / 2) := by
  classical
  intro L n
  let α := {v : V // v ∈ T}
  have hcardα : Fintype.card α = 2 * k := by simpa [α] using hTcard
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_ge : 3 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let Φ : ℝ := ∑ u : α, ∑ v : α, (P u v - 1 / n) ^ 2
  have hΦ_nn : 0 ≤ Φ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hΦ0 : Φ = 0
  · refine ⟨P, ⊥, hnn, hrow, hcol, bot_le, ?_, ?_, ?_⟩
    · intro _ x; simp
    · change Φ ≤ (1 - 1 / (64 * (L : ℝ))) * Φ
      rw [hΦ0, mul_zero]
    · intro _ X S
      have : (0 : ℝ) ≤ (#(edgeCut (⊥ : SimpleGraph V) X) : ℝ) / 2 := by positivity
      linarith
  · have hΦ_pos : 0 < Φ := lt_of_le_of_ne hΦ_nn (Ne.symm hΦ0)
    let s : ℝ := 4 * Real.sqrt (L : ℝ)
    have hs_pos : 0 < s := by positivity
    have hs_sq : s ^ 2 = 16 * (L : ℝ) := by
      simp only [s, mul_pow, Real.sq_sqrt hL_pos.le]; ring
    have hsmall : 2 * (Fintype.card α : ℝ) ^ 2 * Real.exp (-(s ^ 2 / 2)) < 1 / 12 := by
      have hlog : 4 * k < 2 ^ (Nat.log 2 (4 * k) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (4 * k)
      have hpow_le : 2 ^ (Nat.log 2 (4 * k) + 1) ≤ 2 ^ L :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcard_lt : (Fintype.card α : ℝ) < (2 : ℝ) ^ L := by
        exact_mod_cast (show Fintype.card α < 2 ^ L by omega)
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_ge : (2 : ℝ) ^ (8 * L) ≤ Real.exp (s ^ 2 / 2) := by
        have h1 : (2 : ℝ) ^ (8 * L) ≤ (Real.exp 1) ^ (8 * L) :=
          pow_le_pow_left₀ (by norm_num) h2_le_e (8 * L)
        have h2 : (Real.exp 1) ^ (8 * L) = Real.exp (s ^ 2 / 2) := by
          rw [← Real.exp_nat_mul, hs_sq]
          congr 1; push_cast; ring
        exact h1.trans_eq h2
      have hpow_big : 16 * (2 * ((2 : ℝ) ^ L) ^ 2) ≤ (2 : ℝ) ^ (8 * L) := by
        have h1 : 16 * (2 * ((2 : ℝ) ^ L) ^ 2) = (2 : ℝ) ^ (2 * L + 5) := by
          rw [← pow_mul, show 16 * (2 * (2 : ℝ) ^ (L * 2)) =
            (2 : ℝ) ^ 5 * (2 : ℝ) ^ (2 * L) by ring_nf]
          rw [← pow_add, add_comm]
        rw [h1]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hnum : 2 * (Fintype.card α : ℝ) ^ 2 < 2 * ((2 : ℝ) ^ L) ^ 2 := by
        have hnn_c : (0 : ℝ) ≤ Fintype.card α := by positivity
        nlinarith
      have hexp_pos : 0 < Real.exp (s ^ 2 / 2) := Real.exp_pos _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos]
      nlinarith
    obtain ⟨r, hr_low, hr_lip⟩ := exists_rademacher_good_projection
      (fun u v ↦ P u v - 1 / n) s hs_pos hΦ_pos hsmall
    let y (u : α) : ℝ := ∑ v : α, (P u v - 1 / n) * rSign r v
    have hy_zero : ∑ u : α, y u = 0 := by
      simp only [y]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcol v, Finset.sum_const, Finset.card_univ,
        hcardα, nsmul_eq_mul]
      change (1 - n * (1 / n)) * rSign r v = 0
      field_simp [hn_pos.ne']
      ring
    obtain ⟨A', B', hAB'disj, hAB'union, hA'card, hB'card, hbisect⟩ :=
      bisection_sq_sum_le hk hcardα y hy_zero
    let A : Finset V := A'.image Subtype.val
    let B : Finset V := B'.image Subtype.val
    have hAsub : A ⊆ T := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩; exact u.2
    have hBsub : B ⊆ T := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩; exact u.2
    have hAcard : #A = k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hA'card]
    have hBcard : #B = k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hB'card]
    obtain ⟨a, b, W, haA, hbB, hWpath, -, hWdisj⟩ :=
      hT.exists_paths hAsub hBsub le_rfl (by omega) (by omega)
    let a' (i : Fin k) : α := ⟨a i, hAsub (haA i)⟩
    let b' (i : Fin k) : α := ⟨b i, hBsub (hbB i)⟩
    have ha'A : ∀ i, a' i ∈ A' := fun i ↦ by
      rcases Finset.mem_image.mp (haA i) with ⟨u, hu, heq⟩
      have : a' i = u := Subtype.ext heq.symm
      rwa [this]
    have hb'B : ∀ i, b' i ∈ B' := fun i ↦ by
      rcases Finset.mem_image.mp (hbB i) with ⟨u, hu, heq⟩
      have : b' i = u := Subtype.ext heq.symm
      rwa [this]
    have ha'_inj : Function.Injective a' := fun i j hij ↦ by
      by_contra hne
      have hmem : a i ∈ (W i).support := Walk.start_mem_support _
      have hmemj : a i ∈ (W j).support := by
        rw [show a i = a j from congrArg Subtype.val hij]; exact Walk.start_mem_support _
      exact List.disjoint_left.mp (hWdisj hne) hmem hmemj
    have hb'_inj : Function.Injective b' := fun i j hij ↦ by
      by_contra hne
      have hmem : b i ∈ (W i).support := Walk.end_mem_support _
      have hmemj : b i ∈ (W j).support := by
        rw [show b i = b j from congrArg Subtype.val hij]; exact Walk.end_mem_support _
      exact List.disjoint_left.mp (hWdisj hne) hmem hmemj
    have himgA' : Finset.univ.image a' = A' := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact ha'A i)
      (by
        rw [Finset.card_image_of_injective _ ha'_inj, Finset.card_univ, Fintype.card_fin, hA'card])
    have himgB' : Finset.univ.image b' = B' := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact hb'B i)
      (by
        rw [Finset.card_image_of_injective _ hb'_inj, Finset.card_univ, Fintype.card_fin, hB'card])
    have hdisj_ab : ∀ i j : Fin k, a' i ≠ b' j := fun i j h ↦
      Finset.disjoint_left.mp hAB'disj (ha'A i) (h ▸ hb'B j)
    let σ (u : α) : α :=
      if hA : ∃ i : Fin k, a' i = u then b' hA.choose
      else if hB : ∃ i : Fin k, b' i = u then a' hB.choose
      else u
    have hσa : ∀ i : Fin k, σ (a' i) = b' i := fun i ↦ by
      have hex : ∃ j : Fin k, a' j = a' i := ⟨i, rfl⟩
      simp only [σ, hex, ↓reduceDIte]
      exact congrArg b' (ha'_inj hex.choose_spec)
    have hσb : ∀ i : Fin k, σ (b' i) = a' i := fun i ↦ by
      have hno : ¬ ∃ j : Fin k, a' j = b' i := fun ⟨j, hj⟩ ↦ hdisj_ab j i hj
      have hex : ∃ j : Fin k, b' j = b' i := ⟨i, rfl⟩
      simp only [σ, hno, hex, ↓reduceDIte]
      exact congrArg a' (hb'_inj hex.choose_spec)
    have hσinv : Function.Involutive σ := fun u ↦ by
      have hu : u ∈ A' ∪ B' := hAB'union.symm ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hu with huA | huB
      · rw [← himgA', Finset.mem_image] at huA
        rcases huA with ⟨i, -, rfl⟩; rw [hσa, hσb]
      · rw [← himgB', Finset.mem_image] at huB
        rcases huB with ⟨i, -, rfl⟩; rw [hσb, hσa]
    let P' (u v : α) : ℝ := (P u v + P (σ u) v) / 2
    let Hstep : SimpleGraph V := ⨆ i : Fin k, pathSubgraph (W i)
    refine ⟨P', Hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v; dsimp only [P']; linarith [hnn u v, hnn (σ u) v]
    · intro u
      simp only [P', div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hrow u, hrow (σ u)]
      norm_num
    · intro v
      simp only [P', div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hcol v]
      rw [Fintype.sum_equiv hσinv.toPerm (fun u ↦ P (σ u) v) (fun u ↦ P u v) (fun _ ↦ rfl), hcol v]
      norm_num
    · exact iSup_le fun i ↦ pathSubgraph_le (W i)
    · intro _ x
      by_cases hex : ∃ i : Fin k, x ∈ (W i).support
      · obtain ⟨i₀, hi₀⟩ := hex
        have hsubN : Hstep.neighborFinset x ⊆
            Finset.univ.filter (fun y : V ↦ s(x, y) ∈ (W i₀).edges) := by
          intro y hy
          rw [mem_neighborFinset] at hy
          simp only [Hstep, iSup_adj, pathSubgraph] at hy
          obtain ⟨j, hj⟩ := hy
          have hxj : x ∈ (W j).support := (W j).fst_mem_support_of_mem_edges hj
          have hji : j = i₀ := by
            by_contra hne
            exact List.disjoint_left.mp (hWdisj hne) hxj hi₀
          subst hji
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hdeg := card_filter_mem_edges_le (W i₀) (hWpath i₀) x
        have hle := Finset.card_le_card hsubN
        split_ifs at hdeg <;> omega
      · push Not at hex
        have hempty : Hstep.neighborFinset x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [mem_neighborFinset] at hy
          simp only [Hstep, iSup_adj, pathSubgraph] at hy
          obtain ⟨j, hj⟩ := hy
          exact hex j ((W j).fst_mem_support_of_mem_edges hj)
        rw [hempty, Finset.card_empty]; omega
    · have hpair_drop (i : Fin k) (v : α) :
          (P' (a' i) v - 1 / n) ^ 2 + (P' (b' i) v - 1 / n) ^ 2 =
            (P (a' i) v - 1 / n) ^ 2 + (P (b' i) v - 1 / n) ^ 2 -
              (P (b' i) v - P (a' i) v) ^ 2 / 2 := by
        simp only [P', hσa, hσb]; ring
      have hsplit (f : α → ℝ) :
          ∑ u : α, f u = ∑ i : Fin k, (f (a' i) + f (b' i)) := by
        rw [← hAB'union, Finset.sum_union hAB'disj, ← himgA', ← himgB',
          Finset.sum_image (fun _ _ _ _ h ↦ ha'_inj h),
          Finset.sum_image (fun _ _ _ _ h ↦ hb'_inj h), Finset.sum_add_distrib]
      have hΦ'_eq : ∑ u : α, ∑ v : α, (P' u v - 1 / n) ^ 2 =
          Φ - (1 / 2) * ∑ i : Fin k, ∑ v : α, (P (b' i) v - P (a' i) v) ^ 2 := by
        rw [hsplit (fun u ↦ ∑ v : α, (P' u v - 1 / n) ^ 2)]
        have hΦ_eq : Φ = ∑ i : Fin k, ((∑ v : α, (P (a' i) v - 1 / n) ^ 2) +
            ∑ v : α, (P (b' i) v - 1 / n) ^ 2) := hsplit _
        rw [hΦ_eq]
        simp_rw [← Finset.sum_add_distrib, hpair_drop, Finset.sum_sub_distrib,
          div_eq_mul_inv, ← Finset.sum_mul]
        ring
      have hdiff_lb : Φ / 2 ≤ s ^ 2 * ∑ i : Fin k, ∑ v : α, (P (b' i) v - P (a' i) v) ^ 2 := by
        have h1 : Φ / 2 ≤ ∑ u : α, (y u) ^ 2 := hr_low
        have h2 : ∑ u : α, (y u) ^ 2 ≤ ∑ i : Fin k, (y (b' i) - y (a' i)) ^ 2 :=
          hbisect a' b' ha'_inj hb'_inj ha'A hb'B
        have h3 : ∑ i : Fin k, (y (b' i) - y (a' i)) ^ 2 ≤
            s ^ 2 * ∑ i : Fin k, ∑ v : α, (P (b' i) v - P (a' i) v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub_eq : y (b' i) - y (a' i) =
              ∑ v : α, ((P (b' i) v - 1 / n) - (P (a' i) v - 1 / n)) * rSign r v := by
            simp only [y, ← Finset.sum_sub_distrib, sub_mul]
          have hterm_eq : ∀ v : α, (P (b' i) v - 1 / n) - (P (a' i) v - 1 / n) =
              P (b' i) v - P (a' i) v := fun v ↦ by ring
          simpa only [hsub_eq, hterm_eq] using hr_lip (b' i) (a' i)
        linarith
      rw [hΦ'_eq]
      rw [hs_sq] at hdiff_lb
      have : Φ / (64 * (L : ℝ)) ≤
          (1 / 2) * ∑ i : Fin k, ∑ v : α, (P (b' i) v - P (a' i) v) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (L : ℝ))]
        linarith
      have hgoal : (1 - 1 / (64 * (L : ℝ))) * Φ = Φ - Φ / (64 * (L : ℝ)) := by ring
      change Φ - (1 / 2) * ∑ i : Fin k, ∑ v : α, (P (b' i) v - P (a' i) v) ^ 2 ≤
        (1 - 1 / (64 * (L : ℝ))) * Φ
      linarith
    · intro _ X S
      let Sin : Finset α := S.filter fun u ↦ σ u ∈ S
      let Sout : Finset α := S.filter fun u ↦ σ u ∉ S
      have hSdisj : Disjoint Sin Sout :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hSunion : Sin ∪ Sout = S := by
        ext u
        simp only [Sin, Sout, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdiff_F : (∑ u ∈ S, ∑ v ∈ Sᶜ, P' u v) - ∑ u ∈ S, ∑ v ∈ Sᶜ, P u v =
          (∑ u ∈ S, ∑ v ∈ Sᶜ, (P (σ u) v - P u v)) / 2 := by
        rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [P']; ring
      have hSin_zero : ∑ u ∈ Sin, ∑ v ∈ Sᶜ, (P (σ u) v - P u v) = 0 := by
        have hstep : ∑ u ∈ Sin, ∑ v ∈ Sᶜ, (P (σ u) v - P u v) =
            (∑ u ∈ Sin, ∑ v ∈ Sᶜ, P (σ u) v) - ∑ u ∈ Sin, ∑ v ∈ Sᶜ, P u v := by
          simp_rw [Finset.sum_sub_distrib]
        rw [hstep]
        suffices h : ∑ u ∈ Sin, ∑ v ∈ Sᶜ, P (σ u) v = ∑ u ∈ Sin, ∑ v ∈ Sᶜ, P u v by linarith
        refine Finset.sum_bij (fun u _ ↦ σ u) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Sin, Finset.mem_filter] at hu ⊢
          exact ⟨hu.2, by rw [hσinv u]; exact hu.1⟩
        · intro u₁ _ u₂ _ h
          exact hσinv.injective h
        · intro u hu
          refine ⟨σ u, ?_, hσinv u⟩
          simp only [Sin, Finset.mem_filter] at hu ⊢
          exact ⟨hu.2, by rw [hσinv u]; exact hu.1⟩
        · intro _ _; rfl
      have hSout_le : ∑ u ∈ Sout, ∑ v ∈ Sᶜ, (P (σ u) v - P u v) ≤ (#Sout : ℝ) := by
        calc ∑ u ∈ Sout, ∑ v ∈ Sᶜ, (P (σ u) v - P u v)
            ≤ ∑ _u ∈ Sout, (1 : ℝ) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              have h1 : ∑ v ∈ Sᶜ, P (σ u) v ≤ ∑ v : α, P (σ u) v :=
                Finset.sum_le_univ_sum_of_nonneg fun v ↦ hnn (σ u) v
              have h2 : 0 ≤ ∑ v ∈ Sᶜ, P u v :=
                Finset.sum_nonneg fun v _ ↦ hnn u v
              rw [Finset.sum_sub_distrib]
              rw [hrow (σ u)] at h1
              linarith
          _ = (#Sout : ℝ) := by simp
      have hSout_card : #Sout ≤ #(edgeCut Hstep X) := by
        have hidx (u : α) (hu : u ∈ Sout) :
            ∃ i : Fin k, (u = a' i ∨ u = b' i) ∧
              ∃ e ∈ (W i).edges, e ∈ edgeCut Hstep X := by
          have huS : u ∈ S := (Finset.mem_filter.mp hu).1
          have hσuS : σ u ∉ S := (Finset.mem_filter.mp hu).2
          have huX : u.1 ∈ X := (Finset.mem_filter.mp huS).2
          have hσuX : (σ u).1 ∉ X := fun h ↦ hσuS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have huAB : u ∈ A' ∪ B' := hAB'union.symm ▸ Finset.mem_univ u
          rcases Finset.mem_union.mp huAB with huA | huB
          · rw [← himgA', Finset.mem_image] at huA
            rcases huA with ⟨i, -, rfl⟩
            have hbiX : b i ∉ X := by simpa [hσa, b'] using hσuX
            have hW_H : ∀ x y, s(x, y) ∈ (W i).edges → Hstep.Adj x y := fun x y h ↦
              iSup_adj.mpr ⟨i, h⟩
            obtain ⟨e, he, hcut⟩ := exists_mem_edges_mem_edgeCut (G := G) huX hbiX (W i)
            refine ⟨i, Or.inl rfl, e, he, ?_⟩
            rcases e with ⟨x, y⟩
            rw [mem_edgeCut] at hcut ⊢
            exact ⟨hW_H x y he, hcut.2⟩
          · rw [← himgB', Finset.mem_image] at huB
            rcases huB with ⟨i, -, rfl⟩
            have haiX : a i ∉ X := by simpa [hσb, a'] using hσuX
            have hW_H : ∀ x y, s(x, y) ∈ (W i).edges → Hstep.Adj x y := fun x y h ↦
              iSup_adj.mpr ⟨i, h⟩
            obtain ⟨e, he, hcut⟩ := exists_mem_edges_mem_edgeCut (G := G) huX haiX (W i).reverse
            rw [Walk.edges_reverse, List.mem_reverse] at he
            refine ⟨i, Or.inr rfl, e, he, ?_⟩
            rcases e with ⟨x, y⟩
            rw [mem_edgeCut] at hcut ⊢
            exact ⟨hW_H x y he, hcut.2⟩
        let edgeOf (u : α) : Sym2 V :=
          if h : u ∈ Sout then (hidx u h).choose_spec.2.choose else s(a ⟨0, hk⟩, a ⟨0, hk⟩)
        refine Finset.card_le_card_of_injOn edgeOf ?_ ?_
        · intro u hu
          have hu' : u ∈ Sout := hu
          simp only [edgeOf, hu', ↓reduceDIte]
          exact Finset.mem_coe.mpr (hidx u hu').choose_spec.2.choose_spec.2
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ Sout := hu₁
          have hu₂' : u₂ ∈ Sout := hu₂
          simp only [edgeOf, hu₁', hu₂', ↓reduceDIte] at heq
          set i₁ := (hidx u₁ hu₁').choose
          set i₂ := (hidx u₂ hu₂').choose
          have he₁ : (hidx u₁ hu₁').choose_spec.2.choose ∈ (W i₁).edges :=
            (hidx u₁ hu₁').choose_spec.2.choose_spec.1
          have he₂ : (hidx u₂ hu₂').choose_spec.2.choose ∈ (W i₂).edges :=
            (hidx u₂ hu₂').choose_spec.2.choose_spec.1
          have hi_eq : i₁ = i₂ := by
            by_contra hne
            generalize he₁_def : (hidx u₁ hu₁').choose_spec.2.choose = e₁ at he₁ heq
            rcases e₁ with ⟨x, y⟩
            have hx₁ : x ∈ (W i₁).support := (W i₁).fst_mem_support_of_mem_edges he₁
            have hx₂ : x ∈ (W i₂).support :=
              (W i₂).fst_mem_support_of_mem_edges (heq.symm ▸ he₂)
            exact List.disjoint_left.mp (hWdisj hne) hx₁ hx₂
          have h1 : u₁ = a' i₁ ∨ u₁ = b' i₁ := (hidx u₁ hu₁').choose_spec.1
          have h2 : u₂ = a' i₂ ∨ u₂ = b' i₂ := (hidx u₂ hu₂').choose_spec.1
          rw [hi_eq] at h1
          have hσu₁S : σ u₁ ∉ S := (Finset.mem_filter.mp hu₁').2
          have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂').1
          rcases h1 with hu₁_eq | hu₁_eq <;> rcases h2 with hu₂_eq | hu₂_eq
          · exact hu₁_eq.trans hu₂_eq.symm
          · exact (hσu₁S (by rw [hu₁_eq, hσa, ← hu₂_eq]; exact hu₂S)).elim
          · exact (hσu₁S (by rw [hu₁_eq, hσb, ← hu₂_eq]; exact hu₂S)).elim
          · exact hu₁_eq.trans hu₂_eq.symm
      have hsum_split : ∑ u ∈ S, ∑ v ∈ Sᶜ, (P (σ u) v - P u v) =
          (∑ u ∈ Sin, ∑ v ∈ Sᶜ, (P (σ u) v - P u v)) +
          ∑ u ∈ Sout, ∑ v ∈ Sᶜ, (P (σ u) v - P u v) := by
        rw [← Finset.sum_union hSdisj, hSunion]
      have hSout_real : (#Sout : ℝ) ≤ (#(edgeCut Hstep X) : ℝ) := by exact_mod_cast hSout_card
      linarith

/-- **Rademacher Cut-Matching Sparsifier**: every externally `k`-connected `2k`-set `T` (`1 ≤ k`)
in a finite graph `G` is supported on a subgraph `H ≤ G` of maximum degree at most
`512 * (Nat.log 2 (4 * k) + 3) ^ 2` in which `T` is `(3 / (1024 * L ^ 2))`-edge-well-linked. -/
theorem exists_sparsifier_of_isExternallyConnected [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTcard : #T = 2 * k)
    (hT : IsExternallyConnected G T k) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ x : V, (H.neighborSet x).ncard ≤ 512 * (Nat.log 2 (4 * k) + 3) ^ 2) ∧
      ∀ [Fintype V] [DecidableEq V] [DecidableRel H.Adj] (X : Finset V),
        3 * min #(T ∩ X) #(T \ X) ≤
          1024 * (Nat.log 2 (4 * k) + 3) ^ 2 * #(edgeCut H X) := by
  classical
  let instF₀ : Fintype V := Fintype.ofFinite V
  let instD₀ : DecidableEq V := inferInstance
  let α := {v : V // v ∈ T}
  let L : ℕ := Nat.log 2 (4 * k) + 3
  let n : ℝ := ((2 * k : ℕ) : ℝ)
  have hcardα : Fintype.card α = 2 * k := by simpa [α] using hTcard
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_ge : 5 ≤ L := by
    have hlog2 : 2 ≤ Nat.log 2 (4 * k) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ 4 * k)
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hiter : ∀ t : ℕ, ∃ (P : α → α → ℝ) (Ht : SimpleGraph V),
      (∀ u v, 0 ≤ P u v) ∧
      (∀ u, ∑ v, P u v = 1) ∧
      (∀ v, ∑ u, P u v = 1) ∧
      Ht ≤ G ∧
      (∀ [DecidableRel Ht.Adj] (x : V), #(Ht.neighborFinset x) ≤ 2 * t) ∧
      (∑ u, ∑ v, (P u v - 1 / n) ^ 2 ≤ (1 - 1 / (64 * (L : ℝ))) ^ t * n) ∧
      (∀ [DecidableRel Ht.Adj] (X : Finset V),
        let S : Finset α := Finset.univ.filter fun u ↦ u.1 ∈ X
        ∑ u ∈ S, ∑ v ∈ Sᶜ, P u v ≤ ((t : ℝ) / 2) * (#(edgeCut Ht X) : ℝ)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun u v ↦ if u = v then 1 else 0, ⊥, ?_, ?_, ?_, bot_le, ?_, ?_, ?_⟩
      · intro u v; dsimp only; split_ifs <;> norm_num
      · intro u; simp
      · intro v; simp
      · intro _ x; simp
      · simp only [pow_zero, one_mul]
        have hrow_sq (u : α) : ∑ v : α, ((if u = v then (1 : ℝ) else 0) - 1 / n) ^ 2 ≤ 1 := by
          have hexp : ∀ v : α, ((if u = v then (1 : ℝ) else 0) - 1 / n) ^ 2 =
              (if u = v then (1 : ℝ) - 2 / n else 0) + (1 / n) ^ 2 := by
            intro v; split_ifs <;> ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardα,
            nsmul_eq_mul]
          have h1 : (∑ v : α, if u = v then (1 : ℝ) - 2 / n else 0) = 1 - 2 / n := by simp
          rw [h1]
          change 1 - 2 / n + n * (1 / n) ^ 2 ≤ 1
          have : 1 - 2 / n + n * (1 / n) ^ 2 = 1 - 1 / n := by field_simp [hn_pos.ne']; ring
          rw [this]
          have : (0 : ℝ) ≤ 1 / n := by positivity
          linarith
        calc ∑ u : α, ∑ v : α, ((if u = v then (1 : ℝ) else 0) - 1 / n) ^ 2
            ≤ ∑ _u : α, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hrow_sq u
          _ = n := by simp [hcardα, n]
      · intro _ X S
        have h0 : ∑ u ∈ S, ∑ v ∈ Sᶜ, (if u = v then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
          have hne : u ≠ v := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)
          simp [hne]
        rw [h0]; simp
    | succ t ih =>
      obtain ⟨P, Ht, hnn, hrow, hcol, hHle, hdeg, hpot, hcut⟩ := ih
      obtain ⟨P', Hstep, hnn', hrow', hcol', hSle, hdegS, hpot', hcutS⟩ :=
        cutMatching_step hk hTcard hT P hnn hrow hcol
      refine ⟨P', Ht ⊔ Hstep, hnn', hrow', hcol', sup_le hHle hSle, ?_, ?_, ?_⟩
      · intro _ x
        have hsub : (Ht ⊔ Hstep).neighborFinset x ⊆
            Ht.neighborFinset x ∪ Hstep.neighborFinset x := by
          intro y hy
          simp only [mem_neighborFinset, sup_adj, Finset.mem_union] at hy ⊢
          exact hy
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 := hdeg x
        have h3 := hdegS x
        omega
      · have hfac : 0 ≤ 1 - 1 / (64 * (L : ℝ)) := by
          have : 1 / (64 * (L : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [show (5 : ℝ) ≤ L by exact_mod_cast hL_ge]
          linarith
        calc ∑ u : α, ∑ v : α, (P' u v - 1 / n) ^ 2
            ≤ (1 - 1 / (64 * (L : ℝ))) * ∑ u : α, ∑ v : α, (P u v - 1 / n) ^ 2 := hpot'
          _ ≤ (1 - 1 / (64 * (L : ℝ))) * ((1 - 1 / (64 * (L : ℝ))) ^ t * n) :=
              mul_le_mul_of_nonneg_left hpot hfac
          _ = (1 - 1 / (64 * (L : ℝ))) ^ (t + 1) * n := by rw [pow_succ']; ring
      · intro _ X S
        have hsub1 : edgeCut Ht X ⊆ edgeCut (Ht ⊔ Hstep) X := by
          intro e he; rcases e with ⟨u, v⟩
          simp only [mem_edgeCut, sup_adj] at he ⊢; exact ⟨Or.inl he.1, he.2⟩
        have hsub2 : edgeCut Hstep X ⊆ edgeCut (Ht ⊔ Hstep) X := by
          intro e he; rcases e with ⟨u, v⟩
          simp only [mem_edgeCut, sup_adj] at he ⊢; exact ⟨Or.inr he.1, he.2⟩
        have hc1 : (#(edgeCut Ht X) : ℝ) ≤ (#(edgeCut (Ht ⊔ Hstep) X) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub1
        have hc2 : (#(edgeCut Hstep X) : ℝ) ≤ (#(edgeCut (Ht ⊔ Hstep) X) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub2
        have h1 : ∑ u ∈ S, ∑ v ∈ Sᶜ, P' u v ≤
            (∑ u ∈ S, ∑ v ∈ Sᶜ, P u v) + (#(edgeCut Hstep X) : ℝ) / 2 := hcutS X
        have h2 : ∑ u ∈ S, ∑ v ∈ Sᶜ, P u v ≤ ((t : ℝ) / 2) * (#(edgeCut Ht X) : ℝ) := hcut X
        have hmul1 : ((t : ℝ) / 2) * (#(edgeCut Ht X) : ℝ) ≤
            ((t : ℝ) / 2) * (#(edgeCut (Ht ⊔ Hstep) X) : ℝ) :=
          mul_le_mul_of_nonneg_left hc1 (by positivity)
        have hcast : ((↑(t + 1) : ℝ) / 2) = (t : ℝ) / 2 + 1 / 2 := by push_cast; ring
        rw [hcast]
        linarith
  let r : ℕ := 256 * L ^ 2
  obtain ⟨Pr, Hr, -, -, -, hHrle, hHrdeg, hHrpot, hHrcut⟩ := hiter r
  have hPhi_small : ∑ u : α, ∑ v : α, (Pr u v - 1 / n) ^ 2 < 1 / (16 * n ^ 2) := by
    have h1 : 1 - 1 / (64 * (L : ℝ)) ≤ Real.exp (-(1 / (64 * (L : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (64 * (L : ℝ))))]
    have hfac_nn : 0 ≤ 1 - 1 / (64 * (L : ℝ)) := by
      have : 1 / (64 * (L : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (5 : ℝ) ≤ L by exact_mod_cast hL_ge]
      linarith
    have hpow : (1 - 1 / (64 * (L : ℝ))) ^ r ≤ Real.exp (-(4 * (L : ℝ))) := by
      calc (1 - 1 / (64 * (L : ℝ))) ^ r
          ≤ (Real.exp (-(1 / (64 * (L : ℝ))))) ^ r := pow_le_pow_left₀ hfac_nn h1 r
        _ = Real.exp ((r : ℝ) * -(1 / (64 * (L : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(4 * (L : ℝ))) := by
            congr 1; simp only [r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hL_pos.ne']; ring
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_ge : (2 : ℝ) ^ (4 * L) ≤ Real.exp (4 * (L : ℝ)) := by
      calc (2 : ℝ) ^ (4 * L) ≤ (Real.exp 1) ^ (4 * L) :=
            pow_le_pow_left₀ (by norm_num) h2_le_e (4 * L)
        _ = Real.exp (4 * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hlog : 4 * k < 2 ^ (Nat.log 2 (4 * k) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (4 * k)
    have hn_lt : n < (2 : ℝ) ^ L := by
      have hltN : 2 * k < 2 ^ L := lt_of_lt_of_le (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.log 2 (4 * k) + 1 ≤ L))
      change ((2 * k : ℕ) : ℝ) < (2 : ℝ) ^ L
      exact_mod_cast hltN
    have h16n3 : 16 * n ^ 3 < (2 : ℝ) ^ (4 * L) := by
      have h16 : 16 * ((2 : ℝ) ^ L) ^ 3 ≤ (2 : ℝ) ^ (4 * L) := by
        have : 16 * ((2 : ℝ) ^ L) ^ 3 = (2 : ℝ) ^ (3 * L + 4) := by
          rw [← pow_mul, show 16 * (2 : ℝ) ^ (L * 3) = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (3 * L) by ring_nf,
            ← pow_add, add_comm]
        rw [this]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hn3 : n ^ 3 < ((2 : ℝ) ^ L) ^ 3 := pow_lt_pow_left₀ hn_lt hn_pos.le (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp (4 * (L : ℝ)) := Real.exp_pos _
    have hmain : n * Real.exp (-(4 * (L : ℝ))) < 1 / (16 * n ^ 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ hexp_pos (by positivity)]
      calc n * (16 * n ^ 2) = 16 * n ^ 3 := by ring
        _ < (2 : ℝ) ^ (4 * L) := h16n3
        _ ≤ Real.exp (4 * (L : ℝ)) := hexp_ge
        _ = 1 * Real.exp (4 * (L : ℝ)) := (one_mul _).symm
    have hmul : (1 - 1 / (64 * (L : ℝ))) ^ r * n ≤ n * Real.exp (-(4 * (L : ℝ))) := by
      rw [mul_comm n]
      exact mul_le_mul_of_nonneg_right hpow hn_pos.le
    exact (hHrpot.trans hmul).trans_lt hmain
  have hPr_lb : ∀ u v : α, 3 / (4 * n) ≤ Pr u v := by
    intro u v
    have h1 : (Pr u v - 1 / n) ^ 2 ≤ ∑ v' : α, (Pr u v' - 1 / n) ^ 2 :=
      Finset.single_le_sum (f := fun v' : α ↦ (Pr u v' - 1 / n) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
    have h2 : ∑ v' : α, (Pr u v' - 1 / n) ^ 2 ≤ ∑ u' : α, ∑ v' : α, (Pr u' v' - 1 / n) ^ 2 :=
      Finset.single_le_sum (f := fun u' : α ↦ ∑ v' : α, (Pr u' v' - 1 / n) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
    have hsq : (Pr u v - 1 / n) ^ 2 < (1 / (4 * n)) ^ 2 := by
      have : (1 / (4 * n)) ^ 2 = 1 / (16 * n ^ 2) := by ring
      linarith
    by_contra hlt
    push Not at hlt
    have hgap : 1 / (4 * n) < 1 / n - Pr u v := by
      have : (1 / n : ℝ) - 3 / (4 * n) = 1 / (4 * n) := by field_simp [hn_pos.ne']; ring
      linarith
    have hpos4 : (0 : ℝ) < 1 / (4 * n) := by positivity
    nlinarith
  refine ⟨Hr, hHrle, ?_, ?_⟩
  · intro x
    rw [← coe_neighborFinset, Set.ncard_coe_finset]
    have hx := hHrdeg x
    have hr_eq : 2 * r = 512 * (Nat.log 2 (4 * k) + 3) ^ 2 := by
      dsimp only [r, L]; ring
    omega
  · intro instF instD instR X
    obtain rfl : instF = instF₀ := Subsingleton.elim _ _
    obtain rfl : instD = instD₀ := Subsingleton.elim _ _
    let S : Finset α := Finset.univ.filter fun u ↦ u.1 ∈ X
    have hScard : #S = #(T ∩ X) := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_inter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvT, hvX⟩
        exact ⟨⟨v, hvT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩, rfl⟩
    have hSccard : #Sᶜ = #(T \ X) := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu
        have huS : u ∉ S := Finset.mem_compl.mp hu
        exact Finset.mem_sdiff.mpr
          ⟨u.2, fun hvX ↦ huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩)⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvT, hvX⟩
        exact ⟨⟨v, hvT⟩, Finset.mem_compl.mpr (fun h ↦ hvX (Finset.mem_filter.mp h).2), rfl⟩
    have hflow_lb : (#S : ℝ) * (#Sᶜ : ℝ) * (3 / (4 * n)) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, Pr u v := by
      calc (#S : ℝ) * (#Sᶜ : ℝ) * (3 / (4 * n))
          = ∑ _u ∈ S, ∑ _v ∈ Sᶜ, (3 / (4 * n)) := by simp [mul_assoc]
        _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, Pr u v :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hPr_lb u v
    have hflow_ub : ∑ u ∈ S, ∑ v ∈ Sᶜ, Pr u v ≤
        ((r : ℝ) / 2) * (#(edgeCut Hr X) : ℝ) := hHrcut X
    have hsum_card : #S + #Sᶜ = 2 * k := by
      rw [Finset.card_compl, hcardα]
      have : #S ≤ 2 * k := hcardα ▸ Finset.card_le_univ S
      omega
    have hprod_ge : min #S #Sᶜ * (2 * k) ≤ 2 * (#S * #Sᶜ) := by
      rcases le_total #S #Sᶜ with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; nlinarith
    have hprod_real : ((min #S #Sᶜ : ℕ) : ℝ) * n ≤ 2 * ((#S : ℝ) * (#Sᶜ : ℝ)) := by
      dsimp only [n]
      exact_mod_cast hprod_ge
    have hreal : (3 * (min #S #Sᶜ : ℕ) : ℝ) ≤ (4 * r * #(edgeCut Hr X) : ℝ) := by
      have h1 : (3 / (8 : ℝ)) * ((min #S #Sᶜ : ℕ) : ℝ) ≤
          (#S : ℝ) * (#Sᶜ : ℝ) * (3 / (4 * n)) := by
        have : ((min #S #Sᶜ : ℕ) : ℝ) * n * (3 / (8 * n)) =
            (3 / 8) * ((min #S #Sᶜ : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']
        have h2 : (2 * ((#S : ℝ) * (#Sᶜ : ℝ))) * (3 / (8 * n)) =
            (#S : ℝ) * (#Sᶜ : ℝ) * (3 / (4 * n)) := by
          field_simp [hn_pos.ne']; ring
        have h3 := mul_le_mul_of_nonneg_right hprod_real (by positivity : (0 : ℝ) ≤ 3 / (8 * n))
        linarith
      linarith
    have hnat : 3 * min #S #Sᶜ ≤ 4 * r * #(edgeCut Hr X) := by
      exact_mod_cast hreal
    rw [hScard, hSccard] at hnat
    have hr4 : 4 * r = 1024 * (Nat.log 2 (4 * k) + 3) ^ 2 := by
      dsimp only [r, L]; ring
    rw [← hr4]
    exact hnat

/-- **Connected Cut-Matching Sparsifier from Treewidth**: if `4 * k - 2 < G.treewidth` (`1 ≤ k`),
then there exists a vertex subset `C : Set V`, a connected subgraph `H₀` on `C` with
`H₀ ≤ G.induce C` (hence `IsMinor H₀ G`), and a terminal set `T₀ : Finset C` of size `2 * k`
such that `H₀` has maximum degree `≤ 512 * (Nat.log 2 (4 * k) + 3) ^ 2` and `T₀` is
`(3 / (1024 * (Nat.log 2 (4 * k) + 3) ^ 2))`-edge-well-linked in `H₀`. -/
theorem exists_connected_sparsifier_of_lt_treewidth [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (htw : 4 * k - 2 < G.treewidth) :
    ∃ (C : Set V) (H₀ : SimpleGraph C) (T₀ : Finset C),
      H₀ ≤ G.induce C ∧ H₀.Connected ∧ #T₀ = 2 * k ∧
      (∀ x : C, (H₀.neighborSet x).ncard ≤ 512 * (Nat.log 2 (4 * k) + 3) ^ 2) ∧
      ∀ [Fintype C] [DecidableEq C] [DecidableRel H₀.Adj] (X : Finset C),
        3 * min #(T₀ ∩ X) #(T₀ \ X) ≤
          1024 * (Nat.log 2 (4 * k) + 3) ^ 2 * #(edgeCut H₀ X) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨U, hUcard, hU⟩ := exists_isExternallyConnected_of_lt_treewidth (G := G)
    (s := 3 * k) (k := k) (by omega) hk (by omega)
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 2 * k ≤ #U)
  obtain ⟨H, hHG, hHdeg, hHcut⟩ :=
    exists_sparsifier_of_isExternallyConnected hk hTcard (hU.subset hTU)
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < #T)
  let comp := H.connectedComponentMk t₀
  let C : Set V := comp.supp
  let Cfin : Finset V := Finset.univ.filter fun v : V ↦ v ∈ C
  have hT_sub_C : ∀ v ∈ T, v ∈ C := by
    have hcut0 : edgeCut H Cfin = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases e with ⟨u, v⟩
      rw [mem_edgeCut] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have huC : u ∈ C := (Finset.mem_filter.mp hu).2
        have hvC : v ∈ C := by
          rw [ConnectedComponent.mem_supp_iff] at huC ⊢
          exact (ConnectedComponent.sound he.1.symm.reachable).trans huC
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩)
      · have hvC : v ∈ C := (Finset.mem_filter.mp hv).2
        have huC : u ∈ C := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.sound he.1.reachable).trans hvC
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩)
    have hbound := hHcut Cfin
    rw [hcut0, Finset.card_empty, mul_zero] at hbound
    have ht₀in : t₀ ∈ T ∩ Cfin := Finset.mem_inter.mpr
      ⟨ht₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [C, comp]⟩⟩
    have hpos : 0 < #(T ∩ Cfin) := Finset.card_pos.mpr ⟨t₀, ht₀in⟩
    have hzero : #(T \ Cfin) = 0 := by omega
    intro v hv
    by_contra hvC
    have hvmem : v ∈ T \ Cfin :=
      Finset.mem_sdiff.mpr ⟨hv, fun h ↦ hvC (Finset.mem_filter.mp h).2⟩
    have := Finset.card_pos.mpr ⟨v, hvmem⟩
    omega
  let H₀ : SimpleGraph C := H.induce C
  let T₀ : Finset C := T.attach.map ⟨fun (x : {v // v ∈ T}) ↦ (⟨x.1, hT_sub_C x.1 x.2⟩ : C),
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → V) h)⟩
  have hT₀card : #T₀ = 2 * k := by simp [T₀, hTcard]
  have hH₀conn : H₀.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨t₀, by simp [C, comp]⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have hreach : H.Reachable t₀ v := by
      have hv' : H.connectedComponentMk v = H.connectedComponentMk t₀ := by
        dsimp only [C, comp] at hv
        rwa [ConnectedComponent.mem_supp_iff] at hv
      exact ConnectedComponent.exact hv'.symm
    obtain ⟨w⟩ := hreach
    refine ⟨w.induce C fun x hx ↦ ?_⟩
    rw [ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (w.takeUntil x hx).reachable.symm
  refine ⟨C, H₀, T₀, fun _ _ h ↦ hHG h, hH₀conn, hT₀card, ?_, ?_⟩
  · intro x
    have hsub : Subtype.val '' H₀.neighborSet x ⊆ H.neighborSet x.1 := by
      rintro y ⟨⟨z, hz⟩, hzx, rfl⟩; exact hzx
    calc (H₀.neighborSet x).ncard
        = (Subtype.val '' H₀.neighborSet x).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (H.neighborSet x.1).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 512 * (Nat.log 2 (4 * k) + 3) ^ 2 := hHdeg x.1
  · intro instF instD instR X
    let Xv : Finset V := X.image Subtype.val
    have h1 : #(T₀ ∩ X) = #(T ∩ Xv) := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxT₀, hxX⟩
        simp only [T₀, Finset.mem_map, Finset.mem_attach, true_and] at hxT₀
        obtain ⟨⟨y, hyT⟩, hyx⟩ := hxT₀
        have : x.1 = y := congrArg Subtype.val hyx.symm
        exact Finset.mem_inter.mpr ⟨this ▸ hyT, Finset.mem_image.mpr ⟨x, hxX, rfl⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvT, hvXv⟩
        rcases Finset.mem_image.mp hvXv with ⟨x, hxX, rfl⟩
        refine ⟨x, Finset.mem_inter.mpr ⟨?_, hxX⟩, rfl⟩
        simp only [T₀, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨⟨x.1, hvT⟩, Subtype.ext rfl⟩
    have h2 : #(T₀ \ X) = #(T \ Xv) := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxT₀, hxX⟩
        simp only [T₀, Finset.mem_map, Finset.mem_attach, true_and] at hxT₀
        obtain ⟨⟨y, hyT⟩, hyx⟩ := hxT₀
        have : x.1 = y := congrArg Subtype.val hyx.symm
        refine Finset.mem_sdiff.mpr ⟨this ▸ hyT, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨z, hzX, hzx⟩
        exact hxX ((Subtype.ext hzx) ▸ hzX)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvT, hvXv⟩
        let x : C := ⟨v, hT_sub_C v hvT⟩
        refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, fun hxX ↦ hvXv (Finset.mem_image.mpr ⟨x, hxX, rfl⟩)⟩,
          rfl⟩
        simp only [T₀, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨⟨v, hvT⟩, rfl⟩
    have hmem (e : Sym2 V) (he : e ∈ edgeCut H Xv) :
        ∃ e₀ ∈ edgeCut H₀ X, Sym2.map Subtype.val e₀ = e := by
      rcases e with ⟨u, v⟩
      rw [mem_edgeCut] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rcases Finset.mem_image.mp hu with ⟨u', hu'X, rfl⟩
        have hvC : v ∈ C := by
          have huC : u'.1 ∈ C := u'.2
          rw [ConnectedComponent.mem_supp_iff] at huC ⊢
          exact (ConnectedComponent.sound he.1.symm.reachable).trans huC
        let v' : C := ⟨v, hvC⟩
        have hv'X : v' ∉ X := fun h ↦ hv (Finset.mem_image.mpr ⟨v', h, rfl⟩)
        exact ⟨s(u', v'), mem_edgeCut.mpr ⟨he.1, Or.inl ⟨hu'X, hv'X⟩⟩, rfl⟩
      · rcases Finset.mem_image.mp hv with ⟨v', hv'X, rfl⟩
        have huC : u ∈ C := by
          have hvC : v'.1 ∈ C := v'.2
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.sound he.1.reachable).trans hvC
        let u' : C := ⟨u, huC⟩
        have hu'X : u' ∉ X := fun h ↦ hu (Finset.mem_image.mpr ⟨u', h, rfl⟩)
        exact ⟨s(u', v'), mem_edgeCut.mpr ⟨he.1, Or.inr ⟨hv'X, hu'X⟩⟩, rfl⟩
    have hcut_eq : #(edgeCut H Xv) ≤ #(edgeCut H₀ X) := by
      refine Finset.card_le_card_of_injOn
        (fun e : Sym2 V ↦ if h : ∃ e₀ ∈ edgeCut H₀ X, Sym2.map Subtype.val e₀ = e
          then h.choose else s(⟨t₀, by simp [C, comp]⟩, ⟨t₀, by simp [C, comp]⟩)) ?_ ?_
      · intro e he
        have hex := hmem e he
        simp only [hex, ↓reduceDIte]
        exact Finset.mem_coe.mpr hex.choose_spec.1
      · intro e₁ he₁ e₂ he₂ heq
        have hex₁ := hmem e₁ he₁
        have hex₂ := hmem e₂ he₂
        simp only [hex₁, hex₂, ↓reduceDIte] at heq
        rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, heq]
    have hmain := hHcut Xv
    rw [h1, h2]
    exact hmain.trans (Nat.mul_le_mul_left _ hcut_eq)

end Sparsifier

end Papers.arxiv_2407_07051.ExcludedGrid
