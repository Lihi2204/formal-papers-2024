module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Range Sums, Excess Multisets, and Legendre Symbol Bridges over Prime Fields

Foundational definitions and basic API for Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`,
`main.tex`, Sections 1–2):

1. **Polynomial range sums**: `polyRangeSum f = ∑ x : ZMod p, (f.eval x).val`, identifying
   values in $\mathbb{F}_p$ with $\{0, 1, \dots, p-1\} \subset \mathbb{N}$, together with affine
   precomposition invariance `polyRangeSum_comp_affine` and constant evaluation `polyRangeSum_C`.
2. **Excess-value multiset $B$**: `excessMultiset f` records each $\beta \in \mathbb{F}_p$
   with $(f(\beta)).\mathrm{val} > 1$ with multiplicity $(f(\beta)).\mathrm{val} - 1$, together
   with `count_excessMultiset`, `mem_excessMultiset`, `not_mem_excessMultiset_of_eval_eq_zero`, and
   `card_excessMultiset_eq_card_roots`.
3. **Legendre symbol bridges**: direct bridges between `legendreSym p ((a : ZMod p).val : ℤ)` and
   `quadraticChar (ZMod p) a`, vanishing first moments `sum_legendreSym_sub_eq_zero`, and
   correlation identities `sum_legendreSym_sub_mul_sub` (via
   `FiniteField.sum_quadraticChar_sub_mul_sub`) and `sum_legendreSym_sub_sq`.

## Main declarations

- `polyRangeSum`, `polyRangeSum_def`, `polyRangeSum_C`, `polyRangeSum_one`,
  `polyRangeSum_comp_affine`.
- `excessMultiset`, `excessMultiset_def`, `count_excessMultiset`, `mem_excessMultiset`,
  `not_mem_excessMultiset_of_eval_eq_zero`, `card_nonroot_add_card_excessMultiset`,
  `card_excessMultiset_eq_card_roots`, `sum_val_mul_eq_sub_roots_add_excessMultiset`,
  `map_sum_excessMultiset_eq_sum_count`.
- `legendreSym_val_eq_quadraticChar`, `legendreSym_sub_val_eq_quadraticChar`,
  `legendreSym_intCast_sub_eq`, `sum_legendreSym_sub_eq_zero`, `sum_legendreSym_sub_mul_sub`,
  `sum_legendreSym_sub_sq`.

## Source correspondence

- `main.tex` (Sections 1–2, lines 148–178, 298–304):
  `polyRangeSum`, `excessMultiset`, and Legendre symbol conventions.
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2409_03413

section RangeSum

variable {p : ℕ} [Fact p.Prime]

/-- The **range sum** of a polynomial `f : Polynomial (ZMod p)`, obtained by identifying each
residue class `f.eval x : ZMod p` with its canonical representative `(f.eval x).val < p` in
`ℕ` and summing over `x : ZMod p`. -/
def polyRangeSum (f : Polynomial (ZMod p)) : ℕ :=
  ∑ x : ZMod p, (f.eval x).val

/-- Definitional unfolding of `polyRangeSum`. -/
theorem polyRangeSum_def (f : Polynomial (ZMod p)) :
    polyRangeSum f = ∑ x : ZMod p, (f.eval x).val := rfl

/-- The range sum of a constant polynomial `C a` is `p * a.val`. -/
@[simp, grind =]
theorem polyRangeSum_C (a : ZMod p) :
    polyRangeSum (C a) = p * a.val := by
  rw [polyRangeSum_def]
  simp only [eval_C, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- The constant polynomial `1 : Polynomial (ZMod p)` has range sum `p`. -/
@[simp]
theorem polyRangeSum_one :
    polyRangeSum (1 : Polynomial (ZMod p)) = p := by
  have h1 : (1 : Polynomial (ZMod p)) = C 1 := map_one C
  rw [h1, polyRangeSum_C, ZMod.val_one, mul_one]

/-- The range sum is invariant under invertible affine changes of variable `x ↦ a * x + b`
(`a ≠ 0`). -/
theorem polyRangeSum_comp_affine (f : Polynomial (ZMod p)) {a : ZMod p} (ha : a ≠ 0)
    (b : ZMod p) :
    polyRangeSum (f.comp (C a * X + C b)) = polyRangeSum f := by
  rw [polyRangeSum_def, polyRangeSum_def]
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  rw [← Equiv.sum_comp e (fun y : ZMod p ↦ (f.eval y).val)]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [e, Equiv.trans_apply, Equiv.coe_addRight, Equiv.mulLeft₀_apply, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]

end RangeSum

section ExcessMultiset

variable {p : ℕ} [Fact p.Prime]

/-- The **excess-value multiset** `B` of a polynomial `f : Polynomial (ZMod p)`: each
`β : ZMod p` with `(f.eval β).val > 1` appears with multiplicity `(f.eval β).val - 1`, and all
other elements have multiplicity `0`. -/
def excessMultiset (f : Polynomial (ZMod p)) : Multiset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).val.bind fun x ↦ Multiset.replicate ((f.eval x).val - 1) x

/-- Definitional unfolding of `excessMultiset`. -/
theorem excessMultiset_def (f : Polynomial (ZMod p)) :
    excessMultiset f =
      (Finset.univ : Finset (ZMod p)).val.bind fun x ↦ Multiset.replicate ((f.eval x).val - 1) x :=
  rfl

/-- Multiplicity of `β : ZMod p` in `excessMultiset f` is `(f.eval β).val - 1`. -/
@[simp, grind =]
theorem count_excessMultiset (f : Polynomial (ZMod p)) (β : ZMod p) :
    (excessMultiset f).count β = (f.eval β).val - 1 := by
  rw [excessMultiset_def, Multiset.count_bind]
  have hterm : ∀ x : ZMod p,
      (Multiset.replicate ((f.eval x).val - 1) x).count β =
        if x = β then (f.eval β).val - 1 else 0 := fun x ↦ by
    rw [Multiset.count_replicate]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hmap : Multiset.map (fun x ↦ (Multiset.replicate ((f.eval x).val - 1) x).count β)
      (Finset.univ : Finset (ZMod p)).val =
      Multiset.map (fun x ↦ if x = β then (f.eval β).val - 1 else 0)
        (Finset.univ : Finset (ZMod p)).val :=
    Multiset.map_congr rfl fun x _ ↦ hterm x
  change (Multiset.map (fun x ↦ (Multiset.replicate ((f.eval x).val - 1) x).count β)
    (Finset.univ : Finset (ZMod p)).val).sum = _
  rw [hmap]
  change ∑ x : ZMod p, (if x = β then (f.eval β).val - 1 else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Membership in `excessMultiset f`: `β ∈ excessMultiset f ↔ 1 < (f.eval β).val`. -/
@[simp, grind =]
theorem mem_excessMultiset {f : Polynomial (ZMod p)} {β : ZMod p} :
    β ∈ excessMultiset f ↔ 1 < (f.eval β).val := by
  rw [← Multiset.count_pos, count_excessMultiset]
  omega

/-- No root of `f` belongs to `excessMultiset f`. -/
theorem not_mem_excessMultiset_of_eval_eq_zero {f : Polynomial (ZMod p)} {α : ZMod p}
    (hα : f.eval α = 0) : α ∉ excessMultiset f := by
  rw [mem_excessMultiset, hα, ZMod.val_zero]
  omega

/-- Cardinality of `excessMultiset f` equals `∑ x, ((f.eval x).val - 1)`. -/
theorem card_excessMultiset (f : Polynomial (ZMod p)) :
    (excessMultiset f).card = ∑ x : ZMod p, ((f.eval x).val - 1) := by
  rw [excessMultiset_def, Multiset.card_bind]
  simp only [Function.comp_apply, Multiset.card_replicate]
  rfl

/-- Range sum decomposition: `polyRangeSum f` equals the number of non-roots of `f` in `ZMod p`
plus `(excessMultiset f).card`. -/
theorem card_nonroot_add_card_excessMultiset (f : Polynomial (ZMod p)) :
    (Finset.univ.filter fun x : ZMod p ↦ f.eval x ≠ 0).card + (excessMultiset f).card =
      polyRangeSum f := by
  rw [card_excessMultiset, polyRangeSum_def]
  have h1 : (Finset.univ.filter fun x : ZMod p ↦ f.eval x ≠ 0).card =
      ∑ x : ZMod p, if f.eval x ≠ 0 then 1 else 0 := by
    simp [Finset.card_filter]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f.eval x = 0
  · simp [hx]
  · have hpos : 0 < (f.eval x).val := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hx (by rw [← ZMod.natCast_zmod_val (f.eval x), h0, Nat.cast_zero])
    simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    omega

/-- If `polyRangeSum f = p`, then `(excessMultiset f).card` equals the number of distinct roots
of `f` in `ZMod p`. -/
theorem card_excessMultiset_eq_card_roots {f : Polynomial (ZMod p)} (hsum : polyRangeSum f = p) :
    (excessMultiset f).card = (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0).card := by
  have hpart : (Finset.univ.filter fun x : ZMod p ↦ f.eval x ≠ 0).card +
      (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0).card = p := by
    have hdisj : Disjoint (Finset.univ.filter fun x : ZMod p ↦ f.eval x ≠ 0)
        (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : (Finset.univ.filter fun x : ZMod p ↦ f.eval x ≠ 0) ∪
        (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0) = Finset.univ := by
      ext x
      by_cases hx : f.eval x = 0 <;> simp [hx]
    rw [huniv, Finset.card_univ, ZMod.card]
  have hdec := card_nonroot_add_card_excessMultiset f
  omega

/-- Exact weighted-sum decomposition: for any `g : ZMod p → ℤ`,
`∑ x, (f.eval x).val * g x = ∑ x, g x - ∑ α with f(α)=0, g α + ((excessMultiset f).map g).sum`. -/
theorem sum_val_mul_eq_sub_roots_add_excessMultiset (f : Polynomial (ZMod p)) (g : ZMod p → ℤ) :
    ∑ x : ZMod p, ((f.eval x).val : ℤ) * g x =
      (∑ x : ZMod p, g x) -
        (∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0), g α) +
        ((excessMultiset f).map g).sum := by
  have hbind : (excessMultiset f).map g =
      (Finset.univ : Finset (ZMod p)).val.bind fun x ↦
        Multiset.replicate ((f.eval x).val - 1) (g x) := by
    rw [excessMultiset_def, Multiset.map_bind]
    congr 1
    ext x
    simp
  have hex : ((excessMultiset f).map g).sum =
      ∑ x : ZMod p, (((f.eval x).val - 1 : ℕ) : ℤ) * g x := by
    rw [hbind, Multiset.sum_bind]
    simp only [Multiset.sum_replicate]
    rfl
  rw [hex]
  have hroots : ∑ α ∈ Finset.univ.filter (fun x : ZMod p ↦ f.eval x = 0), g α =
      ∑ x : ZMod p, if f.eval x = 0 then g x else 0 := by
    rw [Finset.sum_filter]
  rw [hroots, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f.eval x = 0
  · simp [hx]
  · have hpos : 0 < (f.eval x).val := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hx (by rw [← ZMod.natCast_zmod_val (f.eval x), h0, Nat.cast_zero])
    simp only [hx, ↓reduceIte, neg_zero, add_zero]
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring

/-- Multiplicity-sum formula over `excessMultiset f` in terms of `Multiset.count`. -/
theorem map_sum_excessMultiset_eq_sum_count (f : Polynomial (ZMod p)) (g : ZMod p → ℤ) :
    ((excessMultiset f).map g).sum =
      ∑ β ∈ (excessMultiset f).toFinset, ((excessMultiset f).count β : ℤ) * g β := by
  have hbind : (excessMultiset f).map g =
      (Finset.univ : Finset (ZMod p)).val.bind fun x ↦
        Multiset.replicate ((f.eval x).val - 1) (g x) := by
    rw [excessMultiset_def, Multiset.map_bind]
    congr 1
    ext x
    simp
  have hex : ((excessMultiset f).map g).sum =
      ∑ x : ZMod p, ((excessMultiset f).count x : ℤ) * g x := by
    rw [hbind, Multiset.sum_bind]
    simp only [Multiset.sum_replicate, count_excessMultiset]
    rfl
  rw [hex, ← Finset.sum_subset (Finset.subset_univ (excessMultiset f).toFinset)]
  intro x _ hx
  have hc0 : (excessMultiset f).count x = 0 :=
    Multiset.count_eq_zero.mpr (fun hmem ↦ hx (Multiset.mem_toFinset.mpr hmem))
  rw [hc0, Int.ofNat_zero, zero_mul]

end ExcessMultiset

section LegendreBridge

variable {p : ℕ} [Fact p.Prime]

/-- Bridge between `legendreSym p (a.val : ℤ)` and `quadraticChar (ZMod p) a`. -/
theorem legendreSym_val_eq_quadraticChar (a : ZMod p) :
    legendreSym p (a.val : ℤ) = quadraticChar (ZMod p) a := by
  simp [legendreSym]

/-- Bridge between `legendreSym p ((a - b).val : ℤ)` and `quadraticChar (ZMod p) (a - b)`. -/
theorem legendreSym_sub_val_eq_quadraticChar (a b : ZMod p) :
    legendreSym p ((a - b : ZMod p).val : ℤ) = quadraticChar (ZMod p) (a - b) := by
  simp [legendreSym]

/-- Integer subtraction casts cleanly to `ZMod p` under `legendreSym p`. -/
theorem legendreSym_intCast_sub_eq (a b : ZMod p) :
    legendreSym p ((a.val : ℤ) - (b.val : ℤ)) = legendreSym p ((a - b : ZMod p).val : ℤ) := by
  simp [legendreSym]

/-- In odd prime characteristic `p ≠ 2`, the shifted Legendre sum `∑ γ, (a - γ | p)` vanishes. -/
theorem sum_legendreSym_sub_eq_zero (hp : p ≠ 2) (a : ZMod p) :
    ∑ γ : ZMod p, legendreSym p ((a - γ : ZMod p).val : ℤ) = 0 := by
  simp_rw [legendreSym_sub_val_eq_quadraticChar]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hcomp : ∑ γ : ZMod p, quadraticChar (ZMod p) (a - γ) =
      ∑ u : ZMod p, quadraticChar (ZMod p) u :=
    Equiv.sum_comp (Equiv.subLeft a) (fun u : ZMod p ↦ quadraticChar (ZMod p) u)
  rw [hcomp]
  exact quadraticChar_sum_zero hchar

/-- In odd prime characteristic `p ≠ 2`, for distinct `a ≠ b : ZMod p`,
`∑ γ, (a - γ | p) * (b - γ | p) = -1` (via `FiniteField.sum_quadraticChar_sub_mul_sub`). -/
theorem sum_legendreSym_sub_mul_sub (hp : p ≠ 2) {a b : ZMod p} (hab : a ≠ b) :
    ∑ γ : ZMod p,
        legendreSym p ((a - γ : ZMod p).val : ℤ) * legendreSym p ((b - γ : ZMod p).val : ℤ) =
      -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hreal := FiniteField.sum_quadraticChar_sub_mul_sub (F := ZMod p) hchar hab
  have hint : ∑ γ : ZMod p,
      quadraticChar (ZMod p) (a - γ) * quadraticChar (ZMod p) (b - γ) = -1 := by
    exact_mod_cast hreal
  simpa only [legendreSym_sub_val_eq_quadraticChar] using hint

/-- For any `a : ZMod p`, `∑ γ, (a - γ | p) ^ 2 = p - 1`. -/
theorem sum_legendreSym_sub_sq (a : ZMod p) :
    ∑ γ : ZMod p, legendreSym p ((a - γ : ZMod p).val : ℤ) ^ 2 = (p : ℤ) - 1 := by
  have hterm : ∀ γ : ZMod p,
      legendreSym p ((a - γ : ZMod p).val : ℤ) ^ 2 = if γ = a then (0 : ℤ) else 1 := fun γ ↦ by
    by_cases hγ : γ = a
    · subst hγ; simp
    · have hne : (((a - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        simpa [sub_eq_zero] using Ne.symm hγ
      rw [ite_eq_right_iff.mpr (fun h ↦ (hγ h).elim)]
      exact legendreSym.sq_one p hne
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_zero, zero_add]
  have hfilter_ne : (Finset.univ.filter fun γ : ZMod p ↦ ¬ (γ = a)).card = p - 1 := by
    have hcard : (Finset.univ.filter fun γ : ZMod p ↦ ¬ (γ = a)).card =
        (Finset.univ.erase a).card := by
      congr 1; ext γ; simp [ne_comm]
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]
  rw [hfilter_ne, nsmul_eq_mul, mul_one,
    Int.ofNat_sub (Fact.out : p.Prime).pos, Int.ofNat_one]

end LegendreBridge

section Benchmarks

private lemma sum_val_cube_add_one_seven :
    ∑ x : ZMod 7, (x ^ 3 + 1).val = 7 := by
  decide

private lemma card_roots_cube_add_one_seven :
    (Finset.univ.filter fun x : ZMod 7 ↦ x ^ 3 + 1 = 0).card = 3 := by
  decide

private lemma sum_val_four_three_seven :
    ∑ x : ZMod 7, (4 * (x ^ 3 + 1)).val = 7 ∧
      ∑ x : ZMod 7, (3 * (x ^ 3 + 1)).val = 21 := by
  decide

/-- Concrete benchmark on `ZMod 7`: `x ^ 3 + 1` has range sum `7` and `excessMultiset` of
cardinality `3` (matching its `3` roots). -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    polyRangeSum (X ^ 3 + 1 : Polynomial (ZMod 7)) = 7 ∧
      (excessMultiset (X ^ 3 + 1 : Polynomial (ZMod 7))).card = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsum : polyRangeSum (X ^ 3 + 1 : Polynomial (ZMod 7)) = 7 := by
    rw [polyRangeSum_def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    exact sum_val_cube_add_one_seven
  refine ⟨hsum, ?_⟩
  rw [card_excessMultiset_eq_card_roots hsum]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  exact card_roots_cube_add_one_seven

/-- Concrete benchmark on `ZMod 7`: `4 * (X ^ 3 + 1)` has range sum `7`, while `3 * (X ^ 3 + 1)`
does not (`polyRangeSum = 21 ≠ 7`). -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    polyRangeSum (C (4 : ZMod 7) * (X ^ 3 + 1)) = 7 ∧
      polyRangeSum (C (3 : ZMod 7) * (X ^ 3 + 1)) = 21 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simp only [polyRangeSum_def, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
  exact sum_val_four_three_seven

end Benchmarks

end Papers.arxiv_2409_03413
