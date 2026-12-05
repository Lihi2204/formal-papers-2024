module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Papers.arxiv_2411_19065.MatdotHalfHyperbolic

/-!
# Cardinality Recurrences for Half-Hyperbolic Matdot Sets

This module formalizes Proposition 8 (`main.tex` lines 617–654) of Adrián Fidalgo-Díaz and
Umberto Martínez-Peñas, *Distributed matrix multiplication with straggler tolerance over very small
fields* (`arXiv:2411.19065v1`), including the corrected generalized half-hyperbolic family
$D(F, G, \ell)$, its base-case and recursive cardinality formulas, two- and three-variable
specializations, and explicit counterexamples documenting the discrepancies in the printed formula
of Proposition 8.

## Source correspondence

* Section 4.2, Proposition 8 (`main.tex` lines 617–654): `halfHyperbolicGenSet`,
  `halfHyperbolicGenSet_self_eq`, `card_halfHyperbolicGenSet_zero`,
  `card_halfHyperbolicGenSet_one_nat`, `card_halfHyperbolicGenSet_one`,
  `card_halfHyperbolicGenSet_succ`, `card_halfHyperbolicGenSet_succ_maximal`,
  `card_halfHyperbolicGenSet_two`, `card_halfHyperbolicGenSet_three`.

## Formalization Notes

* Section 4.2, Proposition 8 (`main.tex` line 620): omitting $\mathbf{a} \le \mathbf{d}$ (and
  $2(\mathbf{d} - \mathbf{a}) < q$) from $D(F, G, \ell)$ violates $D(F, F, \ell) = D_A$ even when
  $2 d_i < q$ (`halfHyperbolicGenSetRaw_ne_halfHyperbolicSet`: $q = 7, \ell = 1, \mathbf{d} = (1),
  F = G = 1$).
* Section 4.2, Proposition 8 (`main.tex` lines 626, 639): the $\ell = 1$ formula omits the upper
  clip $\min(d_0, \cdot)$ and lower clip $\max(0, \cdot)$, failing for $q = 8, \mathbf{d} = (2),
  F = 1, G \in \{1, 5\}$ (`card_halfHyperbolicGenSet_one_unclipped_ne`).
* Section 4.2, Proposition 8 (`main.tex` line 627): for $\ell > 1$, the outer summation upper limit
  should be $d_\ell$ rather than $\lfloor (q - 1) / 2 \rfloor$ when $d_\ell < \lfloor (q - 1) / 2
  \rfloor$ (`halfHyperbolicGenSet_sum_to_half_ne_card`: $q = 8, \ell = 2, \mathbf{d} = (2, 2)$).
* Section 4.2, Proposition 8 (`main.tex` lines 627, 651): for $\ell > 1$, the lower summation index
  prints $a = 1$ instead of $a = 0$, omitting the $a = 0$ slice
  (`halfHyperbolicGenSet_sum_from_one_ne_card`: $q = 8, \ell = 3, \mathbf{d} = (3, 3, 3)$, Table 7
  Row 1).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2411_19065

private lemma ceilDiv_le_iff_le_mul' {F P D : ℕ} (hD : 1 ≤ D) :
    (F + D - 1) / D ≤ P ↔ F ≤ P * D := by
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by omega), Nat.add_one_mul]; omega

/-- The generalized half-hyperbolic set $D(F, G, \ell)$ with the implicit coordinate constraints
$a \le d$ and $2(d - a) < q$ required for $D(F, F, \ell) = \mathrm{halfHyperbolicSet}\, q\, F\, d$.
-/
def halfHyperbolicGenSet (q F G : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) :=
  (TauCeti.reducedExponents q ℓ).filter fun a ↦
    (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
    F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
    G ≤ pointFootprint q (fun i ↦ 2 * (d i - a i))

/-- Definitional formula for `halfHyperbolicGenSet`. -/
theorem halfHyperbolicGenSet_def (q F G : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    halfHyperbolicGenSet q F G d =
      (TauCeti.reducedExponents q ℓ).filter fun a ↦
        (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
        F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
        G ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := (rfl)

/-- Membership in `halfHyperbolicGenSet q F G d`. -/
@[simp, grind =]
theorem mem_halfHyperbolicGenSet_iff {q F G ℓ : ℕ} {d a : Fin ℓ → ℕ} :
    a ∈ halfHyperbolicGenSet q F G d ↔
      a ∈ TauCeti.reducedExponents q ℓ ∧
      (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧ (∀ i, 2 * (d i - a i) < q) ∧
      F ≤ pointFootprint q (fun i ↦ 2 * a i) ∧
      G ≤ pointFootprint q (fun i ↦ 2 * (d i - a i)) := by simp [halfHyperbolicGenSet]

/-- At $G = F$, `halfHyperbolicGenSet q F F d` coincides identically with `halfHyperbolicSet q F d`.
-/
theorem halfHyperbolicGenSet_self_eq (q F : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    halfHyperbolicGenSet q F F d = halfHyperbolicSet q F d := by
  ext a; rw [mem_halfHyperbolicGenSet_iff, mem_halfHyperbolicSet_iff]

/-- Under $1 \le q$ and $2 d_i < q$, membership in `halfHyperbolicGenSet q F G d` simplifies to the
two product bounds $\prod_i (q - 2 a_i) \ge F$ and $\prod_i (q - 2 d_i + 2 a_i) \ge G$ together
with $2 a_i < q$ and $a_i \le d_i$. -/
theorem mem_halfHyperbolicGenSet_iff_of_two_mul_lt {q F G ℓ : ℕ} (hq : 1 ≤ q) {d : Fin ℓ → ℕ}
    (hd : ∀ i, 2 * d i < q) {a : Fin ℓ → ℕ} :
    a ∈ halfHyperbolicGenSet q F G d ↔
      (∀ i, 2 * a i < q) ∧ (∀ i, a i ≤ d i) ∧
      F ≤ ∏ i : Fin ℓ, (q - 2 * a i) ∧
      G ≤ ∏ i : Fin ℓ, (q - 2 * d i + 2 * a i) := by
  rw [mem_halfHyperbolicGenSet_iff]
  constructor
  · rintro ⟨_, h2a, had, _, hF, hG⟩
    rw [pointFootprint_def] at hF hG
    refine ⟨h2a, had, hF, hG.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)⟩
    have := had i; have := hd i; omega
  · rintro ⟨h2a, had, hF, hG⟩
    refine ⟨TauCeti.mem_reducedExponents_iff.mpr fun i ↦ by have := h2a i; omega,
      h2a, had, fun i ↦ by have := had i; have := hd i; omega, ?_, ?_⟩
    · rw [pointFootprint_def]; exact hF
    · rw [pointFootprint_def]
      exact hG.trans_eq (Finset.prod_congr rfl fun i _ ↦ by have := had i; have := hd i; omega)

/-- The literal unguarded set displayed at `main.tex` line 620 (without $\mathbf{a} \le \mathbf{d}$
or $2(\mathbf{d} - \mathbf{a}) < q$). -/
def halfHyperbolicGenSetRaw (q F G : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) :=
  (TauCeti.reducedExponents q ℓ).filter fun a ↦
    (∀ i, 2 * a i < q) ∧
    (F : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (a i : ℤ)) ∧
    (G : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (d i : ℤ) + 2 * (a i : ℤ))

/-- Definitional formula for `halfHyperbolicGenSetRaw`. -/
theorem halfHyperbolicGenSetRaw_def (q F G : ℕ) {ℓ : ℕ} (d : Fin ℓ → ℕ) :
    halfHyperbolicGenSetRaw q F G d =
      (TauCeti.reducedExponents q ℓ).filter fun a ↦
        (∀ i, 2 * a i < q) ∧
        (F : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (a i : ℤ)) ∧
        (G : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (d i : ℤ) + 2 * (a i : ℤ)) := (rfl)

/-- Membership in `halfHyperbolicGenSetRaw q F G d`. -/
@[simp, grind =]
theorem mem_halfHyperbolicGenSetRaw_iff {q F G ℓ : ℕ} {d a : Fin ℓ → ℕ} :
    a ∈ halfHyperbolicGenSetRaw q F G d ↔
      a ∈ TauCeti.reducedExponents q ℓ ∧ (∀ i, 2 * a i < q) ∧
      (F : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (a i : ℤ)) ∧
      (G : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - 2 * (d i : ℤ) + 2 * (a i : ℤ)) := by
  simp [halfHyperbolicGenSetRaw]

/-- Zero-variable ($\ell = 0$) cardinality of `halfHyperbolicGenSet`. -/
theorem card_halfHyperbolicGenSet_zero {q F G : ℕ} (hq : 1 ≤ q) (d : Fin 0 → ℕ) :
    #(halfHyperbolicGenSet q F G d) = if F ≤ 1 ∧ G ≤ 1 then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]; refine ⟨Fin.elim0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq (fun i ↦ i.elim0)]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [h.1], by simp [h.2]⟩
    · intro a _; exact Subsingleton.elim _ _
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; rw [mem_halfHyperbolicGenSet_iff] at ha
    rcases ha with ⟨_, _, _, _, hF, hG⟩
    simp only [pointFootprint_def, Finset.univ_eq_empty, Finset.prod_empty] at hF hG
    exact h ⟨hF, hG⟩

/-- Pure-$\mathbb{N}$ one-variable ($\ell = 1$) cardinality formula for `halfHyperbolicGenSet`. -/
theorem card_halfHyperbolicGenSet_one_nat {q F G : ℕ} (hq : 1 ≤ q)
    {d : Fin 1 → ℕ} (hd : 2 * d 0 < q) :
    #(halfHyperbolicGenSet q F G d) =
      if q < F then 0
      else min (d 0) ((q - F) / 2) + 1 -
        (if G + 2 * d 0 ≤ q then 0 else (G + 2 * d 0 - q + 1) / 2) := by
  have hd_all : ∀ i : Fin 1, 2 * d i < q := fun i ↦ by rw [Fin.eq_zero i]; exact hd
  by_cases hqF : q < F
  · simp only [hqF, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd_all] at ha
    have hfp := ha.2.2.1; rw [Fin.prod_univ_one] at hfp; omega
  · simp only [hqF, ↓reduceIte]
    have hFq : F ≤ q := Nat.le_of_not_lt hqF
    let hi : ℕ := min (d 0) ((q - F) / 2)
    let lo : ℕ := if G + 2 * d 0 ≤ q then 0 else (G + 2 * d 0 - q + 1) / 2
    refine (Finset.card_bij (fun (a : Fin 1 → ℕ) _ ↦ a 0) ?_ ?_ ?_).trans
      (Nat.card_Icc lo hi)
    · intro a ha
      rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd_all] at ha
      rcases ha with ⟨_, had, hfp1, hfp2⟩
      rw [Fin.prod_univ_one] at hfp1 hfp2
      have had0 := had 0
      have h1 : a 0 ≤ (q - F) / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
      have h2 : lo ≤ a 0 := by
        dsimp only [lo]; split_ifs with hG
        · exact Nat.zero_le _
        · rw [Nat.div_le_iff_le_mul_add_pred zero_lt_two]; omega
      exact Finset.mem_Icc.mpr ⟨h2, le_min had0 h1⟩
    · intro a₁ _ a₂ _ heq; ext i; rw [Fin.eq_zero i]; exact heq
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
      have hkd : k ≤ d 0 := hk_hi.trans (min_le_left _ _)
      have hkqF : k ≤ (q - F) / 2 := hk_hi.trans (min_le_right _ _)
      have hmul : 2 * k ≤ q - F := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le zero_lt_two).mp hkqF
      have hG_le : G ≤ q - 2 * d 0 + 2 * k := by
        dsimp only [lo] at hk_lo; split_ifs at hk_lo with hG
        · omega
        · have hle : (G + 2 * d 0 - q + 1) ≤ 2 * k + 1 :=
            (Nat.div_le_iff_le_mul_add_pred zero_lt_two).mp hk_lo
          omega
      refine ⟨fun _ ↦ k, ?_, rfl⟩
      rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd_all]
      exact ⟨fun _ ↦ by omega, fun i ↦ by rw [Fin.eq_zero i]; exact hkd,
        by rw [Fin.prod_univ_one]; omega, by rw [Fin.prod_univ_one]; exact hG_le⟩

/-- **Proposition 8, base case ($\ell = 1$, clipped $\mathbb{Z}$-formula)**: for $1 \le q$,
$F, G \in \mathbb{N}$, and $2 d_0 < q$,
$|D(F, G, 1)| = \max \{0, \min(d_0, \lfloor (q - F) / 2 \rfloor) -
\max(0, \lceil (G - q + 2 d_0) / 2 \rceil) + 1\}$. -/
theorem card_halfHyperbolicGenSet_one {q F G : ℕ} (hq : 1 ≤ q)
    {d : Fin 1 → ℕ} (hd : 2 * d 0 < q) :
    #(halfHyperbolicGenSet q F G d) =
      Int.toNat (max 0 (min (d 0 : ℤ) (((q : ℤ) - (F : ℤ)) / 2) -
        max 0 (((G : ℤ) - (q : ℤ) + 2 * (d 0 : ℤ) + 1) / 2) + 1)) := by
  rw [card_halfHyperbolicGenSet_one_nat hq hd]
  split_ifs with hqF hGq
  · have hlt : ((q : ℤ) - (F : ℤ)) / 2 < 0 := by rw [Int.ediv_lt_iff_lt_mul (by decide)]; omega
    omega
  · have hsub : (q : ℤ) - (F : ℤ) = ((q - F : ℕ) : ℤ) := by omega
    have hdiv1 : (((q - F : ℕ) : ℤ) / 2) = (((q - F) / 2 : ℕ) : ℤ) := rfl
    have hlo : ((G : ℤ) - (q : ℤ) + 2 * (d 0 : ℤ) + 1) / 2 ≤ 0 := by
      rw [Int.ediv_le_iff_le_mul (by decide)]; omega
    rw [hsub, hdiv1]; omega
  · have hsub : (q : ℤ) - (F : ℤ) = ((q - F : ℕ) : ℤ) := by omega
    have hdiv1 : (((q - F : ℕ) : ℤ) / 2) = (((q - F) / 2 : ℕ) : ℤ) := rfl
    have hsubG : (G : ℤ) - (q : ℤ) + 2 * (d 0 : ℤ) + 1 = ((G + 2 * d 0 - q + 1 : ℕ) : ℤ) := by
      omega
    have hdiv2 : (((G + 2 * d 0 - q + 1 : ℕ) : ℤ) / 2) = (((G + 2 * d 0 - q + 1) / 2 : ℕ) : ℤ) :=
      rfl
    rw [hsub, hdiv1, hsubG, hdiv2]; omega

/-- **Counterexample 1 to Proposition 8 (`main.tex` lines 620–622)**: without $\mathbf{a} \le
\mathbf{d}$, `halfHyperbolicGenSetRaw 7 1 1 ![1]` has cardinality $4$, whereas Construction 5
`halfHyperbolicSet 7 1 ![1]` has cardinality $2$ (even though $2 d_0 = 2 < 7$). -/
theorem halfHyperbolicGenSetRaw_ne_halfHyperbolicSet :
    #(halfHyperbolicSet 7 1 (![1] : Fin 1 → ℕ)) = 2 ∧
      #(halfHyperbolicGenSetRaw 7 1 1 (![1] : Fin 1 → ℕ)) = 4 ∧
      halfHyperbolicGenSetRaw 7 1 1 (![1] : Fin 1 → ℕ) ≠
        halfHyperbolicSet 7 1 (![1] : Fin 1 → ℕ) := by
  have h1 : #(halfHyperbolicSet 7 1 (![1] : Fin 1 → ℕ)) = 2 := by
    rw [← halfHyperbolicGenSet_self_eq,
      card_halfHyperbolicGenSet_one_nat (by decide) (by decide)]
    decide
  have h2 : #(halfHyperbolicGenSetRaw 7 1 1 (![1] : Fin 1 → ℕ)) = 4 := by
    refine (Finset.card_bij (fun (a : Fin 1 → ℕ) _ ↦ a 0) ?_ ?_ ?_).trans
      (Finset.card_range 4)
    · intro a ha; rw [mem_halfHyperbolicGenSetRaw_iff] at ha
      have := ha.2.1 0; exact Finset.mem_range.mpr (by omega)
    · intro a₁ _ a₂ _ heq; ext i; rw [Fin.eq_zero i]; exact heq
    · intro k hk; have hk4 : k < 4 := Finset.mem_range.mp hk
      refine ⟨fun _ ↦ k, ?_, rfl⟩
      rw [mem_halfHyperbolicGenSetRaw_iff]
      refine ⟨TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ by omega,
        fun _ ↦ by omega, ?_, ?_⟩
      · rw [Fin.prod_univ_one]; dsimp; omega
      · rw [Fin.prod_univ_one]; dsimp; omega
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hcard := congrArg Finset.card heq
  rw [h2, h1] at hcard
  exact absurd hcard (by decide)

/-- **Counterexample 2 to Proposition 8 (`main.tex` line 626)**: omitting $\min(d_0, \cdot)$ and
$\max(0, \cdot)$ in the $\ell = 1$ formula fails on $q = 8, \mathbf{d} = (2)$ at both
$(F, G) = (1, 1)$ (giving $5 \neq 3$) and $(F, G) = (1, 5)$ (giving $3 \neq 2$). -/
theorem card_halfHyperbolicGenSet_one_unclipped_ne :
    let d : Fin 1 → ℕ := ![2]
    let raw (F G : ℕ) : ℕ :=
      Int.toNat (max 0 (((8 : ℤ) - (F : ℤ)) / 2 -
        (((G : ℤ) - 8 + 2 * (d 0 : ℤ) + 1) / 2) + 1))
    #(halfHyperbolicGenSet 8 1 1 d) = 3 ∧ raw 1 1 = 5 ∧
      #(halfHyperbolicGenSet 8 1 5 d) = 2 ∧ raw 1 5 = 3 := by
  intro d raw
  rw [card_halfHyperbolicGenSet_one_nat (by decide) (by decide),
    card_halfHyperbolicGenSet_one_nat (by decide) (by decide)]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **Proposition 8, recursive step (repaired, `main.tex` lines 627, 651)**: for $1 \le q$ and
$2 d_i < q$ for all $i$, partitioning $D(F, G, \ell + 1)$ by the last coordinate
$a \in \{0, \ldots, d_\ell\}$ gives the exact sum over $\ell$-dimensional slices. -/
theorem card_halfHyperbolicGenSet_succ {q F G ℓ : ℕ} (hq : 1 ≤ q)
    {d : Fin (ℓ + 1) → ℕ} (hd : ∀ i, 2 * d i < q) :
    #(halfHyperbolicGenSet q F G d) =
      ∑ a ∈ Finset.range (d (Fin.last ℓ) + 1),
        #(halfHyperbolicGenSet q
          ((F + (q - 2 * a) - 1) / (q - 2 * a))
          ((G + (q - 2 * d (Fin.last ℓ) + 2 * a) - 1) / (q - 2 * d (Fin.last ℓ) + 2 * a))
          (Fin.init d)) := by
  classical
  let dL := d (Fin.last ℓ)
  let B := Finset.range (dL + 1)
  let DF (a : ℕ) : ℕ := q - 2 * a
  let DG (a : ℕ) : ℕ := q - 2 * dL + 2 * a
  let F' (a : ℕ) : ℕ := (F + DF a - 1) / DF a
  let G' (a : ℕ) : ℕ := (G + DG a - 1) / DG a
  let fiber (a : ℕ) : Finset (Fin (ℓ + 1) → ℕ) :=
    (halfHyperbolicGenSet q (F' a) (G' a) (Fin.init d)).image (fun u ↦ Fin.snoc u a)
  have hd_init : ∀ i : Fin ℓ, 2 * Fin.init d i < q := fun i ↦ hd i.castSucc
  have hDF_pos : ∀ a ∈ B, 1 ≤ DF a := fun a ha ↦ by
    have ha_le : a ≤ dL := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have := hd (Fin.last ℓ); dsimp only [DF, dL] at *; omega
  have hDG_pos : ∀ a ∈ B, 1 ≤ DG a := fun a ha ↦ by
    have := hd (Fin.last ℓ); dsimp only [DG, dL] at *; omega
  have hbiUnion : halfHyperbolicGenSet q F G d = B.biUnion fiber := by
    ext v
    rw [Finset.mem_biUnion, mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd]
    constructor
    · rintro ⟨h2v, hvd, hFprod, hGprod⟩
      let a := v (Fin.last ℓ)
      have ha_le : a ≤ dL := hvd (Fin.last ℓ)
      have ha_mem : a ∈ B := Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)
      have hDF := hDF_pos a ha_mem
      have hDG := hDG_pos a ha_mem
      rw [Fin.prod_univ_castSucc] at hFprod hGprod
      have hv_init_F : (∏ i : Fin ℓ, (q - 2 * (Fin.init v i))) * DF a ≥ F := by
        simpa [Fin.init, DF, dL, a] using hFprod
      have hv_init_G : (∏ i : Fin ℓ, (q - 2 * Fin.init d i + 2 * Fin.init v i)) * DG a ≥ G := by
        simpa [Fin.init, DG, dL, a] using hGprod
      refine ⟨a, ha_mem, Finset.mem_image.mpr ⟨Fin.init v, ?_, Fin.snoc_init_self v⟩⟩
      rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd_init]
      exact ⟨fun i ↦ h2v i.castSucc, fun i ↦ hvd i.castSucc,
        (ceilDiv_le_iff_le_mul' hDF).mpr hv_init_F, (ceilDiv_le_iff_le_mul' hDG).mpr hv_init_G⟩
    · rintro ⟨a, ha_mem, hv⟩
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      have ha_le : a ≤ dL := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_mem)
      have hDF := hDF_pos a ha_mem
      have hDG := hDG_pos a ha_mem
      rw [mem_halfHyperbolicGenSet_iff_of_two_mul_lt hq hd_init] at hu
      rcases hu with ⟨h2u, hud, huF, huG⟩
      have h2v : ∀ i : Fin (ℓ + 1), 2 * Fin.snoc (α := fun _ ↦ ℕ) u a i < q := by
        intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]; have := hd (Fin.last ℓ); dsimp only [dL] at *; omega
        · simp only [Fin.snoc_castSucc]; exact h2u j
      have hvd : ∀ i : Fin (ℓ + 1), Fin.snoc (α := fun _ ↦ ℕ) u a i ≤ d i := by
        intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]; exact ha_le
        · simp only [Fin.snoc_castSucc]; exact hud j
      have hFprod : F ≤ ∏ i : Fin (ℓ + 1), (q - 2 * Fin.snoc (α := fun _ ↦ ℕ) u a i) := by
        rw [Fin.prod_univ_castSucc]
        have heq : (∏ i : Fin ℓ, (q - 2 * Fin.snoc (α := fun _ ↦ ℕ) u a i.castSucc)) =
            ∏ i : Fin ℓ, (q - 2 * u i) :=
          Finset.prod_congr rfl fun j _ ↦ by simp
        rw [heq, Fin.snoc_last]
        exact (ceilDiv_le_iff_le_mul' hDF).mp huF
      have hGprod :
          G ≤ ∏ i : Fin (ℓ + 1), (q - 2 * d i + 2 * Fin.snoc (α := fun _ ↦ ℕ) u a i) := by
        rw [Fin.prod_univ_castSucc]
        have heq : (∏ i : Fin ℓ,
              (q - 2 * d i.castSucc + 2 * Fin.snoc (α := fun _ ↦ ℕ) u a i.castSucc)) =
            ∏ i : Fin ℓ, (q - 2 * Fin.init d i + 2 * u i) :=
          Finset.prod_congr rfl fun j _ ↦ by simp [Fin.init]
        rw [heq, Fin.snoc_last]
        exact (ceilDiv_le_iff_le_mul' hDG).mp huG
      exact ⟨h2v, hvd, hFprod, hGprod⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ ?_
    intro u₁ u₂ heq; ext j; simpa using congrFun heq j.castSucc
  · intro a₁ _ a₂ _ hne s hs₁ hs₂ v hv
    rcases Finset.mem_image.mp (hs₁ hv) with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_image.mp (hs₂ hv) with ⟨u₂, _, hu₂⟩
    have hlast : a₁ = a₂ := by
      have h1 := congrFun hu₁ (Fin.last ℓ); have h2 := congrFun hu₂ (Fin.last ℓ)
      simp only [Fin.snoc_last] at h1 h2; exact h1.trans h2.symm
    exact absurd hlast hne

/-- When $d_\ell = \lfloor (q - 1) / 2 \rfloor$, `card_halfHyperbolicGenSet_succ` sums from $a = 0$
to $\lfloor (q - 1) / 2 \rfloor$. -/
theorem card_halfHyperbolicGenSet_succ_maximal {q F G ℓ : ℕ} (hq : 1 ≤ q)
    {d : Fin (ℓ + 1) → ℕ} (hd : ∀ i, 2 * d i < q)
    (hmax : d (Fin.last ℓ) = (q - 1) / 2) :
    #(halfHyperbolicGenSet q F G d) =
      ∑ a ∈ Finset.range ((q - 1) / 2 + 1),
        #(halfHyperbolicGenSet q
          ((F + (q - 2 * a) - 1) / (q - 2 * a))
          ((G + (q - 2 * ((q - 1) / 2) + 2 * a) - 1) / (q - 2 * ((q - 1) / 2) + 2 * a))
          (Fin.init d)) := by
  rw [card_halfHyperbolicGenSet_succ hq hd, hmax]

/-- Pure-$\mathbb{N}$ two-variable ($\ell = 2$) formula for `#(halfHyperbolicGenSet q F G d)`. -/
theorem card_halfHyperbolicGenSet_two {q F G : ℕ} (hq : 1 ≤ q)
    {d : Fin 2 → ℕ} (hd : ∀ i, 2 * d i < q) :
    #(halfHyperbolicGenSet q F G d) =
      ∑ a ∈ Finset.range (d 1 + 1),
        let F1 := (F + (q - 2 * a) - 1) / (q - 2 * a)
        let G1 := (G + (q - 2 * d 1 + 2 * a) - 1) / (q - 2 * d 1 + 2 * a)
        if q < F1 then 0
        else min (d 0) ((q - F1) / 2) + 1 -
          (if G1 + 2 * d 0 ≤ q then 0 else (G1 + 2 * d 0 - q + 1) / 2) := by
  rw [card_halfHyperbolicGenSet_succ hq hd]
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl; rw [hlast]
  exact Finset.sum_congr rfl fun a _ ↦ card_halfHyperbolicGenSet_one_nat hq (hd 0)

/-- Pure-$\mathbb{N}$ three-variable ($\ell = 3$) formula for `#(halfHyperbolicGenSet q F G d)`.
-/
theorem card_halfHyperbolicGenSet_three {q F G : ℕ} (hq : 1 ≤ q)
    {d : Fin 3 → ℕ} (hd : ∀ i, 2 * d i < q) :
    #(halfHyperbolicGenSet q F G d) =
      ∑ a ∈ Finset.range (d 2 + 1),
        let F1 := (F + (q - 2 * a) - 1) / (q - 2 * a)
        let G1 := (G + (q - 2 * d 2 + 2 * a) - 1) / (q - 2 * d 2 + 2 * a)
        ∑ b ∈ Finset.range (d 1 + 1),
          let F2 := (F1 + (q - 2 * b) - 1) / (q - 2 * b)
          let G2 := (G1 + (q - 2 * d 1 + 2 * b) - 1) / (q - 2 * d 1 + 2 * b)
          if q < F2 then 0
          else min (d 0) ((q - F2) / 2) + 1 -
            (if G2 + 2 * d 0 ≤ q then 0 else (G2 + 2 * d 0 - q + 1) / 2) := by
  rw [card_halfHyperbolicGenSet_succ hq hd]
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl; rw [hlast]
  have hd_init : ∀ i : Fin 2, 2 * Fin.init d i < q := fun i ↦ hd i.castSucc
  exact Finset.sum_congr rfl fun a _ ↦ (card_halfHyperbolicGenSet_two hq hd_init).trans rfl

/-- **Counterexample 3 to Proposition 8 (`main.tex` line 627)**: when $d_\ell < \lfloor (q - 1) / 2
\rfloor$ (here $q = 8, \ell = 2, \mathbf{d} = (2, 2), F = G = 1$), summing the last coordinate up to
$\lfloor (q - 1) / 2 \rfloor = 3$ evaluates to $12$, whereas $|D(1, 1, 2)| = 9$. -/
theorem halfHyperbolicGenSet_sum_to_half_ne_card :
    let d : Fin 2 → ℕ := ![2, 2]
    let sumToHalf : ℕ :=
      ∑ a ∈ Finset.range ((8 - 1) / 2 + 1),
        #(halfHyperbolicGenSet 8 ((1 + (8 - 2 * a) - 1) / (8 - 2 * a))
          ((1 + (8 - 2 * d 1 + 2 * a) - 1) / (8 - 2 * d 1 + 2 * a)) (Fin.init d))
    #(halfHyperbolicGenSet 8 1 1 d) = 9 ∧ sumToHalf = 12 := by
  intro d sumToHalf
  have hcard : #(halfHyperbolicGenSet 8 1 1 d) = 9 := by
    rw [card_halfHyperbolicGenSet_two (by decide) (by decide)]
    decide
  have hsplit : sumToHalf =
      ∑ a ∈ Finset.range 4,
        (if 8 < (1 + (8 - 2 * a) - 1) / (8 - 2 * a) then 0
        else min (d 0) ((8 - (1 + (8 - 2 * a) - 1) / (8 - 2 * a)) / 2) + 1 -
          (if (1 + (8 - 2 * d 1 + 2 * a) - 1) / (8 - 2 * d 1 + 2 * a) + 2 * d 0 ≤ 8 then 0
          else ((1 + (8 - 2 * d 1 + 2 * a) - 1) / (8 - 2 * d 1 + 2 * a) +
            2 * d 0 - 8 + 1) / 2)) := by
    dsimp only [sumToHalf]
    exact Finset.sum_congr rfl fun a _ ↦ card_halfHyperbolicGenSet_one_nat (by decide) (by decide)
  exact ⟨hcard, by rw [hsplit]; decide⟩

/-- **Counterexample 4 to Proposition 8 (`main.tex` lines 627, 651)**: on $q = 8, \ell = 3,
\mathbf{d} = (3, 3, 3), F = G = 1$ (Table 7, Row 1), $|D(1, 1, 3)| = 64$, whereas starting the
summation at $a = 1$ gives $48 \neq 64$. -/
theorem halfHyperbolicGenSet_sum_from_one_ne_card :
    let d : Fin 3 → ℕ := ![3, 3, 3]
    let sumFromOne : ℕ :=
      ∑ a ∈ Finset.Icc 1 ((8 - 1) / 2),
        #(halfHyperbolicGenSet 8 ((1 + (8 - 2 * a) - 1) / (8 - 2 * a))
          ((1 + (8 - 2 * d 2 + 2 * a) - 1) / (8 - 2 * d 2 + 2 * a)) (Fin.init d))
    #(halfHyperbolicGenSet 8 1 1 d) = 64 ∧ sumFromOne = 48 := by
  intro d sumFromOne
  have hcard : #(halfHyperbolicGenSet 8 1 1 d) = 64 := by
    rw [card_halfHyperbolicGenSet_three (by decide) (by decide)]
    decide
  have hsum : sumFromOne =
      ∑ a ∈ Finset.Icc 1 3,
        ∑ b ∈ Finset.range (d 1 + 1),
          let F1 := (1 + (8 - 2 * a) - 1) / (8 - 2 * a)
          let G1 := (1 + (8 - 2 * d 2 + 2 * a) - 1) / (8 - 2 * d 2 + 2 * a)
          let F2 := (F1 + (8 - 2 * b) - 1) / (8 - 2 * b)
          let G2 := (G1 + (8 - 2 * d 1 + 2 * b) - 1) / (8 - 2 * d 1 + 2 * b)
          if 8 < F2 then 0
          else min (d 0) ((8 - F2) / 2) + 1 -
            (if G2 + 2 * d 0 ≤ 8 then 0 else (G2 + 2 * d 0 - 8 + 1) / 2) := by
    dsimp only [sumFromOne]
    exact Finset.sum_congr rfl fun a _ ↦ card_halfHyperbolicGenSet_two (by decide) (by decide)
  exact ⟨hcard, by rw [hsum]; decide⟩

end Papers.arxiv_2411_19065
