module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.GrassmannianCycle
public import Papers.arxiv_2408_01211.TwiceGrassmannian

import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Grassmannian Cycle Enumeration and Two-Cycle Composition

Formalization of Lemmas `lem:Np` and `lem:existence_composition`, together with the composition
example in Section 3.2 of Stijn Cambie and Jun Yan, *Descents and inversions in powers of
permutations* (`arXiv:2408.01211v2`, lines 423–456).

## Main declarations

* `Papers.«arxiv-2408.01211».grassmannianCycleCount_eq_rat` (`\label{lem:Np}`): Möbius-inversion
  formula for the number $N_n$ of Grassmannian $n$-cycles, plus its prime specialization
  `grassmannianCycleCount_prime_eq` and `grassmannianCycleCount_prime_rat_eq`.
* `Papers.«arxiv-2408.01211».grassmannian_no_fixedPoints_iff`: equivalence between
  $\pi(0) \neq 0 \land \pi(n - 1) \neq n - 1$ and fixed-point-freeness for Grassmannian
  permutations.
* `Papers.«arxiv-2408.01211».IsOrderShuffle`: order-preserving shuffle
  $e : \mathrm{Fin}\ r \oplus \mathrm{Fin}\ s \simeq \mathrm{Fin}\ (r + s)$.
* `Papers.«arxiv-2408.01211».exists_grassmannian_shuffle`,
  `Papers.«arxiv-2408.01211».exists_grassmannian_partition` (`\label{lem:existence_composition}`):
  existence of a Grassmannian composition of two fixed-point-free Grassmannian permutations via
  adjacent swap termination.
* `Papers.«arxiv-2408.01211».example_composition_three_five`: concrete verification for
  $\alpha = 231 \in \mathfrak{S}_3$ and $\beta = 25134 \in \mathfrak{S}_5$ giving
  $\pi = 34581267 \in \mathfrak{S}_8$.

## Source correspondence

- `main.tex` (`arXiv:2408.01211v2`, lines 423–456):
  - `\label{lem:Np}` (lines 423–427): `grassmannianCycleCount_eq_rat`,
    `grassmannianCycleCount_prime_eq`, `grassmannianCycleCount_prime_rat_eq`.
  - `\label{lem:existence_composition}` (lines 440–452): `IsOrderShuffle`,
    `exists_grassmannian_shuffle`, `exists_grassmannian_partition`.
  - Example (lines 454–456): `example_composition_three_five`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm

/-! ### Grassmannian cycle enumeration (`\label{lem:Np}`) -/

/-- **Lemma (`\label{lem:Np}`)**: for $n \ge 1$, the number $N_n$ of Grassmannian $n$-cycles equals
$\frac{1}{n} \sum_{d \mid n,\, d \neq n} \mu(d)(2^{n/d} - 2)$. -/
theorem grassmannianCycleCount_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (grassmannianCycleCount n : ℚ) =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors.erase n,
        (ArithmeticFunction.moebius d : ℚ) * ((2 : ℚ) ^ (n / d) - 2) :=
  Perm.grassmannianCycleCount_eq_rat hn

/-- **Lemma (`\label{lem:Np}`, prime case in $\mathbb{N}$)**: for a prime $p$,
$N_p = (2^p - 2) / p$. -/
theorem grassmannianCycleCount_prime_eq {p : ℕ} (hp : p.Prime) :
    grassmannianCycleCount p = (2 ^ p - 2) / p :=
  Perm.grassmannianCycleCount_prime hp

/-- **Lemma (`\label{lem:Np}`, prime case in $\mathbb{Q}$)**: for a prime $p$,
$N_p = \frac{1}{p}(2^p - 2)$. -/
theorem grassmannianCycleCount_prime_rat_eq {p : ℕ} (hp : p.Prime) :
    (grassmannianCycleCount p : ℚ) = (1 / (p : ℚ)) * ((2 : ℚ) ^ p - 2) :=
  Perm.grassmannianCycleCount_prime_rat hp

/-! ### Fixed-point-freeness and order-preserving shuffles -/

/-- A Grassmannian permutation `π : Perm (Fin n)` (`π.descentCount ≤ 1`) satisfies `π(0) ≠ 0` and
`π(n - 1) ≠ n - 1` (for `0 < n`) if and only if it has no fixed points. -/
theorem grassmannian_no_fixedPoints_iff {n : ℕ} {π : Perm (Fin n)} (hπ : π.descentCount ≤ 1) :
    ((∀ h : 0 < n, π ⟨0, h⟩ ≠ ⟨0, h⟩) ∧
      (∀ h : 0 < n, π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≠
        ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩)) ↔
      ∀ x : Fin n, π x ≠ x := by
  refine ⟨fun ⟨h0, hlast⟩ x ↦ ?_, fun hfp ↦ ⟨fun h ↦ hfp _, fun h ↦ hfp _⟩⟩
  rcases n with _ | _ | m
  · exact Fin.elim0 x
  · exact absurd (Fin.ext (by have := (π 0).isLt; omega)) (h0 Nat.one_pos)
  · have h0' : π 0 ≠ 0 := h0 (Nat.succ_pos _)
    have hlast' : π (Fin.last (m + 1)) ≠ Fin.last (m + 1) := hlast (Nat.succ_pos _)
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne hπ h0' hlast'
    have hpos : (0 : Fin (m + 2)) < Fin.last (m + 1) := Fin.lt_def.mpr (Nat.succ_pos _)
    have hL := strictMono_le_of_descentCount_le_one hπ (by rw [hi, hi']; exact hpos)
    have hR := strictMono_ge_of_descentCount_le_one hπ (by rw [hi, hi']; exact hpos)
    rcases le_or_gt x i.castSucc with hxL | hxR
    · have hgt : ∀ y ≤ i.castSucc, y.val < (π y).val := by
        intro y hy
        induction y using Fin.induction with
        | zero => exact Fin.pos_of_ne_zero h0'
        | succ y ih =>
          have hy' : y.castSucc ≤ i.castSucc := le_trans (Fin.castSucc_le_succ y) hy
          have hlt := Fin.lt_def.mp (hL hy' hy (Fin.castSucc_lt_succ (i := y)))
          have hih : y.val < (π y.castSucc).val := ih hy'
          change y.val + 1 < (π y.succ).val
          omega
      exact Fin.ne_of_gt (Fin.lt_def.mpr (hgt x hxL))
    · have hxR' : i.succ ≤ x := Fin.castSucc_lt_iff_succ_le.mp hxR
      have hlt : ∀ y, i.succ ≤ y → (π y).val < y.val := by
        intro y hy
        induction y using Fin.reverseInduction with
        | last =>
          exact lt_of_le_of_ne (Fin.is_le _) fun h ↦ hlast' (Fin.ext h)
        | cast y ih =>
          have hy' : i.succ ≤ y.succ := le_trans hy (Fin.castSucc_le_succ y)
          have hlt' := Fin.lt_def.mp (hR hy hy' (Fin.castSucc_lt_succ (i := y)))
          have hih : (π y.succ).val < y.val + 1 := ih hy'
          change (π y.castSucc).val < y.val
          omega
      exact Fin.ne_of_lt (Fin.lt_def.mpr (hlt x hxR'))

/-- An equivalence `e : Fin r ⊕ Fin s ≃ Fin (r + s)` is an order-preserving shuffle if it is
strictly increasing on both summands. -/
def IsOrderShuffle {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) : Prop :=
  StrictMono (e ∘ Sum.inl) ∧ StrictMono (e ∘ Sum.inr)

/-- Definitional unfolding of `IsOrderShuffle`. -/
@[simp]
theorem isOrderShuffle_iff {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) :
    IsOrderShuffle e ↔ StrictMono (e ∘ Sum.inl) ∧ StrictMono (e ∘ Sum.inr) :=
  Iff.rfl

/-- Swapping the two summands of an order-preserving shuffle on `Fin r ⊕ Fin r` yields another
order-preserving shuffle. -/
theorem IsOrderShuffle.sumComm {r : ℕ} {e : Fin r ⊕ Fin r ≃ Fin (r + r)}
    (he : IsOrderShuffle e) : IsOrderShuffle ((Equiv.sumComm (Fin r) (Fin r)).trans e) :=
  ⟨he.2, he.1⟩

/-! ### Existence of Grassmannian cycle composition (`\label{lem:existence_composition}`) -/

private def inPartOne (r s t m : ℕ) : Fin r ⊕ Fin s → Bool
  | Sum.inl i => decide (i.val ≤ t)
  | Sum.inr j => decide (j.val ≤ m)

private lemma strictMono_f_within_part {r s : ℕ} {α : Perm (Fin (r + 1))} {β : Perm (Fin (s + 1))}
    (hα : α.descentCount ≤ 1) (hβ : β.descentCount ≤ 1)
    {t : Fin r} (ht : α t.castSucc = Fin.last r) (ht' : α t.succ = 0)
    {m : Fin s} (hm : β m.castSucc = Fin.last s) (hm' : β m.succ = 0) :
    (∀ ⦃i₁ i₂ : Fin (r + 1)⦄,
      inPartOne (r + 1) (s + 1) t.val m.val (Sum.inl i₁) =
        inPartOne (r + 1) (s + 1) t.val m.val (Sum.inl i₂) →
      i₁ < i₂ → α i₁ < α i₂) ∧
    (∀ ⦃j₁ j₂ : Fin (s + 1)⦄,
      inPartOne (r + 1) (s + 1) t.val m.val (Sum.inr j₁) =
        inPartOne (r + 1) (s + 1) t.val m.val (Sum.inr j₂) →
      j₁ < j₂ → β j₁ < β j₂) := by
  have hposr : (0 : Fin (r + 1)) < Fin.last r := Fin.lt_def.mpr t.pos
  have hposs : (0 : Fin (s + 1)) < Fin.last s := Fin.lt_def.mpr m.pos
  have hαL := strictMono_le_of_descentCount_le_one hα (by rw [ht, ht']; exact hposr)
  have hαR := strictMono_ge_of_descentCount_le_one hα (by rw [ht, ht']; exact hposr)
  have hβL := strictMono_le_of_descentCount_le_one hβ (by rw [hm, hm']; exact hposs)
  have hβR := strictMono_ge_of_descentCount_le_one hβ (by rw [hm, hm']; exact hposs)
  refine ⟨fun i₁ i₂ hpart hlt ↦ ?_, fun j₁ j₂ hpart hlt ↦ ?_⟩
  · simp only [inPartOne, decide_eq_decide] at hpart
    by_cases hi₁ : i₁.val ≤ t.val
    · exact hαL (Fin.le_def.mpr hi₁) (Fin.le_def.mpr (hpart.mp hi₁)) hlt
    · have hi₂ : ¬ i₂.val ≤ t.val := fun h ↦ hi₁ (hpart.mpr h)
      exact hαR (Fin.castSucc_lt_iff_succ_le.mp (Fin.lt_def.mpr (by dsimp; omega)))
        (Fin.castSucc_lt_iff_succ_le.mp (Fin.lt_def.mpr (by dsimp; omega))) hlt
  · simp only [inPartOne, decide_eq_decide] at hpart
    by_cases hj₁ : j₁.val ≤ m.val
    · exact hβL (Fin.le_def.mpr hj₁) (Fin.le_def.mpr (hpart.mp hj₁)) hlt
    · have hj₂ : ¬ j₂.val ≤ m.val := fun h ↦ hj₁ (hpart.mpr h)
      exact hβR (Fin.castSucc_lt_iff_succ_le.mp (Fin.lt_def.mpr (by dsimp; omega)))
        (Fin.castSucc_lt_iff_succ_le.mp (Fin.lt_def.mpr (by dsimp; omega))) hlt

private def initialShuffle (r s t m : ℕ) (ht : t < r) (hm : m < s) :
    Fin r ⊕ Fin s ≃ Fin (r + s) where
  toFun
    | Sum.inl i =>
      if hi : i.val ≤ t then ⟨i.val, by omega⟩
      else ⟨i.val + (m + 1), by omega⟩
    | Sum.inr j =>
      if hj : j.val ≤ m then ⟨(t + 1) + j.val, by omega⟩
      else ⟨r + j.val, by omega⟩
  invFun k :=
    if hk1 : k.val < t + 1 then Sum.inl ⟨k.val, by omega⟩
    else if hk2 : k.val < t + m + 2 then Sum.inr ⟨k.val - (t + 1), by omega⟩
    else if hk3 : k.val < r + m + 1 then Sum.inl ⟨k.val - (m + 1), by omega⟩
    else Sum.inr ⟨k.val - r, by omega⟩
  left_inv x := by
    rcases x with i | j <;> simp only []
    · by_cases hi : i.val ≤ t
      · simp [hi, Nat.lt_succ_of_le hi]
      · simp only [hi, ↓reduceDIte]
        have h1 : ¬ i.val + (m + 1) < t + 1 := by omega
        have h2 : ¬ i.val + (m + 1) < t + m + 2 := by omega
        have h3 : i.val + (m + 1) < r + m + 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte, Sum.inl.injEq]
        ext; simp
    · by_cases hj : j.val ≤ m
      · simp only [hj, ↓reduceDIte]
        have h1 : ¬ (t + 1) + j.val < t + 1 := by omega
        have h2 : (t + 1) + j.val < t + m + 2 := by omega
        simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq]
        ext; simp
      · simp only [hj, ↓reduceDIte]
        have h1 : ¬ r + j.val < t + 1 := by omega
        have h2 : ¬ r + j.val < t + m + 2 := by omega
        have h3 : ¬ r + j.val < r + m + 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte, Sum.inr.injEq]
        ext; simp
  right_inv k := by
    simp only []
    split_ifs with h1 h2 h3
    · simp [Nat.lt_succ_iff.mp h1]
    · have hj : k.val - (t + 1) ≤ m := by omega
      ext; simp [hj]; omega
    · have hi : ¬ k.val - (m + 1) ≤ t := by omega
      ext; simp [hi]; omega
    · have hj : ¬ k.val - r ≤ m := by omega
      ext; simp [hj]; omega

private lemma initialShuffle_isOrderShuffle {r s t m : ℕ} (ht : t < r) (hm : m < s) :
    IsOrderShuffle (initialShuffle r s t m ht hm) := by
  refine ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
  · simp only [Function.comp_apply, initialShuffle, Equiv.coe_fn_mk, Fin.lt_def]
    have := Fin.lt_def.mp hlt
    split_ifs <;> dsimp only <;> omega
  · simp only [Function.comp_apply, initialShuffle, Equiv.coe_fn_mk, Fin.lt_def]
    have := Fin.lt_def.mp hlt
    split_ifs <;> dsimp only <;> omega

private lemma initialShuffle_partOne_lt_partTwo {r s t m : ℕ} (ht : t < r) (hm : m < s)
    {x y : Fin r ⊕ Fin s} (hx : inPartOne r s t m x = true)
    (hy : inPartOne r s t m y = false) :
    initialShuffle r s t m ht hm x < initialShuffle r s t m ht hm y := by
  rcases x with i | j <;> rcases y with i' | j' <;>
    simp only [inPartOne, decide_eq_true_eq, decide_eq_false_iff_not] at hx hy <;>
    simp only [initialShuffle, Equiv.coe_fn_mk, Fin.lt_def, hx, hy, ↓reduceDIte] <;> omega

private lemma initialShuffle_inv {r s t m : ℕ} (ht : t < r) (hm : m < s)
    {i : Fin r} {j : Fin s}
    (hpart : inPartOne r s t m (Sum.inl i) = inPartOne r s t m (Sum.inr j)) :
    ¬ initialShuffle r s t m ht hm (Sum.inr j) < initialShuffle r s t m ht hm (Sum.inl i) := by
  simp only [inPartOne, decide_eq_decide] at hpart
  simp only [initialShuffle, Equiv.coe_fn_mk, Fin.lt_def, not_lt]
  split_ifs <;> dsimp only <;> omega

private lemma swap_fin_val {N k : ℕ} (hk : k + 1 < N) (z : Fin N) :
    (Equiv.swap (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N) ⟨k + 1, hk⟩ z).val =
      if z.val = k then k + 1 else if z.val = k + 1 then k else z.val := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

private def ValidComposeState {r s : ℕ} (t m : ℕ) (f : Fin r ⊕ Fin s → Fin r ⊕ Fin s)
    (e : Fin r ⊕ Fin s ≃ Fin (r + s)) : Prop :=
  IsOrderShuffle e ∧
  (∀ x y : Fin r ⊕ Fin s, inPartOne r s t m x = true → inPartOne r s t m y = false → e x < e y) ∧
  (∀ (i : Fin r) (j : Fin s),
    inPartOne r s t m (Sum.inl i) = inPartOne r s t m (Sum.inr j) →
    e (Sum.inr j) < e (Sum.inl i) → e (f (Sum.inr j)) < e (f (Sum.inl i)))

private lemma swap_step_isOrderShuffle {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) {k : ℕ} (hk : k + 1 < r + s)
    {i : Fin r} {j : Fin s}
    (hki : e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inl i)
    (hkj : e.symm ⟨k + 1, hk⟩ = Sum.inr j) :
    IsOrderShuffle (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)) := by
  have hea : (e (Sum.inl i)).val = k :=
    congrArg Fin.val ((congrArg e hki).symm.trans (e.apply_symm_apply _))
  have heb : (e (Sum.inr j)).val = k + 1 :=
    congrArg Fin.val ((congrArg e hkj).symm.trans (e.apply_symm_apply _))
  refine ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
  · simp only [Function.comp_apply, Equiv.trans_apply, Fin.lt_def, swap_fin_val hk]
    have hlt' : (e (Sum.inl i₁)).val < (e (Sum.inl i₂)).val := he.1 hlt
    have hne1 : (e (Sum.inl i₁)).val ≠ k + 1 := fun h ↦
      Sum.inl_ne_inr (e.injective (Fin.ext (h.trans heb.symm)))
    have hne2 : (e (Sum.inl i₂)).val ≠ k + 1 := fun h ↦
      Sum.inl_ne_inr (e.injective (Fin.ext (h.trans heb.symm)))
    split_ifs <;> omega
  · simp only [Function.comp_apply, Equiv.trans_apply, Fin.lt_def, swap_fin_val hk]
    have hlt' : (e (Sum.inr j₁)).val < (e (Sum.inr j₂)).val := he.2 hlt
    have hne1 : (e (Sum.inr j₁)).val ≠ k := fun h ↦
      Sum.inr_ne_inl (e.injective (Fin.ext (h.trans hea.symm)))
    have hne2 : (e (Sum.inr j₂)).val ≠ k := fun h ↦
      Sum.inr_ne_inl (e.injective (Fin.ext (h.trans hea.symm)))
    split_ifs <;> omega

private lemma validComposeState_step {r s : ℕ} {t m : ℕ}
    {f : Fin r ⊕ Fin s → Fin r ⊕ Fin s}
    (hf_side : ∀ y : Fin s, ∃ y' : Fin s, f (Sum.inr y) = Sum.inr y')
    {e : Fin r ⊕ Fin s ≃ Fin (r + s)} (hstate : ValidComposeState t m f e)
    {k : ℕ} (hk : k + 1 < r + s)
    {i : Fin r} {j : Fin s}
    (hki : e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inl i)
    (hkj : e.symm ⟨k + 1, hk⟩ = Sum.inr j)
    (hpart_ij : inPartOne r s t m (Sum.inl i) = inPartOne r s t m (Sum.inr j))
    (hf_gt : e (f (Sum.inr j)) < e (f (Sum.inl i))) :
    ValidComposeState t m f (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)) := by
  have hea : (e (Sum.inl i)).val = k :=
    congrArg Fin.val ((congrArg e hki).symm.trans (e.apply_symm_apply _))
  have heb : (e (Sum.inr j)).val = k + 1 :=
    congrArg Fin.val ((congrArg e hkj).symm.trans (e.apply_symm_apply _))
  let e' := e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
  have hswap_order : ∀ u v : Fin r ⊕ Fin s, e u < e v →
      (u = Sum.inl i ∧ v = Sum.inr j) ∨ e' u < e' v := by
    intro u v huv
    by_cases huv_pair : u = Sum.inl i ∧ v = Sum.inr j
    · exact Or.inl huv_pair
    · right
      simp only [e', Equiv.trans_apply, Fin.lt_def, swap_fin_val hk]
      have huv' : (e u).val < (e v).val := huv
      split_ifs with h1 h2 h3 h4 h5 h6 h7
      · omega
      · exfalso
        apply huv_pair
        exact ⟨e.injective (Fin.ext (h1.trans hea.symm)),
          e.injective (Fin.ext (h3.trans heb.symm))⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact huv'
  refine ⟨swap_step_isOrderShuffle hstate.1 hk hki hkj, ?_, ?_⟩
  · intro x y hx hy
    rcases hswap_order x y (hstate.2.1 x y hx hy) with ⟨rfl, rfl⟩ | h'
    · rw [hx, hy] at hpart_ij; cases hpart_ij
    · exact h'
  · intro i' j' hpart' hgt'
    have hlt_orig : e (f (Sum.inr j')) < e (f (Sum.inl i')) := by
      by_cases heq_pair : i' = i ∧ j' = j
      · rcases heq_pair with ⟨rfl, rfl⟩; exact hf_gt
      · refine hstate.2.2 i' j' hpart' ?_
        by_contra hle
        have hlt_e : e (Sum.inl i') < e (Sum.inr j') :=
          lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ Sum.inl_ne_inr (e.injective h))
        rcases hswap_order (Sum.inl i') (Sum.inr j') hlt_e with ⟨h1, h2⟩ | h'
        · exact heq_pair ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
        · exact lt_asymm hgt' h'
    rcases hswap_order (f (Sum.inr j')) (f (Sum.inl i')) hlt_orig with ⟨h1, _⟩ | h'
    · exfalso
      obtain ⟨y', hy'⟩ := hf_side j'
      rw [hy'] at h1
      exact Sum.inr_ne_inl h1
    · exact h'

private def leftRankSum {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) : ℕ :=
  ∑ i : Fin r, (e (Sum.inl i)).val

private lemma leftRankSum_le {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) :
    leftRankSum e ≤ r * (r + s) := by
  calc
    leftRankSum e ≤ ∑ _i : Fin r, (r + s) :=
      Finset.sum_le_sum fun i _ ↦ (e (Sum.inl i)).isLt.le
    _ = r * (r + s) := by simp

private lemma leftRankSum_step {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s))
    {k : ℕ} (hk : k + 1 < r + s) {i : Fin r} {j : Fin s}
    (hki : e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inl i)
    (hkj : e.symm ⟨k + 1, hk⟩ = Sum.inr j) :
    leftRankSum (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)) =
      leftRankSum e + 1 := by
  have hea : (e (Sum.inl i)).val = k :=
    congrArg Fin.val ((congrArg e hki).symm.trans (e.apply_symm_apply _))
  have heb : (e (Sum.inr j)).val = k + 1 :=
    congrArg Fin.val ((congrArg e hkj).symm.trans (e.apply_symm_apply _))
  dsimp only [leftRankSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h_at_i : (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) (Sum.inl i)).val =
      (e (Sum.inl i)).val + 1 := by
    simp [swap_fin_val hk, hea]
  have h_rest : ∀ i' ∈ (Finset.univ : Finset (Fin r)).erase i,
      (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) (Sum.inl i')).val =
        (e (Sum.inl i')).val := by
    intro i' hi'
    have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
    have hnek : (e (Sum.inl i')).val ≠ k := fun h ↦
      hne (Sum.inl.inj (e.injective (Fin.ext (h.trans hea.symm))))
    have hnek1 : (e (Sum.inl i')).val ≠ k + 1 := fun h ↦
      Sum.inl_ne_inr (e.injective (Fin.ext (h.trans heb.symm)))
    simp [swap_fin_val hk, hnek, hnek1]
  rw [h_at_i, Finset.sum_congr rfl h_rest]
  omega

private lemma descentCount_permCongr_finCongr {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    ((finCongr h).permCongr σ).descentCount = σ.descentCount := by
  subst h
  have heq : (finCongr (rfl : m = m)).permCongr σ = σ := by
    ext x; simp
  rw [heq]

private lemma descentCount_le_one_of_part_sep {r s : ℕ} (t m : ℕ)
    (α : Perm (Fin r)) (β : Perm (Fin s)) (e : Fin r ⊕ Fin s ≃ Fin (r + s))
    (hpart_sep : ∀ x y : Fin r ⊕ Fin s,
      inPartOne r s t m x = true → inPartOne r s t m y = false → e x < e y)
    (hno : ∀ (k : ℕ) (hk : k + 1 < r + s),
      inPartOne r s t m (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩) =
        inPartOne r s t m (e.symm ⟨k + 1, hk⟩) →
      e (Perm.sumCongr α β (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩)) <
        e (Perm.sumCongr α β (e.symm ⟨k + 1, hk⟩))) :
    (e.permCongr (Perm.sumCongr α β)).descentCount ≤ 1 := by
  rcases eq_or_ne (r + s) 0 with hrs0 | hrs_pos
  · have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hr0; subst hs0; simp
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hrs_pos
  let e' : Fin r ⊕ Fin s ≃ Fin (N + 1) := e.trans (finCongr hN)
  have hcongr : e'.permCongr (Perm.sumCongr α β) =
      (finCongr hN).permCongr (e.permCongr (Perm.sumCongr α β)) := by
    ext z; simp [e']
  have hdes_eq : (e.permCongr (Perm.sumCongr α β)).descentCount =
      (e'.permCongr (Perm.sumCongr α β)).descentCount := by
    rw [hcongr, descentCount_permCongr_finCongr]
  rw [hdes_eq, Perm.descentCount_succ_eq_card_filter, Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  have hd₁ : e (Perm.sumCongr α β (e.symm ⟨j₁.val + 1, by omega⟩)) <
      e (Perm.sumCongr α β (e.symm ⟨j₁.val, by omega⟩)) := by
    have h : (e' (Perm.sumCongr α β (e'.symm j₁.succ))).val <
        (e' (Perm.sumCongr α β (e'.symm j₁.castSucc))).val := (Finset.mem_filter.mp hj₁).2
    exact Fin.lt_def.mpr h
  have hd₂ : e (Perm.sumCongr α β (e.symm ⟨j₂.val + 1, by omega⟩)) <
      e (Perm.sumCongr α β (e.symm ⟨j₂.val, by omega⟩)) := by
    have h : (e' (Perm.sumCongr α β (e'.symm j₂.succ))).val <
        (e' (Perm.sumCongr α β (e'.symm j₂.castSucc))).val := (Finset.mem_filter.mp hj₂).2
    exact Fin.lt_def.mpr h
  have hcross : ∀ j : Fin N,
      e (Perm.sumCongr α β (e.symm ⟨j.val + 1, by omega⟩)) <
        e (Perm.sumCongr α β (e.symm ⟨j.val, by omega⟩)) →
      inPartOne r s t m (e.symm ⟨j.val, by omega⟩) = true ∧
        inPartOne r s t m (e.symm ⟨j.val + 1, by omega⟩) = false := by
    intro j hdj
    have hdiff : inPartOne r s t m (e.symm ⟨j.val, by omega⟩) ≠
        inPartOne r s t m (e.symm ⟨j.val + 1, by omega⟩) :=
      fun heq ↦ lt_asymm hdj (hno j.val (by omega) heq)
    cases h1 : inPartOne r s t m (e.symm ⟨j.val, by omega⟩) <;>
      cases h2 : inPartOne r s t m (e.symm ⟨j.val + 1, by omega⟩)
    · exact absurd (h1.trans h2.symm) hdiff
    · exfalso
      have hlt := hpart_sep _ _ h2 h1
      rw [e.apply_symm_apply, e.apply_symm_apply] at hlt
      have : j.val + 1 < j.val := hlt
      omega
    · exact ⟨rfl, rfl⟩
    · exact absurd (h1.trans h2.symm) hdiff
  obtain ⟨h1_true, h1_false⟩ := hcross j₁ hd₁
  obtain ⟨h2_true, h2_false⟩ := hcross j₂ hd₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hsep := hpart_sep _ _ h2_true h1_false
    rw [e.apply_symm_apply, e.apply_symm_apply] at hsep
    have hlt_v : j₁.val < j₂.val := hlt
    have : j₂.val < j₁.val + 1 := hsep
    omega
  · rfl
  · have hsep := hpart_sep _ _ h1_true h2_false
    rw [e.apply_symm_apply, e.apply_symm_apply] at hsep
    have hgt_v : j₂.val < j₁.val := hgt
    have : j₁.val < j₂.val + 1 := hsep
    omega

private lemma exists_terminal_shuffle {r s : ℕ} {α : Perm (Fin (r + 1))} {β : Perm (Fin (s + 1))}
    (hα : α.descentCount ≤ 1) (hβ : β.descentCount ≤ 1)
    {t : Fin r} (ht : α t.castSucc = Fin.last r) (ht' : α t.succ = 0)
    {m : Fin s} (hm : β m.castSucc = Fin.last s) (hm' : β m.succ = 0)
    (d : ℕ) (e : Fin (r + 1) ⊕ Fin (s + 1) ≃ Fin ((r + 1) + (s + 1)))
    (hd : (r + 1) * ((r + 1) + (s + 1)) - leftRankSum e ≤ d)
    (hstate : ValidComposeState t.val m.val (Perm.sumCongr α β) e) :
    ∃ e' : Fin (r + 1) ⊕ Fin (s + 1) ≃ Fin ((r + 1) + (s + 1)),
      IsOrderShuffle e' ∧ (e'.permCongr (Perm.sumCongr α β)).descentCount ≤ 1 := by
  induction d generalizing e with
  | zero =>
    refine ⟨e, hstate.1, descentCount_le_one_of_part_sep t.val m.val α β e hstate.2.1 ?_⟩
    intro k hk hpart
    by_contra hle
    have hgt : e (Perm.sumCongr α β (e.symm ⟨k + 1, hk⟩)) <
        e (Perm.sumCongr α β (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩)) :=
      lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ by
        have hidx := congrArg Fin.val
          (e.symm.injective ((Perm.sumCongr α β).injective (e.injective heq)))
        dsimp only at hidx; omega
    have ⟨hmonoL, hmonoR⟩ := strictMono_f_within_part hα hβ ht ht' hm hm'
    have hlt_k : e (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩) < e (e.symm ⟨k + 1, hk⟩) := by
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact Nat.lt_succ_self k
    rcases hx : e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ with i | j <;>
      rcases hy : e.symm ⟨k + 1, hk⟩ with i' | j'
    · rw [hx, hy] at hlt_k hpart hgt
      exact lt_asymm (hstate.1.1 (hmonoL hpart ((hstate.1.1.lt_iff_lt).mp hlt_k))) hgt
    · rw [hx, hy] at hpart hgt
      have hinc := leftRankSum_step e hk hx hy
      have hle_max := leftRankSum_le (e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩))
      omega
    · rw [hx, hy] at hpart hgt
      exact lt_asymm (hstate.2.2 i' j hpart.symm (by
        rw [← hx, ← hy, e.apply_symm_apply, e.apply_symm_apply]; exact Nat.lt_succ_self k)) hgt
    · rw [hx, hy] at hlt_k hpart hgt
      exact lt_asymm (hstate.1.2 (hmonoR hpart ((hstate.1.2.lt_iff_lt).mp hlt_k))) hgt
  | succ d ih =>
    by_cases hex : ∃ (k : ℕ) (hk : k + 1 < (r + 1) + (s + 1)) (i : Fin (r + 1)) (j : Fin (s + 1)),
        e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ = Sum.inl i ∧
        e.symm ⟨k + 1, hk⟩ = Sum.inr j ∧
        inPartOne (r + 1) (s + 1) t.val m.val (Sum.inl i) =
          inPartOne (r + 1) (s + 1) t.val m.val (Sum.inr j) ∧
        e (Perm.sumCongr α β (Sum.inr j)) < e (Perm.sumCongr α β (Sum.inl i))
    · obtain ⟨k, hk, i, j, hki, hkj, hpart, hgt⟩ := hex
      let e₁ := e.trans (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩)
      have hst₁ := validComposeState_step (fun y ↦ ⟨β y, rfl⟩) hstate hk hki hkj hpart hgt
      have hinc : leftRankSum e₁ = leftRankSum e + 1 := leftRankSum_step e hk hki hkj
      have hle_max := leftRankSum_le e₁
      exact ih e₁ (by omega) hst₁
    · refine ⟨e, hstate.1, descentCount_le_one_of_part_sep t.val m.val α β e hstate.2.1 ?_⟩
      intro k hk hpart
      by_contra hle
      have hgt : e (Perm.sumCongr α β (e.symm ⟨k + 1, hk⟩)) <
          e (Perm.sumCongr α β (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩)) :=
        lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ by
          have hidx := congrArg Fin.val
            (e.symm.injective ((Perm.sumCongr α β).injective (e.injective heq)))
          dsimp only at hidx; omega
      have ⟨hmonoL, hmonoR⟩ := strictMono_f_within_part hα hβ ht ht' hm hm'
      have hlt_k : e (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩) < e (e.symm ⟨k + 1, hk⟩) := by
        rw [e.apply_symm_apply, e.apply_symm_apply]; exact Nat.lt_succ_self k
      rcases hx : e.symm ⟨k, Nat.lt_of_succ_lt hk⟩ with i | j <;>
        rcases hy : e.symm ⟨k + 1, hk⟩ with i' | j'
      · rw [hx, hy] at hlt_k hpart hgt
        exact lt_asymm (hstate.1.1 (hmonoL hpart ((hstate.1.1.lt_iff_lt).mp hlt_k))) hgt
      · rw [hx, hy] at hpart hgt
        exact hex ⟨k, hk, i, j', hx, hy, hpart, hgt⟩
      · rw [hx, hy] at hpart hgt
        exact lt_asymm (hstate.2.2 i' j hpart.symm (by
          rw [← hx, ← hy, e.apply_symm_apply, e.apply_symm_apply]; exact Nat.lt_succ_self k)) hgt
      · rw [hx, hy] at hlt_k hpart hgt
        exact lt_asymm (hstate.1.2 (hmonoR hpart ((hstate.1.2.lt_iff_lt).mp hlt_k))) hgt

/-- **Lemma (`\label{lem:existence_composition}`)**: given Grassmannian permutations
$\alpha \in \mathfrak{S}_r$ and $\beta \in \mathfrak{S}_s$ with no fixed points, there exists an
order-preserving shuffle $e : \mathrm{Fin}\ r \oplus \mathrm{Fin}\ s \simeq \mathrm{Fin}\ (r + s)$
such that $e.\mathrm{permCongr}(\alpha \oplus \beta)$ is Grassmannian. -/
theorem exists_grassmannian_shuffle {r s : ℕ} (α : Perm (Fin r)) (β : Perm (Fin s))
    (hα : α.descentCount ≤ 1) (hα_fp : ∀ x : Fin r, α x ≠ x)
    (hβ : β.descentCount ≤ 1) (hβ_fp : ∀ y : Fin s, β y ≠ y) :
    ∃ e : Fin r ⊕ Fin s ≃ Fin (r + s),
      IsOrderShuffle e ∧ (e.permCongr (Perm.sumCongr α β)).descentCount ≤ 1 := by
  rcases r with _ | _ | r'
  · let e₀ : Fin 0 ⊕ Fin s ≃ Fin (0 + s) :=
      (Equiv.emptySum (Fin 0) (Fin s)).trans (finCongr (Nat.zero_add s)).symm
    refine ⟨e₀, ⟨fun x ↦ Fin.elim0 x, fun a b hab ↦ Fin.lt_def.mpr hab⟩, ?_⟩
    have heq : e₀.permCongr (Perm.sumCongr α β) =
        (finCongr (Nat.zero_add s).symm).permCongr β := by
      ext y; simp [e₀]
    rw [heq, descentCount_permCongr_finCongr]
    exact hβ
  · exact absurd (Fin.ext (by have := (α 0).isLt; omega)) (hα_fp 0)
  · rcases s with _ | _ | s'
    · let e₀ : Fin (r' + 2) ⊕ Fin 0 ≃ Fin ((r' + 2) + 0) :=
        (Equiv.sumEmpty (Fin (r' + 2)) (Fin 0)).trans (finCongr (Nat.add_zero _)).symm
      refine ⟨e₀, ⟨fun a b hab ↦ Fin.lt_def.mpr hab, fun y ↦ Fin.elim0 y⟩, ?_⟩
      have heq : e₀.permCongr (Perm.sumCongr α β) =
          (finCongr (Nat.add_zero (r' + 2)).symm).permCongr α := by
        ext x; simp [e₀]
      rw [heq, descentCount_permCongr_finCongr]
      exact hα
    · exact absurd (Fin.ext (by have := (β 0).isLt; omega)) (hβ_fp 0)
    · obtain ⟨t, ⟨ht, ht'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne
        hα (hα_fp 0) (hα_fp (Fin.last (r' + 1)))
      obtain ⟨m, ⟨hm, hm'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne
        hβ (hβ_fp 0) (hβ_fp (Fin.last (s' + 1)))
      let e₀ := initialShuffle (r' + 2) (s' + 2) t.val m.val (by omega) (by omega)
      refine exists_terminal_shuffle hα hβ ht ht' hm hm'
        ((r' + 2) * ((r' + 2) + (s' + 2))) e₀ (Nat.sub_le _ _) ?_
      exact ⟨initialShuffle_isOrderShuffle _ _,
        fun x y hx hy ↦ initialShuffle_partOne_lt_partTwo _ _ hx hy,
        fun i j hpart h ↦ absurd h (initialShuffle_inv _ _ hpart)⟩

/-- **Lemma (`\label{lem:existence_composition}`, partition-restriction form)**: given
Grassmannian permutations $\alpha \in \mathfrak{S}_r$ and $\beta \in \mathfrak{S}_s$ with no fixed
points, there exist a Grassmannian permutation $\pi \in \mathfrak{S}_{r + s}$ and a partition of
$\mathrm{Fin}\ (r + s)$ into disjoint subsets $A, B$ of cardinalities $r, s$ preserved by $\pi$
whose unique order-preserving restrictions to $\mathrm{Fin}\ r$ and $\mathrm{Fin}\ s$ equal
$\alpha$ and $\beta$. -/
theorem exists_grassmannian_partition {r s : ℕ} (α : Perm (Fin r)) (β : Perm (Fin s))
    (hα : α.descentCount ≤ 1) (hα_fp : ∀ x : Fin r, α x ≠ x)
    (hβ : β.descentCount ≤ 1) (hβ_fp : ∀ y : Fin s, β y ≠ y) :
    ∃ (π : Perm (Fin (r + s))) (A B : Finset (Fin (r + s))),
      π.descentCount ≤ 1 ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      A.card = r ∧ B.card = s ∧
      ∃ (eA : Fin r ≃o A) (eB : Fin s ≃o B),
        (∀ i : Fin r, π (eA i).1 = (eA (α i)).1) ∧
        (∀ j : Fin s, π (eB j).1 = (eB (β j)).1) := by
  obtain ⟨e, he, hπ⟩ := exists_grassmannian_shuffle α β hα hα_fp hβ hβ_fp
  let A : Finset (Fin (r + s)) := Finset.univ.image (e ∘ Sum.inl)
  let B : Finset (Fin (r + s)) := Finset.univ.image (e ∘ Sum.inr)
  have hA_inj : Function.Injective (e ∘ Sum.inl) := he.1.injective
  have hB_inj : Function.Injective (e ∘ Sum.inr) := he.2.injective
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hxB
    exact Sum.inl_ne_inr (e.injective heq.symm)
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
      iff_true, A, B]
    rcases hy : e.symm x with i | j
    · exact Or.inl ⟨i, by rw [← hy, e.apply_symm_apply]⟩
    · exact Or.inr ⟨j, by rw [← hy, e.apply_symm_apply]⟩
  have hA_card : A.card = r := by rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ,
    Fintype.card_fin]
  have hB_card : B.card = s := by rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ,
    Fintype.card_fin]
  let eA : Fin r ≃o A := OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofInjective (e ∘ Sum.inl) hA_inj |>.trans
        (Equiv.subtypeEquivRight fun x ↦ by simp [A])
      map_rel_iff' := fun {a b} ↦ he.1.lt_iff_lt }
  let eB : Fin s ≃o B := OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofInjective (e ∘ Sum.inr) hB_inj |>.trans
        (Equiv.subtypeEquivRight fun x ↦ by simp [B])
      map_rel_iff' := fun {a b} ↦ he.2.lt_iff_lt }
  refine ⟨e.permCongr (Perm.sumCongr α β), A, B, hπ, hdisj, hunion, hA_card, hB_card, eA, eB,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · change e (Perm.sumCongr α β (e.symm (e (Sum.inl i)))) = e (Sum.inl (α i))
    simp
  · change e (Perm.sumCongr α β (e.symm (e (Sum.inr j)))) = e (Sum.inr (β j))
    simp

/-! ### Concrete composition example (`arXiv:2408.01211v2`, lines 454–456) -/

/-- Concrete example from Section 3.2 (`arXiv:2408.01211v2`, lines 454–456): composing
$\alpha = 231 \in \mathfrak{S}_3$ (`finRotate 3`) and $\beta = 25134 \in \mathfrak{S}_5$ via the
order-preserving shuffle $0 \prec \overline{0} \prec 1 \prec \overline{1} \prec 2 \prec
\overline{2} \prec \overline{3} \prec \overline{4}$ produces $\pi = 34581267 \in \mathfrak{S}_8$
with `π.descentCount = 1`. -/
theorem example_composition_three_five :
    let α : Perm (Fin 3) := finRotate 3
    let β : Perm (Fin 5) :=
      { toFun := ![1, 4, 0, 2, 3]
        invFun := ![2, 0, 3, 4, 1]
        left_inv := by decide
        right_inv := by decide }
    let e : Fin 3 ⊕ Fin 5 ≃ Fin 8 :=
      { toFun := Sum.elim ![0, 2, 4] ![1, 3, 5, 6, 7]
        invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1,
          Sum.inl 2, Sum.inr 2, Sum.inr 3, Sum.inr 4]
        left_inv := by decide
        right_inv := by decide }
    let π := e.permCongr (Perm.sumCongr α β)
    IsOrderShuffle e ∧ π.descentCount = 1 ∧
      (∀ x : Fin 8, π x = (![2, 3, 4, 7, 0, 1, 5, 6] : Fin 8 → Fin 8) x) := by
  dsimp only
  refine ⟨⟨Fin.strictMono_iff_lt_succ.mpr (by decide),
    Fin.strictMono_iff_lt_succ.mpr (by decide)⟩, ?_, by decide⟩
  rw [Perm.descentCount_succ_eq_card_filter]
  decide

end Papers.arxiv_2408_01211
