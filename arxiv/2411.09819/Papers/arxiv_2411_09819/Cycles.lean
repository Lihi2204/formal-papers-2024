module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2411_09819.AssociatedMatrix

/-!
# Cycle Lengths and Constant-Word Cycles of `S_a(w)`

This module formalizes Section 5 of `arXiv:2411.09819`: the cycle of `u` under
`S_a(w)`, cycle length `cycleLen` (`\Lambda_a(w)(u)`), monotonicity under taking suffixes, the
power-of-two theorem together with the
cons parity criterion, and exact cycle lengths and first-letter-`1`
parities for constant words `a^ℓ`.

## Main declarations

- `Papers.arxiv_2411_09819.sCycle`, `Papers.arxiv_2411_09819.cycleLen`,
  `Papers.arxiv_2411_09819.cycleFirstOnes`: cycle under `S_a(w)`, its length `\Lambda_a(w)(u)`,
  and the count of cycle elements beginning with `true`.
- `Papers.arxiv_2411_09819.cycleLen_eq_card_orbit_perm`: equivalence between `cycleLen` and the
  orbit size of `SPermOrbit a w u`.
- `Papers.arxiv_2411_09819.cycleLen_suffixOf_dvd`,
  `Papers.arxiv_2411_09819.cycleLen_suffixOf_le`: suffix divisibility and monotonicity.
- `Papers.arxiv_2411_09819.cycleLen_cons_eq_two_mul_iff`,
  `Papers.arxiv_2411_09819.cycleLen_cons_eq_or_two_mul`,
  `Papers.arxiv_2411_09819.cycleLen_is_pow_two`: doubling criterion and power-of-two cycle lengths.
- `Papers.arxiv_2411_09819.constWord`,
  `Papers.arxiv_2411_09819.S_constWord_iterate_pow_two`,
  `Papers.arxiv_2411_09819.cycleLen_constWord_unitLast`,
  `Papers.arxiv_2411_09819.cycleLen_constWord_of_last_true`,
  `odd_cycleFirstOnes_constWord_iff`: constant-word power formula, and `\label{single-run}`.

## Source correspondence

Formalizes Section 5 of `subwords-counting.tex`.
-/

namespace Papers.arxiv_2411_09819

public section

/-! ### Cycle of `u` under `S a w` and `cycleLen` -/

/-- The cycle of `u` under the permutation `S a w`, as a finite set of words in `{0,1}^ℓ`. -/
noncomputable def sCycle {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : Finset (Fin ℓ → Bool) := by
  classical
  exact { u' : Fin ℓ → Bool | ∃ n : ℕ, (S a w)^[n] u = u' }.toFinset

lemma mem_sCycle {ℓ : ℕ} {a : Bool} {w u u' : Fin ℓ → Bool} :
    u' ∈ sCycle a w u ↔ ∃ n : ℕ, (S a w)^[n] u = u' := by
  classical
  simp [sCycle]

@[simp]
lemma self_mem_sCycle {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : u ∈ sCycle a w u :=
  mem_sCycle.mpr ⟨0, rfl⟩

lemma sCycle_nonempty {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : (sCycle a w u).Nonempty :=
  ⟨u, self_mem_sCycle a w u⟩

/-- Length `\Lambda_a(w)(u)` of the cycle of `S_a(w)` containing `u`. -/
noncomputable def cycleLen {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : ℕ :=
  (sCycle a w u).card

lemma cycleLen_def {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    cycleLen a w u = (sCycle a w u).card := by rfl

theorem cycleLen_pos {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : 0 < cycleLen a w u :=
  Finset.card_pos.mpr (sCycle_nonempty a w u)

private lemma iterate_cancel_left {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) {i j : ℕ}
    (hij : i < j) (heq : (S a w)^[i] u = (S a w)^[j] u) :
    (S a w)^[j - i] u = u := by
  have hadd : i + (j - i) = j := by omega
  have hcomp : (S a w)^[i] ((S a w)^[j - i] u) = (S a w)^[i] u := by
    rw [← Function.iterate_add_apply, hadd]
    exact heq.symm
  exact (S_injective a w).iterate i hcomp

private lemma mem_periodicPts_S {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    u ∈ Function.periodicPts (S a w) := by
  let N := Fintype.card (Fin ℓ → Bool)
  have hlt : Fintype.card (Fin ℓ → Bool) < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) ↦ (S a w)^[k.val] u) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hlt_ji
  · exact Function.mk_mem_periodicPts (by omega) (iterate_cancel_left a w u hlt_ij heq)
  · exact Function.mk_mem_periodicPts (by omega) (iterate_cancel_left a w u hlt_ji heq.symm)

private lemma sCycle_eq_image_minimalPeriod {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    sCycle a w u =
      (Finset.range (Function.minimalPeriod (S a w) u)).image (fun i ↦ (S a w)^[i] u) := by
  have hpos : 0 < Function.minimalPeriod (S a w) u :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_S a w u)
  ext u'
  rw [mem_sCycle, Finset.mem_image]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n % Function.minimalPeriod (S a w) u, Finset.mem_range.mpr (Nat.mod_lt n hpos),
      Function.iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

theorem cycleLen_eq_minimalPeriod {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    cycleLen a w u = Function.minimalPeriod (S a w) u := by
  rw [cycleLen_def, sCycle_eq_image_minimalPeriod]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact Function.iterate_injOn_Iio_minimalPeriod
    (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij

theorem iterate_cycleLen {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    (S a w)^[cycleLen a w u] u = u := by
  rw [cycleLen_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

theorem iterate_mod_cycleLen {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (n : ℕ) :
    (S a w)^[n % cycleLen a w u] u = (S a w)^[n] u := by
  rw [cycleLen_eq_minimalPeriod]
  exact Function.iterate_mod_minimalPeriod_eq

theorem cycleLen_dvd_iff {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) {k : ℕ} :
    cycleLen a w u ∣ k ↔ (S a w)^[k] u = u := by
  rw [cycleLen_eq_minimalPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

theorem iterate_injOn_range {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    ∀ i j, i < cycleLen a w u → j < cycleLen a w u →
      (S a w)^[i] u = (S a w)^[j] u → i = j := by
  intro i j hi hj hij
  rw [cycleLen_eq_minimalPeriod] at hi hj
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp hij

theorem sCycle_eq_image_range {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    sCycle a w u = (Finset.range (cycleLen a w u)).image (fun i ↦ (S a w)^[i] u) := by
  rw [cycleLen_eq_minimalPeriod]
  exact sCycle_eq_image_minimalPeriod a w u

theorem sCycle_not_wordNot {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    sCycle (!a) (wordNot w) u = sCycle a w u := by
  have hS : S (!a) (wordNot w) = S a w := funext (S_not_wordNot a w)
  ext u'
  simp [mem_sCycle, hS]

theorem cycleLen_not_wordNot {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    cycleLen (!a) (wordNot w) u = cycleLen a w u := by
  rw [cycleLen_def, sCycle_not_wordNot, ← cycleLen_def]

/-! ### Bridge to `orbit` and `SPermOrbit` -/

theorem sCycle_subset_orbit_of_mem {ℓ : ℕ} {a : Bool} {w u u' : Fin ℓ → Bool}
    (hu' : u' ∈ orbit w u) : sCycle a w u' ⊆ orbit w u := by
  intro x hx
  rcases mem_sCycle.mp hx with ⟨n, rfl⟩
  rcases mem_orbit.mp hu' with ⟨h, rfl⟩
  rw [← SWord_replicate, ← SWord_append]
  exact SWord_mem_orbit w u (List.replicate n a ++ h)

theorem sCycle_subset_orbit {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    sCycle a w u ⊆ orbit w u :=
  sCycle_subset_orbit_of_mem (self_mem_orbit w u)

theorem SPermOrbit_pow_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) (n : ℕ) :
    ((SPermOrbit a w u ^ n) u').1 = (S a w)^[n] u'.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, SPermOrbit_apply, ih, Function.iterate_succ_apply']

theorem mem_sCycle_iff_sameCycle {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (u' x : orbit w u) :
    x.1 ∈ sCycle a w u'.1 ↔ (SPermOrbit a w u).SameCycle u' x := by
  rw [mem_sCycle]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    exact Subtype.ext (by rw [SPermOrbit_pow_apply, hn])
  · intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [← SPermOrbit_pow_apply a w u u' n, hn]

theorem cycleLen_eq_card_orbit_perm {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) :
    cycleLen a w u'.1 =
      Nat.card (MulAction.orbit (Subgroup.zpowers (SPermOrbit a w u)) u') := by
  let O := MulAction.orbit (Subgroup.zpowers (SPermOrbit a w u)) u'
  have hmem : ∀ x : orbit w u, x ∈ O ↔ (SPermOrbit a w u).SameCycle u' x := by
    intro x
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩
      exact ⟨⟨SPermOrbit a w u ^ k, Subgroup.zpow_mem_zpowers _ k⟩, hk⟩
  let e : sCycle a w u'.1 ≃ O :=
    { toFun := fun y ↦
        ⟨⟨y.1, sCycle_subset_orbit_of_mem u'.2 y.2⟩,
          (hmem _).mpr ((mem_sCycle_iff_sameCycle a w u u' _).mp y.2)⟩
      invFun := fun x ↦
        ⟨x.1.1, (mem_sCycle_iff_sameCycle a w u u' x.1).mpr ((hmem x.1).mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [cycleLen_def, ← Fintype.card_coe (sCycle a w u'.1), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

theorem cycleLen_eq_card_sameCycle {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool)
    (u' : orbit w u) [DecidableRel (SPermOrbit a w u).SameCycle] :
    cycleLen a w u'.1 =
      (Finset.univ.filter fun x : orbit w u ↦ (SPermOrbit a w u).SameCycle u' x).card := by
  let S' := Finset.univ.filter fun x : orbit w u ↦ (SPermOrbit a w u).SameCycle u' x
  let e : sCycle a w u'.1 ≃ S' :=
    { toFun := fun y ↦
        ⟨⟨y.1, sCycle_subset_orbit_of_mem u'.2 y.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_sCycle_iff_sameCycle a w u u' _).mp y.2⟩⟩
      invFun := fun x ↦
        ⟨x.1.1, (mem_sCycle_iff_sameCycle a w u u' x.1).mpr (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [cycleLen_def, ← Fintype.card_coe (sCycle a w u'.1), ← Fintype.card_coe S']
  exact Fintype.card_congr e

/-- Number of words in the `S_a(w)`-cycle of `u` whose first letter is `true` (`1`). -/
noncomputable def cycleFirstOnes {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool)
    (w u : Fin ℓ → Bool) : ℕ :=
  ((sCycle a w u).filter (fun x ↦ x ⟨0, by omega⟩ = true)).card

lemma cycleFirstOnes_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    cycleFirstOnes hℓ a w u =
      ((sCycle a w u).filter (fun x ↦ x ⟨0, by omega⟩ = true)).card := by rfl

theorem cycleFirstOnes_eq_range {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    cycleFirstOnes hℓ a w u =
      ((Finset.range (cycleLen a w u)).filter
        (fun i ↦ ((S a w)^[i] u) ⟨0, by omega⟩ = true)).card := by
  rw [cycleFirstOnes_def, sCycle_eq_image_range, Finset.filter_image]
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
  exact iterate_injOn_range a w u i j hi.1 hj.1 hij

theorem cycleFirstOnes_not_wordNot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool)
    (w u : Fin ℓ → Bool) :
    cycleFirstOnes hℓ (!a) (wordNot w) u = cycleFirstOnes hℓ a w u := by
  simp only [cycleFirstOnes_def, sCycle_not_wordNot]

/-! ### Suffix monotonicity -/

theorem S_iterate_suffixOf {ℓ k : ℕ} (hk : k ≤ ℓ) (n : ℕ) (a : Bool)
    (w u : Fin ℓ → Bool) :
    suffixOf hk ((S a w)^[n] u) = (S a (suffixOf hk w))^[n] (suffixOf hk u) := by
  rw [← SWord_replicate, ← SWord_replicate, SWord_suffixOf]

/-- Lemma `\label{increasing}` (divisibility form): suffix cycle length divides full cycle
length. -/
theorem cycleLen_suffixOf_dvd {ℓ k : ℕ} (hk : k ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    cycleLen a (suffixOf hk w) (suffixOf hk u) ∣ cycleLen a w u := by
  rw [cycleLen_dvd_iff, ← S_iterate_suffixOf, iterate_cycleLen]

/-- Lemma `\label{increasing}`: `\Lambda_a(w')(u') \le \Lambda_a(w)(u)` for suffixes `w', u'`. -/
theorem cycleLen_suffixOf_le {ℓ k : ℕ} (hk : k ≤ ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    cycleLen a (suffixOf hk w) (suffixOf hk u) ≤ cycleLen a w u :=
  Nat.le_of_dvd (cycleLen_pos a w u) (cycleLen_suffixOf_dvd hk a w u)

/-! ### Cons step formula, and `\label{power of 2}` -/

@[simp]
lemma suffixOf_cons {ℓ : ℕ} (hk : ℓ ≤ ℓ + 1) (a : Bool) (w : Fin ℓ → Bool) :
    suffixOf hk (Fin.cons a w) = w := by
  ext i
  rw [suffixOf_apply]
  have hidx : (⟨ℓ + 1 - ℓ + i.val, by omega⟩ : Fin (ℓ + 1)) = i.succ := by
    ext; dsimp; omega
  rw [hidx, Fin.cons_succ]

theorem S_cons_succ {ℓ : ℕ} (a b c : Bool) (w u : Fin ℓ → Bool) (i : Fin ℓ) :
    S c (Fin.cons a w) (Fin.cons b u) i.succ = S c w u i := by
  have h := congr_fun (S_suffixOf (Nat.le_succ ℓ) c (Fin.cons a w) (Fin.cons b u)) i
  rw [suffixOf_cons, suffixOf_cons, suffixOf_apply] at h
  have hidx : (⟨ℓ + 1 - ℓ + i.val, by omega⟩ : Fin (ℓ + 1)) = i.succ := by
    ext; dsimp; omega
  rwa [hidx] at h

theorem S_cons_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool) (w u : Fin ℓ → Bool) :
    S c (Fin.cons a w) (Fin.cons b u) 0 = xor ((w ⟨0, hℓ⟩ == c) && u ⟨0, hℓ⟩) b := by
  have hlt : (0 : Fin (ℓ + 1)).val + 1 < ℓ + 1 := by simp; omega
  rw [S_apply_lt c (Fin.cons a w) (Fin.cons b u) hlt, Fin.cons_zero]
  have hidx : (⟨(0 : Fin (ℓ + 1)).val + 1, hlt⟩ : Fin (ℓ + 1)) = (⟨0, hℓ⟩ : Fin ℓ).succ := by
    ext; simp
  rw [hidx, Fin.cons_succ, Fin.cons_succ]

theorem S_iterate_cons_of_ne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool) (w u : Fin ℓ → Bool)
    (hc : c ≠ w ⟨0, hℓ⟩) (n : ℕ) :
    (S c (Fin.cons a w))^[n] (Fin.cons b u) = Fin.cons b ((S c w)^[n] u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero, S_cons_zero hℓ]
      have hbeq : (w ⟨0, hℓ⟩ == c) = false := beq_false_of_ne hc.symm
      simp [hbeq]
    · rw [Fin.cons_succ, S_cons_succ]

theorem cycleLen_cons_of_ne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool) (w u : Fin ℓ → Bool)
    (hc : c ≠ w ⟨0, hℓ⟩) :
    cycleLen c (Fin.cons a w) (Fin.cons b u) = cycleLen c w u := by
  apply Nat.dvd_antisymm
  · rw [cycleLen_dvd_iff, S_iterate_cons_of_ne hℓ a b c w u hc, iterate_cycleLen]
  · simpa only [suffixOf_cons] using
      cycleLen_suffixOf_dvd (Nat.le_succ ℓ) c (Fin.cons a w) (Fin.cons b u)

private def headParity {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : Bool) (w u : Fin ℓ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (headParity hℓ c w u n) (((S c w)^[n] u) ⟨0, hℓ⟩)

private lemma headParity_eq_decide_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : Bool)
    (w u : Fin ℓ → Bool) (n : ℕ) :
    headParity hℓ c w u n =
      decide (Odd ((Finset.range n).filter
        (fun i ↦ ((S c w)^[i] u) ⟨0, hℓ⟩ = true)).card) := by
  induction n with
  | zero => simp [headParity]
  | succ n ih =>
    rw [headParity, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hbit : ((S c w)^[n] u) ⟨0, hℓ⟩ = true
    · have hnotin :
          n ∉ (Finset.range n).filter (fun i ↦ ((S c w)^[i] u) ⟨0, hℓ⟩ = true) := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbit h), Finset.card_insert_of_notMem hnotin,
        hbit, Bool.xor_true]
      simp only [Nat.odd_add_one, decide_not]
    · have hfalse : ((S c w)^[n] u) ⟨0, hℓ⟩ = false := Bool.eq_false_iff.mpr hbit
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbit), hfalse, Bool.xor_false]

private lemma S_iterate_cons_of_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool) (w u : Fin ℓ → Bool)
    (hc : c = w ⟨0, hℓ⟩) (n : ℕ) :
    (S c (Fin.cons a w))^[n] (Fin.cons b u) =
      Fin.cons (xor b (headParity hℓ c w u n)) ((S c w)^[n] u) := by
  induction n with
  | zero => simp [headParity]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', headParity]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero, S_cons_zero hℓ]
      have hbeq : (w ⟨0, hℓ⟩ == c) = true := beq_iff_eq.mpr hc.symm
      rw [hbeq, Bool.true_and]
      cases ((S c w)^[n] u) ⟨0, hℓ⟩ <;> cases b <;> cases headParity hℓ c w u n <;> rfl
    · rw [Fin.cons_succ, S_cons_succ]

/-- Remark `\label{promoted-footnote}` (state after `L = cycleLen c w u` steps). -/
theorem S_iterate_cons_cycleLen_of_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool)
    (w u : Fin ℓ → Bool) (hc : c = w ⟨0, hℓ⟩) :
    (S c (Fin.cons a w))^[cycleLen c w u] (Fin.cons b u) =
      Fin.cons (xor b (decide (Odd (cycleFirstOnes hℓ c w u)))) u := by
  rw [S_iterate_cons_of_eq hℓ a b c w u hc, headParity_eq_decide_odd,
    ← cycleFirstOnes_eq_range, iterate_cycleLen]

/-- Remark `\label{promoted-footnote}`: exact cycle length under cons when `c = w_0`. -/
theorem cycleLen_cons_of_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool) (w u : Fin ℓ → Bool)
    (hc : c = w ⟨0, hℓ⟩) :
    cycleLen c (Fin.cons a w) (Fin.cons b u) =
      if Odd (cycleFirstOnes hℓ c w u) then 2 * cycleLen c w u else cycleLen c w u := by
  set L := cycleLen c w u
  set M := cycleLen c (Fin.cons a w) (Fin.cons b u)
  have hLdvdM : L ∣ M := by
    simpa only [suffixOf_cons] using
      cycleLen_suffixOf_dvd (Nat.le_succ ℓ) c (Fin.cons a w) (Fin.cons b u)
  by_cases hodd : Odd (cycleFirstOnes hℓ c w u)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
    have hLstep : (S c (Fin.cons a w))^[L] (Fin.cons b u) = Fin.cons (!b) u := by
      rw [S_iterate_cons_cycleLen_of_eq hℓ a b c w u hc, decide_eq_true hodd, Bool.xor_true]
    have h2Lstep : (S c (Fin.cons a w))^[2 * L] (Fin.cons b u) = Fin.cons b u := by
      rw [two_mul, Function.iterate_add_apply, hLstep,
        S_iterate_cons_cycleLen_of_eq hℓ a (!b) c w u hc, decide_eq_true hodd,
        Bool.xor_true, Bool.not_not]
    have hMdvd2L : M ∣ 2 * L := (cycleLen_dvd_iff c (Fin.cons a w) (Fin.cons b u)).mpr h2Lstep
    have hMndvdL : ¬ (M ∣ L) := by
      rw [cycleLen_dvd_iff, hLstep]
      intro heq
      have h0 := congr_fun heq 0
      simp only [Fin.cons_zero] at h0
      exact (Bool.not_eq_self b).mp h0
    rcases hLdvdM with ⟨q, hq⟩
    have hq2 : q ∣ 2 := by
      rw [hq, mul_comm 2 L] at hMdvd2L
      exact (Nat.mul_dvd_mul_iff_left (cycleLen_pos c w u)).mp hMdvd2L
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
      rw [hq0, mul_zero] at hq
      exact (cycleLen_pos c (Fin.cons a w) (Fin.cons b u)).ne' hq
    have hq_ne1 : q ≠ 1 := fun hq1 ↦ hMndvdL (by rw [hq, hq1, mul_one])
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    rw [hq, show q = 2 by omega, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    have hLstep : (S c (Fin.cons a w))^[L] (Fin.cons b u) = Fin.cons b u := by
      rw [S_iterate_cons_cycleLen_of_eq hℓ a b c w u hc, decide_eq_false hodd, Bool.xor_false]
    have hMdvdL : M ∣ L := (cycleLen_dvd_iff c (Fin.cons a w) (Fin.cons b u)).mpr hLstep
    exact Nat.dvd_antisymm hMdvdL hLdvdM

/-- Remark `\label{promoted-footnote}` (doubling equivalence). -/
theorem cycleLen_cons_eq_two_mul_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool)
    (w u : Fin ℓ → Bool) (hc : c = w ⟨0, hℓ⟩) :
    cycleLen c (Fin.cons a w) (Fin.cons b u) = 2 * cycleLen c w u ↔
      Odd (cycleFirstOnes hℓ c w u) := by
  rw [cycleLen_cons_of_eq hℓ a b c w u hc]
  have hpos : 0 < cycleLen c w u := cycleLen_pos c w u
  split_ifs with hodd
  · simp [hodd]
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hodd⟩

/-- Theorem `\label{power of 2}` (cons doubling dichotomy). -/
theorem cycleLen_cons_eq_or_two_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a b c : Bool)
    (w u : Fin ℓ → Bool) :
    cycleLen c (Fin.cons a w) (Fin.cons b u) = cycleLen c w u ∨
      cycleLen c (Fin.cons a w) (Fin.cons b u) = 2 * cycleLen c w u := by
  by_cases hc : c = w ⟨0, hℓ⟩
  · rw [cycleLen_cons_of_eq hℓ a b c w u hc]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl (cycleLen_cons_of_ne hℓ a b c w u hc)

theorem cycleLen_eq_one_of_le_one {ℓ : ℕ} (hℓ : ℓ ≤ 1) (a : Bool)
    (w u : Fin ℓ → Bool) : cycleLen a w u = 1 := by
  have hS : (S a w)^[1] u = u := by
    rw [Function.iterate_one]
    ext i
    rw [S_apply]
    have hnot : ¬ (i.val + 1 < ℓ) := by have := i.isLt; omega
    simp [hnot]
  exact Nat.eq_one_of_dvd_one ((cycleLen_dvd_iff a w u).mpr hS)

/-- Theorem `\label{power of 2}`: every cycle of `S_0(w)` and `S_1(w)` has length a power
of `2`. -/
theorem cycleLen_is_pow_two {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    ∃ m : ℕ, cycleLen a w u = 2 ^ m := by
  induction ℓ with
  | zero => exact ⟨0, by simp [cycleLen_eq_one_of_le_one]⟩
  | succ ℓ ih =>
    cases ℓ with
    | zero => exact ⟨0, by simp [cycleLen_eq_one_of_le_one]⟩
    | succ k =>
      obtain ⟨m, hm⟩ := ih (Fin.tail w) (Fin.tail u)
      have hcons := cycleLen_cons_eq_or_two_mul (by omega : 1 ≤ k + 1)
        (w 0) (u 0) a (Fin.tail w) (Fin.tail u)
      rw [Fin.cons_self_tail, Fin.cons_self_tail] at hcons
      rcases hcons with h | h
      · exact ⟨m, h.trans hm⟩
      · exact ⟨m + 1, by rw [h, hm, pow_succ']⟩

/-! ### Constant words,
and `\label{single-run}` -/

/-- The constant word `a^ℓ` of length `ℓ`. -/
def constWord (ℓ : ℕ) (a : Bool) : Fin ℓ → Bool :=
  fun _ ↦ a

@[simp]
lemma constWord_apply (ℓ : ℕ) (a : Bool) (i : Fin ℓ) : constWord ℓ a i = a := by rfl

lemma constWord_cons {ℓ : ℕ} (a : Bool) :
    Fin.cons a (constWord ℓ a) = constWord (ℓ + 1) a := by
  ext i
  exact Fin.cases (by simp) (fun _ ↦ by simp) i

lemma unitLast_cons_false {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fin.cons false (unitLast (ℓ := ℓ)) = unitLast (ℓ := ℓ + 1) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hne : ℓ ≠ 0 := by omega
    simp [unitLast_apply, hne]
  · simp [unitLast_apply]

theorem S_constWord_not {ℓ : ℕ} (a : Bool) (u : Fin ℓ → Bool) :
    S (!a) (constWord ℓ a) u = u := by
  ext i
  rw [S_apply]
  split_ifs with h
  · rw [constWord_apply]
    cases a <;> simp
  · rfl

/-- Characteristic-`2` binomial shift identity for `(S_a(a^ℓ))^{2^m}`. -/
theorem S_constWord_iterate_pow_two {ℓ : ℕ} (m : ℕ) (a : Bool) (u : Fin ℓ → Bool)
    (i : Fin ℓ) :
    ((S a (constWord ℓ a))^[2 ^ m] u) i =
      if h : i.val + 2 ^ m < ℓ then xor (u ⟨i.val + 2 ^ m, h⟩) (u i) else u i := by
  induction m generalizing u i with
  | zero =>
    rw [pow_zero, Function.iterate_one, S_apply]
    split_ifs with h
    · simp [constWord_apply]
    · rfl
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    rw [hpow, Function.iterate_add_apply]
    let v := (S a (constWord ℓ a))^[2 ^ m] u
    change ((S a (constWord ℓ a))^[2 ^ m] v) i = _
    rw [ih v i]
    by_cases h1 : i.val + 2 ^ m < ℓ
    · have hv2 := ih u i
      simp only [h1, ↓reduceDIte] at hv2
      by_cases h2 : i.val + (2 ^ m + 2 ^ m) < ℓ
      · have h12 : (⟨i.val + 2 ^ m, h1⟩ : Fin ℓ).val + 2 ^ m < ℓ := by dsimp; omega
        have hv1 := ih u ⟨i.val + 2 ^ m, h1⟩
        have hidx : (⟨(⟨i.val + 2 ^ m, h1⟩ : Fin ℓ).val + 2 ^ m, h12⟩ : Fin ℓ) =
            ⟨i.val + (2 ^ m + 2 ^ m), h2⟩ := Fin.ext (Nat.add_assoc _ _ _)
        simp only [h12, ↓reduceDIte, hidx] at hv1
        simp only [h1, h2, ↓reduceDIte]
        change xor (v ⟨i.val + 2 ^ m, h1⟩) (v i) = _
        dsimp only [v]
        rw [hv1, hv2]
        cases u ⟨i.val + (2 ^ m + 2 ^ m), h2⟩ <;> cases u ⟨i.val + 2 ^ m, h1⟩ <;>
          cases u i <;> rfl
      · have hnot : ¬ ((⟨i.val + 2 ^ m, h1⟩ : Fin ℓ).val + 2 ^ m < ℓ) := by dsimp; omega
        have hv1 := ih u ⟨i.val + 2 ^ m, h1⟩
        simp only [hnot, ↓reduceDIte] at hv1
        simp only [h1, h2, ↓reduceDIte]
        change xor (v ⟨i.val + 2 ^ m, h1⟩) (v i) = _
        dsimp only [v]
        rw [hv1, hv2]
        cases u ⟨i.val + 2 ^ m, h1⟩ <;> cases u i <;> rfl
    · have h2 : ¬ (i.val + (2 ^ m + 2 ^ m) < ℓ) := by omega
      have hv2 := ih u i
      simp only [h1, h2, ↓reduceDIte] at hv2 ⊢
      exact hv2

theorem cycleLen_constWord_dvd {ℓ : ℕ} (a : Bool) (u : Fin ℓ → Bool) :
    cycleLen a (constWord ℓ a) u ∣ 2 ^ Nat.clog 2 ℓ := by
  rw [cycleLen_dvd_iff]
  ext i
  rw [S_constWord_iterate_pow_two]
  have hle : ℓ ≤ 2 ^ Nat.clog 2 ℓ := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  have hnot : ¬ (i.val + 2 ^ Nat.clog 2 ℓ < ℓ) := by omega
  simp only [hnot, ↓reduceDIte]

theorem cycleLen_constWord_le {ℓ : ℕ} (a : Bool) (u : Fin ℓ → Bool) :
    cycleLen a (constWord ℓ a) u ≤ 2 ^ Nat.clog 2 ℓ :=
  Nat.le_of_dvd (by positivity) (cycleLen_constWord_dvd a u)

/-- Corollary `\label{single-run-cycle-length}`:
`\Lambda_a(a^\ell)(u) = 2^{\lceil \log_2 \ell \rceil}` for any word `u` with last letter `1`. -/
theorem cycleLen_constWord_of_last_true {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) (u : Fin ℓ → Bool)
    (hu : u ⟨ℓ - 1, by omega⟩ = true) :
    cycleLen a (constWord ℓ a) u = 2 ^ Nat.clog 2 ℓ := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    simpa [Nat.clog_one_right] using cycleLen_eq_one_of_le_one le_rfl a (constWord 1 a) u
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hclog_pos : 0 < Nat.clog 2 ℓ := Nat.clog_pos (by omega) (by omega)
    obtain ⟨m, hclog_eq⟩ := Nat.exists_eq_succ_of_ne_zero hclog_pos.ne'
    have hlt : 2 ^ m < ℓ := by
      by_contra hle; push Not at hle
      exact absurd ((Nat.clog_le_iff_le_pow (by omega)).mpr hle) (by omega)
    have hm_le : 2 ^ m ≤ ℓ - 1 := Nat.le_sub_one_of_lt hlt
    let i₀ : Fin ℓ := ⟨ℓ - 1 - 2 ^ m, lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩
    have hi₀_sum : i₀.val + 2 ^ m = ℓ - 1 := Nat.sub_add_cancel hm_le
    have hi₀_lt : i₀.val + 2 ^ m < ℓ := by rw [hi₀_sum]; omega
    have hi₀_eq : (⟨i₀.val + 2 ^ m, hi₀_lt⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext hi₀_sum
    have hstep_ne : ((S a (constWord ℓ a))^[2 ^ m] u) i₀ ≠ u i₀ := by
      rw [S_constWord_iterate_pow_two]
      simp only [hi₀_lt, ↓reduceDIte, hi₀_eq, hu]
      cases u i₀ <;> decide
    have hndvd : ¬ (cycleLen a (constWord ℓ a) u ∣ 2 ^ m) := by
      rw [cycleLen_dvd_iff]; exact fun heq ↦ hstep_ne (congr_fun heq i₀)
    obtain ⟨k, hk⟩ := cycleLen_is_pow_two a (constWord ℓ a) u
    have hdvd : 2 ^ k ∣ 2 ^ (m + 1) := by
      rw [← hk, ← Nat.succ_eq_add_one, ← hclog_eq]; exact cycleLen_constWord_dvd a u
    have hmk : m + 1 ≤ k := by
      by_contra hlt_k
      exact hndvd (by rw [hk]; exact Nat.pow_dvd_pow 2 (by omega : k ≤ m))
    have hpow_le : 2 ^ k ≤ 2 ^ (m + 1) := Nat.le_of_dvd (by positivity) hdvd
    have hkm1 : k ≤ m + 1 := by
      by_contra hgt
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : m + 1 < k)
      omega
    rw [hk, hclog_eq, Nat.succ_eq_add_one, show k = m + 1 by omega]

/-- Lemma `\label{cycle-length}`:
`\Lambda_a(a^\ell)(0^{\ell-1}1) = 2^{\lceil \log_2 \ell \rceil}`. -/
theorem cycleLen_constWord_unitLast {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) :
    cycleLen a (constWord ℓ a) unitLast = 2 ^ Nat.clog 2 ℓ := by
  refine cycleLen_constWord_of_last_true hℓ a unitLast ?_
  simp [unitLast_apply, Nat.sub_add_cancel hℓ]

/-- Lemma `\label{single-run}`: the `S_a(a^\ell)`-cycle of `0^{\ell-1}1` has an odd number of
words starting with `1` iff `\ell` is a power of `2`. -/
theorem odd_cycleFirstOnes_constWord_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Bool) :
    Odd (cycleFirstOnes hℓ a (constWord ℓ a) unitLast) ↔ ∃ m : ℕ, ℓ = 2 ^ m := by
  have hc : a = (constWord ℓ a) ⟨0, hℓ⟩ := by simp [constWord_apply]
  rw [← cycleLen_cons_eq_two_mul_iff hℓ a false a (constWord ℓ a) unitLast hc,
    constWord_cons, unitLast_cons_false hℓ,
    cycleLen_constWord_unitLast (by omega : 1 ≤ ℓ + 1) a,
    cycleLen_constWord_unitLast hℓ a, mul_comm, ← pow_succ]
  have hpow :
      2 ^ Nat.clog 2 (ℓ + 1) = 2 ^ (Nat.clog 2 ℓ + 1) ↔
        Nat.clog 2 (ℓ + 1) = Nat.clog 2 ℓ + 1 :=
    (Nat.pow_right_injective (by omega : 1 < 2)).eq_iff
  rw [hpow]
  constructor
  · intro h
    refine ⟨Nat.clog 2 ℓ, ?_⟩
    exact ((Nat.clog_lt_clog_succ_iff (by omega : 1 < 2)).mp (by omega)).symm
  · rintro ⟨m, rfl⟩
    have hclog_pow : Nat.clog 2 (2 ^ m) = m := Nat.clog_pow 2 m (by omega)
    have hlt : Nat.clog 2 (2 ^ m) < Nat.clog 2 (2 ^ m + 1) :=
      (Nat.clog_lt_clog_succ_iff (by omega : 1 < 2)).mpr (by rw [hclog_pow])
    have hle : Nat.clog 2 (2 ^ m + 1) ≤ m + 1 := by
      refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ, mul_two]
      omega
    rw [hclog_pow] at hlt ⊢
    omega

end

end Papers.arxiv_2411_09819
