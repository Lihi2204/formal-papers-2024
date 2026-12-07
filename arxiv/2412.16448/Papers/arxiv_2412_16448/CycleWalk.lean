module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2412_16448.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort

/-!
# Walks on a Discrete Cycle and the Zig-Zag Dichotomy

This module formalizes Section 4 of Cosmas Kravaris, *"Lower bounds for the universal TSP on the
plane"* (`main.tex`, lines 379–451):

1. **Cycle metric on `ZMod M`**: `cycleDist`, together with symmetry, triangle inequality,
   diameter bound `cycleDist_le_half`, unit-step property `cycleDist_step_one`, and geodesic
   characterization `cycleDist_eq_iff_add_or_sub` / `geodesic_walk_exists`.
2. **Oscillation classification**: `IsNoOscillation` and `IsLargeOscillation` with respect to the
   oscillation window `Δ = s^2`, and the cardinality bound `card_noOscSet_le`.
3. **Zig-zag dichotomy**: `CycleWalkDichotomy` and `cycle_walk_dichotomy`, proving under standard
   Lean axioms that any unit-step walk of length `K ≥ max (M * s) (2 * s^3)` on `ZMod M`
   (`M > 180^2`, `s ≥ 1`) either oscillates `m > K / (M * s)` times between some center `a` and
   `a ± (s^2 + 1)`, or repeats some vertex `m ≥ s / 9` times within a subinterval of length `s^3`.

## Main declarations

- `Papers.arxiv_2412_16448.cycleDist`: shortest cyclic distance on `ZMod M`.
- `Papers.arxiv_2412_16448.CycleWalkDichotomy`: the two-case zig-zag / clustering dichotomy.
- `Papers.arxiv_2412_16448.cycle_walk_dichotomy`: proof of the dichotomy via oscillation
  classification and pigeonhole arguments.

## Source correspondence

- `main.tex`, Section 4 (lines 379–451).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Cycle distance on `ZMod M` -/

/-- Shortest cyclic distance between two vertices `x, y : ZMod M`. -/
def cycleDist {M : ℕ} (x y : ZMod M) : ℕ :=
  min (x - y).val (y - x).val

@[simp]
theorem cycleDist_self {M : ℕ} (x : ZMod M) : cycleDist x x = 0 := by
  simp [cycleDist]

theorem cycleDist_comm {M : ℕ} (x y : ZMod M) : cycleDist x y = cycleDist y x :=
  Nat.min_comm _ _

theorem cycleDist_eq_zero_iff {M : ℕ} (x y : ZMod M) :
    cycleDist x y = 0 ↔ x = y := by
  simp only [cycleDist, Nat.min_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

/-- Every pair of vertices in `ZMod M` (`M > 0`) lies at cyclic distance at most `M / 2`. -/
theorem cycleDist_le_half {M : ℕ} [NeZero M] (x y : ZMod M) : cycleDist x y ≤ M / 2 := by
  unfold cycleDist
  set u : ZMod M := x - y
  have hneg : y - x = -u := by simp [u]
  rw [hneg]
  by_cases hu : u = 0
  · simp [hu]
  · rw [ZMod.neg_val]
    simp only [hu, ↓reduceIte]
    have hlt : u.val < M := ZMod.val_lt u
    omega

private theorem min_sub_val_le_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    min (a - b).val (b - a).val ≤ a.val + b.val := by
  by_cases h : b.val ≤ a.val
  · have hlt : a.val - b.val < M := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)
    have hcast : ((a.val - b.val : ℕ) : ZMod M) = a - b := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (a - b).val = a.val - b.val := by
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact le_trans (Nat.min_le_left _ _) (by omega)
  · push Not at h
    have hlt : b.val - a.val < M := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b)
    have hcast : ((b.val - a.val : ℕ) : ZMod M) = b - a := by
      rw [Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (b - a).val = b.val - a.val := by
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact le_trans (Nat.min_le_right _ _) (by omega)

/-- Triangle inequality for `cycleDist`. -/
theorem cycleDist_triangle {M : ℕ} [NeZero M] (x y z : ZMod M) :
    cycleDist x z ≤ cycleDist x y + cycleDist y z := by
  set u : ZMod M := x - y
  set v : ZMod M := y - z
  have hxz : x - z = u + v := by simp [u, v]
  have hzx : z - x = -u + -v := by simp [u, v]
  have h1 : cycleDist x z ≤ u.val + v.val := by
    have hmod : (u + v).val ≤ u.val + v.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    exact le_trans (by rw [cycleDist, hxz]; exact Nat.min_le_left _ _) hmod
  have h2 : cycleDist x z ≤ (-u).val + (-v).val := by
    have hmod : (-u + -v).val ≤ (-u).val + (-v).val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    exact le_trans (by rw [cycleDist, hzx]; exact Nat.min_le_right _ _) hmod
  have h3 : cycleDist x z ≤ u.val + (-v).val := by
    have hm := min_sub_val_le_add u (-v)
    have hsub1 : u - -v = x - z := by simp [u, v]
    have hsub2 : -v - u = z - x := by simp [u, v]
    rwa [hsub1, hsub2] at hm
  have h4 : cycleDist x z ≤ (-u).val + v.val := by
    have hm := min_sub_val_le_add (-u) v
    have hsub1 : -u - v = z - x := by simp [u, v]
    have hsub2 : v - -u = x - z := by simp [u, v]
    rw [hsub1, hsub2, Nat.min_comm] at hm
    exact hm
  unfold cycleDist
  have hneg_u : y - x = -u := by simp [u]
  have hneg_v : z - y = -v := by simp [v]
  rw [hneg_u, hneg_v]
  change cycleDist x z ≤ min u.val (-u).val + min v.val (-v).val
  rcases le_total u.val (-u).val with hu | hu <;>
    rcases le_total v.val (-v).val with hv | hv
  · simpa [Nat.min_eq_left hu, Nat.min_eq_left hv] using h1
  · simpa [Nat.min_eq_left hu, Nat.min_eq_right hv] using h3
  · simpa [Nat.min_eq_right hu, Nat.min_eq_left hv] using h4
  · simpa [Nat.min_eq_right hu, Nat.min_eq_right hv] using h2

/-- Adjacent steps `±1` on a cycle of length `M ≥ 3` have `cycleDist` equal to `1`. -/
theorem cycleDist_step_one {M : ℕ} (hM : 3 ≤ M) {x y : ZMod M}
    (h : y - x ∈ ({1, -1} : Set (ZMod M))) : cycleDist x y = 1 := by
  have : NeZero M := ⟨by omega⟩
  have h1val : (1 : ZMod M).val = 1 := by
    have hcast : ((1 : ℕ) : ZMod M) = 1 := Nat.cast_one
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hm1val : (-1 : ZMod M).val = M - 1 := by
    rw [ZMod.neg_val]
    have hne : (1 : ZMod M) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [h1val, ZMod.val_zero] at this
      omega
    simp [hne, h1val]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  unfold cycleDist
  rcases h with hyx | hyx
  · have hxy : x - y = -1 := by
      have : -(y - x) = -1 := congrArg Neg.neg hyx
      simpa using this
    rw [hxy, hyx, hm1val, h1val]
    omega
  · have hxy : x - y = 1 := by
      calc
        x - y = -(y - x) := by ring
        _ = -(-1) := by rw [hyx]
        _ = 1 := neg_neg 1
    rw [hxy, hyx, h1val, hm1val]
    omega

/-- Characterization of vertices at cyclic distance `d ≤ M / 2` from `a`. -/
theorem cycleDist_eq_iff_add_or_sub {M : ℕ} [NeZero M] {a b : ZMod M} {d : ℕ} (hd : d ≤ M / 2) :
    cycleDist a b = d ↔ b = a + (d : ZMod M) ∨ b = a - (d : ZMod M) := by
  have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hdM : d < M := by omega
  have hdval : (d : ZMod M).val = d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdM]
  constructor
  · intro hdist
    unfold cycleDist at hdist
    have hcases : (a - b).val = d ∨ (b - a).val = d := by omega
    rcases hcases with hab | hba
    · right
      have heq : a - b = (d : ZMod M) := ZMod.val_injective M (hab.trans hdval.symm)
      calc
        b = a - (a - b) := by ring
        _ = a - (d : ZMod M) := by rw [heq]
    · left
      have heq : b - a = (d : ZMod M) := ZMod.val_injective M (hba.trans hdval.symm)
      calc
        b = a + (b - a) := by ring
        _ = a + (d : ZMod M) := by rw [heq]
  · rintro (rfl | rfl)
    · by_cases hd0 : d = 0
      · simp [hd0]
      · have hdne : (d : ZMod M) ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [hdval, ZMod.val_zero] at this
          exact hd0 this
        unfold cycleDist
        have h1 : a - (a + (d : ZMod M)) = -(d : ZMod M) := by ring
        have h2 : a + (d : ZMod M) - a = (d : ZMod M) := by ring
        rw [h1, h2, ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hdne), hdval]
        omega
    · rw [cycleDist_comm]
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hdne : (d : ZMod M) ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [hdval, ZMod.val_zero] at this
          exact hd0 this
        unfold cycleDist
        have h1 : a - (a - (d : ZMod M)) = (d : ZMod M) := by ring
        have h2 : a - (d : ZMod M) - a = -(d : ZMod M) := by ring
        rw [h1, h2, ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hdne), hdval]
        omega

/-- Geodesic path characterization for `cycleDist a b = d ≤ M / 2`: there exists a unit step
`step ∈ {1, -1}` reaching `b` from `a` in `d` steps with `cycleDist a (a + k • step) = k` for all
`k ≤ d`. -/
theorem geodesic_walk_exists {M : ℕ} [NeZero M] {a b : ZMod M} {d : ℕ}
    (hd : d ≤ M / 2) (hab : cycleDist a b = d) :
    ∃ step : ZMod M, step ∈ ({1, -1} : Set (ZMod M)) ∧
      b = a + d • step ∧ ∀ k ≤ d, cycleDist a (a + k • step) = k := by
  rcases (cycleDist_eq_iff_add_or_sub hd).mp hab with rfl | rfl
  · refine ⟨1, Or.inl rfl, by simp, fun k hk ↦ ?_⟩
    rw [nsmul_eq_mul, mul_one]
    exact (cycleDist_eq_iff_add_or_sub (le_trans hk hd)).mpr (Or.inl rfl)
  · refine ⟨-1, Or.inr rfl, ?_, fun k hk ↦ ?_⟩
    · simp [sub_eq_add_neg]
    · have hksub : a + k • (-1 : ZMod M) = a - (k : ZMod M) := by simp [sub_eq_add_neg]
      rw [hksub]
      exact (cycleDist_eq_iff_add_or_sub (le_trans hk hd)).mpr (Or.inr rfl)

private theorem discrete_ivt {f : ℕ → ℕ} {lo hi r : ℕ} (hlohi : lo ≤ hi) (hlo : f lo = 0)
    (hr : r ≤ f hi) (hstep : ∀ t, lo ≤ t → t < hi → f (t + 1) ≤ f t + 1) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = r := by
  induction hi with
  | zero =>
    have h0 : lo = 0 := by omega
    subst h0
    rw [hlo] at hr
    exact ⟨0, le_rfl, le_rfl, by omega⟩
  | succ m ih =>
    by_cases hlm : lo ≤ m
    · by_cases hrm : r ≤ f m
      · rcases ih hlm hrm (fun t ht1 ht2 ↦ hstep t ht1 (by omega)) with ⟨t, ht1, ht2, hft⟩
        exact ⟨t, ht1, by omega, hft⟩
      · have hsm := hstep m hlm (Nat.lt_succ_self m)
        exact ⟨m + 1, hlohi, le_rfl, by omega⟩
    · have heq : lo = m + 1 := by omega
      subst heq
      rw [hlo] at hr
      exact ⟨m + 1, le_rfl, le_rfl, by omega⟩

/-! ### Oscillation classification along a walk -/

/-- Time `i` is a **time of no oscillation** if the walk never visits `a i` again after `i`. -/
@[expose] def IsNoOscillation (M K : ℕ) (a : Fin K → ZMod M) (i : Fin K) : Prop :=
  ∀ j : Fin K, i < j → a j ≠ a i

/-- Time `i` is a **time of large oscillation** (with window `Δ = s^2`) if `a i` is visited again
at a first subsequent time `j₂ > i`, and at some intermediate time `i < j < j₂` the walk has
`cycleDist (a j) (a i) > s^2`. -/
@[expose] def IsLargeOscillation (M K s : ℕ) (a : Fin K → ZMod M) (i : Fin K) : Prop :=
  ∃ j₂ : Fin K, i < j₂ ∧ a j₂ = a i ∧
    (∀ j' : Fin K, i < j' → j' < j₂ → a j' ≠ a i) ∧
    ∃ j : Fin K, i < j ∧ j < j₂ ∧ s ^ 2 < cycleDist (a j) (a i)

private noncomputable def noOscSet (M K : ℕ) (a : Fin K → ZMod M) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (IsNoOscillation M K a)

private theorem mem_noOscSet {M K : ℕ} {a : Fin K → ZMod M} {i : Fin K} :
    i ∈ noOscSet M K a ↔ IsNoOscillation M K a i := by
  classical
  simp [noOscSet]

private noncomputable def largeOscSet (M K s : ℕ) (a : Fin K → ZMod M) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (IsLargeOscillation M K s a)

private theorem mem_largeOscSet {M K s : ℕ} {a : Fin K → ZMod M} {i : Fin K} :
    i ∈ largeOscSet M K s a ↔ IsLargeOscillation M K s a i := by
  classical
  simp [largeOscSet]

private noncomputable def badSet (M K s : ℕ) (a : Fin K → ZMod M) : Finset (Fin K) :=
  largeOscSet M K s a ∪ noOscSet M K a

private theorem mem_badSet {M K s : ℕ} {a : Fin K → ZMod M} {i : Fin K} :
    i ∈ badSet M K s a ↔ IsLargeOscillation M K s a i ∨ IsNoOscillation M K a i := by
  simp [badSet, mem_largeOscSet, mem_noOscSet]

private theorem noOscillation_injOn {M K : ℕ} {a : Fin K → ZMod M} :
    Set.InjOn a {i : Fin K | IsNoOscillation M K a i} := by
  intro i₁ hi₁ i₂ hi₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq.symm (hi₁ i₂ hlt)
  · rfl
  · exact absurd heq (hi₂ i₁ hgt)

private theorem card_noOscSet_le {M K : ℕ} [NeZero M] (a : Fin K → ZMod M) :
    (noOscSet M K a).card ≤ M := by
  have hinj : Set.InjOn a ↑(noOscSet M K a) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, mem_noOscSet] at hi₁ hi₂
    exact noOscillation_injOn hi₁ hi₂ heq
  calc
    (noOscSet M K a).card = ((noOscSet M K a).image a).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ _
    _ = M := ZMod.card M

private theorem card_le_mul_max_fiber_subset {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (ht : t.Nonempty) (f : α → β)
    (hmaps : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun x ↦ f x = y)).card := by
  rcases Finset.exists_max_image t (fun y ↦ (s.filter (fun x ↦ f x = y)).card) ht with
    ⟨y₀, hy₀t, hy₀⟩
  refine ⟨y₀, hy₀t, ?_⟩
  calc
    s.card = ∑ y ∈ t, (s.filter (fun x ↦ f x = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx ↦ hmaps x hx)
    _ ≤ ∑ _y ∈ t, (s.filter (fun x ↦ f x = y₀)).card :=
      Finset.sum_le_sum (fun y hy ↦ hy₀ y hy)
    _ = t.card * (s.filter (fun x ↦ f x = y₀)).card := by simp

private theorem largeOscillation_first_exit {M K s : ℕ} (hM : 3 ≤ M)
    {a : Fin K → ZMod M}
    (hstep : ∀ j : Fin (K - 1),
      a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M)))
    {i : Fin K} (hi : IsLargeOscillation M K s a i) :
    ∃ j : Fin K, i < j ∧
      (a j = a i + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
        a j = a i - ((s ^ 2 + 1 : ℕ) : ZMod M)) ∧
      (∀ i₂ : Fin K, i < i₂ → a i₂ = a i → j < i₂) := by
  classical
  have : NeZero M := ⟨by omega⟩
  rcases hi with ⟨j₂, hij₂, haj₂, hmin_ret, j₀, hij₀, hj₀j₂, hfar₀⟩
  let S : Finset (Fin K) :=
    Finset.univ.filter (fun j : Fin K ↦ i < j ∧ s ^ 2 < cycleDist (a j) (a i))
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hij₀, hfar₀⟩
  have hSne : S.Nonempty := ⟨j₀, hj₀S⟩
  obtain ⟨j, hjS, hjmin⟩ : ∃ j ∈ S, ∀ x ∈ S, j ≤ x :=
    ⟨S.min' hSne, Finset.min'_mem S hSne, fun x hx ↦ Finset.min'_le S x hx⟩
  rw [Finset.mem_filter] at hjS
  rcases hjS with ⟨_, hij, hfar⟩
  have hj_le_j₀ : j ≤ j₀ := hjmin j₀ hj₀S
  have hij_lt : i.1 < j.1 := Fin.mk_lt_mk.mp hij
  have hprev_le : cycleDist (a ⟨j.1 - 1, by omega⟩) (a i) ≤ s ^ 2 := by
    by_cases hprev_eq : (⟨j.1 - 1, by omega⟩ : Fin K) = i
    · rw [hprev_eq, cycleDist_self]
      exact Nat.zero_le _
    · by_contra hgt
      push Not at hgt
      have hne_val : j.1 - 1 ≠ i.1 := fun h ↦ hprev_eq (Fin.ext h)
      have hmem : (⟨j.1 - 1, by omega⟩ : Fin K) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), hgt⟩
      have hle : j.1 ≤ j.1 - 1 := Fin.mk_le_mk.mp (hjmin _ hmem)
      omega
  have hstep_j : cycleDist (a j) (a ⟨j.1 - 1, by omega⟩) = 1 := by
    have hs1 := hstep ⟨j.1 - 1, by omega⟩
    have hj_idx : (⟨(j.1 - 1) + 1, by omega⟩ : Fin K) = j := by
      ext
      dsimp only
      omega
    rw [hj_idx] at hs1
    exact (cycleDist_comm _ _).trans (cycleDist_step_one hM hs1)
  have htri : cycleDist (a j) (a i) ≤ s ^ 2 + 1 := by
    calc
      cycleDist (a j) (a i) ≤
          cycleDist (a j) (a ⟨j.1 - 1, by omega⟩) +
            cycleDist (a ⟨j.1 - 1, by omega⟩) (a i) :=
        cycleDist_triangle _ _ _
      _ ≤ 1 + s ^ 2 := by
        rw [hstep_j]
        exact Nat.add_le_add_left hprev_le 1
      _ = s ^ 2 + 1 := Nat.add_comm _ _
  have hdist_eq : cycleDist (a j) (a i) = s ^ 2 + 1 := by omega
  have hdist_comm : cycleDist (a i) (a j) = s ^ 2 + 1 := by
    rw [cycleDist_comm, hdist_eq]
  have hhalf : s ^ 2 + 1 ≤ M / 2 := by
    rw [← hdist_comm]
    exact cycleDist_le_half (a i) (a j)
  refine ⟨j, hij, (cycleDist_eq_iff_add_or_sub hhalf).mp hdist_comm,
    fun i₂ hii₂ hai₂ ↦ ?_⟩
  have hj₂_le_i₂ : j₂ ≤ i₂ := by
    by_contra hlt
    push Not at hlt
    exact hmin_ret i₂ hii₂ hlt hai₂
  exact lt_of_lt_of_le (lt_of_le_of_lt hj_le_j₀ hj₀j₂) hj₂_le_i₂

/-! ### Dichotomy statement and case analysis -/

/-- The zig-zag / clustering dichotomy for a walk `a : Fin K → ZMod M` at scale `s`.

Either:
1. There exist `m` with `K < M * s * m`, a vertex `center : ZMod M`, and strictly interleaving
   times `idx₁ 0 < idx₂ 0 < idx₁ 1 < idx₂ 1 < ... < idx₁ (m - 1) < idx₂ (m - 1)` such that
   `a (idx₁ μ) = center` and `a (idx₂ μ) ∈ {center + (s^2 + 1), center - (s^2 + 1)}`, or
2. There exist a subinterval `[start, start + s^3)` of `Fin K` and `m` indices (`s ≤ 9 * m`) inside
   that subinterval where `a` takes the same value `val`. -/
@[expose] def CycleWalkDichotomy (M K s : ℕ) (a : Fin K → ZMod M) : Prop :=
  (∃ (m : ℕ) (center : ZMod M) (idx₁ idx₂ : Fin m → Fin K),
      K < M * s * m ∧
      (∀ μ : Fin m, idx₁ μ < idx₂ μ) ∧
      (∀ μ : Fin (m - 1), idx₂ ⟨μ.1, by omega⟩ < idx₁ ⟨μ.1 + 1, by omega⟩) ∧
      (∀ μ : Fin m, a (idx₁ μ) = center) ∧
      (∀ μ : Fin m, a (idx₂ μ) = center + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
        a (idx₂ μ) = center - ((s ^ 2 + 1 : ℕ) : ZMod M))) ∨
  (∃ (start m : ℕ) (val : ZMod M) (idx : Fin m → Fin K),
      start + s ^ 3 ≤ K ∧
      s ≤ 9 * m ∧
      StrictMono idx ∧
      (∀ μ : Fin m, start ≤ (idx μ).1 ∧ (idx μ).1 < start + s ^ 3) ∧
      (∀ μ : Fin m, a (idx μ) = val))

private theorem cycle_walk_case_one {M K s : ℕ} (hM : 180 ^ 2 < M)
    {a : Fin K → ZMod M}
    (hstep : ∀ j : Fin (K - 1),
      a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M)))
    (hL : K < (largeOscSet M K s a).card * s) :
    CycleWalkDichotomy M K s a := by
  classical
  have : NeZero M := ⟨by omega⟩
  set L : Finset (Fin K) := largeOscSet M K s a
  rcases card_le_mul_max_fiber_subset L Finset.univ Finset.univ_nonempty a
    (fun _ _ ↦ Finset.mem_univ _) with ⟨center, _, hLm⟩
  rw [Finset.card_univ, ZMod.card M] at hLm
  set I : Finset (Fin K) := L.filter (fun i ↦ a i = center)
  set m : ℕ := I.card
  have hKm : K < M * s * m := by
    calc
      K < L.card * s := hL
      _ ≤ (M * m) * s := Nat.mul_le_mul_right s hLm
      _ = M * s * m := by ring
  let emb : Fin m ↪o Fin K := I.orderEmbOfFin rfl
  let idx₁ : Fin m → Fin K := fun μ ↦ emb μ
  have hidx₁_mem : ∀ μ : Fin m, idx₁ μ ∈ I := fun μ ↦ Finset.orderEmbOfFin_mem I rfl μ
  have hex : ∀ μ : Fin m, ∃ j : Fin K, idx₁ μ < j ∧
      (a j = center + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
        a j = center - ((s ^ 2 + 1 : ℕ) : ZMod M)) ∧
      (∀ i₂ : Fin K, idx₁ μ < i₂ → a i₂ = center → j < i₂) := by
    intro μ
    have hmem := Finset.mem_filter.mp (hidx₁_mem μ)
    have hlarge : IsLargeOscillation M K s a (idx₁ μ) := mem_largeOscSet.mp hmem.1
    have hw := largeOscillation_first_exit (by omega) hstep hlarge
    rw [hmem.2] at hw
    exact hw
  let idx₂ : Fin m → Fin K := fun μ ↦ Classical.choose (hex μ)
  have hidx₂_spec : ∀ μ : Fin m, idx₁ μ < idx₂ μ ∧
      (a (idx₂ μ) = center + ((s ^ 2 + 1 : ℕ) : ZMod M) ∨
        a (idx₂ μ) = center - ((s ^ 2 + 1 : ℕ) : ZMod M)) ∧
      (∀ i₂ : Fin K, idx₁ μ < i₂ → a i₂ = center → idx₂ μ < i₂) :=
    fun μ ↦ Classical.choose_spec (hex μ)
  left
  refine ⟨m, center, idx₁, idx₂, hKm, fun μ ↦ (hidx₂_spec μ).1, ?_, ?_, fun μ ↦ (hidx₂_spec μ).2.1⟩
  · intro μ
    have hlt_idx₁ : idx₁ ⟨μ.1, by omega⟩ < idx₁ ⟨μ.1 + 1, by omega⟩ :=
      emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self μ.1))
    have ha_next : a (idx₁ ⟨μ.1 + 1, by omega⟩) = center :=
      (Finset.mem_filter.mp (hidx₁_mem ⟨μ.1 + 1, by omega⟩)).2
    exact (hidx₂_spec ⟨μ.1, by omega⟩).2.2 _ hlt_idx₁ ha_next
  · intro μ
    exact (Finset.mem_filter.mp (hidx₁_mem μ)).2

private theorem card_cycleBall_le {M : ℕ} [NeZero M] (a₀ : ZMod M) (R : ℕ) :
    (Finset.univ.filter (fun x : ZMod M ↦ cycleDist a₀ x ≤ R)).card ≤ 2 * (R + 1) := by
  classical
  let fwd : Finset (ZMod M) := (Finset.range (R + 1)).image (fun k : ℕ ↦ a₀ + (k : ZMod M))
  let bwd : Finset (ZMod M) := (Finset.range (R + 1)).image (fun k : ℕ ↦ a₀ - (k : ZMod M))
  have hsub : Finset.univ.filter (fun x : ZMod M ↦ cycleDist a₀ x ≤ R) ⊆ fwd ∪ bwd := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union]
    unfold cycleDist at hx
    have hcases : (a₀ - x).val ≤ R ∨ (x - a₀).val ≤ R := by
      have := hx.2
      omega
    rcases hcases with h1 | h2
    · right
      rw [Finset.mem_image]
      refine ⟨(a₀ - x).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
    · left
      rw [Finset.mem_image]
      refine ⟨(x - a₀).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
  calc
    (Finset.univ.filter (fun x : ZMod M ↦ cycleDist a₀ x ≤ R)).card ≤ (fwd ∪ bwd).card :=
      Finset.card_le_card hsub
    _ ≤ fwd.card + bwd.card := Finset.card_union_le fwd bwd
    _ ≤ (Finset.range (R + 1)).card + (Finset.range (R + 1)).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (R + 1) := by simp [two_mul]

private theorem block_radius_le {M K s start : ℕ} (hM : 3 ≤ M) (_ : start + s ^ 3 ≤ K)
    {a : Fin K → ZMod M}
    (hstep : ∀ j : Fin (K - 1),
      a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M)))
    (hbad : (Finset.univ.filter (fun i : Fin K ↦
      start ≤ i.1 ∧ i.1 < start + s ^ 3 ∧ i ∈ badSet M K s a)).card < 3 * s ^ 2)
    (i : Fin K) (histart : start ≤ i.1) (hiend : i.1 < start + s ^ 3) :
    cycleDist (a ⟨start, by omega⟩) (a i) ≤ 4 * s ^ 2 + 1 := by
  classical
  have : NeZero M := ⟨by omega⟩
  by_contra hfar
  push Not at hfar
  set a₀ : ZMod M := a ⟨start, by omega⟩
  let f : ℕ → ℕ := fun t ↦ if ht : t < K then cycleDist a₀ (a ⟨t, ht⟩) else 0
  have hf_start : f start = 0 := by
    simp [f, a₀]
  have hf_i : f i.1 = cycleDist a₀ (a i) := by
    simp [f, i.2]
  have hf_step : ∀ t, start ≤ t → t < i.1 → f (t + 1) ≤ f t + 1 := by
    intro t _ hti
    have htK : t < K := by omega
    have ht1K : t + 1 < K := by omega
    simp only [f, htK, ht1K, ↓reduceDIte]
    have h1 : cycleDist (a ⟨t, htK⟩) (a ⟨t + 1, ht1K⟩) = 1 :=
      cycleDist_step_one hM (hstep ⟨t, by omega⟩)
    calc
      cycleDist a₀ (a ⟨t + 1, ht1K⟩) ≤
          cycleDist a₀ (a ⟨t, htK⟩) + cycleDist (a ⟨t, htK⟩) (a ⟨t + 1, ht1K⟩) :=
        cycleDist_triangle _ _ _
      _ = cycleDist a₀ (a ⟨t, htK⟩) + 1 := by rw [h1]
  have hex_t : ∀ r : Fin (3 * s ^ 2 + 1),
      ∃ t : Fin K, start ≤ t.1 ∧ t.1 ≤ i.1 ∧ cycleDist a₀ (a t) = r.1 := by
    intro r
    have hr_le : r.1 ≤ f i.1 := by
      rw [hf_i]
      have := r.2
      omega
    rcases discrete_ivt histart hf_start hr_le hf_step with ⟨t, ht1, ht2, hft⟩
    have htK : t < K := by omega
    simp only [f, htK, ↓reduceDIte] at hft
    exact ⟨⟨t, htK⟩, ht1, ht2, hft⟩
  let u : Fin (3 * s ^ 2 + 1) → Fin K := fun r ↦
    let c : ZMod M := a (Classical.choose (hex_t r))
    let T : Finset (Fin K) :=
      Finset.univ.filter (fun t : Fin K ↦ start ≤ t.1 ∧ t.1 ≤ i.1 ∧ a t = c)
    have hTne : T.Nonempty := by
      refine ⟨Classical.choose (hex_t r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, rfl⟩⟩
      · exact (Classical.choose_spec (hex_t r)).1
      · exact (Classical.choose_spec (hex_t r)).2.1
    T.max' hTne
  have hu_spec : ∀ r : Fin (3 * s ^ 2 + 1),
      start ≤ (u r).1 ∧ (u r).1 ≤ i.1 ∧ cycleDist a₀ (a (u r)) = r.1 ∧
      (∀ t : Fin K, start ≤ t.1 → t.1 ≤ i.1 → a t = a (u r) → t ≤ u r) := by
    intro r
    dsimp [u]
    set t₀ := Classical.choose (hex_t r)
    have ht₀ := Classical.choose_spec (hex_t r)
    set T := Finset.univ.filter (fun t : Fin K ↦ start ≤ t.1 ∧ t.1 ≤ i.1 ∧ a t = a t₀)
    have hTne : T.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀.1, ht₀.2.1, rfl⟩⟩
    have hmem := Finset.mem_filter.mp (Finset.max'_mem T hTne)
    refine ⟨hmem.2.1, hmem.2.2.1, ?_, fun t ht1 ht2 hat ↦ ?_⟩
    · rw [hmem.2.2.2]
      exact ht₀.2.2
    · apply Finset.le_max'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2, hat.trans hmem.2.2.2⟩
  have hu_inj : Function.Injective u := by
    intro r₁ r₂ heq
    have h1 := (hu_spec r₁).2.2.1
    have h2 := (hu_spec r₂).2.2.1
    rw [heq] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hu_bad : ∀ r : Fin (3 * s ^ 2 + 1),
      u r ∈ Finset.univ.filter (fun j : Fin K ↦
        start ≤ j.1 ∧ j.1 < start + s ^ 3 ∧ j ∈ badSet M K s a) := by
    intro r
    rcases hu_spec r with ⟨hu1, hu2, hudist, humax⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, by omega, mem_badSet.mpr ?_⟩
    by_cases hno : IsNoOscillation M K a (u r)
    · exact Or.inr hno
    · left
      unfold IsNoOscillation at hno
      push Not at hno
      let Rset : Finset (Fin K) :=
        Finset.univ.filter (fun w : Fin K ↦ u r < w ∧ a w = a (u r))
      have hRne : Rset.Nonempty := by
        rcases hno with ⟨w, hw1, hw2⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩⟩
      set j₂ : Fin K := Rset.min' hRne
      have hj₂_mem := Finset.mem_filter.mp (Finset.min'_mem Rset hRne)
      have hi_lt_j₂ : i < j₂ := by
        by_contra hle
        have hj₂_le_i : j₂ ≤ i := Fin.not_lt.mp hle
        have hj₂_le_u := humax j₂ (by omega) (Fin.mk_le_mk.mp hj₂_le_i) hj₂_mem.2.2
        exact absurd hj₂_mem.2.1 (not_lt.mpr hj₂_le_u)
      have hj₂_gt : i.1 < j₂.1 := Fin.mk_lt_mk.mp hi_lt_j₂
      have hfar_ui : s ^ 2 < cycleDist (a i) (a (u r)) := by
        have htri := cycleDist_triangle a₀ (a (u r)) (a i)
        rw [cycleDist_comm (a (u r)) (a i)] at htri
        have hr_lt := r.2
        omega
      have hu_lt_i : u r < i := by
        have hne : u r ≠ i := by
          intro heq
          rw [heq] at hudist
          have hr_lt := r.2
          omega
        have hne_val : (u r).1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
        exact Fin.lt_def.mpr (by omega)
      refine ⟨j₂, hj₂_mem.2.1, hj₂_mem.2.2, fun j' hj'1 hj'2 haj' ↦ ?_,
        i, hu_lt_i, hi_lt_j₂, hfar_ui⟩
      have hj'mem : j' ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'1, haj'⟩
      exact absurd (Finset.min'_le Rset j' hj'mem) (not_le.mpr hj'2)
  have hcard_le : (Finset.univ : Finset (Fin (3 * s ^ 2 + 1))).card ≤
      (Finset.univ.filter (fun j : Fin K ↦
        start ≤ j.1 ∧ j.1 < start + s ^ 3 ∧ j ∈ badSet M K s a)).card := by
    calc
      (Finset.univ : Finset (Fin (3 * s ^ 2 + 1))).card =
          (Finset.univ.image u).card := (Finset.card_image_of_injective _ hu_inj).symm
      _ ≤ _ := Finset.card_le_card (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        exact hu_bad r)
  rw [Finset.card_fin] at hcard_le
  omega

private theorem cycle_walk_case_two {M K s : ℕ} (hM : 180 ^ 2 < M) (hs : 1 ≤ s)
    (hsK : 2 * s ^ 3 ≤ K) (hMK : M * s ≤ K) {a : Fin K → ZMod M}
    (hstep : ∀ j : Fin (K - 1),
      a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M)))
    (hL : (largeOscSet M K s a).card * s ≤ K) :
    CycleWalkDichotomy M K s a := by
  classical
  have : NeZero M := ⟨by omega⟩
  by_cases hs1 : s = 1
  · subst hs1
    simp only [one_pow, mul_one] at hsK
    right
    refine ⟨0, 1, a ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩, by simp; omega, by omega, ?_, ?_, ?_⟩
    · intro x y hxy
      exact absurd hxy (by omega)
    · intro _
      simp
    · intro _
      rfl
  · have hs2 : 2 ≤ s := by omega
    set Bad : Finset (Fin K) := badSet M K s a
    have hBad_card : Bad.card * s ≤ 2 * K := by
      calc
        Bad.card * s ≤ ((largeOscSet M K s a).card + (noOscSet M K a).card) * s :=
          Nat.mul_le_mul_right s (Finset.card_union_le _ _)
        _ = (largeOscSet M K s a).card * s + (noOscSet M K a).card * s := Nat.add_mul _ _ s
        _ ≤ K + M * s := Nat.add_le_add hL (Nat.mul_le_mul_right s (card_noOscSet_le a))
        _ ≤ K + K := Nat.add_le_add_left hMK K
        _ = 2 * K := by omega
    set B : ℕ := K / s ^ 3
    have hs3_pos : 0 < s ^ 3 := Nat.pow_pos hs
    have hB2 : 2 ≤ B := (Nat.le_div_iff_mul_le hs3_pos).mpr hsK
    have hBK : B * s ^ 3 ≤ K := Nat.div_mul_le_self K (s ^ 3)
    have hKB : K < (B + 1) * s ^ 3 := by
      have hlt := Nat.lt_mul_div_succ K hs3_pos
      rw [Nat.mul_comm] at hlt
      exact hlt
    let blk : Fin B → Finset (Fin K) := fun b ↦
      Finset.univ.filter (fun i : Fin K ↦ b.1 * s ^ 3 ≤ i.1 ∧ i.1 < (b.1 + 1) * s ^ 3)
    have hsum_le : ∑ b : Fin B, (blk b ∩ Bad).card ≤ Bad.card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_biUnion] at hi
        rcases hi with ⟨b, _, hib⟩
        exact (Finset.mem_inter.mp hib).2
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        have hb₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).1).2
        have hb₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).1).2
        have hbne : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hne
        rcases lt_or_gt_of_ne hbne with hlt | hgt
        · have hmul : (b₁.1 + 1) * s ^ 3 ≤ b₂.1 * s ^ 3 :=
            Nat.mul_le_mul_right (s ^ 3) (by omega)
          omega
        · have hmul : (b₂.1 + 1) * s ^ 3 ≤ b₁.1 * s ^ 3 :=
            Nat.mul_le_mul_right (s ^ 3) (by omega)
          omega
    have hex_blk : ∃ b : Fin B, (blk b ∩ Bad).card < 3 * s ^ 2 := by
      by_contra hall
      push Not at hall
      have hsum_ge : B * (3 * s ^ 2) ≤ ∑ b : Fin B, (blk b ∩ Bad).card := by
        calc
          B * (3 * s ^ 2) = ∑ _b : Fin B, 3 * s ^ 2 := by simp
          _ ≤ ∑ b : Fin B, (blk b ∩ Bad).card := Finset.sum_le_sum (fun b _ ↦ hall b)
      have hmul1 : B * (3 * s ^ 3) ≤ Bad.card * s := by
        calc
          B * (3 * s ^ 3) = (B * (3 * s ^ 2)) * s := by ring
          _ ≤ (∑ b : Fin B, (blk b ∩ Bad).card) * s := Nat.mul_le_mul_right s hsum_ge
          _ ≤ Bad.card * s := Nat.mul_le_mul_right s hsum_le
      have hmul2 : 2 * K < B * (3 * s ^ 3) := by
        calc
          2 * K < 2 * ((B + 1) * s ^ 3) := by omega
          _ = (2 * B + 2) * s ^ 3 := by ring
          _ ≤ (3 * B) * s ^ 3 := Nat.mul_le_mul_right (s ^ 3) (by omega)
          _ = B * (3 * s ^ 3) := by ring
      omega
    rcases hex_blk with ⟨b, hbad_b⟩
    set start : ℕ := b.1 * s ^ 3
    have hstart_le : start + s ^ 3 ≤ K := by
      have : (b.1 + 1) * s ^ 3 ≤ B * s ^ 3 := Nat.mul_le_mul_right (s ^ 3) (by omega)
      calc
        start + s ^ 3 = (b.1 + 1) * s ^ 3 := by ring
        _ ≤ B * s ^ 3 := this
        _ ≤ K := hBK
    have hbad_filter : (Finset.univ.filter (fun i : Fin K ↦
        start ≤ i.1 ∧ i.1 < start + s ^ 3 ∧ i ∈ badSet M K s a)).card < 3 * s ^ 2 := by
      have heq : Finset.univ.filter (fun i : Fin K ↦
          start ≤ i.1 ∧ i.1 < start + s ^ 3 ∧ i ∈ badSet M K s a) = blk b ∩ Bad := by
        ext i
        simp only [blk, Bad, start, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have : (b.1 + 1) * s ^ 3 = b.1 * s ^ 3 + s ^ 3 := by ring
        rw [this]
        tauto
      rw [heq]
      exact hbad_b
    set a₀ : ZMod M := a ⟨start, by omega⟩
    let Ball : Finset (ZMod M) :=
      Finset.univ.filter (fun x : ZMod M ↦ cycleDist a₀ x ≤ 4 * s ^ 2 + 1)
    have hBall_card : Ball.card ≤ 9 * s ^ 2 := by
      have h1 : Ball.card ≤ 2 * (4 * s ^ 2 + 1 + 1) := card_cycleBall_le a₀ (4 * s ^ 2 + 1)
      have hsq : 4 ≤ s ^ 2 := by nlinarith
      omega
    have hJ_card : (blk b).card = s ^ 3 := by
      have heq : blk b =
          (Finset.Ico start (start + s ^ 3)).attach.image
            (fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
        ext i
        simp only [blk, start, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
        have hplus : (b.1 + 1) * s ^ 3 = b.1 * s ^ 3 + s ^ 3 := by ring
        rw [hplus]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨i.1, ⟨h1, h2⟩, Fin.ext rfl⟩
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]
        omega
      · intro x y hxy
        exact Subtype.ext (congrArg Fin.val hxy)
    have hBall_ne : Ball.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hmaps : ∀ i ∈ blk b, a i ∈ Ball := by
      intro i hi
      dsimp only [blk] at hi
      rw [Finset.mem_filter] at hi
      have hplus : (b.1 + 1) * s ^ 3 = start + s ^ 3 := by simp [start]; ring
      rw [hplus] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        block_radius_le (by omega) hstart_le hstep hbad_filter i hi.2.1 hi.2.2⟩
    rcases card_le_mul_max_fiber_subset (blk b) Ball hBall_ne a hmaps with ⟨val, _, hFib_le⟩
    set Fib : Finset (Fin K) := (blk b).filter (fun i ↦ a i = val)
    set m : ℕ := Fib.card
    have hs_le_9m : s ≤ 9 * m := by
      have h1 : s ^ 3 ≤ (9 * s ^ 2) * m := by
        calc
          s ^ 3 = (blk b).card := hJ_card.symm
          _ ≤ Ball.card * m := hFib_le
          _ ≤ (9 * s ^ 2) * m := Nat.mul_le_mul_right m hBall_card
      have h2 : s ^ 2 * s ≤ s ^ 2 * (9 * m) := by
        calc
          s ^ 2 * s = s ^ 3 := by ring
          _ ≤ (9 * s ^ 2) * m := h1
          _ = s ^ 2 * (9 * m) := by ring
      have hs2_pos : 0 < s ^ 2 := Nat.pow_pos hs
      exact Nat.le_of_mul_le_mul_left h2 hs2_pos
    let emb : Fin m ↪o Fin K := Fib.orderEmbOfFin rfl
    right
    refine ⟨start, m, val, fun μ ↦ emb μ, hstart_le, hs_le_9m, emb.strictMono, ?_, ?_⟩
    · intro μ
      have hmem := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fib rfl μ)
      have hblk := (Finset.mem_filter.mp hmem.1).2
      have hplus : (b.1 + 1) * s ^ 3 = start + s ^ 3 := by simp [start]; ring
      rw [hplus] at hblk
      exact hblk
    · intro μ
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fib rfl μ)).2

/-- **Zig-zag dichotomy for long walks on a cycle** (Section 4, Lemma *"a long walk on a cycle
must have a zig zag"*, `main.tex` lines 386–394).

Given `M > 180^2`, `s ≥ 1`, `K ≥ max (M * s) (2 * s^3)`, and a walk `a : Fin K → ZMod M` with
steps `a (j + 1) - a j ∈ {1, -1}`, `CycleWalkDichotomy M K s a` holds. -/
theorem cycle_walk_dichotomy {M K s : ℕ} (hM : 180 ^ 2 < M) (hs : 1 ≤ s)
    (hsK : 2 * s ^ 3 ≤ K) (hMK : M * s ≤ K) {a : Fin K → ZMod M}
    (hstep : ∀ j : Fin (K - 1),
      a ⟨j.1 + 1, by omega⟩ - a ⟨j.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M))) :
    CycleWalkDichotomy M K s a := by
  rcases lt_or_ge K ((largeOscSet M K s a).card * s) with h1 | h2
  · exact cycle_walk_case_one hM hstep h1
  · exact cycle_walk_case_two hM hs hsK hMK hstep h2

end Papers.arxiv_2412_16448
