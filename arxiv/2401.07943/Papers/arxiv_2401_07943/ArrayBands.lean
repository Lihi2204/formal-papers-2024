module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Papers.arxiv_2401_07943.MexArray
public import Papers.arxiv_2401_07943.SeedDynamics

import Batteries.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Diagonal Bands and Post-Band Realization in Tripod Nim Arrays

This module connects the two-dimensional Tripod Nim minimal-excluded-value array `tripodMexArray`
($C_c(a, b)$) to the finite post-band dynamical systems `SeedOne n` ($D(1, n)$) and `Seed k n`
($D(k, n)$). We formalize diagonal bands of radius $n$ (`HasMexBand`) with concrete radius-$4$
witnesses for centers $2$ and $5$, prove that every positive eventual period of a positive row is
even, realize $D(1, n)$ on post-band value $2n - 1$ to obtain an even period dividing $2n$, prove
$c \le 8k - 2$ and $C_c(c, c) \le 8k - 2$ under a band of radius $4k$, realize $D(8, 4k)$ with
equal row parity and even weight, and deduce band induction from periodic-orbit stability.

## Main declarations

* `HasMexBand`, `natAbs_sub_le_iff`, `hasMexBand_iff_natAbs`: diagonal band of radius `n`
  (`2 * n - 1` entries per row) beyond `N`, with concrete witnesses `hasMexBand_two_four` and
  `hasMexBand_five_four`.
* `even_of_tripodMexArray_add_period`: every positive eventual arithmetico-period of row `d > 0`
  in `tripodMexArray c` (`c > 0`) is even.
* `mexBandSeedOne`, `mexBandSeedOne_step`, `exists_even_period_dvd_two_mul_of_hasMexBand`:
  realization of $D(1, n)$ on post-band value $2n - 1$ and eventual periodicity with an even period
  dividing $2n$.
* `center_le_of_hasMexBand_four_mul`: if `tripodMexArray c` (`0 < c`) has a band of radius `4 * k`
  (`0 < k`), then `c ≤ 8 * k - 2` and `tripodMexArray c c c ≤ 8 * k - 2`.
* `mexBandSeedEight`, `mexBandSeedEight_parity`, `mexBandSeedEight_step`,
  `BandInductionConjecture`, `hasMexBand_add_four_of_periodic_isStable`,
  `bandInductionConjecture_of_periodic_isStable`,
  `isStable_mexBandSeedEight_of_hasMexBand_add_four`: realization of $D(8, 4k)$ with equal row
  parity and even total weight, Conjecture 1 (Band Induction), deduction from periodic-orbit
  stability, and stability of realized trajectories under consecutive bands.

## Source correspondence

Formalizes Section 8 (lines 1004–1006) and Section 9 (lines 1216–1236, 1285–1295, 1378–1404) of
Aidan Hennessey, *Tree and Tripod Nim*, `arXiv:2401.07943v1`: Definition 9.2, the concrete array
consequence of Theorem 7, Conjecture 1 (`BandInductionConjecture`), Remark 9.1, and
Proposition 9.3.

## Formalization Notes

See `SeedDynamics` for the placement-before-shift transition order and odd-weight non-stable
periodic orbits in unconstrained $D(8, 4)$; realized array trajectories satisfy
`Seed.HasEqualRowParity` and `Seed.HasEvenWeight` (`mexBandSeedEight_parity`), so Proposition 9.3
requires stability only on periodic seeds with equal row parity and even total weight.
-/

@[expose] public section

namespace Papers.arxiv_2401_07943

/-! ### Diagonal Band Predicate, Concrete Witnesses, and Involution Parity -/

/-- Equivalence between `Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ k` and `a ≤ b + k ∧ b ≤ a + k`. -/
theorem natAbs_sub_le_iff {a b k : ℕ} :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ k ↔ a ≤ b + k ∧ b ≤ a + k := by omega

/-- Predicate stating that `tripodMexArray c` forms a diagonal band of radius `n` (`0 < n`,
occupying `2 * n - 1` entries per row) beyond threshold `N`. -/
def HasMexBand (c n N : ℕ) : Prop :=
  0 < n ∧ ∀ a > N, ∀ b > N,
    (a ≤ b + (n - 1) ∧ b ≤ a + (n - 1)) ↔ tripodMexArray c a b ≤ 2 * n - 2
theorem hasMexBand_def (c n N : ℕ) :
    HasMexBand c n N = (0 < n ∧ ∀ a > N, ∀ b > N,
      (a ≤ b + (n - 1) ∧ b ≤ a + (n - 1)) ↔ tripodMexArray c a b ≤ 2 * n - 2) := rfl
@[simp, grind =] theorem hasMexBand_iff (c n N : ℕ) :
    HasMexBand c n N ↔ 0 < n ∧ ∀ a > N, ∀ b > N,
      (a ≤ b + (n - 1) ∧ b ≤ a + (n - 1)) ↔ tripodMexArray c a b ≤ 2 * n - 2 := Iff.rfl

/-- Characterization of `HasMexBand c n N` using `Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ n - 1`. -/
theorem hasMexBand_iff_natAbs (c n N : ℕ) :
    HasMexBand c n N ↔ 0 < n ∧ ∀ a > N, ∀ b > N,
      Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ n - 1 ↔ tripodMexArray c a b ≤ 2 * n - 2 := by
  simp_rw [hasMexBand_iff, natAbs_sub_le_iff]

/-- The radius `n` of any `HasMexBand c n N` is positive. -/
theorem HasMexBand.pos {c n N : ℕ} (h : HasMexBand c n N) : 0 < n := h.1

/-- Band membership characterization beyond the threshold `N`. -/
theorem HasMexBand.le_iff {c n N a b : ℕ} (h : HasMexBand c n N) (ha : N < a) (hb : N < b) :
    (a ≤ b + (n - 1) ∧ b ≤ a + (n - 1)) ↔ tripodMexArray c a b ≤ 2 * n - 2 := h.2 a ha b hb
/-- Monotonicity of `HasMexBand` in the threshold `N`. -/
theorem HasMexBand.mono {c n N N' : ℕ} (h : HasMexBand c n N) (hN : N ≤ N') :
    HasMexBand c n N' :=
  ⟨h.1, fun a ha b hb ↦ h.2 a (lt_of_le_of_lt hN ha) b (lt_of_le_of_lt hN hb)⟩
/-- Center `2` admits a diagonal band of radius `4` beyond `N = 23`. -/
theorem hasMexBand_two_four : HasMexBand 2 4 23 :=
  ⟨by omega, fun _ ha _ _ ↦ (tripodMexArray_two_le_six_iff (by omega : 24 ≤ _)).symm⟩
/-- Center `5` admits a diagonal band of radius `4` beyond `N = 23`. -/
theorem hasMexBand_five_four : HasMexBand 5 4 23 :=
  ⟨by omega, fun _ ha _ _ ↦ (tripodMexArray_five_le_six_iff (by omega : 24 ≤ _)).symm⟩

private lemma even_card_of_involutive_finset {α : Type*} {s : Finset α} {f : α → α}
    (hclosed : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hfix : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  suffices ∀ m : ℕ, ∀ t : Finset α, t.card = m → (∀ x ∈ t, f x ∈ t) →
      (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even m from
    this s.card s rfl hclosed hinv hfix
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t hcard hcl hi hf; rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hcard; exact ⟨0, hcard.symm⟩
    · let t' := (t.erase x).erase (f x)
      have hcard₁ : (t.erase x).card + 1 = m := hcard ▸ Finset.card_erase_add_one hx
      have hcard₂ : t'.card + 1 = (t.erase x).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hf x hx, hcl x hx⟩)
      have hcl' : ∀ y ∈ t', f y ∈ t' := fun y hy ↦ by
        obtain ⟨hy₁, hy₂⟩ := Finset.mem_erase.mp hy; obtain ⟨hy₃, hy₄⟩ := Finset.mem_erase.mp hy₂
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hy₃ ?_,
          Finset.mem_erase.mpr ⟨fun heq ↦ hy₁ ?_, hcl y hy₄⟩⟩
        · have := congrArg f heq; rwa [hi y hy₄, hi x hx] at this
        · have := congrArg f heq; rwa [hi y hy₄] at this
      obtain ⟨q, hq⟩ := ih t'.card (by omega) t' rfl hcl'
        (fun y hy ↦ hi y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy ↦ hf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
      exact ⟨q + 1, by omega⟩
private lemma even_card_of_involutive_no_fixed {p : ℕ} {f : Fin p → Fin p}
    (hinv : Function.Involutive f) (hfix : ∀ x, f x ≠ x) : Even p := by
  simpa [Fintype.card_fin] using even_card_of_involutive_finset (s := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hinv x) (fun x _ ↦ hfix x)
private lemma exists_eq_add_mul_of_le_of_mod_eq {u v p : ℕ} (huv : u ≤ v) (hmod : u % p = v % p) :
    ∃ q : ℕ, v = u + q * p := by
  refine ⟨v / p - u / p, ?_⟩; have := Nat.div_add_mod u p; have := Nat.div_add_mod v p
  have hmul : (v / p - u / p) * p + p * (u / p) = p * (v / p) := by
    rw [Nat.mul_comm (v / p - u / p) p, ← Nat.mul_add,
      Nat.sub_add_cancel (Nat.div_le_div_right huv)]
  omega
private lemma tripodMexArray_add_mul_period {c d N p : ℕ}
    (hper : ∀ b > N, tripodMexArray c d (b + p) = tripodMexArray c d b + p)
    {b : ℕ} (hb : N < b) (q : ℕ) :
    tripodMexArray c d (b + q * p) = tripodMexArray c d b + q * p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show b + (q + 1) * p = (b + q * p) + p by rw [Nat.succ_mul, ← Nat.add_assoc],
      hper _ (by omega), ih, Nat.succ_mul, ← Nat.add_assoc]
private lemma tripodMexArray_mod_eq_of_gt {c d N p : ℕ}
    (hper : ∀ b > N, tripodMexArray c d (b + p) = tripodMexArray c d b + p)
    {x y : ℕ} (hx : N < x) (hy : N < y) (hmod : x % p = y % p) :
    tripodMexArray c d x % p = tripodMexArray c d y % p := by
  have aux : ∀ u v : ℕ, N < u → u ≤ v → u % p = v % p →
      tripodMexArray c d u % p = tripodMexArray c d v % p := fun u v hu huv hmv ↦ by
    obtain ⟨q, rfl⟩ := exists_eq_add_mul_of_le_of_mod_eq huv hmv
    rw [tripodMexArray_add_mul_period hper hu q, Nat.add_mul_mod_self_right]
  rcases le_total x y with hxy | hyx
  · exact aux x y hx hxy hmod
  · exact (aux y x hy hyx hmod.symm).symm

/-- Every positive eventual arithmetico-period `p` of row `d > 0` in `tripodMexArray c` (`c > 0`)
is even. -/
theorem even_of_tripodMexArray_add_period {c d N p : ℕ} (hc : 0 < c) (hd : 0 < d) (hp : 0 < p)
    (hper : ∀ b > N, tripodMexArray c d (b + p) = tripodMexArray c d b + p) :
    Even p := by
  let B := max N c + 1 + (Finset.range (max N c + 1)).sup (tripodMexArray c d)
  let M := p * (B / p + 1)
  have hBM : B ≤ M := by
    have := Nat.div_add_mod B p; have := Nat.mod_lt B hp
    have : M = p * (B / p) + p := Nat.mul_add_one p (B / p); omega
  have hM_gt : max N c < M := lt_of_lt_of_le (by dsimp [B]; omega) hBM
  have hval_gt : ∀ b ≥ M, max N c < tripodMexArray c d b := fun b hb ↦ by
    by_contra! hle
    have hsup := Finset.le_sup (f := tripodMexArray c d)
      (Finset.mem_range.mpr (show tripodMexArray c d b < max N c + 1 by omega))
    rw [tripodMexArray_involution_right hc d b] at hsup
    have : b < B := by dsimp [B]; omega
    omega
  have hM_mod : ∀ k : ℕ, (M + k) % p = k % p := fun k ↦ Nat.mul_add_mod p (B / p + 1) k
  let g : Fin p → Fin p := fun i ↦ ⟨tripodMexArray c d (M + i.1) % p, Nat.mod_lt _ hp⟩
  have hinv : Function.Involutive g := fun i ↦ by
    ext; dsimp [g]
    have hx := lt_of_le_of_lt (le_max_left N c) (hval_gt (M + i.1) (Nat.le_add_right M i.1))
    have hy : N < M + tripodMexArray c d (M + i.1) % p :=
      lt_of_le_of_lt (le_max_left N c) (lt_of_lt_of_le hM_gt (Nat.le_add_right M _))
    rw [tripodMexArray_mod_eq_of_gt hper hy hx (by rw [hM_mod, Nat.mod_mod_of_dvd _ (dvd_refl p)]),
      tripodMexArray_involution_right hc, hM_mod, Nat.mod_eq_of_lt i.2]
  have hfix : ∀ i : Fin p, g i ≠ i := fun i heq ↦ by
    have hi := congrArg Fin.val heq; dsimp [g] at hi
    have hmod_eq : tripodMexArray c d (M + i.1) % p = (M + i.1) % p := by
      rw [hi, hM_mod, Nat.mod_eq_of_lt i.2]
    let x₀ := M + i.1; let y₀ := tripodMexArray c d x₀
    have hx₀_gt : max N c < x₀ := lt_of_lt_of_le hM_gt (Nat.le_add_right M i.1)
    have hy₀_gt : max N c < y₀ := hval_gt x₀ (Nat.le_add_right M i.1)
    have no_ge : ∀ u : ℕ, max N c < u → u ≤ tripodMexArray c d u →
        tripodMexArray c d u % p = u % p → False := fun u hu hle hmu ↦ by
      obtain ⟨q, hcu⟩ := exists_eq_add_mul_of_le_of_mod_eq hle hmu.symm
      have hinv_u := tripodMexArray_involution_right hc d u
      rw [hcu, tripodMexArray_add_mul_period hper (lt_of_le_of_lt (le_max_left N c) hu) q,
        hcu] at hinv_u
      have hfix_u : tripodMexArray c d u = u := by omega
      have hdiag := (tripodMexArray_eq_iff_cycle hc d u u).mp hfix_u
      have huc : c < u := lt_of_le_of_lt (le_max_right N c) hu
      have hzero := (tripodMexArray_diag_eq_zero_iff hc (by omega)).mpr huc.ne'
      omega
    rcases le_total x₀ y₀ with hxy | hyx
    · exact no_ge x₀ hx₀_gt hxy hmod_eq
    · have hcy : tripodMexArray c d y₀ = x₀ := tripodMexArray_involution_right hc d x₀
      exact no_ge y₀ hy₀_gt (hcy ▸ hyx) (hcy ▸ hmod_eq.symm)
  exact even_card_of_involutive_no_fixed hinv hfix

/-! ### Band Row Exhaustion and Single-Row Seed Realization (`D(1, n)`) -/

private lemma tripodMexArray_eq_iff_cycle_right {c : ℕ} (hc : 0 < c) (a b d : ℕ) :
    tripodMexArray c a b = d ↔ tripodMexArray c a d = b :=
  tripodMexArray_comm c a b ▸ tripodMexArray_eq_iff_cycle hc b a d
private lemma postBand_col_bounds {c v r a b : ℕ} (hc : 0 < c) (hv : 0 < v)
    (hr : max c v < r) (ha : a < r) (hb : r ≤ b) (hval : tripodMexArray c a b = v) :
    1 ≤ a ∧ b ≤ r - 1 + v := by
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · have hbc : b ≠ c := by omega
    rw [tripodMexArray_zero_left c (by omega)] at hval
    simp only [hbc, ↓reduceIte] at hval; omega
  · have hb_eq := (tripodMexArray_eq_iff_cycle_right hc a b v).mp hval
    have hle := tripodMexArray_le_add c hapos hv; rw [hb_eq] at hle; omega
private lemma band_row_image_eq_range {c n N r : ℕ} (hc : 0 < c) (hband : HasMexBand c n N)
    (hr : N + n < r) :
    (Finset.Icc (r - (n - 1)) (r + (n - 1))).image (tripodMexArray c r) =
      Finset.range (2 * n - 1) := by
  have hn := hband.pos; let I := Finset.Icc (r - (n - 1)) (r + (n - 1))
  have hsub : I.image (tripodMexArray c r) ⊆ Finset.range (2 * n - 1) := fun v hv ↦ by
    obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hbI
    have := (hband.le_iff (by omega) (by omega)).mp ⟨by omega, hb₂⟩
    exact Finset.mem_range.mpr (by omega)
  have hcard_img : (I.image (tripodMexArray c r)).card = 2 * n - 1 := by
    rw [Finset.card_image_of_injective I (injective_tripodMexArray_row hc r)]
    dsimp [I]; rw [Nat.card_Icc]; omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard_img])
private lemma band_row_lt_iff {c n N r b : ℕ} (hc : 0 < c) (hband : HasMexBand c n N)
    (hr : N + n < r) :
    tripodMexArray c r b < 2 * n - 1 ↔ r - (n - 1) ≤ b ∧ b ≤ r + (n - 1) := by
  rw [← Finset.mem_range, ← band_row_image_eq_range hc hband hr, Finset.mem_image]
  exact ⟨fun ⟨b', hb', heq⟩ ↦ Finset.mem_Icc.mp (injective_tripodMexArray_row hc r heq ▸ hb'),
    fun hb ↦ ⟨b, Finset.mem_Icc.mpr hb, rfl⟩⟩

/-- Post-band state in `SeedOne n` ($D(1, n)$) realized at barrier row `r` of `tripodMexArray c`:
bit `j` records whether `2 * n - 1` appears strictly above row `r` in column `r + j.1`. -/
def mexBandSeedOne (c n r : ℕ) : SeedOne n where
  bit j := decide (∃ a < r, tripodMexArray c a (r + j.1) = 2 * n - 1)
theorem mexBandSeedOne_def (c n r : ℕ) :
    mexBandSeedOne c n r =
      ⟨fun j ↦ decide (∃ a < r, tripodMexArray c a (r + j.1) = 2 * n - 1)⟩ := rfl
@[simp, grind =] theorem mexBandSeedOne_bit (c n r : ℕ) (j : Fin (2 * n + 2)) :
    (mexBandSeedOne c n r).bit j =
      decide (∃ a < r, tripodMexArray c a (r + j.1) = 2 * n - 1) := rfl

/-- Upper-column and positive-row bound for appearances of `2 * n - 1` above barrier `r`. -/
theorem mexBandSeedOne_col_bounds {c n r a b : ℕ} (hc : 0 < c) (hn : 0 < n)
    (hr : max c (2 * n - 1) < r) (ha : a < r) (hb : r ≤ b)
    (hval : tripodMexArray c a b = 2 * n - 1) : 1 ≤ a ∧ b ≤ r + 2 * n - 2 := by
  have hbnd := postBand_col_bounds hc (by omega) hr ha hb hval; exact ⟨hbnd.1, by omega⟩

private lemma finRange_find?_eq_some_of_min {m : ℕ} {p : Fin m → Bool} {c : Fin m}
    (hpc : p c = true) (hmin : ∀ d < c, p d = false) :
    (List.finRange m).find? p = some c := by
  induction m with
  | zero => exact c.elim0
  | succ m ih =>
    rw [List.finRange_succ, List.find?_cons]
    cases hp0 : p 0 with
    | true =>
      obtain rfl | hpos := eq_or_lt_of_le (Fin.zero_le c)
      · rfl
      · exact absurd hp0 (by rw [hmin 0 hpos]; decide)
    | false =>
      cases c using Fin.cases with
      | zero => exact absurd hpc (by rw [hp0]; decide)
      | succ c' =>
        rw [List.find?_map]
        have ih' := ih (p := fun i ↦ p i.succ) hpc
          (fun d hd ↦ hmin d.succ (Fin.succ_lt_succ_iff.mpr hd))
        simp [Function.comp_def, ih']
private lemma seedOne_preShift_of_harvest_true {n : ℕ} {s : SeedOne n} (hh : s.harvest = true) :
    s.preShift = s := by change (if s.harvest then s else _) = s; simp [hh]
private lemma seedOne_preShift_of_harvest_false {n : ℕ} {s : SeedOne n} (hh : s.harvest = false)
    {c : Fin (2 * n + 2)}
    (hfind : ((List.finRange (2 * n + 2)).find?
      fun k ↦ decide (n ≤ k.1) && !(s.bit k)) = some c) :
    s.preShift = ⟨fun i ↦ if i = c then true else s.bit i⟩ := by
  change (if s.harvest then s else _) = _; simp [hh, hfind]

/-- Exact one-step realization of `D(1, n)` on `tripodMexArray c`: once `r > max c (N + 2 * n)`,
advancing the barrier from `r` to `r + 1` steps `mexBandSeedOne c n r` by `SeedOne.step`. -/
theorem mexBandSeedOne_step {c n N r : ℕ} (hc : 0 < c) (hband : HasMexBand c n N)
    (hr : max c (N + 2 * n) < r) :
    (mexBandSeedOne c n r).step = mexBandSeedOne c n (r + 1) := by
  have hn := hband.pos; have hr_band : N + n < r := by omega
  let s := mexBandSeedOne c n r
  have hshift_eq (j : Fin (2 * n + 2)) (hj : j.1 + 1 < 2 * n + 2)
      (hne : tripodMexArray c r (r + 1 + j.1) ≠ 2 * n - 1) :
      s.bit ⟨j.1 + 1, hj⟩ = (mexBandSeedOne c n (r + 1)).bit j := by
    simp only [s, mexBandSeedOne_bit, decide_eq_decide]
    refine ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, by omega,
        by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using heq⟩, fun ⟨a, ha, heq⟩ ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with halt | haeq
    · exact ⟨a, halt, by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using heq⟩
    · subst a; exact absurd heq hne
  have hlast_false (j : Fin (2 * n + 2)) (hj : ¬ j.1 + 1 < 2 * n + 2) :
      false = (mexBandSeedOne c n (r + 1)).bit j := by
    symm; rw [mexBandSeedOne_bit, decide_eq_false_iff_not]; rintro ⟨a, ha, heq⟩
    have := mexBandSeedOne_col_bounds hc hn (r := r + 1) (by omega) ha (by omega) heq; omega
  rw [SeedOne.step_def]; cases hh : s.harvest with
  | true =>
    rw [seedOne_preShift_of_harvest_true hh]
    obtain ⟨a₀, ha₀, ha₀_eq⟩ : ∃ a₀ < r, tripodMexArray c a₀ r = 2 * n - 1 := by
      rw [SeedOne.harvest_def] at hh; simpa [s] using hh
    have hra₀ : tripodMexArray c r a₀ = 2 * n - 1 := by rwa [tripodMexArray_comm]
    ext j; rw [SeedOne.shiftLeft_bit]; split_ifs with hj
    · exact hshift_eq j hj fun heq ↦ tripodMexArray_ne_of_lt_right hc
        (show a₀ < r + 1 + j.1 by omega) (hra₀.trans heq.symm)
    · exact hlast_false j hj
  | false =>
    have hno_lt : ∀ a < r, tripodMexArray c a r ≠ 2 * n - 1 := by
      rw [SeedOne.harvest_def] at hh; simpa [s] using hh
    let b₀ := tripodMexArray c r (2 * n - 1)
    have hrb₀ : tripodMexArray c r b₀ = 2 * n - 1 :=
      (tripodMexArray_eq_iff_cycle_right hc r b₀ (2 * n - 1)).mpr rfl
    have hb₀_ge : r ≤ b₀ := by by_contra! hlt; exact hno_lt b₀ hlt (by rwa [tripodMexArray_comm])
    have hb₀_ge_n : r + n ≤ b₀ := by
      by_contra! hlt
      have := (band_row_lt_iff hc hband hr_band (b := b₀)).mpr ⟨by omega, by omega⟩; omega
    have hb₀_le : b₀ ≤ r + (2 * n - 1) := tripodMexArray_le_add c (by omega) (by omega)
    let c_idx : Fin (2 * n + 2) := ⟨b₀ - r, by omega⟩
    have hrc_eq : r + c_idx.1 = b₀ := by dsimp [c_idx]; omega
    have hs_c_false : s.bit c_idx = false := by
      have hbit : s.bit c_idx =
          decide (∃ a < r, tripodMexArray c a (r + c_idx.1) = 2 * n - 1) := rfl
      rw [hbit, hrc_eq, decide_eq_false_iff_not]
      exact fun ⟨a, ha, heq⟩ ↦ tripodMexArray_ne_of_lt_left hc ha (heq.trans hrb₀.symm)
    have hs_lt_true : ∀ d < c_idx, n ≤ d.1 → s.bit d = true := fun d hd hnd ↦ by
      simp only [s, mexBandSeedOne_bit, decide_eq_true_eq]
      by_contra hno_above; push Not at hno_above
      have hrd_ne : tripodMexArray c r (r + d.1) ≠ 2 * n - 1 := fun heq ↦ by
        have := injective_tripodMexArray_row hc r (heq.trans hrb₀.symm)
        have : d.1 < c_idx.1 := Fin.lt_def.mp hd; omega
      refine hrd_ne ((tripodMexArray_eq_iff c (by omega) (by omega)).mpr ⟨hno_above, ?_, ?_⟩)
      · intro b' hb' heq; have := injective_tripodMexArray_row hc r (heq.trans hrb₀.symm)
        have : d.1 < c_idx.1 := Fin.lt_def.mp hd; omega
      · intro v hv
        obtain ⟨b', hb'_mem, hb'_eq⟩ := Finset.mem_image.mp
          (band_row_image_eq_range hc hband hr_band ▸ Finset.mem_range.mpr hv)
        have := (Finset.mem_Icc.mp hb'_mem).2; exact Or.inr ⟨b', by omega, hb'_eq⟩
    have hfind := finRange_find?_eq_some_of_min (p := fun k ↦ decide (n ≤ k.1) && !(s.bit k))
      (c := c_idx) (by simp [c_idx, hs_c_false, show n ≤ b₀ - r by omega]) fun d hd ↦ by
        by_cases hnd : n ≤ d.1 <;> simp [hnd, hs_lt_true d hd]
    rw [seedOne_preShift_of_harvest_false hh hfind]; ext j; rw [SeedOne.shiftLeft_bit]
    by_cases hj : j.1 + 1 < 2 * n + 2
    · simp only [hj, ↓reduceDIte]
      by_cases hkc : (⟨j.1 + 1, hj⟩ : Fin (2 * n + 2)) = c_idx
      · simp only [hkc, ↓reduceIte, mexBandSeedOne_bit]
        have hkval : j.1 + 1 = c_idx.1 := congrArg Fin.val hkc
        symm; rw [show r + 1 + j.1 = b₀ by omega, decide_eq_true_eq]
        exact ⟨r, Nat.lt_succ_self r, hrb₀⟩
      · simp only [hkc, ↓reduceIte]
        exact hshift_eq j hj fun heq ↦ hkc (by
          have := injective_tripodMexArray_row hc r (heq.trans hrb₀.symm)
          ext; dsimp [c_idx]; omega)
    · simp only [hj, ↓reduceDIte]; exact hlast_false j hj
private lemma mexBandSeedOne_iterate_step {c n N r : ℕ} (hc : 0 < c) (hband : HasMexBand c n N)
    (hr : max c (N + 2 * n) < r) (t : ℕ) :
    SeedOne.step^[t] (mexBandSeedOne c n r) = mexBandSeedOne c n (r + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, mexBandSeedOne_step hc hband (by omega), Nat.add_assoc]

/-- Post-band row periodicity theorem on `tripodMexArray`: if `0 < c` and `HasMexBand c n N`,
then row `2 * n - 1` of `tripodMexArray c` is eventually arithmetico-periodic with a positive
even period dividing `2 * n`. -/
theorem exists_even_period_dvd_two_mul_of_hasMexBand {c n N : ℕ} (hc : 0 < c)
    (hband : HasMexBand c n N) :
    ∃ N' p : ℕ, 0 < p ∧ Even p ∧ p ∣ 2 * n ∧
      ∀ b > N', tripodMexArray c (2 * n - 1) (b + p) = tripodMexArray c (2 * n - 1) b + p := by
  have hn := hband.pos; let R₀ := max c (N + 2 * n) + 1
  have hR₀ : max c (N + 2 * n) < R₀ := Nat.lt_succ_self _
  obtain ⟨T, hp_pos, hp_dvd, _⟩ := SeedOne.exists_eventual_period_dvd_two_mul hn
    (mexBandSeedOne c n R₀)
  let p := Function.minimalPeriod SeedOne.step (SeedOne.step^[T] (mexBandSeedOne c n R₀))
  have hp_per : Function.IsPeriodicPt SeedOne.step p
      (SeedOne.step^[T] (mexBandSeedOne c n R₀)) := Function.isPeriodicPt_minimalPeriod _ _
  have hseed_per : ∀ r ≥ R₀ + T, mexBandSeedOne c n (r + p) = mexBandSeedOne c n r := fun r hr ↦ by
    have h1 : mexBandSeedOne c n r = SeedOne.step^[r - (R₀ + T)]
        (SeedOne.step^[T] (mexBandSeedOne c n R₀)) := by
      rw [← Function.iterate_add_apply, mexBandSeedOne_iterate_step hc hband hR₀]; congr 1; omega
    have h2 : mexBandSeedOne c n (r + p) = SeedOne.step^[r - (R₀ + T)]
        (SeedOne.step^[p] (SeedOne.step^[T] (mexBandSeedOne c n R₀))) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        mexBandSeedOne_iterate_step hc hband hR₀]; congr 1; omega
    rw [h2, hp_per.eq, ← h1]
  have hcase_ge : ∀ r ≥ R₀ + T, r ≤ tripodMexArray c (2 * n - 1) r →
      tripodMexArray c (2 * n - 1) (r + p) = tripodMexArray c (2 * n - 1) r + p := by
    intro r hr hge; let y := tripodMexArray c (2 * n - 1) r
    have hry := (tripodMexArray_eq_iff_cycle hc (2 * n - 1) r y).mp rfl
    have hy_le : y ≤ r + (2 * n - 1) := by
      dsimp [y]; rw [← tripodMexArray_comm]; exact tripodMexArray_le_add c (by omega) (by omega)
    have hstep_eq : (mexBandSeedOne c n r).step = (mexBandSeedOne c n (r + p)).step :=
      congrArg SeedOne.step (hseed_per r hr).symm
    rw [mexBandSeedOne_step hc hband (by omega),
      mexBandSeedOne_step hc hband (by omega)] at hstep_eq
    have hy_gt : r < y := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso; have hry' : tripodMexArray c r r = 2 * n - 1 := heq ▸ hry
        have := (tripodMexArray_diag_eq_zero_iff hc (by omega : 0 < r)).mpr (by omega); omega
      · exact hlt
    let j : Fin (2 * n + 2) := ⟨y - r - 1, by omega⟩
    have hj_bit := congrArg (fun s ↦ s.bit j) hstep_eq
    simp only [mexBandSeedOne_bit, decide_eq_decide] at hj_bit
    obtain ⟨a', ha'_lt, ha'_eq⟩ := hj_bit.mp ⟨r, Nat.lt_succ_self r,
      by dsimp [j]; rw [show r + 1 + (y - r - 1) = y by omega]; exact hry⟩
    rw [show r + p + 1 + j.1 = y + p by dsimp [j]; omega] at ha'_eq
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha'_lt) with ha'_strict | rfl
    · exfalso
      have hprev_bit := congrArg (fun s ↦ s.bit ⟨y - r, by omega⟩) (hseed_per r hr)
      simp only [mexBandSeedOne_bit, decide_eq_decide] at hprev_bit
      obtain ⟨a, ha, heq⟩ := hprev_bit.mp ⟨a', ha'_strict,
        by rwa [show r + p + (y - r) = y + p by omega]⟩
      rw [show r + (y - r) = y by omega] at heq
      exact tripodMexArray_ne_of_lt_left hc ha (heq.trans hry.symm)
    · exact (tripodMexArray_eq_iff_cycle hc (2 * n - 1) (r + p) (y + p)).mpr ha'_eq
  let N' := R₀ + T + 2 * n
  have hper_all : ∀ b > N',
      tripodMexArray c (2 * n - 1) (b + p) = tripodMexArray c (2 * n - 1) b + p := fun b hb ↦ by
    let a := tripodMexArray c (2 * n - 1) b
    rcases le_or_gt b a with hba | hab
    · exact hcase_ge b (by omega) hba
    · have hba_val : tripodMexArray c a b = 2 * n - 1 :=
        tripodMexArray_comm c a b ▸ (tripodMexArray_eq_iff_cycle hc (2 * n - 1) b a).mp rfl
      have hbnds := mexBandSeedOne_col_bounds hc hn (r := b) (by omega) hab le_rfl hba_val
      have hb_le_add : b ≤ a + (2 * n - 1) := by
        rw [← (tripodMexArray_eq_iff_cycle_right hc a b (2 * n - 1)).mp hba_val]
        exact tripodMexArray_le_add c (by omega) (by omega)
      have hca : tripodMexArray c (2 * n - 1) a = b :=
        tripodMexArray_involution_right hc (2 * n - 1) b
      have ha_step := hcase_ge a (by omega) (by omega); rw [hca] at ha_step
      have hinv := tripodMexArray_involution_right hc (2 * n - 1) (a + p); rwa [ha_step] at hinv
  exact ⟨N', p, hp_pos, even_of_tripodMexArray_add_period hc (by omega) hp_pos hper_all,
    hp_dvd, hper_all⟩

/-! ### Center Bound `c ≤ 8 * k - 2` under a Band of Radius `4 * k` -/

private lemma tripodMexArray_eq_xor_of_two_pow_sub_one {c m v : ℕ} (hc : c = 2 ^ m - 1)
    (hm : 1 ≤ m) (hv₁ : 1 ≤ v) (hv₂ : v < c) (b : ℕ) : tripodMexArray c v b = v ^^^ b := by
  have hpow : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hm)
  have hcpos : 0 < c := by omega
  induction v using Nat.strong_induction_on generalizing b with
  | ind v ihv =>
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      rcases lt_trichotomy b c with hbc | hbc_eq | hcb
      · exact tripodMexArray_eq_xor_of_lt hv₂ hbc (Or.inl (by omega))
      · subst b
        have hxlt2m : v ^^^ c < 2 ^ m :=
          Nat.xor_lt_two_pow (by omega : v < 2 ^ m) (by omega : c < 2 ^ m)
        have hxne : v ^^^ c ≠ c := fun h ↦ by
          have hv0 := congrArg (· ^^^ c) h
          simp only [Nat.xor_xor_cancel_right, Nat.xor_self] at hv0; omega
        have h1 : tripodMexArray c v (v ^^^ c) = c := by
          rw [tripodMexArray_eq_xor_of_lt hv₂ (by omega) (Or.inl (by omega)),
            Nat.xor_xor_cancel_left]
        have h2 := tripodMexArray_involution_right hcpos v (v ^^^ c); rwa [h1] at h2
      · rw [tripodMexArray_eq_iff c (by omega) (by omega)]
        refine ⟨fun v' hv' ↦ ?_, fun b' hb' ↦ ?_, fun d' hd' ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos v' with rfl | hv'0
          · rw [tripodMexArray_zero_left c (by omega)]; simp only [hcb.ne', ↓reduceIte]
            intro h; have := congrArg (· ^^^ b) h
            simp only [Nat.xor_self, Nat.xor_xor_cancel_right] at this; omega
          · rw [ihv v' hv' hv'0 (lt_trans hv' hv₂) b]; intro h; have := congrArg (· ^^^ b) h
            simp only [Nat.xor_xor_cancel_right] at this; omega
        · rw [ihb b' hb']; intro h; have := congrArg (v ^^^ ·) h
          simp only [Nat.xor_xor_cancel_left] at this; omega
        · rcases Nat.lt_xor_cases hd' with hv' | hb'
          · rcases Nat.eq_zero_or_pos (d' ^^^ b) with hz | hv'0
            · have hd'b : d' = b := by
                have := congrArg (· ^^^ b) hz; simpa [Nat.xor_xor_cancel_right] using this
              subst hd'b; exact Or.inl ⟨0, by omega, by simp [show 0 < d' by omega, hcb.ne']⟩
            · exact Or.inl ⟨d' ^^^ b, hv', by
                rw [ihv (d' ^^^ b) hv' hv'0 (lt_trans hv' hv₂) b, Nat.xor_xor_cancel_right]⟩
          · rw [Nat.xor_comm] at hb'
            exact Or.inr ⟨v ^^^ d', hb', by rw [ihb (v ^^^ d') hb', Nat.xor_xor_cancel_left]⟩
private lemma false_of_xor_rows_of_hasMexBand {c k N j : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hj : 8 * k ≤ 2 ^ j)
    (hxor : ∀ v, 1 ≤ v → v ≤ 8 * k - 2 → ∀ b, tripodMexArray c v b = v ^^^ b) : False := by
  let M := max j (max N c + 1); have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
  have hpow_ge : 2 ^ j ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  let a := 2 ^ M - 1; let b := 2 ^ M
  have haN : N < a := by dsimp [a, M] at *; omega
  have hbN : N < b := by dsimp [b, M] at *; omega
  have hac : c < a := by dsimp [a, M] at *; omega
  have hv_le_raw := (hband.le_iff haN hbN).mp ⟨by dsimp [a, b]; omega, by dsimp [a, b]; omega⟩
  let v := tripodMexArray c a b
  have hva : tripodMexArray c v a = b := (tripodMexArray_eq_iff_cycle hc v a b).mpr rfl
  rcases Nat.eq_zero_or_pos v with hv0 | hvpos
  · rw [hv0, tripodMexArray_zero_left c (by omega)] at hva
    simp only [hac.ne', ↓reduceIte] at hva; dsimp [a, b] at hva; omega
  · rw [hxor v hvpos (by omega) a] at hva
    have hxlt : v ^^^ a < 2 ^ M :=
      Nat.xor_lt_two_pow (by omega : v < 2 ^ M) (by dsimp [a]; omega)
    dsimp [b] at hva; omega
private lemma exists_two_pow_valuation_succ (c : ℕ) :
    ∃ j, 2 ^ j ∣ c + 1 ∧ ¬ 2 ^ (j + 1) ∣ c + 1 := by
  suffices ∀ n > 0, ∃ j, 2 ^ j ∣ n ∧ ¬ 2 ^ (j + 1) ∣ n from this (c + 1) (Nat.succ_pos c)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; by_cases hodd : n % 2 = 1
    · refine ⟨0, ⟨n, by simp⟩, ?_⟩; rintro ⟨q, hq⟩; omega
    · have heven : n = 2 * (n / 2) := by omega
      obtain ⟨j, ⟨q, hq⟩, hndvd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨j + 1, ⟨q, by rw [heven, hq, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]⟩,
        fun ⟨q', hq'⟩ ↦ hndvd ⟨q', Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_⟩⟩
      rw [← heven, hq', Nat.pow_succ (2 : ℕ) (j + 1), Nat.mul_comm (2 ^ (j + 1)) 2, Nat.mul_assoc]
private def inBoxSet (c r v : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun a ↦ tripodMexArray c a v < r
private def aboveSet (c r v : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun a ↦ r ≤ tripodMexArray c a v
private lemma card_inBoxSet_add_aboveSet (c r v : ℕ) :
    (inBoxSet c r v).card + (aboveSet c r v).card = r := by
  have hunion : inBoxSet c r v ∪ aboveSet c r v = Finset.range r := by
    ext a; simp only [inBoxSet, aboveSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint (inBoxSet c r v) (aboveSet c r v) := Finset.disjoint_left.mpr
    fun a ha₁ ha₂ ↦ by
      have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2; omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
private lemma inBoxSet_closed {c r v a : ℕ} (hc : 0 < c) (ha : a ∈ inBoxSet c r v) :
    tripodMexArray c a v ∈ inBoxSet c r v := by
  obtain ⟨ha_lt, hval_lt⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hval_lt, ?_⟩
  rw [tripodMexArray_involution_left hc a v]; exact Finset.mem_range.mp ha_lt
private lemma inBoxSet_fix_iff {c a v : ℕ} (hc : 0 < c) :
    tripodMexArray c a v = a ↔ tripodMexArray c a a = v :=
  tripodMexArray_comm c a v ▸ tripodMexArray_eq_iff_cycle hc v a a
private lemma even_card_inBoxSet_of_ne {c r v : ℕ} (hc : 0 < c) (hv : 0 < v)
    (hvc : v ≠ c) (hvdiag : v ≠ tripodMexArray c c c) : Even (inBoxSet c r v).card := by
  refine even_card_of_involutive_finset (f := fun a ↦ tripodMexArray c a v)
    (fun a ha ↦ inBoxSet_closed hc ha) (fun a _ ↦ tripodMexArray_involution_left hc a v)
    fun a _ hfix ↦ ?_
  have hdiag : tripodMexArray c a a = v := (inBoxSet_fix_iff hc).mp hfix
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · rw [tripodMexArray_zero_zero] at hdiag; exact hvc hdiag.symm
  · by_cases hac : a = c
    · subst hac; exact hvdiag hdiag.symm
    · rw [(tripodMexArray_diag_eq_zero_iff hc hapos).mpr hac] at hdiag; omega
private lemma odd_card_inBoxSet_of_eq_diag {c r v : ℕ} (hc : 0 < c) (hcr : c < r)
    (hv : 0 < v) (hvc : v ≠ c) (hvdiag : v = tripodMexArray c c c) :
    ∃ q : ℕ, (inBoxSet c r v).card = 2 * q + 1 := by
  have hc_fix : tripodMexArray c c v = c := (inBoxSet_fix_iff hc).mpr hvdiag.symm
  have hc_mem : c ∈ inBoxSet c r v :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcr, by rwa [hc_fix]⟩
  let s' := (inBoxSet c r v).erase c
  have hs'_card : s'.card + 1 = (inBoxSet c r v).card := Finset.card_erase_add_one hc_mem
  obtain ⟨q, hq⟩ : Even s'.card :=
    even_card_of_involutive_finset (f := fun a ↦ tripodMexArray c a v)
      (fun a ha ↦ by
        obtain ⟨hane, hamem⟩ := Finset.mem_erase.mp ha
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hane ?_, inBoxSet_closed hc hamem⟩
        have := congrArg (fun x ↦ tripodMexArray c x v) heq
        rwa [tripodMexArray_involution_left hc a v, hc_fix] at this)
      (fun a _ ↦ tripodMexArray_involution_left hc a v) fun a ha hfix ↦ by
        obtain ⟨hane, _⟩ := Finset.mem_erase.mp ha
        have hdiag : tripodMexArray c a a = v := (inBoxSet_fix_iff hc).mp hfix
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · rw [tripodMexArray_zero_zero] at hdiag; exact hvc hdiag.symm
        · rw [(tripodMexArray_diag_eq_zero_iff hc hapos).mpr hane] at hdiag; omega
  exact ⟨q, by omega⟩
private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm (m + 2) (m + 1)]
private lemma even_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; obtain ⟨q₁, hq₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨q₂, hq₂⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    exact ⟨q₁ + q₂, by omega⟩
private lemma even_sum_aboveSet_band {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : max c (N + 8 * k) < r) :
    Even (∑ v ∈ Finset.Icc 1 (8 * k - 2), (aboveSet c r v).card) := by
  have hv0_empty : aboveSet c r 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
    obtain ⟨ha_lt, ha_ge⟩ := Finset.mem_filter.mp ha; have := Finset.mem_range.mp ha_lt
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · rw [tripodMexArray_zero_zero] at ha_ge; omega
    · rw [tripodMexArray_zero_right c hapos] at ha_ge; split_ifs at ha_ge <;> omega
  have hsum_range : ∑ v ∈ Finset.Icc 1 (8 * k - 2), (aboveSet c r v).card =
      ∑ v ∈ Finset.range (8 * k - 1), (aboveSet c r v).card := by
    have hsplit : Finset.range (8 * k - 1) = insert 0 (Finset.Icc 1 (8 * k - 2)) := by
      ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hv0_empty, Finset.card_empty, Nat.zero_add]
  have hcomm_sum : ∑ v ∈ Finset.range (8 * k - 1), (aboveSet c r v).card =
      ∑ a ∈ Finset.range r,
        ((Finset.range (8 * k - 1)).filter fun v ↦ r ≤ tripodMexArray c a v).card := by
    have h1 (v : ℕ) : (aboveSet c r v).card =
        ∑ a ∈ Finset.range r, if r ≤ tripodMexArray c a v then 1 else 0 := by
      rw [aboveSet, Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 (a : ℕ) :
        ((Finset.range (8 * k - 1)).filter fun v ↦ r ≤ tripodMexArray c a v).card =
        ∑ v ∈ Finset.range (8 * k - 1), if r ≤ tripodMexArray c a v then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [h1, h2]; exact Finset.sum_comm
  have hsplit_r : Finset.range r =
      Finset.range (r - (4 * k - 1)) ∪ Finset.Ico (r - (4 * k - 1)) r := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (r - (4 * k - 1))) (Finset.Ico (r - (4 * k - 1)) r) :=
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      have := Finset.mem_range.mp ha₁; have := (Finset.mem_Ico.mp ha₂).1; omega
  rw [hsum_range, hcomm_sum, hsplit_r, Finset.sum_union hdisj]
  have hlow_zero : ∑ a ∈ Finset.range (r - (4 * k - 1)),
      ((Finset.range (8 * k - 1)).filter fun v ↦ r ≤ tripodMexArray c a v).card = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨hv_lt, hb_ge⟩ := Finset.mem_filter.mp hv
        have := Finset.mem_range.mp ha; let b := tripodMexArray c a v
        have hba : tripodMexArray c b a = v :=
          tripodMexArray_comm c a b ▸ (tripodMexArray_eq_iff_cycle_right hc a b v).mpr rfl
        have hv_lt' : v < 2 * (4 * k) - 1 := by have := Finset.mem_range.mp hv_lt; omega
        have := (band_row_lt_iff hc hband (r := b) (b := a) (by omega)).mp (hba ▸ hv_lt'); omega
  have hico_eq : ∑ a ∈ Finset.Ico (r - (4 * k - 1)) r,
      ((Finset.range (8 * k - 1)).filter fun v ↦ r ≤ tripodMexArray c a v).card =
      ∑ i ∈ Finset.range (4 * k - 1), (i + 1) := by
    have himg : Finset.Ico (r - (4 * k - 1)) r =
        (Finset.range (4 * k - 1)).image (fun i ↦ r - (4 * k - 1) + i) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨a - (r - (4 * k - 1)), by omega, by omega⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; let a := r - (4 * k - 1) + i
    have hflt : ((Finset.range (8 * k - 1)).filter fun v ↦ r ≤ tripodMexArray c a v) =
        (Finset.Icc r (a + (4 * k - 1))).image (tripodMexArray c a) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨hv_lt, hv_ge⟩ ↦ ⟨tripodMexArray c a v, ⟨hv_ge, ?_⟩,
        tripodMexArray_involution_right hc a v⟩, ?_⟩
      · have hlt' : tripodMexArray c a (tripodMexArray c a v) < 2 * (4 * k) - 1 := by
          rw [tripodMexArray_involution_right hc]; omega
        exact ((band_row_lt_iff hc hband (r := a) (by dsimp [a]; omega)).mp hlt').2
      · rintro ⟨b, ⟨hb₁, hb₂⟩, rfl⟩
        have hlt' := (band_row_lt_iff hc hband (r := a) (b := b) (by dsimp [a]; omega)).mpr
          ⟨by dsimp [a]; omega, hb₂⟩
        exact ⟨by omega, by rwa [tripodMexArray_involution_right hc]⟩
    rw [hflt, Finset.card_image_of_injective _ (injective_tripodMexArray_row hc a), Nat.card_Icc]
    dsimp [a]; omega
  rw [hlow_zero, Nat.zero_add, hico_eq]
  have h2 := two_mul_sum_range_succ (4 * k - 1)
  have hmul : (4 * k - 1) * (4 * k - 1 + 1) = 4 * ((4 * k - 1) * k) := by
    rw [show 4 * k - 1 + 1 = k * 4 by omega, ← Nat.mul_assoc, Nat.mul_comm _ 4]
  exact ⟨(4 * k - 1) * k, by omega⟩

/-- Center and center-diagonal upper bound: if `0 < c`, `0 < k`, and `tripodMexArray c` admits a
band of radius `4 * k`, then `c ≤ 8 * k - 2` and `tripodMexArray c c c ≤ 8 * k - 2`. -/
theorem center_le_of_hasMexBand_four_mul {c k N : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) :
    c ≤ 8 * k - 2 ∧ tripodMexArray c c c ≤ 8 * k - 2 := by
  by_cases hpow : ∃ m ≥ 1, c = 2 ^ m - 1
  · obtain ⟨m, hm, hcm⟩ := hpow
    have hdiag : tripodMexArray c c c = c := tripodMexArray_center_diag_of_two_pow_sub_one hm hcm
    have hcle : c ≤ 8 * k - 2 := by
      by_contra! hgt; exact false_of_xor_rows_of_hasMexBand hc hk hband (j := m) (by omega)
        (fun v hv₁ _ b ↦ tripodMexArray_eq_xor_of_two_pow_sub_one hcm hm hv₁ (by omega) b)
    exact ⟨hcle, by rwa [hdiag]⟩
  · obtain ⟨j, hdvd, hndvd⟩ := exists_two_pow_valuation_succ c
    obtain ⟨hdiag_eq, hdiag_ge, hdiag_lt⟩ := (tripodMexArray_center_diag hc).2 hpow j hdvd hndvd
    have hdiag_le : tripodMexArray c c c ≤ 8 * k - 2 := by
      by_contra! hgt; rw [hdiag_eq] at hgt
      have h2j_ge : 8 * k ≤ 2 ^ j := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
        · exfalso
          rcases j with _ | j' <;> [ (simp at heq; omega); (rw [Nat.pow_succ] at heq; omega) ]
        · omega
      have hj_pos : 1 ≤ j := by rcases j with _ | j' <;> [ (simp at h2j_ge; omega); omega ]
      obtain ⟨q, hq⟩ := hdvd
      have hq_ge : 2 ≤ q := by
        have : 2 ^ j < c := hdiag_eq ▸ hdiag_lt
        exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp (by omega))
      exact false_of_xor_rows_of_hasMexBand hc hk hband h2j_ge (fun v hv₁ _ b ↦
        tripodMexArray_eq_xor_of_dvd_succ (by rw [Nat.mul_comm]; omega) hq_ge hj_pos hv₁
          (by omega) b)
    refine ⟨?_, hdiag_le⟩; by_contra! hc_gt
    let r := max c (N + 8 * k) + 1; have hr : max c (N + 8 * k) < r := Nat.lt_succ_self _
    have hcr : c < r := lt_of_le_of_lt (le_max_left _ _) hr; let v₀ := tripodMexArray c c c
    have hv₀_mem : v₀ ∈ Finset.Icc 1 (8 * k - 2) := Finset.mem_Icc.mpr ⟨hdiag_ge, hdiag_le⟩
    obtain ⟨q₀, hq₀⟩ := odd_card_inBoxSet_of_eq_diag hc hcr (by omega : 0 < v₀) (by omega) rfl
    obtain ⟨q₁, hq₁⟩ : Even (∑ v ∈ (Finset.Icc 1 (8 * k - 2)).erase v₀,
        (inBoxSet c r v).card) := even_sum_finset _ _ fun v hv ↦ by
      obtain ⟨hv_ne, hv_icc⟩ := Finset.mem_erase.mp hv; have := Finset.mem_Icc.mp hv_icc
      exact even_card_inBoxSet_of_ne hc (by omega) (by omega) hv_ne
    have hsum_inBox := (Finset.add_sum_erase _ (fun v ↦ (inBoxSet c r v).card) hv₀_mem).symm
    have hsum_total : (∑ v ∈ Finset.Icc 1 (8 * k - 2), (inBoxSet c r v).card) +
        (∑ v ∈ Finset.Icc 1 (8 * k - 2), (aboveSet c r v).card) = (8 * k - 2) * r := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ v ∈ Finset.Icc 1 (8 * k - 2),
          ((inBoxSet c r v).card + (aboveSet c r v).card) = ∑ _ ∈ Finset.Icc 1 (8 * k - 2), r :=
        Finset.sum_congr rfl fun v _ ↦ card_inBoxSet_add_aboveSet c r v
      rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show 8 * k - 2 + 1 - 1 = 8 * k - 2 by omega]
    obtain ⟨q₂, hq₂⟩ := even_sum_aboveSet_band hc hk hband hr
    have : (8 * k - 2) * r = 2 * ((4 * k - 1) * r) := by
      rw [show 8 * k - 2 = 2 * (4 * k - 1) by omega, Nat.mul_assoc]
    omega

/-! ### Eight-Row Post-Band Realization (`D(8, 4 * k)`), Parity, and Band Induction -/

/-- Eight-row post-band state in `Seed 8 (4 * k)` ($D(8, 4k)$) realized at barrier row `r` of
`tripodMexArray c`: entry `(i, j)` records whether `8 * k - 1 + i.1` appears above row `r` in
column `r + j.1`. -/
def mexBandSeedEight (c k r : ℕ) : Seed 8 (4 * k) where
  entry i j := decide (∃ a < r, tripodMexArray c a (r + j.1) = 8 * k - 1 + i.1)
theorem mexBandSeedEight_def (c k r : ℕ) :
    mexBandSeedEight c k r =
      ⟨fun i j ↦ decide (∃ a < r, tripodMexArray c a (r + j.1) = 8 * k - 1 + i.1)⟩ := rfl
@[simp, grind =] theorem mexBandSeedEight_entry (c k r : ℕ) (i : Fin 8)
    (j : Fin (2 * (4 * k) + 8)) : (mexBandSeedEight c k r).entry i j =
      decide (∃ a < r, tripodMexArray c a (r + j.1) = 8 * k - 1 + i.1) := rfl

/-- Right-tail vanishing of `mexBandSeedEight c k r`: for `r > max c (8 * k + 6)`, every `true`
entry in `mexBandSeedEight c k r` lies at column `j.1 ≤ 8 * k + 5`. -/
theorem mexBandSeedEight_entry_eq_false_of_ge {c k r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hr : max c (8 * k + 6) < r) (i : Fin 8) {j : Fin (2 * (4 * k) + 8)}
    (hj : 8 * k + 6 ≤ j.1) : (mexBandSeedEight c k r).entry i j = false := by
  rw [mexBandSeedEight_entry, decide_eq_false_iff_not]; rintro ⟨a, ha, heq⟩
  have := postBand_col_bounds hc (by omega) (by have := i.2; omega) ha (by omega) heq
  have := i.2; omega

private lemma mexBandSeedEight_rowWeight_eq_aboveSet {c k r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hr : max c (8 * k + 6) < r) (i : Fin 8) :
    (mexBandSeedEight c k r).rowWeight i = (aboveSet c r (8 * k - 1 + i.1)).card := by
  classical
  have hv_pos : 0 < 8 * k - 1 + i.1 := by omega
  have hr_gt : max c (8 * k - 1 + i.1) < r := by have := i.2; omega
  rw [Seed.rowWeight_def]
  refine (Finset.card_bij (fun a (ha : a ∈ aboveSet c r (8 * k - 1 + i.1)) ↦
    (⟨tripodMexArray c a (8 * k - 1 + i.1) - r, by
      obtain ⟨ha_lt, hb_ge⟩ := Finset.mem_filter.mp ha
      have hb_val := (tripodMexArray_eq_iff_cycle_right hc a _ (8 * k - 1 + i.1)).mpr rfl
      have := postBand_col_bounds hc hv_pos hr_gt (Finset.mem_range.mp ha_lt) hb_ge hb_val
      have := i.2; omega⟩ : Fin (2 * (4 * k) + 8))) ?_ ?_ ?_).symm
  · intro a ha; obtain ⟨ha_lt, hb_ge⟩ := Finset.mem_filter.mp ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mexBandSeedEight_entry,
      decide_eq_true_eq]
    exact ⟨a, Finset.mem_range.mp ha_lt, by
      rw [show r + (tripodMexArray c a (8 * k - 1 + i.1) - r) =
        tripodMexArray c a (8 * k - 1 + i.1) by omega]
      exact (tripodMexArray_eq_iff_cycle_right hc a _ _).mpr rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2
    have hval := congrArg Fin.val heq; dsimp at hval
    exact injective_tripodMexArray_col hc (8 * k - 1 + i.1) (by omega :
      tripodMexArray c a₁ (8 * k - 1 + i.1) = tripodMexArray c a₂ (8 * k - 1 + i.1))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mexBandSeedEight_entry,
      decide_eq_true_eq] at hj
    obtain ⟨a, ha_lt, ha_eq⟩ := hj
    have := (tripodMexArray_eq_iff_cycle_right hc a (r + j.1) _).mp ha_eq
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, by omega⟩, by ext; dsimp; omega⟩

/-- Parity invariants of realized `D(8, 4 * k)` states: under `0 < c`, `0 < k`, and
`HasMexBand c (4 * k) N`, for all `r > 8 * k + 6`, `mexBandSeedEight c k r` satisfies both
`Seed.HasEqualRowParity` and `Seed.HasEvenWeight`. -/
theorem mexBandSeedEight_parity {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : 8 * k + 6 < r) :
    (mexBandSeedEight c k r).HasEqualRowParity ∧ (mexBandSeedEight c k r).HasEvenWeight := by
  obtain ⟨hc_le, hdiag_le⟩ := center_le_of_hasMexBand_four_mul hc hk hband
  have hr_max : max c (8 * k + 6) < r := by omega
  have hrow_even : ∀ i : Fin 8, ∃ q : ℕ,
      2 * q + (mexBandSeedEight c k r).rowWeight i = r := fun i ↦ by
    obtain ⟨q, hq⟩ := even_card_inBoxSet_of_ne (r := r) hc (v := 8 * k - 1 + i.1)
      (by omega) (by omega) (by omega)
    have hsum := card_inBoxSet_add_aboveSet c r (8 * k - 1 + i.1)
    rw [← mexBandSeedEight_rowWeight_eq_aboveSet hc hk hr_max i] at hsum; exact ⟨q, by omega⟩
  refine ⟨Seed.hasEqualRowParity_iff _ |>.mpr fun i j ↦ ?_, ?_⟩
  · obtain ⟨q₁, hq₁⟩ := hrow_even i; obtain ⟨q₂, hq₂⟩ := hrow_even j; omega
  · rw [Seed.hasEvenWeight_iff, Seed.totalWeight_def]
    have htot : (∑ i : Fin 8, (inBoxSet c r (8 * k - 1 + i.1)).card) +
        (∑ i : Fin 8, (mexBandSeedEight c k r).rowWeight i) = 8 * r := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ i : Fin 8, ((inBoxSet c r (8 * k - 1 + i.1)).card +
          (mexBandSeedEight c k r).rowWeight i) = ∑ _ : Fin 8, r :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mexBandSeedEight_rowWeight_eq_aboveSet hc hk hr_max i]
          exact card_inBoxSet_add_aboveSet c r _
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨q, hq⟩ := even_sum_finset Finset.univ
      (fun i : Fin 8 ↦ (inBoxSet c r (8 * k - 1 + i.1)).card) fun i _ ↦
      even_card_inBoxSet_of_ne hc (by omega) (by omega) (by omega)
    exact ⟨4 * r - q, by omega⟩

private lemma mexBandSeedEight_placedCol?_characterization {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : N + 8 * k + 6 < r) (i : Fin 8) :
    (tripodMexArray c r (8 * k - 1 + i.1) < r → (mexBandSeedEight c k r).placedCol? i = none) ∧
    (r ≤ tripodMexArray c r (8 * k - 1 + i.1) →
      ∃ hlt : tripodMexArray c r (8 * k - 1 + i.1) - r < 2 * (4 * k) + 8,
        (mexBandSeedEight c k r).placedCol? i =
          some ⟨tripodMexArray c r (8 * k - 1 + i.1) - r, hlt⟩) := by
  obtain ⟨hc_le, _⟩ := center_le_of_hasMexBand_four_mul hc hk hband
  let s := mexBandSeedEight c k r; have hr_band : N + 4 * k < r := by omega
  suffices ∀ m : ℕ, ∀ hm : m < 8,
      (tripodMexArray c r (8 * k - 1 + m) < r → s.placedCol? ⟨m, hm⟩ = none) ∧
      (r ≤ tripodMexArray c r (8 * k - 1 + m) →
        ∃ hlt : tripodMexArray c r (8 * k - 1 + m) - r < 2 * (4 * k) + 8,
          s.placedCol? ⟨m, hm⟩ = some ⟨tripodMexArray c r (8 * k - 1 + m) - r, hlt⟩) from
    this i.1 i.2
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; let b := tripodMexArray c r (8 * k - 1 + m)
    have hrb := (tripodMexArray_eq_iff_cycle_right hc r b (8 * k - 1 + m)).mpr rfl
    refine ⟨fun hblt ↦ (Seed.placedCol?_eq_none_iff _ _).mpr fun h0 ↦ Or.inl ?_, fun hbge ↦ ?_⟩
    · simp only [s, mexBandSeedEight_entry, Nat.add_zero, decide_eq_true_eq]
      exact ⟨b, hblt, by rwa [tripodMexArray_comm]⟩
    · have hb_le : b ≤ r + (8 * k - 1 + m) := tripodMexArray_le_add c (by omega) (by omega)
      have hlt_col : b - r < 2 * (4 * k) + 8 := by omega
      refine ⟨hlt_col, ?_⟩; let col : Fin (2 * (4 * k) + 8) := ⟨b - r, hlt_col⟩
      have hb_ge' : r ≤ b := hbge
      have hb_ge_band : r + 4 * k ≤ b := by
        by_contra! hlt_b
        have hv_lt := (band_row_lt_iff hc hband hr_band (b := b)).mpr ⟨by omega, by omega⟩
        rw [hrb] at hv_lt; omega
      rw [Seed.placedCol?_eq_some_iff]; refine ⟨?_, by dsimp [col]; omega, ?_, ?_, ?_⟩
      · simp only [s, mexBandSeedEight_entry, Nat.add_zero, decide_eq_false_iff_not]
        rintro ⟨a, ha_lt, ha_eq⟩
        have hra : tripodMexArray c r a = 8 * k - 1 + m := by rwa [tripodMexArray_comm]
        have := injective_tripodMexArray_row hc r (hra.trans hrb.symm); omega
      · rw [show s.entry ⟨m, hm⟩ col = decide (∃ a < r, tripodMexArray c a b = 8 * k - 1 + m) by
          simp [s, col, Nat.add_sub_of_le hb_ge'], decide_eq_false_iff_not]
        exact fun ⟨a, ha_lt, ha_eq⟩ ↦ tripodMexArray_ne_of_lt_left hc ha_lt (ha_eq.trans hrb.symm)
      · intro j hji hsome
        obtain ⟨ih_none, ih_some⟩ := ih j.1 (Fin.lt_def.mp hji) j.2
        rcases lt_or_ge (tripodMexArray c r (8 * k - 1 + j.1)) r with hlt_j | hge_j
        · rw [ih_none hlt_j] at hsome; cases hsome
        · obtain ⟨_, hpc_j⟩ := ih_some hge_j; rw [hpc_j] at hsome
          have hval_eq := congrArg Fin.val (Option.some.inj hsome); dsimp [col] at hval_eq
          have := injective_tripodMexArray_row hc r
            (by omega : tripodMexArray c r (8 * k - 1 + j.1) = b)
          have : j.1 < m := Fin.lt_def.mp hji; omega
      · intro d hd h4k hfd; by_contra hno_j; push Not at hno_j
        let w := tripodMexArray c r (r + d.1)
        have hw_ge_band : 8 * k - 1 ≤ w := by
          by_contra! hw_lt
          have := (band_row_lt_iff hc hband hr_band (b := r + d.1)).mp
            (by dsimp [w] at hw_lt; omega); omega
        have hw_gt_v : 8 * k - 1 + m < w := by
          rcases lt_trichotomy w (8 * k - 1 + m) with hw_lt | hw_eq | hw_gt
          · exfalso; let j_idx : ℕ := w - (8 * k - 1)
            have hj_m : j_idx < m := by dsimp [j_idx] at *; omega
            have hbj : tripodMexArray c r (8 * k - 1 + j_idx) = r + d.1 := by
              rw [show 8 * k - 1 + j_idx = w by dsimp [j_idx]; omega]
              exact (tripodMexArray_eq_iff_cycle_right hc r (r + d.1) w).mp rfl
            obtain ⟨_, hpc_d⟩ := (ih j_idx hj_m (by omega)).2 (by omega)
            exact hno_j ⟨j_idx, by omega⟩ (Fin.lt_def.mpr hj_m)
              (by rw [hpc_d]; congr 1; ext; dsimp; omega)
          · have := injective_tripodMexArray_row hc r (hw_eq.trans hrb.symm)
            have : d.1 < col.1 := Fin.lt_def.mp hd; dsimp [col] at this; omega
          · exact hw_gt
        rcases ((tripodMexArray_eq_iff c (by omega : 0 < r)
          (by omega : 0 < r + d.1)).mp (rfl : tripodMexArray c r (r + d.1) = w)).2.2
            (8 * k - 1 + m) hw_gt_v with ⟨a, ha_lt, ha_eq⟩ | ⟨b', hb'_lt, hb'_eq⟩
        · simp only [s, mexBandSeedEight_entry, decide_eq_false_iff_not] at hfd
          exact hfd ⟨a, ha_lt, ha_eq⟩
        · have := injective_tripodMexArray_row hc r (hb'_eq.trans hrb.symm)
          have : d.1 < col.1 := Fin.lt_def.mp hd; dsimp [col] at this; omega
private lemma mexBandSeedEight_placedCol?_eq_some_iff {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : N + 8 * k + 6 < r)
    (i : Fin 8) (d : Fin (2 * (4 * k) + 8)) :
    (mexBandSeedEight c k r).placedCol? i = some d ↔
      tripodMexArray c r (r + d.1) = 8 * k - 1 + i.1 := by
  obtain ⟨hnone, hsome⟩ := mexBandSeedEight_placedCol?_characterization hc hk hband hr i
  refine ⟨fun hpc ↦ ?_, fun hrd ↦ ?_⟩
  · rcases lt_or_ge (tripodMexArray c r (8 * k - 1 + i.1)) r with hlt | hge
    · rw [hnone hlt] at hpc; cases hpc
    · obtain ⟨_, hpc'⟩ := hsome hge; rw [hpc'] at hpc
      have hd_eq := congrArg Fin.val (Option.some.inj hpc); dsimp at hd_eq
      rw [show r + d.1 = tripodMexArray c r (8 * k - 1 + i.1) by omega]
      exact (tripodMexArray_eq_iff_cycle_right hc r _ _).mpr rfl
  · have hcr := (tripodMexArray_eq_iff_cycle_right hc r (r + d.1) _).mp hrd
    obtain ⟨_, hpc'⟩ := hsome (by omega); rw [hpc']; congr 1; ext; dsimp; omega

/-- Exact one-step realization of `D(8, 4 * k)` on `tripodMexArray c`: once `r > N + 8 * k + 6`,
advancing the barrier from `r` to `r + 1` steps `mexBandSeedEight c k r` by `Seed.step`. -/
theorem mexBandSeedEight_step {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : N + 8 * k + 6 < r) :
    (mexBandSeedEight c k r).step = mexBandSeedEight c k (r + 1) := by
  obtain ⟨hc_le, _⟩ := center_le_of_hasMexBand_four_mul hc hk hband
  ext i j; rw [Seed.step_def, Seed.shiftLeft_entry]; split_ifs with hj
  · rw [Seed.preShift_entry]
    by_cases hpc : (mexBandSeedEight c k r).placedCol? i = some ⟨j.1 + 1, hj⟩
    · simp only [hpc, ↓reduceIte]
      have hrd := (mexBandSeedEight_placedCol?_eq_some_iff hc hk hband hr i ⟨j.1 + 1, hj⟩).mp hpc
      symm; rw [mexBandSeedEight_entry, decide_eq_true_eq]
      exact ⟨r, Nat.lt_succ_self r, by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using hrd⟩
    · simp only [hpc, ↓reduceIte, mexBandSeedEight_entry, decide_eq_decide]
      have hne_r := mt (mexBandSeedEight_placedCol?_eq_some_iff hc hk hband hr i ⟨j.1 + 1, hj⟩).mpr
        hpc
      refine ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, by omega,
          by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using heq⟩, fun ⟨a, ha, heq⟩ ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with halt | haeq
      · exact ⟨a, halt, by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using heq⟩
      · subst a; exact absurd (by simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using heq) hne_r
  · exact (mexBandSeedEight_entry_eq_false_of_ge hc hk (by omega) i (by omega)).symm
private lemma mexBandSeedEight_iterate_step {c k N r : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hband : HasMexBand c (4 * k) N) (hr : N + 8 * k + 6 < r) (t : ℕ) :
    Seed.step^[t] (mexBandSeedEight c k r) = mexBandSeedEight c k (r + t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih,
      mexBandSeedEight_step hc hk hband (by omega), Nat.add_assoc]
private lemma exists_eventually_periodicPts {α : Type*} (univ_s : Finset α)
    (hmem : ∀ y, y ∈ univ_s) (f : α → α) (x : α) :
    ∃ T : ℕ, ∀ t ≥ T, f^[t] x ∈ Function.periodicPts f := by
  classical
  have hnot_inj : ¬ Function.Injective (fun i : Fin (univ_s.card + 1) ↦ f^[i.1] x) := fun hinj ↦ by
    have hcard := Finset.card_le_card (s := Finset.univ.image
      fun i : Fin (univ_s.card + 1) ↦ f^[i.1] x) (t := univ_s) (fun _ _ ↦ hmem _)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard; omega
  simp only [Function.Injective, not_forall] at hnot_inj; obtain ⟨i, j, heq, hij⟩ := hnot_inj
  have aux : ∀ u v : ℕ, u < v → f^[u] x = f^[v] x →
      ∀ t ≥ u, f^[t] x ∈ Function.periodicPts f := fun u v huv huv_eq t ht ↦ by
    refine Function.mk_mem_periodicPts (by omega : 0 < v - u) ?_
    change f^[v - u] (f^[t] x) = f^[t] x
    have h1 : f^[t] x = f^[t - u] (f^[u] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
    have h2 : f^[v - u] (f^[u] x) = f^[u] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt huv), huv_eq.symm]
    rw [h1, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h2]
  rcases lt_trichotomy i.1 j.1 with hlt | hval_eq | hgt
  · exact ⟨i.1, aux i.1 j.1 hlt heq⟩
  · exact absurd (Fin.ext hval_eq) hij
  · exact ⟨j.1, aux j.1 i.1 hgt heq.symm⟩

/-- Band induction from periodic-orbit stability in `D(8, 4 * n)`: if every periodic seed in
`Seed 8 (4 * n)` (`n > 0`) with equal row parity and even total weight is stable, then for any
`0 < c` and `0 < k`, a diagonal band of radius `4 * k` in `tripodMexArray c` implies a diagonal
band of radius `4 * k + 4`. -/
theorem hasMexBand_add_four_of_periodic_isStable
    (hstable : ∀ n > 0, ∀ s : Seed 8 (4 * n),
      s.HasEqualRowParity → s.HasEvenWeight →
      s ∈ Function.periodicPts Seed.step → Seed.IsStable (k := 4) s)
    {c k N : ℕ} (hc : 0 < c) (hk : 0 < k) (hband : HasMexBand c (4 * k) N) :
    ∃ N' : ℕ, HasMexBand c (4 * k + 4) N' := by
  let R₁ := N + 8 * k + 7; have hR₁ : N + 8 * k + 6 < R₁ := Nat.lt_succ_self _
  obtain ⟨T, hT_per⟩ := exists_eventually_periodicPts Finset.univ (fun _ ↦ Finset.mem_univ _)
    Seed.step (mexBandSeedEight c k R₁)
  let R₂ := R₁ + T
  have hmem_per : ∀ r ≥ R₂, mexBandSeedEight c k r ∈ Function.periodicPts Seed.step := fun r hr ↦ by
    have heq := mexBandSeedEight_iterate_step hc hk hband hR₁ (r - R₁)
    rw [show R₁ + (r - R₁) = r by omega] at heq; exact heq ▸ hT_per (r - R₁) (by omega)
  have hright_four : ∀ r ≥ R₂, ∀ m : ℕ, 4 * k ≤ m → m < 4 * k + 4 →
      tripodMexArray c r (r + m) ≤ 8 * k + 6 := fun r hr m hm₁ hm₂ ↦ by
    have hstep_per : (mexBandSeedEight c k r).step ∈ Function.periodicPts Seed.step := by
      rw [mexBandSeedEight_step hc hk hband (by omega)]; exact hmem_per (r + 1) (by omega)
    obtain ⟨hpar₁, heven₁⟩ := mexBandSeedEight_parity hc hk hband (r := r) (by omega)
    obtain ⟨hpar₂, heven₂⟩ := mexBandSeedEight_parity hc hk hband (r := r + 1) (by omega)
    rw [← mexBandSeedEight_step hc hk hband (by omega)] at hpar₂ heven₂
    have hrange := Seed.placedCol?_range_of_isStable_step (k := 4) (n := 4 * k) (by omega)
      (by omega) (hstable k hk _ hpar₁ heven₁ (hmem_per r hr))
      (hstable k hk _ hpar₂ heven₂ hstep_per)
    let d : Fin (2 * (4 * k) + 8) := ⟨m, by omega⟩
    obtain ⟨i, hi⟩ : d ∈ {col : Fin (2 * (4 * k) + 8) |
        ∃ i, (mexBandSeedEight c k r).placedCol? i = some col} := by rw [hrange]; exact ⟨hm₁, hm₂⟩
    have hrd := (mexBandSeedEight_placedCol?_eq_some_iff hc hk hband (by omega) i d).mp hi
    dsimp [d] at hrd; have := i.2; omega
  refine ⟨R₂ + 4 * k + 4, by omega, fun a ha b _ ↦ ?_⟩
  let I := Finset.Icc (a - (4 * k + 3)) (a + (4 * k + 3))
  have hsub : I.image (tripodMexArray c a) ⊆ Finset.range (8 * k + 7) := fun v hv ↦ by
    obtain ⟨b', hb'I, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨hb'₁, hb'₂⟩ := Finset.mem_Icc.mp hb'I
    refine Finset.mem_range.mpr ?_
    by_cases hmid : a ≤ b' + (4 * k - 1) ∧ b' ≤ a + (4 * k - 1)
    · have := (hband.le_iff (by omega) (by omega)).mp hmid; omega
    · by_cases hright : a + 4 * k ≤ b'
      · have := hright_four a (by omega) (b' - a) (by omega) (by omega)
        rw [show a + (b' - a) = b' by omega] at this; omega
      · have := hright_four b' (by omega) (a - b') (by omega) (by omega)
        rw [show b' + (a - b') = a by omega, tripodMexArray_comm] at this; omega
  have himg_eq : I.image (tripodMexArray c a) = Finset.range (8 * k + 7) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_range, Finset.card_image_of_injective I (injective_tripodMexArray_row hc a)]
    dsimp [I]; rw [Nat.card_Icc]; omega
  have hmem_iff : b ∈ I ↔ tripodMexArray c a b < 8 * k + 7 := by
    rw [← Finset.mem_range, ← himg_eq, Finset.mem_image]
    exact ⟨fun hbI ↦ ⟨b, hbI, rfl⟩,
      fun ⟨b', hb'I, heq⟩ ↦ injective_tripodMexArray_row hc a heq ▸ hb'I⟩
  simp only [I, Finset.mem_Icc] at hmem_iff; omega

/-- **Band Induction Conjecture**: for every center `c > 0` and `k > 0`, if
`tripodMexArray c` admits a diagonal band of radius `4 * k` (`|a - b| ≤ 4 * k - 1 ↔
C_c(a, b) ≤ 8 * k - 2` beyond `N`), then it admits a diagonal band of radius `4 * k + 4`
(`|a - b| ≤ 4 * k + 3 ↔ C_c(a, b) ≤ 8 * k + 6` beyond some `N'`). -/
def BandInductionConjecture : Prop :=
  ∀ c > 0, ∀ k > 0, ∀ N : ℕ, HasMexBand c (4 * k) N → ∃ N' : ℕ, HasMexBand c (4 * k + 4) N'

theorem bandInductionConjecture_def :
    BandInductionConjecture = (∀ c > 0, ∀ k > 0, ∀ N : ℕ,
      HasMexBand c (4 * k) N → ∃ N' : ℕ, HasMexBand c (4 * k + 4) N') := rfl

@[simp, grind =] theorem bandInductionConjecture_iff :
    BandInductionConjecture ↔ ∀ c > 0, ∀ k > 0, ∀ N : ℕ,
      HasMexBand c (4 * k) N → ∃ N' : ℕ, HasMexBand c (4 * k + 4) N' := Iff.rfl

/-- If every periodic orbit of `D(8, 4 * n)` with equal row parity and even total weight consists
of stable seeds, then `BandInductionConjecture` holds. -/
theorem bandInductionConjecture_of_periodic_isStable
    (hstable : ∀ n > 0, ∀ s : Seed 8 (4 * n),
      s.HasEqualRowParity → s.HasEvenWeight →
      s ∈ Function.periodicPts Seed.step → Seed.IsStable (k := 4) s) :
    BandInductionConjecture :=
  fun _ hc _ hk _ hband ↦ hasMexBand_add_four_of_periodic_isStable hstable hc hk hband

/-- Converse direction on realized array trajectories: if `tripodMexArray c` (`c > 0`, `k > 0`)
admits both a band of radius `4 * k` beyond `N` and a band of radius `4 * k + 4` beyond `N'`, then
every realized seed `mexBandSeedEight c k r` for `r > max N N' + 8 * k + 8` is stable. -/
theorem isStable_mexBandSeedEight_of_hasMexBand_add_four {c k N N' r : ℕ}
    (hc : 0 < c) (hk : 0 < k) (hband : HasMexBand c (4 * k) N)
    (hband' : HasMexBand c (4 * k + 4) N') (hr : max N N' + 8 * k + 8 < r) :
    Seed.IsStable (k := 4) (mexBandSeedEight c k r) := by
  classical
  obtain ⟨hc_le, _⟩ := center_le_of_hasMexBand_four_mul hc hk hband
  rw [Seed.isStable_iff]
  intro j
  rw [Seed.derivedSeq_def]
  set b := r + j.1 with hb_def
  let rows : Finset ℕ := (Finset.range r).filter fun a ↦
    8 * k - 1 ≤ tripodMexArray c a b ∧ tripodMexArray c a b ≤ 8 * k + 6
  have hcard_eq : (Finset.univ.filter fun i : Fin 8 ↦
      (mexBandSeedEight c k r).entry i j = true).card = rows.card := by
    refine (Finset.card_bij (fun a (ha : a ∈ rows) ↦
      (⟨tripodMexArray c a b - (8 * k - 1), by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha; omega⟩ : Fin 8)) ?_ ?_ ?_).symm
    · intro a ha; obtain ⟨ha_lt, h1, h2⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mexBandSeedEight_entry,
        decide_eq_true_eq, ← hb_def]
      exact ⟨a, Finset.mem_range.mp ha_lt, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨_, h1₁, _⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨_, h1₂, _⟩ := Finset.mem_filter.mp ha₂
      have hval : tripodMexArray c a₁ b - (8 * k - 1) = tripodMexArray c a₂ b - (8 * k - 1) :=
        congrArg Fin.val heq
      exact injective_tripodMexArray_col hc b
        (show tripodMexArray c a₁ b = tripodMexArray c a₂ b by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mexBandSeedEight_entry,
        decide_eq_true_eq, ← hb_def] at hi
      obtain ⟨a, ha_lt, ha_eq⟩ := hi
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt,
        by rw [ha_eq]; have := i.2; omega⟩, by ext; dsimp; omega⟩
  have hrows_eq : rows = Finset.Icc (b - (4 * k + 3)) (min (r - 1) (b - 4 * k)) := by
    ext a
    simp only [rows, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨ha_lt, h1, h2⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · exfalso
        rw [tripodMexArray_zero_left c (by omega)] at h2
        split_ifs at h2 <;> omega
      · have hca : tripodMexArray c a (tripodMexArray c a b) = b :=
          tripodMexArray_involution_right hc a b
        have hb_le : b ≤ a + tripodMexArray c a b := by
          have := tripodMexArray_le_add c ha_pos (by omega : 0 < tripodMexArray c a b)
          omega
        have haN : N < a := by have := le_max_left N N'; omega
        have haN' : N' < a := by have := le_max_right N N'; omega
        have hbN : N < b := by have := le_max_left N N'; omega
        have hbN' : N' < b := by have := le_max_right N N'; omega
        have hnot_in := mt (hband.le_iff haN hbN).mp (by omega)
        have hin' := (hband'.le_iff haN' hbN').mpr (by omega)
        omega
    · rintro ⟨ha_ge, ha_le_r, ha_le_b⟩
      have haN : N < a := by have := le_max_left N N'; omega
      have haN' : N' < a := by have := le_max_right N N'; omega
      have hbN : N < b := by have := le_max_left N N'; omega
      have hbN' : N' < b := by have := le_max_right N N'; omega
      have hnot_in := mt (hband.le_iff haN hbN).mpr (by omega)
      have hin' := (hband'.le_iff haN' hbN').mp ⟨by omega, by omega⟩
      exact ⟨by omega, by omega, by omega⟩
  rw [hcard_eq, hrows_eq, Nat.card_Icc]
  split_ifs with hj1 hj2
  · rw [min_eq_right (by omega)]; omega
  · rw [min_eq_left (by omega)]; omega
  · rw [min_eq_left (by omega)]; omega

end Papers.arxiv_2401_07943
