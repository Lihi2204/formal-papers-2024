module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Kravitz, "Relative sizes of iterated
   sumsets", arXiv:2412.18598, https://arxiv.org/abs/2412.18598, DOI:
   https://doi.org/10.1016/j.jnt.2025.01.007. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18598.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Prescribing Equalities and Limiting Relative Orders in the Integers

Formalization of the improved building blocks, the integer extension theorem, and source
discrepancies
counterexamples for Noah Kravitz, *Relative sizes of iterated sumsets* (`arXiv:2412.18598`).

## Main declarations

* `nestedTwoIntervalSet`, `nestedTwoIntervalSet_def`, `zero_mem_nestedTwoIntervalSet`,
  `nestedTwoIntervalSet_subset_Icc`, `nsmul_nestedTwoIntervalSet_eq_biUnion`: the nested
  four-interval building block `Z(u, v, w) ⊆ ℤ` and its `j`-fold iterated sumset decomposition.
* `card_nsmul_nestedTwoIntervalSet_strictMono`, `card_nsmul_nestedTwoIntervalSet_eq_of_lt`,
  `nsmul_nestedTwoIntervalSet_eq_Icc_of_gt`: repaired monotonicity, lower-order constancy, and
  higher-order full-interval collapse for `j • Z(u, v, w)`.
* `extW`, `extU`, `extV`: explicit common-`w` parameter choices satisfying all four building-block
  bounds simultaneously for every `h : Fin H`.
* `image_baseBHom_piFinset_Icc`, `thm_extension`: realization of any finite family of tuples
  `τ : Fin H → Fin n → ℕ` at orders `1 ≤ h ≤ H` together with any limiting tuple `τInf` for all
  `h > H` by nonempty finite subsets of `ℤ`.
* `erratum_Z_bounds_counterexample`, `erratum_Z_endpoint_counterexample`,
  `erratum_thm_extension_finite_group`: counterexamples documenting the parameter-range and
  ambient-group typos in the source paper.

## Source correspondence

* Section 3.1 (`Z(u, v, w)`): `nestedTwoIntervalSet` and its cardinality/interval properties.
* Section 3.2 and Theorem `thm:extension`: `thm_extension`.

## Formalization Notes

* In Section 3.1 (`arXiv:2412.18598`, line 243), the lower/upper bounds on `v_i` are stated as
  `max ((h + 1) * u) (w / (h + 2)) ≤ v₁ < ... < vₙ ≤ min ((h + 2) * u) (w / (h + 1))`. First,
  `v_i > (h + 1) * u` causes inner intervals at order `h` to stay disjoint
  (`erratum_Z_bounds_counterexample`); the intended interval is `(h * u, (h + 1) * u]`. Second,
  equality at the right endpoint `(h + 1) * v_n = w` allows outer blocks at order `h` to touch
  (`erratum_Z_endpoint_counterexample`), requiring strict inequality `(h + 1) * v_i < w`.
* In Theorem `thm:extension` (`arXiv:2412.18598`, line 113), `G` appears as a typo for `ℤ`
  (`erratum_thm_extension_finite_group`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2412_18598

/-! ### Section 3.1: Nested two-interval building block `Z(u, v, w)` -/

section BuildingBlock

/-- Nested four-interval subset `Z(u, v, w) ⊆ ℤ` defined by
`[0, u] ∪ [v - u, v] ∪ [w - v, w - v + u] ∪ [w - u, w]`. -/
def nestedTwoIntervalSet (u v w : ℕ) : Finset ℤ :=
  Finset.Icc 0 (u : ℤ) ∪ Finset.Icc ((v : ℤ) - u) v ∪
    Finset.Icc ((w : ℤ) - v) ((w : ℤ) - v + u) ∪ Finset.Icc ((w : ℤ) - u) w

/-- Definitional unfolding of `nestedTwoIntervalSet`. -/
theorem nestedTwoIntervalSet_def (u v w : ℕ) :
    nestedTwoIntervalSet u v w =
      Finset.Icc 0 (u : ℤ) ∪ Finset.Icc ((v : ℤ) - u) v ∪
        Finset.Icc ((w : ℤ) - v) ((w : ℤ) - v + u) ∪ Finset.Icc ((w : ℤ) - u) w :=
  rfl

/-- `0` belongs to `nestedTwoIntervalSet u v w`. -/
theorem zero_mem_nestedTwoIntervalSet (u v w : ℕ) :
    (0 : ℤ) ∈ nestedTwoIntervalSet u v w := by
  rw [nestedTwoIntervalSet_def]
  refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
  simp

/-- When `u ≤ v ≤ w`, `nestedTwoIntervalSet u v w` lies in `[0, w] ⊆ ℤ`. -/
theorem nestedTwoIntervalSet_subset_Icc {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    nestedTwoIntervalSet u v w ⊆ Finset.Icc 0 (w : ℤ) := by
  intro x hx
  rw [nestedTwoIntervalSet_def] at hx
  simp only [mem_union, mem_Icc] at hx ⊢
  omega

private def twoIntervalSet (u v : ℕ) : Finset ℤ :=
  Finset.Icc 0 (u : ℤ) ∪ Finset.Icc ((v : ℤ) - u) v

private lemma nestedTwoIntervalSet_eq_twoIntervalSet_union (u v w : ℕ) :
    nestedTwoIntervalSet u v w =
      twoIntervalSet u v ∪ ({(w : ℤ) - v} + twoIntervalSet u v) := by
  ext x
  simp only [nestedTwoIntervalSet_def, twoIntervalSet, mem_union, mem_Icc, mem_add,
    mem_singleton]
  constructor
  · rintro (((h | h) | h) | h)
    · left; left; exact h
    · left; right; exact h
    · right
      refine ⟨(w : ℤ) - v, rfl, x - ((w : ℤ) - v), Or.inl ⟨by omega, by omega⟩, by omega⟩
    · right
      refine ⟨(w : ℤ) - v, rfl, x - ((w : ℤ) - v), Or.inr ⟨by omega, by omega⟩, by omega⟩
  · rintro ((h | h) | ⟨_, rfl, y, h | h, rfl⟩)
    · left; left; left; exact h
    · left; left; right; exact h
    · left; right; omega
    · right; omega

private lemma nsmul_twoIntervalSet (j u v : ℕ) :
    j • twoIntervalSet u v =
      (Finset.range (j + 1)).biUnion fun l ↦
        Finset.Icc ((l : ℤ) * ((v : ℤ) - u)) ((l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u) := by
  rw [twoIntervalSet, nsmul_union_eq_biUnion]
  refine Finset.biUnion_congr rfl fun l hl ↦ ?_
  have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hu0 : (0 : ℤ) ≤ u := Nat.cast_nonneg u
  have hvu : (v : ℤ) - u ≤ v := by omega
  rw [nsmul_Icc_int hu0 (j - l), nsmul_Icc_int hvu l]
  have hle1 : ((j - l : ℕ) : ℤ) * 0 ≤ ((j - l : ℕ) : ℤ) * u := by positivity
  have hle2 : (l : ℤ) * ((v : ℤ) - u) ≤ (l : ℤ) * v :=
    mul_le_mul_of_nonneg_left hvu (Nat.cast_nonneg l)
  rw [Icc_add_Icc_int hle1 hle2]
  have hcast : ((j - l : ℕ) : ℤ) + (l : ℤ) = (j : ℤ) := by
    exact_mod_cast Nat.sub_add_cancel hl_le
  congr 1 <;> nlinarith

/-- Exact double-union decomposition of the `j`-fold iterated sumset of
`nestedTwoIntervalSet u v w`. -/
theorem nsmul_nestedTwoIntervalSet_eq_biUnion (j u v w : ℕ) :
    j • nestedTwoIntervalSet u v w =
      (Finset.range (j + 1)).biUnion fun m ↦
        (Finset.range (j + 1)).biUnion fun l ↦
          Finset.Icc ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u))
            ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u) := by
  rw [nestedTwoIntervalSet_eq_twoIntervalSet_union, nsmul_union_eq_biUnion]
  have hstep : ∀ m ∈ Finset.range (j + 1),
      (j - m) • twoIntervalSet u v + m • ({(w : ℤ) - v} + twoIntervalSet u v) =
        (Finset.range (j + 1)).biUnion fun l ↦
          Finset.Icc ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u))
            ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u) := by
    intro m hm
    have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [nsmul_add, nsmul_singleton, add_comm ({m • ((w : ℤ) - v)} : Finset ℤ),
      ← add_assoc, ← add_nsmul, Nat.sub_add_cancel hm_le, nsmul_twoIntervalSet]
    ext x
    simp only [mem_add, mem_biUnion, mem_range, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨y, ⟨l, hl, hy⟩, _, rfl, rfl⟩
      refine ⟨l, hl, ?_, ?_⟩ <;> simp only [nsmul_eq_mul] <;> omega
    · rintro ⟨l, hl, hlo, hhi⟩
      refine ⟨x - m • ((w : ℤ) - v), ⟨l, hl, ?_, ?_⟩, m • ((w : ℤ) - v), rfl, by omega⟩
      all_goals simp only [nsmul_eq_mul] at *; omega
  exact Finset.biUnion_congr rfl hstep

private lemma biUnion_Icc_step {N : ℕ} (a d L : ℤ) (hd : 0 ≤ d) (hstep : d ≤ L + 1) :
    (Finset.range (N + 1)).biUnion
        (fun k ↦ Finset.Icc (a + (k : ℤ) * d) (a + (k : ℤ) * d + L)) =
      Finset.Icc a (a + (N : ℤ) * d + L) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext x
    simp only [mem_union, mem_Icc, Nat.cast_succ]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by nlinarith, h2⟩
      · exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ a + (k : ℤ) * d + L
      · exact Or.inr ⟨h1, hx⟩
      · exact Or.inl ⟨by nlinarith, h2⟩

private lemma card_biUnion_Icc_step {N : ℕ} (a d : ℤ) (L : ℕ) (hgap : (L : ℤ) < d) :
    #((Finset.range (N + 1)).biUnion
        (fun k ↦ Finset.Icc (a + (k : ℤ) * d) (a + (k : ℤ) * d + L))) =
      (N + 1) * (L + 1) := by
  rw [Finset.card_biUnion]
  · have hterm : ∀ k ∈ Finset.range (N + 1),
        #(Finset.Icc (a + (k : ℤ) * d) (a + (k : ℤ) * d + L)) = L + 1 := by
      intro k _
      have hle : a + (k : ℤ) * d ≤ a + (k : ℤ) * d + L + 1 := by omega
      have hcard : (#(Finset.Icc (a + (k : ℤ) * d) (a + (k : ℤ) * d + L)) : ℤ) = L + 1 := by
        rw [Int.card_Icc_of_le _ _ hle]
        ring
      exact_mod_cast hcard
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_Icc]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℤ) + 1 ≤ k₂ := by exact_mod_cast hlt
      have hmul : (k₁ : ℤ) * d + d ≤ (k₂ : ℤ) * d := by nlinarith
      omega
    · have hk : (k₂ : ℤ) + 1 ≤ k₁ := by exact_mod_cast hgt
      have hmul : (k₂ : ℤ) * d + d ≤ (k₁ : ℤ) * d := by nlinarith
      omega

private lemma card_nsmul_nestedTwoIntervalSet_of_eq {h u v w : ℕ} (hh : 1 ≤ h)
    (hhu : h * u < v) (hvu : v ≤ (h + 1) * u) (hvw : (h + 1) * v < w) :
    #(h • nestedTwoIntervalSet u v w) = (h + 1) * (h * v + 1) := by
  rw [nsmul_nestedTwoIntervalSet_eq_biUnion]
  have hd : (0 : ℤ) ≤ (v : ℤ) - u := by
    have : u ≤ v := le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left u hh) hhu)
    omega
  have hstep : (v : ℤ) - u ≤ (h : ℤ) * u + 1 := by
    have : (v : ℤ) ≤ ((h : ℤ) + 1) * u := by exact_mod_cast hvu
    linarith
  have hinner : ∀ m ∈ Finset.range (h + 1),
      (Finset.range (h + 1)).biUnion (fun l ↦
        Finset.Icc ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u))
          ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u) + (h : ℤ) * u)) =
      Finset.Icc (0 + (m : ℤ) * ((w : ℤ) - v))
        (0 + (m : ℤ) * ((w : ℤ) - v) + ((h * v : ℕ) : ℤ)) := by
    intro m _
    rw [biUnion_Icc_step ((m : ℤ) * ((w : ℤ) - v)) ((v : ℤ) - u) ((h : ℤ) * u) hd hstep]
    push_cast
    congr 1 <;> ring
  rw [Finset.biUnion_congr rfl hinner]
  have hgap : ((h * v : ℕ) : ℤ) < (w : ℤ) - v := by
    have : ((h + 1) * v : ℤ) < w := by exact_mod_cast hvw
    push_cast at this ⊢
    linarith
  exact card_biUnion_Icc_step 0 ((w : ℤ) - v) (h * v) hgap

/-- At order `h`, the cardinalities `#(h • nestedTwoIntervalSet u (v i) w)` are strictly
increasing in `i`. -/
theorem card_nsmul_nestedTwoIntervalSet_strictMono {n h u w : ℕ} (hh : 1 ≤ h)
    {v : Fin n → ℕ} (hv : StrictMono v)
    (hhu : ∀ i, h * u < v i) (hvu : ∀ i, v i ≤ (h + 1) * u)
    (hvw : ∀ i, (h + 1) * v i < w) :
    StrictMono (fun i ↦ #(h • nestedTwoIntervalSet u (v i) w)) := by
  intro i k hik
  dsimp only
  rw [card_nsmul_nestedTwoIntervalSet_of_eq hh (hhu i) (hvu i) (hvw i),
    card_nsmul_nestedTwoIntervalSet_of_eq hh (hhu k) (hvu k) (hvw k)]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hv hik) hh) 1) (by omega)

private lemma card_nsmul_nestedTwoIntervalSet_of_disjoint {j u v w : ℕ}
    (hju : (j + 1) * u < v) (hjv : (j + 1) * v < w) :
    #(j • nestedTwoIntervalSet u v w) = (j + 1) * ((j + 1) * (j * u + 1)) := by
  rw [nsmul_nestedTwoIntervalSet_eq_biUnion, Finset.card_biUnion]
  · have hterm : ∀ m ∈ Finset.range (j + 1),
        #((Finset.range (j + 1)).biUnion fun l ↦
            Finset.Icc ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u))
              ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u)) =
          (j + 1) * (j * u + 1) := by
      intro m _
      have hgap_l : ((j * u : ℕ) : ℤ) < (v : ℤ) - u := by
        have h2 : ((j + 1) * u : ℤ) < v := by exact_mod_cast hju
        push_cast at h2 ⊢
        linarith
      have hrec := card_biUnion_Icc_step (N := j) ((m : ℤ) * ((w : ℤ) - v))
        ((v : ℤ) - u) (j * u) hgap_l
      simpa [Nat.cast_mul] using hrec
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro m₁ _ m₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, mem_biUnion, mem_range, mem_Icc]
    intro x hx₁ hx₂
    obtain ⟨l₁, hl₁, hx₁_lo, hx₁_hi⟩ := hx₁
    obtain ⟨l₂, hl₂, hx₂_lo, hx₂_hi⟩ := hx₂
    have hl₁' : (l₁ : ℤ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hl₁
    have hl₂' : (l₂ : ℤ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hl₂
    have hvu0 : (0 : ℤ) ≤ (v : ℤ) - u := by
      have : u ≤ v := le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by omega)) hju)
      omega
    have hgap_m : (j : ℤ) * v < (w : ℤ) - v := by
      have hvw' : ((j + 1) * v : ℤ) < w := by exact_mod_cast hjv
      linarith
    have hwv0 : (0 : ℤ) ≤ (w : ℤ) - v := by
      have : (0 : ℤ) ≤ (j : ℤ) * v := by positivity
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (m₁ : ℤ) + 1 ≤ m₂ := by exact_mod_cast hlt
      have hup : x ≤ (m₁ : ℤ) * ((w : ℤ) - v) + (j : ℤ) * v := by nlinarith
      have hlo : (m₂ : ℤ) * ((w : ℤ) - v) ≤ x := by nlinarith
      have hmul : (m₁ : ℤ) * ((w : ℤ) - v) + ((w : ℤ) - v) ≤ (m₂ : ℤ) * ((w : ℤ) - v) := by
        nlinarith
      linarith
    · have hm : (m₂ : ℤ) + 1 ≤ m₁ := by exact_mod_cast hgt
      have hup : x ≤ (m₂ : ℤ) * ((w : ℤ) - v) + (j : ℤ) * v := by nlinarith
      have hlo : (m₁ : ℤ) * ((w : ℤ) - v) ≤ x := by nlinarith
      have hmul : (m₂ : ℤ) * ((w : ℤ) - v) + ((w : ℤ) - v) ≤ (m₁ : ℤ) * ((w : ℤ) - v) := by
        nlinarith
      linarith

private lemma card_nsmul_nestedTwoIntervalSet_of_lt {j h u v w : ℕ} (hjh : j < h)
    (hhu : h * u < v) (hvw : (h + 1) * v < w) :
    #(j • nestedTwoIntervalSet u v w) = (j + 1) * ((j + 1) * (j * u + 1)) := by
  have hju : (j + 1) * u < v := lt_of_le_of_lt (Nat.mul_le_mul_right u hjh) hhu
  have hjv : (j + 1) * v < w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right v (by omega)) hvw
  exact card_nsmul_nestedTwoIntervalSet_of_disjoint hju hjv

/-- For every order `j < h`, the cardinality `#(j • nestedTwoIntervalSet u (v i) w)` is
independent of `i`. -/
theorem card_nsmul_nestedTwoIntervalSet_eq_of_lt {n j h u w : ℕ} (hjh : j < h)
    {v : Fin n → ℕ} (hhu : ∀ i, h * u < v i) (hvw : ∀ i, (h + 1) * v i < w) (i k : Fin n) :
    #(j • nestedTwoIntervalSet u (v i) w) = #(j • nestedTwoIntervalSet u (v k) w) := by
  rw [card_nsmul_nestedTwoIntervalSet_of_lt hjh (hhu i) (hvw i),
    card_nsmul_nestedTwoIntervalSet_of_lt hjh (hhu k) (hvw k)]

/-- For every order `j > h`, `j • nestedTwoIntervalSet u v w` equals the entire interval
`[0, j * w] ⊆ ℤ`. -/
theorem nsmul_nestedTwoIntervalSet_eq_Icc_of_gt {j h u v w : ℕ} (hh : 1 ≤ h) (hhj : h < j)
    (hhu : h * u < v) (hvu : v ≤ (h + 1) * u) (hwv : w ≤ (h + 2) * v)
    (hvw : (h + 1) * v < w) :
    j • nestedTwoIntervalSet u v w = Finset.Icc 0 ((j : ℤ) * w) := by
  rw [nsmul_nestedTwoIntervalSet_eq_biUnion]
  have hd_l : (0 : ℤ) ≤ (v : ℤ) - u := by
    have : u ≤ v := le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left u hh) hhu)
    omega
  have hstep_l : (v : ℤ) - u ≤ (j : ℤ) * u + 1 := by
    have hvu' : (v : ℤ) ≤ ((h : ℤ) + 1) * u := by exact_mod_cast hvu
    have hjh' : (h : ℤ) * u ≤ (j : ℤ) * u := by
      exact_mod_cast Nat.mul_le_mul_right u (le_of_lt hhj)
    linarith
  have hinner : ∀ m ∈ Finset.range (j + 1),
      (Finset.range (j + 1)).biUnion (fun l ↦
        Finset.Icc ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u))
          ((m : ℤ) * ((w : ℤ) - v) + (l : ℤ) * ((v : ℤ) - u) + (j : ℤ) * u)) =
      Finset.Icc (0 + (m : ℤ) * ((w : ℤ) - v))
        (0 + (m : ℤ) * ((w : ℤ) - v) + (j : ℤ) * v) := by
    intro m _
    rw [biUnion_Icc_step ((m : ℤ) * ((w : ℤ) - v)) ((v : ℤ) - u) ((j : ℤ) * u) hd_l hstep_l]
    congr 1 <;> ring
  rw [Finset.biUnion_congr rfl hinner]
  have hd_m : (0 : ℤ) ≤ (w : ℤ) - v := by
    have : v ≤ w := le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left v (by omega)) hvw)
    omega
  have hstep_m : (w : ℤ) - v ≤ (j : ℤ) * v + 1 := by
    have hwv' : (w : ℤ) ≤ ((h : ℤ) + 2) * v := by exact_mod_cast hwv
    have hjh' : ((h : ℤ) + 1) * v ≤ (j : ℤ) * v := by
      exact_mod_cast Nat.mul_le_mul_right v hhj
    linarith
  rw [biUnion_Icc_step 0 ((w : ℤ) - v) ((j : ℤ) * v) hd_m hstep_m]
  congr 1
  ring

end BuildingBlock

/-! ### Explicit common-`w` parameters for `thm:extension` -/

section Parameters

/-- Common upper endpoint `w` for all layers `h : Fin H` in the extension construction. -/
def extW (n H : ℕ) : ℕ :=
  (H + 2) * (H + 2) * (H + n + 2)

/-- Base middle parameter `v_{h,0}` at layer `h : Fin H`. -/
def extV0 (n : ℕ) {H : ℕ} (h : Fin H) : ℕ :=
  (extW n H + (h : ℕ) + 2) / ((h : ℕ) + 3)

/-- Inner interval parameter `u_h` at layer `h : Fin H`. -/
def extU (n : ℕ) {H : ℕ} (h : Fin H) : ℕ :=
  (extV0 n h - 1) / ((h : ℕ) + 1)

/-- Strictly increasing middle parameters `v_{h,i}` for `i : Fin n` at layer `h : Fin H`. -/
def extV (n : ℕ) {H : ℕ} (h : Fin H) (i : Fin n) : ℕ :=
  extV0 n h + (i : ℕ)

/-- Strict monotonicity of `extV n h`. -/
theorem extV_strictMono (n H : ℕ) (h : Fin H) : StrictMono (extV n h) := by
  intro i k hik
  unfold extV
  exact Nat.add_lt_add_left hik (extV0 n h)

/-- `n < extW n H` for all `n, H`. -/
theorem n_lt_extW (n H : ℕ) : n < extW n H := by
  have h1 : 4 ≤ (H + 2) * (H + 2) := by nlinarith
  have h2 : n + 2 ≤ H + n + 2 := by omega
  have h3 : 4 * (n + 2) ≤ extW n H := by
    unfold extW
    nlinarith
  omega

private lemma extW_le_mul_extV0 (n H : ℕ) (h : Fin H) :
    extW n H ≤ ((h : ℕ) + 3) * extV0 n h := by
  have hdiv := Nat.lt_div_mul_add (a := extW n H + (h : ℕ) + 2) (b := (h : ℕ) + 3) (by omega)
  rw [mul_comm] at hdiv
  change extW n H + (h : ℕ) + 2 < ((h : ℕ) + 3) * extV0 n h + ((h : ℕ) + 3) at hdiv
  omega

private lemma mul_extV0_le_extW_add (n H : ℕ) (h : Fin H) :
    ((h : ℕ) + 3) * extV0 n h ≤ extW n H + (h : ℕ) + 2 := by
  unfold extV0
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

private lemma one_le_extV0 (n H : ℕ) (h : Fin H) : 1 ≤ extV0 n h := by
  have h1 := extW_le_mul_extV0 n H h
  have h2 : 0 < extW n H := lt_of_le_of_lt (Nat.zero_le n) (n_lt_extW n H)
  nlinarith

/-- Lower inner bound `((h : ℕ) + 1) * extU n h < extV n h i`. -/
theorem extU_mul_lt_extV (n H : ℕ) (h : Fin H) (i : Fin n) :
    ((h : ℕ) + 1) * extU n h < extV n h i := by
  have hmul : ((h : ℕ) + 1) * extU n h ≤ extV0 n h - 1 := by
    unfold extU
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hv0 : 1 ≤ extV0 n h := one_le_extV0 n H h
  unfold extV
  omega

/-- Upper inner bound `extV n h i ≤ ((h : ℕ) + 2) * extU n h`. -/
theorem extV_le_succ_mul_extU (n H : ℕ) (h : Fin H) (i : Fin n) :
    extV n h i ≤ ((h : ℕ) + 2) * extU n h := by
  have hh : (h : ℕ) + 1 ≤ H := h.isLt
  have hW_lb : ((h : ℕ) + 3) * (((h : ℕ) + 1) * ((h : ℕ) + 2) + ((h : ℕ) + 1) * n) ≤
      extW n H := by
    have h1 : (h : ℕ) + 3 ≤ H + 2 := by omega
    have h2 : ((h : ℕ) + 1) * ((h : ℕ) + 2) + ((h : ℕ) + 1) * n ≤ (H + 2) * (H + n + 2) := by
      have : ((h : ℕ) + 1) * ((h : ℕ) + 2 + n) ≤ H * (H + n + 2) :=
        Nat.mul_le_mul hh (by omega)
      have hH : H * (H + n + 2) ≤ (H + 2) * (H + n + 2) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    calc
      ((h : ℕ) + 3) * (((h : ℕ) + 1) * ((h : ℕ) + 2) + ((h : ℕ) + 1) * n)
          ≤ (H + 2) * ((H + 2) * (H + n + 2)) := Nat.mul_le_mul h1 h2
      _ = extW n H := by unfold extW; ring
  have hv0_lb : ((h : ℕ) + 1) * ((h : ℕ) + 2) + ((h : ℕ) + 1) * n ≤ extV0 n h := by
    have h1 := extW_le_mul_extV0 n H h
    nlinarith
  have hdiv : extV0 n h - 1 < ((h : ℕ) + 1) * extU n h + ((h : ℕ) + 1) := by
    unfold extU
    have hlt := Nat.lt_div_mul_add (a := extV0 n h - 1) (b := (h : ℕ) + 1) (by omega)
    rw [mul_comm] at hlt
    exact hlt
  have hv0_sub : extV0 n h - 1 + 1 = extV0 n h := Nat.sub_add_cancel (one_le_extV0 n H h)
  have hv0_ub : extV0 n h ≤ ((h : ℕ) + 1) * extU n h + ((h : ℕ) + 1) := by omega
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  have hmain : ((h : ℕ) + 1) * extV n h i ≤
      ((h : ℕ) + 1) * (((h : ℕ) + 2) * extU n h) := by
    unfold extV
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmain (by omega)

/-- Lower outer bound `extW n H ≤ ((h : ℕ) + 3) * extV n h i`. -/
theorem extW_le_mul_extV (n H : ℕ) (h : Fin H) (i : Fin n) :
    extW n H ≤ ((h : ℕ) + 3) * extV n h i := by
  have h1 := extW_le_mul_extV0 n H h
  unfold extV
  nlinarith

/-- Strict upper outer bound `((h : ℕ) + 2) * extV n h i < extW n H`. -/
theorem mul_extV_lt_extW (n H : ℕ) (h : Fin H) (i : Fin n) :
    ((h : ℕ) + 2) * extV n h i < extW n H := by
  have hh : (h : ℕ) + 1 ≤ H := h.isLt
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  have hW_lb : ((h : ℕ) + 3) * ((h : ℕ) + 2) * (n + 1) ≤ extW n H := by
    unfold extW
    have h1 : (h : ℕ) + 3 ≤ H + 2 := by omega
    have h2 : (h : ℕ) + 2 ≤ H + 2 := by omega
    have h3 : n + 1 ≤ H + n + 2 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hmul : ((h : ℕ) + 3) * extV0 n h ≤ extW n H + (h : ℕ) + 2 :=
    mul_extV0_le_extW_add n H h
  have hmain : ((h : ℕ) + 3) * (((h : ℕ) + 2) * extV n h i) < ((h : ℕ) + 3) * extW n H := by
    unfold extV
    have hstep1 : ((h : ℕ) + 3) * (((h : ℕ) + 2) * (extV0 n h + (i : ℕ))) =
        ((h : ℕ) + 2) * (((h : ℕ) + 3) * extV0 n h) +
          ((h : ℕ) + 3) * ((h : ℕ) + 2) * (i : ℕ) := by
      ring
    have hstep2 : ((h : ℕ) + 2) * (((h : ℕ) + 3) * extV0 n h) ≤
        ((h : ℕ) + 2) * (extW n H + (h : ℕ) + 2) :=
      Nat.mul_le_mul_left _ hmul
    have hstep3 : ((h : ℕ) + 2) * ((h : ℕ) + 2) + ((h : ℕ) + 3) * ((h : ℕ) + 2) * (i : ℕ) <
        ((h : ℕ) + 3) * ((h : ℕ) + 2) * (n + 1) := by
      nlinarith
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hmain

end Parameters

/-! ### Section 3.2: Base-`B` image of large cubes and `thm:extension` -/

section Extension

private lemma geom_sum_mul_sub_one (x : ℤ) (H : ℕ) :
    (∑ r : Fin H, x ^ (r : ℕ)) * (x - 1) = x ^ H - 1 := by
  induction H with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

private lemma piFinset_Icc_add {H : ℕ} (M N : ℤ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 (M + N)) =
      Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 M) +
        Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 N) := by
  ext x
  simp only [Fintype.mem_piFinset, mem_add, mem_Icc]
  constructor
  · intro hx
    have hcoord : ∀ i : Fin H, ∃ a ∈ Finset.Icc 0 M, ∃ b ∈ Finset.Icc 0 N, a + b = x i := by
      intro i
      have hmem : x i ∈ Finset.Icc 0 M + Finset.Icc 0 N := by
        rw [Icc_add_Icc_int hM hN, zero_add]
        exact Finset.mem_Icc.mpr (hx i)
      exact Finset.mem_add.mp hmem
    choose a ha b hb hab using hcoord
    exact ⟨a, fun i ↦ Finset.mem_Icc.mp (ha i), b, fun i ↦ Finset.mem_Icc.mp (hb i), funext hab⟩
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    have hai := ha i
    have hbi := hb i
    simp only [Pi.add_apply]
    omega

private lemma Icc_add_nsmul_step {M : ℤ} {S : Finset ℤ}
    (h0 : (0 : ℤ) ∈ S) (hM_mem : M ∈ S) (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ M)
    {K : ℤ} (hK : M ≤ K + 1) (m : ℕ) :
    Finset.Icc 0 K + m • S = Finset.Icc 0 (K + (m : ℤ) * M) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, ih]
    ext z
    simp only [mem_add, mem_Icc, Nat.cast_succ]
    constructor
    · rintro ⟨x, ⟨hx0, hxK⟩, s, hs, rfl⟩
      have hs' := hS s hs
      constructor <;> nlinarith
    · rintro ⟨hz0, hzhi⟩
      by_cases hz : z ≤ K + (k : ℤ) * M
      · exact ⟨z, ⟨hz0, hz⟩, 0, h0, add_zero z⟩
      · refine ⟨z - M, ⟨?_, ?_⟩, M, hM_mem, by ring⟩
        · have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
          nlinarith
        · linarith

/-- For `1 ≤ H ≤ h`, the base-`(w * H + 1)` Freiman map sends the full cube `[0, h * w]^H`
surjectively onto the interval `[0, h * w * ∑ r : Fin H, (w * H + 1) ^ r]`. -/
theorem image_baseBHom_piFinset_Icc {H w h : ℕ} (hH : 1 ≤ H) (hh : H ≤ h) :
    (Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((h : ℤ) * w))).image
        (baseBHom (w * H + 1) H) =
      Finset.Icc 0 ((h : ℤ) * w * ∑ r : Fin H, ((w * H + 1 : ℕ) : ℤ) ^ (r : ℕ)) := by
  set B : ℕ := w * H + 1
  set M : ℤ := (w : ℤ) * ∑ r : Fin H, (B : ℤ) ^ (r : ℕ)
  set m : ℕ := h - H
  have hm : H + m = h := Nat.add_sub_of_le hh
  have hB1 : 1 ≤ B := by omega
  have hsplit : Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((h : ℤ) * w)) =
      Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((H : ℤ) * w)) +
        m • Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 (w : ℤ)) := by
    rw [nsmul_piFinset]
    have hcoord : (fun _ : Fin H ↦ m • Finset.Icc 0 (w : ℤ)) =
        fun _ : Fin H ↦ Finset.Icc 0 ((m : ℤ) * w) := by
      ext1 _
      rw [nsmul_Icc_int (Nat.cast_nonneg w) m, mul_zero]
    rw [hcoord, ← piFinset_Icc_add ((H : ℤ) * w) ((m : ℤ) * w) (by positivity) (by positivity)]
    congr 1
    ext1 _
    rw [show (h : ℤ) * w = (H : ℤ) * w + (m : ℤ) * w by
      have : (h : ℤ) = (H : ℤ) + m := by exact_mod_cast hm.symm
      rw [this]; ring]
  rw [hsplit, Finset.image_add (baseBHom B H), ← nsmul_image_addMonoidHom (baseBHom B H)]
  have himg_H :
      (Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((H : ℤ) * w))).image (baseBHom B H) =
        Finset.Icc 0 ((B : ℤ) ^ H - 1) := by
    ext z
    rw [Finset.mem_image, Finset.mem_Icc]
    have hbij := baseBHom_bijOn_Icc (t := H) hB1
    have hset : ∀ x : Fin H → ℤ,
        (x ∈ Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((H : ℤ) * w))) ↔
          x ∈ {y : Fin H → ℤ | ∀ i, 0 ≤ y i ∧ y i < B} := by
      intro x
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      have hBw : (B : ℤ) = (H : ℤ) * w + 1 := by
        dsimp [B]
        ring
      omega
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hbij.mapsTo ((hset x).mp hx)
    · intro hz
      obtain ⟨x, hx, hxz⟩ := hbij.surjOn hz
      exact ⟨x, (hset x).mpr hx, hxz⟩
  rw [himg_H]
  set S : Finset ℤ :=
    (Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 (w : ℤ))).image (baseBHom B H)
  have h0S : (0 : ℤ) ∈ S := by
    refine Finset.mem_image.mpr ⟨0, ?_, map_zero (baseBHom B H)⟩
    simp [Nat.cast_nonneg]
  have hMS : M ∈ S := by
    refine Finset.mem_image.mpr ⟨fun _ ↦ (w : ℤ), ?_, ?_⟩
    · simp [Nat.cast_nonneg]
    · rw [baseBHom_apply]
      dsimp [M]
      rw [← Finset.sum_mul, mul_comm]
  have hS_bounds : ∀ s ∈ S, 0 ≤ s ∧ s ≤ M := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hx
    rw [baseBHom_apply]
    constructor
    · exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg (Nat.cast_nonneg B) _) (hx i).1
    · calc
        ∑ i : Fin H, (B : ℤ) ^ (i : ℕ) * x i
            ≤ ∑ i : Fin H, (B : ℤ) ^ (i : ℕ) * (w : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hx i).2 (pow_nonneg (Nat.cast_nonneg B) _)
        _ = M := by
          dsimp [M]
          rw [← Finset.sum_mul, mul_comm]
  have hgeom : (B : ℤ) ^ H - 1 = (H : ℤ) * M := by
    have hsum := geom_sum_mul_sub_one (B : ℤ) H
    have hBsub : (B : ℤ) - 1 = (w : ℤ) * H := by
      dsimp [B]
      ring
    rw [← hsum, hBsub]
    dsimp [M]
    ring
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (Nat.cast_nonneg w)
      (Finset.sum_nonneg fun r _ ↦ pow_nonneg (Nat.cast_nonneg B) _)
  have hMK : M ≤ ((B : ℤ) ^ H - 1) + 1 := by
    rw [hgeom]
    have hH1 : (1 : ℤ) ≤ H := by exact_mod_cast hH
    nlinarith
  rw [Icc_add_nsmul_step h0S hMS hS_bounds hMK m, hgeom]
  congr 1
  have : (h : ℤ) = (H : ℤ) + m := by exact_mod_cast hm.symm
  rw [this]
  ring

private def rankTuple {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ :=
  #{j : Fin n | f j < f i}

private lemma rankTuple_lt {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : rankTuple f i < n := by
  unfold rankTuple
  have hn : 0 < n := Fin.pos i
  have hsub : Finset.univ.filter (fun j : Fin n ↦ f j < f i) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    exact lt_irrefl _ hj.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  omega

private def rankFin {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : Fin n :=
  ⟨rankTuple f i, rankTuple_lt f i⟩

private lemma hasSameRelOrder_rankTuple {n : ℕ} (f : Fin n → ℕ) :
    HasSameRelOrder (rankTuple f) f := by
  intro i k
  unfold rankTuple
  constructor
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hssub : Finset.univ.filter (fun j : Fin n ↦ f j < f k) ⊂
        Finset.univ.filter (fun j : Fin n ↦ f j < f i) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨k, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, lt_trans hj.2 hlt⟩
      · simp [hlt]
      · simp
    have hcard := Finset.card_lt_card hssub
    omega
  · intro hle
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩

private lemma hasSameRelOrder_rankFin {n : ℕ} (f : Fin n → ℕ) :
    HasSameRelOrder (rankFin f) f := by
  intro i k
  exact hasSameRelOrder_rankTuple f i k

private lemma zero_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (h : ℕ) : (0 : G) ∈ h • S := by
  induction h with
  | zero => simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    exact ⟨0, ih, 0, h0, zero_add 0⟩

private lemma nsmul_pair_zero (c : ℤ) (m : ℕ) :
    m • ({0, c} : Finset ℤ) = (Finset.range (m + 1)).image (fun r : ℕ ↦ (r : ℤ) * c) := by
  have hpair : ({0, c} : Finset ℤ) = {0} ∪ {c} := by ext; simp
  rw [hpair, nsmul_union_eq_biUnion]
  ext x
  simp only [mem_biUnion, mem_range, mem_image, mem_add, nsmul_singleton, mem_singleton]
  constructor
  · rintro ⟨r, hr, _, rfl, _, rfl, rfl⟩
    exact ⟨r, hr, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, 0, by simp, (r : ℤ) * c, by simp, by ring⟩

private lemma mem_image_baseBHom_bounds {H B M : ℕ} {S : Finset (Fin H → ℤ)}
    (hS : ∀ x ∈ S, ∀ i, 0 ≤ x i ∧ x i ≤ M) (hMB : M < B)
    {z : ℤ} (hz : z ∈ S.image (baseBHom B H)) :
    0 ≤ z ∧ z < (B : ℤ) ^ H := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hx' := hS x hx
  have hB1 : 1 ≤ B := by omega
  have hbij := baseBHom_bijOn_Icc (t := H) hB1
  have hmem : x ∈ {y : Fin H → ℤ | ∀ i, 0 ≤ y i ∧ y i < B} := fun i ↦
    ⟨(hx' i).1, lt_of_le_of_lt (hx' i).2 (by exact_mod_cast hMB)⟩
  have hIcc := hbij.mapsTo hmem
  rw [Set.mem_Icc] at hIcc
  exact ⟨hIcc.1, by omega⟩

/-- **Integer extension theorem**: for any `n, H : ℕ`, any finite family of tuples
`τ : Fin H → Fin n → ℕ`, and any limiting tuple `τInf : Fin n → ℕ`, there exist nonempty finite
subsets `A : Fin n → Finset ℤ` whose `h`-fold iterated sumsets have the same relative order as `τ`
at each `1 ≤ h ≤ H` and the same relative order as `τInf` for all `h > H`. -/
theorem thm_extension (n H : ℕ) (τ : Fin H → Fin n → ℕ) (τInf : Fin n → ℕ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h : Fin H, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (τ h)) ∧
      (∀ h : ℕ, H < h → HasSameRelOrder (fun i ↦ #(h • A i)) τInf) := by
  by_cases hH0 : H = 0
  · subst hH0
    refine ⟨fun k ↦ Finset.Icc 0 ((rankTuple τInf k : ℕ) : ℤ), fun k ↦ ?_, fun h ↦ Fin.elim0 h,
      fun h hh ↦ ?_⟩
    · exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
    · have hcard : ∀ k : Fin n,
          (#(h • Finset.Icc 0 ((rankTuple τInf k : ℕ) : ℤ)) : ℤ) =
            (h : ℤ) * (rankTuple τInf k : ℤ) + 1 := by
        intro k
        have hle : (0 : ℤ) ≤ (rankTuple τInf k : ℤ) := Nat.cast_nonneg _
        simpa using card_nsmul_Icc_int hle h
      have hrel1 : HasSameRelOrder
          (fun k ↦ (#(h • Finset.Icc 0 ((rankTuple τInf k : ℕ) : ℤ)) : ℤ))
          (fun k ↦ (rankTuple τInf k : ℤ)) := by
        intro i k
        dsimp only
        rw [hcard i, hcard k]
        have hhpos : (0 : ℤ) < h := by exact_mod_cast hh
        constructor
        · intro hle
          nlinarith
        · intro hle
          nlinarith
      have hrel2 : HasSameRelOrder (fun k ↦ #(h • Finset.Icc 0 ((rankTuple τInf k : ℕ) : ℤ)))
          (rankTuple τInf) := fun i k ↦ by
        have := hrel1 i k
        dsimp only at this ⊢
        exact_mod_cast this
      exact hrel2.trans (hasSameRelOrder_rankTuple τInf)
  have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
  let w : ℕ := extW n H
  let Bbase : ℕ := w * H + 1
  let φ : (Fin H → ℤ) →+ ℤ := baseBHom Bbase H
  let B : Fin H → Fin n → Finset ℤ :=
    fun h i ↦ nestedTwoIntervalSet (extU n h) (extV n h i) w
  let τ' : Fin H → Fin n → Fin n := fun h ↦ rankFin (τ h)
  let τInf' : Fin n → ℕ := fun k ↦ 1 + rankTuple τInf k
  let tildeA : Fin n → Finset (Fin H → ℤ) :=
    fun k ↦ Fintype.piFinset (fun h : Fin H ↦ B h (τ' h k))
  let shift : Fin n → ℤ := fun k ↦ (Bbase : ℤ) ^ H + (τInf' k : ℤ)
  let A : Fin n → Finset ℤ := fun k ↦ (tildeA k).image φ + {0, shift k}
  have hB_bounds : ∀ (h : Fin H) (i : Fin n),
      ((h : ℕ) + 1) * extU n h < extV n h i ∧
      extV n h i ≤ ((h : ℕ) + 2) * extU n h ∧
      w ≤ ((h : ℕ) + 3) * extV n h i ∧
      ((h : ℕ) + 2) * extV n h i < w := fun h i ↦
    ⟨extU_mul_lt_extV n H h i, extV_le_succ_mul_extU n H h i,
      extW_le_mul_extV n H h i, mul_extV_lt_extW n H h i⟩
  have hB_sub : ∀ (h : Fin H) (i : Fin n), B h i ⊆ Finset.Icc 0 (w : ℤ) := by
    intro h i
    have hb := hB_bounds h i
    have huv : extU n h ≤ extV n h i :=
      le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hb.1)
    have hvw : extV n h i ≤ w :=
      le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hb.2.2.2)
    exact nestedTwoIntervalSet_subset_Icc huv hvw
  have htildeA_sub : ∀ (k : Fin n) (x : Fin H → ℤ),
      x ∈ tildeA k → ∀ h : Fin H, 0 ≤ x h ∧ x h ≤ w := by
    intro k x hx h
    rw [Fintype.mem_piFinset] at hx
    exact Finset.mem_Icc.mp (hB_sub h (τ' h k) (hx h))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro k
    have h0_tilde : (0 : Fin H → ℤ) ∈ tildeA k := by
      rw [Fintype.mem_piFinset]
      intro h
      exact zero_mem_nestedTwoIntervalSet _ _ _
    have h0_img : (0 : ℤ) ∈ (tildeA k).image φ :=
      Finset.mem_image.mpr ⟨0, h0_tilde, map_zero φ⟩
    exact ⟨0, Finset.mem_add.mpr ⟨0, h0_img, 0, by simp, zero_add 0⟩⟩
  · intro h₀
    let m : ℕ := (h₀ : ℕ) + 1
    have hm_le : m ≤ H := h₀.isLt
    have hm_pos : 1 ≤ m := by omega
    have htilde_nsmul_sub : ∀ (k : Fin n) (y : Fin H → ℤ),
        y ∈ m • tildeA k → ∀ h : Fin H, 0 ≤ y h ∧ y h ≤ m * w := by
      have hnsmul_Icc : ∀ {S : Finset ℤ}, S ⊆ Finset.Icc 0 (w : ℤ) →
          ∀ (r : ℕ) {z : ℤ}, z ∈ r • S → 0 ≤ z ∧ z ≤ (r : ℤ) * w := by
        intro S hS r
        induction r with
        | zero =>
          intro z hz
          rw [zero_nsmul, Finset.mem_zero] at hz
          subst hz
          simp
        | succ t ih =>
          intro z hz
          rw [succ_nsmul, Finset.mem_add] at hz
          obtain ⟨a, ha, b, hb, rfl⟩ := hz
          have ha' := ih ha
          have hb' := Finset.mem_Icc.mp (hS hb)
          push_cast
          constructor <;> linarith
      intro k y hy h
      rw [nsmul_piFinset, Fintype.mem_piFinset] at hy
      exact hnsmul_Icc (hB_sub h (τ' h k)) m (hy h)
    have hcard_split : ∀ k : Fin n, #(m • A k) = (m + 1) * #(m • tildeA k) := by
      intro k
      have hmA : m • A k = (m • tildeA k).image φ + m • ({0, shift k} : Finset ℤ) := by
        dsimp [A]
        rw [nsmul_add, nsmul_image_addMonoidHom]
      rw [hmA, nsmul_pair_zero]
      have hbi : (m • tildeA k).image φ +
          (Finset.range (m + 1)).image (fun r : ℕ ↦ (r : ℤ) * shift k) =
          (Finset.range (m + 1)).biUnion fun r ↦
            ((m • tildeA k).image φ).image (fun z ↦ z + (r : ℤ) * shift k) := by
        ext x
        simp only [mem_add, mem_biUnion, mem_range, mem_image]
        constructor
        · rintro ⟨z, hz, _, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨r, hr, z, hz, rfl⟩
        · rintro ⟨r, hr, z, hz, rfl⟩
          exact ⟨z, hz, (r : ℤ) * shift k, ⟨r, hr, rfl⟩, rfl⟩
      rw [hbi, Finset.card_biUnion]
      · have hterm : ∀ r ∈ Finset.range (m + 1),
            #(((m • tildeA k).image φ).image (fun z ↦ z + (r : ℤ) * shift k)) =
              #((m • tildeA k).image φ) := by
          intro r _
          exact Finset.card_image_of_injective _ (fun a b hab ↦ by linarith)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hmB : m * w < Bbase := by
          dsimp [Bbase]
          have : m * w ≤ H * w := Nat.mul_le_mul_right w hm_le
          nlinarith
        have himg_card : #((m • tildeA k).image φ) = #(m • tildeA k) := by
          rw [← nsmul_image_addMonoidHom]
          exact card_nsmul_image_baseBHom (htildeA_sub k) hmB
        rw [himg_card]
      · intro r₁ _ r₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_image] at hx₁ hx₂
        obtain ⟨z₁, hz₁, rfl⟩ := hx₁
        obtain ⟨z₂, hz₂, hzx⟩ := hx₂
        have hmB : m * w < Bbase := by
          dsimp [Bbase]
          have : m * w ≤ H * w := Nat.mul_le_mul_right w hm_le
          nlinarith
        have hz₁_bnd := mem_image_baseBHom_bounds (htilde_nsmul_sub k) hmB hz₁
        have hz₂_bnd := mem_image_baseBHom_bounds (htilde_nsmul_sub k) hmB hz₂
        have hshift_gt : (Bbase : ℤ) ^ H < shift k := by
          dsimp [shift, τInf']
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hr : (r₁ : ℤ) + 1 ≤ r₂ := by exact_mod_cast hlt
          have h1 : (r₁ : ℤ) * shift k + (Bbase : ℤ) ^ H < (r₂ : ℤ) * shift k := by
            have : 0 ≤ (r₂ : ℤ) - r₁ - 1 := by linarith
            have : ((r₂ : ℤ) - r₁ - 1) * shift k ≥ 0 := mul_nonneg this (by omega)
            nlinarith
          omega
        · have hr : (r₂ : ℤ) + 1 ≤ r₁ := by exact_mod_cast hgt
          have h1 : (r₂ : ℤ) * shift k + (Bbase : ℤ) ^ H < (r₁ : ℤ) * shift k := by
            have : 0 ≤ (r₁ : ℤ) - r₂ - 1 := by linarith
            have : ((r₁ : ℤ) - r₂ - 1) * shift k ≥ 0 := mul_nonneg this (by omega)
            nlinarith
          omega
    by_cases hn0 : n = 0
    · subst hn0
      intro i
      exact Fin.elim0 i
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let i0 : Fin n := ⟨0, hn_pos⟩
    let C : ℕ := (m + 1) * ∏ h ∈ Finset.univ.erase h₀, #(m • B h i0)
    have hC_pos : 0 < C := by
      dsimp [C]
      refine Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ?_)
      rw [Finset.prod_ne_zero_iff]
      intro h _
      exact (Finset.card_pos.mpr ⟨0, zero_mem_nsmul (zero_mem_nestedTwoIntervalSet _ _ _) m⟩).ne'
    have hcard_eq : ∀ k : Fin n, #(m • A k) = C * #(m • B h₀ (τ' h₀ k)) := by
      intro k
      rw [hcard_split k]
      dsimp [tildeA]
      rw [card_nsmul_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₀)]
      have hprod : ∏ h ∈ Finset.univ.erase h₀, #(m • B h (τ' h k)) =
          ∏ h ∈ Finset.univ.erase h₀, #(m • B h i0) := by
        refine Finset.prod_congr rfl fun h hh ↦ ?_
        have hne : h ≠ h₀ := (Finset.mem_erase.mp hh).1
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hm_gt : (h : ℕ) + 1 < m := by dsimp [m]; omega
          have hb := hB_bounds h
          have heq1 := nsmul_nestedTwoIntervalSet_eq_Icc_of_gt (by omega) hm_gt
            (hb (τ' h k)).1 (hb (τ' h k)).2.1 (hb (τ' h k)).2.2.1 (hb (τ' h k)).2.2.2
          have heq2 := nsmul_nestedTwoIntervalSet_eq_Icc_of_gt (by omega) hm_gt
            (hb i0).1 (hb i0).2.1 (hb i0).2.2.1 (hb i0).2.2.2
          dsimp [B]
          rw [heq1, heq2]
        · have hm_lt : m < (h : ℕ) + 1 := by dsimp [m]; omega
          have hb := hB_bounds h
          exact card_nsmul_nestedTwoIntervalSet_eq_of_lt hm_lt
            (fun j ↦ (hb j).1) (fun j ↦ (hb j).2.2.2) (τ' h k) i0
      rw [hprod]
      dsimp [C]
      ring
    have hrel1 : HasSameRelOrder (fun k ↦ #(m • A k)) (fun k ↦ #(m • B h₀ (τ' h₀ k))) := by
      have htmp : (fun k ↦ #(m • A k)) = (fun k ↦ C * #(m • B h₀ (τ' h₀ k))) := funext hcard_eq
      rw [htmp]
      exact HasSameRelOrder.mul_left_of_pos hC_pos (fun k ↦ #(m • B h₀ (τ' h₀ k)))
    have hmonoB : StrictMono (fun i ↦ #(m • B h₀ i)) :=
      card_nsmul_nestedTwoIntervalSet_strictMono hm_pos (extV_strictMono n H h₀)
        (fun i ↦ (hB_bounds h₀ i).1) (fun i ↦ (hB_bounds h₀ i).2.1)
        (fun i ↦ (hB_bounds h₀ i).2.2.2)
    have hrel2 : HasSameRelOrder (fun k ↦ #(m • B h₀ (τ' h₀ k))) (τ' h₀) :=
      HasSameRelOrder.comp_strictMono hmonoB (τ' h₀)
    exact (hrel1.trans hrel2).trans (hasSameRelOrder_rankFin (τ h₀))
  · intro h hh
    let M : ℤ := (w : ℤ) * ∑ r : Fin H, (Bbase : ℤ) ^ (r : ℕ)
    have htilde_eq : ∀ k : Fin n,
        h • tildeA k = Fintype.piFinset (fun _ : Fin H ↦ Finset.Icc 0 ((h : ℤ) * w)) := by
      intro k
      dsimp [tildeA]
      rw [nsmul_piFinset]
      congr 1
      funext h'
      have hlt : (h' : ℕ) + 1 < h := lt_of_le_of_lt h'.isLt hh
      have hb := hB_bounds h' (τ' h' k)
      exact nsmul_nestedTwoIntervalSet_eq_Icc_of_gt (by omega) hlt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    have hA_eq : ∀ k : Fin n,
        h • A k = Finset.Icc 0 ((h : ℤ) * (shift k + M)) := by
      intro k
      have hmA : h • A k = (h • tildeA k).image φ + h • ({0, shift k} : Finset ℤ) := by
        dsimp [A]
        rw [nsmul_add, nsmul_image_addMonoidHom]
      rw [hmA, htilde_eq k, image_baseBHom_piFinset_Icc hH1 (le_of_lt hh), nsmul_pair_zero]
      rw [show (h : ℤ) * w * ∑ r : Fin H, ((w * H + 1 : ℕ) : ℤ) ^ (r : ℕ) = (h : ℤ) * M by
        dsimp [M, Bbase]; ring]
      have hbi : Finset.Icc 0 ((h : ℤ) * M) +
          (Finset.range (h + 1)).image (fun r : ℕ ↦ (r : ℤ) * shift k) =
          (Finset.range (h + 1)).biUnion fun r ↦
            Finset.Icc (0 + (r : ℤ) * shift k) (0 + (r : ℤ) * shift k + (h : ℤ) * M) := by
        ext x
        simp only [mem_add, mem_biUnion, mem_range, mem_image, mem_Icc]
        constructor
        · rintro ⟨z, ⟨hz0, hzM⟩, _, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨r, hr, by linarith, by linarith⟩
        · rintro ⟨r, hr, hxlo, hxhi⟩
          exact ⟨x - (r : ℤ) * shift k, ⟨by linarith, by linarith⟩,
            (r : ℤ) * shift k, ⟨r, hr, rfl⟩, by ring⟩
      rw [hbi]
      have hM_ge_w : (w : ℤ) ≤ M := by
        let r0 : Fin H := ⟨0, hH1⟩
        have hsum_ge : (1 : ℤ) ≤ ∑ r : Fin H, (Bbase : ℤ) ^ (r : ℕ) := by
          have h1 : (Bbase : ℤ) ^ (r0 : ℕ) ≤ ∑ r : Fin H, (Bbase : ℤ) ^ (r : ℕ) :=
            Finset.single_le_sum (f := fun r : Fin H ↦ (Bbase : ℤ) ^ (r : ℕ))
              (fun r _ ↦ pow_nonneg (Nat.cast_nonneg Bbase) _) (Finset.mem_univ r0)
          simpa [r0] using h1
        dsimp [M]
        nlinarith [Nat.cast_nonneg (α := ℤ) w]
      have hgeom : (Bbase : ℤ) ^ H - 1 = (H : ℤ) * M := by
        have hsum := geom_sum_mul_sub_one (Bbase : ℤ) H
        have hBsub : (Bbase : ℤ) - 1 = (w : ℤ) * H := by
          dsimp [Bbase]
          ring
        rw [← hsum, hBsub]
        dsimp [M]
        ring
      have hτ_le_w : (τInf' k : ℤ) + 1 ≤ w := by
        have hrt : rankTuple τInf k + 1 ≤ n := rankTuple_lt τInf k
        have hnw : n < w := n_lt_extW n H
        dsimp [τInf']
        omega
      have hshift_nn : 0 ≤ shift k := by
        dsimp [shift, τInf']
        positivity
      have hstep : shift k ≤ (h : ℤ) * M + 1 := by
        have hshift_eq : shift k = (H : ℤ) * M + 1 + (τInf' k : ℤ) := by
          dsimp [shift]
          linarith [hgeom]
        have hH_le : (H : ℤ) + 1 ≤ h := by exact_mod_cast hh
        have hM_nn' : 0 ≤ M := le_trans (Nat.cast_nonneg w) hM_ge_w
        nlinarith
      rw [biUnion_Icc_step 0 (shift k) ((h : ℤ) * M) hshift_nn hstep]
      congr 1
      ring
    have hcard_eq : ∀ k : Fin n,
        (#(h • A k) : ℤ) =
          (h : ℤ) * (rankTuple τInf k : ℤ) + ((h : ℤ) * ((Bbase : ℤ) ^ H + 1 + M) + 1) := by
      intro k
      rw [hA_eq k]
      have hnn : (0 : ℤ) ≤ (h : ℤ) * (shift k + M) := by
        have hw : (0 : ℤ) ≤ w := Nat.cast_nonneg w
        have hM : 0 ≤ M := by
          dsimp [M]
          exact mul_nonneg hw (Finset.sum_nonneg fun r _ ↦ pow_nonneg (Nat.cast_nonneg Bbase) _)
        dsimp [shift, τInf']
        positivity
      have hle : (0 : ℤ) ≤ (h : ℤ) * (shift k + M) + 1 := by linarith
      rw [Int.card_Icc_of_le _ _ hle]
      dsimp [shift, τInf']
      ring
    have hrel1 : HasSameRelOrder (fun k ↦ (#(h • A k) : ℤ))
        (fun k ↦ (h : ℤ) * (rankTuple τInf k : ℤ)) := by
      let C : ℤ := (h : ℤ) * ((Bbase : ℤ) ^ H + 1 + M) + 1
      have htmp : (fun k ↦ (#(h • A k) : ℤ)) = (fun k ↦ (h : ℤ) * (rankTuple τInf k : ℤ) + C) :=
        funext hcard_eq
      rw [htmp]
      exact HasSameRelOrder.add_right (fun k ↦ (h : ℤ) * (rankTuple τInf k : ℤ)) C
    have hh_pos : (0 : ℤ) < h := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le H) hh
    have hrel2 : HasSameRelOrder (fun k ↦ (h : ℤ) * (rankTuple τInf k : ℤ))
        (fun k ↦ (rankTuple τInf k : ℤ)) :=
      HasSameRelOrder.mul_left_of_pos hh_pos (fun k ↦ (rankTuple τInf k : ℤ))
    have hrel3 : HasSameRelOrder (fun k ↦ #(h • A k)) (rankTuple τInf) := fun i k ↦ by
      have := (hrel1.trans hrel2) i k
      dsimp only at this ⊢
      exact_mod_cast this
    exact hrel3.trans (hasSameRelOrder_rankTuple τInf)

end Extension

/-! ### Source discrepancy counterexamples -/

section Errata

/-- Counterexample to the shifted lower/upper parameter bounds on `v_i` for
`nestedTwoIntervalSet`: with `h = 2, u = 10, v₁ = 33, v₂ = 34, w = 130`, all inequalities
`(h + 1) * u ≤ v₁`, `w ≤ (h + 2) * v₁`, `v₁ < v₂`, `v₂ ≤ (h + 2) * u`, and `(h + 1) * v₂ ≤ w`
hold, yet `#(2 • nestedTwoIntervalSet 10 33 130) = #(2 • nestedTwoIntervalSet 10 34 130)`. -/
theorem erratum_Z_bounds_counterexample :
    let h := 2
    let u := 10
    let v₁ := 33
    let v₂ := 34
    let w := 130
    (h + 1) * u ≤ v₁ ∧ w ≤ (h + 2) * v₁ ∧ v₁ < v₂ ∧ v₂ ≤ (h + 2) * u ∧ (h + 1) * v₂ ≤ w ∧
      #(h • nestedTwoIntervalSet u v₁ w) = #(h • nestedTwoIntervalSet u v₂ w) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [card_nsmul_nestedTwoIntervalSet_of_disjoint (j := 2) (u := 10) (v := 33) (w := 130)
      (by omega) (by omega),
    card_nsmul_nestedTwoIntervalSet_of_disjoint (j := 2) (u := 10) (v := 34) (w := 130)
      (by omega) (by omega)]

/-- Counterexample showing that the right endpoint inequality `(h + 1) * v_n < w` must be strict:
at `h = 2, u = 10, v₁ = 33, v₂ = 34, w = 102`, the weak bounds `(h + 1) * u ≤ v₁`,
`w ≤ (h + 2) * v₁`, `v₁ < v₂`, `v₂ ≤ (h + 2) * u`, and `(h + 1) * v₂ ≤ w` hold, yet
`#(2 • nestedTwoIntervalSet 10 34 102) < #(2 • nestedTwoIntervalSet 10 33 102)`. -/
theorem erratum_Z_endpoint_counterexample :
    let h := 2
    let u := 10
    let v₁ := 33
    let v₂ := 34
    let w := 102
    (h + 1) * u ≤ v₁ ∧ w ≤ (h + 2) * v₁ ∧ v₁ < v₂ ∧ v₂ ≤ (h + 2) * u ∧ (h + 1) * v₂ ≤ w ∧
      #(h • nestedTwoIntervalSet u v₂ w) < #(h • nestedTwoIntervalSet u v₁ w) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [card_nsmul_nestedTwoIntervalSet_of_disjoint (j := 2) (u := 10) (v := 33) (w := 102)
      (by omega) (by omega),
    nsmul_nestedTwoIntervalSet_eq_biUnion]
  let block : ℕ → Finset ℤ := fun m ↦
    (Finset.range 3).biUnion fun l ↦
      Finset.Icc ((m : ℤ) * 68 + (l : ℤ) * 24) ((m : ℤ) * 68 + (l : ℤ) * 24 + 20)
  have hblock_le : ∀ m : ℕ, #(block m) ≤ 63 := by
    intro m
    calc
      #(block m) ≤ ∑ l ∈ Finset.range 3,
          #(Finset.Icc ((m : ℤ) * 68 + (l : ℤ) * 24) ((m : ℤ) * 68 + (l : ℤ) * 24 + 20)) :=
        Finset.card_biUnion_le
      _ = ∑ _l ∈ Finset.range 3, 21 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hc : (#(Finset.Icc ((m : ℤ) * 68 + (l : ℤ) * 24)
            ((m : ℤ) * 68 + (l : ℤ) * 24 + 20)) : ℤ) = 21 := by
          rw [Int.card_Icc_of_le _ _ (by omega)]
          ring
        exact_mod_cast hc
      _ = 63 := by decide
  have h68_0 : (68 : ℤ) ∈ block 0 := by
    refine Finset.mem_biUnion.mpr ⟨2, by decide, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h68_1 : (68 : ℤ) ∈ block 1 := by
    refine Finset.mem_biUnion.mpr ⟨0, by decide, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hinter : 1 ≤ #(block 0 ∩ block 1) :=
    Finset.card_pos.mpr ⟨68, Finset.mem_inter.mpr ⟨h68_0, h68_1⟩⟩
  have h01 : #(block 0 ∪ block 1) ≤ 125 := by
    have hsum := Finset.card_union_add_card_inter (block 0) (block 1)
    have hb0 := hblock_le 0
    have hb1 := hblock_le 1
    omega
  have hunion : (Finset.range 3).biUnion (fun m ↦
      (Finset.range 3).biUnion fun l ↦
        Finset.Icc ((m : ℤ) * ((102 : ℕ) - (34 : ℕ)) + (l : ℤ) * ((34 : ℕ) - (10 : ℕ)))
          ((m : ℤ) * ((102 : ℕ) - (34 : ℕ)) + (l : ℤ) * ((34 : ℕ) - (10 : ℕ)) +
            (2 : ℕ) * (10 : ℕ))) = block 0 ∪ block 1 ∪ block 2 := by
    ext x
    simp only [block, mem_biUnion, mem_range, mem_union]
    constructor
    · rintro ⟨m, hm, l, hl, hx⟩
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm_cases with rfl | rfl | rfl
      · left; left; exact ⟨l, hl, by simpa using hx⟩
      · left; right; exact ⟨l, hl, by simpa using hx⟩
      · right; exact ⟨l, hl, by simpa using hx⟩
    · rintro ((⟨l, hl, hx⟩ | ⟨l, hl, hx⟩) | ⟨l, hl, hx⟩)
      · exact ⟨0, by decide, l, hl, by simpa using hx⟩
      · exact ⟨1, by decide, l, hl, by simpa using hx⟩
      · exact ⟨2, by decide, l, hl, by simpa using hx⟩
  rw [hunion]
  have hle_total : #(block 0 ∪ block 1 ∪ block 2) ≤ #(block 0 ∪ block 1) + #(block 2) :=
    Finset.card_union_le _ _
  have hb2 := hblock_le 2
  omega

/-- Counterexample showing that the extension theorem requires `ℤ` rather than an arbitrary
abelian group `G`: in `G = ZMod 2`, with `n = 2`, `H = 1`, `τ 0 = ![1, 2]`, and
`τInf = ![2, 1]`, no `A : Fin 2 → Finset (ZMod 2)` realizes both `τ 0` at order `1` and `τInf` at
order `2`. -/
theorem erratum_thm_extension_finite_group :
    let τ : Fin 1 → Fin 2 → ℕ := fun _ ↦ ![1, 2]
    let τInf : Fin 2 → ℕ := ![2, 1]
    ¬ ∃ A : Fin 2 → Finset (ZMod 2),
      (∀ h : Fin 1, HasSameRelOrder (fun i ↦ #(((h : ℕ) + 1) • A i)) (τ h)) ∧
      (∀ h : ℕ, 1 < h → HasSameRelOrder (fun i ↦ #(h • A i)) τInf) := by
  rintro τ τInf ⟨A, h1, hinf⟩
  have hlt1 : #(1 • A 0) < #(1 • A 1) := by
    have := (h1 0).lt_iff 0 1
    simpa [τ] using this.mpr (by decide)
  have hlt2 : #(2 • A 1) < #(2 • A 0) := by
    have := (hinf 2 (by omega)).lt_iff 1 0
    simpa [τInf] using this.mpr (by decide)
  rw [one_nsmul, one_nsmul] at hlt1
  have hle0 : #(A 0) ≤ 2 := by simpa using Finset.card_le_univ (A 0)
  have hle1 : #(A 1) ≤ 2 := by simpa using Finset.card_le_univ (A 1)
  have hA0_nonempty : (A 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h20 : 2 • A 0 = ∅ := by simp [h0]
    rw [h20, Finset.card_empty] at hlt2
    omega
  have hcard0 : #(A 0) = 1 := by
    have := Finset.Nonempty.card_pos hA0_nonempty
    omega
  have hcard1 : #(A 1) = 2 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard0
  have h20 : #(2 • A 0) = 1 := by
    rw [ha, two_nsmul, Finset.singleton_add_singleton, Finset.card_singleton]
  have hA1_univ : A 1 = Finset.univ :=
    Finset.eq_univ_of_card (A 1) (by simpa using hcard1)
  have h21 : #(2 • A 1) = 2 := by
    have hmem : ∀ x : ZMod 2, x ∈ 2 • A 1 := fun x ↦ by
      rw [two_nsmul, hA1_univ, Finset.mem_add]
      exact ⟨x, Finset.mem_univ _, 0, Finset.mem_univ _, by simp⟩
    have huniv : 2 • A 1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
    rw [huniv]
    decide
  omega

end Errata

end Papers.arxiv_2412_18598

end
