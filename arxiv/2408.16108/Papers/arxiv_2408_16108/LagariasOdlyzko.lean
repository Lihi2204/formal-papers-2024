module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagarias–Odlyzko Lattice and Claim 3.1 (`claim:LO`)

This module formalizes Section 3 of Joux and Węgrzycki (`arXiv:2408.16108`): the
Lagarias–Odlyzko row lattice `L` (lines 672–678), the short solution vector `ē`, a compiling
counterexample to the literal `(n + 1) × (n + 1)` statement of Claim 3.1 (`claim:LO`, lines
701–708) caused by unbounded multiples `ℓ` of the last row when `a₁ ∣ a₂`, and two sharp
repairs establishing the exact `(2 K + 1)^(n + 1) / Γ` bound.

## Main definitions

* `Papers.arxiv_2408_16108.sampleToVec`, `Papers.arxiv_2408_16108.unifProb`,
  `Papers.arxiv_2408_16108.jointUnifProb`: uniform probability on `{1, …, Γ}ⁿ` and on
  `{1, …, Γ}ⁿ × {0, 1}ⁿ`.
* `Papers.arxiv_2408_16108.loLattice`, `Papers.arxiv_2408_16108.eBar`: the literal
  `(n + 1) × (n + 1)` Lagarias–Odlyzko row lattice and embedded solution vector.
* `Papers.arxiv_2408_16108.loAugmentedLattice`, `Papers.arxiv_2408_16108.eBarAug`: the
  augmented `(n + 1) × (n + 2)` Lagarias–Odlyzko lattice tracking the multiplier `ℓ`.

## Main results

* `Papers.arxiv_2408_16108.claim_LO_literal_counterexample` and
  `Papers.arxiv_2408_16108.claim_LO_literal_counterexample_random_e`: disproof of the
  literal `(n + 1) × (n + 1)` Claim 3.1 for `n = 2`, `K ≥ 2`, and sufficiently large `Γ`.
* `Papers.arxiv_2408_16108.claim_LO_repaired` and
  `Papers.arxiv_2408_16108.claim_LO_augmented`: sharp repairs proving the exact
  `(2 K + 1)^(n + 1) / Γ` bound when `|ℓ| ≤ K` or in the augmented lattice.
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction

/-! ### Uniform sampling on `{1, …, Γ}ⁿ` -/

/-- Interpret `x : Fin n → Fin Γ` as an integer vector in `{1, …, Γ}ⁿ`. -/
def sampleToVec {n Γ : ℕ} (x : Fin n → Fin Γ) : Fin n → ℤ :=
  fun j ↦ (x j : ℕ) + 1

/-- Coordinate evaluation of `sampleToVec`. -/
@[simp]
theorem sampleToVec_apply {n Γ : ℕ} (x : Fin n → Fin Γ) (j : Fin n) :
    sampleToVec x j = (x j : ℕ) + 1 := by
  simp [sampleToVec]

/-- Exact uniform probability of an event `P` over `a₁, …, aₙ ∈ {1, …, Γ}`. -/
noncomputable def unifProb (n Γ : ℕ) (P : (Fin n → ℤ) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x)).card : ℝ) / (Γ : ℝ) ^ n

/-- Exact uniform probability of a joint event `P` over `a ∈ {1, …, Γ}ⁿ` and `e ∈ {0, 1}ⁿ`. -/
noncomputable def jointUnifProb (n Γ : ℕ) (P : (Fin n → ℤ) → (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : (Fin n → Fin Γ) × (Fin n → Bool) ↦
    P (sampleToVec p.1) p.2).card : ℝ) / ((Γ : ℝ) ^ n * 2 ^ n)

/-- Monotonicity of `unifProb` with respect to event implication. -/
theorem unifProb_mono {n Γ : ℕ} {P Q : (Fin n → ℤ) → Prop} (h : ∀ a, P a → Q a) :
    unifProb n Γ P ≤ unifProb n Γ Q := by
  classical
  unfold unifProb
  gcongr with x
  exact h (sampleToVec x)

/-- `unifProb` is bounded above by `1` for `Γ > 0`. -/
theorem unifProb_le_one {n Γ : ℕ} (hΓ : 0 < Γ) (P : (Fin n → ℤ) → Prop) :
    unifProb n Γ P ≤ 1 := by
  classical
  unfold unifProb
  have hpos : (0 : ℝ) < (Γ : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hΓ) n
  rw [div_le_one hpos]
  have hcard : (Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x)).card ≤
      Fintype.card (Fin n → Fin Γ) := Finset.card_le_univ _
  simpa [Fintype.card_pi, Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hcard)

/-- Complement identity for `unifProb` when `Γ > 0`. -/
theorem unifProb_not {n Γ : ℕ} (hΓ : 0 < Γ) (P : (Fin n → ℤ) → Prop) :
    unifProb n Γ (fun a ↦ ¬ P a) = 1 - unifProb n Γ P := by
  classical
  unfold unifProb
  have hpos : (0 : ℝ) < (Γ : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hΓ) n
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin Γ))) (fun x ↦ P (sampleToVec x))
  have huniv : (Finset.univ : Finset (Fin n → Fin Γ)).card = Γ ^ n := by
    simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
  rw [huniv] at hsum
  have hreal :
      ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x)).card : ℝ) +
        ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ ¬ P (sampleToVec x)).card : ℝ) =
        (Γ : ℝ) ^ n := by
    exact_mod_cast hsum
  field_simp [hpos.ne']
  linarith

/-- Rewrite `unifProb` with any decidability instance on the filtered event. -/
theorem unifProb_eq_card_div {n Γ : ℕ} (P : (Fin n → ℤ) → Prop)
    [DecidablePred fun x : Fin n → Fin Γ ↦ P (sampleToVec x)] :
    unifProb n Γ P =
      ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x)).card : ℝ) / (Γ : ℝ) ^ n := by
  unfold unifProb
  congr 3
  ext x
  simp

/-- Union bound for `unifProb` over a pair of events. -/
theorem unifProb_or_le {n Γ : ℕ} (P Q : (Fin n → ℤ) → Prop) :
    unifProb n Γ (fun a ↦ P a ∨ Q a) ≤ unifProb n Γ P + unifProb n Γ Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div, unifProb_eq_card_div, ← add_div]
  gcongr
  have hsub :
      (Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x) ∨ Q (sampleToVec x)) ⊆
        (Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x)) ∪
          (Finset.univ.filter fun x : Fin n → Fin Γ ↦ Q (sampleToVec x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact hx
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound for `unifProb`. -/
theorem unifProb_exists_le {ι : Type*} (s : Finset ι) {n Γ : ℕ} (P : ι → (Fin n → ℤ) → Prop) :
    unifProb n Γ (fun a ↦ ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, unifProb n Γ (P i) := by
  classical
  rw [unifProb_eq_card_div]
  simp_rw [unifProb_eq_card_div]
  rw [← Finset.sum_div]
  gcongr
  have hsub :
      (Finset.univ.filter fun x : Fin n → Fin Γ ↦ ∃ i ∈ s, P i (sampleToVec x)) ⊆
        s.biUnion fun i ↦ Finset.univ.filter fun x : Fin n → Fin Γ ↦ P i (sampleToVec x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Averaging `unifProb` over `e : Fin n → Bool` gives `jointUnifProb`. -/
theorem jointUnifProb_eq_avg {n Γ : ℕ} (P : (Fin n → ℤ) → (Fin n → Bool) → Prop) :
    jointUnifProb n Γ P = (∑ e : Fin n → Bool, unifProb n Γ (fun a ↦ P a e)) / (2 : ℝ) ^ n := by
  classical
  unfold jointUnifProb unifProb
  rw [← Finset.sum_div, div_div]
  congr 1
  have hcard :
      (Finset.univ.filter fun p : (Fin n → Fin Γ) × (Fin n → Bool) ↦
          P (sampleToVec p.1) p.2).card =
        ∑ e : Fin n → Bool,
          (Finset.univ.filter fun x : Fin n → Fin Γ ↦ P (sampleToVec x) e).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_filter]
  exact_mod_cast hcard

/-! ### The Lagarias–Odlyzko lattice (`main.tex:672-678`) -/

/-- The `(n + 1)` row generators of the Lagarias–Odlyzko lattice `L` in `ℤ^{n + 1}`
(`main.tex:672-678`). -/
def loRows {n : ℕ} (a : Fin n → ℤ) (T : ℤ) (K : ℕ) : Fin (n + 1) → Fin (n + 1) → ℤ :=
  Fin.snoc
    (fun j : Fin n ↦ Fin.snoc (Pi.single j (1 : ℤ)) (a j * (K : ℤ)))
    (Fin.snoc (0 : Fin n → ℤ) (T * (K : ℤ)))

/-- The Lagarias–Odlyzko row lattice `L ⊆ ℤ^{n + 1}` (`main.tex:672-678`). -/
def loLattice {n : ℕ} (a : Fin n → ℤ) (T : ℤ) (K : ℕ) : Submodule ℤ (Fin (n + 1) → ℤ) :=
  Submodule.span ℤ (Set.range (loRows a T K))

/-- The embedded binary solution vector `ē = (e₁, …, eₙ, 0) ∈ ℤ^{n + 1}` (`main.tex:680`). -/
def eBar {n : ℕ} (e : Fin n → Bool) : Fin (n + 1) → ℤ :=
  Fin.snoc (fun j ↦ if e j then 1 else 0) 0

/-- Membership characterization for the Lagarias–Odlyzko lattice `loLattice`. -/
theorem mem_loLattice_iff {n : ℕ} {a : Fin n → ℤ} {T : ℤ} {K : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ loLattice a T K ↔
      ∃ ℓ : ℤ, x (Fin.last n) = (∑ j : Fin n, x j.castSucc * a j - ℓ * T) * (K : ℤ) := by
  constructor
  · intro hx
    rw [loLattice, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, hc⟩
    refine ⟨-c (Fin.last n), ?_⟩
    have hcoord : ∀ j : Fin n, x j.castSucc = c j.castSucc := by
      intro j
      have hj := congr_fun hc.symm j.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, loRows,
        Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero, add_zero] at hj
      rw [hj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hlast := congr_fun hc.symm (Fin.last n)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, loRows,
      Fin.snoc_castSucc, Fin.snoc_last] at hlast
    rw [hlast]
    have hsum : ∑ j : Fin n, c j.castSucc * (a j * (K : ℤ)) =
        (∑ j : Fin n, x j.castSucc * a j) * (K : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord j]; ring
    rw [hsum]
    ring
  · rintro ⟨ℓ, hℓ⟩
    rw [loLattice, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.snoc (fun j : Fin n ↦ x j.castSucc) (-ℓ), ?_⟩
    ext col
    refine Fin.lastCases ?_ (fun j ↦ ?_) col
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, loRows,
        Fin.snoc_castSucc, Fin.snoc_last, hℓ]
      rw [sub_mul, Finset.sum_mul]
      have : ∑ i : Fin n, x i.castSucc * (a i * (K : ℤ)) =
          ∑ i : Fin n, x i.castSucc * a i * (K : ℤ) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this]
      ring
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, loRows,
        Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Whenever `T = ∑ eⱼ aⱼ`, the vector `ē` belongs to `loLattice a T K` (`main.tex:681`). -/
theorem eBar_mem_loLattice {n : ℕ} {a : Fin n → ℤ} {e : Fin n → Bool} {K : ℕ} :
    eBar e ∈ loLattice a (∑ j, if e j then a j else 0) K := by
  rw [mem_loLattice_iff]
  refine ⟨1, ?_⟩
  simp only [eBar, Fin.snoc_last, Fin.snoc_castSucc, one_mul]
  have hsum : ∑ j : Fin n, (if e j = true then (1 : ℤ) else 0) * a j =
      ∑ j : Fin n, if e j = true then a j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases e j <;> simp
  rw [hsum, sub_self, zero_mul]

/-- Norm bound `‖ē‖ ≤ √(n / 2)` when `‖e‖₁ ≤ n / 2` (`main.tex:681`). -/
theorem norm_eBar_le_sqrt_half {n : ℕ} {e : Fin n → Bool}
    (hw : 2 * (Finset.univ.filter fun j : Fin n ↦ e j = true).card ≤ n) :
    ‖intToEuclidean (eBar e)‖ ≤ Real.sqrt ((n : ℝ) / 2) := by
  have hsq : ‖intToEuclidean (eBar e)‖ ^ 2 =
      ((Finset.univ.filter fun j : Fin n ↦ e j = true).card : ℝ) := by
    rw [norm_sq_intToEuclidean, dotProduct, Fin.sum_univ_castSucc]
    simp only [eBar, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have hsum : (∑ j : Fin n, (if e j = true then (1 : ℤ) else 0) *
        (if e j = true then (1 : ℤ) else 0)) =
        ((Finset.univ.filter fun j : Fin n ↦ e j = true).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases e j <;> simp
    rw [hsum, Int.cast_natCast]
  have hle : ‖intToEuclidean (eBar e)‖ ^ 2 ≤ (n : ℝ) / 2 := by
    rw [hsq]
    have hw' : (2 : ℝ) * ((Finset.univ.filter fun j : Fin n ↦ e j = true).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hw
    linarith
  exact Real.le_sqrt_of_sq_le hle

/-! ### Counterexample to literal Claim 3.1 (`claim:LO`, `main.tex:701-708`) -/

private theorem card_divisible_pairs_ge (Γ : ℕ) :
    ((Γ : ℝ) * (∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - (Γ : ℝ)) ≤
      ((Finset.univ.filter fun x : Fin 2 → Fin Γ ↦
        ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card : ℝ) := by
  have hcard_eq :
      (Finset.univ.filter fun x : Fin 2 → Fin Γ ↦ ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card =
        ∑ d ∈ Finset.range Γ, Γ / (d + 1) := by
    have hbij :
        (Finset.univ.filter fun x : Fin 2 → Fin Γ ↦ ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card =
          (Finset.univ.filter fun p : Fin Γ × Fin Γ ↦ (p.1.val + 1) ∣ (p.2.val + 1)).card := by
      refine Finset.card_bij (fun x _ ↦ (x 0, x 1)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        funext i
        fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨![p.1, p.2], ?_, by simp⟩
        simpa using hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
      (fun d ↦ ∑ y : Fin Γ, if (d + 1) ∣ (y.val + 1) then 1 else 0)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hcount :
        (∑ y : Fin Γ, if (d + 1) ∣ (y.val + 1) then 1 else 0) =
          (Finset.Ico 1 (Γ / (d + 1) + 1)).card := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun y _ ↦ (y.val + 1) / (d + 1)) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_Ico]
        have hpos : 0 < (y.val + 1) / (d + 1) :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hy) (Nat.succ_pos d)
        have hle : (y.val + 1) / (d + 1) ≤ Γ / (d + 1) := Nat.div_le_div_right y.isLt
        omega
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        have h1 := Nat.div_mul_cancel hy₁
        have h2 := Nat.div_mul_cancel hy₂
        have h12 : y₁.val + 1 = y₂.val + 1 := by rw [← h1, ← h2, heq]
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hprod : k * (d + 1) ≤ Γ :=
          (Nat.mul_le_mul_right (d + 1) (by omega : k ≤ Γ / (d + 1))).trans
            (Nat.div_mul_le_self Γ (d + 1))
        have hpos : 1 ≤ k * (d + 1) := Nat.mul_pos (by omega) (Nat.succ_pos d)
        refine ⟨⟨k * (d + 1) - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.sub_add_cancel hpos]
          exact dvd_mul_left (d + 1) k
        · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel k (Nat.succ_pos d)]
    rw [hcount, Nat.card_Ico, Nat.add_sub_cancel]
  rw [hcard_eq, Nat.cast_sum]
  have hterm : ∀ d ∈ Finset.range Γ,
      (Γ : ℝ) * ((1 : ℝ) / ((d : ℝ) + 1)) - 1 ≤ ((Γ / (d + 1) : ℕ) : ℝ) := by
    intro d _
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hlt : Γ < (Γ / (d + 1) + 1) * (d + 1) := by
      have := Nat.div_add_mod Γ (d + 1)
      have hmod := Nat.mod_lt Γ (Nat.succ_pos d)
      nlinarith
    have hlt' : (Γ : ℝ) < (((Γ / (d + 1) : ℕ) : ℝ) + 1) * ((d : ℝ) + 1) := by
      exact_mod_cast hlt
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith
  calc
    (Γ : ℝ) * (∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - (Γ : ℝ)
      = ∑ d ∈ Finset.range Γ, ((Γ : ℝ) * ((1 : ℝ) / ((d : ℝ) + 1)) - 1) := by
        rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ Finset.range Γ, ((Γ / (d + 1) : ℕ) : ℝ) := Finset.sum_le_sum hterm

private theorem harmonic_two_pow_ge (k : ℕ) :
    (k : ℝ) / 2 + 1 ≤ ∑ d ∈ Finset.range (2 ^ k), (1 : ℝ) / ((d : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ d ∈ Finset.range (2 ^ (k + 1)), (1 : ℝ) / ((d : ℝ) + 1) =
          (∑ d ∈ Finset.range (2 ^ k), (1 : ℝ) / ((d : ℝ) + 1)) +
            ∑ d ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + d : ℕ) : ℝ) + 1) := by
      rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail :
        (1 : ℝ) / 2 ≤ ∑ d ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + d : ℕ) : ℝ) + 1) := by
      have hterm : ∀ d ∈ Finset.range (2 ^ k),
          (1 : ℝ) / (2 * (2 ^ k : ℝ)) ≤ (1 : ℝ) / (((2 ^ k + d : ℕ) : ℝ) + 1) := by
        intro d hd
        rw [Finset.mem_range] at hd
        have hpos : (0 : ℝ) < ((2 ^ k + d : ℕ) : ℝ) + 1 := by positivity
        rw [one_div_le_one_div (by positivity) hpos]
        have hd' : (d : ℝ) + 1 ≤ (2 ^ k : ℝ) := by exact_mod_cast hd
        push_cast
        linarith
      calc
        (1 : ℝ) / 2 = ∑ _d ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * (2 ^ k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 ^ k : ℝ) ≠ 0 := by positivity
          field_simp [hpow]
        _ ≤ _ := Finset.sum_le_sum hterm
    rw [hsplit]
    have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hkcast]
    linarith

private theorem harmonic_unbounded (M : ℝ) :
    ∃ Γ : ℕ, 0 < Γ ∧ M < ∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  refine ⟨2 ^ k, by positivity, ?_⟩
  have hge := harmonic_two_pow_ge k
  linarith

/-- Public counterexample to the literal `(n + 1) × (n + 1)` statement of Claim 3.1 (`claim:LO`,
`main.tex:701-708`): for `n = 2`, `e = (1, 0)` (which satisfies `‖e‖₁ = 1 ≤ n / 2`), and any
`K ≥ 2`, there exists `Γ > 0` such that the probability of a spurious vector
`x ∈ loLattice a ⟨a, e⟩ K \ ℤ·ē` of length `< K` strictly exceeds `(2 K + 1)^3 / Γ`.

The failure comes from unbounded integer multiples `ℓ = a₂ / a₁` of the last row whenever
`a₁ ∣ a₂`, producing the unit vector `(0, 1, 0) ∈ loLattice \ ℤ·ē` with probability
`≥ (H_Γ - 1) / Γ`. -/
theorem claim_LO_literal_counterexample {K : ℕ} (hK : 2 ≤ K) :
    let e : Fin 2 → Bool := ![true, false]
    (2 * (Finset.univ.filter fun j : Fin 2 ↦ e j = true).card ≤ 2) ∧
    ∃ Γ : ℕ, 0 < Γ ∧
      ((2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ) <
        unifProb 2 Γ (fun a ↦
          ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
            (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) := by
  intro e
  refine ⟨by decide, ?_⟩
  obtain ⟨Γ, hΓ, hharm⟩ := harmonic_unbounded ((2 * K + 1 : ℝ) ^ 3 + 1)
  refine ⟨Γ, hΓ, ?_⟩
  have hdiv_imp : ∀ a : Fin 2 → ℤ,
      a 0 ∣ a 1 →
        ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
          (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ) := by
    intro a ⟨q, hq⟩
    let x : Fin 3 → ℤ := ![0, 1, 0]
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [mem_loLattice_iff]
      refine ⟨q, ?_⟩
      simp [x, e, Fin.sum_univ_two, hq, mul_comm]
    · intro k hk
      have h1 := congr_fun hk (Fin.castSucc (1 : Fin 2))
      rw [Pi.smul_apply, eBar, Fin.snoc_castSucc] at h1
      simp [x, e] at h1
    · have hnorm : ‖intToEuclidean x‖ = 1 := by
        have hsq : ‖intToEuclidean x‖ ^ 2 = 1 := by
          rw [norm_sq_intToEuclidean, dotProduct, Fin.sum_univ_three]
          simp [x]
        nlinarith [norm_nonneg (intToEuclidean x)]
      rw [hnorm]
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
  have hprob_ge :
      unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) ≤
        unifProb 2 Γ (fun a ↦
          ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
            (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) :=
    unifProb_mono hdiv_imp
  have hnat_eq :
      unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) =
        ((Finset.univ.filter fun x : Fin 2 → Fin Γ ↦
          ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card : ℝ) / (Γ : ℝ) ^ 2 := by
    classical
    unfold unifProb
    congr 2
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sampleToVec_apply]
    exact_mod_cast (Int.ofNat_dvd (m := (x 0 : ℕ) + 1) (n := (x 1 : ℕ) + 1))
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := Nat.cast_pos.mpr hΓ
  have hlow := card_divisible_pairs_ge Γ
  calc
    ((2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ)
      < ((∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - 1) / (Γ : ℝ) := by
        gcongr; linarith
    _ = ((Γ : ℝ) * (∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - (Γ : ℝ)) / (Γ : ℝ) ^ 2 := by
        field_simp [hΓpos.ne']
    _ ≤ ((Finset.univ.filter fun x : Fin 2 → Fin Γ ↦
          ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card : ℝ) / (Γ : ℝ) ^ 2 := by gcongr
    _ = unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) := hnat_eq.symm
    _ ≤ _ := hprob_ge

/-- Random-`e` counterexample to literal Claim 3.1 (`claim:LO`, `main.tex:701-708`): even when `e`
is averaged uniformly over `{0, 1}²` (matching `main.tex:646`), for every `K ≥ 2` there exists
`Γ > 0` where the literal probability strictly exceeds `(2 K + 1)^3 / Γ`. -/
theorem claim_LO_literal_counterexample_random_e {K : ℕ} (hK : 2 ≤ K) :
    ∃ Γ : ℕ, 0 < Γ ∧
      ((2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ) <
        jointUnifProb 2 Γ (fun a e ↦
          ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
            (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) := by
  obtain ⟨Γ, hΓ, hharm⟩ := harmonic_unbounded (4 * (2 * K + 1 : ℝ) ^ 3 + 1)
  refine ⟨Γ, hΓ, ?_⟩
  let e₀ : Fin 2 → Bool := ![true, false]
  have hsingle :
      unifProb 2 Γ (fun a ↦
        ∃ x ∈ loLattice a (∑ j, if e₀ j then a j else 0) K,
          (∀ k : ℤ, x ≠ k • eBar e₀) ∧ ‖intToEuclidean x‖ < (K : ℝ)) / 4 ≤
      jointUnifProb 2 Γ (fun a e ↦
        ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
          (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) := by
    rw [jointUnifProb_eq_avg]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    gcongr
    exact Finset.single_le_sum (f := fun e : Fin 2 → Bool ↦ unifProb 2 Γ (fun a ↦
      ∃ x ∈ loLattice a (∑ j, if e j then a j else 0) K,
        (∀ k : ℤ, x ≠ k • eBar e) ∧ ‖intToEuclidean x‖ < (K : ℝ)))
      (fun e _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (Finset.mem_univ e₀)
  have hdiv_imp : ∀ a : Fin 2 → ℤ,
      a 0 ∣ a 1 →
        ∃ x ∈ loLattice a (∑ j, if e₀ j then a j else 0) K,
          (∀ k : ℤ, x ≠ k • eBar e₀) ∧ ‖intToEuclidean x‖ < (K : ℝ) := by
    intro a ⟨q, hq⟩
    let x : Fin 3 → ℤ := ![0, 1, 0]
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [mem_loLattice_iff]
      refine ⟨q, ?_⟩
      simp [x, e₀, Fin.sum_univ_two, hq, mul_comm]
    · intro k hk
      have h1 := congr_fun hk (Fin.castSucc (1 : Fin 2))
      rw [Pi.smul_apply, eBar, Fin.snoc_castSucc] at h1
      simp [x, e₀] at h1
    · have hnorm : ‖intToEuclidean x‖ = 1 := by
        have hsq : ‖intToEuclidean x‖ ^ 2 = 1 := by
          rw [norm_sq_intToEuclidean, dotProduct, Fin.sum_univ_three]
          simp [x]
        nlinarith [norm_nonneg (intToEuclidean x)]
      rw [hnorm]
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
  have hnat_eq :
      unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) =
        ((Finset.univ.filter fun x : Fin 2 → Fin Γ ↦
          ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card : ℝ) / (Γ : ℝ) ^ 2 := by
    classical
    unfold unifProb
    congr 2
    refine congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sampleToVec_apply]
    exact_mod_cast (Int.ofNat_dvd (m := (x 0 : ℕ) + 1) (n := (x 1 : ℕ) + 1))
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := Nat.cast_pos.mpr hΓ
  have hlow := card_divisible_pairs_ge Γ
  have hbound :
      (4 * (2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ) < unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) := by
    calc
      (4 * (2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ)
        < ((∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - 1) / (Γ : ℝ) := by
          gcongr; linarith
      _ = ((Γ : ℝ) * (∑ d ∈ Finset.range Γ, (1 : ℝ) / ((d : ℝ) + 1)) - (Γ : ℝ)) / (Γ : ℝ) ^ 2 := by
          field_simp [hΓpos.ne']
      _ ≤ ((Finset.univ.filter fun x : Fin 2 → Fin Γ ↦
            ((x 0 : ℕ) + 1) ∣ ((x 1 : ℕ) + 1)).card : ℝ) / (Γ : ℝ) ^ 2 := by gcongr
      _ = unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) := hnat_eq.symm
  have hmono := unifProb_mono (n := 2) (Γ := Γ) hdiv_imp
  calc
    ((2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ)
      = ((4 * (2 * K + 1 : ℝ) ^ 3) / (Γ : ℝ)) / 4 := by ring
    _ < unifProb 2 Γ (fun a ↦ a 0 ∣ a 1) / 4 := by gcongr
    _ ≤ unifProb 2 Γ (fun a ↦
          ∃ x ∈ loLattice a (∑ j, if e₀ j then a j else 0) K,
            (∀ k : ℤ, x ≠ k • eBar e₀) ∧ ‖intToEuclidean x‖ < (K : ℝ)) / 4 := by gcongr
    _ ≤ _ := hsingle

/-- Non-vacuity witness showing the standing hypotheses of Claim 3.1 (`γ_LLL > √(4/3)`,
`K = ⌈n γ_LLLⁿ⌉₊ ≥ 2`, `‖e‖₁ ≤ n / 2`) are satisfied at `n = 2`, `γ_LLL = 2`, `K = 8`. -/
theorem claim_LO_standing_hypotheses_witness :
    let γ : ℝ := 2
    let n : ℕ := 2
    let K : ℕ := ⌈(n : ℝ) * γ ^ n⌉₊
    Real.sqrt (4 / 3) < γ ∧ 2 ≤ K ∧ K = 8 := by
  have hsqrt : Real.sqrt (4 / 3) < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hK : ⌈((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2⌉₊ = 8 := by norm_num
  exact ⟨hsqrt, by rw [hK]; omega, hK⟩

/-! ### Sharp repairs of Claim 3.1 (`claim:LO`, `main.tex:701-749`) -/

/-- For any nonzero integer vector `z : Fin n → ℤ`, the probability over uniform
`a ∈ {1, …, Γ}ⁿ` that `∑ j, a j * z j = 0` is at most `1 / Γ` (`main.tex:732-743`). -/
theorem unifProb_dotProduct_eq_zero_le {n Γ : ℕ} (hΓ : 0 < Γ) {z : Fin n → ℤ} (hz : z ≠ 0) :
    unifProb n Γ (fun a ↦ ∑ j, a j * z j = 0) ≤ 1 / (Γ : ℝ) := by
  classical
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, z j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  rw [unifProb_eq_card_div]
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := Nat.cast_pos.mpr hΓ
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₀)
  -- Map `x` to its restriction on `{j | j ≠ j₀}`, which is injective on solutions of `⟨a, z⟩ = 0`.
  let proj : (Fin n → Fin Γ) → ({j : Fin n // j ≠ j₀} → Fin Γ) := fun x j ↦ x j.1
  have hinj : Set.InjOn proj
      (Finset.univ.filter fun x : Fin n → Fin Γ ↦ ∑ j, sampleToVec x j * z j = 0) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx₁ hx₂
    have hother : ∀ j : Fin n, j ≠ j₀ → x₁ j = x₂ j := fun j hj ↦ congr_fun heq ⟨j, hj⟩
    ext j
    by_cases hj : j = j₀
    · subst hj
      have hsub :
          (∑ k : Fin n, sampleToVec x₁ k * z k) - (∑ k : Fin n, sampleToVec x₂ k * z k) = 0 := by
        rw [hx₁, hx₂, sub_self]
      rw [← Finset.sum_sub_distrib] at hsub
      rw [Finset.sum_eq_single j] at hsub
      · have hmul : (sampleToVec x₁ j - sampleToVec x₂ j) * z j = 0 := by linarith
        have hdiff : sampleToVec x₁ j - sampleToVec x₂ j = 0 :=
          (mul_eq_zero.mp hmul).resolve_right hj₀
        simp only [sampleToVec_apply] at hdiff
        omega
      · intro k _ hkj
        simp only [sampleToVec_apply, hother k hkj, sub_self]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    · exact congrArg Fin.val (hother j hj)
  have hcard_le :
      (Finset.univ.filter fun x : Fin n → Fin Γ ↦ ∑ j, sampleToVec x j * z j = 0).card ≤
        Γ ^ (n - 1) := by
    have h1 := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    have h2 : (Finset.univ : Finset ({j : Fin n // j ≠ j₀} → Fin Γ)).card = Γ ^ (n - 1) := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
      congr 1
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact h1.trans_eq h2
  have hcast :
      ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ ∑ j, sampleToVec x j * z j = 0).card : ℝ) ≤
        (Γ : ℝ) ^ (n - 1) := by exact_mod_cast hcard_le
  have hpow : (Γ : ℝ) ^ n = (Γ : ℝ) * (Γ : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  calc
    ((Finset.univ.filter fun x : Fin n → Fin Γ ↦ ∑ j, sampleToVec x j * z j = 0).card : ℝ) /
        (Γ : ℝ) ^ n
      ≤ (Γ : ℝ) ^ (n - 1) / (Γ : ℝ) ^ n := by gcongr
    _ = 1 / (Γ : ℝ) := by rw [hpow]; field_simp [hΓpos.ne']

/-- Sharp repair of Claim 3.1 (`claim:LO`, `main.tex:701-749`) with bounded multiplier `|ℓ| ≤ K`:
for all `n ≥ 1`, `Γ ≥ 1`, `K ≥ 1`, and any binary vector `e : Fin n → Bool`, the probability over
uniform `a ∈ {1, …, Γ}ⁿ` that there exist `w ∈ ℤⁿ` and `ℓ ∈ ℤ` with `‖w‖ < K`, `|ℓ| ≤ K`,
`∑ aⱼ wⱼ = ℓ ⟨a, e⟩`, and `w ≠ ℓ • e` is at most `(2 K + 1)^(n + 1) / Γ`. -/
theorem claim_LO_repaired {n Γ K : ℕ} (hΓ : 0 < Γ) (e : Fin n → Bool) :
    unifProb n Γ (fun a ↦
      ∃ w : Fin n → ℤ, ∃ ℓ : ℤ,
        ‖intToEuclidean w‖ < (K : ℝ) ∧ |ℓ| ≤ (K : ℤ) ∧
        ∑ j, a j * w j = ℓ * (∑ j, if e j then a j else 0) ∧
        w ≠ fun j ↦ ℓ * (if e j then 1 else 0)) ≤
      ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) := by
  classical
  let box : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hbox_card : box.card = 2 * K + 1 := by
    simp only [box, Int.card_Icc]
    omega
  let S : Finset ((Fin n → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ box) ×ˢ box
  have hS_card : S.card = (2 * K + 1) ^ (n + 1) := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hbox_card, pow_succ]
  let S' : Finset ((Fin n → ℤ) × ℤ) :=
    S.filter fun p ↦ p.1 ≠ fun j ↦ p.2 * (if e j then 1 else 0)
  have hsub : ∀ a : Fin n → ℤ,
      (∃ w : Fin n → ℤ, ∃ ℓ : ℤ,
        ‖intToEuclidean w‖ < (K : ℝ) ∧ |ℓ| ≤ (K : ℤ) ∧
        ∑ j, a j * w j = ℓ * (∑ j, if e j then a j else 0) ∧
        w ≠ fun j ↦ ℓ * (if e j then 1 else 0)) →
      ∃ p ∈ S', ∑ j, a j * (p.1 j - p.2 * (if e j then 1 else 0)) = 0 := by
    rintro a ⟨w, ℓ, hnorm, hℓ, heq, hne⟩
    refine ⟨(w, ℓ), ?_, ?_⟩
    · simp only [S', Finset.mem_filter, S, Finset.mem_product, Fintype.mem_piFinset, box,
        Finset.mem_Icc]
      refine ⟨⟨fun j ↦ ?_, abs_le.mp hℓ⟩, hne⟩
      have hj : |(w j : ℝ)| ≤ ‖intToEuclidean w‖ := by
        have hsq : (w j : ℝ) ^ 2 ≤ ‖intToEuclidean w‖ ^ 2 := by
          rw [norm_sq_intToEuclidean, dotProduct]
          have hterm : ∀ k : Fin n, 0 ≤ (w k : ℤ) * (w k : ℤ) := fun k ↦ mul_self_nonneg (w k)
          have hle := Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ j)
          have hcast : ((w j * w j : ℤ) : ℝ) ≤ ((∑ k : Fin n, w k * w k : ℤ) : ℝ) := by
            exact_mod_cast hle
          simpa [sq] using hcast
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
      have hlt : |(w j : ℝ)| < (K : ℝ) := hj.trans_lt hnorm
      have habs : |w j| ≤ (K : ℤ) := by
        have hlt' : ((|w j| : ℤ) : ℝ) < ((K : ℤ) : ℝ) := by simpa using hlt
        exact (Int.cast_lt (R := ℝ).mp hlt').le
      exact abs_le.mp habs
    · have h1 : ∑ j : Fin n, a j * (w j - ℓ * (if e j then 1 else 0)) =
          (∑ j : Fin n, a j * w j) - ℓ * (∑ j : Fin n, if e j then a j else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases e j
        · simp
        · simp only [↓reduceIte, mul_one]; ring
      rw [h1, heq, sub_self]
  calc
    unifProb n Γ (fun a ↦
        ∃ w : Fin n → ℤ, ∃ ℓ : ℤ,
          ‖intToEuclidean w‖ < (K : ℝ) ∧ |ℓ| ≤ (K : ℤ) ∧
          ∑ j, a j * w j = ℓ * (∑ j, if e j then a j else 0) ∧
          w ≠ fun j ↦ ℓ * (if e j then 1 else 0))
      ≤ unifProb n Γ (fun a ↦ ∃ p ∈ S', ∑ j, a j * (p.1 j - p.2 * (if e j then 1 else 0)) = 0) :=
        unifProb_mono hsub
    _ ≤ ∑ p ∈ S', unifProb n Γ (fun a ↦ ∑ j, a j * (p.1 j - p.2 * (if e j then 1 else 0)) = 0) :=
        unifProb_exists_le S' _
    _ ≤ ∑ _p ∈ S', (1 / (Γ : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [S', Finset.mem_filter] at hp
        have hz : (fun j : Fin n ↦ p.1 j - p.2 * (if e j then 1 else 0)) ≠ 0 := by
          intro hzero
          apply hp.2
          ext j
          have := congr_fun hzero j
          simp only [Pi.zero_apply] at this
          linarith
        exact unifProb_dotProduct_eq_zero_le hΓ hz
    _ = (S'.card : ℝ) / (Γ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (S.card : ℝ) / (Γ : ℝ) := by
        have hle : S'.card ≤ S.card := Finset.card_filter_le _ _
        gcongr
    _ = ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) := by
        rw [hS_card]
        push_cast
        rfl

/-- Augmented `(n + 1) × (n + 2)` Lagarias–Odlyzko rows tracking the multiplier `ℓ` in coordinate
`n` (`Fin.castSucc (Fin.last n)`), so `‖x‖ < K` automatically forces `|ℓ| < K`. -/
def loAugmentedRows {n : ℕ} (a : Fin n → ℤ) (T : ℤ) (K : ℕ) :
    Fin (n + 1) → Fin (n + 2) → ℤ :=
  Fin.snoc
    (fun j : Fin n ↦
      Fin.snoc (Fin.snoc (Pi.single j (1 : ℤ)) (0 : ℤ)) (a j * (K : ℤ)))
    (Fin.snoc (Fin.snoc (0 : Fin n → ℤ) (1 : ℤ)) (T * (K : ℤ)))

/-- The augmented `(n + 1) × (n + 2)` Lagarias–Odlyzko lattice in `ℤ^{n + 2}`. -/
def loAugmentedLattice {n : ℕ} (a : Fin n → ℤ) (T : ℤ) (K : ℕ) :
    Submodule ℤ (Fin (n + 2) → ℤ) :=
  Submodule.span ℤ (Set.range (loAugmentedRows a T K))

/-- The embedded short vector `ē_aug = (e₁, …, eₙ, -1, 0) ∈ ℤ^{n + 2}` in `loAugmentedLattice`. -/
def eBarAug {n : ℕ} (e : Fin n → Bool) : Fin (n + 2) → ℤ :=
  Fin.snoc (Fin.snoc (fun j ↦ if e j then (1 : ℤ) else 0) (-1 : ℤ)) 0

/-- Membership characterization for `loAugmentedLattice`. -/
theorem mem_loAugmentedLattice_iff {n : ℕ} {a : Fin n → ℤ} {T : ℤ} {K : ℕ}
    {x : Fin (n + 2) → ℤ} :
    x ∈ loAugmentedLattice a T K ↔
      x (Fin.last (n + 1)) =
        (∑ j : Fin n, x j.castSucc.castSucc * a j +
          x (Fin.last n).castSucc * T) * (K : ℤ) := by
  constructor
  · intro hx
    rw [loAugmentedLattice, Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, hc⟩
    have hcoord : ∀ j : Fin n, x j.castSucc.castSucc = c j.castSucc := by
      intro j
      have hj := congr_fun hc.symm j.castSucc.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
        loAugmentedRows, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero, add_zero] at hj
      rw [hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hmid : x (Fin.last n).castSucc = c (Fin.last n) := by
      have hm := congr_fun hc.symm (Fin.last n).castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
        loAugmentedRows, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, Finset.sum_const_zero,
        zero_add, mul_one] at hm
      exact hm
    have hlast := congr_fun hc.symm (Fin.last (n + 1))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
      loAugmentedRows, Fin.snoc_castSucc, Fin.snoc_last] at hlast
    rw [hlast, hmid, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord j]; ring
    · ring
  · intro hlast
    rw [loAugmentedLattice, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.snoc (fun j : Fin n ↦ x j.castSucc.castSucc) (x (Fin.last n).castSucc), ?_⟩
    ext col
    refine Fin.lastCases ?_ (fun col' ↦ Fin.lastCases ?_ (fun j ↦ ?_) col') col
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
        loAugmentedRows, Fin.snoc_castSucc, Fin.snoc_last, hlast, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    · simp [Finset.sum_apply, Fin.sum_univ_castSucc, loAugmentedRows]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
        loAugmentedRows, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- `eBarAug e` belongs to `loAugmentedLattice a (∑ eⱼ aⱼ) K`. -/
theorem eBarAug_mem_loAugmentedLattice {n : ℕ} {a : Fin n → ℤ} {e : Fin n → Bool} {K : ℕ} :
    eBarAug e ∈ loAugmentedLattice a (∑ j, if e j then a j else 0) K := by
  rw [mem_loAugmentedLattice_iff]
  simp only [eBarAug, Fin.snoc_last, Fin.snoc_castSucc, neg_one_mul]
  have hsum : ∑ j : Fin n, (if e j = true then (1 : ℤ) else 0) * a j =
      ∑ j : Fin n, if e j = true then a j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ by cases e j <;> simp
  rw [hsum, add_neg_cancel, zero_mul]

/-- Sharp repair of Claim 3.1 (`claim:LO`) on the augmented `(n + 1) × (n + 2)` lattice
`loAugmentedLattice`: for all `n`, `Γ > 0`, `K > 0`, and any `e : Fin n → Bool`, the probability
of a spurious vector `x ∈ loAugmentedLattice a ⟨a, e⟩ K \ ℤ·ē_aug` with `‖x‖ < K` is at most
`(2 K + 1)^(n + 1) / Γ`. -/
theorem claim_LO_augmented {n Γ K : ℕ} (hΓ : 0 < Γ) (hK : 0 < K) (e : Fin n → Bool) :
    unifProb n Γ (fun a ↦
      ∃ x ∈ loAugmentedLattice a (∑ j, if e j then a j else 0) K,
        (∀ k : ℤ, x ≠ k • eBarAug e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) ≤
      ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) := by
  refine (unifProb_mono ?_).trans (claim_LO_repaired hΓ e)
  rintro a ⟨x, hxmem, hne, hnorm⟩
  rw [mem_loAugmentedLattice_iff] at hxmem
  have hcoord_le : ∀ col : Fin (n + 2), |(x col : ℝ)| ≤ ‖intToEuclidean x‖ := by
    intro col
    have hsq : (x col : ℝ) ^ 2 ≤ ‖intToEuclidean x‖ ^ 2 := by
      rw [norm_sq_intToEuclidean, dotProduct]
      have hterm : ∀ k : Fin (n + 2), 0 ≤ (x k : ℤ) * (x k : ℤ) := fun k ↦ mul_self_nonneg (x k)
      have hle := Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ col)
      have hcast : ((x col * x col : ℤ) : ℝ) ≤ ((∑ k : Fin (n + 2), x k * x k : ℤ) : ℝ) := by
        exact_mod_cast hle
      simpa [sq] using hcast
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
  have hlast0 : x (Fin.last (n + 1)) = 0 := by
    by_contra hnz
    have hdiv : (K : ℤ) ∣ x (Fin.last (n + 1)) := ⟨_, by rw [hxmem, mul_comm]⟩
    have hge : (K : ℤ) ≤ |x (Fin.last (n + 1))| := by
      refine Int.le_of_dvd (abs_pos.mpr hnz) ?_
      rcases abs_choice (x (Fin.last (n + 1))) with h | h <;> rw [h]
      · exact hdiv
      · exact hdiv.neg_right
    have hge' : (K : ℝ) ≤ |(x (Fin.last (n + 1)) : ℝ)| := by exact_mod_cast hge
    linarith [hcoord_le (Fin.last (n + 1))]
  let w : Fin n → ℤ := fun j ↦ x j.castSucc.castSucc
  let ℓ : ℤ := -x (Fin.last n).castSucc
  refine ⟨w, ℓ, ?_, ?_, ?_, ?_⟩
  · have hsq : ‖intToEuclidean w‖ ^ 2 ≤ ‖intToEuclidean x‖ ^ 2 := by
      rw [norm_sq_intToEuclidean, norm_sq_intToEuclidean, dotProduct, dotProduct,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : 0 ≤ x (Fin.last n).castSucc * x (Fin.last n).castSucc := mul_self_nonneg _
      have h2 : 0 ≤ x (Fin.last (n + 1)) * x (Fin.last (n + 1)) := mul_self_nonneg _
      have hle : ∑ j : Fin n, w j * w j ≤
          (∑ j : Fin n, x j.castSucc.castSucc * x j.castSucc.castSucc) +
            x (Fin.last n).castSucc * x (Fin.last n).castSucc +
            x (Fin.last (n + 1)) * x (Fin.last (n + 1)) := by
        change ∑ j : Fin n, x j.castSucc.castSucc * x j.castSucc.castSucc ≤ _
        linarith
      exact_mod_cast hle
    have hle : ‖intToEuclidean w‖ ≤ ‖intToEuclidean x‖ := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    exact hle.trans_lt hnorm
  · have hlt : |(x (Fin.last n).castSucc : ℝ)| < (K : ℝ) :=
      (hcoord_le (Fin.last n).castSucc).trans_lt hnorm
    have habs : |x (Fin.last n).castSucc| ≤ (K : ℤ) := by
      have hlt' : ((|x (Fin.last n).castSucc| : ℤ) : ℝ) < ((K : ℤ) : ℝ) := by simpa using hlt
      exact (Int.cast_lt (R := ℝ).mp hlt').le
    simpa [ℓ] using habs
  · rw [hlast0] at hxmem
    have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have h0 := (mul_eq_zero.mp hxmem.symm).resolve_right hK0
    have hsum : ∑ j : Fin n, a j * w j = ∑ j : Fin n, x j.castSucc.castSucc * a j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum]
    dsimp only [ℓ]
    linarith
  · intro hweq
    apply hne ℓ
    ext col
    refine Fin.lastCases ?_ (fun col' ↦ Fin.lastCases ?_ (fun j ↦ ?_) col') col
    · simp [hlast0, eBarAug]
    · simp [eBarAug, ℓ]
    · have hj := congr_fun hweq j
      simpa [w, eBarAug] using hj

/-- Random-`e` corollary of `claim_LO_augmented`: averaging over uniform `e ∈ {0, 1}ⁿ` preserves
the exact `(2 K + 1)^(n + 1) / Γ` bound. -/
theorem claim_LO_augmented_random_e {n Γ K : ℕ} (hΓ : 0 < Γ) (hK : 0 < K) :
    jointUnifProb n Γ (fun a e ↦
      ∃ x ∈ loAugmentedLattice a (∑ j, if e j then a j else 0) K,
        (∀ k : ℤ, x ≠ k • eBarAug e) ∧ ‖intToEuclidean x‖ < (K : ℝ)) ≤
      ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) := by
  rw [jointUnifProb_eq_avg]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2pos]
  calc
    ∑ e : Fin n → Bool, unifProb n Γ (fun a ↦
        ∃ x ∈ loAugmentedLattice a (∑ j, if e j then a j else 0) K,
          (∀ k : ℤ, x ≠ k • eBarAug e) ∧ ‖intToEuclidean x‖ < (K : ℝ))
      ≤ ∑ _e : Fin n → Bool, ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ claim_LO_augmented hΓ hK e
    _ = ((2 * K + 1 : ℝ) ^ (n + 1)) / (Γ : ℝ) * (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_comm]
        push_cast
        rfl

end Papers.arxiv_2408_16108
