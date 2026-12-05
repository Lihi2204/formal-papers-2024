module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2404_06440.Degree
public import Papers.arxiv_2404_06440.StarGeometry

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2404_06440.MonomialCounting

/-!
# Tropical Box Degree of Higher-Dimensional Stars

Formalizes the Section 4 Remark (`min-plus_Hilbert-2.tex`, lines 1271–1276) of Dima Grigoriev,
"Degree of 1-dimensional tropical prevariety", `arXiv:2404.06440`, extending the exact tropical
box-degree formula to stars `V ⊆ ℝ^n` in arbitrary ambient dimension `n`.

## Main declarations

* `star_tropDegreeBox_higherDim`, `tropDegreeBoxReal_starPrevariety_higherDim`: for any `n, m : ℕ`,
  apex `a : Fin n → ℝ`, and injective family `dirs : Fin m → Fin n → ℤ` of primitive integer ray
  vectors (`∀ l, (Finset.univ.gcd fun i ↦ (dirs l i).natAbs) = 1`),
  `degTBox V = lim_{k → ∞} TH_V^{(□)}(k) / k = starBound dirs`.

## Source correspondence

References to `min-plus_Hilbert-2.tex`:
* Section 4 Remark (lines 1271–1276): `star_tropDegreeBox_higherDim`,
  `tropDegreeBoxReal_starPrevariety_higherDim`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Bézout vectors, base-expansion dot products, and rounding to lattice points -/

private lemma exists_int_dot_eq_finset_gcd {ι : Type*} (s : Finset ι) (v : ι → ℤ) :
    ∃ e : ι → ℤ, ∑ i ∈ s, v i * e i = ((s.gcd fun i ↦ (v i).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨e', he'⟩ := ih
    let g : ℕ := s.gcd fun i ↦ (v i).natAbs
    have hg_eq : (insert b s).gcd (fun i ↦ (v i).natAbs) = Int.gcd (v b) (g : ℤ) := by
      rw [Finset.gcd_insert]; rfl
    refine ⟨fun i ↦ if i = b then (v b).gcdA (g : ℤ) else (v b).gcdB (g : ℤ) * e' i, ?_⟩
    rw [Finset.sum_insert hb]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ s, v i * (if i = b then (v b).gcdA (g : ℤ) else (v b).gcdB (g : ℤ) * e' i) =
        (v b).gcdB (g : ℤ) * ∑ i ∈ s, v i * e' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ b := fun h ↦ hb (h ▸ hi)
      simp only [hne, ↓reduceIte]; ring
    rw [hrest, he', hg_eq, Int.gcd_eq_gcd_ab]; ring

private lemma exists_int_dot_eq_one {n : ℕ} {v : Fin n → ℤ}
    (hprim : (Finset.univ.gcd fun i : Fin n ↦ (v i).natAbs) = 1) :
    ∃ e : Fin n → ℤ, ∑ i : Fin n, v i * e i = 1 := by
  obtain ⟨e, he⟩ := exists_int_dot_eq_finset_gcd Finset.univ v
  exact ⟨e, by simpa [hprim] using he⟩

private lemma int_dot_pow_ne_zero : ∀ {n : ℕ} {B₀ : ℕ} (_hB : 1 ≤ B₀) {v : Fin n → ℤ},
    (∃ i, v i ≠ 0) → (∀ i, (v i).natAbs < B₀) →
    ∑ i : Fin n, v i * (B₀ : ℤ) ^ (i : ℕ) ≠ 0
  | 0, _, _, _, ⟨i, _⟩, _ => Fin.elim0 i
  | n + 1, B₀, hB, v, hex, hbnd => by
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin n, v j.succ * (B₀ : ℤ) ^ (j.succ : ℕ) =
        (B₀ : ℤ) * ∑ j : Fin n, v j.succ * (B₀ : ℤ) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ]; ring
    rw [htail]
    by_cases hv0 : v 0 = 0
    · obtain ⟨i, hi⟩ := hex
      have hex' : ∃ j : Fin n, v j.succ ≠ 0 := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact False.elim (hi hv0)
        · exact ⟨j, hi⟩
      have hne := int_dot_pow_ne_zero hB hex' (fun j ↦ hbnd j.succ)
      have hB_ne : (B₀ : ℤ) ≠ 0 := by omega
      simp only [hv0, zero_mul, zero_add]
      exact mul_ne_zero hB_ne hne
    · intro hsum
      simp only [Fin.val_zero, pow_zero, mul_one] at hsum
      have hdvd_z : (B₀ : ℤ) ∣ v 0 :=
        ⟨-(∑ j : Fin n, v j.succ * (B₀ : ℤ) ^ (j : ℕ)), by linarith⟩
      have hdvd_n : B₀ ∣ (v 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd_z
      have hv0_pos : 0 < (v 0).natAbs := Int.natAbs_pos.mpr hv0
      exact not_le_of_gt (hbnd 0) (Nat.le_of_dvd hv0_pos hdvd_n)

private lemma card_filter_abs_linear_le {A D : ℤ} (hD : D ≠ 0) (N W : ℕ) :
    ((Finset.range N).filter fun s : ℕ ↦ (A + D * (s : ℤ)).natAbs ≤ W).card ≤ 2 * W + 1 := by
  let f : ℕ → ℤ := fun s ↦ A + D * (s : ℤ)
  have hinj : Function.Injective f := fun s₁ s₂ heq ↦ by
    have hmul : D * ((s₁ : ℤ) - (s₂ : ℤ)) = 0 := by dsimp only [f] at heq; linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_left hD
    omega
  have himg : ((Finset.range N).filter fun s : ℕ ↦ (f s).natAbs ≤ W).image f ⊆
      Finset.Icc (-(W : ℤ)) (W : ℤ) := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hle : (f s).natAbs ≤ W := (Finset.mem_filter.mp hs).2
    have habs : |f s| ≤ (W : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.mpr (abs_le.mp habs)
  calc ((Finset.range N).filter fun s : ℕ ↦ (f s).natAbs ≤ W).card
      = (((Finset.range N).filter fun s : ℕ ↦ (f s).natAbs ≤ W).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.Icc (-(W : ℤ)) (W : ℤ)).card := Finset.card_le_card himg
    _ = 2 * W + 1 := by rw [Int.card_Icc]; omega

private def starDotN {n : ℕ} (d : Fin n → ℤ) (w : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, d i * (w i : ℤ)

private lemma starDotN_real {n : ℕ} (d : Fin n → ℤ) (w : Fin n → ℕ) :
    (starDotN d w : ℝ) = ∑ i : Fin n, (d i : ℝ) * (w i : ℝ) := by
  simp [starDotN]

private lemma real_abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private lemma round_real_to_box_lattice {n r : ℕ} {u : Fin r → Fin n → ℤ}
    {e : Fin r → Fin n → ℤ} (he : ∀ j, ∑ i : Fin n, u j i * e j i = 1)
    {L E K : ℕ} (hL : ∀ j, (∑ i : Fin n, (u j i).natAbs) ≤ L)
    (hE : ∀ j i, (e j i).natAbs ≤ E) (hK : 1 + L * E ≤ K)
    {k : ℕ} {c : Fin r → ℤ} {j : Fin r} {x : Fin n → ℝ}
    (hx_lo : ∀ i, (K : ℝ) ≤ x i)
    (hx_hi : ∀ i, x i ≤ (k : ℝ) - (K : ℝ))
    (hx_eq : ∑ i : Fin n, (u j i : ℝ) * x i = (c j : ℝ))
    (hx_gt : ∀ j', j' ≠ j →
      (c j' : ℝ) + ((K * L : ℕ) : ℝ) < ∑ i : Fin n, (u j' i : ℝ) * x i) :
    ∃ w ∈ monomialBoxDecls n k,
      starDotN (u j) w = c j ∧ ∀ j', j' ≠ j → c j' < starDotN (u j') w := by
  let w₀ : Fin n → ℤ := fun i ↦ ⌊x i⌋
  let δ : ℤ := c j - ∑ i : Fin n, u j i * w₀ i
  have hfrac : ∀ i, 0 ≤ x i - (w₀ i : ℝ) ∧ x i - (w₀ i : ℝ) < 1 := fun i ↦
    ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
  have hδ_real : (δ : ℝ) = ∑ i : Fin n, (u j i : ℝ) * (x i - (w₀ i : ℝ)) := by
    have hsub : (c j : ℝ) - ∑ i : Fin n, (u j i : ℝ) * (w₀ i : ℝ) =
        ∑ i : Fin n, (u j i : ℝ) * (x i - (w₀ i : ℝ)) := by
      rw [← hx_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
    simpa [δ] using hsub
  have hδ_abs : δ.natAbs ≤ L := by
    have habs_r : |(δ : ℝ)| ≤ (L : ℝ) := by
      rw [hδ_real]
      calc |∑ i : Fin n, (u j i : ℝ) * (x i - (w₀ i : ℝ))|
          ≤ ∑ i : Fin n, |(u j i : ℝ) * (x i - (w₀ i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((u j i).natAbs : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hfrac i).1, real_abs_intCast_eq_natAbs]
            exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hfrac i).2.le
        _ ≤ (L : ℝ) := by exact_mod_cast hL j
    rw [real_abs_intCast_eq_natAbs] at habs_r
    exact_mod_cast habs_r
  let wz : Fin n → ℤ := fun i ↦ w₀ i + δ * e j i
  have hwz_dist : ∀ i, |(wz i : ℝ) - x i| ≤ (K : ℝ) := fun i ↦ by
    have htri : |(wz i : ℝ) - x i| ≤ |x i - (w₀ i : ℝ)| + |(δ : ℝ)| * |(e j i : ℝ)| := by
      have heq : (wz i : ℝ) - x i = -(x i - (w₀ i : ℝ)) + (δ : ℝ) * (e j i : ℝ) := by
        simp [wz]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_mul])
    have h1 : |x i - (w₀ i : ℝ)| ≤ 1 := by rw [abs_of_nonneg (hfrac i).1]; exact (hfrac i).2.le
    have h2 : |(δ : ℝ)| ≤ (L : ℝ) := by
      rw [real_abs_intCast_eq_natAbs]; exact_mod_cast hδ_abs
    have h3 : |(e j i : ℝ)| ≤ (E : ℝ) := by
      rw [real_abs_intCast_eq_natAbs]; exact_mod_cast hE j i
    have hmul : |(δ : ℝ)| * |(e j i : ℝ)| ≤ (L : ℝ) * (E : ℝ) :=
      mul_le_mul h2 h3 (abs_nonneg _) (Nat.cast_nonneg L)
    have hK_ge : 1 + (L : ℝ) * (E : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hwz_bounds : ∀ i, 0 ≤ wz i ∧ wz i ≤ (k : ℤ) := fun i ↦ by
    have hd := abs_le.mp (hwz_dist i)
    have hlo : (0 : ℝ) ≤ (wz i : ℝ) := by linarith [hx_lo i]
    have hhi : (wz i : ℝ) ≤ (k : ℝ) := by linarith [hx_hi i]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let w : Fin n → ℕ := fun i ↦ (wz i).toNat
  have hw_cast : ∀ i, (w i : ℤ) = wz i := fun i ↦ Int.toNat_of_nonneg (hwz_bounds i).1
  have hw_box : w ∈ monomialBoxDecls n k := mem_monomialBoxDecls.mpr fun i ↦ by
    have hle := (hwz_bounds i).2
    rw [← hw_cast i] at hle
    exact_mod_cast hle
  have hw_dot_j : starDotN (u j) w = c j := by
    simp only [starDotN, hw_cast, wz]
    have hlin : ∑ i : Fin n, u j i * (w₀ i + δ * e j i) =
        (∑ i : Fin n, u j i * w₀ i) + δ * ∑ i : Fin n, u j i * e j i := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, he j, mul_one]; dsimp only [δ]; ring
  refine ⟨w, hw_box, hw_dot_j, fun j' hj' ↦ ?_⟩
  have hdiff : |(starDotN (u j') w : ℝ) - ∑ i : Fin n, (u j' i : ℝ) * x i| ≤
      ((K * L : ℕ) : ℝ) := by
    have hsub : (starDotN (u j') w : ℝ) - ∑ i : Fin n, (u j' i : ℝ) * x i =
        ∑ i : Fin n, (u j' i : ℝ) * ((wz i : ℝ) - x i) := by
      rw [starDotN_real]
      have hw_r : ∀ i, (w i : ℝ) = (wz i : ℝ) := fun i ↦ by exact_mod_cast hw_cast i
      simp_rw [hw_r, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    calc |∑ i : Fin n, (u j' i : ℝ) * ((wz i : ℝ) - x i)|
        ≤ ∑ i : Fin n, |(u j' i : ℝ) * ((wz i : ℝ) - x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ((u j' i).natAbs : ℝ) * (K : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, real_abs_intCast_eq_natAbs]
          exact mul_le_mul_of_nonneg_left (hwz_dist i) (Nat.cast_nonneg _)
      _ = (∑ i : Fin n, ((u j' i).natAbs : ℝ)) * (K : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (L : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hL j') (Nat.cast_nonneg K)
      _ = ((K * L : ℕ) : ℝ) := by push_cast; ring
  have hgt_r : (c j' : ℝ) < (starDotN (u j') w : ℝ) := by
    have hd := (abs_le.mp hdiff).1
    have hgx := hx_gt j' hj'
    linarith
  exact_mod_cast hgt_r

/-! ### Greedy lattice peeling in `ℝ^n` -/

private def starCMinN {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ) (l : Fin r) : ℤ :=
  -((∑ i : Fin n, (u l i).natAbs : ℕ) : ℤ) * (k : ℤ) - 1

private lemma starCMinN_lt_of_mem_box {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ} {l : Fin r}
    {w : Fin n → ℕ} (hw : w ∈ monomialBoxDecls n k) :
    starCMinN u k l < starDotN (u l) w := by
  have hbnd : ∀ i : Fin n, -((u l i).natAbs : ℤ) * (k : ℤ) ≤ u l i * (w i : ℤ) := fun i ↦ by
    have hwi : (w i : ℤ) ≤ k := by exact_mod_cast mem_monomialBoxDecls.mp hw i
    have hwi0 : (0 : ℤ) ≤ w i := Nat.cast_nonneg _
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
    rcases le_total 0 (u l i) with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk0).trans
        (mul_nonneg h hwi0)
    · have hnat : ((u l i).natAbs : ℤ) = -u l i := Int.ofNat_natAbs_of_nonpos h
      rw [hnat, neg_neg]; nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbnd i
  simp_rw [← Finset.sum_mul, Finset.sum_neg_distrib] at hsum
  dsimp only [starCMinN, starDotN]
  push_cast at hsum ⊢
  linarith

private def starPeelMeasureN {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ) (c : Fin r → ℤ) : ℕ :=
  ∑ l : Fin r, (c l - starCMinN u k l).toNat

private noncomputable def starPeelStepN {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ)
    (c : Fin r → ℤ) : Option (Fin r × (Fin n → ℕ)) := by
  classical
  exact if h : ∃ (l : Fin r) (w : Fin n → ℕ), w ∈ monomialBoxDecls n k ∧
      starDotN (u l) w = c l ∧ ∀ l', l' ≠ l → c l' < starDotN (u l') w then
    some (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else none

private lemma starPeelStepN_some {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ} {c : Fin r → ℤ}
    {l : Fin r} {w : Fin n → ℕ} (hs : starPeelStepN u k c = some (l, w)) :
    w ∈ monomialBoxDecls n k ∧ starDotN (u l) w = c l ∧
      ∀ l', l' ≠ l → c l' < starDotN (u l') w := by
  classical
  unfold starPeelStepN at hs; split_ifs at hs with h; cases hs
  exact Classical.choose_spec (Classical.choose_spec h)

private lemma starPeelStepN_none {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ} {c : Fin r → ℤ}
    (hs : starPeelStepN u k c = none) :
    ∀ (l : Fin r) (w : Fin n → ℕ), w ∈ monomialBoxDecls n k → starDotN (u l) w = c l →
      ¬ (∀ l', l' ≠ l → c l' < starDotN (u l') w) := by
  classical
  intro l w hw hd hall
  have hex : ∃ (l : Fin r) (w : Fin n → ℕ), w ∈ monomialBoxDecls n k ∧
      starDotN (u l) w = c l ∧ ∀ l', l' ≠ l → c l' < starDotN (u l') w :=
    ⟨l, w, hw, hd, hall⟩
  unfold starPeelStepN at hs
  split_ifs at hs

private lemma starPeelMeasureN_update_lt {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} {w : Fin n → ℕ}
    (hs : starPeelStepN u k c = some (l, w)) :
    starPeelMeasureN u k (Function.update c l (c l - 1)) < starPeelMeasureN u k c := by
  obtain ⟨hw, hd, _⟩ := starPeelStepN_some hs
  have hlt : starCMinN u k l < c l := hd ▸ starCMinN_lt_of_mem_box hw
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨l, Finset.mem_univ _, ?_⟩
  · by_cases hjl : j = l
    · subst hjl; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hjl]
  · simp only [Function.update_self]; omega

private noncomputable def starPeelAuxN {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ)
    (c : Fin r → ℤ) : (Fin r → ℤ) × List (Fin r × (Fin n → ℕ) × ℤ) :=
  match hs : starPeelStepN u k c with
  | none => (c, [])
  | some (l, w) =>
    let res := starPeelAuxN u k (Function.update c l (c l - 1))
    (res.1, (l, w, c l) :: res.2)
termination_by starPeelMeasureN u k c
decreasing_by exact starPeelMeasureN_update_lt hs

private lemma starPeelAuxN_none {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ}
    {c : Fin r → ℤ} (h : starPeelStepN u k c = none) :
    starPeelAuxN u k c = (c, []) := by
  rw [starPeelAuxN.eq_1]; split <;> simp_all

private lemma starPeelAuxN_some {n r : ℕ} {u : Fin r → Fin n → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} {w : Fin n → ℕ} (h : starPeelStepN u k c = some (l, w)) :
    starPeelAuxN u k c =
      let res := starPeelAuxN u k (Function.update c l (c l - 1))
      (res.1, (l, w, c l) :: res.2) := by
  rw [starPeelAuxN.eq_1]; split <;> simp_all

private lemma starPeelAuxN_spec {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ) (c : Fin r → ℤ) :
    let (cf, steps) := starPeelAuxN u k c
    (∀ l, cf l ≤ c l) ∧
    (∀ (l : Fin r) (w : Fin n → ℕ), w ∈ monomialBoxDecls n k → starDotN (u l) w = cf l →
      ¬ (∀ l', l' ≠ l → cf l' < starDotN (u l') w)) ∧
    steps.length = ∑ l : Fin r, (c l - cf l).toNat ∧
    (∀ (i : ℕ) (hi : i < steps.length),
      (steps[i]'hi).2.1 ∈ monomialBoxDecls n k ∧
      starDotN (u (steps[i]'hi).1) (steps[i]'hi).2.1 = (steps[i]'hi).2.2 ∧
      cf (steps[i]'hi).1 < (steps[i]'hi).2.2 ∧ (steps[i]'hi).2.2 ≤ c (steps[i]'hi).1 ∧
      (∀ l', cf l' < starDotN (u l') (steps[i]'hi).2.1) ∧
      (∀ (j : ℕ) (hj : j < steps.length), i < j →
        (steps[j]'hj).2.2 < starDotN (u (steps[j]'hj).1) (steps[i]'hi).2.1)) ∧
    (∀ (i j : ℕ) (hi : i < steps.length) (hj : j < steps.length), i < j →
      (steps[i]'hi).1 = (steps[j]'hj).1 → (steps[j]'hj).2.2 < (steps[i]'hi).2.2) ∧
    (∀ l cv, cf l < cv → cv ≤ c l →
      ∃ (i : ℕ) (hi : i < steps.length), (steps[i]'hi).1 = l ∧ (steps[i]'hi).2.2 = cv) := by
  rcases hopt : starPeelStepN u k c with _ | ⟨l₀, w⟩
  · rw [starPeelAuxN_none hopt]
    exact ⟨fun _ ↦ le_rfl, starPeelStepN_none hopt, by simp,
      fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h, fun _ _ h1 h2 ↦ by omega⟩
  · obtain ⟨hbox, hdot0, hdot_gt⟩ := starPeelStepN_some hopt
    let c' := Function.update c l₀ (c l₀ - 1)
    have _ := starPeelMeasureN_update_lt hopt
    obtain ⟨h1, h2, hlen, hstep, hdec, hcov⟩ := starPeelAuxN_spec u k c'
    rw [starPeelAuxN_some hopt]; dsimp only
    have hc'_le : ∀ l, c' l ≤ c l := fun l ↦ by
      by_cases hl : l = l₀ <;> [subst hl; skip] <;> simp [c', *]
    have hcf_le : ∀ l, (starPeelAuxN u k c').1 l ≤ c l := fun l ↦ (h1 l).trans (hc'_le l)
    have hlen' : ((l₀, w, c l₀) :: (starPeelAuxN u k c').2).length =
        ∑ l : Fin r, (c l - (starPeelAuxN u k c').1 l).toNat := by
      rw [List.length_cons, hlen, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.add_sum_erase Finset.univ
          (fun l ↦ (c l - (starPeelAuxN u k c').1 l).toNat) (Finset.mem_univ l₀)]
      have hterm₀ : (c' l₀ - (starPeelAuxN u k c').1 l₀).toNat + 1 =
          (c l₀ - (starPeelAuxN u k c').1 l₀).toNat := by
        have := h1 l₀; simp only [c', Function.update_self] at this ⊢; omega
      have hsum_eq : ∑ l ∈ Finset.univ.erase l₀, (c' l - (starPeelAuxN u k c').1 l).toNat =
          ∑ l ∈ Finset.univ.erase l₀, (c l - (starPeelAuxN u k c').1 l).toNat :=
        Finset.sum_congr rfl fun l hl ↦ by simp [c', (Finset.mem_erase.mp hl).1]
      omega
    refine ⟨hcf_le, h2, hlen', ?_, ?_, ?_⟩
    · intro i hi; rcases i with _ | i'
      · simp only [List.getElem_cons_zero]
        refine ⟨hbox, hdot0,
          by have := h1 l₀; simp only [c', Function.update_self] at this; omega,
          le_rfl, fun l' ↦ ?_, fun j hj hij ↦ ?_⟩
        · by_cases hl' : l' = l₀
          · subst hl'; have := h1 l'; simp only [c', Function.update_self] at this; omega
          · exact lt_of_le_of_lt (hcf_le l') (hdot_gt l' hl')
        · rcases j with _ | j'; · omega
          simp only [List.getElem_cons_succ]
          have hj' : j' < (starPeelAuxN u k c').2.length := Nat.succ_lt_succ_iff.mp hj
          obtain ⟨_, _, _, hcle, _, _⟩ := hstep j' hj'
          by_cases hl' : ((starPeelAuxN u k c').2[j']'hj').1 = l₀
          · rw [hl']; simp only [c', hl', Function.update_self] at hcle; rw [hdot0]; omega
          · have h_gt := hdot_gt ((starPeelAuxN u k c').2[j']'hj').1 hl'
            change ((starPeelAuxN u k c').2[j']'hj').2.2 ≤
              Function.update c l₀ (c l₀ - 1) ((starPeelAuxN u k c').2[j']'hj').1 at hcle
            rw [Function.update_of_ne hl'] at hcle
            dsimp only [c'] at hcle h_gt ⊢; omega
      · obtain ⟨hb, hd, hc1, hc2, hg, hj⟩ := hstep i' (Nat.succ_lt_succ_iff.mp hi)
        simp only [List.getElem_cons_succ]
        refine ⟨hb, hd, hc1, hc2.trans (hc'_le _), hg, fun j hj_lt hij ↦ ?_⟩
        rcases j with _ | j'; · omega
        exact hj j' (Nat.succ_lt_succ_iff.mp hj_lt) (Nat.succ_lt_succ_iff.mp hij)
    · intro i j hi hj hij heq
      rcases j with _ | j'; · omega
      rcases i with _ | i'
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
        obtain ⟨_, _, _, hcle, _, _⟩ := hstep j' (Nat.succ_lt_succ_iff.mp hj)
        rw [← heq] at hcle; simp only [c', Function.update_self] at hcle; omega
      · exact hdec i' j' (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hj)
          (Nat.succ_lt_succ_iff.mp hij) heq
    · intro l cv hcv1 hcv2
      by_cases hhit : l = l₀ ∧ cv = c l₀
      · exact ⟨0, Nat.zero_lt_succ _, hhit.1.symm, hhit.2.symm⟩
      · have hcv2' : cv ≤ c' l := by
          by_cases hl : l = l₀
          · subst hl; simp only [c', Function.update_self]; simp at hhit; omega
          · simp [c', hl, hcv2]
        obtain ⟨i', hi', hi1, hi2⟩ := hcov l cv hcv1 hcv2'
        exact ⟨i' + 1, Nat.succ_lt_succ hi', hi1, hi2⟩
termination_by starPeelMeasureN u k c

/-! ### Halting bound and tropical independence in `ℝ^n` -/

private lemma starPeelAuxN_halting_bound {n r : ℕ} {u : Fin r → Fin n → ℤ}
    (hinj : Function.Injective u)
    {e : Fin r → Fin n → ℤ} (he : ∀ j, ∑ i : Fin n, u j i * e j i = 1)
    (hneg : ∀ l, ∃ i, u l i < 0)
    {L E : ℕ} (hL : ∀ j, (∑ i : Fin n, (u j i).natAbs) < L)
    (hE : ∀ j i, (e j i).natAbs ≤ E) :
    ∃ (kMin C₀ C₁ : ℕ),
      ∀ {k : ℕ}, kMin ≤ k → ∀ {cf : Fin r → ℤ},
        (∀ j, cf j ≤ -(C₀ : ℤ)) →
        (∀ (j : Fin r) (w : Fin n → ℕ), w ∈ monomialBoxDecls n k → starDotN (u j) w = cf j →
          ¬ (∀ j', j' ≠ j → cf j' < starDotN (u j') w)) →
        ∀ l₀ : Fin r,
          cf l₀ ≤ (∑ i with u l₀ i < 0, (k : ℤ) * u l₀ i) + (C₁ : ℤ) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 1 + L * E := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = K * L + 1 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℕ, B₀ = 2 * L * L + 1 := ⟨_, rfl⟩
  obtain ⟨Npts, hNpts⟩ : ∃ Npts : ℕ, Npts = r * r * (2 * L * M + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = Npts * B₀ ^ n := ⟨_, rfl⟩
  refine ⟨2 * K + R + 1, (K + R) * L + M + 1, (K + R) * L + 1, ?_⟩
  intro k hk cf hcf_le hhalt l₀
  by_contra hgt_cf; push Not at hgt_cf
  let S : Fin r → ℤ := fun j ↦ ∑ i with u l₀ i < 0, u j i
  have hS_l₀_neg : S l₀ < 0 := by
    obtain ⟨i₀, hi₀⟩ := hneg l₀
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ u l₀ i < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    rw [show S l₀ = ∑ i ∈ Finset.univ.filter (fun i ↦ u l₀ i < 0), u l₀ i from rfl,
      ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i ↦ u l₀ i < 0)).erase i₀, u l₀ i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.le
    omega
  have hS_abs : ∀ j, (S j).natAbs < L := fun j ↦ by
    have habs : |S j| ≤ ∑ i : Fin n, ((u j i).natAbs : ℤ) := by
      calc |∑ i with u l₀ i < 0, u j i|
          ≤ ∑ i with u l₀ i < 0, |u j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, |u j i| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ abs_nonneg _
        _ = ∑ i : Fin n, ((u j i).natAbs : ℤ) :=
            Finset.sum_congr rfl fun i _ ↦ Int.abs_eq_natAbs (u j i)
    have hlt_z : ((S j).natAbs : ℤ) < (L : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact habs.trans_lt (by exact_mod_cast hL j)
    exact_mod_cast hlt_z
  have hv_ne : ∀ {j₁ j₂ : Fin r}, j₁ ≠ j₂ → S j₁ < 0 → S j₂ < 0 →
      ∃ i : Fin n, (-S j₁) * u j₂ i - (-S j₂) * u j₁ i ≠ 0 := by
    intro j₁ j₂ hne hs1 hs2
    by_contra hall; push Not at hall
    have heq_i : ∀ i, (-S j₁) * u j₂ i = (-S j₂) * u j₁ i := fun i ↦ sub_eq_zero.mp (hall i)
    have hdvd1 : (-S j₂) ∣ (-S j₁) := by
      refine ⟨∑ i : Fin n, u j₁ i * e j₂ i, ?_⟩
      calc -S j₁ = (-S j₁) * ∑ i : Fin n, u j₂ i * e j₂ i := by rw [he j₂, mul_one]
        _ = ∑ i : Fin n, ((-S j₁) * u j₂ i) * e j₂ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin n, ((-S j₂) * u j₁ i) * e j₂ i := by simp_rw [heq_i]
        _ = (-S j₂) * ∑ i : Fin n, u j₁ i * e j₂ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdvd2 : (-S j₁) ∣ (-S j₂) := by
      refine ⟨∑ i : Fin n, u j₂ i * e j₁ i, ?_⟩
      calc -S j₂ = (-S j₂) * ∑ i : Fin n, u j₁ i * e j₁ i := by rw [he j₁, mul_one]
        _ = ∑ i : Fin n, ((-S j₂) * u j₁ i) * e j₁ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin n, ((-S j₁) * u j₂ i) * e j₁ i := by simp_rw [heq_i]
        _ = (-S j₁) * ∑ i : Fin n, u j₂ i * e j₁ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hS_eq : -S j₁ = -S j₂ := by
      have hn : (-S j₁).natAbs = (-S j₂).natAbs :=
        Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd2) (Int.natAbs_dvd_natAbs.mpr hdvd1)
      have h1 : ((-S j₁).natAbs : ℤ) = -S j₁ := Int.ofNat_natAbs_of_nonneg (by omega)
      have h2 : ((-S j₂).natAbs : ℤ) = -S j₂ := Int.ofNat_natAbs_of_nonneg (by omega)
      omega
    have hu_eq : u j₁ = u j₂ := funext fun i ↦ by
      have hi := heq_i i; rw [hS_eq] at hi
      exact (mul_left_cancel₀ (by omega : -S j₂ ≠ 0) hi).symm
    exact hne (hinj hu_eq)
  let d : Fin n → ℤ := fun i ↦ (B₀ : ℤ) ^ (i : ℕ)
  let zOf : ℕ → Fin n → ℤ := fun s i ↦ (K : ℤ) + (s : ℤ) * d i
  let P : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ S p.1 < 0 ∧ S p.2 < 0
  let vPair : Fin r × Fin r → Fin n → ℤ := fun p i ↦ (-S p.1) * u p.2 i - (-S p.2) * u p.1 i
  let APair : Fin r × Fin r → ℤ := fun p ↦
    (∑ i : Fin n, vPair p i * (K : ℤ)) - ((-S p.1) * cf p.2 - (-S p.2) * cf p.1)
  let DPair : Fin r × Fin r → ℤ := fun p ↦ ∑ i : Fin n, vPair p i * d i
  have hB₀_pos : 1 ≤ B₀ := by omega
  have hDPair_ne : ∀ p ∈ P, DPair p ≠ 0 := fun p hp ↦ by
    obtain ⟨hne, hs1, hs2⟩ := (Finset.mem_filter.mp hp).2
    refine int_dot_pow_ne_zero hB₀_pos (hv_ne hne hs1 hs2) fun i ↦ ?_
    have h1 := hS_abs p.1
    have h2 := hS_abs p.2
    have hu1 : (u p.1 i).natAbs < L := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j : Fin n ↦ (u p.1 j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (hL p.1)
    have hu2 : (u p.2 i).natAbs < L := lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j : Fin n ↦ (u p.2 j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) (hL p.2)
    have htri : (vPair p i).natAbs ≤
        ((-S p.1) * u p.2 i).natAbs + ((-S p.2) * u p.1 i).natAbs := by
      simpa [vPair, sub_eq_add_neg] using
        Int.natAbs_add_le ((-S p.1) * u p.2 i) (-((-S p.2) * u p.1 i))
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_neg] at htri
    have hm1 : (S p.1).natAbs * (u p.2 i).natAbs ≤ L * L := Nat.mul_le_mul h1.le hu2.le
    have hm2 : (S p.2).natAbs * (u p.1 i).natAbs ≤ L * L := Nat.mul_le_mul h2.le hu1.le
    have hsum2 : L * L + L * L < B₀ := by rw [hB₀, two_mul, add_mul]; omega
    exact lt_of_le_of_lt (htri.trans (Nat.add_le_add hm1 hm2)) hsum2
  let bad : Finset ℕ := P.biUnion fun p ↦
    (Finset.range Npts).filter fun s : ℕ ↦ (APair p + DPair p * (s : ℤ)).natAbs ≤ L * M
  have hbad_lt : bad.card < (Finset.range Npts).card := by
    have hcard_P : P.card ≤ r * r := by
      calc P.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = r * r := by simp
    calc bad.card
        ≤ ∑ p ∈ P, ((Finset.range Npts).filter fun s : ℕ ↦
            (APair p + DPair p * (s : ℤ)).natAbs ≤ L * M).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, (2 * (L * M) + 1) :=
          Finset.sum_le_sum fun p hp ↦ card_filter_abs_linear_le (hDPair_ne p hp) Npts (L * M)
      _ = P.card * (2 * L * M + 1) := by simp [mul_assoc]
      _ ≤ (r * r) * (2 * L * M + 1) := Nat.mul_le_mul_right _ hcard_P
      _ < Npts := by omega
      _ = (Finset.range Npts).card := (Finset.card_range Npts).symm
  obtain ⟨s₀, hs₀_mem, hs₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hs₀_lt : s₀ < Npts := Finset.mem_range.mp hs₀_mem
  let z : Fin n → ℤ := zOf s₀
  have hz_bounds : ∀ i : Fin n, (K : ℤ) ≤ z i ∧ z i ≤ (K : ℤ) + (R : ℤ) := fun i ↦ by
    have hd_nonneg : 0 ≤ d i := pow_nonneg (Nat.cast_nonneg B₀) _
    have hd_le : d i ≤ (B₀ : ℤ) ^ n :=
      pow_le_pow_right₀ (by omega : 1 ≤ (B₀ : ℤ)) (Fin.is_lt i).le
    have hmul_le : (s₀ : ℤ) * d i ≤ (Npts : ℤ) * (B₀ : ℤ) ^ n :=
      mul_le_mul (by omega) hd_le hd_nonneg (Nat.cast_nonneg _)
    have hR_z : (R : ℤ) = (Npts : ℤ) * (B₀ : ℤ) ^ n := by rw [hR]; push_cast; rfl
    exact ⟨by dsimp only [z, zOf]; nlinarith, by dsimp only [z, zOf]; linarith⟩
  have hF_gt : ∀ {j₁ j₂ : Fin r}, j₁ ≠ j₂ → S j₁ < 0 → S j₂ < 0 →
      ((L * M : ℕ) : ℤ) <
        |(-S j₁) * ((∑ i : Fin n, u j₂ i * z i) - cf j₂) -
          (-S j₂) * ((∑ i : Fin n, u j₁ i * z i) - cf j₁)| := by
    intro j₁ j₂ hne hs1 hs2
    have hp : (j₁, j₂) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hs1, hs2⟩
    have hnot : ¬ (APair (j₁, j₂) + DPair (j₁, j₂) * (s₀ : ℤ)).natAbs ≤ L * M := fun hle ↦
      hs₀_not (Finset.mem_biUnion.mpr ⟨(j₁, j₂), hp, Finset.mem_filter.mpr ⟨hs₀_mem, hle⟩⟩)
    have hident : APair (j₁, j₂) + DPair (j₁, j₂) * (s₀ : ℤ) =
        (-S j₁) * ((∑ i : Fin n, u j₂ i * z i) - cf j₂) -
          (-S j₂) * ((∑ i : Fin n, u j₁ i * z i) - cf j₁) := by
      have hsum_eq : (∑ i : Fin n, vPair (j₁, j₂) i * (K : ℤ)) +
          (∑ i : Fin n, vPair (j₁, j₂) i * d i) * (s₀ : ℤ) =
          (-S j₁) * (∑ i : Fin n, u j₂ i * z i) -
            (-S j₂) * (∑ i : Fin n, u j₁ i * z i) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [vPair, z, zOf]; ring
      dsimp only [APair, DPair]
      linear_combination hsum_eq
    rw [← hident, Int.abs_eq_natAbs]
    exact_mod_cast not_le.mp hnot
  have hz_dot_ge : ∀ j : Fin r, -(((K + R) * L : ℕ) : ℤ) ≤ ∑ i : Fin n, u j i * z i := fun j ↦ by
    have habs : |∑ i : Fin n, u j i * z i| ≤ (((K + R) * L : ℕ) : ℤ) := by
      calc |∑ i : Fin n, u j i * z i|
          ≤ ∑ i : Fin n, |u j i * z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((u j i).natAbs : ℤ) * ((K + R : ℕ) : ℤ) := Finset.sum_le_sum fun i _ ↦ by
            have hzi_nn : 0 ≤ z i := le_trans (Nat.cast_nonneg K) (hz_bounds i).1
            rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg hzi_nn]
            exact mul_le_mul_of_nonneg_left (by push_cast; exact (hz_bounds i).2)
              (Nat.cast_nonneg _)
        _ = (∑ i : Fin n, ((u j i).natAbs : ℤ)) * ((K + R : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (L : ℤ) * ((K + R : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hL j).le) (Nat.cast_nonneg _)
        _ = (((K + R) * L : ℕ) : ℤ) := by push_cast; ring
    exact (abs_le.mp habs).1
  have hz_gap : ∀ j : Fin r, (M : ℤ) + 1 ≤ (∑ i : Fin n, u j i * z i) - cf j := fun j ↦ by
    have h1 := hz_dot_ge j
    have h2 := hcf_le j
    push_cast at h1 h2 ⊢
    linarith
  let spanK : ℝ := ((k - 2 * K - R : ℕ) : ℝ)
  have hspan_pos : 0 < spanK := by
    dsimp only [spanK]; exact_mod_cast (by omega : 0 < k - 2 * K - R)
  have hspan_z : ((k - 2 * K - R : ℕ) : ℤ) = (k : ℤ) - 2 * (K : ℤ) - (R : ℤ) := by omega
  have hspan_eq : spanK = (k : ℝ) - 2 * (K : ℝ) - (R : ℝ) := by
    dsimp only [spanK]; exact_mod_cast hspan_z
  let Nset : Finset (Fin r) := Finset.univ.filter fun j ↦ S j < 0
  have hl₀_mem : l₀ ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_l₀_neg⟩
  let τ : Fin r → ℝ := fun j ↦
    (((∑ i : Fin n, u j i * z i) - cf j : ℤ) : ℝ) / ((-S j : ℝ) * spanK)
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := Finset.exists_min_image Nset τ ⟨l₀, hl₀_mem⟩
  have hSjstar_neg : S jstar < 0 := (Finset.mem_filter.mp hjstar_mem).2
  have hnegSjstar_pos : (0 : ℝ) < -(S jstar : ℝ) := by
    have : (S jstar : ℝ) < 0 := by exact_mod_cast hSjstar_neg
    linarith
  have hτ_pos : 0 < τ jstar := by
    dsimp only [τ]
    refine div_pos ?_ (mul_pos hnegSjstar_pos hspan_pos)
    have hgap := hz_gap jstar
    exact_mod_cast (by omega : (0 : ℤ) < (∑ i : Fin n, u jstar i * z i) - cf jstar)
  have hτ_l₀_lt_one : τ l₀ < 1 := by
    dsimp only [τ]
    have hnegSl₀_pos : (0 : ℝ) < -(S l₀ : ℝ) := by
      have : (S l₀ : ℝ) < 0 := by exact_mod_cast hS_l₀_neg
      linarith
    rw [div_lt_one (mul_pos hnegSl₀_pos hspan_pos)]
    have hend_le : (∑ i : Fin n, u l₀ i * z i) + S l₀ * ((k - 2 * K - R : ℕ) : ℤ) ≤
        (∑ i with u l₀ i < 0, (k : ℤ) * u l₀ i) + (((K + R) * L : ℕ) : ℤ) := by
      have hsplit_z : (∑ i : Fin n, u l₀ i * z i) + S l₀ * ((k - 2 * K - R : ℕ) : ℤ) =
          (∑ i with u l₀ i < 0, (k : ℤ) * u l₀ i) +
            ∑ i : Fin n, (if u l₀ i < 0 then u l₀ i * (z i - (2 * (K : ℤ) + (R : ℤ)))
              else u l₀ i * z i) := by
        rw [hspan_z]
        dsimp only [S]
        rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h <;> ring
      rw [hsplit_z]; gcongr
      calc ∑ i : Fin n, (if u l₀ i < 0 then u l₀ i * (z i - (2 * (K : ℤ) + (R : ℤ)))
              else u l₀ i * z i)
          ≤ ∑ i : Fin n, ((u l₀ i).natAbs : ℤ) * ((K + R : ℕ) : ℤ) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hzi := hz_bounds i
              split_ifs with h
              · have hnat : ((u l₀ i).natAbs : ℤ) = -u l₀ i := Int.ofNat_natAbs_of_nonpos h.le
                rw [hnat]; push_cast; nlinarith
              · have h0 : 0 ≤ u l₀ i := not_lt.mp h
                have hnat : ((u l₀ i).natAbs : ℤ) = u l₀ i := Int.ofNat_natAbs_of_nonneg h0
                rw [hnat]; push_cast; nlinarith
        _ = (∑ i : Fin n, ((u l₀ i).natAbs : ℤ)) * ((K + R : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (L : ℤ) * ((K + R : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hL l₀).le) (Nat.cast_nonneg _)
        _ = (((K + R) * L : ℕ) : ℤ) := by push_cast; ring
    have hlt_z : (∑ i : Fin n, u l₀ i * z i) - cf l₀ < (-S l₀) * ((k - 2 * K - R : ℕ) : ℤ) := by
      have hgt' : (∑ i with u l₀ i < 0, (k : ℤ) * u l₀ i) + (((K + R) * L : ℕ) : ℤ) + 1 ≤
          cf l₀ := by push_cast at hgt_cf ⊢; linarith
      linarith
    have hlt_r : (((∑ i : Fin n, u l₀ i * z i) - cf l₀ : ℤ) : ℝ) <
        (((-S l₀) * ((k - 2 * K - R : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlt_z
    simpa [spanK] using hlt_r
  have hτ_lt_one : τ jstar < 1 := (hjstar_min l₀ hl₀_mem).trans_lt hτ_l₀_lt_one
  let x : Fin n → ℝ := fun i ↦ (z i : ℝ) + if u l₀ i < 0 then τ jstar * spanK else 0
  have hx_lo : ∀ i, (K : ℝ) ≤ x i := fun i ↦ by
    have hzi : (K : ℝ) ≤ (z i : ℝ) := by exact_mod_cast (hz_bounds i).1
    dsimp only [x]
    split_ifs <;> [nlinarith [mul_pos hτ_pos hspan_pos]; linarith]
  have hx_hi : ∀ i, x i ≤ (k : ℝ) - (K : ℝ) := fun i ↦ by
    have hzi : (z i : ℝ) ≤ (K : ℝ) + (R : ℝ) := by exact_mod_cast (hz_bounds i).2
    dsimp only [x]
    split_ifs
    · have hle : τ jstar * spanK ≤ spanK := mul_le_of_le_one_left hspan_pos.le hτ_lt_one.le
      linarith [hspan_eq]
    · have hk_ge : 2 * (K : ℝ) + (R : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : 2 * K + R ≤ k)
      linarith
  have hx_dot : ∀ j : Fin r, ∑ i : Fin n, (u j i : ℝ) * x i =
      (∑ i : Fin n, (u j i : ℝ) * (z i : ℝ)) + τ jstar * spanK * (S j : ℝ) := fun j ↦ by
    dsimp only [x, S]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.sum_filter]
    congr 1
    rw [← Finset.sum_mul, Int.cast_sum]
    ring
  have hx_eq : ∑ i : Fin n, (u jstar i : ℝ) * x i = (cf jstar : ℝ) := by
    rw [hx_dot jstar]
    dsimp only [τ]
    have hne_den : -(S jstar : ℝ) * spanK ≠ 0 := (mul_pos hnegSjstar_pos hspan_pos).ne'
    have hcalc : (((∑ i : Fin n, u jstar i * z i) - cf jstar : ℤ) : ℝ) /
        (-(S jstar : ℝ) * spanK) * spanK * (S jstar : ℝ) =
        -(((∑ i : Fin n, u jstar i * z i) - cf jstar : ℤ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne_den]
      ring
    rw [hcalc]
    push_cast; ring
  have hx_gt : ∀ j', j' ≠ jstar →
      (cf j' : ℝ) + ((K * L : ℕ) : ℝ) < ∑ i : Fin n, (u j' i : ℝ) * x i := fun j' hj' ↦ by
    rw [hx_dot j']
    rcases lt_or_ge (S j') 0 with hs_neg | hs_nonneg
    · have hj'_mem : j' ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_neg⟩
      have hτ_le : τ jstar ≤ τ j' := hjstar_min j' hj'_mem
      have hnegSj'_pos : (0 : ℝ) < -(S j' : ℝ) := by
        have : (S j' : ℝ) < 0 := by exact_mod_cast hs_neg
        linarith
      have hcross_nonneg : 0 ≤ -(S jstar : ℝ) *
          ((∑ i : Fin n, (u j' i : ℝ) * (z i : ℝ)) - (cf j' : ℝ)) -
          (-(S j' : ℝ)) * ((∑ i : Fin n, (u jstar i : ℝ) * (z i : ℝ)) - (cf jstar : ℝ)) := by
        dsimp only [τ] at hτ_le
        rw [div_le_div_iff₀ (mul_pos hnegSjstar_pos hspan_pos) (mul_pos hnegSj'_pos hspan_pos)]
          at hτ_le
        have h1 : (((∑ i : Fin n, u jstar i * z i) - cf jstar : ℤ) : ℝ) * (-(S j' : ℝ)) ≤
            (((∑ i : Fin n, u j' i * z i) - cf j' : ℤ) : ℝ) * (-(S jstar : ℝ)) := by
          nlinarith [hspan_pos]
        push_cast at h1; linarith
      let Δz : ℤ := (-S jstar) * ((∑ i : Fin n, u j' i * z i) - cf j') -
        (-S j') * ((∑ i : Fin n, u jstar i * z i) - cf jstar)
      have hΔ_nonneg : 0 ≤ Δz := by
        have hcr : (0 : ℝ) ≤ (Δz : ℝ) := by dsimp only [Δz]; push_cast; exact hcross_nonneg
        exact_mod_cast hcr
      have hΔ_gt : ((L * M : ℕ) : ℤ) < Δz := by
        have habs := hF_gt hj'.symm hSjstar_neg hs_neg
        rwa [abs_of_nonneg hΔ_nonneg] at habs
      have hval : (∑ i : Fin n, (u j' i : ℝ) * (z i : ℝ)) + τ jstar * spanK * (S j' : ℝ) -
          (cf j' : ℝ) = (Δz : ℝ) / (-(S jstar : ℝ)) := by
        dsimp only [τ, Δz]
        rw [eq_div_iff hnegSjstar_pos.ne']
        have hne_den : -(S jstar : ℝ) * spanK ≠ 0 := (mul_pos hnegSjstar_pos hspan_pos).ne'
        have hsub_term : (((∑ i : Fin n, u jstar i * z i) - cf jstar : ℤ) : ℝ) /
            (-(S jstar : ℝ) * spanK) * spanK * (S j' : ℝ) * (-(S jstar : ℝ)) =
            (((∑ i : Fin n, u jstar i * z i) - cf jstar : ℤ) : ℝ) * (S j' : ℝ) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne_den]
          ring
        push_cast at hsub_term ⊢
        linear_combination hsub_term
      have hS_lt_L : -(S jstar : ℝ) ≤ (L : ℝ) := by
        have h1 := (hS_abs jstar).le
        have h2 : ((-S jstar).natAbs : ℤ) = -S jstar :=
          Int.ofNat_natAbs_of_nonneg (by omega)
        rw [Int.natAbs_neg] at h2
        have hz_le : -S jstar ≤ (L : ℤ) := by omega
        exact_mod_cast hz_le
      have hquot : (M : ℝ) < (Δz : ℝ) / (-(S jstar : ℝ)) := by
        rw [lt_div_iff₀ hnegSjstar_pos]
        have hΔ_r : (L : ℝ) * (M : ℝ) < (Δz : ℝ) := by exact_mod_cast hΔ_gt
        have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      have hM_gt : ((K * L : ℕ) : ℝ) < (M : ℝ) := by rw [hM]; push_cast; linarith
      linarith
    · have hgap_r : (M : ℝ) + 1 ≤ (∑ i : Fin n, (u j' i : ℝ) * (z i : ℝ)) - (cf j' : ℝ) := by
        exact_mod_cast hz_gap j'
      have hnonneg : 0 ≤ τ jstar * spanK * (S j' : ℝ) :=
        mul_nonneg (mul_pos hτ_pos hspan_pos).le (by exact_mod_cast hs_nonneg)
      have hM_eq : (M : ℝ) = ((K * L : ℕ) : ℝ) + 1 := by rw [hM]; push_cast; ring
      linarith
  obtain ⟨w, hw_box, hw_eq, hw_gt⟩ :=
    round_real_to_box_lattice he (fun j ↦ (hL j).le) hE hK.symm.le hx_lo hx_hi hx_eq hx_gt
  exact hhalt jstar w hw_box hw_eq hw_gt

private lemma starPeelPointsN_indep {n r : ℕ} (u : Fin r → Fin n → ℤ) (k : ℕ) (c : Fin r → ℤ) :
    let steps := (starPeelAuxN u k c).2
    let pts : Finset (Fin n → ℕ) := (steps.map (·.2.1)).toFinset
    pts ⊆ monomialBoxDecls n k ∧
    pts.card = ∑ l : Fin r, (c l - (starPeelAuxN u k c).1 l).toNat ∧
    TropMonomialsIndepOn (starPrevariety 0 u) pts := by
  classical
  obtain ⟨hcf_le, _, hlen, hstep, hdec, hcov⟩ := starPeelAuxN_spec u k c
  let cf := (starPeelAuxN u k c).1
  let steps := (starPeelAuxN u k c).2
  let pts : Finset (Fin n → ℕ) := (steps.map (·.2.1)).toFinset
  have hsub : pts ⊆ monomialBoxDecls n k := fun α hα ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact (hstep i hi).1
  have hnodup : (steps.map (·.2.1)).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj_lt hget
    rw [List.length_map] at hj_lt
    have hi_lt := hij.trans hj_lt
    change (steps.map (·.2.1))[i]? = (steps.map (·.2.1))[j]? at hget
    rw [List.getElem?_eq_getElem (by simpa using hi_lt),
      List.getElem?_eq_getElem (by simpa using hj_lt), List.getElem_map, List.getElem_map,
      Option.some.injEq] at hget
    have h1 := (hstep j hj_lt).2.1
    have h2 := (hstep i hi_lt).2.2.2.2.2 j hj_lt hij
    dsimp only [steps] at hget
    rw [hget] at h2; omega
  have hcard : pts.card = ∑ l : Fin r, (c l - cf l).toNat := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  refine ⟨hsub, hcard, ?_⟩
  have hex_idx : ∀ α : pts, ∃ (i : ℕ) (hi : i < steps.length), (steps[i]'hi).2.1 = α.1 :=
    fun α ↦ by
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp (List.mem_toFinset.mp α.2)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      exact ⟨i, hi, hseq⟩
  let idxOf : pts → ℕ := fun α ↦ Classical.choose (hex_idx α)
  have hidx_lt : ∀ α, idxOf α < steps.length := fun α ↦ (Classical.choose_spec (hex_idx α)).1
  have hidx_eq : ∀ α, (steps[idxOf α]'(hidx_lt α)).2.1 = α.1 :=
    fun α ↦ (Classical.choose_spec (hex_idx α)).2
  have hsteps_inj : ∀ {i j : ℕ} (hi : i < steps.length) (hj : j < steps.length),
      (steps[i]'hi).2.1 = (steps[j]'hj).2.1 → i = j := by
    intro i j hi hj hweq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h1 := (hstep j hj).2.1
      have h2 := (hstep i hi).2.2.2.2.2 j hj hij
      dsimp only [steps] at hweq; rw [← hweq] at h1; omega
    · have h1 := (hstep i hi).2.1
      have h2 := (hstep j hj).2.2.2.2.2 i hi hji
      dsimp only [steps] at hweq; rw [hweq] at h1; omega
  let b : pts → ℝ := fun α ↦ (2 : ℝ) ^ (idxOf α)
  have hpt : ∀ α₀ : pts, ∃ v₀ ∈ starPrevariety 0 u,
      ∀ α : pts, α ≠ α₀ →
        ((b α₀ : WithTop ℝ) + tropEval v₀ (tropMonomial α₀.1)) <
          ((b α : WithTop ℝ) + tropEval v₀ (tropMonomial α.1)) := by
    intro α₀
    let i₀ := idxOf α₀
    have hi₀ := hidx_lt α₀
    let l := (steps[i₀]'hi₀).1
    let cv₀ := (steps[i₀]'hi₀).2.2
    have hsp₀ := hstep i₀ hi₀
    have hdot₀ : starDotN (u l) α₀.1 = cv₀ := by have h := hsp₀.2.1; rwa [hidx_eq α₀] at h
    have hcv₀_le : cv₀ ≤ c l := hsp₀.2.2.2.1
    let cmin : ℤ := cf l + 1
    have hmin_le : ∀ α : pts, cmin ≤ starDotN (u l) α.1 := fun α ↦ by
      have hg := (hstep (idxOf α) (hidx_lt α)).2.2.2.2.1 l
      rw [hidx_eq α] at hg; dsimp only [cmin, cf]; omega
    let mOf : pts → ℕ := fun α ↦ (starDotN (u l) α.1 - cmin).toNat
    have hmOf_eq : ∀ α : pts, (starDotN (u l) α.1 : ℝ) = (cmin : ℝ) + (mOf α : ℝ) := fun α ↦ by
      have h1 : ((mOf α : ℕ) : ℤ) = starDotN (u l) α.1 - cmin :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α))
      exact_mod_cast (by linarith : (starDotN (u l) α.1 : ℤ) = cmin + (mOf α : ℕ))
    let t : ℕ := mOf α₀
    have ht_eq : (cmin : ℤ) + t = cv₀ := by
      dsimp only [t, mOf]
      have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α₀))
      linarith [hdot₀]
    let N := pts.attach.sup mOf
    have hm_le_N : ∀ α : pts, mOf α ≤ N := fun α ↦ Finset.le_sup (f := mOf) (Finset.mem_attach _ α)
    have htN : t ≤ N := hm_le_N α₀
    let a : Fin (N + 1) → WithTop ℝ := fun m ↦
      (Finset.univ.filter fun α : pts ↦ mOf α = m.1).inf fun α ↦ (b α : WithTop ℝ)
    have hlevel : ∀ (m : ℕ) (hm_le : m ≤ t), ∃ (i_m : ℕ) (hm : i_m < steps.length) (α_m : pts),
        idxOf α_m = i_m ∧ (steps[i_m]'hm).1 = l ∧
        (steps[i_m]'hm).2.2 = cmin + m ∧ mOf α_m = m ∧
        a ⟨m, Nat.lt_succ_of_le (hm_le.trans htN)⟩ = (b α_m : WithTop ℝ) ∧
        (∀ α : pts, mOf α = m → i_m ≤ idxOf α) := by
      intro m hm_le
      have hcov1 : cf l < cmin + (m : ℤ) := by dsimp only [cmin]; omega
      have hcov2 : cmin + (m : ℤ) ≤ c l := by linarith [ht_eq, hcv₀_le]
      obtain ⟨i_m, hi_m, hml, hmcv⟩ := hcov l (cmin + m) hcov1 hcov2
      have hmem_pt : (steps[i_m]'hi_m).2.1 ∈ pts :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hi_m, rfl⟩)
      let α_m : pts := ⟨_, hmem_pt⟩
      have hidx_m : idxOf α_m = i_m := hsteps_inj (hidx_lt α_m) hi_m (hidx_eq α_m)
      have hmOf_m : mOf α_m = m := by
        have hdot_m := (hstep i_m hi_m).2.1
        change starDotN (u (steps[i_m]'hi_m).1) α_m.1 = (steps[i_m]'hi_m).2.2 at hdot_m
        rw [hml, hmcv] at hdot_m; dsimp only [mOf]; omega
      have hmin_idx : ∀ α : pts, mOf α = m → i_m ≤ idxOf α := fun α hαm ↦ by
        by_contra hlt; push Not at hlt
        have hlt_dot := (hstep (idxOf α) (hidx_lt α)).2.2.2.2.2 i_m hi_m hlt
        rw [hml, hmcv, hidx_eq α] at hlt_dot
        have hdot_α : starDotN (u l) α.1 = cmin + m := by
          dsimp only [mOf] at hαm
          have := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α)); omega
        dsimp only [cmin] at *; omega
      have ha_eq : a ⟨m, Nat.lt_succ_of_le (hm_le.trans htN)⟩ = (b α_m : WithTop ℝ) := by
        refine le_antisymm (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmOf_m⟩))
          (Finset.le_inf fun α hα ↦ ?_)
        rw [WithTop.coe_le_coe]
        have hle_i := hmin_idx α (Finset.mem_filter.mp hα).2
        rw [← hidx_m] at hle_i
        exact pow_le_pow_right₀ (by norm_num) hle_i
      exact ⟨i_m, hi_m, α_m, hidx_m, hml, hmcv, hmOf_m, ha_eq, hmin_idx⟩
    have hpos : ∀ j : Fin (N + 1), t + 1 ≤ j.1 → 0 < a j := fun j _ ↦ by
      dsimp only [a]
      rcases (Finset.univ.filter fun α : pts ↦ mOf α = j.1).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.inf_empty]; exact WithTop.coe_lt_top 0
      · rw [← Finset.inf'_eq_inf hne]
        exact (Finset.lt_inf'_iff hne).mpr fun α _ ↦
          WithTop.coe_pos.mpr (by dsimp only [b]; positivity)
    have hfin : ∀ i : Fin (N + 1), i.1 ≤ t → ∃ r₀ : ℝ, 0 < r₀ ∧ a i = (r₀ : WithTop ℝ) := by
      intro i hit
      obtain ⟨_, _, α_m, _, _, _, _, ha_eq, _⟩ := hlevel i.1 hit
      exact ⟨b α_m, by dsimp only [b]; positivity, by convert ha_eq⟩
    have hhalv : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (_hit : i ≤ t),
        a ⟨i, by omega⟩ + a ⟨i, by omega⟩ ≤ a ⟨i - 1, by omega⟩ := fun i _ hit ↦ by
      obtain ⟨i₁, hi₁, _, hidx₁, hl₁, hcv₁, _, ha₁, _⟩ := hlevel i hit
      obtain ⟨i₂, hi₂, _, hidx₂, hl₂, hcv₂, _, ha₂, _⟩ := hlevel (i - 1) (by omega)
      have hlt_idx : i₁ < i₂ := by
        by_contra hge; push Not at hge
        dsimp only [steps] at hcv₁ hcv₂
        rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := hdec i₂ i₁ hi₂ hi₁ hgt (hl₂.trans hl₁.symm); omega
      rw [ha₁, ha₂, ← WithTop.coe_add, WithTop.coe_le_coe]
      dsimp only [b]; rw [hidx₁, hidx₂, ← two_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hlt_idx
    obtain ⟨z, hz_nn, hstrict⟩ := concave_tail_halving_strict_min htN a hpos hfin hhalv
      ⟨t, by omega⟩ le_rfl
    refine ⟨fun j ↦ z * (u l j : ℝ), mem_starPrevariety.mpr
      ⟨l, mem_starRay.mpr ⟨z, hz_nn, funext fun j ↦ by simp⟩⟩, fun α hαne ↦ ?_⟩
    have hv_dot : ∀ β : pts,
        tropEval (fun j ↦ z * (u l j : ℝ)) (tropMonomial β.1) =
          (((cmin : ℝ) + (mOf β : ℝ)) * z : WithTop ℝ) := fun β ↦ by
      have hsum : ∑ j : Fin n, (β.1 j : ℝ) * (z * (u l j : ℝ)) = (starDotN (u l) β.1 : ℝ) * z := by
        rw [starDotN_real, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [tropEval_tropMonomial, hsum, hmOf_eq β]; rfl
    rw [hv_dot α₀, hv_dot α]
    obtain ⟨i_t, hi_t, _, hidx_t, hl_t, hcv_t, _, ha_t, hmin_t⟩ := hlevel t le_rfl
    have hi_t_eq : i_t = i₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdec i_t i₀ hi_t hi₀ hlt hl_t
        dsimp only [steps] at hcv_t; dsimp only [cv₀, steps] at ht_eq; omega
      · have := hdec i₀ i_t hi₀ hi_t hgt hl_t.symm
        dsimp only [steps] at hcv_t; dsimp only [cv₀, steps] at ht_eq; omega
    have hb_t : a ⟨t, by omega⟩ = (b α₀ : WithTop ℝ) := by
      rw [ha_t]; congr 1; simp only [b, hidx_t, hi_t_eq]; rfl
    by_cases hmt : mOf α = t
    · have hlt_idx : i₀ < idxOf α := by
        have hle := hi_t_eq ▸ hmin_t α hmt
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; dsimp only [i₀] at heq
          have hpt_eq : steps[idxOf α₀]? = steps[idxOf α]? :=
            congrArg (fun idx ↦ steps[idx]?) heq
          rw [List.getElem?_eq_getElem (hidx_lt α₀), List.getElem?_eq_getElem (hidx_lt α),
            Option.some.injEq] at hpt_eq
          have h21 := congrArg (·.2.1) hpt_eq
          rw [hidx_eq α₀, hidx_eq α] at h21
          exact hαne (Subtype.ext h21.symm)
        · exact hlt
      have hb_lt : b α₀ < b α := by dsimp only [b]; exact pow_lt_pow_right₀ (by norm_num) hlt_idx
      rw [hmt]
      simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith
    · have hne_fin : (⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ : Fin (N + 1)) ≠ ⟨t, by omega⟩ :=
        fun h ↦ hmt (congrArg Fin.val h)
      have hst : ((t : ℝ) * z : WithTop ℝ) + a ⟨t, by omega⟩ <
          ((mOf α : ℝ) * z : WithTop ℝ) + a ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ :=
        hstrict ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ hne_fin
      have ha_le_b : a ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ ≤ (b α : WithTop ℝ) :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ α, rfl⟩)
      have hlt_a := hst.trans_le (add_le_add_right ha_le_b _)
      rw [hb_t] at hlt_a
      simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt_a ⊢
      dsimp only [t] at hlt_a
      linarith
  choose v hv_mem hv_strict using hpt
  exact ⟨b, v, hv_mem, fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun α₀ α hne ↦
    hv_strict α₀ α hne⟩

/-! ### Main higher-dimensional star theorem (Section 4 Remark) -/

/-- For a star prevariety `starPrevariety a dirs ⊆ ℝ^n` spanned by pairwise distinct primitive
integer ray vectors `dirs` (`∀ l, (Finset.univ.gcd fun i ↦ (dirs l i).natAbs) = 1`), the box
tropical degree exists and equals
`starBound dirs = ∑ i, max (∑_{dirs l i > 0} dirs l i) (-∑_{dirs l i < 0} dirs l i)`. -/
theorem star_tropDegreeBox_higherDim {n m : ℕ} (a : Fin n → ℝ) (dirs : Fin m → Fin n → ℤ)
    (hinj : Function.Injective dirs)
    (hprim : ∀ l : Fin m, (Finset.univ.gcd fun i : Fin n ↦ (dirs l i).natAbs) = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (tropHilbertBox (starPrevariety a dirs) k : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
  classical
  have hup := tropHilbertBox_starPrevariety_le a dirs
  let flip : Fin n → Bool := fun j ↦
    decide ((∑ l with dirs l j < 0, (dirs l j).natAbs) <
      ∑ l with 0 < dirs l j, (dirs l j).natAbs)
  let dirs' : Fin m → Fin n → ℤ := fun l j ↦ if flip j then -dirs l j else dirs l j
  have hinj' : Function.Injective dirs' := fun l₁ l₂ heq ↦ hinj <| funext fun j ↦ by
    have h := congrFun heq j; dsimp only [dirs'] at h
    cases hf : flip j <;> simp only [hf, ↓reduceIte, Bool.false_eq_true] at h <;> linarith
  have hprim' : ∀ l : Fin m, (Finset.univ.gcd fun i : Fin n ↦ (dirs' l i).natAbs) = 1 := fun l ↦ by
    have heq : (fun i : Fin n ↦ (dirs' l i).natAbs) = fun i : Fin n ↦ (dirs l i).natAbs :=
      funext fun i ↦ by dsimp only [dirs']; cases flip i <;> simp
    rw [heq]; exact hprim l
  have hmax_j : ∀ j : Fin n,
      (∑ l with dirs' l j < 0, (dirs' l j).natAbs) =
        max (∑ l with 0 < dirs l j, (dirs l j).natAbs)
            (∑ l with dirs l j < 0, (dirs l j).natAbs) := fun j ↦ by
    dsimp only [dirs']
    by_cases hfl : flip j = true
    · have hlt : (∑ l with dirs l j < 0, (dirs l j).natAbs) <
          (∑ l with 0 < dirs l j, (dirs l j).natAbs) := by simpa [flip] using hfl
      have hs2 : (∑ l with -dirs l j < 0, (-dirs l j).natAbs) =
          ∑ l with 0 < dirs l j, (dirs l j).natAbs :=
        Finset.sum_congr (by ext l; simp) fun l _ ↦ by simp
      simp only [hfl, ↓reduceIte, hs2]
      exact (max_eq_left hlt.le).symm
    · have hle : (∑ l with 0 < dirs l j, (dirs l j).natAbs) ≤
          (∑ l with dirs l j < 0, (dirs l j).natAbs) := by simpa [flip] using hfl
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact (max_eq_right hle).symm
  let Sneg : Finset (Fin m) := Finset.univ.filter fun l ↦ ∃ i : Fin n, dirs' l i < 0
  let r := Fintype.card Sneg
  let eqv : Fin r ≃ Sneg := (Fintype.equivFin Sneg).symm
  let u : Fin r → Fin n → ℤ := fun l ↦ dirs' (eqv l).1
  have hinj_u : Function.Injective u := fun l₁ l₂ h ↦ eqv.injective (Subtype.ext (hinj' h))
  have hprim_u : ∀ l : Fin r, (Finset.univ.gcd fun i : Fin n ↦ (u l i).natAbs) = 1 :=
    fun l ↦ hprim' (eqv l).1
  have hneg_u : ∀ l : Fin r, ∃ i : Fin n, u l i < 0 :=
    fun l ↦ (Finset.mem_filter.mp (eqv l).2).2
  have hB_u : (∑ l : Fin r, ∑ i with u l i < 0, (u l i).natAbs) = starBound dirs := by
    have hpart : ∀ i : Fin n, (∑ l : Fin r, if u l i < 0 then (u l i).natAbs else 0) =
        ∑ l with dirs' l i < 0, (dirs' l i).natAbs := fun i ↦ by
      have hS : (∑ l with dirs' l i < 0, (dirs' l i).natAbs) =
          ∑ l ∈ Sneg, if dirs' l i < 0 then (dirs' l i).natAbs else 0 := by
        rw [Finset.sum_filter]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hlS ↦ by
          have hlS' : ¬ ∃ i : Fin n, dirs' l i < 0 := by
            simpa [Sneg] using hlS
          split_ifs with h
          · exact False.elim (hlS' ⟨i, h⟩)
          · rfl).symm
      rw [hS, ← Finset.sum_coe_sort Sneg]
      exact Fintype.sum_equiv eqv
        (fun l : Fin r ↦ if u l i < 0 then (u l i).natAbs else 0)
        (fun l : Sneg ↦ if dirs' l.1 i < 0 then (dirs' l.1 i).natAbs else 0)
        (fun _ ↦ rfl)
    calc (∑ l : Fin r, ∑ i with u l i < 0, (u l i).natAbs)
        = ∑ l : Fin r, ∑ i : Fin n, if u l i < 0 then (u l i).natAbs else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ i : Fin n, ∑ l : Fin r, if u l i < 0 then (u l i).natAbs else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ l with dirs' l i < 0, (dirs' l i).natAbs :=
          Finset.sum_congr rfl fun i _ ↦ hpart i
      _ = starBound dirs := by
          rw [starBound_def]
          exact Finset.sum_congr rfl fun i _ ↦ hmax_j i
  have hpre_sub : starPrevariety 0 u ⊆ starPrevariety 0 dirs' := by
    intro x hx
    obtain ⟨l, hl⟩ := mem_starPrevariety.mp hx
    exact mem_starPrevariety.mpr ⟨(eqv l).1, hl⟩
  choose e he using fun l : Fin r ↦ exists_int_dot_eq_one (hprim_u l)
  let L : ℕ := (Finset.univ.sup fun l : Fin r ↦ ∑ i : Fin n, (u l i).natAbs) + 1
  have hL_lt : ∀ l : Fin r, (∑ i : Fin n, (u l i).natAbs) < L := fun l ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun l : Fin r ↦ ∑ i : Fin n, (u l i).natAbs)
      (Finset.mem_univ l))
  let E : ℕ := Finset.univ.sup fun p : Fin r × Fin n ↦ (e p.1 p.2).natAbs
  have hE_le : ∀ j i, (e j i).natAbs ≤ E := fun j i ↦
    Finset.le_sup (f := fun p : Fin r × Fin n ↦ (e p.1 p.2).natAbs) (Finset.mem_univ (j, i))
  obtain ⟨kMin, C₀, C₁, hhalt_bnd⟩ :=
    starPeelAuxN_halting_bound hinj_u he hneg_u hL_lt hE_le
  let cInit : Fin r → ℤ := fun _ ↦ -(C₀ : ℤ)
  let D : ℕ := r * (C₀ + C₁)
  have hlow : ∀ k, kMin ≤ k →
      k * starBound dirs ≤ tropHilbertBox (starPrevariety a dirs) k + D := by
    intro k hk
    obtain ⟨hcf_le, hhalt, _⟩ := starPeelAuxN_spec u k cInit
    obtain ⟨hsub, hcard, hind⟩ := starPeelPointsN_indep u k cInit
    let cf := (starPeelAuxN u k cInit).1
    let pts : Finset (Fin n → ℕ) := ((starPeelAuxN u k cInit).2.map (·.2.1)).toFinset
    have hbnd : ∀ l₀ : Fin r,
        cf l₀ ≤ (∑ i with u l₀ i < 0, (k : ℤ) * u l₀ i) + (C₁ : ℤ) :=
      hhalt_bnd hk hcf_le hhalt
    have hcard_z : (pts.card : ℤ) = ∑ l : Fin r, (cInit l - cf l) := by
      rw [hcard]; push_cast
      exact Finset.sum_congr rfl fun l _ ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hcf_le l))
    have hpts_ge : (k : ℤ) * (starBound dirs : ℤ) ≤ (pts.card : ℤ) + (D : ℤ) := by
      rw [← hB_u, hcard_z]
      have hterm : ∀ l : Fin r,
          (k : ℤ) * ((∑ i with u l i < 0, (u l i).natAbs : ℕ) : ℤ) ≤
            (cInit l - cf l) + ((C₀ : ℤ) + (C₁ : ℤ)) := fun l ↦ by
        have hneg_sum : (∑ i with u l i < 0, (k : ℤ) * u l i) =
            -(k : ℤ) * ((∑ i with u l i < 0, (u l i).natAbs : ℕ) : ℤ) := by
          rw [← Finset.mul_sum]
          have hsum_abs : (∑ i with u l i < 0, u l i) =
              -((∑ i with u l i < 0, (u l i).natAbs : ℕ) : ℤ) := by
            rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i hi ↦ by
              have h := Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hi).2.le
              linarith
          rw [hsum_abs]; ring
        have hb : cf l ≤ -(k : ℤ) * ((∑ i with u l i < 0, (u l i).natAbs : ℕ) : ℤ) + (C₁ : ℤ) := by
          have hb0 := hbnd l; rwa [hneg_sum] at hb0
        have hc0_eq : cInit l = -(C₀ : ℤ) := rfl
        rw [hc0_eq]
        linarith
      have hsum_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
      have hconst_sum : (∑ _l : Fin r, ((C₀ : ℤ) + (C₁ : ℤ))) = (D : ℤ) := by
        dsimp only [D]; simp
      rw [hconst_sum] at hsum_le
      rw [Nat.cast_sum]
      exact hsum_le
    have h1 : k * starBound dirs ≤ pts.card + D := by exact_mod_cast hpts_ge
    have h2 : pts.card ≤ tropHilbertBox (starPrevariety 0 u) k := card_le_tropHilbertBox hsub hind
    have h3 : tropHilbertBox (starPrevariety 0 u) k ≤ tropHilbertBox (starPrevariety a dirs) k := by
      have hle := tropHilbertBox_mono_left hpre_sub k
      change tropHilbertBox (starPrevariety 0 u) k ≤
        tropHilbertBox (starPrevariety 0 (fun l j ↦ if flip j then -dirs l j else dirs l j))
          k at hle
      rwa [← coordReflect_image_starPrevariety flip dirs, tropHilbertBox_coordReflect,
        ← tropHilbertBox_translate (starPrevariety 0 dirs) a k,
        ← starPrevariety_eq_translate] at hle
    omega
  have hlo_t : Filter.Tendsto (fun k : ℕ ↦ (starBound dirs : ℝ) - (D : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
    have hdiv := tendsto_const_nhds (x := (D : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (starBound dirs : ℝ))).sub hdiv
  have hhi_t : Filter.Tendsto (fun k : ℕ ↦ (starBound dirs : ℝ) + (1 : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
    have hdiv := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (starBound dirs : ℝ))).add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 kMin)] with k hk
    have hk1 : (0 : ℝ) < k :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hk))
    have hk_low : ((k * starBound dirs : ℕ) : ℝ) ≤
        (tropHilbertBox (starPrevariety a dirs) k : ℝ) + D := by
      exact_mod_cast hlow k ((le_max_right _ _).trans hk)
    rw [Nat.cast_mul] at hk_low
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk1]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_up : (tropHilbertBox (starPrevariety a dirs) k : ℝ) ≤
        (k : ℝ) * (starBound dirs : ℝ) + 1 := by exact_mod_cast hup k
    rw [div_le_iff₀ hk1, add_mul, div_mul_cancel₀ _ hk1.ne']
    linarith

/-- For any primitive star `V = starPrevariety a dirs` in `ℝ^n`, `V` has box tropical degree
`starBound dirs` and `tropDegreeBoxReal V = starBound dirs`. -/
theorem tropDegreeBoxReal_starPrevariety_higherDim {n m : ℕ} (a : Fin n → ℝ)
    (dirs : Fin m → Fin n → ℤ) (hinj : Function.Injective dirs)
    (hprim : ∀ l : Fin m, (Finset.univ.gcd fun i : Fin n ↦ (dirs l i).natAbs) = 1) :
    HasTropDegreeBox (starPrevariety a dirs) (starBound dirs : ℝ) ∧
      tropDegreeBoxReal (starPrevariety a dirs) = (starBound dirs : ℝ) := by
  have h : HasTropDegreeBox (starPrevariety a dirs) (starBound dirs : ℝ) := by
    rw [hasTropDegreeBox_def]
    exact star_tropDegreeBox_higherDim a dirs hinj hprim
  exact ⟨h, tropDegreeBoxReal_eq_of_tendsto h⟩

end Papers.arxiv_2404_06440
