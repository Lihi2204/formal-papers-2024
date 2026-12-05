module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huicong Zhong, Xiaobing Feng, "An efficient
   implementation algorithm for quasi-Monte Carlo approximations of high-dimensional integrals",
   arXiv:2404.08867, https://arxiv.org/abs/2404.08867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08867.CoordinateTransform
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Improved Tensor-Grid QMC Lattice Rules

This module formalizes Section 3.1/3.2, Figure 3, and Figure 5 of Huicong Zhong and Xiaobing
Feng, *An efficient implementation algorithm for quasi-Monte Carlo approximations of
high-dimensional integrals* (`arXiv:2404.08867v1`, `paper3_v5b.tex`),
under standard Lean axioms.

## Source correspondence

- Section 3.2: `improvedQmcRule`, `korobovTensorGridPoint`,
  `korobovMissingCount`, `improvedKorobovRule`, `improvedKorobovRule_eq_improvedQmcRule`, and
  exact coincidence with `rankOneRule` when `n = a^d` (`improvedKorobovRule_pow_eq_rankOneRule`).
- Section 3.1 and Figure 3:
  non-constancy of `coordShiftVec` (`exists_coordShiftVec_ne_zero_of_not_dvd`,
  `exists_coordShiftVec_ne_zero_of_lt_of_not_dvd`, `coordShiftVec_rankOnePoint_eq_zero_forall_iff`)
  and Figure 3 constant-shift obstruction (`fig3_coordShiftVec_nonconstant_and_no_constant_shift`).
- Figure 5: `korobov2D_mem_image_of_lt_div` and `fig5_lattice_properties`.

## Formalization Notes

1. In Section 3.1, Figure 3,
   and Definition 3.3, the transformation `y_j = |A x_j + b(x_j)|` is called
   an affine coordinate transformation with `b ∈ ℝ^d`, whereas `b(x) = coordShiftVec n z x`
   depends non-trivially on `x_d` whenever neither `z_d ∣ n` nor `n ∣ z_d`
   (`exists_coordShiftVec_ne_zero_of_not_dvd`). In Figure 3 (`d = 2, n = 81, z = (1, 4)`),
   `coordShiftVec` vanishes at `j = 1` and equals `-(3 / 81 : ℝ) ≠ 0` at `j = 21`, so no constant
   shift `b : Fin 2 → ℝ` satisfies `A x_j + b = y_j` for all `0 ≤ j < 81`, and any constant shift
   `b` keeps `81` distinct last coordinates rather than collapsing onto the `21` levels of
   `canonicalGrid1D 81 ![1, 4] 1` (`fig3_coordShiftVec_nonconstant_and_no_constant_shift`).
2. See the companion errata note in `CoordinateTransform`.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_2404_08867

private lemma mul_add_div_left_imp (x y : ℕ) {z : ℕ} (hz : 0 < z) :
    (x * z + y) / z = x + y / z := by
  rw [mul_comm x z, Nat.mul_add_div hz]

private lemma ceil_div_eq_succ_imp {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    (n + b - 1) / b = (n - 1) / b + 1 := by
  have h : n + b - 1 = (n - 1) + b := by omega
  rw [h, Nat.add_div_right _ hb]

private lemma intFloor_nat_div_imp {m n : ℕ} (hn : 0 < n) :
    ⌊(m : ℝ) / (n : ℝ)⌋ = ((m / n : ℕ) : ℤ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hnR).mpr (by exact_mod_cast Nat.div_mul_le_self m n),
    (div_lt_iff₀ hnR).mpr ?_⟩
  have h1 := Nat.div_add_mod m n
  have h2 := Nat.mod_lt m hn
  have hlt : m < (m / n + 1) * n := by nlinarith
  exact_mod_cast hlt

private lemma korobovVec_pos_imp {d : ℕ} {a : ℤ} (ha : 1 ≤ a) (k : Fin d) :
    0 < korobovVec d a k := by simp only [korobovVec_apply]; positivity

/-- General improved QMC lattice rule over the `d`-dimensional tensor-product grid `∏ᵢ G i`
mapped back to `[0, 1]^d` via `y ↦ A⁻¹ (y - b)`. -/
noncomputable def improvedQmcRule {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (G : Fin d → Finset ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((∏ i : Fin d, (G i).card : ℕ) : ℝ)⁻¹ * ∑ y ∈ Fintype.piFinset G, f (A⁻¹ *ᵥ (y - b))

/-- Definitional unfolding of `improvedQmcRule`. -/
lemma improvedQmcRule_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (G : Fin d → Finset ℝ) (f : (Fin d → ℝ) → ℝ) :
    improvedQmcRule A b G f =
      ((∏ i : Fin d, (G i).card : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ Fintype.piFinset G, f (A⁻¹ *ᵥ (y - b)) := by rfl

/-- Indexed node of the canonical Korobov tensor-product grid `Γ_n^d`. -/
noncomputable def korobovTensorGridPoint {d : ℕ} (n : ℕ) (a : ℤ)
    (s : (i : Fin d) → Fin (gridCount n (korobovVec d a) i)) : Fin d → ℝ :=
  fun i ↦
    if (i : ℕ) + 1 < d then (s i : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)
    else (s i : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ)

/-- Coordinate evaluation of `korobovTensorGridPoint`. -/
@[simp, grind =]
lemma korobovTensorGridPoint_apply {d : ℕ} (n : ℕ) (a : ℤ)
    (s : (i : Fin d) → Fin (gridCount n (korobovVec d a) i)) (i : Fin d) :
    korobovTensorGridPoint n a s i =
      if (i : ℕ) + 1 < d then (s i : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)
      else (s i : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ) := by rfl

/-- Number `n* = (∏ᵢ n_i) - n` of added tensor-grid nodes for the Korobov lattice rule. -/
def korobovMissingCount (d n : ℕ) (a : ℤ) : ℕ :=
  (∏ i : Fin d, gridCount n (korobovVec d a) i) - n

/-- Definitional unfolding of `korobovMissingCount`. -/
lemma korobovMissingCount_def (d n : ℕ) (a : ℤ) :
    korobovMissingCount d n a = (∏ i : Fin d, gridCount n (korobovVec d a) i) - n := by rfl

/-- Improved Korobov QMC lattice rule `Q̂_{n, d}(f)` averaging over all `∏ᵢ n_i` tensor-grid
nodes pulled back by `y ↦ A⁻¹ (y - b)`. -/
noncomputable def improvedKorobovRule {d : ℕ} (n : ℕ) (a : ℤ) (b : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((∏ i : Fin d, gridCount n (korobovVec d a) i : ℕ) : ℝ)⁻¹ *
    ∑ s : ((i : Fin d) → Fin (gridCount n (korobovVec d a) i)),
      f (coordTransformInvMatrix (korobovVec d a) *ᵥ (korobovTensorGridPoint n a s - b))

/-- Definitional unfolding of `improvedKorobovRule`. -/
lemma improvedKorobovRule_def {d : ℕ} (n : ℕ) (a : ℤ) (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    improvedKorobovRule n a b f =
      ((∏ i : Fin d, gridCount n (korobovVec d a) i : ℕ) : ℝ)⁻¹ *
        ∑ s : ((i : Fin d) → Fin (gridCount n (korobovVec d a) i)),
          f (coordTransformInvMatrix (korobovVec d a) *ᵥ (korobovTensorGridPoint n a s - b)) := by
  rfl

/-- When `n = a^d` (`0 < d`, `1 ≤ a`), zero ghost points are needed (`n* = 0`) and the improved
Korobov rule with `b = 0` coincides identically with the standard rank-one Korobov rule. -/
theorem improvedKorobovRule_pow_eq_rankOneRule {d a : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (f : (Fin d → ℝ) → ℝ) :
    korobovMissingCount d (a ^ d) (a : ℤ) = 0 ∧
      improvedKorobovRule (a ^ d) (a : ℤ) 0 f =
        rankOneRule (a ^ d) (korobovVec d (a : ℤ)) f := by
  set n := a ^ d
  have hn : 0 < n := pow_pos ha d
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by omega
  have hgc_all : ∀ i : Fin d, gridCount n (korobovVec d (a : ℤ)) i = a := fun i ↦ by
    by_cases hi : (i : ℕ) + 1 < d
    · simpa using gridCount_korobov_of_lt n haZ hi
    · have hi_last : (i : ℕ) = d - 1 := by omega
      rw [gridCount_def, dite_eq_right]
      · simp only [korobovVec_apply, Int.natAbs_pow, Int.natAbs_natCast, hi_last]
        set P := a ^ (d - 1)
        have hP : 0 < P := pow_pos ha _
        have hn_eq : n = a * P := by dsimp [n, P]; rw [← pow_succ', Nat.sub_add_cancel hd]
        rw [ceil_div_eq_succ_imp hn hP, hn_eq]
        have h1 : a * P - 1 = (a - 1) * P + (P - 1) := by
          have : a * P = (a - 1) * P + P := by
            have : a = (a - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          omega
        rw [h1, mul_add_div_left_imp _ _ hP, Nat.div_eq_of_lt (by omega : P - 1 < P)]; omega
      · exact fun h ↦ False.elim (hi h)
  have hprod : (∏ i : Fin d, gridCount n (korobovVec d (a : ℤ)) i) = n := by simp [hgc_all, n]
  refine ⟨by simp [korobovMissingCount, hprod], ?_⟩
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hdvd : korobovVec d (a : ℤ) last ∣ (n : ℤ) := by
    simp only [korobovVec_apply, n, Nat.cast_pow, last]
    exact pow_dvd_pow (a : ℤ) (by omega : d - 1 ≤ d)
  have hz_pos := korobovVec_pos_imp (d := d) haZ
  have hex_idx : ∀ j : Fin n, ∃ s : ((i : Fin d) → Fin (gridCount n (korobovVec d (a : ℤ)) i)),
      korobovTensorGridPoint n (a : ℤ) s =
        transformedPoint n (korobovVec d (a : ℤ)) j.1 := fun j ↦ by
    have hmem := transformedPoint_mem_canonicalGrid1D hn hz_pos j.1
    have hcoord : ∀ i : Fin d, ∃ s : Fin (gridCount n (korobovVec d (a : ℤ)) i),
        (if (i : ℕ) + 1 < d then (s : ℝ) / ((a : ℤ) : ℝ) ^ ((i : ℕ) + 1)
          else (s : ℝ) * ((a : ℤ) : ℝ) ^ (d - 1) / (n : ℝ)) =
          transformedPoint n (korobovVec d (a : ℤ)) j.1 i := fun i ↦ by
      have hi_mem := hmem i
      rw [canonicalGrid1D_def] at hi_mem
      by_cases hi : (i : ℕ) + 1 < d
      · simp only [hi, ↓reduceDIte, Finset.mem_image, korobovVec_apply, Int.natAbs_pow,
          Int.natAbs_natCast] at hi_mem
        rcases hi_mem with ⟨s, hs, hs_eq⟩
        rw [Finset.mem_range] at hs
        rw [Nat.lcm_eq_right ⟨a, pow_succ a (i : ℕ)⟩] at hs_eq
        exact ⟨⟨s, hs⟩, by simp [hi, ← hs_eq]⟩
      · simp only [hi, ↓reduceDIte, Finset.mem_image, korobovVec_apply] at hi_mem
        rcases hi_mem with ⟨s, hs, hs_eq⟩
        rw [Finset.mem_range] at hs
        have hi_last : (i : ℕ) = d - 1 := by omega
        exact ⟨⟨s, hs⟩, by simp only [hi, ↓reduceIte]; rw [← hs_eq, hi_last]; push_cast; rfl⟩
    choose s hs using hcoord
    exact ⟨s, funext hs⟩
  choose idx hidx using hex_idx
  have hinj_idx : Function.Injective idx := fun j₁ j₂ h_eq ↦ by
    apply injective_transformedPoint_korobov hd hn haZ
    dsimp only
    rw [← hidx j₁, ← hidx j₂, h_eq]
  have hbij_idx : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_idx, by simp [hprod]⟩
  rw [improvedKorobovRule, rankOneRule_def, hprod]
  congr 1
  refine (Fintype.sum_bijective idx hbij_idx _ _ fun j ↦ ?_).symm
  rw [sub_zero, hidx j, (transformedPoint_korobov_eq_no_abs hn haZ j.1).2,
    coordShiftVec_eq_zero_of_dvd hd hn (hz_pos last) hdvd j.1, add_zero,
    Matrix.mulVec_mulVec, coordTransformInvMatrix_mul (fun i ↦ (hz_pos i).ne'), Matrix.one_mulVec]

/-- In any 2D Korobov lattice `(1, a)` (`1 ≤ a`, `0 < n`), every grid point `(s_0, s_1)` with
`s_1 < n / a` is realized by `transformedPoint n ![1, a] j` for some `j < n`; hence every missing
point lies on the top row `s_1 = n / a`. -/
theorem korobov2D_mem_image_of_lt_div {n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a)
    (s : (i : Fin 2) → Fin (gridCount n (korobovVec 2 (a : ℤ)) i)) (hs1 : (s 1 : ℕ) < n / a) :
    korobovTensorGridPoint n (a : ℤ) s ∈
      (Finset.range n).image (transformedPoint n (korobovVec 2 (a : ℤ))) := by
  have hs0 : (s 0 : ℕ) < a := by
    have hgc0 := gridCount_korobov_of_lt n (a := (a : ℤ)) (by omega) (i := (0 : Fin 2)) (by decide)
    simpa [hgc0] using (s 0).2
  let u := (a - ((s 0 : ℕ) * n) % a) % a
  have hu_lt : u < a := Nat.mod_lt _ ha
  have hdvd : a ∣ (s 0 : ℕ) * n + (s 1 : ℕ) * a + u := by
    have hmod_lt : ((s 0 : ℕ) * n) % a < a := Nat.mod_lt _ ha
    have h1 := Nat.div_add_mod ((s 0 : ℕ) * n) a
    by_cases h0 : ((s 0 : ℕ) * n) % a = 0
    · have hu0 : u = 0 := by simp [u, h0]
      exact ⟨((s 0 : ℕ) * n) / a + (s 1 : ℕ), by rw [hu0]; nlinarith⟩
    · have hu_eq : u = a - ((s 0 : ℕ) * n) % a := Nat.mod_eq_of_lt (by omega)
      have hsum : ((s 0 : ℕ) * n) % a + u = a := by rw [hu_eq]; omega
      exact ⟨((s 0 : ℕ) * n) / a + (s 1 : ℕ) + 1, by nlinarith⟩
  let r := (s 1 : ℕ) * a + u
  have hr_lt : r < n := by
    have hmul : ((s 1 : ℕ) + 1) * a ≤ n :=
      le_trans (Nat.mul_le_mul_right a hs1) (Nat.div_mul_le_self n a)
    dsimp [r]; nlinarith
  have hr_div : r / a = (s 1 : ℕ) := by
    dsimp [r]; rw [mul_add_div_left_imp _ _ ha, Nat.div_eq_of_lt hu_lt, add_zero]
  rcases hdvd with ⟨j, hj_eq⟩
  have hja : j * a = (s 0 : ℕ) * n + r := by dsimp [r]; nlinarith
  have hj_lt : j < n := (Nat.mul_lt_mul_right ha).mp (by
    have : (s 0 : ℕ) + 1 ≤ a := hs0; nlinarith)
  have hja_div : (j * a) / n = (s 0 : ℕ) := by
    rw [hja, mul_add_div_left_imp _ _ hn, Nat.div_eq_of_lt hr_lt, add_zero]
  have hja_mod : (j * a) % n = r := by
    have hdm : ((j * a) / n) * n + (j * a) % n = j * a := by
      rw [mul_comm]; exact Nat.div_add_mod (j * a) n
    rw [hja_div] at hdm; omega
  rw [Finset.mem_image]
  refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
  have hz_pos := korobovVec_pos_imp (d := 2) (a := (a : ℤ)) (by omega)
  ext i; fin_cases i
  · change transformedPoint n (korobovVec 2 (a : ℤ)) j 0 = korobovTensorGridPoint n (a : ℤ) s 0
    rw [transformedPoint_korobov_of_lt hn (by omega) j (by decide)]
    have hf1 : ⌊(j : ℝ) * ((a : ℤ) : ℝ) ^ (0 + 1) / (n : ℝ)⌋ = ((s 0 : ℕ) : ℤ) := by
      rw [pow_one, Int.cast_natCast, ← Nat.cast_mul, intFloor_nat_div_imp hn, hja_div]
    have hf0 : ⌊(j : ℝ) * ((a : ℤ) : ℝ) ^ 0 / (n : ℝ)⌋ = 0 := by
      rw [pow_zero, mul_one, intFloor_nat_div_imp hn, Nat.div_eq_of_lt hj_lt]; rfl
    simp only [korobovTensorGridPoint, Fin.val_zero, show (0 : ℕ) + 1 < 2 by decide, ↓reduceIte]
    rw [hf1, hf0]; simp
  · change transformedPoint n (korobovVec 2 (a : ℤ)) j 1 = korobovTensorGridPoint n (a : ℤ) s 1
    rw [(transformedPoint_last_eq hn (i := 1) rfl (hz_pos 1) j).2]
    have htoNat : (korobovVec 2 (a : ℤ) 1).toNat = a := by simp [korobovVec_apply]
    rw [htoNat, hja_mod, hr_div]
    simp only [korobovTensorGridPoint, Fin.val_one, show ¬ ((1 : ℕ) + 1 < 2) by decide,
      ↓reduceIte, korobovVec_apply]
    push_cast; ring

/-- Concrete 2D improved-grid instance (`d = 2, n = 81, z = (1, 7)`): axis counts `(7, 12)`,
`korobovMissingCount 2 81 7 = 3`, and every missing node of the `7 × 12` grid lies on the top row
`s_1 = 11` (`y_1 = 77 / 81`). -/
theorem fig5_lattice_properties :
    gridCount 81 (korobovVec 2 7) 0 = 7 ∧ gridCount 81 (korobovVec 2 7) 1 = 12 ∧
      korobovMissingCount 2 81 7 = 3 ∧
      ∀ s : (i : Fin 2) → Fin (gridCount 81 (korobovVec 2 7) i),
        korobovTensorGridPoint 81 7 s ∉
            (Finset.range 81).image (transformedPoint 81 (korobovVec 2 7)) →
          (s 1 : ℕ) = 11 ∧ korobovTensorGridPoint 81 7 s 1 = 77 / 81 := by
  have hgc0 : gridCount 81 (korobovVec 2 7) 0 = 7 :=
    gridCount_korobov_of_lt 81 (a := 7) (by decide) (i := 0) (by decide)
  have hgc1 : gridCount 81 (korobovVec 2 7) 1 = 12 := by
    rw [gridCount_def, dite_eq_right]; · simp [korobovVec_apply]
    · decide
  have hmiss : korobovMissingCount 2 81 7 = 3 := by
    simp [korobovMissingCount, Fin.prod_univ_two, hgc0, hgc1]
  refine ⟨hgc0, hgc1, hmiss, fun s hs_notmem ↦ ?_⟩
  have hge : 11 ≤ (s 1 : ℕ) := by
    by_contra hlt
    exact hs_notmem (korobov2D_mem_image_of_lt_div (n := 81) (a := 7)
      (by decide) (by decide) s (Nat.lt_of_not_ge hlt))
  have hs1_eq : (s 1 : ℕ) = 11 := by have := (s 1).2; omega
  refine ⟨hs1_eq, ?_⟩
  simp only [korobovTensorGridPoint, Fin.val_one, show ¬ ((1 : ℕ) + 1 < 2) by decide,
    ↓reduceIte, hs1_eq]
  norm_num

/-- For any positive `n` and `1 ≤ a`, `improvedKorobovRule n a b f` coincides identically with the
general improved QMC rule `improvedQmcRule` applied to the Korobov coordinate matrix
`coordTransformMatrix (korobovVec d a)` and the canonical product grid
`canonicalGrid1D n (korobovVec d a)`. -/
theorem improvedKorobovRule_eq_improvedQmcRule {d n : ℕ} (hn : 0 < n) {a : ℤ} (ha : 1 ≤ a)
    (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    improvedKorobovRule n a b f =
      improvedQmcRule (coordTransformMatrix (korobovVec d a)) b
        (canonicalGrid1D n (korobovVec d a)) f := by
  set z := korobovVec d a
  have hz_pos : ∀ k : Fin d, 0 < z k := korobovVec_pos_imp ha
  have hz_ne : ∀ k : Fin d, z k ≠ 0 := fun k ↦ (hz_pos k).ne'
  have hinv : (coordTransformMatrix z)⁻¹ = coordTransformInvMatrix z :=
    inv_coordTransformMatrix hz_ne
  have hcard : (∏ i : Fin d, (canonicalGrid1D n z i).card) = ∏ i : Fin d, gridCount n z i :=
    Finset.prod_congr rfl fun i _ ↦ card_canonicalGrid1D hn hz_pos i
  have hA_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < a)
  have hAR : (a.natAbs : ℝ) = (a : ℝ) :=
    (Int.cast_natCast a.natAbs).symm.trans (congrArg Int.cast (Int.natAbs_of_nonneg (by omega)))
  rw [improvedKorobovRule_def, improvedQmcRule_def, hinv, hcard]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ korobovTensorGridPoint n a s) ?_ ?_ ?_ ?_
  · intro s _
    rw [Fintype.mem_piFinset]
    intro i
    rw [korobovTensorGridPoint_apply, canonicalGrid1D_def]
    by_cases hi : (i : ℕ) + 1 < d
    · simp only [hi, ↓reduceIte, ↓reduceDIte, Finset.mem_image, Finset.mem_range]
      refine ⟨(s i).1, (s i).2, ?_⟩
      simp only [z, korobovVec_apply, Int.natAbs_pow]
      rw [Nat.lcm_eq_right ⟨a.natAbs, pow_succ a.natAbs (i : ℕ)⟩]
      push_cast
      rw [hAR]
    · have hi_last : (i : ℕ) = d - 1 := by omega
      simp only [hi, ↓reduceIte, ↓reduceDIte, Finset.mem_image, Finset.mem_range]
      refine ⟨(s i).1, (s i).2, ?_⟩
      simp only [z, korobovVec_apply, hi_last]
      push_cast
      rfl
  · intro s₁ _ s₂ _ h_eq
    ext i
    have hc := congr_fun h_eq i
    simp only [korobovTensorGridPoint_apply] at hc
    split_ifs at hc with hi
    · exact Nat.cast_injective ((div_left_inj₀ (pow_ne_zero _ hA_pos.ne')).mp hc)
    · have hfac : (a : ℝ) ^ (d - 1) / (n : ℝ) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hA_pos.ne') (Nat.cast_ne_zero.mpr hn.ne')
      have hc' : ((s₁ i : ℕ) : ℝ) * ((a : ℝ) ^ (d - 1) / (n : ℝ)) =
          ((s₂ i : ℕ) : ℝ) * ((a : ℝ) ^ (d - 1) / (n : ℝ)) := by
        simpa only [mul_div_assoc] using hc
      exact Nat.cast_injective (mul_right_cancel₀ hfac hc')
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    have hcoord : ∀ i : Fin d, ∃ s : Fin (gridCount n z i),
        (if (i : ℕ) + 1 < d then (s : ℝ) / (a : ℝ) ^ ((i : ℕ) + 1)
          else (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ)) = y i := fun i ↦ by
      have hyi := hy i
      rw [canonicalGrid1D_def] at hyi
      by_cases hi : (i : ℕ) + 1 < d
      · simp only [hi, ↓reduceDIte, Finset.mem_image, Finset.mem_range, z, korobovVec_apply,
          Int.natAbs_pow] at hyi
        rcases hyi with ⟨k, hk, hk_eq⟩
        rw [Nat.lcm_eq_right ⟨a.natAbs, pow_succ a.natAbs (i : ℕ)⟩] at hk_eq
        refine ⟨⟨k, hk⟩, ?_⟩
        simp only [hi, ↓reduceIte]
        rw [← hk_eq]
        push_cast
        rw [hAR]
      · have hi_last : (i : ℕ) = d - 1 := by omega
        simp only [hi, ↓reduceDIte, Finset.mem_image, Finset.mem_range, z,
          korobovVec_apply] at hyi
        rcases hyi with ⟨k, hk, hk_eq⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        simp only [hi, ↓reduceIte]
        rw [← hk_eq, hi_last]
        push_cast
        rfl
    choose s hs using hcoord
    exact ⟨s, Finset.mem_univ s, funext hs⟩
  · intro s _
    rfl

private lemma coordShiftVec_rankOnePoint_last {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {z : Fin d → ℤ} (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) (j : ℕ) :
    let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    let b : ℕ := (z last).toNat
    coordShiftVec n z (rankOnePoint n z j) last =
      -Int.fract ((((j * b) % n : ℕ) : ℝ) / (b : ℝ)) * ((b : ℝ) / (n : ℝ)) := by
  intro last b
  have hb_pos : 0 < b := Int.pos_iff_toNat_pos.mp hzd
  have hbR : (b : ℝ) = (z last : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hzd.le : (b : ℤ) = z last)
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hbR_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hnotlt : ¬ (last : ℕ) + 1 < d := by dsimp [last]; omega
  rw [coordShiftVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
    rankOnePoint_apply, ← hbR]
  have hfract : Int.fract ((j : ℝ) * (b : ℝ) / (n : ℝ)) =
      (((j * b) % n : ℕ) : ℝ) / (n : ℝ) := by
    rw [Int.fract, ← Nat.cast_mul, intFloor_nat_div_imp hn, Int.cast_natCast]
    have hdm :
        (n : ℝ) * (((j * b) / n : ℕ) : ℝ) + (((j * b) % n : ℕ) : ℝ) =
          ((j * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_add_mod (j * b) n
    field_simp [hnR_ne]
    linarith
  have hmul :
      (n : ℝ) * ((((j * b) % n : ℕ) : ℝ) / (n : ℝ)) / (b : ℝ) =
        (((j * b) % n : ℕ) : ℝ) / (b : ℝ) := by
    field_simp [hnR_ne, hbR_ne]
  rw [hfract, hmul]

/-- Whenever neither `z_{d-1} ∣ n` nor `n ∣ z_{d-1}` (with `0 < d`, `0 < n`, `0 < z_{d-1}`),
`coordShiftVec` vanishes at `j = 0` and is nonzero at some `j < n` (`j = n / z_{d-1} + 1` when
`z_{d-1} < n`, and `j = 1` when `n < z_{d-1}`). -/
theorem exists_coordShiftVec_ne_zero_of_not_dvd {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {z : Fin d → ℤ} (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (hndvd : ¬ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∣ (n : ℤ))
    (hndvd' : ¬ (n : ℤ) ∣ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    coordShiftVec n z (rankOnePoint n z 0) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0 ∧
      ∃ j < n,
        coordShiftVec n z (rankOnePoint n z j) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≠ 0 := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have h0 : coordShiftVec n z (rankOnePoint n z 0) last = 0 := by
    rw [coordShiftVec_rankOnePoint_last hd hn hzd 0]
    simp
  refine ⟨h0, ?_⟩
  set b : ℕ := (z last).toNat
  have hb_pos : 0 < b := Int.pos_iff_toNat_pos.mp hzd
  have hbZ : (b : ℤ) = z last := Int.toNat_of_nonneg hzd.le
  have hnb : ¬ b ∣ n := fun h ↦ hndvd (hbZ ▸ Int.natCast_dvd_natCast.mpr h)
  have hbn : ¬ n ∣ b := fun h ↦ hndvd' (hbZ ▸ Int.natCast_dvd_natCast.mpr h)
  have hne : b ≠ n := fun h ↦ hnb (h ▸ dvd_refl n)
  have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonzero : ∀ j : ℕ, 0 < (j * b) % n → (j * b) % n < b →
      coordShiftVec n z (rankOnePoint n z j) last ≠ 0 := fun j hr_pos hr_lt ↦ by
    rw [coordShiftVec_rankOnePoint_last hd hn hzd j]
    set r := (j * b) % n
    have hlo : (0 : ℝ) ≤ (r : ℝ) / (b : ℝ) := by positivity
    have hhi : (r : ℝ) / (b : ℝ) < 1 := (div_lt_one hbR_pos).mpr (Nat.cast_lt.mpr hr_lt)
    have hfl : ⌊(r : ℝ) / (b : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract ((r : ℝ) / (b : ℝ)) = (r : ℝ) / (b : ℝ) := by
      rw [Int.fract, hfl]
      simp
    rw [hfr]
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hrR hbR_pos.ne'))
      (div_ne_zero hbR_pos.ne' hnR_pos.ne')
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb1 : 2 ≤ b := by
      by_contra hb_le
      have hb_eq : b = 1 := by omega
      exact hnb (hb_eq ▸ one_dvd n)
    have hmod_pos : 0 < n % b := Nat.pos_of_ne_zero (fun h ↦ hnb (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : n % b < b := Nat.mod_lt n hb_pos
    set j := n / b + 1
    have hdm : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have hj_lt : j < n := by
      have hmul_le : 2 * (n / b) ≤ b * (n / b) := Nat.mul_le_mul_right _ hb1
      omega
    have hj_mul : j * b = n + (b - n % b) := by
      have h1 : j * b = b * (n / b) + b := by dsimp [j]; ring
      omega
    have hrem : (j * b) % n = b - n % b := by
      rw [hj_mul, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨j, hj_lt, hnonzero j (by rw [hrem]; omega) (by rw [hrem]; omega)⟩
  · have hn1 : 1 < n := by
      by_contra hn_le
      have hn_eq : n = 1 := by omega
      exact hbn (hn_eq ▸ one_dvd b)
    have hmod_pos : 0 < b % n := Nat.pos_of_ne_zero (fun h ↦ hbn (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : b % n < n := Nat.mod_lt b hn
    have hrem : (1 * b) % n = b % n := by simp
    exact ⟨1, hn1, hnonzero 1 (by rw [hrem]; exact hmod_pos) (by rw [hrem]; omega)⟩

/-- Specialization of `exists_coordShiftVec_ne_zero_of_not_dvd` when `0 < z_{d-1} < n` and
`¬ z_{d-1} ∣ n`. -/
theorem exists_coordShiftVec_ne_zero_of_lt_of_not_dvd {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {z : Fin d → ℤ} (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (hzn : z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ < (n : ℤ))
    (hndvd : ¬ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∣ (n : ℤ)) :
    coordShiftVec n z (rankOnePoint n z 0) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0 ∧
      ∃ j < n,
        coordShiftVec n z (rankOnePoint n z j) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≠ 0 :=
  exists_coordShiftVec_ne_zero_of_not_dvd hd hn hzd hndvd fun h ↦ by
    have := Int.le_of_dvd hzd h
    omega

/-- Exact divisibility characterization of when `coordShiftVec` vanishes on all `n` rank-one
lattice points `0 ≤ j < n`: this holds if and only if `z_{d-1} ∣ n` or `n ∣ z_{d-1}`. -/
theorem coordShiftVec_rankOnePoint_eq_zero_forall_iff {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {z : Fin d → ℤ} (hzd : 0 < z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (∀ j < n, coordShiftVec n z (rankOnePoint n z j) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ = 0) ↔
      z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∣ (n : ℤ) ∨
        (n : ℤ) ∣ z ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  constructor
  · intro hall
    by_contra hnot
    rw [not_or] at hnot
    rcases exists_coordShiftVec_ne_zero_of_not_dvd hd hn hzd hnot.1 hnot.2 with
      ⟨_, j, hj, hj_ne⟩
    exact hj_ne (hall j hj)
  · rintro (hdvd | hdvd') j _
    · exact congr_fun (coordShiftVec_eq_zero_of_dvd hd hn hzd hdvd j) last
    · have hbn : n ∣ (z last).toNat := by
        have hbZ : ((z last).toNat : ℤ) = z last := Int.toNat_of_nonneg hzd.le
        exact Int.natCast_dvd_natCast.mp (hbZ.symm ▸ hdvd')
      have hmod : (j * (z last).toNat) % n = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hbn j)
      rw [coordShiftVec_rankOnePoint_last hd hn hzd j, hmod]
      simp

/-- Concrete Figure 3 (`\label{fig.3}`, `d = 2, n = 81, z = (1, 4)`) non-constant
shift and constant-shift pullback obstruction: `coordShiftVec` vanishes at `j = 1` and equals
`-(3 / 81 : ℝ) ≠ 0` at `j = 21`; consequently no constant shift `b : Fin 2 → ℝ` satisfies
`A x_j + b = y_j` for all `0 ≤ j < 81`, and any constant shift `b` leaves `81` distinct second
coordinates rather than collapsing onto the `gridCount 81 ![1, 4] 1 = 21` levels. -/
theorem fig3_coordShiftVec_nonconstant_and_no_constant_shift :
    coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 1) 1 = 0 ∧
      coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 21) 1 = -(3 / 81 : ℝ) ∧
      coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 21) 1 ≠ 0 ∧
      (∀ b : Fin 2 → ℝ, ∃ j ∈ Finset.range 81,
        coordTransformMatrix ![1, 4] *ᵥ rankOnePoint 81 ![1, 4] j + b ≠
          transformedPoint 81 ![1, 4] j) ∧
      (∀ b : Fin 2 → ℝ,
        ((Finset.range 81).image fun j ↦
          (coordTransformMatrix ![1, 4] *ᵥ rankOnePoint 81 ![1, 4] j + b) 1).card = 81) ∧
      gridCount 81 ![1, 4] 1 = 21 := by
  have hz1 : ((![1, 4] : Fin 2 → ℤ) 1).toNat = 4 := by decide
  have h1 : coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 1) 1 = 0 := by
    have hcs : coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 1) 1 =
        -Int.fract ((((1 * 4) % 81 : ℕ) : ℝ) / (4 : ℝ)) * ((4 : ℝ) / (81 : ℝ)) := by
      simpa [hz1] using coordShiftVec_rankOnePoint_last (d := 2) (n := 81) (by decide) (by decide)
        (z := ![1, 4]) (by decide) 1
    rw [hcs]
    norm_num
  have h21 : coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 21) 1 = -(3 / 81 : ℝ) := by
    have hcs : coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 21) 1 =
        -Int.fract ((((21 * 4) % 81 : ℕ) : ℝ) / (4 : ℝ)) * ((4 : ℝ) / (81 : ℝ)) := by
      simpa [hz1] using coordShiftVec_rankOnePoint_last (d := 2) (n := 81) (by decide) (by decide)
        (z := ![1, 4]) (by decide) 21
    have hfl : ⌊(3 : ℝ) / (4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    rw [hcs]
    norm_num [Int.fract, hfl]
  have h21_ne : coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] 21) 1 ≠ 0 := by
    rw [h21]
    norm_num
  have hkor : (![1, 4] : Fin 2 → ℤ) = korobovVec 2 4 := by
    ext i
    fin_cases i <;> simp [korobovVec_apply]
  have hno_b : ∀ b : Fin 2 → ℝ, ∃ j ∈ Finset.range 81,
      coordTransformMatrix ![1, 4] *ᵥ rankOnePoint 81 ![1, 4] j + b ≠
        transformedPoint 81 ![1, 4] j := fun b ↦ by
    have hna : ∀ j : ℕ, transformedPoint 81 ![1, 4] j =
        coordTransformMatrix ![1, 4] *ᵥ rankOnePoint 81 ![1, 4] j +
          coordShiftVec 81 ![1, 4] (rankOnePoint 81 ![1, 4] j) := fun j ↦ by
      rw [hkor]
      exact (transformedPoint_korobov_eq_no_abs (by decide) (by decide) j).2
    by_cases hb : b 1 = 0
    · refine ⟨21, Finset.mem_range.mpr (by decide), fun heq ↦ ?_⟩
      rw [hna 21] at heq
      have hshift := congr_fun (add_left_cancel heq) 1
      rw [hb, h21] at hshift
      norm_num at hshift
    · refine ⟨1, Finset.mem_range.mpr (by decide), fun heq ↦ ?_⟩
      rw [hna 1] at heq
      have hshift := congr_fun (add_left_cancel heq) 1
      rw [h1] at hshift
      exact hb hshift
  have hrow1 : ∀ x : Fin 2 → ℝ, (coordTransformMatrix ![1, 4] *ᵥ x) 1 = x 1 := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordTransformMatrix_apply]
    norm_num
  have hrank1 : ∀ j : ℕ, rankOnePoint 81 ![1, 4] j 1 = (((j * 4) % 81 : ℕ) : ℝ) / 81 := fun j ↦ by
    rw [rankOnePoint_apply, Int.fract]
    have hfour : ((![1, 4] : Fin 2 → ℤ) 1 : ℝ) = (4 : ℝ) := by norm_num
    rw [hfour, show (j : ℝ) * 4 / ((81 : ℕ) : ℝ) = (((j * 4 : ℕ) : ℝ) / ((81 : ℕ) : ℝ)) by
      push_cast; ring]
    rw [intFloor_nat_div_imp (by decide : 0 < 81), Int.cast_natCast]
    have hdm :
        (81 : ℝ) * (((j * 4) / 81 : ℕ) : ℝ) + (((j * 4) % 81 : ℕ) : ℝ) = ((j * 4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_add_mod (j * 4) 81
    push_cast at hdm ⊢
    linarith
  have hinj_mod : ∀ j₁ < 81, ∀ j₂ < 81, (j₁ * 4) % 81 = (j₂ * 4) % 81 → j₁ = j₂ :=
    fun j₁ hj₁ j₂ hj₂ hmod ↦ by
      have h61 : (j₁ * 4 * 61) % 81 = (j₂ * 4 * 61) % 81 := by
        rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
      have hsimp : ∀ j < 81, (j * 4 * 61) % 81 = j := fun j hj ↦ by
        rw [show j * 4 * 61 = 3 * j * 81 + j by ring, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hj]
      rwa [hsimp j₁ hj₁, hsimp j₂ hj₂] at h61
  have hcard : ∀ b : Fin 2 → ℝ,
      ((Finset.range 81).image fun j ↦
        (coordTransformMatrix ![1, 4] *ᵥ rankOnePoint 81 ![1, 4] j + b) 1).card = 81 :=
    fun b ↦ by
      rw [Finset.card_image_of_injOn ?_, Finset.card_range]
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Pi.add_apply, hrow1, add_left_inj, hrank1] at heq
      have hmod : (j₁ * 4) % 81 = (j₂ * 4) % 81 :=
        Nat.cast_injective ((div_left_inj₀ (by norm_num : (81 : ℝ) ≠ 0)).mp heq)
      exact hinj_mod j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂) hmod
  have hgc : gridCount 81 ![1, 4] 1 = 21 := by
    rw [gridCount_def, dite_eq_right (by decide)]
    decide
  exact ⟨h1, h21, h21_ne, hno_b, hcard, hgc⟩

end Papers.arxiv_2404_08867
