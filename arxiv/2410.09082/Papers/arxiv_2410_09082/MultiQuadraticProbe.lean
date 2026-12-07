module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.MultiQuadratic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Probe-Tuple Defect Algebra on `E \ {0}` for $m$-Dimensional Quadratic Equations

Auxiliary algebraic and asymptotic lemmas on `E \ {0}` used in the restricted-domain proofs of
Corollaries 3 and 4 of Baza, Rossafi, and Mouniane (`arXiv:2410.09082`).

## Main declarations

* `Papers.arxiv_2410_09082.multiApproxR`: $m$-dimensional approximating sequence on `E \ {0}`.
* `Papers.arxiv_2410_09082.defect_eq_shiftConst_of_all_nonzero`: evaluation of
  `multiQuadraticDefect m f y` up to the `f 0` shift on generic nonzero tuples.
* `Papers.arxiv_2410_09082.map_zero_eq_zero_of_three_le`: forces `f 0 = 0` when `3 ≤ m` and
  `∃ w ∈ E, w ≠ 0`.
-/

public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082
section MultiQuadraticProbe

private lemma card_strictPairs_res (m : ℕ) : (strictPairs m).card = m * (m - 1) / 2 := by
  classical
  have hbi :
      (strictPairs m).card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [mem_strictPairs] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [mem_strictPairs] at hp₁ hp₂
      have h1 : i₁ ∈ ({i₂, j₂} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
      have h2 : j₁ ∈ ({i₂, j₂} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hp₁.ne
      · rfl
      · exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
      · exact absurd rfl hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
      obtain ⟨_, a, b, hab, rfl⟩ := hs
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact absurd rfl hab
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

private lemma multiQuadraticDefect_probeTuple_raw {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {m : ℕ} (hm : 2 ≤ m) (f : X → Y) (n : ℕ) (z : X) :
    multiQuadraticDefect m f (multiProbeTuple m n z) =
      f ((1 + m * n - n) • z) + (m - 1) • f ((1 - (n : ℤ)) • z) -
        (m * (m - 1)) • f (n • z) - m • f z + ((strictPairs m).card - (m - 1)) • f 0 := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  have hsum1 : ∑ i : Fin m, multiProbeTuple m n z i = (1 + m * n - n) • z := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : multiProbeTuple m n z i₀ = z := by simp [i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, multiProbeTuple m n z i = (m - 1) • (n • z) := by
      have heq : ∀ i ∈ Finset.univ.erase i₀, multiProbeTuple m n z i = n • z := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [hval]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, ← mul_nsmul']
    nth_rw 1 [← one_nsmul z]
    rw [← add_nsmul]
    congr 1
    have hmul : (m - 1) * n = m * n - n := by rw [Nat.sub_mul, one_mul]
    have hle : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hpart1_eq : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀),
      f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
      (m - 1) • f ((1 - (n : ℤ)) • z) := by
    have hbi : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀),
        f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
        ∑ j ∈ Finset.univ.erase i₀, f ((1 - (n : ℤ)) • z) := by
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, mem_strictPairs] at hp
        rcases hp with ⟨hlt, rfl⟩
        exact Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
      · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
      · intro j hj
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)
        refine ⟨(i₀, j), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_strictPairs]
        exact ⟨hpos, trivial⟩
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, mem_strictPairs] at hp
        rcases hp with ⟨hlt, rfl⟩
        have hb_ne : b.1 ≠ 0 := by
          have : 0 < b.1 := hlt
          omega
        have ha0 : multiProbeTuple m n z i₀ = z := by simp [i₀]
        have hb0 : multiProbeTuple m n z b = n • z := by simp [hb_ne]
        rw [ha0, hb0, sub_smul, one_zsmul, natCast_zsmul]
    rw [hbi, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hcard1 : ((strictPairs m).filter (fun p ↦ p.1 = i₀)).card = m - 1 := by
    have hbi : ((strictPairs m).filter (fun p ↦ p.1 = i₀)).card =
        (Finset.univ.erase i₀).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, mem_strictPairs] at hp
        rcases hp with ⟨hlt, rfl⟩
        exact Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
      · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
      · intro j hj
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)
        refine ⟨(i₀, j), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_strictPairs]
        exact ⟨hpos, trivial⟩
    rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpart2 : ∑ p ∈ (strictPairs m).filter (fun p ↦ ¬ p.1 = i₀),
      f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
      ((strictPairs m).card - (m - 1)) • f 0 := by
    have heq : ∀ p ∈ (strictPairs m).filter (fun p ↦ ¬ p.1 = i₀),
        f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) = f 0 := by
      intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_strictPairs] at hp
      have ha_ne : a.1 ≠ 0 := fun hv ↦ hp.2 (Fin.ext hv)
      have hb_ne : b.1 ≠ 0 := by
        have hlt : a.1 < b.1 := hp.1
        omega
      simp [ha_ne, hb_ne]
    rw [Finset.sum_congr rfl heq, Finset.sum_const]
    congr 1
    have hsum_card : ((strictPairs m).filter (fun p ↦ p.1 = i₀)).card +
        ((strictPairs m).filter (fun p ↦ ¬ p.1 = i₀)).card = (strictPairs m).card := by
      have h1 := Finset.sum_filter_add_sum_filter_not (strictPairs m) (fun p ↦ p.1 = i₀)
        (fun _ ↦ (1 : ℕ))
      simpa using h1
    omega
  have hsum2 : ∑ p ∈ strictPairs m,
      f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
      (m - 1) • f ((1 - (n : ℤ)) • z) + ((strictPairs m).card - (m - 1)) • f 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (strictPairs m) (fun p ↦ p.1 = i₀),
      hpart1_eq, hpart2]
  have hsum3 : m • ∑ i : Fin m, f (multiProbeTuple m n z i) =
      m • f z + (m * (m - 1)) • f (n • z) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : multiProbeTuple m n z i₀ = z := by simp [i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, f (multiProbeTuple m n z i) =
        (m - 1) • f (n • z) := by
      have heq : ∀ i ∈ Finset.univ.erase i₀, f (multiProbeTuple m n z i) = f (n • z) := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [hval]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, nsmul_add, ← mul_nsmul']
  rw [multiQuadraticDefect_def, hsum1, hsum2, hsum3]
  abel

/-- Constant shift `(((m choose 2) - (m - 1)) / m) • f 0` appearing in the probe identity. -/
@[expose] noncomputable def shiftConst (𝕜' : Type*) {X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (m : ℕ) (f : X → Y) : Y :=
  ((((strictPairs m).card - (m - 1) : ℕ) : ℝ) / (m : ℝ) : 𝕜') • f 0

/-- Definitional unfolding of `shiftConst`. -/
theorem shiftConst_def (𝕜' : Type*) {X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (m : ℕ) (f : X → Y) :
    shiftConst 𝕜' m f =
      ((((strictPairs m).card - (m - 1) : ℕ) : ℝ) / (m : ℝ) : 𝕜') • f 0 :=
  rfl

/-- Approximating operator `(1/m) • f((1+mn-n)•z) + ((m-1)/m) • f((1-n)•z) - (m-1) • f(n•z)`. -/
@[expose] noncomputable def multiApproxR (𝕜' : Type*) {X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (m : ℕ) (f : X → Y) (n : ℕ) (z : X) : Y :=
  ((1 / (m : ℝ) : ℝ) : 𝕜') • f ((1 + m * n - n) • z) +
    (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • f ((1 - (n : ℤ)) • z) -
    (m - 1) • f (n • z)

/-- Definitional unfolding of `multiApproxR`. -/
theorem multiApproxR_def (𝕜' : Type*) {X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (m : ℕ) (f : X → Y) (n : ℕ) (z : X) :
    multiApproxR 𝕜' m f n z =
      ((1 / (m : ℝ) : ℝ) : 𝕜') • f ((1 + m * n - n) • z) +
        (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • f ((1 - (n : ℤ)) • z) -
        (m - 1) • f (n • z) :=
  rfl

/-- Defect identity for `multiApproxR 𝕜' m f n z - (f z - shiftConst 𝕜' m f)`. -/
lemma multiApproxR_sub_self {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {m : ℕ} (hm : 2 ≤ m) (f : X → Y) (n : ℕ) (z : X) :
    multiApproxR 𝕜' m f n z - (f z - shiftConst 𝕜' m f) =
      ((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (multiProbeTuple m n z) := by
  rw [multiQuadraticDefect_probeTuple_raw hm f n z]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((1 / (m : ℝ) : ℝ) : 𝕜') • ((m * (m - 1)) • f (n • z)) =
      (m - 1) • f (n • z) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' (m * (m - 1)), ← Nat.cast_smul_eq_nsmul 𝕜' (m - 1),
      smul_smul]
    congr 1
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  have h2 : ((1 / (m : ℝ) : ℝ) : 𝕜') • (m • f z) = f z := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' m, smul_smul]
    have hc : ((1 / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = 1 := by
      rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast]
      field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
    rw [hc, one_smul]
  have h3 : ((1 / (m : ℝ) : ℝ) : 𝕜') • ((m - 1) • f ((1 - (n : ℤ)) • z)) =
      (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • f ((1 - (n : ℤ)) • z) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1), smul_smul]
    congr 1
    rw [RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast,
      RCLike.ofReal_natCast]
    ring
  have h4 : ((1 / (m : ℝ) : ℝ) : 𝕜') • (((strictPairs m).card - (m - 1)) • f 0) =
      shiftConst 𝕜' m f := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' ((strictPairs m).card - (m - 1)), smul_smul]
    dsimp only [shiftConst]
    congr 1
    push_cast
    ring
  dsimp only [multiApproxR]
  rw [smul_add, smul_sub, smul_sub, smul_add, h1, h2, h3, h4]
  abel

/-- Linearity of `multiQuadraticDefect m` under `multiApproxR 𝕜' m f n`. -/
lemma multiQuadraticDefect_multiApproxR {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {m : ℕ} (hm : 0 < m) (f : X → Y) (n : ℕ) (x : Fin m → X) :
    multiQuadraticDefect m (multiApproxR 𝕜' m f n) x =
      ((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (fun i ↦ (1 + m * n - n) • x i) +
      (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (fun i ↦ (1 - (n : ℤ)) • x i) -
      (m - 1) • multiQuadraticDefect m f (fun i ↦ n • x i) := by
  simp only [multiQuadraticDefect_def, multiApproxR]
  have hnsmul_sum : ∀ (k : ℕ), ∑ i : Fin m, k • x i = k • ∑ i : Fin m, x i :=
    fun k ↦ (Finset.smul_sum).symm
  have hzsmul_sum : ∀ (z : ℤ), ∑ i : Fin m, z • x i = z • ∑ i : Fin m, x i :=
    fun z ↦ (Finset.smul_sum).symm
  rw [hnsmul_sum (1 + m * n - n), hzsmul_sum (1 - (n : ℤ)), hnsmul_sum n]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜' m, ← Nat.cast_smul_eq_nsmul 𝕜' (m - 1),
    smul_add, smul_sub, smul_smul]
  have hm0 : (m : 𝕜') ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : ((1 / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = 1 := by
    push_cast
    field_simp [hm0]
  have hmul2 : (m : 𝕜') * ((1 / (m : ℝ) : ℝ) : 𝕜') = 1 := by
    rw [mul_comm, hmul]
  have hmul3 : (m : 𝕜') * (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') = ((m - 1 : ℕ) : 𝕜') := by
    push_cast
    field_simp [hm0]
  have hmul4 : (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = ((m - 1 : ℕ) : 𝕜') := by
    rw [mul_comm, hmul3]
  simp only [hmul, hmul2, hmul3, hmul4, one_smul, mul_comm (m : 𝕜') ((m - 1 : ℕ) : 𝕜')]
  abel_nf

/-- Four-term convex modular estimate `ρ ((1/4) • (D₁ + D₂ + D₃ + D₄)) ≤ (1/4) ∑ ρ Dᵢ`. -/
lemma four_part_convex_bound_res {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) (D₁ D₂ D₃ D₄ : Y) :
    ρ (((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄)) ≤
      (1 / 4) * ρ D₁ + (1 / 4) * ρ D₂ + (1 / 4) * ρ D₃ + (1 / 4) * ρ D₄ := by
  have hsplit : ((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄) =
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂) +
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄) := by
    have hc : ((1 / 2 : ℝ) : 𝕜') * ((1 / 2 : ℝ) : 𝕜') = ((1 / 4 : ℝ) : 𝕜') := by
      rw [← RCLike.ofReal_mul]
      norm_num
    simp only [smul_add, smul_smul, hc]
    abel
  rw [hsplit]
  have c1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
    (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂)
    (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄)
  have c2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₁ D₂
  have c3 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₃ D₄
  linarith

private lemma finset_convex_bound_res {𝕜' Y ι : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) (S : Finset ι) (g : ι → Y) :
    ∀ N : ℕ, 0 < N → S.card ≤ N →
      ρ (((1 / (N : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i) ≤ ∑ i ∈ S, (1 / (N : ℝ)) * ρ (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro N _ _
    simp [hρ.map_zero]
  | @insert a s ha ih =>
    intro N hN0 hSN
    rw [Finset.card_insert_of_notMem ha] at hSN
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hN1 : N = 1
    · subst hN1
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs0
      simp
    · have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsplit : ((1 / (N : ℝ) : ℝ) : 𝕜') • (g a + ∑ i ∈ s, g i) =
          ((1 / (N : ℝ) : ℝ) : 𝕜') • g a +
          ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜') •
            (((1 / ((N - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ s, g i) := by
        rw [smul_add, smul_smul, ← RCLike.ofReal_mul]
        congr 2
        have hmul : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (1 / ((N - 1 : ℕ) : ℝ)) = 1 / (N : ℝ) := by
          field_simp [hN_pos.ne', hNm1_pos.ne']
        rw [hmul]
      rw [hsplit]
      have hconv := hρ.convex_comb_le (div_nonneg zero_le_one hN_pos.le)
        (div_nonneg hNm1_pos.le hN_pos.le) (by
          rw [← add_div, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have : 1 + ((N : ℝ) - 1) = (N : ℝ) := by ring
          rw [this, div_self hN_pos.ne'])
        (g a) (((1 / ((N - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ s, g i)
      have hih := ih (N - 1) (by omega) (by omega)
      have hmul_sum : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) *
          (∑ i ∈ s, (1 / ((N - 1 : ℕ) : ℝ)) * ρ (g i)) =
          ∑ i ∈ s, (1 / (N : ℝ)) * ρ (g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (1 / ((N - 1 : ℕ) : ℝ)) = 1 / (N : ℝ) := by
          field_simp [hN_pos.ne', hNm1_pos.ne']
        rw [← mul_assoc, hmul]
      have hnonneg : 0 ≤ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) := div_nonneg hNm1_pos.le hN_pos.le
      nlinarith

/-- Finite-sum $\Delta_2$-modular bound `ρ (∑ i ∈ S, g i) ≤ τ ^ (S.card + 1) * ∑ i ∈ S, ρ (g i)`. -/
lemma finset_delta_sum_bound_res {𝕜' Y ι : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ)
    (S : Finset ι) (g : ι → Y) :
    ρ (∑ i ∈ S, g i) ≤ τ ^ (S.card + 1) * ∑ i ∈ S, ρ (g i) := by
  have hN : 0 < S.card + 1 := Nat.succ_pos _
  have hpow2 : ((S.card + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (S.card + 1) := by
    exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
  have hsplit : ∑ i ∈ S, g i =
      (((S.card + 1 : ℕ) : ℝ) : 𝕜') • (((1 / ((S.card + 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i) := by
    rw [smul_smul, ← RCLike.ofReal_mul]
    have hmul : ((S.card + 1 : ℕ) : ℝ) * (1 / ((S.card + 1 : ℕ) : ℝ)) = 1 := by
      have hpos : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
      field_simp [hpos.ne']
    rw [hmul, RCLike.ofReal_one, one_smul]
  rw [hsplit]
  have h1 : ρ ((((S.card + 1 : ℕ) : ℝ) : 𝕜') •
      (((1 / ((S.card + 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i)) ≤
      ρ ((((2 : ℝ) ^ (S.card + 1) : ℝ) : 𝕜') •
        (((1 / ((S.card + 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i)) :=
    hρ.toIsModular.monotone_smul (by positivity) hpow2 _
  have h2 := hΔ.pow_smul_le hρ.toIsModular (S.card + 1)
    (hρ.memModularSpace (((1 / ((S.card + 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i))
  have h3 := finset_convex_bound_res hρ S g (S.card + 1) hN (Nat.le_succ S.card)
  have hτ_pow : 0 ≤ τ ^ (S.card + 1) := pow_nonneg hΔ.tau_pos.le (S.card + 1)
  have hsum_eq : ∑ i ∈ S, (1 / ((S.card + 1 : ℕ) : ℝ)) * ρ (g i) ≤ ∑ i ∈ S, ρ (g i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 : 1 / ((S.card + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact_mod_cast Nat.le_add_left 1 S.card
    exact mul_le_of_le_one_left (hρ.nonneg _) hle1
  nlinarith

/-- Decay to `0` of `θ * ∏ i, ‖multiProbeTuple m n z i‖ ^ p` as `n → ∞` for `z ≠ 0`, `p < 0`. -/
lemma tendsto_rpow_probeTuple_res {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} (hm : 2 ≤ m) {θ p : ℝ} (hp : p < 0) {z : X} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ ↦ θ * ∏ i : Fin m, ‖multiProbeTuple m n z i‖ ^ p) atTop (nhds 0) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let i₀ : Fin m := ⟨0, by omega⟩
  have h_eq : ∀ n : ℕ, 1 ≤ n →
      θ * ∏ i : Fin m, ‖multiProbeTuple m n z i‖ ^ p =
        (θ * ‖z‖ ^ ((m : ℝ) * p)) * (n : ℝ) ^ (((m - 1 : ℕ) : ℝ) * p) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : ‖multiProbeTuple m n z i₀‖ ^ p = ‖z‖ ^ p := by simp [i₀]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, ‖multiProbeTuple m n z i‖ ^ p =
        (‖z‖ ^ p * (n : ℝ) ^ p) ^ (m - 1) := by
      have heq : ∀ i ∈ Finset.univ.erase i₀,
          ‖multiProbeTuple m n z i‖ ^ p = ‖z‖ ^ p * (n : ℝ) ^ p := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp only [multiProbeTuple_apply, hval, ↓reduceIte]
        rw [← Nat.cast_smul_eq_nsmul 𝕜 n, norm_smul, RCLike.norm_natCast,
          Real.mul_rpow (Nat.cast_nonneg n) hz_pos.le, mul_comm]
      rw [Finset.prod_congr rfl heq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hi₀, hrest, mul_pow, ← Real.rpow_natCast (‖z‖ ^ p), ← Real.rpow_mul hz_pos.le,
      ← Real.rpow_natCast ((n : ℝ) ^ p), ← Real.rpow_mul hn_pos.le,
      ← mul_assoc (‖z‖ ^ p), ← mul_assoc θ, ← Real.rpow_add hz_pos]
    have hm_exp : p + p * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * p := by
      have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hc]
      ring
    have hn_exp : p * ((m - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) * p := mul_comm _ _
    rw [hm_exp, hn_exp]
  have hneg_exp : ((m - 1 : ℕ) : ℝ) * p < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) hp
  have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, neg_neg] at hcomp
  have hmul : Tendsto (fun n : ℕ ↦
      (θ * ‖z‖ ^ ((m : ℝ) * p)) * (n : ℝ) ^ (((m - 1 : ℕ) : ℝ) * p)) atTop (nhds 0) := by
    simpa only [mul_zero] using hcomp.const_mul (θ * ‖z‖ ^ ((m : ℝ) * p))
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (h_eq n hn).symm

/-- Decay to `0` of `θ * ∏ i, ‖n • x i‖ ^ p` as `n → ∞` when every `x i ≠ 0` and `p < 0`. -/
lemma tendsto_rpow_diag_res {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} (hm : 0 < m) {θ p : ℝ} (hp : p < 0)
    {x : Fin m → X} (_hx : ∀ i : Fin m, x i ≠ 0) :
    Tendsto (fun n : ℕ ↦ θ * ∏ i : Fin m, ‖n • x i‖ ^ p) atTop (nhds 0) := by
  have h_eq : ∀ n : ℕ, 1 ≤ n →
      θ * ∏ i : Fin m, ‖n • x i‖ ^ p =
        (θ * ∏ i : Fin m, ‖x i‖ ^ p) * (n : ℝ) ^ ((m : ℝ) * p) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod : ∏ i : Fin m, ‖n • x i‖ ^ p =
        (∏ i : Fin m, ‖x i‖ ^ p) * ((n : ℝ) ^ p) ^ m := by
      have heq : ∀ i : Fin m, ‖n • x i‖ ^ p = ‖x i‖ ^ p * (n : ℝ) ^ p := by
        intro i
        rw [← Nat.cast_smul_eq_nsmul 𝕜 n, norm_smul, RCLike.norm_natCast,
          Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _), mul_comm]
      simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod, ← Real.rpow_natCast ((n : ℝ) ^ p), ← Real.rpow_mul hn_pos.le, mul_comm p,
      mul_assoc]
  have hneg_exp : (m : ℝ) * p < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) hp
  have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, neg_neg] at hcomp
  have hmul : Tendsto (fun n : ℕ ↦
      (θ * ∏ i : Fin m, ‖x i‖ ^ p) * (n : ℝ) ^ ((m : ℝ) * p)) atTop (nhds 0) := by
    simpa only [mul_zero] using hcomp.const_mul (θ * ∏ i : Fin m, ‖x i‖ ^ p)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (h_eq n hn).symm

private lemma multiQuadraticDefect_shifted_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (m : ℕ) (f : X → Y) (c : Y) (y : Fin m → X) :
    multiQuadraticDefect m (fun z ↦ f z - c) y =
      multiQuadraticDefect m f y - ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • c := by
  simp only [multiQuadraticDefect_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_sub, ← mul_nsmul']
  rw [sub_smul, add_smul, one_smul, natCast_zsmul, ← Nat.cast_mul, natCast_zsmul]
  abel

/-- On tuples with all entries, sum, and pairwise differences nonzero in `E`,
`multiQuadraticDefect m f y` equals the constant shift. -/
lemma defect_eq_shiftConst_of_all_nonzero {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {m : ℕ} (hm : 3 ≤ m) {θ p : ℝ} (hp : p < 0)
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E ∧ x i ≠ 0) →
      ρ (multiQuadraticDefect m f x) ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p)
    (hS_tendsto : ∀ z ∈ E, z ≠ 0 →
      Tendsto (fun n : ℕ ↦ ρ (multiApproxR 𝕜' m f n z - (f z - shiftConst 𝕜' m f)))
        atTop (nhds 0))
    {y : Fin m → X} (hy_mem : ∀ i : Fin m, y i ∈ E) (hy_ne : ∀ i : Fin m, y i ≠ 0)
    (hsum_ne : ∑ i : Fin m, y i ≠ 0)
    (hdiff_ne : ∀ p ∈ strictPairs m, y p.1 - y p.2 ≠ 0) :
    multiQuadraticDefect m f y =
      ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f := by
  set c : Y := shiftConst 𝕜' m f
  set g : X → Y := fun z ↦ f z - c
  have hsum_mem : ∑ i : Fin m, y i ∈ E :=
    Finset.sum_induction y (fun z ↦ z ∈ E) (fun u v hu hv ↦ hE.add_mem hu hv) hE.zero_mem
      (fun i _ ↦ hy_mem i)
  have hpair_mem : ∀ q ∈ strictPairs m, y q.1 - y q.2 ∈ E :=
    fun q _ ↦ hE.sub_mem (hy_mem q.1) (hy_mem q.2)
  have h_rem_tendsto :
      Tendsto (fun n : ℕ ↦ ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y))
        atTop (nhds 0) := by
    have h_bound : ∀ n : ℕ, 2 ≤ n →
        ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y) ≤
          (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
          (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
            (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
          (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
      intro n hn
      rw [multiQuadraticDefect_multiApproxR (by omega : 0 < m) f n y]
      set D₁ : Y := multiQuadraticDefect m f (fun i ↦ (1 + m * n - n) • y i)
      set D₂ : Y := multiQuadraticDefect m f (fun i ↦ (1 - (n : ℤ)) • y i)
      set D₃ : Y := multiQuadraticDefect m f (fun i ↦ n • y i)
      set W₂ : Y :=
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) +
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃)
      set W₁ : Y :=
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((2 : ℝ) : 𝕜') • W₂)
      have hsplit : ((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
          (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃ =
          ((2 : ℝ) : 𝕜') • W₁ := by
        dsimp only [W₁, W₂]
        rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1)]
        simp only [smul_add, smul_smul, ← RCLike.ofReal_mul]
        have hc1 : ((2 : ℝ) * ((1 / 2) * (1 / (m : ℝ))) : ℝ) = 1 / (m : ℝ) := by ring
        have hc2 :
            ((2 : ℝ) * ((1 / 2) * ((2 : ℝ) * ((1 / 2) * (((m - 1 : ℕ) : ℝ) / (m : ℝ))))) : ℝ) =
            ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by ring
        rw [hc1, hc2, sub_eq_add_neg, add_assoc]
        refine congr_arg (fun z : Y ↦
          ((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
            ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ + z)) ?_
        rw [← neg_smul]
        congr 1
        push_cast
        ring
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hΔ_outer : ρ (((2 : ℝ) : 𝕜') • W₁) ≤ τ * ρ W₁ := hΔ.le (hρ.memModularSpace W₁)
      have hconv1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) (((2 : ℝ) : 𝕜') • W₂)
      have hΔ_inner : ρ (((2 : ℝ) : 𝕜') • W₂) ≤ τ * ρ W₂ := hΔ.le (hρ.memModularSpace W₂)
      have hconv2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃)
      have hD₁_scale : ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) ≤ (1 / (m : ℝ)) * ρ D₁ := by
        have h1m : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact_mod_cast (by omega : 1 ≤ m)
        simpa only [smul_zero, add_zero, hρ.map_zero, mul_zero] using
          hρ.convex_comb_le (div_nonneg zero_le_one hm_pos.le) (sub_nonneg.mpr h1m)
            (add_sub_cancel _ _) D₁ 0
      have hD₂_scale : ρ ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) ≤
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂ := by
        have hle1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact_mod_cast Nat.sub_le m 1
        simpa only [smul_zero, add_zero, hρ.map_zero, mul_zero] using
          hρ.convex_comb_le (div_nonneg (Nat.cast_nonneg _) hm_pos.le) (sub_nonneg.mpr hle1)
            (add_sub_cancel _ _) D₂ 0
      have hD₃_scale : ρ ((-(((m - 1 : ℕ) : ℝ) : 𝕜')) • D₃) ≤ τ ^ (m - 1) * ρ D₃ := by
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
          exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
        rw [neg_smul, hρ.neg]
        exact le_trans (hρ.toIsModular.monotone_smul (Nat.cast_nonneg _) hm1_le D₃)
          (hΔ.pow_smul_le hρ.toIsModular (m - 1) (hρ.memModularSpace D₃))
      have hD₁_mem : ∀ i : Fin m, (1 + m * n - n) • y i ∈ E ∧ (1 + m * n - n) • y i ≠ 0 := by
        intro i
        refine ⟨hE.nsmul_mem _ (hy_mem i), ?_⟩
        rw [← Nat.cast_smul_eq_nsmul 𝕜]
        have hpos : 0 < 1 + m * n - n := by
          have : 3 * n ≤ m * n := Nat.mul_le_mul_right n hm
          omega
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hy_ne i)
      have hD₂_eq : ∀ i : Fin m, (1 - (n : ℤ)) • y i = (n - 1) • (-y i) := by
        intro i
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
        rw [← natCast_zsmul, hcast, smul_neg, ← neg_smul]
        congr 1
        omega
      have hD₂_mem : ∀ i : Fin m, (1 - (n : ℤ)) • y i ∈ E ∧ (1 - (n : ℤ)) • y i ≠ 0 := by
        intro i
        rw [hD₂_eq i]
        refine ⟨hE.nsmul_mem _ (hE.neg_mem (hy_mem i)), ?_⟩
        rw [← Nat.cast_smul_eq_nsmul 𝕜]
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (neg_ne_zero.mpr (hy_ne i))
      have hD₃_mem : ∀ i : Fin m, n • y i ∈ E ∧ n • y i ≠ 0 := by
        intro i
        refine ⟨hE.nsmul_mem _ (hy_mem i), ?_⟩
        rw [← Nat.cast_smul_eq_nsmul 𝕜]
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hy_ne i)
      have hD₁_le : ρ D₁ ≤ θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p := hf _ hD₁_mem
      have hD₂_le : ρ D₂ ≤ θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p := by
        have hD₂' : D₂ = multiQuadraticDefect m f (fun i ↦ (n - 1) • (-y i)) := by
          dsimp only [D₂]
          simp_rw [hD₂_eq]
        have hD₂_mem' : ∀ i : Fin m, (n - 1) • (-y i) ∈ E ∧ (n - 1) • (-y i) ≠ 0 :=
          fun i ↦ by simpa only [hD₂_eq i] using hD₂_mem i
        rw [hD₂']
        exact hf _ hD₂_mem'
      have hD₃_le : ρ D₃ ≤ θ * ∏ i : Fin m, ‖n • y i‖ ^ p := hf _ hD₃_mem
      have hτ_pos := hΔ.tau_pos
      have h_alg :
          τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
            (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
              (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) ≤
          (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
          (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
            (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
          (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
        have hpow_m : τ * (1 / 2 * (τ * (1 / 2 * τ ^ (m - 1)))) = τ ^ (m + 1) / 4 := by
          have : τ ^ (m - 1) * τ * τ = τ ^ (m + 1) := by
            rw [← pow_succ, ← pow_succ]
            congr 1
            omega
          linarith
        have h1 : τ * (1 / 2 * (1 / (m : ℝ) * ρ D₁)) ≤
            (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) := by
          have hc : τ * (1 / 2 * (1 / (m : ℝ) * ρ D₁)) = (τ / (2 * (m : ℝ))) * ρ D₁ := by ring
          rw [hc]
          exact mul_le_mul_of_nonneg_left hD₁_le (by positivity)
        have h2 : τ * (1 / 2 * (τ * (1 / 2 * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂)))) ≤
            (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
              (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) := by
          have hc : τ * (1 / 2 * (τ * (1 / 2 * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂)))) =
              (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * ρ D₂ := by ring
          rw [hc]
          exact mul_le_mul_of_nonneg_left hD₂_le (by positivity)
        have h3 : τ * (1 / 2 * (τ * (1 / 2 * (τ ^ (m - 1) * ρ D₃)))) ≤
            (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := by
          have hc : τ * (1 / 2 * (τ * (1 / 2 * (τ ^ (m - 1) * ρ D₃)))) =
              (τ * (1 / 2 * (τ * (1 / 2 * τ ^ (m - 1))))) * ρ D₃ := by ring
          rw [hc, hpow_m]
          exact mul_le_mul_of_nonneg_left hD₃_le (by positivity)
        linarith
      calc
        ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
            (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃)
          = ρ (((2 : ℝ) : 𝕜') • W₁) := by rw [hsplit]
        _ ≤ τ * ρ W₁ := hΔ_outer
        _ ≤ τ * ((1 / (2 : ℝ)) * ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
              (1 / (2 : ℝ)) * ρ (((2 : ℝ) : 𝕜') • W₂)) :=
              mul_le_mul_of_nonneg_left hconv1 hτ_pos.le
        _ ≤ τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
              (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) := by
              have hW₂_le : ρ (((2 : ℝ) : 𝕜') • W₂) ≤
                  τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                    (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)) :=
                hΔ_inner.trans (mul_le_mul_of_nonneg_left
                  (hconv2.trans (add_le_add
                    (mul_le_mul_of_nonneg_left hD₂_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))
                    (mul_le_mul_of_nonneg_left hD₃_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))))
                  hτ_pos.le)
              exact mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hD₁_scale (by norm_num : (0 : ℝ) ≤ 1 / 2))
                  (mul_le_mul_of_nonneg_left hW₂_le (by norm_num : (0 : ℝ) ≤ 1 / 2)))
                hτ_pos.le
        _ ≤ (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
              (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
              (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p) := h_alg
    have hg_top : Tendsto (fun n : ℕ ↦ 1 + m * n - n) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
      change n ≤ 1 + m * n - n
      have hle : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      omega
    have ht1 : Tendsto (fun n : ℕ ↦
        (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p))
        atTop (nhds 0) := by
      have hcomp := (tendsto_rpow_diag_res (𝕜 := 𝕜) (by omega) (θ := θ) hp hy_ne).comp hg_top
      simpa only [Function.comp_apply, mul_zero] using hcomp.const_mul (τ / (2 * (m : ℝ)))
    have ht2 : Tendsto (fun n : ℕ ↦
        (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
          (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p)) atTop (nhds 0) := by
      have hbase := tendsto_rpow_diag_res (𝕜 := 𝕜) (by omega) (θ := θ) hp
        (fun i ↦ neg_ne_zero.mpr (hy_ne i))
      have hshift : Tendsto (fun n : ℕ ↦ θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p)
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at hbase ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hbase ε hε
        exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
      simpa only [mul_zero] using
        hshift.const_mul (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ)))
    have ht3 : Tendsto (fun n : ℕ ↦
        (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_diag_res (𝕜 := 𝕜) (by omega) (θ := θ) hp hy_ne).const_mul (τ ^ (m + 1) / 4)
    have h_rhs : Tendsto (fun n : ℕ ↦
        (τ / (2 * (m : ℝ))) * (θ * ∏ i : Fin m, ‖(1 + m * n - n) • y i‖ ^ p) +
        (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
          (θ * ∏ i : Fin m, ‖(n - 1) • (-y i)‖ ^ p) +
        (τ ^ (m + 1) / 4) * (θ * ∏ i : Fin m, ‖n • y i‖ ^ p)) atTop (nhds 0) := by
      simpa only [add_zero] using (ht1.add ht2).add ht3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact h_bound n hn
  set D : Y := multiQuadraticDefect m g y
  have h_four : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds 0) := by
    have h_upper : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (multiApproxR 𝕜' m f n (∑ i : Fin m, y i) - g (∑ i : Fin m, y i)) +
        (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
          ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - g (y q.1 - y q.2))) +
        (1 / 4) * (τ ^ (m + 1) *
          ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - g (y i))) +
        (1 / 4) * ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y)) atTop (nhds 0) := by
      have u1 : Tendsto (fun n : ℕ ↦
          (1 / 4) * ρ (multiApproxR 𝕜' m f n (∑ i : Fin m, y i) - g (∑ i : Fin m, y i)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto _ hsum_mem hsum_ne).const_mul (1 / 4 : ℝ)
      have u2 : Tendsto (fun n : ℕ ↦
          (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
            ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - g (y q.1 - y q.2))))
          atTop (nhds 0) := by
        have hsum : Tendsto (fun n : ℕ ↦
            ∑ q ∈ strictPairs m, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - g (y q.1 - y q.2)))
            atTop (nhds 0) := by
          have hgen : ∀ S : Finset (Fin m × Fin m), (∀ q ∈ S, q ∈ strictPairs m) →
              Tendsto (fun n : ℕ ↦
                ∑ q ∈ S, ρ (multiApproxR 𝕜' m f n (y q.1 - y q.2) - g (y q.1 - y q.2)))
                atTop (nhds 0) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert q s hq ih =>
              intro hS
              simp only [Finset.sum_insert hq]
              have hq_sp := hS q (Finset.mem_insert_self q s)
              have hq0 := hS_tendsto _ (hpair_mem q hq_sp) (hdiff_ne q hq_sp)
              have ih0 := ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
              simpa only [add_zero] using hq0.add ih0
          exact hgen (strictPairs m) fun _ hq ↦ hq
        simpa only [mul_zero] using
          (hsum.const_mul (τ ^ ((strictPairs m).card + 1))).const_mul (1 / 4 : ℝ)
      have u3 : Tendsto (fun n : ℕ ↦
          (1 / 4) * (τ ^ (m + 1) *
            ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - g (y i))))
          atTop (nhds 0) := by
        have hsum : Tendsto (fun n : ℕ ↦
            ∑ i : Fin m, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - g (y i)))
            atTop (nhds 0) := by
          have hgen : ∀ S : Finset (Fin m),
              Tendsto (fun n : ℕ ↦
                ∑ i ∈ S, τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - g (y i)))
                atTop (nhds 0) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert i s hi ih =>
              simp only [Finset.sum_insert hi]
              have hi0 : Tendsto (fun n : ℕ ↦
                  τ ^ m * ρ (multiApproxR 𝕜' m f n (y i) - g (y i))) atTop (nhds 0) := by
                simpa only [mul_zero] using (hS_tendsto _ (hy_mem i) (hy_ne i)).const_mul (τ ^ m)
              simpa only [add_zero] using hi0.add ih
          exact hgen Finset.univ
        simpa only [mul_zero] using (hsum.const_mul (τ ^ (m + 1))).const_mul (1 / 4 : ℝ)
      have u4 : Tendsto (fun n : ℕ ↦
          (1 / 4) * ρ (multiQuadraticDefect m (multiApproxR 𝕜' m f n) y)) atTop (nhds 0) := by
        simpa only [mul_zero] using h_rem_tendsto.const_mul (1 / 4 : ℝ)
      simpa only [add_zero] using ((u1.add u2).add u3).add u4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    set S := multiApproxR 𝕜' m f n
    set B₁ : Y := g (∑ i : Fin m, y i) - S (∑ i : Fin m, y i)
    set B₂ : Y := ∑ q ∈ strictPairs m, (g (y q.1 - y q.2) - S (y q.1 - y q.2))
    set B₃ : Y := ∑ i : Fin m, m • (S (y i) - g (y i))
    set B₄ : Y := multiQuadraticDefect m S y
    have hD_eq : D = B₁ + B₂ + B₃ + B₄ := by
      simp only [B₁, B₂, B₃, B₄, D, g, multiQuadraticDefect_def, Finset.sum_sub_distrib,
        ← Finset.smul_sum, nsmul_sub]
      clear_value S
      abel
    have hconv : ρ (((1 / 4 : ℝ) : 𝕜') • D) ≤
        (1 / 4) * ρ B₁ + (1 / 4) * ρ B₂ + (1 / 4) * ρ B₃ + (1 / 4) * ρ B₄ := by
      rw [hD_eq]
      exact four_part_convex_bound_res hρ B₁ B₂ B₃ B₄
    have hB₁_le : ρ B₁ = ρ (S (∑ i : Fin m, y i) - g (∑ i : Fin m, y i)) :=
      hρ.sub_rev (g (∑ i : Fin m, y i)) (S (∑ i : Fin m, y i))
    have hB₂_le : ρ B₂ ≤ τ ^ ((strictPairs m).card + 1) *
        ∑ q ∈ strictPairs m, ρ (S (y q.1 - y q.2) - g (y q.1 - y q.2)) := by
      have h1 := finset_delta_sum_bound_res hρ hΔ (strictPairs m)
        (fun q ↦ g (y q.1 - y q.2) - S (y q.1 - y q.2))
      have h2 : ∑ q ∈ strictPairs m, ρ (g (y q.1 - y q.2) - S (y q.1 - y q.2)) =
          ∑ q ∈ strictPairs m, ρ (S (y q.1 - y q.2) - g (y q.1 - y q.2)) :=
        Finset.sum_congr rfl fun q _ ↦ hρ.sub_rev _ _
      rwa [h2] at h1
    have hB₃_le : ρ B₃ ≤ τ ^ (m + 1) * ∑ i : Fin m, τ ^ m * ρ (S (y i) - g (y i)) := by
      have h1 := finset_delta_sum_bound_res hρ hΔ (Finset.univ : Finset (Fin m))
        (fun i ↦ m • (S (y i) - g (y i)))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∑ i : Fin m, ρ (m • (S (y i) - g (y i))) ≤
          ∑ i : Fin m, τ ^ m * ρ (S (y i) - g (y i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
        calc
          ρ (m • (S (y i) - g (y i)))
            = ρ (((m : ℝ) : 𝕜') • (S (y i) - g (y i))) := by
              rw [← Nat.cast_smul_eq_nsmul 𝕜' m, RCLike.ofReal_natCast]
          _ ≤ ρ ((((2 : ℝ) ^ m : ℝ) : 𝕜') • (S (y i) - g (y i))) :=
              hρ.toIsModular.monotone_smul (by positivity) hm_le_pow _
          _ ≤ τ ^ m * ρ (S (y i) - g (y i)) :=
              hΔ.pow_smul_le hρ.toIsModular m (hρ.memModularSpace _)
      have hτ_pow_nonneg : 0 ≤ τ ^ (m + 1) := pow_nonneg hΔ.tau_pos.le (m + 1)
      nlinarith
    linarith
  have h0 : ρ (((1 / 4 : ℝ) : 𝕜') • D) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds _))
      h_four
  have hscaled0 : ((1 / 4 : ℝ) : 𝕜') • D = 0 := (hρ.eq_zero_iff _).mp h0
  have h4 : ((4 : ℝ) : 𝕜') • (((1 / 4 : ℝ) : 𝕜') • D) = 0 := by rw [hscaled0, smul_zero]
  rw [smul_smul, ← RCLike.ofReal_mul] at h4
  norm_num at h4
  have hsh := multiQuadraticDefect_shifted_eq m f c y
  change D = multiQuadraticDefect m f y - ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • c at hsh
  rw [h4] at hsh
  exact sub_eq_zero.mp hsh.symm

/-- For `3 ≤ m` and `∃ w ∈ E, w ≠ 0`, the restricted-domain power-product bound forces `f 0 = 0`. -/
lemma map_zero_eq_zero_of_three_le {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) (hE_ne : ∃ w ∈ E, w ≠ 0) {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜' ρ) {m : ℕ} (hm : 3 ≤ m) {θ p : ℝ} (hp : p < 0)
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E ∧ x i ≠ 0) →
      ρ (multiQuadraticDefect m f x) ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p)
    (hdef : ∀ y : Fin m → X, (∀ i : Fin m, y i ∈ E) → (∀ i : Fin m, y i ≠ 0) →
      ∑ i : Fin m, y i ≠ 0 → (∀ q ∈ strictPairs m, y q.1 - y q.2 ≠ 0) →
      multiQuadraticDefect m f y =
        ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f) :
    f 0 = 0 := by
  obtain ⟨w, hw, hw0⟩ := hE_ne
  let y₀ : Fin m → X := fun i : Fin m ↦ (i.1 + 1) • w
  have hy₀_ne : ∀ i : Fin m, y₀ i ≠ 0 := by
    intro i
    dsimp only [y₀]
    rw [← Nat.cast_smul_eq_nsmul 𝕜]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw0
  have hconst : Tendsto
      (fun _ : ℕ ↦ ρ (((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_diag_res (𝕜 := 𝕜) (by omega) (θ := θ) hp hy₀_ne)
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hyn_mem : ∀ i : Fin m, n • y₀ i ∈ E := fun i ↦ hE.nsmul_mem _ (hE.nsmul_mem _ hw)
    have hyn_ne : ∀ i : Fin m, n • y₀ i ≠ 0 := by
      intro i
      rw [← Nat.cast_smul_eq_nsmul 𝕜]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hy₀_ne i)
    have hsum_ne : ∑ i : Fin m, n • y₀ i ≠ 0 := by
      have hsum_eq : ∑ i : Fin m, n • y₀ i =
          (((∑ i : Fin m, n * (i.1 + 1)) : ℕ) : 𝕜) • w := by
        have hs : ∀ S : Finset (Fin m),
            ∑ i ∈ S, (n * (i.1 + 1)) • w = (∑ i ∈ S, n * (i.1 + 1)) • w := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih => simp [Finset.sum_insert hi, ih, add_nsmul]
        dsimp only [y₀]
        simp_rw [← mul_nsmul']
        rw [Nat.cast_smul_eq_nsmul 𝕜]
        exact hs Finset.univ
      rw [hsum_eq]
      have hpos : 0 < ∑ i : Fin m, n * (i.1 + 1) :=
        Finset.sum_pos (fun i _ ↦ Nat.mul_pos hn (Nat.succ_pos _))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact smul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hw0
    have hdiff_ne : ∀ q ∈ strictPairs m, n • y₀ q.1 - n • y₀ q.2 ≠ 0 := by
      intro q hq
      simp only [mem_strictPairs] at hq
      have hlt : q.1.1 < q.2.1 := hq
      have hvec : n • y₀ q.1 - n • y₀ q.2 =
          -((((n * (q.2.1 - q.1.1) : ℕ) : 𝕜)) • w) := by
        dsimp only [y₀]
        rw [Nat.cast_smul_eq_nsmul 𝕜, ← mul_nsmul', ← mul_nsmul']
        have hadd : (n * (q.2.1 + 1)) • w =
            (n * (q.1.1 + 1)) • w + (n * (q.2.1 - q.1.1)) • w := by
          rw [← add_nsmul]
          congr 1
          have hsub : q.1.1 + 1 + (q.2.1 - q.1.1) = q.2.1 + 1 := by omega
          calc
            n * (q.2.1 + 1) = n * (q.1.1 + 1 + (q.2.1 - q.1.1)) := by rw [hsub]
            _ = n * (q.1.1 + 1) + n * (q.2.1 - q.1.1) := Nat.mul_add _ _ _
        rw [hadd]
        abel
      rw [hvec]
      have hpos : 0 < n * (q.2.1 - q.1.1) := Nat.mul_pos hn (by omega)
      exact neg_ne_zero.mpr (smul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hw0)
    rw [← hdef (fun i ↦ n • y₀ i) hyn_mem hyn_ne hsum_ne hdiff_ne]
    exact hf (fun i ↦ n • y₀ i) fun i ↦ ⟨hyn_mem i, hyn_ne i⟩
  have hρ0 : ρ (((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ ρ (((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • shiftConst 𝕜' m f))
        atTop (nhds _))
      hconst
  have hzero := (hρ.eq_zero_iff _).mp hρ0
  have hcard : (strictPairs m).card = m * (m - 1) / 2 := card_strictPairs_res m
  have h2card : 2 * (strictPairs m).card = m * (m - 1) := by
    rw [hcard]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hcoeff_ne : (1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) ≠ 0 := by
    have h2 : (2 : ℤ) * ((strictPairs m).card : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      have hcast : ((2 * (strictPairs m).card : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) :=
        congr_arg Nat.cast h2card
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hcast
      exact hcast
    have hm_int : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  have hscalar : (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜') •
      shiftConst 𝕜' m f = 0 := by
    rw [Int.cast_smul_eq_zsmul 𝕜']
    exact hzero
  have hne_k : (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜') ≠ 0 :=
    Int.cast_ne_zero.mpr hcoeff_ne
  have hsh0 : shiftConst 𝕜' m f = 0 := by
    have hmul := congr_arg (fun z : Y ↦
      (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜')⁻¹ • z) hscalar
    rw [smul_smul, inv_mul_cancel₀ hne_k, one_smul, smul_zero] at hmul
    exact hmul
  dsimp only [shiftConst] at hsh0
  have hnum_pos : 0 < (strictPairs m).card - (m - 1) := by
    have hm_mul : 3 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) hm
    omega
  have hc_ne : ((((strictPairs m).card - (m - 1) : ℕ) : ℝ) / (m : ℝ) : 𝕜') ≠ 0 := by
    push_cast
    exact div_ne_zero (Nat.cast_ne_zero.mpr hnum_pos.ne') (Nat.cast_ne_zero.mpr (by omega))
  have hmul := congr_arg (fun z : Y ↦
    ((((strictPairs m).card - (m - 1) : ℕ) : ℝ) / (m : ℝ) : 𝕜')⁻¹ • z) hsh0
  rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_zero] at hmul
  exact hmul

/-- Closed-form evaluation of `multiQuadraticDefect m f` on `(a, b, c, ..., c)`. -/
lemma multiQuadraticDefect_twoEntryTuple {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {m : ℕ} (hm : 3 ≤ m) {f : X → Y} (hf0 : f 0 = 0) (a b c : X) :
    multiQuadraticDefect m f
      (fun i : Fin m ↦ if i.1 = 0 then a else if i.1 = 1 then b else c) =
      f (a + b + (m - 2) • c) + f (a - b) + (m - 2) • f (a - c) + (m - 2) • f (b - c) -
        m • (f a + f b + (m - 2) • f c) := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let tup : Fin m → X := fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c
  have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
  have hsum : ∑ i : Fin m, tup i = a + b + (m - 2) • c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1_mem]
    have h0 : tup i₀ = a := by simp [tup, i₀]
    have h1 : tup i₁ = b := by simp [tup, i₁]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, tup i = (m - 2) • c := by
      have heq : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, tup i = c := by
        intro i hi
        have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
        have hne0 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hv0 : i.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
        have hv1 : i.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
        simp [tup, hv0, hv1]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [h0, h1, hrest, add_assoc]
  have hp01 : (i₀, i₁) ∈ strictPairs m := by simp [i₀, i₁]
  have hpairs : ∑ p ∈ strictPairs m, f (tup p.1 - tup p.2) =
      f (a - b) + (m - 2) • f (a - c) + (m - 2) • f (b - c) := by
    rw [← Finset.add_sum_erase (strictPairs m) _ hp01]
    have hp01_val : f (tup i₀ - tup i₁) = f (a - b) := by simp [tup, i₀, i₁]
    rw [hp01_val, ← Finset.sum_filter_add_sum_filter_not ((strictPairs m).erase (i₀, i₁))
      (fun p ↦ p.1 = i₀)]
    have hpart_a : ∑ p ∈ ((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ p.1 = i₀),
        f (tup p.1 - tup p.2) = (m - 2) • f (a - c) := by
      have hbi : ∑ p ∈ ((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ p.1 = i₀),
          f (tup p.1 - tup p.2) =
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁, f (a - c) := by
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs] at hp
          rcases hp with ⟨⟨hne01, hlt⟩, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩⟩
          intro hy1
          exact hne01 (Prod.ext rfl hy1)
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hy
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) hy
        · intro j hj
          have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase hj
          have hne0 : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun hv ↦ hne0 (Fin.ext hv)
          refine ⟨(i₀, j), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs]
          exact ⟨⟨fun h ↦ hne1 (Prod.mk.inj h).2, hpos⟩, trivial⟩
        · intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs] at hp
          rcases hp with ⟨⟨hne01, hlt⟩, rfl⟩
          have hy0 : y.1 ≠ 0 := by
            have : 0 < y.1 := hlt
            omega
          have hy1 : y.1 ≠ 1 := fun hv ↦ hne01 (Prod.ext rfl (Fin.ext hv))
          simp [tup, i₀, hy0, hy1]
      rw [hbi, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [hpart_a, ← Finset.sum_filter_add_sum_filter_not
      (((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ ¬ p.1 = i₀)) (fun p ↦ p.1 = i₁)]
    have hpart_b : ∑ p ∈ (((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ ¬ p.1 = i₀)).filter
        (fun p ↦ p.1 = i₁), f (tup p.1 - tup p.2) = (m - 2) • f (b - c) := by
      have hbi : ∑ p ∈ (((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ ¬ p.1 = i₀)).filter
          (fun p ↦ p.1 = i₁), f (tup p.1 - tup p.2) =
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁, f (b - c) := by
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs] at hp
          rcases hp with ⟨⟨⟨_, hlt⟩, _⟩, rfl⟩
          have hy1 : y ≠ i₁ := hlt.ne'
          have hy0 : y ≠ i₀ := fun hy0 ↦ by
            rw [hy0] at hlt
            exact Nat.not_lt_zero _ hlt
          exact Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hy
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) hy
        · intro j hj
          have hne1 : j ≠ i₁ := Finset.ne_of_mem_erase hj
          have hne0 : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have h1lt : 1 < j.1 := by
            have hv0 : j.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
            have hv1 : j.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
            omega
          refine ⟨(i₁, j), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs]
          exact ⟨⟨⟨by simp [i₀, i₁], h1lt⟩, by simp [i₀, i₁]⟩, trivial⟩
        · intro ⟨x, y⟩ hp
          simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs] at hp
          rcases hp with ⟨⟨⟨_, hlt⟩, _⟩, rfl⟩
          have hy0 : y.1 ≠ 0 := by
            have : 1 < y.1 := hlt
            omega
          have hy1 : y.1 ≠ 1 := by
            have : 1 < y.1 := hlt
            omega
          simp [tup, i₁, hy0, hy1]
      rw [hbi, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      congr 1
    have hpart_c : ∑ p ∈ (((strictPairs m).erase (i₀, i₁)).filter (fun p ↦ ¬ p.1 = i₀)).filter
        (fun p ↦ ¬ p.1 = i₁), f (tup p.1 - tup p.2) = 0 := by
      refine Finset.sum_eq_zero fun ⟨x, y⟩ hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, mem_strictPairs] at hp
      rcases hp with ⟨⟨⟨_, hlt⟩, hx0⟩, hx1⟩
      have hx0' : x.1 ≠ 0 := fun hv ↦ hx0 (Fin.ext hv)
      have hx1' : x.1 ≠ 1 := fun hv ↦ hx1 (Fin.ext hv)
      have hy0' : y.1 ≠ 0 := by
        have : x.1 < y.1 := hlt
        omega
      have hy1' : y.1 ≠ 1 := by
        have : x.1 < y.1 := hlt
        omega
      simp [tup, hx0', hx1', hy0', hy1', hf0]
    rw [hpart_b, hpart_c, add_zero, ← add_assoc]
  have hsingle : ∑ i : Fin m, f (tup i) = f a + f b + (m - 2) • f c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi1_mem]
    have h0 : f (tup i₀) = f a := by simp [tup, i₀]
    have h1 : f (tup i₁) = f b := by simp [tup, i₁]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f (tup i) = (m - 2) • f c := by
      have heq : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, f (tup i) = f c := by
        intro i hi
        have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
        have hne0 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hv0 : i.1 ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
        have hv1 : i.1 ≠ 1 := fun hv ↦ hne1 (Fin.ext hv)
        simp [tup, hv0, hv1]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [h0, h1, hrest, add_assoc]
  rw [multiQuadraticDefect_def, hsum, hpairs, hsingle]
  abel


end MultiQuadraticProbe

end Papers.arxiv_2410_09082
