module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Translated
   Product and Answering Sahasrabudhe's Conjecture", arXiv:2412.17868 (v3),
   https://arxiv.org/abs/2412.17868v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17868.Defs
public import Papers.arxiv_2412_17868.IPLemmas
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Monochromatic Translated Products and Disproof of Sahasrabudhe's Conjecture

Formalization of Theorem 1 and its consequences from Sayan Goswami's paper
*Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture* (`arXiv:2412.17868v3`):
every finite coloring of the positive integers contains a monochromatic translated product
`{a, b, a * b, a * (b + 1)}`, thereby refuting Sahasrabudhe's 2017 conjecture on
`{a, b, a * (b + 1)}` and establishing the quotient version `{x, y, x + y, y / x}` of
Hindman's conjecture.

## Main declarations

- `Papers.arxiv_2412_17868.exists_mono_translatedProduct_pnat`: monochromatic translated product
  theorem for arbitrary finite colorings of `ℕ+`.
- `Papers.arxiv_2412_17868.isWeaklyPartitionRegular_translatedProductFamily`: weak partition
  regularity of `translatedProductFamily`.
- `Papers.arxiv_2412_17868.exists_mono_translatedProduct_left`,
  `Papers.arxiv_2412_17868.exists_mono_translatedProduct_right`: left `{a, b, a * b, (a + 1) * b}`
  and right `{a, b, a * b, a * (b + 1)}` variants on `ℕ+`.
- `Papers.arxiv_2412_17868.exists_mono_translatedProduct_nat`: positive-`ℕ` version.
- `Papers.arxiv_2412_17868.exists_translatedProduct_subset_of_finite_cover`,
  `Papers.arxiv_2412_17868.exists_translatedProduct_subset_of_finite_partition`: finite-cover
  and finite-partition formulations.
- `Papers.arxiv_2412_17868.exists_mono_hindmanQuotient_pnat`,
  `Papers.arxiv_2412_17868.isWeaklyPartitionRegular_hindmanQuotientFamily`,
  `Papers.arxiv_2412_17868.exists_mono_hindmanQuotient_nat`,
  `Papers.arxiv_2412_17868.exists_mono_hindmanQuotient_rat`: Hindman quotient configuration
  `{x, y, x + y, y / x}` theorems on `ℕ+`, `ℕ`, and `ℚ`.
- `Papers.arxiv_2412_17868.exists_mono_sahasrabudheTriple_pnat`,
  `Papers.arxiv_2412_17868.exists_mono_sahasrabudheTriple_nat`,
  `Papers.arxiv_2412_17868.exists_mono_sahasrabudheTriple_left`,
  `Papers.arxiv_2412_17868.isWeaklyPartitionRegular_sahasrabudheFamily`,
  `Papers.arxiv_2412_17868.not_sahasrabudheConjecture`: disproof of Sahasrabudhe's conjecture.
- `Papers.arxiv_2412_17868.exists_mono_mul_schur_pnat`,
  `Papers.arxiv_2412_17868.exists_mono_add_schur_pnat`: multiplicative and additive Schur
  corollaries on `ℕ+`.
- `Papers.arxiv_2412_17868.isIPSet_even_pnat`,
  `Papers.arxiv_2412_17868.twoAdicParityColoringPNat`,
  `Papers.arxiv_2412_17868.not_isMonochromatic_twoAdicParity_one_one`,
  `Papers.arxiv_2412_17868.isMonochromatic_twoAdicParity_one_three`,
  `Papers.arxiv_2412_17868.isMonochromatic_translatedProduct_zero`: intended-domain non-vacuity
  and sharpness witnesses.

## Source correspondence

- Section 1 (`Sayan__1_.tex:110`): `exists_mono_mul_schur_pnat`, `exists_mono_add_schur_pnat`.
- Abstract and Section 1 (`Sayan__1_.tex:96, 118-122`):
  `exists_mono_hindmanQuotient_pnat`, `isWeaklyPartitionRegular_hindmanQuotientFamily`,
  `exists_mono_hindmanQuotient_nat`, `exists_mono_hindmanQuotient_rat`,
  `exists_mono_sahasrabudheTriple_pnat`, `exists_mono_sahasrabudheTriple_nat`,
  `exists_mono_sahasrabudheTriple_left`, `isWeaklyPartitionRegular_sahasrabudheFamily`,
  `not_sahasrabudheConjecture`.
- Section 1 & 2 (`Sayan__1_.tex:104, 128-130, 221-310`, Theorem 1):
  `exists_mono_translatedProduct_pnat`, `isWeaklyPartitionRegular_translatedProductFamily`,
  `exists_mono_translatedProduct_left`, `exists_mono_translatedProduct_right`,
  `exists_mono_translatedProduct_nat`, `exists_translatedProduct_subset_of_finite_cover`,
  `exists_translatedProduct_subset_of_finite_partition`.
-/

public section

namespace Papers.arxiv_2412_17868

/-! ### 1. Inductive `IP`-chain descent and translated product theorem -/

section MainTheorem

private noncomputable def ipStepNext {κ : Type*} [Finite κ] (c : ℕ+ → κ)
    (D : Set ℕ+) (hD : D.IsIPSet) :
    {q : ℕ+ × κ × Set ℕ+ //
      q.1 ∈ D ∧ q.2.2.IsIPSet ∧
      q.2.2 =
        Set.leftPreimageSet q.1 (Set.leftAddPreimageSet q.1 D ∩ D) ∩
          {z : ℕ+ | c z = q.2.1}} := by
  classical
  have hy_ex := exists_mem_isIPSet_leftAddPreimageSet_inter hD
  let y : ℕ+ := hy_ex.choose
  have hyD : y ∈ D := hy_ex.choose_spec.1
  have hy_ip : (Set.leftAddPreimageSet y D ∩ D).IsIPSet := hy_ex.choose_spec.2
  have hpre_ip : (Set.leftPreimageSet y (Set.leftAddPreimageSet y D ∩ D)).IsIPSet :=
    isIPSet_leftPreimageSet hy_ip y
  have hcol_ex := exists_mono_isIPSet_subset hpre_ip c
  let col : κ := hcol_ex.choose
  let D' : Set ℕ+ :=
    Set.leftPreimageSet y (Set.leftAddPreimageSet y D ∩ D) ∩ {z : ℕ+ | c z = col}
  exact ⟨(y, col, D'), hyD, hcol_ex.choose_spec, rfl⟩

private lemma prod_Ioc_mem_of_mem {D : ℕ → Set ℕ+} {y : ℕ → ℕ+}
    (hstep : ∀ m : ℕ, ∀ z ∈ D (m + 1), y (m + 1) * z ∈ D m)
    {j m : ℕ} (hjm : j ≤ m) {z : ℕ+} (hz : z ∈ D m) :
    z * (∏ t ∈ Finset.Ioc j m, y t) ∈ D j := by
  induction m, hjm using Nat.le_induction generalizing z with
  | base =>
    simpa [Finset.Ioc_self] using hz
  | succ m hm ih =>
    have hz_prev : z * y (m + 1) ∈ D m := by
      rw [mul_comm]
      exact hstep m z hz
    have hres := ih hz_prev
    rw [Finset.prod_Ioc_succ_top hm, mul_comm (∏ k ∈ Finset.Ioc j m, y k) (y (m + 1))]
    simpa [mul_assoc] using hres

private lemma pnat_add_mul_eq (x y : ℕ+) : y + y * x = y * (x + 1) := by
  apply Subtype.ext
  change (y : ℕ) + (y : ℕ) * (x : ℕ) = (y : ℕ) * ((x : ℕ) + 1)
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- For any finite coloring `c : ℕ+ → κ`, there exist `a, b : ℕ+` such that
`{a, b, a * b, a * (b + 1)}` is monochromatic under `c`. -/
theorem exists_mono_translatedProduct_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c (translatedProductSet a b) := by
  classical
  obtain ⟨i0, hi0⟩ := exists_mono_isIPSet_subset Set.isIPSet_univ c
  let D0 : Set ℕ+ := {z : ℕ+ | c z = i0}
  have hD0 : D0.IsIPSet := by
    simpa [D0, Set.univ_inter] using hi0
  let state : ℕ → {D : Set ℕ+ // D.IsIPSet} :=
    Nat.rec ⟨D0, hD0⟩ (fun _ s ↦
      ⟨(ipStepNext c s.1 s.2).1.2.2, (ipStepNext c s.1 s.2).2.2.1⟩)
  let D : ℕ → Set ℕ+ := fun m ↦ (state m).1
  let y : ℕ → ℕ+ := fun m ↦ match m with
    | 0 => 1
    | k + 1 => (ipStepNext c (state k).1 (state k).2).1.1
  let i : ℕ → κ := fun m ↦ match m with
    | 0 => i0
    | k + 1 => (ipStepNext c (state k).1 (state k).2).1.2.1
  have hD_ip : ∀ m : ℕ, (D m).IsIPSet := fun m ↦ (state m).2
  have hy_mem : ∀ m : ℕ, y (m + 1) ∈ D m :=
    fun m ↦ (ipStepNext c (state m).1 (state m).2).2.1
  have hD_succ : ∀ m : ℕ, D (m + 1) =
      Set.leftPreimageSet (y (m + 1)) (Set.leftAddPreimageSet (y (m + 1)) (D m) ∩ D m) ∩
        {z : ℕ+ | c z = i (m + 1)} :=
    fun m ↦ (ipStepNext c (state m).1 (state m).2).2.2.2
  have hcolor_of_mem : ∀ m : ℕ, ∀ z ∈ D m, c z = i m := by
    intro m z hz
    cases m with
    | zero => exact hz
    | succ k =>
      rw [hD_succ k] at hz
      exact hz.2
  have hmul_mem : ∀ m : ℕ, ∀ z ∈ D (m + 1), y (m + 1) * z ∈ D m := by
    intro m z hz
    rw [hD_succ m] at hz
    have hpre : y (m + 1) * z ∈ Set.leftAddPreimageSet (y (m + 1)) (D m) ∩ D m :=
      (Set.mem_leftPreimageSet_iff).mp hz.1
    exact hpre.2
  have hadd_mem : ∀ m : ℕ, ∀ z ∈ D (m + 1), y (m + 1) * (z + 1) ∈ D m := by
    intro m z hz
    rw [hD_succ m] at hz
    have hpre : y (m + 1) * z ∈ Set.leftAddPreimageSet (y (m + 1)) (D m) ∩ D m :=
      (Set.mem_leftPreimageSet_iff).mp hz.1
    have hshift : y (m + 1) + y (m + 1) * z ∈ D m :=
      (Set.mem_leftAddPreimageSet_iff).mp hpre.1
    simpa [pnat_add_mul_eq] using hshift
  obtain ⟨k₁, k₂, hne, hik⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ i (k + 1))
  have hjn_ex : ∃ j n : ℕ, 1 ≤ j ∧ j < n ∧ i j = i n := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨k₁ + 1, k₂ + 1, Nat.succ_le_succ (Nat.zero_le k₁), Nat.succ_lt_succ hlt, hik⟩
    · exact ⟨k₂ + 1, k₁ + 1, Nat.succ_le_succ (Nat.zero_le k₂), Nat.succ_lt_succ hgt, hik.symm⟩
  obtain ⟨j, n, _, hjn, hijn⟩ := hjn_ex
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le j) hjn
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have hj_le : j ≤ n' := Nat.le_of_lt_succ hjn
  obtain ⟨xs, hxs⟩ := hD_ip (n' + 1)
  let b : ℕ+ := xs.head
  have hb_mem : b ∈ D (n' + 1) := hxs b (Hindman.FS.head xs)
  let a : ℕ+ := ∏ t ∈ Finset.Ioc j (n' + 1), y t
  have ha_eq : a = y (n' + 1) * ∏ t ∈ Finset.Ioc j n', y t := by
    dsimp only [a]
    rw [Finset.prod_Ioc_succ_top hj_le, mul_comm]
  have hb_col : c b = i j := (hcolor_of_mem (n' + 1) b hb_mem).trans hijn.symm
  have ha_mem_Dj : a ∈ D j := by
    rw [ha_eq]
    exact prod_Ioc_mem_of_mem hmul_mem hj_le (hy_mem n')
  have ha_col : c a = i j := hcolor_of_mem j a ha_mem_Dj
  have hab_mem_Dj : a * b ∈ D j := by
    rw [mul_comm]
    exact prod_Ioc_mem_of_mem hmul_mem (Nat.le_succ_of_le hj_le) hb_mem
  have hab_col : c (a * b) = i j := hcolor_of_mem j (a * b) hab_mem_Dj
  have ha1b_mem_Dj : a * (b + 1) ∈ D j := by
    have hhead : y (n' + 1) * (b + 1) ∈ D n' := hadd_mem n' b hb_mem
    have hprod := prod_Ioc_mem_of_mem hmul_mem hj_le hhead
    rw [ha_eq, mul_right_comm]
    exact hprod
  have ha1b_col : c (a * (b + 1)) = i j := hcolor_of_mem j (a * (b + 1)) ha1b_mem_Dj
  exact ⟨a, b, isMonochromatic_translatedProductSet_iff.mpr
    ⟨i j, ha_col, hb_col, hab_col, ha1b_col⟩⟩

/-- The translated product family `{{a, b, a * b, a * (b + 1)} | a, b ∈ ℕ+}` is weakly partition
regular. -/
theorem isWeaklyPartitionRegular_translatedProductFamily :
    IsWeaklyPartitionRegular translatedProductFamily := by
  rw [isWeaklyPartitionRegular_iff]
  intro κ _ c
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c
  exact ⟨translatedProductSet a b, mem_translatedProductFamily_iff.mpr ⟨a, b, rfl⟩, hmono⟩

/-- Every finite coloring of `ℕ+` admits `a, b : ℕ+` such that `{a, b, a * b, (a + 1) * b}` is
monochromatic. -/
theorem exists_mono_translatedProduct_left {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c {a, b, a * b, (a + 1) * b} := by
  obtain ⟨x, y, hmono⟩ := exists_mono_translatedProduct_pnat c
  obtain ⟨col, hx, hy, hxy, hxy1⟩ := isMonochromatic_translatedProductSet_iff.mp hmono
  refine ⟨y, x, isMonochromatic_iff.mpr ⟨col, fun z hz ↦ ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hy
  · exact hx
  · rw [mul_comm]; exact hxy
  · rw [mul_comm]; exact hxy1

/-- Every finite coloring of `ℕ+` admits `a, b : ℕ+` such that `{a, b, a * b, a * (b + 1)}` is
monochromatic. -/
theorem exists_mono_translatedProduct_right {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c {a, b, a * b, a * (b + 1)} := by
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c
  rw [translatedProductSet_def] at hmono
  exact ⟨a, b, hmono⟩

/-- Every finite coloring of `ℕ` admits positive integers `a, b > 0` with
`{a, b, a * b, a * (b + 1)}` monochromatic. -/
theorem exists_mono_translatedProduct_nat {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ IsMonochromatic c {a, b, a * b, a * (b + 1)} := by
  let c' : ℕ+ → κ := fun n ↦ c (n : ℕ)
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c'
  obtain ⟨col, ha, hb, hab, hab1⟩ := isMonochromatic_translatedProductSet_iff.mp hmono
  refine ⟨(a : ℕ), (b : ℕ), a.2, b.2, isMonochromatic_iff.mpr ⟨col, fun z hz ↦ ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hab
  · exact hab1

/-- If `ℕ+` is covered by finitely many sets `A 0, ..., A (r - 1)`, then some `A i` contains
`{a, b, a * b, a * (b + 1)}`. -/
theorem exists_translatedProduct_subset_of_finite_cover {r : ℕ} (A : Fin r → Set ℕ+)
    (hcov : (⋃ i, A i) = Set.univ) :
    ∃ i : Fin r, ∃ a b : ℕ+, translatedProductSet a b ⊆ A i := by
  obtain ⟨i, F, hF, hsub⟩ :=
    isWeaklyPartitionRegular_iff_finite_cover.mp
      isWeaklyPartitionRegular_translatedProductFamily r A hcov
  obtain ⟨a, b, rfl⟩ := mem_translatedProductFamily_iff.mp hF
  exact ⟨i, a, b, hsub⟩

/-- If `ℕ+` is partitioned into finitely many pairwise disjoint sets `A 0, ..., A (r - 1)`,
then some `A i` contains `{a, b, a * b, a * (b + 1)}`. -/
theorem exists_translatedProduct_subset_of_finite_partition {r : ℕ} (A : Fin r → Set ℕ+)
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcov : (⋃ i, A i) = Set.univ) :
    ∃ i : Fin r, ∃ a b : ℕ+, translatedProductSet a b ⊆ A i := by
  obtain ⟨i, F, hF, hsub⟩ :=
    isWeaklyPartitionRegular_iff_finite_partition.mp
      isWeaklyPartitionRegular_translatedProductFamily r A hdisj hcov
  obtain ⟨a, b, rfl⟩ := mem_translatedProductFamily_iff.mp hF
  exact ⟨i, a, b, hsub⟩

end MainTheorem

/-! ### 2. Quotient version of Hindman's conjecture -/

section HindmanQuotient

/-- Quotient version of Hindman's theorem on `ℕ+`: every finite coloring of `ℕ+` admits
`x, y : ℕ+` with `x ∣ y` such that `{x, y, x + y, y / x}` is monochromatic. -/
theorem exists_mono_hindmanQuotient_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (x y : ℕ+) (hdiv : (x : ℕ) ∣ (y : ℕ)),
      IsMonochromatic c (hindmanQuotientSet x y hdiv) := by
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c
  refine ⟨a, a * b, ⟨(b : ℕ), rfl⟩, ?_⟩
  rw [hindmanQuotientSet_mul_eq]
  exact hmono

/-- The family of Hindman quotient configurations `{{x, y, x + y, y / x} | x, y ∈ ℕ+, x ∣ y}`
is weakly partition regular. -/
theorem isWeaklyPartitionRegular_hindmanQuotientFamily :
    IsWeaklyPartitionRegular hindmanQuotientFamily := by
  rw [hindmanQuotientFamily_eq_translatedProductFamily]
  exact isWeaklyPartitionRegular_translatedProductFamily

/-- Positive natural-number formulation of the monochromatic Hindman quotient configuration
`{x, y, x + y, y / x}`. -/
theorem exists_mono_hindmanQuotient_nat {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ y ∧ IsMonochromatic c {x, y, x + y, y / x} := by
  let c' : ℕ+ → κ := fun n ↦ c (n : ℕ)
  obtain ⟨x, y, hdiv, hmono⟩ := exists_mono_hindmanQuotient_pnat c'
  obtain ⟨col, hx, hy, hxy, hq⟩ := isMonochromatic_hindmanQuotientSet_iff.mp hmono
  refine ⟨(x : ℕ), (y : ℕ), x.2, y.2, hdiv, isMonochromatic_iff.mpr ⟨col, fun z hz ↦ ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hxy
  · exact hq

/-- Rational-coloring formulation of the monochromatic Hindman quotient configuration
`{x, y, x + y, y / x}` with `x, y : ℕ+` and `x ∣ y`. -/
theorem exists_mono_hindmanQuotient_rat {κ : Type*} [Finite κ] (c : ℚ → κ) :
    ∃ x y : ℕ+, (x : ℕ) ∣ (y : ℕ) ∧
      IsMonochromatic c {(x : ℚ), (y : ℚ), (x : ℚ) + (y : ℚ), (y : ℚ) / (x : ℚ)} := by
  let c' : ℕ+ → κ := fun n ↦ c ((n : ℕ) : ℚ)
  obtain ⟨x, y, hdiv, hmono⟩ := exists_mono_hindmanQuotient_pnat c'
  obtain ⟨col, hx, hy, hxy, hq⟩ := isMonochromatic_hindmanQuotientSet_iff.mp hmono
  refine ⟨x, y, hdiv, isMonochromatic_iff.mpr ⟨col, fun z hz ↦ ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hx
  · exact hy
  · simpa [c', PNat.add_coe, Nat.cast_add] using hxy
  · have hq' : c (((y : ℕ) / (x : ℕ) : ℕ) : ℚ) = col := hq
    simpa [Rat.natCast_div (y : ℕ) (x : ℕ) hdiv] using hq'

end HindmanQuotient

/-! ### 3. Disproof of Sahasrabudhe's conjecture and Schur corollaries -/

section Consequences

/-- Every finite coloring of `ℕ+` admits a monochromatic Sahasrabudhe triple
`{a, b, a * (b + 1)}`. -/
theorem exists_mono_sahasrabudheTriple_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c (sahasrabudheTripleSet a b) := by
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c
  exact ⟨a, b, hmono.mono (sahasrabudheTripleSet_subset_translatedProductSet a b)⟩

/-- Positive natural-number formulation of the monochromatic Sahasrabudhe triple theorem
`{a, b, a * (b + 1)}`. -/
theorem exists_mono_sahasrabudheTriple_nat {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ IsMonochromatic c {a, b, a * (b + 1)} := by
  obtain ⟨a, b, ha, hb, hmono⟩ := exists_mono_translatedProduct_nat c
  refine ⟨a, b, ha, hb, hmono.mono fun z hz ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp

/-- Symmetric `ℕ+` formulation of the monochromatic Sahasrabudhe triple `{a, b, b * (a + 1)}`. -/
theorem exists_mono_sahasrabudheTriple_left {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c {a, b, b * (a + 1)} := by
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_left c
  refine ⟨a, b, hmono.mono fun z hz ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simp
  · simp
  · rw [mul_comm b (a + 1)]
    simp

/-- The family of Sahasrabudhe triples `{{a, b, a * (b + 1)} | a, b ∈ ℕ+}` is weakly partition
regular. -/
theorem isWeaklyPartitionRegular_sahasrabudheFamily :
    IsWeaklyPartitionRegular sahasrabudheFamily := by
  rw [isWeaklyPartitionRegular_iff]
  intro κ _ c
  obtain ⟨a, b, hmono⟩ := exists_mono_sahasrabudheTriple_pnat c
  exact ⟨sahasrabudheTripleSet a b, mem_sahasrabudheFamily_iff.mpr ⟨a, b, rfl⟩, hmono⟩

/-- No finite coloring of `ℕ+` avoids every monochromatic triple `{a, b, a * (b + 1)}`, refuting
Sahasrabudhe's conjecture. -/
theorem not_sahasrabudheConjecture : ¬ SahasrabudheConjecture := by
  intro h
  exact (sahasrabudheConjecture_iff_not_isWeaklyPartitionRegular.mp h)
    isWeaklyPartitionRegular_sahasrabudheFamily

/-- Multiplicative Schur theorem on `ℕ+`: every finite coloring of `ℕ+` admits `a, b : ℕ+` with
`{a, b, a * b}` monochromatic. -/
theorem exists_mono_mul_schur_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c {a, b, a * b} := by
  obtain ⟨a, b, hmono⟩ := exists_mono_translatedProduct_pnat c
  refine ⟨a, b, hmono.mono fun z hz ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp

/-- Additive Schur theorem on `ℕ+`: every finite coloring of `ℕ+` admits `a, b : ℕ+` with
`{a, b, a + b}` monochromatic. -/
theorem exists_mono_add_schur_pnat {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, IsMonochromatic c {a, b, a + b} := by
  obtain ⟨col, hcol_ip⟩ := exists_mono_isIPSet_subset Set.isIPSet_univ c
  obtain ⟨b, hb_mem, hshift_ip⟩ := exists_mem_isIPSet_leftAddPreimageSet_inter hcol_ip
  obtain ⟨xs, hxs⟩ := hshift_ip
  let a : ℕ+ := xs.head
  have ha_shift : a ∈ Set.leftAddPreimageSet b (Set.univ ∩ {x : ℕ+ | c x = col}) ∩
      (Set.univ ∩ {x : ℕ+ | c x = col}) := hxs a (Hindman.FS.head xs)
  have ha_col : c a = col := ha_shift.2.2
  have hb_col : c b = col := hb_mem.2
  have hab_mem := (Set.mem_leftAddPreimageSet_iff).mp ha_shift.1
  have hab_col : c (a + b) = col := by
    rw [add_comm]
    exact hab_mem.2
  refine ⟨a, b, isMonochromatic_iff.mpr ⟨col, fun z hz ↦ ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ha_col
  · exact hb_col
  · exact hab_col

end Consequences

/-! ### 4. Intended-domain non-vacuity and sharpness witnesses -/

section NonVacuity

/-- The set of positive even integers is an `IP`-set in `ℕ+` distinct from `Set.univ`. -/
theorem isIPSet_even_pnat :
    ({n : ℕ+ | 2 ∣ (n : ℕ)}.IsIPSet) ∧ ({n : ℕ+ | 2 ∣ (n : ℕ)} ≠ Set.univ) := by
  constructor
  · refine ⟨Stream'.const 2, fun s hs ↦ ?_⟩
    obtain ⟨H, _, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    rw [Set.mem_ofPred_eq, ← hsum]
    refine Finset.dvd_sum fun t _ ↦ ?_
    exact dvd_refl 2
  · intro h
    have h1 : (1 : ℕ+) ∈ {n : ℕ+ | 2 ∣ (n : ℕ)} := by rw [h]; trivial
    simp at h1

/-- The `2`-adic valuation parity coloring `n ↦ v₂(n) mod 2` on `ℕ+`. -/
def twoAdicParityColoringPNat (n : ℕ+) : Fin 2 :=
  ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Definitional unfolding of `twoAdicParityColoringPNat`. -/
theorem twoAdicParityColoringPNat_def :
    twoAdicParityColoringPNat =
      fun n : ℕ+ ↦ ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by rfl

@[simp, grind =] theorem twoAdicParityColoringPNat_apply (n : ℕ+) :
    twoAdicParityColoringPNat n =
      ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by rfl

/-- `twoAdicParityColoringPNat` is surjective onto `Fin 2`. -/
theorem twoAdicParityColoringPNat_surjective :
    Function.Surjective twoAdicParityColoringPNat := by
  rintro ⟨_ | _ | _, _⟩
  · exact ⟨1, by ext; simp [twoAdicParityColoringPNat]⟩
  · exact ⟨2, by ext; simp [twoAdicParityColoringPNat, Nat.Prime.factorization_self Nat.prime_two]⟩
  · omega

/-- Under `twoAdicParityColoringPNat`, `(1, 1)` fails monochromaticity on `{1, 1, 1, 2}`
(and on `{1, 1, 2}`), showing nontriviality of the translated product theorem. -/
theorem not_isMonochromatic_twoAdicParity_one_one :
    ¬ IsMonochromatic twoAdicParityColoringPNat (translatedProductSet 1 1) ∧
      ¬ IsMonochromatic twoAdicParityColoringPNat (sahasrabudheTripleSet 1 1) := by
  have h1 : twoAdicParityColoringPNat 1 = 0 := by
    ext; simp [twoAdicParityColoringPNat]
  have h2 : twoAdicParityColoringPNat 2 = 1 := by
    ext; simp [twoAdicParityColoringPNat, Nat.Prime.factorization_self Nat.prime_two]
  constructor
  · intro hmono
    obtain ⟨col, hcol1, _, _, hcol2⟩ := isMonochromatic_translatedProductSet_iff.mp hmono
    have h12 : twoAdicParityColoringPNat 1 = twoAdicParityColoringPNat 2 := by
      have hmul : (1 : ℕ+) * (1 + 1) = 2 := rfl
      rw [hmul] at hcol2
      exact hcol1.trans hcol2.symm
    rw [h1, h2] at h12
    exact Fin.zero_ne_one h12
  · intro hmono
    obtain ⟨col, hcol1, _, hcol2⟩ := isMonochromatic_sahasrabudheTripleSet_iff.mp hmono
    have h12 : twoAdicParityColoringPNat 1 = twoAdicParityColoringPNat 2 := by
      have hmul : (1 : ℕ+) * (1 + 1) = 2 := rfl
      rw [hmul] at hcol2
      exact hcol1.trans hcol2.symm
    rw [h1, h2] at h12
    exact Fin.zero_ne_one h12

/-- Under the surjective `2`-coloring `twoAdicParityColoringPNat`, `(a, b) = (1, 3)` gives a
genuine monochromatic translated product `{1, 3, 3, 4}` and Hindman quotient pattern
`{1, 3, 4, 3}` (since `v₂(1) = v₂(3) = 0` and `v₂(4) = 2`). -/
theorem isMonochromatic_twoAdicParity_one_three :
    IsMonochromatic twoAdicParityColoringPNat (translatedProductSet 1 3) ∧
      IsMonochromatic twoAdicParityColoringPNat (hindmanQuotientSet 1 3 (by decide)) := by
  have h1 : twoAdicParityColoringPNat 1 = 0 := by
    ext; simp [twoAdicParityColoringPNat]
  have h3 : twoAdicParityColoringPNat 3 = 0 := by
    ext
    have hf3 : (3 : ℕ).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    simp [twoAdicParityColoringPNat, hf3]
  have h4 : twoAdicParityColoringPNat 4 = 0 := by
    ext
    have hf4 : (4 : ℕ).factorization 2 = 2 := by
      have h4eq : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h4eq, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    simp [twoAdicParityColoringPNat, hf4]
  refine ⟨isMonochromatic_translatedProductSet_iff.mpr ⟨0, h1, h3, ?_, ?_⟩,
    isMonochromatic_hindmanQuotientSet_iff.mpr ⟨0, h1, h3, ?_, ?_⟩⟩
  · have h13 : (1 : ℕ+) * 3 = 3 := rfl
    rw [h13]
    exact h3
  · have h14 : (1 : ℕ+) * (3 + 1) = 4 := rfl
    rw [h14]
    exact h4
  · have h13 : (1 : ℕ+) + 3 = 4 := rfl
    rw [h13]
    exact h4
  · have h31 : Nat.toPNat (((3 : ℕ+) : ℕ) / ((1 : ℕ+) : ℕ))
        (Nat.div_pos (Nat.le_of_dvd (3 : ℕ+).pos (by decide)) (1 : ℕ+).pos) = 3 := by
      apply PNat.eq
      decide
    rw [h31]
    exact h3

/-- Sharpness of the positivity guard `0 < a ∧ 0 < b` in `exists_mono_translatedProduct_nat`:
allowing `a = 0, b = 0` collapses `{a, b, a * b, a * (b + 1)}` to `{0}`, which is trivially
monochromatic under every coloring `c : ℕ → κ`. -/
theorem isMonochromatic_translatedProduct_zero {κ : Type*} (c : ℕ → κ) :
    IsMonochromatic c {0, 0, 0 * 0, 0 * (0 + 1)} := by
  refine isMonochromatic_iff.mpr ⟨c 0, fun z hz ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_mul] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> rfl

end NonVacuity

end Papers.arxiv_2412_17868
