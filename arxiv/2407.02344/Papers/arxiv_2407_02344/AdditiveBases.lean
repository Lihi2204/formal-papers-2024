module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guangping Liang, Yu Zhang, and Haode Zuo, "Additive and subtractive bases of Z_m in average",
arXiv:2407.02344 (v1, 2024-07-02), https://arxiv.org/abs/2407.02344. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02344.Defs
public import Papers.arxiv_2407_02344.PrimeExtraction

/-!
# Additive Bases of `ZMod m` in Average: Upper Bound $\limsup_{m \to \infty} \ell_m \le 144$

This module formalizes Chen's quadratic-set construction in `ZMod p × ZMod p`, additive bases of
`ZMod (2 * p ^ 2)` of cardinality at most `12 * p` for primes `p > 11`, the doubling transition
between additive bases of `ZMod m₁` and `ZMod m₂`, and the main asymptotic upper bound
`Filter.limsup Papers.arxiv_2407_02344.minAvgAddRepSeq Filter.atTop ≤ 144`.

## Main declarations

* `Papers.arxiv_2407_02344.chenQuadSet`, `Papers.arxiv_2407_02344.chenQuadSet_def`,
  `Papers.arxiv_2407_02344.chenQuadSet_eq_image_univ`,
  `Papers.arxiv_2407_02344.mem_chenQuadSet_iff`, `Papers.arxiv_2407_02344.card_chenQuadSet`:
  the quadratic set `Q_k = {(u, k * u^2) | u ∈ ZMod p}` in `ZMod p × ZMod p`.
* `Papers.arxiv_2407_02344.chenQuadUnion`, `Papers.arxiv_2407_02344.chenQuadUnion_def`,
  `Papers.arxiv_2407_02344.mem_chenQuadUnion_iff`,
  `Papers.arxiv_2407_02344.card_chenQuadUnion_le`:
  the union `Q_{m + 1} ∪ Q_{m(m + 1)} ∪ Q_{2m}` of cardinality at most `3 * p`.
* `Papers.arxiv_2407_02344.chenQuadUnion_addConvolution_bounds`,
  `Papers.arxiv_2407_02344.chenQuadUnion_addConvolution_bounds_of_legendreSym`,
  `Papers.arxiv_2407_02344.chenQuadUnion_addRepCount_bounds`:
  representation bounds `1 ≤ σ_B(c, d) ≤ 16` in `ZMod p × ZMod p`.
* `Papers.arxiv_2407_02344.exists_addBasis_two_mul_sq_of_prime_gt_eleven`,
  `Papers.arxiv_2407_02344.exists_addBasisFinsets_two_mul_sq_of_prime_gt_eleven`:
  existence of an additive basis `A ⊆ ZMod (2 * p ^ 2)` with `#A ≤ 12 * p` for primes `p > 11`.
* `Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul`:
  transfer of an additive basis of `ZMod m₁` to an additive basis of `ZMod m₂` of size at most
  `2 * #A` whenever `0 < m₁` and `0 < m₂ < 2 * m₁` (generalizing `(2 - ε) * m₁ < m₂ < 2 * m₁`).
* `Papers.arxiv_2407_02344.limsup_minAvgAddRepSeq_le`:
  the main upper bound `Filter.limsup Papers.arxiv_2407_02344.minAvgAddRepSeq Filter.atTop ≤ 144`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2407.02344v1`):

* Section 2, `Q_k` and `B = Q_{m + 1} ∪ Q_{m(m + 1)} ∪ Q_{2m}`:
  `Papers.arxiv_2407_02344.chenQuadSet`, `Papers.arxiv_2407_02344.chenQuadUnion`.
* Section 2, Lemma 2.1: `Papers.arxiv_2407_02344.chenQuadUnion_addConvolution_bounds`,
  `Papers.arxiv_2407_02344.chenQuadUnion_addConvolution_bounds_of_legendreSym`,
  `Papers.arxiv_2407_02344.chenQuadUnion_addRepCount_bounds`.
* Section 2, Lemma 2.4: `Papers.arxiv_2407_02344.exists_addBasis_two_mul_sq_of_prime_gt_eleven`,
  `Papers.arxiv_2407_02344.exists_addBasisFinsets_two_mul_sq_of_prime_gt_eleven`.
* Section 2, Lemma 2.5: `Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul`.
* Section 1 and Section 2, Theorem 1.1: `Papers.arxiv_2407_02344.limsup_minAvgAddRepSeq_le`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2407_02344

/-! ### 1. Chen Quadratic Sets and Representation Bounds -/

section ChenQuad

/-- The quadratic subset `{(u, k * u^2) | u ∈ ZMod p}` of `ZMod p × ZMod p`. -/
def chenQuadSet (p : ℕ) (k : ℤ) : Finset (ZMod p × ZMod p) :=
  (Finset.range p).image fun u : ℕ ↦ ((u : ZMod p), (k : ZMod p) * (u : ZMod p) ^ 2)

/-- Definitional unfolding of `ZMod.chenQuadSet`. -/
theorem chenQuadSet_def (p : ℕ) (k : ℤ) :
    chenQuadSet p k =
      (Finset.range p).image fun u : ℕ ↦ ((u : ZMod p), (k : ZMod p) * (u : ZMod p) ^ 2) :=
  rfl

/-- For `p ≥ 1`, `ZMod.chenQuadSet p k` equals the image of `Finset.univ : Finset (ZMod p)`
under `u ↦ (u, (k : ZMod p) * u ^ 2)`. -/
theorem chenQuadSet_eq_image_univ (p : ℕ) [NeZero p] (k : ℤ) :
    chenQuadSet p k =
      (Finset.univ : Finset (ZMod p)).image fun u ↦ (u, (k : ZMod p) * u ^ 2) := by
  ext ⟨u, v⟩
  simp only [chenQuadSet_def, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨(a : ZMod p), ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a.val, ZMod.val_lt a, ?_⟩
    simpa [ZMod.natCast_zmod_val] using ha

/-- Membership characterization of `ZMod.chenQuadSet` for `p ≥ 1`. -/
@[simp, grind =]
theorem mem_chenQuadSet_iff {p : ℕ} [NeZero p] {k : ℤ} {x : ZMod p × ZMod p} :
    x ∈ chenQuadSet p k ↔ x.2 = (k : ZMod p) * x.1 ^ 2 := by
  rw [chenQuadSet_eq_image_univ]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    have hu1 : u = x.1 := congrArg Prod.fst hu
    have hu2 : (k : ZMod p) * u ^ 2 = x.2 := congrArg Prod.snd hu
    rw [← hu1, hu2]
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

/-- Cardinality of `ZMod.chenQuadSet p k` equals `p` for `p ≥ 1`. -/
theorem card_chenQuadSet (p : ℕ) [NeZero p] (k : ℤ) : #(chenQuadSet p k) = p := by
  rw [chenQuadSet_eq_image_univ, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro u₁ u₂ h
  exact congrArg Prod.fst h

/-- Union of the three quadratic sets `Q_{m + 1} ∪ Q_{m(m + 1)} ∪ Q_{2m}` in
`ZMod p × ZMod p`. -/
def chenQuadUnion (p : ℕ) (m : ℤ) : Finset (ZMod p × ZMod p) :=
  chenQuadSet p (m + 1) ∪ chenQuadSet p (m * (m + 1)) ∪ chenQuadSet p (2 * m)

/-- Definitional unfolding of `ZMod.chenQuadUnion`. -/
theorem chenQuadUnion_def (p : ℕ) (m : ℤ) :
    chenQuadUnion p m =
      chenQuadSet p (m + 1) ∪ chenQuadSet p (m * (m + 1)) ∪ chenQuadSet p (2 * m) :=
  rfl

/-- Membership characterization of `ZMod.chenQuadUnion`. -/
theorem mem_chenQuadUnion_iff {p : ℕ} {m : ℤ} {x : ZMod p × ZMod p} :
    x ∈ chenQuadUnion p m ↔
      x ∈ chenQuadSet p (m + 1) ∨ x ∈ chenQuadSet p (m * (m + 1)) ∨
        x ∈ chenQuadSet p (2 * m) := by
  simp only [chenQuadUnion_def, Finset.mem_union, or_assoc]

/-- Cardinality upper bound `#(ZMod.chenQuadUnion p m) ≤ 3 * p` for `p ≥ 1`. -/
theorem card_chenQuadUnion_le (p : ℕ) [NeZero p] (m : ℤ) :
    #(chenQuadUnion p m) ≤ 3 * p := by
  rw [chenQuadUnion_def]
  calc
    #(chenQuadSet p (m + 1) ∪ chenQuadSet p (m * (m + 1)) ∪ chenQuadSet p (2 * m))
      ≤ #(chenQuadSet p (m + 1) ∪ chenQuadSet p (m * (m + 1))) + #(chenQuadSet p (2 * m)) :=
        Finset.card_union_le _ _
    _ ≤ #(chenQuadSet p (m + 1)) + #(chenQuadSet p (m * (m + 1))) + #(chenQuadSet p (2 * m)) :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = p + p + p := by simp [card_chenQuadSet]
    _ = 3 * p := by ring

private lemma quad_complete_square_identity {R : Type*} [CommRing R] (a b c d u : R) :
    (a + b) * (a * u ^ 2 + b * (c - u) ^ 2 - d) =
      ((a + b) * u - b * c) ^ 2 - ((a + b) * d - a * b * c ^ 2) := by
  ring

private lemma quad_eq_iff_sq_eq {F : Type*} [Field F] {a b : F} (hab : a + b ≠ 0)
    (c d u : F) :
    a * u ^ 2 + b * (c - u) ^ 2 = d ↔
      ((a + b) * u - b * c) ^ 2 = (a + b) * d - a * b * c ^ 2 := by
  have hid := quad_complete_square_identity a b c d u
  constructor
  · intro h
    have h0 : a * u ^ 2 + b * (c - u) ^ 2 - d = 0 := sub_eq_zero.mpr h
    rw [h0, mul_zero] at hid
    exact sub_eq_zero.mp hid.symm
  · intro h
    have h0 : ((a + b) * u - b * c) ^ 2 - ((a + b) * d - a * b * c ^ 2) = 0 :=
      sub_eq_zero.mpr h
    rw [h0] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hab)

private lemma card_filter_sq_eq_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w : F) : #(Finset.univ.filter fun t : F ↦ t ^ 2 = w) ≤ 2 := by
  by_cases hne : (Finset.univ.filter fun t : F ↦ t ^ 2 = w).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    rw [Finset.mem_filter] at ht₀
    have hsub : (Finset.univ.filter fun t : F ↦ t ^ 2 = w) ⊆ ({t₀, -t₀} : Finset F) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have hmul : (t - t₀) * (t + t₀) = 0 := by linear_combination ht.2 - ht₀.2
      rcases mul_eq_zero.mp hmul with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private lemma card_filter_sq_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    #(Finset.univ.filter fun t : F ↦ t ^ 2 = (0 : F)) = 1 := by
  have hset : (Finset.univ.filter fun t : F ↦ t ^ 2 = (0 : F)) = {0} := by
    ext t
    simp
  rw [hset, Finset.card_singleton]

private lemma card_filter_sq_eq_zero_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {w : F} (hw : ¬ IsSquare w) :
    #(Finset.univ.filter fun t : F ↦ t ^ 2 = w) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  exact hw ⟨t, by simpa [sq] using ht.symm⟩

private lemma chenQuad_pair_card_le {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : (a : ZMod p) + (b : ZMod p) ≠ 0) (c d : ZMod p) :
    #(((chenQuadSet p a ×ˢ chenQuadSet p b).filter fun x ↦ x.1 + x.2 = (c, d))) ≤
      #(Finset.univ.filter fun t : ZMod p ↦
        t ^ 2 = ((a : ZMod p) + (b : ZMod p)) * d - (a : ZMod p) * (b : ZMod p) * c ^ 2) := by
  refine Finset.card_le_card_of_injOn
    (fun x ↦ ((a : ZMod p) + (b : ZMod p)) * x.1.1 - (b : ZMod p) * c) ?_ ?_
  · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_chenQuadSet_iff,
      mem_chenQuadSet_iff] at hx
    rcases hx with ⟨⟨hv₁, hv₂⟩, hsum⟩
    have hfst : u₁ + u₂ = c := congrArg Prod.fst hsum
    have hsnd : v₁ + v₂ = d := congrArg Prod.snd hsum
    have hu₂ : u₂ = c - u₁ := eq_sub_of_add_eq' hfst
    have hquad : (a : ZMod p) * u₁ ^ 2 + (b : ZMod p) * (c - u₁) ^ 2 = d := by
      dsimp at hv₁ hv₂
      rw [← hu₂, ← hv₁, ← hv₂, hsnd]
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (quad_eq_iff_sq_eq hab c d u₁).mp hquad⟩
  · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ hx₁ ⟨⟨u₁', v₁'⟩, ⟨u₂', v₂'⟩⟩ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_chenQuadSet_iff,
      mem_chenQuadSet_iff] at hx₁ hx₂
    have hu_eq : u₁ = u₁' := mul_left_cancel₀ hab (sub_left_inj.mp heq)
    have hv₁_eq : v₁ = v₁' := by
      dsimp at hx₁ hx₂
      rw [hx₁.1.1, hx₂.1.1, hu_eq]
    have hfst₁ : u₁ + u₂ = c := congrArg Prod.fst hx₁.2
    have hfst₂ : u₁' + u₂' = c := congrArg Prod.fst hx₂.2
    have hu₂_eq : u₂ = u₂' := by
      rw [eq_sub_of_add_eq' hfst₁, eq_sub_of_add_eq' hfst₂, hu_eq]
    have hv₂_eq : v₂ = v₂' := by
      dsimp at hx₁ hx₂
      rw [hx₁.1.2, hx₂.1.2, hu₂_eq]
    exact Prod.ext (Prod.ext hu_eq hv₁_eq) (Prod.ext hu₂_eq hv₂_eq)

private def chenCoeff (m : ℤ) : Fin 3 → ℤ
  | 0 => m + 1
  | 1 => m * (m + 1)
  | 2 => 2 * m

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

private lemma chenCoeff_add_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℤ}
    (hm_nsq : ¬ IsSquare (m : ZMod p)) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (i j : Fin 3) :
    (chenCoeff m i : ZMod p) + (chenCoeff m j : ZMod p) ≠ 0 := by
  let m' : ZMod p := (m : ZMod p)
  have hm0 : m' ≠ 0 := fun h0 ↦ hm_nsq (by simp [m', h0])
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hm1' : m' + 1 ≠ 0 := by simpa [m'] using hm1
  have hm31' : 3 * m' + 1 ≠ 0 := by simpa [m'] using hm31
  have hm3' : m' + 3 ≠ 0 := by simpa [m'] using hm3
  fin_cases i <;> fin_cases j <;> dsimp [chenCoeff] <;> push_cast
  · have h : (m' + 1) + (m' + 1) = 2 * (m' + 1) := by ring
    simpa [m', h] using mul_ne_zero h2 hm1'
  · have h : (m' + 1) + m' * (m' + 1) = (m' + 1) ^ 2 := by ring
    simpa [m', h] using pow_ne_zero 2 hm1'
  · have h : (m' + 1) + 2 * m' = 3 * m' + 1 := by ring
    simpa [m', h] using hm31'
  · have h : m' * (m' + 1) + (m' + 1) = (m' + 1) ^ 2 := by ring
    simpa [m', h] using pow_ne_zero 2 hm1'
  · have h : m' * (m' + 1) + m' * (m' + 1) = 2 * m' * (m' + 1) := by ring
    simpa [m', h] using mul_ne_zero (mul_ne_zero h2 hm0) hm1'
  · have h : m' * (m' + 1) + 2 * m' = m' * (m' + 3) := by ring
    simpa [m', h] using mul_ne_zero hm0 hm3'
  · have h : 2 * m' + (m' + 1) = 3 * m' + 1 := by ring
    simpa [m', h] using hm31'
  · have h : 2 * m' + m' * (m' + 1) = m' * (m' + 3) := by ring
    simpa [m', h] using mul_ne_zero hm0 hm3'
  · have h : 2 * m' + 2 * m' = 2 * (2 * m') := by ring
    simpa [m', h] using mul_ne_zero h2 (mul_ne_zero h2 hm0)

private lemma isSquare_chen_disc_01_iff {F : Type*} [Field F] {a : F} (ha : a + 1 ≠ 0) (w : F) :
    IsSquare ((a + 1) ^ 2 * w) ↔ IsSquare w := by
  constructor
  · intro hsq
    have hinv : IsSquare (((a + 1)⁻¹) ^ 2) := ⟨(a + 1)⁻¹, by ring⟩
    have hmul := hsq.mul hinv
    have hid : (a + 1) ^ 2 * w * ((a + 1)⁻¹) ^ 2 = w := by field_simp [ha]
    rwa [hid] at hmul
  · intro hsq
    have h1 : IsSquare ((a + 1) ^ 2) := ⟨a + 1, by ring⟩
    exact h1.mul hsq

private lemma isSquare_chen_disc_22_iff {F : Type*} [Field F] [Finite F] (hrc2 : ringChar F ≠ 2)
    (h2 : (2 : F) ≠ 0) {a w : F} (ha : ¬ IsSquare a) (hw0 : w ≠ 0) :
    IsSquare (4 * a * w) ↔ ¬ IsSquare w := by
  have h4 : 4 * a * w = (2 : F) ^ 2 * (a * w) := by ring
  constructor
  · intro hsq hwsq
    have hinv2 : IsSquare (((2 : F)⁻¹) ^ 2) := ⟨(2 : F)⁻¹, by ring⟩
    have hmul := (hsq.mul hinv2).mul hwsq.inv
    have hid : 4 * a * w * ((2 : F)⁻¹) ^ 2 * w⁻¹ = a := by
      rw [h4]
      field_simp [h2, hw0]
    rw [hid] at hmul
    exact ha hmul
  · intro hwnsq
    have h2sq : IsSquare ((2 : F) ^ 2) := ⟨2, by ring⟩
    have haw : IsSquare (a * w) := FiniteField.isSquare_mul_of_not_isSquare hrc2 ha hwnsq
    rw [h4]
    exact h2sq.mul haw

private lemma chenQuadUnion_addConvolution_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℤ}
    (hm_nsq : ¬ IsSquare (m : ZMod p)) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (c d : ZMod p) :
    1 ≤ (chenQuadUnion p m).addConvolution (chenQuadUnion p m) (c, d) := by
  have hnzp : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let m' : ZMod p := (m : ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hrc2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hm1' : m' + 1 ≠ 0 := by simpa [m'] using hm1
  let w : ZMod p := d - m' * c ^ 2
  refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
  by_cases hw : IsSquare w
  · obtain ⟨t, ht⟩ := (isSquare_chen_disc_01_iff hm1' w).mpr hw
    have ht2 : t ^ 2 = (m' + 1) ^ 2 * w := by rw [sq, ht]
    have hab := chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 0 1
    let u : ZMod p := (t + (chenCoeff m 1 : ZMod p) * c) /
      ((chenCoeff m 0 : ZMod p) + (chenCoeff m 1 : ZMod p))
    have hdisc : ((chenCoeff m 0 : ZMod p) + (chenCoeff m 1 : ZMod p)) * d -
        (chenCoeff m 0 : ZMod p) * (chenCoeff m 1 : ZMod p) * c ^ 2 = (m' + 1) ^ 2 * w := by
      dsimp [chenCoeff, m', w]; push_cast; ring
    have hu_sub : ((chenCoeff m 0 : ZMod p) + (chenCoeff m 1 : ZMod p)) * u -
        (chenCoeff m 1 : ZMod p) * c = t := by
      dsimp [u]; rw [mul_div_cancel₀ _ hab]; ring
    have hquad := (quad_eq_iff_sq_eq hab c d u).mpr (by rw [hu_sub, ht2, hdisc])
    refine ⟨(u, (chenCoeff m 0 : ZMod p) * u ^ 2), ?_,
      (c - u, (chenCoeff m 1 : ZMod p) * (c - u) ^ 2), ?_, ?_⟩
    · rw [mem_chenQuadUnion_iff]; left; rw [mem_chenQuadSet_iff]; rfl
    · rw [mem_chenQuadUnion_iff]; right; left; rw [mem_chenQuadSet_iff]; rfl
    · ext <;> simp [hquad]
  · have hw0 : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
    obtain ⟨t, ht⟩ := (isSquare_chen_disc_22_iff hrc2 h2 hm_nsq hw0).mpr hw
    have ht2 : t ^ 2 = 4 * m' * w := by rw [sq, ht]
    have hab := chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 2 2
    let u : ZMod p := (t + (chenCoeff m 2 : ZMod p) * c) /
      ((chenCoeff m 2 : ZMod p) + (chenCoeff m 2 : ZMod p))
    have hdisc : ((chenCoeff m 2 : ZMod p) + (chenCoeff m 2 : ZMod p)) * d -
        (chenCoeff m 2 : ZMod p) * (chenCoeff m 2 : ZMod p) * c ^ 2 = 4 * m' * w := by
      dsimp [chenCoeff, m', w]; push_cast; ring
    have hu_sub : ((chenCoeff m 2 : ZMod p) + (chenCoeff m 2 : ZMod p)) * u -
        (chenCoeff m 2 : ZMod p) * c = t := by
      dsimp [u]; rw [mul_div_cancel₀ _ hab]; ring
    have hquad := (quad_eq_iff_sq_eq hab c d u).mpr (by rw [hu_sub, ht2, hdisc])
    refine ⟨(u, (chenCoeff m 2 : ZMod p) * u ^ 2), ?_,
      (c - u, (chenCoeff m 2 : ZMod p) * (c - u) ^ 2), ?_, ?_⟩
    · rw [mem_chenQuadUnion_iff]; right; right; rw [mem_chenQuadSet_iff]; rfl
    · rw [mem_chenQuadUnion_iff]; right; right; rw [mem_chenQuadSet_iff]; rfl
    · ext <;> simp [hquad]

private lemma chenQuadUnion_addConvolution_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℤ}
    (hm_nsq : ¬ IsSquare (m : ZMod p)) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (c d : ZMod p) :
    (chenQuadUnion p m).addConvolution (chenQuadUnion p m) (c, d) ≤ 16 := by
  have hnzp : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let m' : ZMod p := (m : ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hrc2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hm1' : m' + 1 ≠ 0 := by simpa [m'] using hm1
  let w : ZMod p := d - m' * c ^ 2
  rw [← Finset.card_add_eq]
  let S : Fin 3 → Fin 3 → Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    fun i j ↦ (chenQuadSet p (chenCoeff m i) ×ˢ chenQuadSet p (chenCoeff m j)).filter
      fun z ↦ z.1 + z.2 = (c, d)
  have hcov : ((chenQuadUnion p m ×ˢ chenQuadUnion p m).filter fun z ↦ z.1 + z.2 = (c, d)) ⊆
      (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun ij ↦ S ij.1 ij.2 := by
    rintro ⟨z₁, z₂⟩ hz
    rw [Finset.mem_filter, Finset.mem_product] at hz
    have hz1 : ∃ i : Fin 3, z₁ ∈ chenQuadSet p (chenCoeff m i) := by
      rcases mem_chenQuadUnion_iff.mp hz.1.1 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    have hz2 : ∃ j : Fin 3, z₂ ∈ chenQuadSet p (chenCoeff m j) := by
      rcases mem_chenQuadUnion_iff.mp hz.1.2 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨i, hi⟩ := hz1
    obtain ⟨j, hj⟩ := hz2
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hz.2⟩⟩
  have hle_sum :
      #((chenQuadUnion p m ×ˢ chenQuadUnion p m).filter fun z ↦ z.1 + z.2 = (c, d)) ≤
        ∑ ij : Fin 3 × Fin 3, #(S ij.1 ij.2) :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hpair_le : ∀ i j : Fin 3, #(S i j) ≤ 2 := fun i j ↦
    (chenQuad_pair_card_le (chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 i j) c d).trans
      (card_filter_sq_eq_le_two _)
  have hdisc_01 : ((chenCoeff m 0 : ZMod p) + (chenCoeff m 1 : ZMod p)) * d -
      (chenCoeff m 0 : ZMod p) * (chenCoeff m 1 : ZMod p) * c ^ 2 = (m' + 1) ^ 2 * w := by
    dsimp [chenCoeff, m', w]; push_cast; ring
  have hdisc_10 : ((chenCoeff m 1 : ZMod p) + (chenCoeff m 0 : ZMod p)) * d -
      (chenCoeff m 1 : ZMod p) * (chenCoeff m 0 : ZMod p) * c ^ 2 = (m' + 1) ^ 2 * w := by
    rw [add_comm (chenCoeff m 1 : ZMod p), mul_comm (chenCoeff m 1 : ZMod p), hdisc_01]
  have hdisc_22 : ((chenCoeff m 2 : ZMod p) + (chenCoeff m 2 : ZMod p)) * d -
      (chenCoeff m 2 : ZMod p) * (chenCoeff m 2 : ZMod p) * c ^ 2 = 4 * m' * w := by
    dsimp [chenCoeff, m', w]; push_cast; ring
  have hspecial : #(S 0 1) + #(S 1 0) + #(S 2 2) ≤ 4 := by
    have h01 := chenQuad_pair_card_le (chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 0 1) c d
    have h10 := chenQuad_pair_card_le (chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 1 0) c d
    have h22 := chenQuad_pair_card_le (chenCoeff_add_ne_zero hp2 hm_nsq hm1 hm31 hm3 2 2) c d
    dsimp only [S] at h01 h10 h22 ⊢
    rw [hdisc_01] at h01; rw [hdisc_10] at h10; rw [hdisc_22] at h22
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero] at h01 h10 h22
      rw [card_filter_sq_eq_zero] at h01 h10 h22
      omega
    · by_cases hwsq : IsSquare w
      · have hnsq : ¬ IsSquare (4 * m' * w) := by
          rw [isSquare_chen_disc_22_iff hrc2 h2 hm_nsq hw0]
          exact not_not.mpr hwsq
        rw [card_filter_sq_eq_zero_of_not_isSquare hnsq] at h22
        have h01' := h01.trans (card_filter_sq_eq_le_two _)
        have h10' := h10.trans (card_filter_sq_eq_le_two _)
        omega
      · have hnsq : ¬ IsSquare ((m' + 1) ^ 2 * w) := by
          rw [isSquare_chen_disc_01_iff hm1' w]
          exact hwsq
        rw [card_filter_sq_eq_zero_of_not_isSquare hnsq] at h01 h10
        have h22' := h22.trans (card_filter_sq_eq_le_two _)
        omega
  rw [Fintype.sum_prod_type] at hle_sum
  simp_rw [Fin.sum_univ_three] at hle_sum
  have h00 := hpair_le 0 0; have h02 := hpair_le 0 2
  have h11 := hpair_le 1 1; have h12 := hpair_le 1 2
  have h20 := hpair_le 2 0; have h21 := hpair_le 2 1
  omega

/-- Representation count bounds `1 ≤ σ_B(x) ≤ 16` for `B = ZMod.chenQuadUnion p m` when `p`
is an odd prime and `m` is a quadratic nonresidue mod `p` avoiding `-1`, `-3⁻¹`, and `-3`. -/
theorem chenQuadUnion_addConvolution_bounds {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {m : ℤ} (hm_nsq : ¬ IsSquare (m : ZMod p)) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (x : ZMod p × ZMod p) :
    1 ≤ (chenQuadUnion p m).addConvolution (chenQuadUnion p m) x ∧
      (chenQuadUnion p m).addConvolution (chenQuadUnion p m) x ≤ 16 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  exact ⟨chenQuadUnion_addConvolution_pos hp2 hm_nsq hm1 hm31 hm3 x.1 x.2,
    chenQuadUnion_addConvolution_le hp2 hm_nsq hm1 hm31 hm3 x.1 x.2⟩

/-- Legendre-symbol formulation of `ZMod.chenQuadUnion_addConvolution_bounds`. -/
theorem chenQuadUnion_addConvolution_bounds_of_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℤ} (hm_leg : legendreSym p m = -1) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (x : ZMod p × ZMod p) :
    1 ≤ (chenQuadUnion p m).addConvolution (chenQuadUnion p m) x ∧
      (chenQuadUnion p m).addConvolution (chenQuadUnion p m) x ≤ 16 :=
  chenQuadUnion_addConvolution_bounds Fact.out hp2 ((legendreSym.eq_neg_one_iff p).mp hm_leg)
    hm1 hm31 hm3 x

/-- Set-level `Set.addRepCount` version of `ZMod.chenQuadUnion_addConvolution_bounds`. -/
theorem chenQuadUnion_addRepCount_bounds {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {m : ℤ} (hm_nsq : ¬ IsSquare (m : ZMod p)) (hm1 : (m + 1 : ZMod p) ≠ 0)
    (hm31 : (3 * m + 1 : ZMod p) ≠ 0) (hm3 : (m + 3 : ZMod p) ≠ 0) (x : ZMod p × ZMod p) :
    1 ≤ Set.addRepCount (chenQuadUnion p m : Set (ZMod p × ZMod p))
          (chenQuadUnion p m : Set (ZMod p × ZMod p)) x ∧
      Set.addRepCount (chenQuadUnion p m : Set (ZMod p × ZMod p))
          (chenQuadUnion p m : Set (ZMod p × ZMod p)) x ≤ 16 := by
  have hnzp : NeZero p := ⟨hp.ne_zero⟩
  rw [Set.addRepCount_coe]
  exact chenQuadUnion_addConvolution_bounds hp hp2 hm_nsq hm1 hm31 hm3 x

end ChenQuad

/-! ### 2. Additive Bases of `ZMod (2 * p ^ 2)` -/

section TwoMulPrimeSq

private lemma exists_chen_nonresidue {p : ℕ} (hp : Nat.Prime p) (hp11 : 11 < p) :
    ∃ m : ℤ, ¬ IsSquare (m : ZMod p) ∧ (m + 1 : ZMod p) ≠ 0 ∧ (3 * m + 1 : ZMod p) ≠ 0 ∧
      (m + 3 : ZMod p) ≠ 0 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hnzp : NeZero p := ⟨hp.ne_zero⟩
  have hrc2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  let bad : Finset (ZMod p) := {-1, -(3 : ZMod p)⁻¹, -3}
  have hbad_le : #bad ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hnr_gt : #bad < #(FiniteField.quadraticNonResidues (ZMod p)) := by
    rw [FiniteField.card_quadraticNonResidues hrc2, ZMod.card p]
    omega
  obtain ⟨m₀, hm₀_nr, hm₀_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hnr_gt
  rw [FiniteField.mem_quadraticNonResidues_iff] at hm₀_nr
  have hm₀_ne1 : m₀ ≠ -1 := fun h ↦ hm₀_notMem (by simp [bad, h])
  have hm₀_ne3inv : m₀ ≠ -(3 : ZMod p)⁻¹ := fun h ↦ hm₀_notMem (by simp [bad, h])
  have hm₀_ne3 : m₀ ≠ -3 := fun h ↦ hm₀_notMem (by simp [bad, h])
  refine ⟨(m₀.val : ℤ), ?_, ?_, ?_, ?_⟩
  · simpa [ZMod.natCast_zmod_val] using hm₀_nr.2
  · intro h0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact hm₀_ne1 (eq_neg_of_add_eq_zero_left h0)
  · intro h0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    apply hm₀_ne3inv
    have hmul : 3 * m₀ = -1 := eq_neg_of_add_eq_zero_left h0
    calc
      m₀ = (3 : ZMod p)⁻¹ * (3 * m₀) := by rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
      _ = (3 : ZMod p)⁻¹ * (-1) := by rw [hmul]
      _ = -(3 : ZMod p)⁻¹ := by ring
  · intro h0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact hm₀_ne3 (eq_neg_of_add_eq_zero_left h0)

/-- For any prime `p > 11`, there exists an additive basis `A ⊆ ZMod (2 * p ^ 2)` of cardinality
at most `12 * p`. -/
theorem exists_addBasis_two_mul_sq_of_prime_gt_eleven {p : ℕ} (hp : Nat.Prime p) (hp11 : 11 < p) :
    ∃ A : Finset (ZMod (2 * p ^ 2)),
      #A ≤ 12 * p ∧ ∀ n : ZMod (2 * p ^ 2), 1 ≤ A.addConvolution A n := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hnzp : NeZero p := ⟨hp.ne_zero⟩
  have hnz2 : NeZero (2 * p ^ 2) := ⟨by positivity⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨m, hm_nsq, hm1, hm31, hm3⟩ := exists_chen_nonresidue hp hp11
  let B : Finset (ZMod p × ZMod p) := chenQuadUnion p m
  let f : ZMod p × ZMod p → ZMod (2 * p ^ 2) :=
    fun uv ↦ ((uv.1.val + 2 * p * uv.2.val : ℕ) : ZMod (2 * p ^ 2))
  let A₁ : Finset (ZMod (2 * p ^ 2)) := B.image f
  let A : Finset (ZMod (2 * p ^ 2)) := A₁ ∪ A₁.image (· + (p : ZMod (2 * p ^ 2)))
  refine ⟨A, ?_, ?_⟩
  · calc
      #A ≤ #A₁ + #(A₁.image (· + (p : ZMod (2 * p ^ 2)))) := Finset.card_union_le _ _
      _ ≤ #A₁ + #A₁ := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * #A₁ := (two_mul #A₁).symm
      _ ≤ 2 * #B := Nat.mul_le_mul_left 2 Finset.card_image_le
      _ ≤ 2 * (3 * p) := Nat.mul_le_mul_left 2 (card_chenQuadUnion_le p m)
      _ ≤ 12 * p := by omega
  · intro n
    refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
    obtain ⟨c, d, hpc, hc3p, hcd_eq⟩ :
        ∃ c : ℕ, ∃ d : ℤ, p ≤ c ∧ c ≤ 3 * p - 1 ∧ (c : ℤ) + 2 * (p : ℤ) * d = (n.val : ℤ) := by
      by_cases hnp : n.val < p
      · refine ⟨n.val + 2 * p, -1, by omega, by omega, ?_⟩
        push_cast
        ring
      · have hp_le_n : p ≤ n.val := Nat.le_of_not_lt hnp
        have h2p_pos : 0 < 2 * p := by omega
        refine ⟨p + (n.val - p) % (2 * p), (((n.val - p) / (2 * p) : ℕ) : ℤ),
          by omega, ?_, ?_⟩
        · have hmod := Nat.mod_lt (n.val - p) h2p_pos
          omega
        · have hdiv : (n.val - p) % (2 * p) + 2 * p * ((n.val - p) / (2 * p)) = n.val - p := by
            rw [add_comm]
            exact Nat.div_add_mod (n.val - p) (2 * p)
          have hnat : p + (n.val - p) % (2 * p) + 2 * p * ((n.val - p) / (2 * p)) = n.val := by
            omega
          exact_mod_cast hnat
    have hbounds := chenQuadUnion_addConvolution_bounds hp hp2 hm_nsq hm1 hm31 hm3
      ((c : ZMod p), (d : ZMod p))
    obtain ⟨x₁, hx₁B, x₂, hx₂B, hsum⟩ :=
      Finset.mem_add.mp (Finset.addConvolution_pos.mp
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hbounds.1))
    rcases x₁ with ⟨u₁, v₁⟩
    rcases x₂ with ⟨u₂, v₂⟩
    have hu_eq : u₁ + u₂ = (c : ZMod p) := congrArg Prod.fst hsum
    have hv_eq : v₁ + v₂ = (d : ZMod p) := congrArg Prod.snd hsum
    have hdvd_u : (p : ℤ) ∣ (c : ℤ) - ((u₁.val : ℤ) + (u₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact sub_eq_zero.mpr hu_eq.symm
    obtain ⟨s, hs⟩ := hdvd_u
    have hs_eq : (c : ℤ) = (u₁.val : ℤ) + (u₂.val : ℤ) + (p : ℤ) * s := by linarith
    have hu₁_lt : u₁.val < p := ZMod.val_lt u₁
    have hu₂_lt : u₂.val < p := ZMod.val_lt u₂
    have hs_range : s = 0 ∨ s = 1 ∨ s = 2 := by
      have hp_posZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hlower : -(p : ℤ) < (p : ℤ) * s := by
        have hcZ : (p : ℤ) ≤ c := by exact_mod_cast hpc
        have huZ : (u₁.val : ℤ) + (u₂.val : ℤ) ≤ 2 * (p : ℤ) - 2 := by omega
        linarith
      have hupper : (p : ℤ) * s < 3 * (p : ℤ) := by
        have hcZ : (c : ℤ) ≤ 3 * (p : ℤ) - 1 := by omega
        have huZ : (0 : ℤ) ≤ (u₁.val : ℤ) + (u₂.val : ℤ) := by positivity
        linarith
      have hs_gt : -1 < s := by nlinarith
      have hs_lt : s < 3 := by nlinarith
      omega
    have hdvd_v : (p : ℤ) ∣ d - ((v₁.val : ℤ) + (v₂.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact sub_eq_zero.mpr hv_eq.symm
    obtain ⟨h, hh⟩ := hdvd_v
    have hh_eq : d = (v₁.val : ℤ) + (v₂.val : ℤ) + (p : ℤ) * h := by linarith
    have hn_Z : (n.val : ℤ) =
        ((u₁.val + 2 * p * v₁.val : ℕ) : ℤ) + ((u₂.val + 2 * p * v₂.val : ℕ) : ℤ) +
          (p : ℤ) * s + ((2 * p ^ 2 : ℕ) : ℤ) * h := by
      push_cast
      linear_combination -hcd_eq + hs_eq + 2 * (p : ℤ) * hh_eq
    have hn_zmod :
        n = f (u₁, v₁) + f (u₂, v₂) + (p : ZMod (2 * p ^ 2)) * (s : ZMod (2 * p ^ 2)) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod (2 * p ^ 2)) hn_Z
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] at hcast
      exact hcast
    have ha₁ : f (u₁, v₁) ∈ A₁ := Finset.mem_image_of_mem f hx₁B
    have ha₂ : f (u₂, v₂) ∈ A₁ := Finset.mem_image_of_mem f hx₂B
    have ha₁A : f (u₁, v₁) ∈ A := Finset.mem_union_left _ ha₁
    have ha₂A : f (u₂, v₂) ∈ A := Finset.mem_union_left _ ha₂
    have ha₁pA : f (u₁, v₁) + (p : ZMod (2 * p ^ 2)) ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁)
    have ha₂pA : f (u₂, v₂) + (p : ZMod (2 * p ^ 2)) ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)
    rcases hs_range with rfl | rfl | rfl
    · refine ⟨f (u₁, v₁), ha₁A, f (u₂, v₂), ha₂A, ?_⟩
      simpa using hn_zmod.symm
    · refine ⟨f (u₁, v₁) + (p : ZMod (2 * p ^ 2)), ha₁pA, f (u₂, v₂), ha₂A, ?_⟩
      rw [hn_zmod]
      simp only [Int.cast_one, mul_one]
      ring
    · refine ⟨f (u₁, v₁) + (p : ZMod (2 * p ^ 2)), ha₁pA,
        f (u₂, v₂) + (p : ZMod (2 * p ^ 2)), ha₂pA, ?_⟩
      rw [hn_zmod]
      push_cast
      ring

/-- Membership version of `ZMod.exists_addBasis_two_mul_sq_of_prime_gt_eleven` in
`ZMod.addBasisFinsets (2 * p ^ 2)`. -/
theorem exists_addBasisFinsets_two_mul_sq_of_prime_gt_eleven {p : ℕ} (hp : Nat.Prime p)
    (hp11 : 11 < p) [NeZero (2 * p ^ 2)] :
    ∃ A ∈ addBasisFinsets (2 * p ^ 2), #A ≤ 12 * p := by
  obtain ⟨A, hcard, hconv⟩ := exists_addBasis_two_mul_sq_of_prime_gt_eleven hp hp11
  exact ⟨A, mem_addBasisFinsets.mpr hconv, hcard⟩

end TwoMulPrimeSq

/-! ### 3. Doubling Construction Between Modular Additive Bases -/

section Transfer

private lemma zmod_sum_eq_or_add_mod {m : ℕ} [NeZero m] (a₁ a₂ : ZMod m) {k : ℕ} (hk : k < m)
    (hsum : a₁ + a₂ = (k : ZMod m)) :
    a₁.val + a₂.val = k ∨ a₁.val + a₂.val = k + m := by
  have hcast : ((a₁.val + a₂.val : ℕ) : ZMod m) = (k : ZMod m) := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsum
  have hmod : (a₁.val + a₂.val) % m = k := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ m).mp hcast
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using hm
  set q : ℕ := (a₁.val + a₂.val) / m
  have hdiv : q < 2 := by
    have h1 := ZMod.val_lt a₁
    have h2 := ZMod.val_lt a₂
    exact Nat.div_lt_of_lt_mul (by omega)
  have hdecomp : a₁.val + a₂.val = m * q + k := by
    rw [← hmod]
    exact (Nat.div_add_mod (a₁.val + a₂.val) m).symm
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · left
    rw [h0, mul_zero, zero_add] at hdecomp
    exact hdecomp
  · right
    have h1 : q = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv) hpos
    rw [h1, mul_one, add_comm m k] at hdecomp
    exact hdecomp

/-- Given positive integers `m₁, m₂` satisfying `m₂ < 2 * m₁` and an additive basis
`A ⊆ ZMod m₁`, there exists an additive basis `B ⊆ ZMod m₂` with `#B ≤ 2 * #A`. -/
theorem exists_addBasis_card_le_two_mul {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hhi : m₂ < 2 * m₁) {A : Finset (ZMod m₁)} (hA : ∀ n : ZMod m₁, 1 ≤ A.addConvolution A n) :
    ∃ B : Finset (ZMod m₂), #B ≤ 2 * #A ∧ ∀ n : ZMod m₂, 1 ≤ B.addConvolution B n := by
  have hnz₁ : NeZero m₁ := ⟨hm₁.ne'⟩
  have hnz₂ : NeZero m₂ := ⟨hm₂.ne'⟩
  by_cases hlt : m₁ < m₂
  · let r : ℕ := m₂ - m₁
    have hr_lt : r < m₁ := by omega
    have hm₂_eq : m₂ = m₁ + r := by omega
    let B : Finset (ZMod m₂) :=
      A.image (fun a ↦ (a.val : ZMod m₂)) ∪
        A.image (fun a ↦ ((a.val + r : ℕ) : ZMod m₂))
    refine ⟨B, ?_, ?_⟩
    · calc
        #B ≤ #(A.image (fun a ↦ (a.val : ZMod m₂))) +
              #(A.image (fun a ↦ ((a.val + r : ℕ) : ZMod m₂))) := Finset.card_union_le _ _
        _ ≤ #A + #A := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * #A := (two_mul #A).symm
    · intro n
      refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
      have hn_lt : n.val < m₂ := ZMod.val_lt n
      by_cases hn_small : n.val < m₁
      · obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ :=
          Finset.mem_add.mp (Finset.addConvolution_pos.mp
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA (n.val : ZMod m₁))))
        have ha₁B : (a₁.val : ZMod m₂) ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁)
        have ha₂B : (a₂.val : ZMod m₂) ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)
        have ha₂rB : ((a₂.val + r : ℕ) : ZMod m₂) ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)
        rcases zmod_sum_eq_or_add_mod a₁ a₂ hn_small hsum with heq | heq
        · refine ⟨(a₁.val : ZMod m₂), ha₁B, (a₂.val : ZMod m₂), ha₂B, ?_⟩
          rw [← Nat.cast_add, heq, ZMod.natCast_zmod_val]
        · refine ⟨(a₁.val : ZMod m₂), ha₁B, ((a₂.val + r : ℕ) : ZMod m₂), ha₂rB, ?_⟩
          have hadd : a₁.val + (a₂.val + r) = n.val + m₂ := by omega
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
            add_zero]
      · have hn_ge : m₁ ≤ n.val := Nat.le_of_not_lt hn_small
        let k : ℕ := n.val - r
        have hk_lt : k < m₁ := by omega
        have hk_add : k + r = n.val := by omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ :=
          Finset.mem_add.mp (Finset.addConvolution_pos.mp
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA (k : ZMod m₁))))
        have ha₁rB : ((a₁.val + r : ℕ) : ZMod m₂) ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁)
        have ha₂B : (a₂.val : ZMod m₂) ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)
        have ha₂rB : ((a₂.val + r : ℕ) : ZMod m₂) ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)
        rcases zmod_sum_eq_or_add_mod a₁ a₂ hk_lt hsum with heq | heq
        · refine ⟨((a₁.val + r : ℕ) : ZMod m₂), ha₁rB, (a₂.val : ZMod m₂), ha₂B, ?_⟩
          have hadd : a₁.val + r + a₂.val = n.val := by omega
          rw [← Nat.cast_add, hadd, ZMod.natCast_zmod_val]
        · refine ⟨((a₁.val + r : ℕ) : ZMod m₂), ha₁rB,
            ((a₂.val + r : ℕ) : ZMod m₂), ha₂rB, ?_⟩
          have hadd : a₁.val + r + (a₂.val + r) = n.val + m₂ := by omega
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
            add_zero]
  · have hm₂_le : m₂ ≤ m₁ := Nat.le_of_not_lt hlt
    obtain ⟨B, hB_mem, hB_card⟩ := exists_addBasis_card_le_two_mul_sqrt m₂
    have hm₁_le_sq : m₁ ≤ (#A) ^ 2 := by
      calc
        m₁ = ∑ _n : ZMod m₁, 1 := by simp [ZMod.card]
        _ ≤ ∑ n : ZMod m₁, A.addConvolution A n := Finset.sum_le_sum fun n _ ↦ hA n
        _ = (#A) ^ 2 := sum_addConvolution_self_eq_card_sq m₁ A
    have hsqrt_sq : (Nat.sqrt (m₂ - 1)) ^ 2 < (#A) ^ 2 := by
      have hs : Nat.sqrt (m₂ - 1) * Nat.sqrt (m₂ - 1) ≤ m₂ - 1 := Nat.sqrt_le (m₂ - 1)
      rw [sq]
      omega
    have hsqrt_lt : Nat.sqrt (m₂ - 1) < #A := by nlinarith
    have hB_le : #B ≤ 2 * #A := by omega
    exact ⟨B, hB_le, mem_addBasisFinsets.mp hB_mem⟩

end Transfer

/-! ### 4. Asymptotic Upper Bound on `minAvgAddRepSeq` -/

section MainTheorem

private lemma eventually_minAvgAddRepSeq_le_of_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ m : ℕ in Filter.atTop, minAvgAddRepSeq m ≤ 144 * 2 / (2 - ε) := by
  let α : ℝ := 1 / 2
  let β : ℝ := 1 / Real.sqrt (2 * (2 - ε))
  have hα : 0 < α := by norm_num
  have h2ε_pos : 0 < 2 * (2 - ε) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (2 - ε)) := Real.sqrt_pos.mpr h2ε_pos
  have hsqrt_lt : Real.sqrt (2 * (2 - ε)) < 2 := by
    have hlt4 : 2 * (2 - ε) < 4 := by linarith
    calc
      Real.sqrt (2 * (2 - ε)) < Real.sqrt 4 := Real.sqrt_lt_sqrt h2ε_pos.le hlt4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hαβ : α < β := by
    dsimp [α, β]
    exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  filter_upwards [eventually_exists_prime_between_mul_sqrt hα hαβ,
    Filter.eventually_ge_atTop (4 * 12 ^ 2 + 1)] with m hm_prime hm_large
  rcases hm_prime with ⟨p, hp, hp_lo, hp_hi⟩
  have hm_pos : 0 < m := by omega
  have hnz_m : NeZero m := ⟨hm_pos.ne'⟩
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hp11 : 11 < p := by
    have hm_gt : (24 : ℝ) ^ 2 < (m : ℝ) := by
      have hm577 : 577 ≤ m := by omega
      have h577 : (577 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm577
      linarith
    have hsqrt_gt : (24 : ℝ) < Real.sqrt (m : ℝ) := by
      nlinarith [Real.sq_sqrt hm_real_pos.le, Real.sqrt_nonneg (m : ℝ)]
    have hp_gt12 : (12 : ℝ) < (p : ℝ) := by
      dsimp [α] at hp_lo
      linarith
    have hp_nat : 12 < p := by exact_mod_cast hp_gt12
    omega
  have hhi_m : m < 2 * (2 * p ^ 2) := by
    have hsq_lo : (α * Real.sqrt (m : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by
      have hnn : 0 ≤ α * Real.sqrt (m : ℝ) := mul_nonneg hα.le (Real.sqrt_nonneg _)
      nlinarith
    have hcalc : (α * Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) / 4 := by
      dsimp [α]
      rw [mul_pow, Real.sq_sqrt hm_real_pos.le]
      ring
    rw [hcalc] at hsq_lo
    have hm_lt_real : (m : ℝ) < ((2 * (2 * p ^ 2) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hm_lt_real
  have hlo_m : (2 - ε) * ((2 * p ^ 2 : ℕ) : ℝ) < (m : ℝ) := by
    have hsq_hi : (p : ℝ) ^ 2 < (β * Real.sqrt (m : ℝ)) ^ 2 := by
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    have hcalc : (β * Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) / (2 * (2 - ε)) := by
      dsimp [β]
      rw [mul_pow, one_div_pow, Real.sq_sqrt h2ε_pos.le, Real.sq_sqrt hm_real_pos.le]
      ring
    rw [hcalc] at hsq_hi
    have hmul := (lt_div_iff₀ h2ε_pos).mp hsq_hi
    push_cast
    linarith
  obtain ⟨A, hA_card, hA_conv⟩ := exists_addBasis_two_mul_sq_of_prime_gt_eleven hp hp11
  have h2p2_pos : 0 < 2 * p ^ 2 := by positivity
  obtain ⟨B, hB_card, hB_conv⟩ :=
    exists_addBasis_card_le_two_mul h2p2_pos hm_pos hhi_m hA_conv
  have hB_mem : B ∈ addBasisFinsets m := mem_addBasisFinsets.mpr hB_conv
  have hB_le_24p : (#B : ℝ) ≤ 24 * (p : ℝ) := by
    have hnat : #B ≤ 24 * p := by omega
    exact_mod_cast hnat
  have h2ε_m_pos : 0 < (2 - ε) * ((2 * p ^ 2 : ℕ) : ℝ) := by
    have hp_real : (0 : ℝ) < ((2 * p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2p2_pos
    exact mul_pos (by linarith) hp_real
  rw [minAvgAddRepSeq_of_neZero m]
  calc
    minAvgAddRep m ≤ (#B : ℝ) ^ 2 / (m : ℝ) := minAvgAddRep_le_card_sq_div_of_mem hB_mem
    _ ≤ (24 * (p : ℝ)) ^ 2 / (m : ℝ) := by gcongr
    _ ≤ (24 * (p : ℝ)) ^ 2 / ((2 - ε) * ((2 * p ^ 2 : ℕ) : ℝ)) := by
      gcongr
    _ = 144 * 2 / (2 - ε) := by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h2ε_ne : (2 - ε : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp [hp_ne, h2ε_ne]
      ring

/-- Asymptotic upper bound `Filter.limsup ZMod.minAvgAddRepSeq Filter.atTop ≤ 144`. -/
theorem limsup_minAvgAddRepSeq_le :
    Filter.limsup minAvgAddRepSeq Filter.atTop ≤ 144 := by
  by_contra hlt
  push Not at hlt
  set L : ℝ := Filter.limsup minAvgAddRepSeq Filter.atTop
  set δ : ℝ := L - 144
  have hδ : 0 < δ := sub_pos.mpr hlt
  let ε : ℝ := min (1 / 2 : ℝ) (δ / (144 + δ))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hL_le : L ≤ 144 * 2 / (2 - ε) :=
    Filter.limsup_le_of_le isCoboundedUnder_le_minAvgAddRepSeq
      (eventually_minAvgAddRepSeq_le_of_eps hε0 hε1)
  have hε_le : ε ≤ δ / (144 + δ) := min_le_right _ _
  have h144δ : 0 < 144 + δ := by linarith
  have hmul : (144 + δ) * ε ≤ δ := by
    calc
      (144 + δ) * ε ≤ (144 + δ) * (δ / (144 + δ)) := mul_le_mul_of_nonneg_left hε_le h144δ.le
      _ = δ := mul_div_cancel₀ δ h144δ.ne'
  have h2ε_pos : 0 < 2 - ε := by linarith
  have hlt_L : 144 * 2 / (2 - ε) < L := by
    rw [div_lt_iff₀ h2ε_pos]
    have hL_eq : L = 144 + δ := by dsimp [δ]; ring
    rw [hL_eq]
    linarith
  linarith

end MainTheorem

end Papers.arxiv_2407_02344
