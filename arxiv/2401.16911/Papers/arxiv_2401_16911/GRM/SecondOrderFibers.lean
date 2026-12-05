module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.FirstOrder

/-!
# Second-Order Dual Defining Set, Lemma 4, and Vertical Fiber Cardinalities

First half of Section V.B (*Second-order GRM codes*, `main.tex` lines 383–448) of José Joaquín
Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* The second-order dual punctured defining set
  $D^* = \Omega(1) \cup \Omega(2) = \Omega(1) \cup B_1 \cup B_2$ (`secondOrderDualDefiningSet`,
  `\label{D-estrella}`, `main.tex` lines 387–395), its $q$-cyclotomic closure, and its
  cardinality $m + m + m(m - 1)/2 = m(m + 3)/2$.
* Transport of $T_1$ via reduction modulo $r_1 = q^a - 1$ (`fst_apply_eq_modCast_mul_fst_one`,
  `fst_apply_mem_cyclotomicCoset_fst_apply_iff`) and **Lemma 21** (`\label{cardinales}`,
  `main.tex` lines 413–428) on $T_1$-projected cosets:
  $C_{r_1}(T_1(1)) \ne C_{r_1}(T_1(2))$ and $|C_{r_1}(T_1(1))| = |C_{r_1}(T_1(2))| = a$.
* Exact vertical fiber cardinalities of $D^*$ over $C_{r_1}(T_1(1))$, $C_{r_1}(T_1(2))$, and
  $T_1(B_2(a))$: $b$, $b(b + 1)/2$, and $b^2$ respectively.

## Main declarations

* `Papers.«arxiv-2401.16911».secondOrderDualDefiningSet`,
  `Papers.«arxiv-2401.16911».secondOrderDualDefiningSet_eq_puncturedGRMDefiningSet`,
  `Papers.«arxiv-2401.16911».secondOrderDualDefiningSet_eq_union`,
  `Papers.«arxiv-2401.16911».isCyclotomicCosetClosed_secondOrderDualDefiningSet`,
  `Papers.«arxiv-2401.16911».card_secondOrderDualDefiningSet`.
* `Papers.«arxiv-2401.16911».fst_apply_eq_modCast_mul_fst_one`,
  `Papers.«arxiv-2401.16911».cyclotomicCoset_fst_one_ne_cyclotomicCoset_fst_two`,
  `Papers.«arxiv-2401.16911».card_cyclotomicCoset_fst_one_pow_sub_one`,
  `Papers.«arxiv-2401.16911».card_cyclotomicCoset_fst_two`.
* `Papers.«arxiv-2401.16911».image_modCast_secondOrderDualDefiningSet_eq`,
  `Papers.«arxiv-2401.16911».card_filter_secondOrderDualDefiningSet_fst_eq_fst_one`,
  `Papers.«arxiv-2401.16911».card_filter_secondOrderDualDefiningSet_fst_eq_fst_two`,
  `Papers.«arxiv-2401.16911».card_filter_secondOrderDualDefiningSet_fst_eq_of_mem_weightTwoB2`.

## Source correspondence

* `main.tex`: Section V.B (lines 383–428), including
  Remark 20 (lines 405–408), `\label{D-estrella}`, and Lemma 21 (`\label{cardinales}`,
  lines 413–428).

## Formalization notes

None (see `SecondOrderReps.lean` and `README.md#formalization-notes` for Proposition 22(3)).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Second-order dual defining set $D^* = \Omega(1) \cup \Omega(2)$ -/

section SecondOrderDefiningSet

/-- The second-order dual punctured GRM defining set
$D^* = \Omega(1) \cup \Omega(2) \subseteq \mathbb{Z}_{q^m - 1}$. -/
def secondOrderDualDefiningSet (q m : ℕ) : Finset (ZMod (q ^ m - 1)) :=
  weightShell q m 1 ∪ weightShell q m 2

theorem secondOrderDualDefiningSet_def (q m : ℕ) :
    secondOrderDualDefiningSet q m = weightShell q m 1 ∪ weightShell q m 2 := by
  rw [secondOrderDualDefiningSet]

@[simp, grind =]
theorem mem_secondOrderDualDefiningSet_iff {q m : ℕ} {x : ZMod (q ^ m - 1)} :
    x ∈ secondOrderDualDefiningSet q m ↔ x ∈ weightShell q m 1 ∨ x ∈ weightShell q m 2 := by
  rw [secondOrderDualDefiningSet_def, Finset.mem_union]

/-- Distinct weight shells $\Omega(K_1)$ and $\Omega(K_2)$ are disjoint. -/
theorem disjoint_weightShell_of_ne (q m : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≠ K₂) :
    Disjoint (weightShell q m K₁) (weightShell q m K₂) := by
  rcases eq_or_ne (q ^ m - 1) 0 with h0 | h0
  · rw [weightShell_def, weightShell_def]; simp [h0]
  · have : NeZero (q ^ m - 1) := ⟨h0⟩
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [mem_weightShell_iff] at hx₁ hx₂; exact hK (hx₁.2.symm.trans hx₂.2)

/-- For $2 < q$, $D^* = \{0 < i < q^m - 1 \mid \mathrm{wt}_q(i) < 3\}$. -/
theorem secondOrderDualDefiningSet_eq_filter_qWeight {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : 2 < q) :
    secondOrderDualDefiningSet q m =
      Finset.univ.filter (fun i : ZMod (q ^ m - 1) ↦ 0 < i.val ∧ qWeight q i.val < 3) := by
  have hq1 : 1 < q := by omega
  ext i
  simp only [mem_secondOrderDualDefiningSet_iff, mem_weightShell_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩, fun ⟨hpos, hlt⟩ ↦ ?_⟩
  have hwt_pos : 0 < qWeight q i.val := (qWeight_pos_iff hq1).mpr hpos
  omega

/-- For $2 < q$ and $1 < m$, `secondOrderDualDefiningSet q m` equals the punctured GRM defining
set `puncturedGRMDefiningSet q m (m * (q - 1) - 3)` of $R_q^*(m(q - 1) - 3, m)$. -/
theorem secondOrderDualDefiningSet_eq_puncturedGRMDefiningSet {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : 2 < q) (hm : 1 < m) :
    secondOrderDualDefiningSet q m = puncturedGRMDefiningSet q m (m * (q - 1) - 3) := by
  have h4 : 2 * 2 ≤ m * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [secondOrderDualDefiningSet_eq_filter_qWeight hq, puncturedGRMDefiningSet_def,
    show m * (q - 1) - (m * (q - 1) - 3) = 3 by omega]

/-- Decomposition of $D^*$ into $\Omega(1) \cup B_1 \cup B_2$. -/
theorem secondOrderDualDefiningSet_eq_union {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    secondOrderDualDefiningSet q m = weightOneSet q m ∪ weightTwoB1 q m ∪ weightTwoB2 q m := by
  rw [secondOrderDualDefiningSet_def, weightShell_one_eq_weightOneSet (by omega) hm,
    weightShell_two_eq_union hq hm, ← Finset.union_assoc]

/-- For $1 < q$ and $1 < m$, $1 \in D^*$. -/
theorem one_mem_secondOrderDualDefiningSet {q m : ℕ} (hq : 1 < q) (hm : 1 < m) :
    (1 : ZMod (q ^ m - 1)) ∈ secondOrderDualDefiningSet q m := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt hq (by omega)
  rw [mem_secondOrderDualDefiningSet_iff, weightShell_one_eq_weightOneSet hq hm,
    ← cyclotomicCoset_one_eq_weightOneSet hq (by omega)]
  exact Or.inl (ZMod.self_mem_cyclotomicCoset _ q 1)

/-- For $2 < q$ and $1 < m$, $2 \in D^*$. -/
theorem two_mem_secondOrderDualDefiningSet {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    (2 : ZMod (q ^ m - 1)) ∈ secondOrderDualDefiningSet q m := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  rw [mem_secondOrderDualDefiningSet_iff, weightShell_two_eq_union hq hm, Finset.mem_union,
    ← cyclotomicCoset_two_eq_weightTwoB1 hq (by omega)]
  exact Or.inr (Or.inl (ZMod.self_mem_cyclotomicCoset _ q 2))

/-- Every weight shell $\Omega(K) \subseteq \mathbb{Z}_{q^m - 1}$ is closed under $q$-cyclotomic
cosets. -/
theorem isCyclotomicCosetClosed_weightShell {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (K : ℕ) :
    IsCyclotomicCosetClosed q (q ^ m - 1) (weightShell q m K) := by
  have : NeZero (q ^ m - 1) := neZero_pow_sub_one_of_lt hq hm
  rw [isCyclotomicCosetClosed_iff]
  intro a ha; rw [mem_weightShell_iff] at ha ⊢
  have hval : (a * (q : ZMod (q ^ m - 1))).val = (a.val * q) % (q ^ m - 1) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  have hwt : qWeight q (a * (q : ZMod (q ^ m - 1))).val = qWeight q a.val := by
    rw [hval, qWeight_mul_mod_pow_sub_one hq hm (ZMod.val_lt a)]
  have hpos : 0 < (a * (q : ZMod (q ^ m - 1))).val := by
    rw [← qWeight_pos_iff hq, hwt, qWeight_pos_iff hq]; exact ha.1
  exact ⟨hpos, hwt.trans ha.2⟩

/-- The second-order dual defining set $D^*$ is closed under $q$-cyclotomic cosets. -/
theorem isCyclotomicCosetClosed_secondOrderDualDefiningSet {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    IsCyclotomicCosetClosed q (q ^ m - 1) (secondOrderDualDefiningSet q m) := by
  rw [isCyclotomicCosetClosed_iff]
  intro a ha
  rcases mem_secondOrderDualDefiningSet_iff.mp ha with ha1 | ha2
  · exact mem_secondOrderDualDefiningSet_iff.mpr
      (Or.inl (isCyclotomicCosetClosed_iff.mp
        (isCyclotomicCosetClosed_weightShell (by omega) (by omega) 1) a ha1))
  · exact mem_secondOrderDualDefiningSet_iff.mpr
      (Or.inr (isCyclotomicCosetClosed_iff.mp
        (isCyclotomicCosetClosed_weightShell (by omega) (by omega) 2) a ha2))

/-- For $2 < q$ and $1 < m$, $|D^*| = m + m + m(m - 1)/2$. -/
theorem card_secondOrderDualDefiningSet {q m : ℕ} (hq : 2 < q) (hm : 1 < m) :
    (secondOrderDualDefiningSet q m).card = m + m + m * (m - 1) / 2 := by
  rw [secondOrderDualDefiningSet_def,
    Finset.card_union_of_disjoint (disjoint_weightShell_of_ne q m (by omega)),
    card_weightShell_one (by omega) hm, weightShell_two_eq_union hq hm,
    Finset.card_union_of_disjoint (disjoint_weightTwoB1_weightTwoB2 hq hm),
    card_weightTwoB1 hq hm, card_weightTwoB2 hq, add_assoc]

/-- Equivalent closed form $|D^*| = m(m + 3)/2$ for $2 < q$ and $1 < m$. -/
theorem card_secondOrderDualDefiningSet_eq_mul_add_three_div_two {q m : ℕ} (hq : 2 < q)
    (hm : 1 < m) : (secondOrderDualDefiningSet q m).card = m * (m + 3) / 2 := by
  rw [card_secondOrderDualDefiningSet hq hm]
  have hmul : m * (m + 3) = m * (m - 1) + 2 * (m + m) := by
    rcases m with _ | m'; · omega
    simp only [Nat.add_sub_cancel]; ring
  rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2), add_comm]

end SecondOrderDefiningSet

/-! ### 2. Reduction of $D^*$ under $T_1$ and coset sizes modulo $q^a - 1$ -/

section ReductionAndCosetSizes

/-- For $T : \mathbb{Z}_{q^{a b} - 1} \simeq_+ \mathbb{Z}_{q^a - 1} \times \mathbb{Z}_{r_2}$,
the first coordinate satisfies $(T z)_1 = \pi(z) \cdot (T 1)_1$, where
$\pi = \mathrm{modCast}\ q\ a\ (a b)$ is reduction modulo $q^a - 1$. -/
theorem fst_apply_eq_modCast_mul_fst_one {q a b r₂ : ℕ} [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) (z : ZMod (q ^ (a * b) - 1)) :
    (T z).1 = modCast q a (a * b) ⟨b, rfl⟩ z * (T 1).1 := by
  have hz : z.val • (1 : ZMod (q ^ (a * b) - 1)) = z := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have h1 : (T z).1 = (z.val : ZMod (q ^ a - 1)) * (T 1).1 := by
    conv_lhs => rw [← hz, map_nsmul]
    simp [nsmul_eq_mul]
  have h2 : modCast q a (a * b) ⟨b, rfl⟩ z = (z.val : ZMod (q ^ a - 1)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, modCast_natCast]
  rw [h1, h2]

/-- Two elements $z, u \in \mathbb{Z}_{q^{a b} - 1}$ have the same $T_1$-projection if and only
if they have the same reduction modulo $q^a - 1$. -/
theorem fst_apply_eq_iff_modCast_eq {q a b r₂ : ℕ} [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) (z u : ZMod (q ^ (a * b) - 1)) :
    (T z).1 = (T u).1 ↔
      modCast q a (a * b) ⟨b, rfl⟩ z = modCast q a (a * b) ⟨b, rfl⟩ u := by
  rw [fst_apply_eq_modCast_mul_fst_one T z, fst_apply_eq_modCast_mul_fst_one T u]
  exact (isUnit_fst_one_addEquiv T).mul_left_inj

private lemma mul_unit_mem_cyclotomicCoset_mul_unit_iff {q r : ℕ} [NeZero r] {u : ZMod r}
    (hu : IsUnit u) {x y : ZMod r} :
    y * u ∈ ZMod.cyclotomicCoset r q (x * u) ↔ y ∈ ZMod.cyclotomicCoset r q x := by
  rw [mul_comm x u, ZMod.cyclotomicCoset_mul_left, Finset.mem_image]
  exact ⟨fun ⟨z, hz, hzu⟩ ↦ hu.mul_right_injective (by simpa [mul_comm] using hzu) ▸ hz,
    fun hy ↦ ⟨y, hy, mul_comm u y⟩⟩

/-- Under $T : \mathbb{Z}_{q^{a b} - 1} \simeq_+ \mathbb{Z}_{q^a - 1} \times \mathbb{Z}_{r_2}$,
$(T z)_1 \in C_{q^a - 1}((T u)_1)$ if and only if $\pi(z) \in C_{q^a - 1}(\pi(u))$. -/
theorem fst_apply_mem_cyclotomicCoset_fst_apply_iff {q a b r₂ : ℕ} [NeZero (q ^ (a * b) - 1)]
    [NeZero (q ^ a - 1)] (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    (z u : ZMod (q ^ (a * b) - 1)) :
    (T z).1 ∈ ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1 ↔
      modCast q a (a * b) ⟨b, rfl⟩ z ∈
        ZMod.cyclotomicCoset (q ^ a - 1) q (modCast q a (a * b) ⟨b, rfl⟩ u) := by
  rw [fst_apply_eq_modCast_mul_fst_one T z, fst_apply_eq_modCast_mul_fst_one T u,
    mul_unit_mem_cyclotomicCoset_mul_unit_iff (isUnit_fst_one_addEquiv T)]

/-- Under $T : \mathbb{Z}_{q^{a b} - 1} \simeq_+ \mathbb{Z}_{q^a - 1} \times \mathbb{Z}_{r_2}$,
$|C_{q^a - 1}((T u)_1)| = |C_{q^a - 1}(\pi(u))|$. -/
theorem card_cyclotomicCoset_fst_apply {q a b r₂ : ℕ} [NeZero (q ^ (a * b) - 1)]
    [NeZero (q ^ a - 1)] (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    (u : ZMod (q ^ (a * b) - 1)) :
    (ZMod.cyclotomicCoset (q ^ a - 1) q (T u).1).card =
      (ZMod.cyclotomicCoset (q ^ a - 1) q (modCast q a (a * b) ⟨b, rfl⟩ u)).card := by
  rw [fst_apply_eq_modCast_mul_fst_one T u, mul_comm (modCast q a (a * b) ⟨b, rfl⟩ u),
    ZMod.card_cyclotomicCoset_mul_of_isUnit (isUnit_fst_one_addEquiv T)]

private lemma modCast_two (q a b : ℕ) :
    modCast q a (a * b) ⟨b, rfl⟩ (2 : ZMod (q ^ (a * b) - 1)) = 2 := by
  rw [show (2 : ZMod (q ^ (a * b) - 1)) = ((2 : ℕ) : ZMod (q ^ (a * b) - 1)) from rfl,
    modCast_natCast, Nat.cast_ofNat]

/-- For $q > 2$ and $a > 0$, $(T 1)_1 \neq (T 2)_1$. -/
theorem fst_one_ne_fst_two {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a) [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    (T 1).1 ≠ (T 2).1 := by
  rw [Ne, fst_apply_eq_iff_modCast_eq T, map_one, modCast_two]
  exact one_ne_two_in_zmod_pow_sub_one hq ha

/-- $C_{q^a - 1}((T 1)_1)$ and $C_{q^a - 1}((T 2)_1)$ are disjoint for $q > 2$ and $a > 0$. -/
theorem disjoint_cyclotomicCoset_fst_one_fst_two {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    Disjoint (ZMod.cyclotomicCoset (q ^ a - 1) q (T 1).1)
      (ZMod.cyclotomicCoset (q ^ a - 1) q (T 2).1) := by
  rw [fst_apply_eq_modCast_mul_fst_one T 1, fst_apply_eq_modCast_mul_fst_one T 2, map_one,
    modCast_two, mul_comm (1 : ZMod (q ^ a - 1)), mul_comm (2 : ZMod (q ^ a - 1)),
    ZMod.cyclotomicCoset_mul_left, ZMod.cyclotomicCoset_mul_left, Finset.disjoint_left]
  intro z hz1 hz2
  rw [Finset.mem_image] at hz1 hz2
  obtain ⟨x₁, hx₁, rfl⟩ := hz1
  obtain ⟨x₂, hx₂, heq⟩ := hz2
  have hx12 : x₁ = x₂ := (isUnit_fst_one_addEquiv T).mul_right_injective heq.symm
  exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_one_two_pow_sub_one hq ha) hx₁
    (hx12 ▸ hx₂)

/-- $C_{q^a - 1}((T 1)_1) \neq C_{q^a - 1}((T 2)_1)$ for $q > 2$ and $a > 0$. -/
theorem cyclotomicCoset_fst_one_ne_cyclotomicCoset_fst_two {q a b r₂ : ℕ} (hq : 2 < q)
    (ha : 0 < a) [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    ZMod.cyclotomicCoset (q ^ a - 1) q (T 1).1 ≠ ZMod.cyclotomicCoset (q ^ a - 1) q (T 2).1 := by
  intro h
  exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_fst_one_fst_two hq ha T)
    (h ▸ ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q (T 2).1)
    (ZMod.self_mem_cyclotomicCoset (q ^ a - 1) q (T 2).1)

/-- $|C_{q^a - 1}((T 1)_1)| = a$ for $q > 1$ and $a > 0$. -/
theorem card_cyclotomicCoset_fst_one_pow_sub_one {q a b r₂ : ℕ} (hq : 1 < q) (ha : 0 < a)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    (ZMod.cyclotomicCoset (q ^ a - 1) q (T 1).1).card = a := by
  rw [card_cyclotomicCoset_fst_apply T 1, map_one, card_cyclotomicCoset_one_pow_sub_one hq ha]

/-- $|C_{q^a - 1}((T 2)_1)| = a$ for $q > 2$ and $a > 0$. -/
theorem card_cyclotomicCoset_fst_two {q a b r₂ : ℕ} (hq : 2 < q) (ha : 0 < a)
    [NeZero (q ^ (a * b) - 1)] [NeZero (q ^ a - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    (ZMod.cyclotomicCoset (q ^ a - 1) q (T 2).1).card = a := by
  rw [card_cyclotomicCoset_fst_apply T 2, modCast_two, card_cyclotomicCoset_two_pow_sub_one hq ha]

end ReductionAndCosetSizes

/-! ### 3. Vertical fibers of $D^*$ over $\mathbb{Z}_{q^a - 1}$ and $T_1$ -/

section SecondOrderFibers

/-- For $1 < q$, $0 < a$, and $0 < b$, the image of $\Omega(1)$ under reduction modulo $q^a - 1$
is $C_{q^a - 1}(1)$. -/
theorem image_modCast_weightOneSet_eq {q a b : ℕ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    (weightOneSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) =
      ZMod.cyclotomicCoset (q ^ a - 1) q 1 := by
  rw [cyclotomicCoset_one_eq_image_range hq ha]; ext y
  simp only [Finset.mem_image, mem_weightOneSet_iff, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩
    rw [modCast_natCast, Nat.cast_pow, natCast_pow_eq_pow_mod_in_zmod_pow_sub_one hq i]
    exact ⟨i % a, Nat.mod_lt i ha, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨((q ^ r : ℕ) : ZMod (q ^ (a * b) - 1)),
      ⟨r, lt_of_lt_of_le hr (Nat.le_mul_of_pos_right a hb), rfl⟩,
      by rw [modCast_natCast, Nat.cast_pow]⟩

/-- For $2 < q$, $0 < a$, and $0 < b$, the image of $B_1(a b)$ under reduction modulo $q^a - 1$
is $C_{q^a - 1}(2)$. -/
theorem image_modCast_weightTwoB1_eq {q a b : ℕ} (hq : 2 < q) (ha : 0 < a) (hb : 0 < b) :
    (weightTwoB1 q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) =
      ZMod.cyclotomicCoset (q ^ a - 1) q 2 := by
  rw [cyclotomicCoset_two_eq_image_range hq ha]; ext y
  simp only [Finset.mem_image, mem_weightTwoB1_iff, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩
    rw [modCast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      natCast_pow_eq_pow_mod_in_zmod_pow_sub_one (by omega) i]
    exact ⟨i % a, Nat.mod_lt i ha, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨((2 * q ^ r : ℕ) : ZMod (q ^ (a * b) - 1)),
      ⟨r, lt_of_lt_of_le hr (Nat.le_mul_of_pos_right a hb), rfl⟩,
      by rw [modCast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]⟩

/-- For $2 < q$, $0 < a$, and $1 < b$, the image of $D^*$ under reduction modulo $q^a - 1$ is
$C_{q^a - 1}(1) \cup C_{q^a - 1}(2) \cup B_2(a)$. -/
theorem image_modCast_secondOrderDualDefiningSet_eq {q a b : ℕ} (hq : 2 < q) (ha : 0 < a)
    (hb : 1 < b) :
    (secondOrderDualDefiningSet q (a * b)).image (modCast q a (a * b) ⟨b, rfl⟩) =
      ZMod.cyclotomicCoset (q ^ a - 1) q 1 ∪ ZMod.cyclotomicCoset (q ^ a - 1) q 2 ∪
        weightTwoB2 q a := by
  have hm : 1 < a * b := by nlinarith
  rw [secondOrderDualDefiningSet_eq_union hq hm, Finset.image_union, Finset.image_union,
    image_modCast_weightOneSet_eq (by omega) ha (by omega),
    image_modCast_weightTwoB1_eq hq ha (by omega),
    image_modCast_weightTwoB2_eq hq ha hb, ← Finset.union_assoc]
  congr 1; rw [Finset.union_assoc, Finset.union_self]

private lemma card_range_mul_filter_mod_eq {a b r₀ : ℕ} (hr₀ : r₀ < a) :
    ((Finset.range (a * b)).filter (fun i ↦ i % a = r₀)).card = b := by
  have ha : 0 < a := by omega
  have himg : ((Finset.range (a * b)).filter (fun i ↦ i % a = r₀)) =
      (Finset.range b).image (fun k ↦ r₀ + a * k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨hi, hmod⟩ ↦ ⟨i / a, Nat.div_lt_of_lt_mul hi, by rw [← hmod, Nat.mod_add_div]⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact ⟨by nlinarith, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀]⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_range]
  intro k₁ k₂ h; dsimp only at h; nlinarith

private lemma pow_injOn_range_zmod_pow_sub_one {q a r₁ r₂ : ℕ} (hq : 1 < q) (hr₁ : r₁ < a)
    (hr₂ : r₂ < a)
    (heq : (q : ZMod (q ^ a - 1)) ^ r₁ = (q : ZMod (q ^ a - 1)) ^ r₂) : r₁ = r₂ := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ a) with rfl | ha1; · omega
  have : NeZero (q ^ a - 1) := neZero_pow_sub_one_of_lt hq (by omega)
  have hcast (r : ℕ) : (q : ZMod (q ^ a - 1)) ^ r = ((q ^ r : ℕ) : ZMod (q ^ a - 1)) := by
    push_cast; rfl
  rw [hcast r₁, hcast r₂] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq ha1 hr₁),
    ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq ha1 hr₂)] at hval
  exact Nat.pow_right_injective hq hval

private lemma two_mul_pow_injOn_range_zmod_pow_sub_one {q a r₁ r₂ : ℕ} (hq : 2 < q) (hr₁ : r₁ < a)
    (hr₂ : r₂ < a)
    (heq : (2 : ZMod (q ^ a - 1)) * (q : ZMod (q ^ a - 1)) ^ r₁ =
      2 * (q : ZMod (q ^ a - 1)) ^ r₂) : r₁ = r₂ := by
  rcases eq_or_lt_of_le (by omega : 1 ≤ a) with rfl | ha1; · omega
  have : NeZero (q ^ a - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  have hcast (r : ℕ) : (2 : ZMod (q ^ a - 1)) * (q : ZMod (q ^ a - 1)) ^ r =
      ((2 * q ^ r : ℕ) : ZMod (q ^ a - 1)) := by push_cast; rfl
  rw [hcast r₁, hcast r₂] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq ha1 hr₁),
    ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq ha1 hr₂)] at hval
  exact Nat.pow_right_injective (by omega) (by omega : q ^ r₁ = q ^ r₂)

/-- For $1 < q$, $0 < a$, $1 < b$, and any $y \in C_{q^a - 1}(1)$, the fiber of $\Omega(1)$
over $y$ under reduction modulo $q^a - 1$ has cardinality $b$. -/
theorem card_filter_weightOneSet_modCast_eq_of_mem_cyclotomicCoset_one {q a b : ℕ} (hq : 1 < q)
    (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 1) :
    ((weightOneSet q (a * b)).filter
      (fun x ↦ modCast q a (a * b) ⟨b, rfl⟩ x = y)).card = b := by
  have hm : 1 < a * b := by nlinarith
  have : NeZero (q ^ (a * b) - 1) := neZero_pow_sub_one_of_lt hq (by omega)
  rw [cyclotomicCoset_one_eq_image_range hq ha, Finset.mem_image] at hy
  obtain ⟨r₀, hr₀, rfl⟩ := hy; rw [Finset.mem_range] at hr₀
  rw [weightOneSet_def, Finset.filter_image, Finset.card_image_of_injOn]
  · have hfilter : (Finset.range (a * b)).filter (fun i ↦
        modCast q a (a * b) ⟨b, rfl⟩ ((q ^ i : ℕ) : ZMod (q ^ (a * b) - 1)) =
          (q : ZMod (q ^ a - 1)) ^ r₀) = (Finset.range (a * b)).filter (fun i ↦ i % a = r₀) := by
      ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      rw [modCast_natCast, Nat.cast_pow, natCast_pow_eq_pow_mod_in_zmod_pow_sub_one hq i]
      exact ⟨fun h ↦ pow_injOn_range_zmod_pow_sub_one hq (Nat.mod_lt i ha) hr₀ h,
        fun h ↦ by rw [h]⟩
    rw [hfilter, card_range_mul_filter_mod_eq hr₀]
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq hm hi.1),
      ZMod.val_natCast_of_lt (pow_lt_pow_sub_one hq hm hj.1)] at hval
    exact Nat.pow_right_injective hq hval

/-- For $2 < q$, $0 < a$, $1 < b$, and any $y \in C_{q^a - 1}(2)$, the fiber of $B_1(a b)$
over $y$ under reduction modulo $q^a - 1$ has cardinality $b$. -/
theorem card_filter_weightTwoB1_modCast_eq_of_mem_cyclotomicCoset_two {q a b : ℕ} (hq : 2 < q)
    (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 2) :
    ((weightTwoB1 q (a * b)).filter
      (fun x ↦ modCast q a (a * b) ⟨b, rfl⟩ x = y)).card = b := by
  have hm : 1 < a * b := by nlinarith
  have : NeZero (q ^ (a * b) - 1) := neZero_pow_sub_one_of_lt (by omega) (by omega)
  rw [cyclotomicCoset_two_eq_image_range hq ha, Finset.mem_image] at hy
  obtain ⟨r₀, hr₀, rfl⟩ := hy; rw [Finset.mem_range] at hr₀
  rw [weightTwoB1_def, Finset.filter_image, Finset.card_image_of_injOn]
  · have hfilter : (Finset.range (a * b)).filter (fun i ↦
        modCast q a (a * b) ⟨b, rfl⟩ ((2 * q ^ i : ℕ) : ZMod (q ^ (a * b) - 1)) =
          2 * (q : ZMod (q ^ a - 1)) ^ r₀) =
        (Finset.range (a * b)).filter (fun i ↦ i % a = r₀) := by
      ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      rw [modCast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        natCast_pow_eq_pow_mod_in_zmod_pow_sub_one (by omega) i]
      exact ⟨fun h ↦ two_mul_pow_injOn_range_zmod_pow_sub_one hq (Nat.mod_lt i ha) hr₀ h,
        fun h ↦ by rw [h]⟩
    rw [hfilter, card_range_mul_filter_mod_eq hr₀]
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hi.1),
      ZMod.val_natCast_of_lt (two_mul_pow_lt_pow_sub_one hq hm hj.1)] at hval
    exact Nat.pow_right_injective (by omega) (by omega : q ^ i = q ^ j)

private lemma filter_modCast_eq_empty_of_notMem_image {q a b : ℕ}
    (S : Finset (ZMod (q ^ (a * b) - 1))) {y : ZMod (q ^ a - 1)}
    (hy : y ∉ S.image (modCast q a (a * b) ⟨b, rfl⟩)) :
    S.filter (fun x ↦ modCast q a (a * b) ⟨b, rfl⟩ x = y) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hx hxy ↦ hy (hxy ▸ Finset.mem_image_of_mem _ hx)

/-- For $2 < q$, $0 < a$, $1 < b$, and any $y \in C_{q^a - 1}(1)$, the fiber in $D^*$ over $y$
equals the fiber in $\Omega(1)$ over $y$. -/
theorem filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one {q a b : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 1) :
    (secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) =
      (weightOneSet q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) := by
  have hm : 1 < a * b := by nlinarith
  rw [secondOrderDualDefiningSet_eq_union hq hm, Finset.filter_union, Finset.filter_union]
  have hB1 :
      (weightTwoB1 q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) = ∅ := by
    refine filter_modCast_eq_empty_of_notMem_image _ ?_
    rw [image_modCast_weightTwoB1_eq hq ha (by omega)]
    exact Finset.disjoint_left.mp (disjoint_cyclotomicCoset_one_two_pow_sub_one hq ha) hy
  have hB2 :
      (weightTwoB2 q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) = ∅ :=
    filter_modCast_eq_empty_of_notMem_image _
      (Finset.disjoint_right.mp
        (disjoint_image_modCast_weightTwoB2_cyclotomicCoset_one hq ha ⟨b, rfl⟩) hy)
  rw [hB1, hB2, Finset.union_empty, Finset.union_empty]

/-- For $2 < q$, $0 < a$, $1 < b$, and any $y \in C_{q^a - 1}(1)$, the fiber in $D^*$ over $y$
has cardinality $b$. -/
theorem card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one {q a b : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 1) :
    ((secondOrderDualDefiningSet q (a * b)).filter
      (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y)).card = b := by
  rw [filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one hq ha hb hy,
    card_filter_weightOneSet_modCast_eq_of_mem_cyclotomicCoset_one (by omega) ha hb hy]

/-- The vertical fiber $\{z \in D^* \mid (T z)_1 = (T 1)_1\}$ has cardinality $b$. -/
theorem card_filter_secondOrderDualDefiningSet_fst_eq_fst_one {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T 1).1)).card = b := by
  have : NeZero (q ^ a - 1) := neZero_pow_sub_one_of_lt (by omega) ha
  simp_rw [fst_apply_eq_iff_modCast_eq T, map_one]
  exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_one hq ha hb
    (ZMod.self_mem_cyclotomicCoset _ q 1)

/-- For $2 < q$, $0 < a$, $1 < b$, and any $y \in C_{q^a - 1}(2)$, the fiber in $D^*$ over $y$
has cardinality $b(b + 1)/2$. -/
theorem card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_two {q a b : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ ZMod.cyclotomicCoset (q ^ a - 1) q 2) :
    ((secondOrderDualDefiningSet q (a * b)).filter
      (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y)).card = b * (b + 1) / 2 := by
  have hm : 1 < a * b := by nlinarith
  rw [secondOrderDualDefiningSet_eq_union hq hm, Finset.filter_union, Finset.filter_union]
  have hW1 :
      (weightOneSet q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) = ∅ := by
    refine filter_modCast_eq_empty_of_notMem_image _ ?_
    rw [image_modCast_weightOneSet_eq (by omega) ha (by omega)]
    exact Finset.disjoint_right.mp (disjoint_cyclotomicCoset_one_two_pow_sub_one hq ha) hy
  rw [hW1, Finset.empty_union,
    Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (disjoint_weightTwoB1_weightTwoB2 hq hm)),
    card_filter_weightTwoB1_modCast_eq_of_mem_cyclotomicCoset_two hq ha hb hy,
    card_filter_weightTwoB2_modCast_eq_of_mem_cyclotomicCoset_two hq ha hy]
  have hmul : b * (b + 1) = b * (b - 1) + 2 * b := by
    rcases b with _ | b'
    · omega
    · simp only [Nat.add_sub_cancel]; ring
  rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2), add_comm]

/-- The vertical fiber $\{z \in D^* \mid (T z)_1 = (T 2)_1\}$ has cardinality $b(b + 1)/2$. -/
theorem card_filter_secondOrderDualDefiningSet_fst_eq_fst_two {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂) :
    ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T 2).1)).card =
      b * (b + 1) / 2 := by
  have : NeZero (q ^ a - 1) := neZero_pow_sub_one_of_lt (by omega) ha
  simp_rw [fst_apply_eq_iff_modCast_eq T, modCast_two]
  exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_cyclotomicCoset_two hq ha hb
    (ZMod.self_mem_cyclotomicCoset _ q 2)

/-- For $2 < q$, $0 < a$, $1 < b$, and any $y \in B_2(a)$, the fiber in $D^*$ over $y$
has cardinality $b^2$. -/
theorem card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_weightTwoB2 {q a b : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) {y : ZMod (q ^ a - 1)}
    (hy : y ∈ weightTwoB2 q a) :
    ((secondOrderDualDefiningSet q (a * b)).filter
      (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y)).card = b ^ 2 := by
  have hm : 1 < a * b := by nlinarith
  rw [secondOrderDualDefiningSet_eq_union hq hm, Finset.filter_union, Finset.filter_union]
  have hW1 :
      (weightOneSet q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) = ∅ := by
    refine filter_modCast_eq_empty_of_notMem_image _ ?_
    rw [image_modCast_weightOneSet_eq (by omega) ha (by omega)]
    exact Finset.disjoint_left.mp (disjoint_weightTwoB2_cyclotomicCoset_one hq ha) hy
  have hB1 :
      (weightTwoB1 q (a * b)).filter (fun z ↦ modCast q a (a * b) ⟨b, rfl⟩ z = y) = ∅ := by
    refine filter_modCast_eq_empty_of_notMem_image _ ?_
    rw [image_modCast_weightTwoB1_eq hq ha (by omega)]
    exact Finset.disjoint_left.mp (disjoint_weightTwoB2_cyclotomicCoset_two hq ha) hy
  rw [hW1, hB1, Finset.union_empty, Finset.empty_union,
    card_filter_weightTwoB2_modCast_eq_of_mem_weightTwoB2 hq ha hy]

/-- For any $u \in \mathbb{Z}_{q^{a b} - 1}$ reducing modulo $q^a - 1$ into $B_2(a)$, the vertical
fiber $\{z \in D^* \mid (T z)_1 = (T u)_1\}$ has cardinality $b^2$. -/
theorem card_filter_secondOrderDualDefiningSet_fst_eq_of_mem_weightTwoB2 {q a b r₂ : ℕ}
    (hq : 2 < q) (ha : 0 < a) (hb : 1 < b) [NeZero (q ^ (a * b) - 1)]
    (T : ZMod (q ^ (a * b) - 1) ≃+ ZMod (q ^ a - 1) × ZMod r₂)
    {u : ZMod (q ^ (a * b) - 1)} (hu : modCast q a (a * b) ⟨b, rfl⟩ u ∈ weightTwoB2 q a) :
    ((secondOrderDualDefiningSet q (a * b)).filter (fun z ↦ (T z).1 = (T u).1)).card = b ^ 2 := by
  simp_rw [fst_apply_eq_iff_modCast_eq T]
  exact card_filter_secondOrderDualDefiningSet_modCast_eq_of_mem_weightTwoB2 hq ha hb hu

end SecondOrderFibers

end Papers.arxiv_2401_16911
