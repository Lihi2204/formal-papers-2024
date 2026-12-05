module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import Papers.arxiv_2401_09645.Defs
public import Papers.arxiv_2401_09645.TwoGroupGenerators
public import Papers.arxiv_2401_09645.SemidihedralStructure

/-!
# Conjugacy Diameters of Semidihedral $2$-Groups

This module formalizes the intermediate two-generator conjugacy diameters and the main conjugacy
diameter theorem for semidihedral $2$-groups ($SD_n$ for $n \ge 4$, realized canonically as
`SemidihedralGroupOfOrderTwoPow n = SemidihedralGroup (n - 4)`), corresponding to Sections 1.2
and 3 of Aseeri--Kaspczyk (`arXiv:2401.09645v1`), inside `namespace Papers.«arxiv-2401.09645»`.

## Main declarations

- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjDiamSet_S1`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjDiamSet_S2`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjDiamSet_S3`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjugacyDiameter_eq`.
- `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_ofOrderTwoPow`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_ofOrderTwoPow_four`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_zero`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_ofOrderTwoPow_of_five_le`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_succ`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_eq`,
  `Papers.«arxiv-2401.09645».Semidihedral.conjugacyDiameter_of_mulEquiv`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.2 `\label{MainResult1}` — `Semidihedral.conjugacyDiameter_ofOrderTwoPow` and
  branch / isomorphism-invariant corollaries.
- Section 3 `\label{sectiontoprovesemidihedra}` (i)--(iii) — `conjDiamSet_S1`, `conjDiamSet_S2`,
  `conjDiamSet_S3`, `IsSemidihedralStdGenPair.conjugacyDiameter_eq`.
-/

public section

namespace Papers.arxiv_2401_09645

open Group
open scoped Pointwise

namespace IsSemidihedralStdGenPair

/-! ### 4. Intermediate Conjugacy Diameters and Main Formula -/

section IntermediateDiameters

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

private lemma zmod_two_natCast_eq_zero_iff (r : ℕ) : (r : ZMod 2) = 0 ↔ Even r := by
  rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]

private lemma zmod_two_natCast_eq_one_iff (r : ℕ) : (r : ZMod 2) = 1 ↔ Odd r := by
  rw [← Nat.not_even_iff_odd, ← zmod_two_natCast_eq_zero_iff]
  exact (by decide : ∀ u : ZMod 2, u = 1 ↔ u ≠ 0) _

private lemma conjClass_even_mul_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {v : ℕ} (hv : Even v) :
    {x : G | IsConj (a ^ v * b) x} =
      {x : G | ∃ r : ℕ, Even r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  obtain ⟨r₁, hr₁_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn v
  have h1 : IsConj (a ^ 2 * b) (a ^ r₁ * b) := by
    change a ^ r₁ * b ∈ {x : G | IsConj (a ^ 2 * b) x}
    rw [h.conjClass_sq_mul_b hn hcard]
    exact ⟨r₁, hpar.mpr (Int.even_natCast v |>.mpr hv), hr₁_lt, rfl⟩
  rw [(by rw [← zpow_natCast a v, ha_eq] : a ^ v * b = a ^ r₁ * b), ← h.conjClass_sq_mul_b hn hcard]
  ext x; exact ⟨fun hx ↦ h1.trans hx, fun hx ↦ h1.symm.trans hx⟩

private lemma conjClass_odd_mul_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {o : ℕ} (ho : Odd o) :
    {x : G | IsConj (a ^ o * b) x} =
      {x : G | ∃ r : ℕ, Odd r ∧ 0 < r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  obtain ⟨r₂, hr₂_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn o
  have hr₂_odd : Odd r₂ := by
    rw [← Nat.not_even_iff_odd, hpar, Int.even_natCast]; exact Nat.not_even_iff_odd.mpr ho
  have h1 : IsConj (a * b) (a ^ r₂ * b) := by
    change a ^ r₂ * b ∈ {x : G | IsConj (a * b) x}
    rw [h.conjClass_a_mul_b hn hcard]; exact ⟨r₂, hr₂_odd, hr₂_odd.pos, hr₂_lt, rfl⟩
  rw [(by rw [← zpow_natCast a o, ha_eq] : a ^ o * b = a ^ r₂ * b), ← h.conjClass_a_mul_b hn hcard]
  ext x; exact ⟨fun hx ↦ h1.trans hx, fun hx ↦ h1.symm.trans hx⟩

private lemma conjSymm_pair_pow_mul_pow (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (k o₁ : ℕ) :
    conjSymm ({a ^ k * b, a ^ o₁} : Set G) =
      ({x : G | IsConj (a ^ k * b) x} ∪ {x : G | IsConj (a ^ k * b)⁻¹ x}) ∪
        {a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} := by
  ext x; rw [mem_conjSymm_iff]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, s, hs, rfl⟩; rcases hs with (rfl | rfl) | (hsi | hsi)
    · exact Or.inl (Or.inl (isConj_iff_inv_mul_mul.mpr ⟨g, rfl⟩))
    · right
      have hmem : g⁻¹ * a ^ o₁ * g ∈ {x : G | IsConj (a ^ (o₁ : ℤ)) x} := by
        rw [zpow_natCast]; exact isConj_iff_inv_mul_mul.mpr ⟨g, rfl⟩
      rw [h.conjClass_zpow_a hn hcard o₁] at hmem
      exact hmem.elim Or.inl (fun h2 ↦ Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inl (Or.inr (by rw [← inv_inv s, hsi]; exact isConj_iff_inv_mul_mul.mpr ⟨g, rfl⟩))
    · right
      have hs_eq : s = a ^ (-o₁ : ℤ) := by rw [zpow_neg, zpow_natCast, ← inv_inv s, hsi]
      subst hs_eq
      have hmem : g⁻¹ * a ^ (-o₁ : ℤ) * g ∈ {x : G | IsConj (a ^ (-o₁ : ℤ)) x} :=
        isConj_iff_inv_mul_mul.mpr ⟨g, rfl⟩
      rw [h.conjClass_zpow_a hn hcard (-o₁)] at hmem
      exact hmem.elim (fun h1 ↦ Or.inr (Or.inl h1)) (fun h2 ↦ Or.inr (Or.inr (Or.inr h2)))
  · rintro ((hx | hx) | (rfl | rfl | rfl | rfl))
    · obtain ⟨g, hg⟩ := isConj_iff_inv_mul_mul.mp hx
      exact ⟨g, a ^ k * b, Or.inl (Or.inl rfl), hg.symm⟩
    · obtain ⟨g, hg⟩ := isConj_iff_inv_mul_mul.mp hx
      exact ⟨g, (a ^ k * b)⁻¹, Or.inr (Or.inl (by simp)), hg.symm⟩
    · exact ⟨1, a ^ o₁, Or.inl (Or.inr rfl), by simp [zpow_natCast]⟩
    · exact ⟨1, (a ^ o₁)⁻¹, Or.inr (Or.inr (by simp)), by simp [zpow_neg, zpow_natCast]⟩
    · exact ⟨b, a ^ o₁, Or.inl (Or.inr rfl), by
        rw [h.b_inv, ← zpow_natCast, h.b_mul_zpow_mul_b (o₁ : ℤ)]⟩
    · exact ⟨b, (a ^ o₁)⁻¹, Or.inr (Or.inr (by simp)), by
        rw [h.b_inv, ← zpow_natCast, ← zpow_neg, h.b_mul_zpow_mul_b (-o₁ : ℤ)]⟩

private lemma four_odd_modEq_eight (r₁ r₂ : Fin 8) (hr₁ : Odd r₁.val) (hr₂ : Odd r₂.val) :
    (r₁.val : ℤ) ≡ r₂.val [ZMOD 8] ∨ (r₁.val : ℤ) ≡ -r₂.val [ZMOD 8] ∨
      (r₁.val : ℤ) ≡ -r₂.val + 4 [ZMOD 8] ∨ (r₁.val : ℤ) ≡ r₂.val + 4 [ZMOD 8] := by
  revert r₁ r₂ hr₁ hr₂; decide

private lemma int_odd_of_nat_odd {k : ℕ} (hk : Odd k) : Odd (k : ℤ) := by
  obtain ⟨m, rfl⟩ := hk; exact ⟨m, by push_cast; ring⟩

private lemma pow_a_mem_odd_class_of_four {a b : G}
    (h : IsSemidihedralStdGenPair 4 a b) {o₁ l : ℕ} (ho₁ : Odd o₁) (hl : Odd l) :
    a ^ l ∈ ({a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (4 - 2))) ^ (o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (4 - 2))) ^ (-o₁ : ℤ)} : Set G) := by
  let r₁ : Fin 8 := ⟨l % 8, Nat.mod_lt l (by decide)⟩
  let r₂ : Fin 8 := ⟨o₁ % 8, Nat.mod_lt o₁ (by decide)⟩
  have hr₁_odd : Odd r₁.val := by simpa [r₁, Nat.odd_iff] using (Nat.odd_iff.mp hl)
  have hr₂_odd : Odd r₂.val := by simpa [r₂, Nat.odd_iff] using (Nat.odd_iff.mp ho₁)
  have hl_mod : (l : ℤ) ≡ (r₁.val : ℤ) [ZMOD 8] := by
    simpa [r₁] using (Int.mod_modEq (l : ℤ) 8).symm
  have ho_mod : (r₂.val : ℤ) ≡ (o₁ : ℤ) [ZMOD 8] := by
    simpa [r₂] using (Int.mod_modEq (o₁ : ℤ) 8)
  have ho_odd_int : Odd (o₁ : ℤ) := int_odd_of_nat_odd ho₁
  have hrem₁ := h.zpow_neg_one_add_pow_two_of_odd (by decide : 4 ≤ 4) ho_odd_int
  have hrem₂ := h.zpow_neg_one_add_pow_two_of_odd (by decide : 4 ≤ 4) ho_odd_int.neg
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    hrem₁, hrem₂, neg_neg, ← zpow_natCast a l, ← zpow_natCast a (2 ^ (4 - 2)),
    ← zpow_add, ← zpow_add]
  have mod8 : ∀ z : ℤ, (l : ℤ) ≡ z [ZMOD 8] → a ^ (l : ℤ) = a ^ z := fun z hz ↦
    h.zpow_a_eq_zpow_a_of_modEq (by simpa using hz)
  rcases four_odd_modEq_eight r₁ r₂ hr₁_odd hr₂_odd with h1 | h2 | h3 | h4
  · exact Or.inl (mod8 _ (hl_mod.trans (h1.trans ho_mod)))
  · exact Or.inr (Or.inl (mod8 _ (hl_mod.trans (h2.trans ho_mod.neg))))
  · exact Or.inr (Or.inr (Or.inl (mod8 _ (hl_mod.trans (h3.trans (ho_mod.neg.add_right 4))))))
  · exact Or.inr (Or.inr (Or.inr (mod8 _ (hl_mod.trans (h4.trans (ho_mod.add_right 4))))))

private lemma exists_odd_pow_notMem_four_set (hn : 5 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {o₁ : ℕ} (ho₁ : Odd o₁) :
    ∃ l : ℕ, Odd l ∧ a ^ l ∉ ({a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} : Set G) := by
  have hn4 : 4 ≤ n := by omega
  have ho_odd_int : Odd (o₁ : ℤ) := int_odd_of_nat_odd ho₁
  have hrem₁ := h.zpow_neg_one_add_pow_two_of_odd hn4 ho_odd_int
  have hrem₂ := h.zpow_neg_one_add_pow_two_of_odd hn4 ho_odd_int.neg
  let M : ℕ := 2 ^ (n - 1); let H : ℕ := 2 ^ (n - 2)
  have hH_ge8 : 8 ≤ H := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM_eq : M = 2 * H := by dsimp only [M, H]; rw [← pow_succ']; congr 1; omega
  have hne : ∀ c : ℕ, 0 < c → c < H → (c : ZMod M) ≠ 0 ∧ (c : ZMod M) ≠ (H : ZMod M) := by
    intro c hc0 hcH; refine ⟨fun h0 ↦ ?_, fun hH ↦ ?_⟩
    · have hle := Nat.le_of_dvd hc0 ((ZMod.natCast_eq_zero_iff c M).mp h0); omega
    · have hsub : ((H - c : ℕ) : ZMod M) = 0 := by rw [Nat.cast_sub hcH.le, hH, sub_self]
      have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (H - c) M).mp hsub); omega
  obtain ⟨h2ne0, h2neH⟩ := hne 2 (by decide) (by omega)
  obtain ⟨h4ne0, h4neH⟩ := hne 4 (by decide) (by omega)
  have hnegH : -(H : ZMod M) = (H : ZMod M) := by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, ← hM_eq,
      ZMod.natCast_self]
  have hmem_zmod : ∀ l : ℕ, a ^ l ∈ ({a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} : Set G) →
      (l : ZMod M) = -(o₁ : ZMod M) ∨ (l : ZMod M) = -(o₁ : ZMod M) + (H : ZMod M) ∨
        (l : ZMod M) = (o₁ : ZMod M) ∨ (l : ZMod M) = (o₁ : ZMod M) + (H : ZMod M) := by
    intro l hl
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      hrem₁, hrem₂, neg_neg] at hl
    have to_zmod : ∀ z : ℤ, a ^ l = a ^ z → (l : ZMod M) = (z : ZMod M) := fun z hz ↦ by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, h.orderOf_a, ← ZMod.intCast_eq_intCast_iff] at hz
      simpa only [Int.cast_natCast] using hz
    rcases hl with hl | hl | hl | hl
    · exact Or.inr (Or.inr (Or.inl (by simpa using to_zmod o₁ hl)))
    · exact Or.inl (by simpa using to_zmod (-o₁) hl)
    · rw [← zpow_natCast a (2 ^ (n - 2)), ← zpow_add] at hl
      exact Or.inr (Or.inl (by simpa [H] using to_zmod (-o₁ + (H : ℤ)) hl))
    · rw [← zpow_natCast a (2 ^ (n - 2)), ← zpow_add] at hl
      exact Or.inr (Or.inr (Or.inr (by simpa [H] using to_zmod (o₁ + (H : ℤ)) hl)))
  by_cases h1 : a ^ (o₁ + 2) ∉ ({a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
      (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} : Set G)
  · exact ⟨o₁ + 2, ho₁.add_even (by decide), h1⟩
  · refine ⟨o₁ + 4, ho₁.add_even (by decide), fun h2 ↦ ?_⟩
    rw [not_not] at h1
    have split_c : ∀ c : ℕ, (c : ZMod M) ≠ 0 → (c : ZMod M) ≠ (H : ZMod M) →
        a ^ (o₁ + c) ∈ ({a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} : Set G) →
        (o₁ : ZMod M) + c = -(o₁ : ZMod M) ∨
          (o₁ : ZMod M) + c = -(o₁ : ZMod M) + (H : ZMod M) := fun c hc0 hcH hc ↦ by
      have hzm := hmem_zmod (o₁ + c) hc; simp only [Nat.cast_add] at hzm
      rcases hzm with hb | hc' | ha | hd
      · exact Or.inl hb
      · exact Or.inr hc'
      · exact absurd (by linear_combination ha) hc0
      · exact absurd (by linear_combination hd) hcH
    rcases split_c 2 (by simpa using h2ne0) (by simpa using h2neH) h1 with h1a | h1b <;>
      rcases split_c 4 (by simpa using h4ne0) (by simpa using h4neH) h2 with h2a | h2b
    · exact h2ne0 (by linear_combination h2a - h1a)
    · exact h2neH (by linear_combination h2b - h1a)
    · exact h2neH (by linear_combination (h2a - h1b) + hnegH)
    · exact h2ne0 (by linear_combination h2b - h1b)

private lemma a_sq_not_one (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) : a ^ 2 ≠ 1 := by
  intro heq
  have hle := Nat.le_of_dvd (by decide) (h.orderOf_a ▸ orderOf_dvd_of_pow_eq_one heq)
  have h8 : 8 ≤ 2 ^ (n - 1) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma mem_conjSymm_of_mem_conjBall_two_of_abHom (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {S : Set G}
    (hS_atmost_two : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      abHom hn hcard h s₁ * abHom hn hcard h s₂ ≠ (Multiplicative.ofAdd (1 : ZMod 2), 1))
    {g : G} (hg_ab : abHom hn hcard h g = (Multiplicative.ofAdd (1 : ZMod 2), 1))
    (hg_ball : g ∈ conjBall S 2) : g ∈ conjSymm S := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← conjBall_mul_conjBall S 1 1] at hg_ball
  rcases hg_ball with ⟨u, hu, v, hv, rfl⟩
  dsimp only at hg_ab ⊢; rw [conjBall_one, Set.mem_insert_iff] at hu hv
  rcases hu with rfl | hu_conj
  · rw [one_mul] at hg_ab ⊢
    rcases hv with rfl | hv_conj
    · simp only [map_one] at hg_ab; exact absurd (congrArg Prod.fst hg_ab) (by decide)
    · exact hv_conj
  · rcases hv with rfl | hv_conj
    · rw [mul_one]; exact hu_conj
    · obtain ⟨s₁, hs₁, h1⟩ := exists_mem_abHom_eq_of_mem_conjSymm hn hcard h hu_conj
      obtain ⟨s₂, hs₂, h2⟩ := exists_mem_abHom_eq_of_mem_conjSymm hn hcard h hv_conj
      rw [map_mul, h1, h2] at hg_ab; exact False.elim (hS_atmost_two s₁ hs₁ s₂ hs₂ hg_ab)

private lemma two_le_conjDiamSet_of_a_sq_notMem_conjSymm (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {S : Set G} (hS_gen : NormallyGenerates S)
    (hS_ab_11 : ∀ s ∈ S, abHom hn hcard h s ≠ (1, 1)) : (2 : ENat) ≤ conjDiamSet S := by
  have ha_sq_not_ball1 : a ^ 2 ∉ conjBall S 1 := by
    rw [conjBall_one, Set.mem_insert_iff]; rintro (h1 | hconj)
    · exact a_sq_not_one hn h h1
    · obtain ⟨s, hs, heq⟩ := exists_mem_abHom_eq_of_mem_conjSymm hn hcard h hconj
      rw [abHom_pow_a hn hcard h 2] at heq
      have h2eq : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2eq, ofAdd_zero] at heq; exact hS_ab_11 s hs heq.symm
  refine le_conjDiamSet_of_exists ⟨a ^ 2, ?_⟩
  change ((2 : ℕ) : ENat) ≤ (conjLength S (a ^ 2) : ENat); rw [Nat.cast_le]
  by_contra hlt; exact ha_sq_not_ball1 ((conjLength_le_iff hS_gen (a ^ 2) 1).mp (by omega))

private lemma conjDiamSet_S1_or_S2 (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (k o₁ : ℕ) (ho₁ : Odd o₁)
    (hS_gen : NormallyGenerates ({a ^ k * b, a ^ o₁} : Set G))
    (hC_eq : conjSymm ({a ^ k * b, a ^ o₁} : Set G) =
      {x : G | ∃ r : ℕ, r % 2 = k % 2 ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} ∪
        {a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)})
    (hcoset_ball2 : ∀ r : ℕ, a ^ r * b ∈ conjBall ({a ^ k * b, a ^ o₁} : Set G) 2)
    (hpow_even_ball2 : ∀ r : ℕ, Even r → a ^ r ∈ conjBall ({a ^ k * b, a ^ o₁} : Set G) 2)
    (hpow_odd_ball3 : 5 ≤ n → ∀ r : ℕ, Odd r →
      a ^ r ∈ conjBall ({a ^ k * b, a ^ o₁} : Set G) 3)
    (hS_prod : ∀ s₁ ∈ ({a ^ k * b, a ^ o₁} : Set G),
      ∀ s₂ ∈ ({a ^ k * b, a ^ o₁} : Set G),
      abHom hn hcard h s₁ * abHom hn hcard h s₂ ≠ (Multiplicative.ofAdd (1 : ZMod 2), 1)) :
    conjDiamSet ({a ^ k * b, a ^ o₁} : Set G) = if n = 4 then 2 else 3 := by
  have hS_ab_11 : ∀ s ∈ ({a ^ k * b, a ^ o₁} : Set G), abHom hn hcard h s ≠ (1, 1) := by
    rintro s (rfl | rfl)
    · rw [abHom_pow_a_mul_b hn hcard h k]
      exact fun heq ↦ absurd (congrArg Prod.snd heq) (by dsimp only; decide)
    · rw [abHom_pow_a hn hcard h o₁, (zmod_two_natCast_eq_one_iff o₁).mpr ho₁]; decide
  have h2le := two_le_conjDiamSet_of_a_sq_notMem_conjSymm hn hcard h hS_gen hS_ab_11
  split_ifs with hn4
  · subst hn4; apply le_antisymm _ h2le
    rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS_gen 2]
    intro g
    rcases h.eq_pow_or_pow_mul (by decide : 4 ≤ 4) hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · rcases Nat.even_or_odd r with hr_e | hr_o
      · exact hpow_even_ball2 r hr_e
      · refine conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one _ ?_)
        rw [hC_eq]; exact Or.inr (pow_a_mem_odd_class_of_four h ho₁ hr_o)
    · exact hcoset_ball2 r
  · have hn5 : 5 ≤ n := by omega
    apply le_antisymm
    · rw [show (3 : ENat) = ((3 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS_gen 3]
      intro g; rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
      · rcases Nat.even_or_odd r with hr_e | hr_o
        · exact conjBall_mono_nat (by decide : 2 ≤ 3) (hpow_even_ball2 r hr_e)
        · exact hpow_odd_ball3 hn5 r hr_o
      · exact conjBall_mono_nat (by decide : 2 ≤ 3) (hcoset_ball2 r)
    · obtain ⟨l, hl_odd, hl_not⟩ := exists_odd_pow_notMem_four_set hn5 h ho₁
      have hl_not_symm : a ^ l ∉ conjSymm ({a ^ k * b, a ^ o₁} : Set G) := by
        rw [hC_eq]; rintro (⟨r, -, -, hr_eq⟩ | hmem)
        · exact h.pow_a_ne_pow_a_mul_b hn l r hr_eq
        · exact hl_not hmem
      have hl_ab : abHom hn hcard h (a ^ l) = (Multiplicative.ofAdd (1 : ZMod 2), 1) := by
        rw [abHom_pow_a hn hcard h l, (zmod_two_natCast_eq_one_iff l).mpr hl_odd]
      have hl_not_ball2 : a ^ l ∉ conjBall ({a ^ k * b, a ^ o₁} : Set G) 2 := fun hb2 ↦
        hl_not_symm (mem_conjSymm_of_mem_conjBall_two_of_abHom hn hcard h hS_prod hl_ab hb2)
      refine le_conjDiamSet_of_exists ⟨a ^ l, ?_⟩
      change ((3 : ℕ) : ENat) ≤ (conjLength ({a ^ k * b, a ^ o₁} : Set G) (a ^ l) : ENat)
      rw [Nat.cast_le]; by_contra hlt
      exact hl_not_ball2 ((conjLength_le_iff hS_gen (a ^ l) 2).mp (by omega))

/-- For $n \ge 4$, $|G| = 2^n$, a semidihedral standard generator pair $(a, b)$, even
$v_1 \in \mathbb{N}$, and odd $o_1 \in \mathbb{N}$, the conjugacy diameter of $G$ with respect to
$\{a^{v_1} b, a^{o_1}\}$ is $2$ if $n = 4$ and $3$ if $n \ge 5$. -/
theorem conjDiamSet_S1 (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {v₁ o₁ : ℕ} (hv₁ : Even v₁) (ho₁ : Odd o₁) :
    conjDiamSet ({a ^ v₁ * b, a ^ o₁} : Set G) = if n = 4 then 2 else 3 := by
  let S₁ : Set G := {a ^ v₁ * b, a ^ o₁}
  have hS₁_gen : NormallyGenerates S₁ := h.normallyGenerates_pair_pow_mul_pow_odd hn hcard v₁ ho₁
  have hC₁ : conjSymm S₁ =
      {x : G | ∃ r : ℕ, r % 2 = v₁ % 2 ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} ∪
        {a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} := by
    have hinv : {x : G | IsConj (a ^ v₁ * b)⁻¹ x} =
        {x : G | ∃ r : ℕ, Even r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
      obtain ⟨r₁, hr₁_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn v₁
      obtain ⟨m', hm'_even, -, hm'_eq⟩ :=
        h.inv_pow_mul_b_of_even hn hr₁_lt (hpar.mpr (Int.even_natCast v₁ |>.mpr hv₁))
      rw [(by rw [← zpow_natCast a v₁, ha_eq, hm'_eq] : (a ^ v₁ * b)⁻¹ = a ^ m' * b)]
      exact h.conjClass_even_mul_b hn hcard hm'_even
    rw [conjSymm_pair_pow_mul_pow hn hcard h v₁ o₁, h.conjClass_even_mul_b hn hcard hv₁, hinv,
      Set.union_self]
    congr 1; ext x; simp [Nat.even_iff.mp hv₁, Nat.even_iff]
  have hcoset_even_ball1 : ∀ r : ℕ, Even r → a ^ r * b ∈ conjBall S₁ 1 := fun r hr_even ↦ by
    obtain ⟨r', hr'_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn r
    rw [(by rw [← zpow_natCast a r, ha_eq] : a ^ r * b = a ^ r' * b)]
    refine conjSymm_subset_conjBall_one S₁ (hC₁ ▸ Or.inl
      ⟨r', by rw [Nat.even_iff.mp (hpar.mpr (Int.even_natCast r |>.mpr hr_even)),
        Nat.even_iff.mp hv₁], hr'_lt, rfl⟩)
  have hcoset_ball2 : ∀ r : ℕ, a ^ r * b ∈ conjBall S₁ 2 := fun r ↦ by
    rcases Nat.even_or_odd r with hr_e | hr_o
    · exact conjBall_mono_nat (by decide : 1 ≤ 2) (hcoset_even_ball1 r hr_e)
    · obtain ⟨r', hr'_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn ((r : ℤ) - (o₁ : ℤ))
      have hr'_even : Even r' := by
        rw [hpar, Int.even_sub]
        exact iff_of_false (by simpa [Int.even_natCast] using Nat.not_even_iff_odd.mpr hr_o)
          (by simpa [Int.even_natCast] using Nat.not_even_iff_odd.mpr ho₁)
      have heq : a ^ r * b = a ^ o₁ * (a ^ r' * b) := by
        rw [← ha_eq, ← zpow_natCast a r, ← zpow_natCast a o₁, (h.usefulCalculations _ _).2.2]
        congr 2; ring
      rw [heq, ← conjBall_mul_conjBall S₁ 1 1]
      exact Set.mul_mem_mul (conjSymm_subset_conjBall_one S₁ (mem_conjSymm_of_mem (by simp [S₁])))
        (hcoset_even_ball1 r' hr'_even)
  have hpow_even_ball2 : ∀ r : ℕ, Even r → a ^ r ∈ conjBall S₁ 2 := fun r hr_e ↦ by
    rw [(by rw [mul_assoc, h.b_mul_self, mul_one] : a ^ r = (a ^ r * b) * b),
      ← conjBall_mul_conjBall S₁ 1 1]
    exact Set.mul_mem_mul (hcoset_even_ball1 r hr_e)
      ((by simp : b = a ^ 0 * b) ▸ hcoset_even_ball1 0 Even.zero)
  refine conjDiamSet_S1_or_S2 hn hcard h v₁ o₁ ho₁ hS₁_gen hC₁ hcoset_ball2 hpow_even_ball2
    (fun _ r _ ↦ by
      rw [(by rw [mul_assoc, h.b_mul_self, mul_one] : a ^ r = (a ^ r * b) * b),
        ← conjBall_mul_conjBall S₁ 2 1]
      exact Set.mul_mem_mul (hcoset_ball2 r)
        ((by simp : b = a ^ 0 * b) ▸ hcoset_even_ball1 0 Even.zero)) ?_
  rintro s₁ (rfl | rfl) s₂ (rfl | rfl) <;>
    simp only [abHom_pow_a_mul_b, abHom_pow_a, (zmod_two_natCast_eq_zero_iff v₁).mpr hv₁,
      (zmod_two_natCast_eq_one_iff o₁).mpr ho₁, ofAdd_zero] <;>
    decide

/-- For $n \ge 4$, $|G| = 2^n$, a semidihedral standard generator pair $(a, b)$, and odd
$o_2, o_1 \in \mathbb{N}$, the conjugacy diameter of $G$ with respect to $\{a^{o_2} b, a^{o_1}\}$
is $2$ if $n = 4$ and $3$ if $n \ge 5$. -/
theorem conjDiamSet_S2 (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {o₂ o₁ : ℕ} (ho₂ : Odd o₂) (ho₁ : Odd o₁) :
    conjDiamSet ({a ^ o₂ * b, a ^ o₁} : Set G) = if n = 4 then 2 else 3 := by
  let S₂ : Set G := {a ^ o₂ * b, a ^ o₁}
  have hS₂_gen : NormallyGenerates S₂ := h.normallyGenerates_pair_pow_mul_pow_odd hn hcard o₂ ho₁
  have hC₂ : conjSymm S₂ =
      {x : G | ∃ r : ℕ, r % 2 = o₂ % 2 ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} ∪
        {a ^ (o₁ : ℤ), a ^ (-o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (o₁ : ℤ),
          (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ (-o₁ : ℤ)} := by
    have hinv : {x : G | IsConj (a ^ o₂ * b)⁻¹ x} =
        {x : G | ∃ r : ℕ, Odd r ∧ 0 < r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
      obtain ⟨r₂, hr₂_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn o₂
      have hr₂_odd : Odd r₂ := by
        rw [← Nat.not_even_iff_odd, hpar, Int.even_natCast]; exact Nat.not_even_iff_odd.mpr ho₂
      obtain ⟨m', hm'_odd, _, -, hm'_eq⟩ := h.inv_pow_mul_b_of_odd hn hr₂_odd.pos hr₂_lt hr₂_odd
      rw [(by rw [← zpow_natCast a o₂, ha_eq, hm'_eq] : (a ^ o₂ * b)⁻¹ = a ^ m' * b)]
      exact h.conjClass_odd_mul_b hn hcard hm'_odd
    rw [conjSymm_pair_pow_mul_pow hn hcard h o₂ o₁, h.conjClass_odd_mul_b hn hcard ho₂, hinv,
      Set.union_self]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Nat.odd_iff.mp ho₂, Nat.odd_iff]
    exact ⟨fun ⟨r, hmod, _, hr, hx⟩ ↦ ⟨r, hmod, hr, hx⟩,
      fun ⟨r, hmod, hr, hx⟩ ↦ ⟨r, hmod, by omega, hr, hx⟩⟩
  have hcoset_odd_ball1 : ∀ r : ℕ, Odd r → a ^ r * b ∈ conjBall S₂ 1 := fun r hr_odd ↦ by
    obtain ⟨r', hr'_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn r
    have hr'_odd : Odd r' := by
      rw [← Nat.not_even_iff_odd, hpar, Int.even_natCast]; exact Nat.not_even_iff_odd.mpr hr_odd
    rw [(by rw [← zpow_natCast a r, ha_eq] : a ^ r * b = a ^ r' * b)]
    refine conjSymm_subset_conjBall_one S₂ (hC₂ ▸ Or.inl
      ⟨r', by rw [Nat.odd_iff.mp hr'_odd, Nat.odd_iff.mp ho₂], hr'_lt, rfl⟩)
  have hzpow_odd_ball1 : ∀ z : ℤ, Odd z → a ^ z * b ∈ conjBall S₂ 1 := fun z hz_odd ↦ by
    obtain ⟨r', _, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn z
    rw [ha_eq]
    exact hcoset_odd_ball1 r'
      (by rw [← Nat.not_even_iff_odd, hpar]; exact Int.not_even_iff_odd.mpr hz_odd)
  have hcoset_ball2 : ∀ r : ℕ, a ^ r * b ∈ conjBall S₂ 2 := fun r ↦ by
    rcases Nat.even_or_odd r with hr_e | hr_o
    · have heq : a ^ r * b = a ^ o₁ * (a ^ ((r : ℤ) - (o₁ : ℤ)) * b) := by
        rw [← zpow_natCast a r, ← zpow_natCast a o₁, (h.usefulCalculations _ _).2.2]; congr 2; ring
      have hdiff_odd : Odd ((r : ℤ) - (o₁ : ℤ)) := by
        rw [← Int.not_even_iff_odd, Int.even_sub]
        have ho' : ¬ Even (o₁ : ℤ) := by simpa [Int.even_natCast] using Nat.not_even_iff_odd.mpr ho₁
        exact fun hc ↦ ho' (hc.mp (Int.even_natCast r |>.mpr hr_e))
      rw [heq, ← conjBall_mul_conjBall S₂ 1 1]
      exact Set.mul_mem_mul (conjSymm_subset_conjBall_one S₂ (mem_conjSymm_of_mem (by simp [S₂])))
        (hzpow_odd_ball1 _ hdiff_odd)
    · exact conjBall_mono_nat (by decide : 1 ≤ 2) (hcoset_odd_ball1 r hr_o)
  have hpow_even_ball2 : ∀ r : ℕ, Even r → a ^ r ∈ conjBall S₂ 2 := fun r hr_e ↦ by
    let ohat : ℤ := (r : ℤ) + 1 - (2 : ℤ) ^ (n - 2)
    have hohat_odd : Odd ohat := by
      rw [← Int.not_even_iff_odd]; dsimp only [ohat]
      rw [Int.even_sub, Int.even_add, Int.even_natCast]; simp [hr_e, int_even_two_pow_sub_two hn]
    have heq : a ^ r = (a ^ ohat * b) * (a ^ (1 : ℕ) * b) := by
      have hcalc := h.zpow_mul_b_mul_zpow_mul_b ohat 1; rw [zpow_one] at hcalc
      rw [← zpow_natCast a r, show a ^ (r : ℤ) = a ^ (ohat - 1 + (2 : ℤ) ^ (n - 2) * 1) from
        congrArg (a ^ ·) (by dsimp only [ohat]; ring), ← hcalc, pow_one]
    rw [heq, ← conjBall_mul_conjBall S₂ 1 1]
    exact Set.mul_mem_mul (hzpow_odd_ball1 ohat hohat_odd) (hcoset_odd_ball1 1 odd_one)
  refine conjDiamSet_S1_or_S2 hn hcard h o₂ o₁ ho₁ hS₂_gen hC₂ hcoset_ball2 hpow_even_ball2
    (fun _ r hr_o ↦ by
      rw [(by rw [mul_assoc, h.b_mul_self, mul_one] : a ^ r = (a ^ r * b) * b),
        ← conjBall_mul_conjBall S₂ 1 2]
      exact Set.mul_mem_mul (hcoset_odd_ball1 r hr_o) ((by simp : b = a ^ 0 * b) ▸ hcoset_ball2 0))
    ?_
  rintro s₁ (rfl | rfl) s₂ (rfl | rfl) <;>
    simp only [abHom_pow_a_mul_b, abHom_pow_a, (zmod_two_natCast_eq_one_iff o₂).mpr ho₂,
      (zmod_two_natCast_eq_one_iff o₁).mpr ho₁] <;>
    decide

/-- For $n \ge 4$, $|G| = 2^n$, a semidihedral standard generator pair $(a, b)$, odd
$o_2 \in \mathbb{N}$, and even $v_1 \in \mathbb{N}$, the conjugacy diameter of $G$ with respect to
$\{a^{o_2} b, a^{v_1} b\}$ is $2$. -/
theorem conjDiamSet_S3 (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {o₂ v₁ : ℕ} (ho₂ : Odd o₂) (hv₁ : Even v₁) :
    conjDiamSet ({a ^ o₂ * b, a ^ v₁ * b} : Set G) = 2 := by
  let S₃ : Set G := {a ^ o₂ * b, a ^ v₁ * b}
  have hS₃_gen : NormallyGenerates S₃ := h.normallyGenerates_pair_pow_mul_pow_mul hn hcard
    (by rw [Nat.odd_iff.mp ho₂, Nat.even_iff.mp hv₁]; decide)
  have hcoset_ball1 : ∀ r : ℕ, a ^ r * b ∈ conjBall S₃ 1 := fun r ↦ by
    obtain ⟨r', hr'_lt, ha_eq, _⟩ := h.exists_lt_zpow_a_eq_and_parity hn r
    rw [(by rw [← zpow_natCast a r, ha_eq] : a ^ r * b = a ^ r' * b)]
    refine conjSymm_subset_conjBall_one S₃ (mem_conjSymm_iff.mpr ?_)
    rcases Nat.even_or_odd r' with hr'_e | hr'_o
    · obtain ⟨g, hg⟩ := isConj_iff_inv_mul_mul.mp (show a ^ r' * b ∈ {x : G | IsConj (a ^ v₁ * b) x}
        by rw [h.conjClass_even_mul_b hn hcard hv₁]; exact ⟨r', hr'_e, hr'_lt, rfl⟩)
      exact ⟨g, a ^ v₁ * b, Or.inl (by simp [S₃]), hg.symm⟩
    · obtain ⟨g, hg⟩ := isConj_iff_inv_mul_mul.mp (show a ^ r' * b ∈ {x : G | IsConj (a ^ o₂ * b) x}
        by rw [h.conjClass_odd_mul_b hn hcard ho₂]; exact ⟨r', hr'_o, hr'_o.pos, hr'_lt, rfl⟩)
      exact ⟨g, a ^ o₂ * b, Or.inl (by simp [S₃]), hg.symm⟩
  apply le_antisymm
  · rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS₃_gen 2]
    intro g; rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · rw [(by rw [mul_assoc, h.b_mul_self, mul_one] : a ^ r = (a ^ r * b) * b),
        ← conjBall_mul_conjBall S₃ 1 1]
      exact Set.mul_mem_mul (hcoset_ball1 r) ((by simp : b = a ^ 0 * b) ▸ hcoset_ball1 0)
    · exact conjBall_mono_nat (by decide : 1 ≤ 2) (hcoset_ball1 r)
  · have ha_not_ball1 : a ∉ conjBall S₃ 1 := by
      rw [conjBall_one, Set.mem_insert_iff]; rintro (ha1 | hconj)
      · have hord := h.orderOf_a; rw [ha1, orderOf_one] at hord
        have h8 : 8 ≤ 2 ^ (n - 1) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · obtain ⟨s, hs, heq⟩ := exists_mem_abHom_eq_of_mem_conjSymm hn hcard h hconj
        rw [abHom_a hn hcard h] at heq; rcases hs with hs1 | hs2
        · rw [hs1, abHom_pow_a_mul_b hn hcard h o₂] at heq
          exact absurd (congrArg Prod.snd heq) (by dsimp only; decide)
        · rw [hs2, abHom_pow_a_mul_b hn hcard h v₁] at heq
          exact absurd (congrArg Prod.snd heq) (by dsimp only; decide)
    refine le_conjDiamSet_of_exists ⟨a, ?_⟩
    change ((2 : ℕ) : ENat) ≤ (conjLength S₃ a : ENat)
    rw [Nat.cast_le]; by_contra hlt
    exact ha_not_ball1 ((conjLength_le_iff hS₃_gen a 1).mp (by omega))

/-- Conjugacy diameter of any group $G$ of order $2^n$ ($n \ge 4$) admitting a semidihedral
standard generator pair: $\Delta(G) = 2$ if $n = 4$ and $\Delta(G) = 3$ if $n \ge 5$. -/
theorem conjugacyDiameter_eq (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) : conjugacyDiameter G = if n = 4 then 2 else 3 := by
  apply le_antisymm
  · rw [conjugacyDiameter_def]; refine iSup₂_le fun S hS ↦ ?_
    obtain ⟨x, hxS, y, hyS, l, _, rfl, hcase⟩ :=
      h.exists_pair_of_normallyGenerates hn hcard (mem_normalGenSets_iff.mp hS).2
    rcases hcase with ⟨m, _, _, hm_odd, rfl⟩ | ⟨m, _, hlm, rfl⟩
    · have hsub : ({a ^ l * b, a ^ m} : Set G) ⊆ S := by rintro z (rfl | rfl) <;> assumption
      refine (conjDiamSet_anti hsub
        (h.normallyGenerates_pair_pow_mul_pow_odd hn hcard l hm_odd)).trans_eq ?_
      rcases Nat.even_or_odd l with hl_e | hl_o
      · exact h.conjDiamSet_S1 hn hcard hl_e hm_odd
      · exact h.conjDiamSet_S2 hn hcard hl_o hm_odd
    · have hsub : ({a ^ l * b, a ^ m * b} : Set G) ⊆ S := by rintro z (rfl | rfl) <;> assumption
      have hgen := h.normallyGenerates_pair_pow_mul_pow_mul hn hcard hlm
      have hle2 : conjDiamSet ({a ^ l * b, a ^ m * b} : Set G) ≤ 2 := by
        rcases Nat.even_or_odd l with hl_e | hl_o
        · have hl_mod := Nat.even_iff.mp hl_e
          rw [Set.pair_comm (a ^ l * b) (a ^ m * b),
            h.conjDiamSet_S3 hn hcard (Nat.odd_iff.mpr (by omega)) hl_e]
        · have hl_mod := Nat.odd_iff.mp hl_o
          rw [h.conjDiamSet_S3 hn hcard hl_o (Nat.even_iff.mpr (by omega))]
      exact (conjDiamSet_anti hsub hgen).trans (hle2.trans (by split_ifs <;> decide))
  · let S : Set G := {a ^ 0 * b, a ^ 1}
    have hS_mem : S ∈ normalGenSets G := (mem_normalGenSets_iff).mpr
      ⟨(Set.finite_singleton _).insert _,
        h.normallyGenerates_pair_pow_mul_pow_odd hn hcard 0 odd_one⟩
    rw [← h.conjDiamSet_S1 hn hcard Even.zero odd_one, conjugacyDiameter_def]
    exact le_iSup₂ (f := fun U (_ : U ∈ normalGenSets G) ↦ conjDiamSet U) S hS_mem

end IntermediateDiameters

end IsSemidihedralStdGenPair

/-! ### 5. Specializations to `SemidihedralGroupOfOrderTwoPow` and Main Theorem -/

namespace Semidihedral

open SemidihedralGroup

section Section2And3

variable {n : ℕ} {a b : SemidihedralGroupOfOrderTwoPow n}

/-- $\langle a \rangle \ne \top$ in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem zpowers_a_ne_top (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers a ≠ ⊤ := h.zpowers_a_ne_top hn

/-- $\langle a \rangle$ is normal in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem normal_zpowers_a (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers a).Normal := h.normal_zpowers_a hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle a b \rangle \ne \top$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpowers_sq_sup_zpowers_mul_ne_top (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) ≠ ⊤ :=
  h.zpowers_sq_sup_zpowers_mul_ne_top hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle a b \rangle$ is normal in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem normal_zpowers_sq_sup_zpowers_mul (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)).Normal :=
  h.normal_zpowers_sq_sup_zpowers_mul hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle b \rangle \ne \top$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpowers_sq_sup_zpowers_b_ne_top (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b ≠ ⊤ :=
  h.zpowers_sq_sup_zpowers_b_ne_top hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle b \rangle$ is normal in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem normal_zpowers_sq_sup_zpowers_b (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b).Normal :=
  h.normal_zpowers_sq_sup_zpowers_b hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle a b \rangle = \langle a^2 \rangle \sqcup \langle a b \rangle$. -/
theorem coe_zpowers_sq_mul_zpowers_mul (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set (SemidihedralGroupOfOrderTwoPow n)) *
        (Subgroup.zpowers (a * b) : Set (SemidihedralGroupOfOrderTwoPow n)) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)) :=
  h.coe_zpowers_sq_mul_zpowers_mul hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $\langle a^2 \rangle \langle b \rangle = \langle a^2 \rangle \sqcup \langle b \rangle$. -/
theorem coe_zpowers_sq_mul_zpowers_b (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set (SemidihedralGroupOfOrderTwoPow n)) *
        (Subgroup.zpowers b : Set (SemidihedralGroupOfOrderTwoPow n)) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b) :=
  h.coe_zpowers_sq_mul_zpowers_b hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- $(a^{-1 + 2^{n - 2}})^m = a^{-m}$ for even $m$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpow_neg_one_add_pow_two_of_even (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {m : ℤ} (hm : Even m) : (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m = a ^ (-m) :=
  h.zpow_neg_one_add_pow_two_of_even hn hm

/-- $(a^{-1 + 2^{n - 2}})^m = a^{-m} a^{2^{n - 2}}$ for odd $m$. -/
theorem zpow_neg_one_add_pow_two_of_odd (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {m : ℤ} (hm : Odd m) : (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m = a ^ (-m) * a ^ (2 ^ (n - 2)) :=
  h.zpow_neg_one_add_pow_two_of_odd hn hm

/-- $(a^{-1 + 2^{n - 2}})^m$ parity formula in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpow_neg_one_add_pow_two (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m =
      if Even m then a ^ (-m) else a ^ (-m) * a ^ (2 ^ (n - 2)) := h.zpow_neg_one_add_pow_two hn m

/-- Natural-exponent form of `Semidihedral.zpow_neg_one_add_pow_two`. -/
theorem pow_two_pow_sub_one_zpow (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    (a ^ (2 ^ (n - 2) - 1)) ^ m = if Even m then a ^ (-m) else a ^ (-m) * a ^ (2 ^ (n - 2)) :=
  h.pow_two_pow_sub_one_zpow hn m

/-- Conjugacy class of $a^2 b$ in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem conjClass_sq_mul_b (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    {x : SemidihedralGroupOfOrderTwoPow n | IsConj (a ^ 2 * b) x} =
      {x : SemidihedralGroupOfOrderTwoPow n | ∃ r : ℕ, Even r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} :=
  h.conjClass_sq_mul_b hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- Conjugacy class of $a b$ in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem conjClass_a_mul_b (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    {x : SemidihedralGroupOfOrderTwoPow n | IsConj (a * b) x} =
      {x : SemidihedralGroupOfOrderTwoPow n |
        ∃ r : ℕ, Odd r ∧ 0 < r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} :=
  h.conjClass_a_mul_b hn (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- Conjugacy class of $a^m$ in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem conjClass_pow_a (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℕ) :
    {x : SemidihedralGroupOfOrderTwoPow n | IsConj (a ^ m) x} =
      {a ^ m, (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m} :=
  h.conjClass_pow_a hn (natCard_semidihedralGroupOfOrderTwoPow hn) m

/-- Conjugacy class of $a^m$ (natural exponent $2^{n - 2} - 1$). -/
theorem conjClass_pow_a' (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℕ) :
    {x : SemidihedralGroupOfOrderTwoPow n | IsConj (a ^ m) x} =
      {a ^ m, (a ^ (2 ^ (n - 2) - 1)) ^ m} :=
  h.conjClass_pow_a' hn (natCard_semidihedralGroupOfOrderTwoPow hn) m

/-- Inversion closure for even-exponent coset elements $a^m b$. -/
theorem inv_pow_mul_b_of_even (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) {m : ℕ}
    (hm_lt : m < 2 ^ (n - 1)) (hm_even : Even m) :
    ∃ m' : ℕ, Even m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b :=
  h.inv_pow_mul_b_of_even hn hm_lt hm_even

/-- Inversion closure for odd-exponent coset elements $a^m b$. -/
theorem inv_pow_mul_b_of_odd (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ (n - 1)) (hm_odd : Odd m) :
    ∃ m' : ℕ, Odd m' ∧ 0 < m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b :=
  h.inv_pow_mul_b_of_odd hn hm_pos hm_lt hm_odd

/-- Normal generation pair extraction in `SemidihedralGroupOfOrderTwoPow n` ($n \ge 4$). -/
theorem exists_pair_of_normallyGenerates (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {S : Set (SemidihedralGroupOfOrderTwoPow n)} (hS : Group.NormallyGenerates S) :
    ∃ x ∈ S, ∃ y ∈ S, (∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) :=
  h.exists_pair_of_normallyGenerates hn (natCard_semidihedralGroupOfOrderTwoPow hn) hS

/-- Witness pair $\{x, y\}$ lies in $\Gamma(SD_n)$. -/
theorem mem_normalGenSets_of_witness (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {x y : SemidihedralGroupOfOrderTwoPow n}
    (hxy : ∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) :
    ({x, y} : Set (SemidihedralGroupOfOrderTwoPow n)) ∈
      Group.normalGenSets (SemidihedralGroupOfOrderTwoPow n) :=
  h.mem_normalGenSets_of_witness hn (natCard_semidihedralGroupOfOrderTwoPow hn) hxy

/-- Witness pair $\{x, y\}$ lies in $\Gamma_2(SD_n)$. -/
theorem mem_normalGenSetsBounded_of_witness (hn : 4 ≤ n)
    (h : IsSemidihedralStdGenPair n a b) {x y : SemidihedralGroupOfOrderTwoPow n}
    (hxy : ∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) :
    ({x, y} : Set (SemidihedralGroupOfOrderTwoPow n)) ∈
      Group.normalGenSetsBounded (SemidihedralGroupOfOrderTwoPow n) 2 :=
  h.mem_normalGenSetsBounded_of_witness hn (natCard_semidihedralGroupOfOrderTwoPow hn) hxy

/-- Product $a^{m_1} b \cdot a^{m_2} b$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpow_mul_b_mul_zpow_mul_b (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) :=
  h.zpow_mul_b_mul_zpow_mul_b m₁ m₂

/-- Product $a^{m_1} b \cdot a^{m_2}$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpow_mul_b_mul_zpow (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) * b :=
  h.zpow_mul_b_mul_zpow m₁ m₂

/-- Product $a^{m_1} \cdot a^{m_2} b$ in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem zpow_mul_zpow_mul_b (a b : SemidihedralGroupOfOrderTwoPow n) (m₁ m₂ : ℤ) :
    a ^ m₁ * (a ^ m₂ * b) = a ^ (m₁ + m₂) * b := by rw [← mul_assoc, ← zpow_add]

/-- Combined multiplication laws in `SemidihedralGroupOfOrderTwoPow n`. -/
theorem usefulCalculations (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) ∧
      a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) * b ∧
      a ^ m₁ * (a ^ m₂ * b) = a ^ (m₁ + m₂) * b := h.usefulCalculations m₁ m₂

/-- For $n \ge 4$, $\Delta_2(SD_n) = \Delta(SD_n)$. -/
theorem boundedConjDiameter_two_eq_conjugacyDiameter {n : ℕ} (hn : 4 ≤ n) :
    Group.boundedConjDiameter (SemidihedralGroupOfOrderTwoPow n) 2 =
      Group.conjugacyDiameter (SemidihedralGroupOfOrderTwoPow n) :=
  (isSemidihedralStdGenPair_canonical hn).boundedConjDiameter_two_eq_conjugacyDiameter hn
    (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- Diameter $\|SD_n\|_{S_1}$ for $S_1 = \{a^{v_1} b, a^{o_1}\}$ ($v_1$ even, $o_1$ odd). -/
theorem conjDiamSet_S1 (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {v₁ o₁ : ℕ} (hv₁ : Even v₁) (ho₁ : Odd o₁) :
    Group.conjDiamSet ({a ^ v₁ * b, a ^ o₁} : Set (SemidihedralGroupOfOrderTwoPow n)) =
      if n = 4 then 2 else 3 :=
  h.conjDiamSet_S1 hn (natCard_semidihedralGroupOfOrderTwoPow hn) hv₁ ho₁

/-- Diameter $\|SD_n\|_{S_2}$ for $S_2 = \{a^{o_2} b, a^{o_1}\}$ ($o_1, o_2$ odd). -/
theorem conjDiamSet_S2 (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {o₂ o₁ : ℕ} (ho₂ : Odd o₂) (ho₁ : Odd o₁) :
    Group.conjDiamSet ({a ^ o₂ * b, a ^ o₁} : Set (SemidihedralGroupOfOrderTwoPow n)) =
      if n = 4 then 2 else 3 :=
  h.conjDiamSet_S2 hn (natCard_semidihedralGroupOfOrderTwoPow hn) ho₂ ho₁

/-- Diameter $\|SD_n\|_{S_3}$ for $S_3 = \{a^{o_2} b, a^{v_1} b\}$ ($o_2$ odd, $v_1$ even). -/
theorem conjDiamSet_S3 (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {o₂ v₁ : ℕ} (ho₂ : Odd o₂) (hv₁ : Even v₁) :
    Group.conjDiamSet ({a ^ o₂ * b, a ^ v₁ * b} : Set (SemidihedralGroupOfOrderTwoPow n)) = 2 :=
  h.conjDiamSet_S3 hn (natCard_semidihedralGroupOfOrderTwoPow hn) ho₂ hv₁

end Section2And3

section MainResult

/-- **Conjugacy diameter of semidihedral $2$-groups**: for every $n \ge 4$,
$\Delta(SD_n) = 2$ if $n = 4$ and $\Delta(SD_n) = 3$ if $n \ge 5$. -/
theorem conjugacyDiameter_ofOrderTwoPow {n : ℕ} (hn : 4 ≤ n) :
    Group.conjugacyDiameter (SemidihedralGroupOfOrderTwoPow n) = if n = 4 then 2 else 3 :=
  (isSemidihedralStdGenPair_canonical hn).conjugacyDiameter_eq hn
    (natCard_semidihedralGroupOfOrderTwoPow hn)

/-- The conjugacy diameter of `SemidihedralGroupOfOrderTwoPow 4` ($SD_4$, of order $16$) is $2$. -/
theorem conjugacyDiameter_ofOrderTwoPow_four :
    Group.conjugacyDiameter (SemidihedralGroupOfOrderTwoPow 4) = 2 := by
  rw [conjugacyDiameter_ofOrderTwoPow (by decide)]; decide

/-- The conjugacy diameter of `SemidihedralGroup 0` ($SD_4$, of order $16$) is $2$. -/
theorem conjugacyDiameter_zero : Group.conjugacyDiameter (SemidihedralGroup 0) = 2 :=
  conjugacyDiameter_ofOrderTwoPow_four

/-- For every $n \ge 5$, the conjugacy diameter of `SemidihedralGroupOfOrderTwoPow n` is $3$. -/
theorem conjugacyDiameter_ofOrderTwoPow_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    Group.conjugacyDiameter (SemidihedralGroupOfOrderTwoPow n) = 3 := by
  rw [conjugacyDiameter_ofOrderTwoPow (by omega), ite_eq_right (by omega)]

/-- For every $k \in \mathbb{N}$, the conjugacy diameter of `SemidihedralGroup (k + 1)` is $3$. -/
theorem conjugacyDiameter_succ (k : ℕ) : Group.conjugacyDiameter (SemidihedralGroup (k + 1)) = 3 :=
  conjugacyDiameter_ofOrderTwoPow_of_five_le (n := k + 5) (by omega)

/-- Unified conjugacy diameter formula for `SemidihedralGroup k`. -/
theorem conjugacyDiameter_eq (k : ℕ) :
    Group.conjugacyDiameter (SemidihedralGroup k) = if k = 0 then 2 else 3 := by
  cases k with | zero => simp [conjugacyDiameter_zero] | succ k => simp [conjugacyDiameter_succ]

/-- Isomorphism-invariant form of the semidihedral conjugacy diameter theorem. -/
theorem conjugacyDiameter_of_mulEquiv {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n)
    (e : G ≃* SemidihedralGroupOfOrderTwoPow n) :
    Group.conjugacyDiameter G = if n = 4 then 2 else 3 := by
  rw [Group.conjugacyDiameter_congr e]; exact conjugacyDiameter_ofOrderTwoPow hn

end MainResult

end Semidihedral

end Papers.arxiv_2401_09645

end
