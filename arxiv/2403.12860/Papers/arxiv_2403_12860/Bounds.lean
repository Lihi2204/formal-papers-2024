module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2403_12860.Orthogoval

import Mathlib.Data.Finset.Powerset

/-!
# Upper Bounds on Mutually Orthogoval Affine and Projective Spaces

Section 4 cardinality bounds for families of mutually orthogoval affine and projective spaces from
Mark Saaltink, *Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`),
formalized under standard Lean axioms.

## Main declarations

- Collinear-triple disjointness and exact line/triple counts:
  `AffineSpaceOn.IsCollinear`, `AffineSpaceOn.collinearTriples`,
  `AffineSpaceOn.eq_of_mem_isMutuallyOrthogoval_of_isCollinear`,
  `AffineSpaceOn.pairwiseDisjoint_collinearTriples`, `AffineSpaceOn.ncard_lines`,
  `AffineSpaceOn.ncard_collinearTriples`, and their `ProjectiveSpaceOn` counterparts.
- Affine and projective triple-counting bounds and binomial-ratio identities:
  `affine_triple_ratio_eq`, `AffineSpaceOn.card_mul_sub_two_le_of_isMutuallyOrthogoval`,
  `AffineSpaceOn.card_le_div_of_isMutuallyOrthogoval`,
  `AffineSpaceOn.cast_card_le_of_isMutuallyOrthogoval`, `projective_triple_ratio_eq`,
  `ProjectiveSpaceOn.card_mul_sub_one_le_of_isMutuallyOrthogoval`,
  `ProjectiveSpaceOn.card_mul_sq_le_of_isMutuallyOrthogoval`,
  `ProjectiveSpaceOn.card_le_div_of_isMutuallyOrthogoval`,
  `ProjectiveSpaceOn.cast_card_le_of_isMutuallyOrthogoval`.
- Constant-weight Johnson $3$-packing bound and applications:
  `johnsonTripleBound`, `johnsonTripleBound_eq_rat_floor`, `johnsonTripleBound_eq_rat_floor_sub`,
  `card_le_johnsonTripleBound`, `ncard_le_johnsonTripleBound`,
  `AffineSpaceOn.card_mul_le_johnsonTripleBound`, `AffineSpaceOn.card_le_div_johnsonTripleBound`,
  `AffineSpaceOn.cast_card_le_johnsonTripleBound`, `affine_johnson_bound_le_triple_bound`,
  `ProjectiveSpaceOn.card_mul_le_johnsonTripleBound`,
  `ProjectiveSpaceOn.card_le_div_johnsonTripleBound`,
  `ProjectiveSpaceOn.cast_card_le_johnsonTripleBound`, `projective_johnson_bound_le_triple_bound`.

## Source correspondence

- `higher-dimensions.tex`, Section 4 (`\label{sec:bounds}`,
  lines 418–443).

-/

public section

namespace Papers.arxiv_2403_12860

/-! ### Private Combinatorial and Arithmetic Helpers -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | k
    · rfl
    · change 2 * (k + 1).choose 2 = (k + 1) * k at ih
      change 2 * (k + 2).choose 2 = (k + 2) * (k + 1)
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private lemma three_mul_choose_three (n : ℕ) : 3 * n.choose 3 = n.choose 2 * (n - 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | _ | k
    · rfl
    · rfl
    · have h2a : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := two_mul_choose_two (k + 2)
      have h2b : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := two_mul_choose_two (k + 3)
      change 3 * (k + 2).choose 3 = (k + 2).choose 2 * k at ih
      change 3 * (k + 3).choose 3 = (k + 3).choose 2 * (k + 1)
      rw [Nat.choose_succ_succ, mul_add, ih]
      refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
      calc 2 * (3 * (k + 2).choose 2 + (k + 2).choose 2 * k)
          = ((k + 2) * (k + 1)) * (k + 3) := by rw [← h2a]; ring
        _ = ((k + 3) * (k + 2)) * (k + 1) := by ring
        _ = 2 * ((k + 3).choose 2 * (k + 1)) := by rw [← h2b]; ring

private lemma mul_geom_sum_pred (q m : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range m, q ^ i) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hstep : (q - 1) * q ^ m + q ^ m = q ^ (m + 1) := by
      rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hq]
    omega

private lemma two_mul_le_pow_succ_of_one_le {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    2 * q ≤ q ^ (d + 1) :=
  (by rw [sq]; exact Nat.mul_le_mul_right q hq : 2 * q ≤ q ^ 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

private lemma three_le_geom_sum {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    3 ≤ ∑ i ∈ Finset.range (d + 1), q ^ i := by
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (d + 1) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) h01
  rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one] at hle; omega

private lemma ncard_subsets_eq_choose {X : Type*} [Finite X] (s : Set X) (m : ℕ) :
    { t : Set X | t ⊆ s ∧ t.ncard = m }.ncard = s.ncard.choose m := by
  classical
  have := Fintype.ofFinite X
  let F : Finset X := s.toFinset
  have hset : { t : Set X | t ⊆ s ∧ t.ncard = m } =
      ((↑·) : Finset X → Set X) '' (F.powersetCard m : Set (Finset X)) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, F]
    exact ⟨fun ⟨hts, htm⟩ ↦ ⟨t.toFinset, ⟨Set.toFinset_mono hts,
        by rwa [← Set.ncard_eq_toFinset_card' t]⟩, Set.coe_toFinset t⟩,
      by rintro ⟨u, ⟨huF, hum⟩, rfl⟩
         exact ⟨fun x hx ↦ Set.mem_toFinset.mp (huF hx), by rw [Set.ncard_coe_finset, hum]⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card' s]

private lemma ncard_univ_subsets_eq_choose (X : Type*) [Finite X] (m : ℕ) :
    { t : Set X | t.ncard = m }.ncard = (Nat.card X).choose m := by
  simpa [Set.ncard_univ] using ncard_subsets_eq_choose (Set.univ : Set X) m

private lemma ncard_biUnion_const {α β : Type*} [Finite β] {I : Set α} (hI : I.Finite)
    (f : α → Set β) (c : ℕ) (hdisj : I.PairwiseDisjoint f) (hcard : ∀ i ∈ I, (f i).ncard = c) :
    (⋃ i ∈ I, f i).ncard = I.ncard * c := by
  classical
  have := Fintype.ofFinite β
  let IF : Finset α := hI.toFinset
  let g : α → Finset β := fun i ↦ (f i).toFinset
  have hu : (⋃ i ∈ I, f i) = ((IF.biUnion g : Finset β) : Set β) := by ext x; simp [IF, g]
  have hp : (IF : Set α).PairwiseDisjoint g := fun i hi j hj hij ↦ by
    change Disjoint (g i) (g j); rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact hdisj (hI.mem_toFinset.mp hi) (hI.mem_toFinset.mp hj) hij
  have hsum : ∀ i ∈ IF, (g i).card = c := fun i hi ↦
    (Set.ncard_eq_toFinset_card' (f i)).symm.trans (hcard i (hI.mem_toFinset.mp hi))
  rw [hu, Set.ncard_coe_finset, Finset.card_biUnion hp, Finset.sum_congr rfl hsum,
    Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card I hI]

private lemma line_family_counts {X : Type*} [Finite X] {L : Set (Set X)} {k : ℕ}
    (hcard : ∀ l ∈ L, l.ncard = k)
    (huniq : ∀ {x y : X}, x ≠ y → ∃! l : Set X, l ∈ L ∧ x ∈ l ∧ y ∈ l) :
    L.ncard * k.choose 2 = (Nat.card X).choose 2 ∧
      { T : Set X | T.ncard = 3 ∧ ∃ l ∈ L, T ⊆ l }.ncard = L.ncard * k.choose 3 := by
  constructor
  · let pairs : Set X → Set (Set X) := fun l ↦ { P : Set X | P ⊆ l ∧ P.ncard = 2 }
    have hdisj : L.PairwiseDisjoint pairs := fun l₁ hl₁ l₂ hl₂ hne ↦
      Set.disjoint_left.mpr fun P ⟨hP₁, hPcard⟩ ⟨hP₂, _⟩ ↦ by
        obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hPcard
        obtain ⟨l, _, hu⟩ := huniq hxy
        exact hne ((hu l₁ ⟨hl₁, hP₁ (by simp), hP₁ (by simp)⟩).trans
          (hu l₂ ⟨hl₂, hP₂ (by simp), hP₂ (by simp)⟩).symm)
    have hunion : (⋃ l ∈ L, pairs l) = { P : Set X | P.ncard = 2 } := by
      ext P; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pairs]
      refine ⟨fun ⟨_, _, _, hP⟩ ↦ hP, fun hP ↦ ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hP
      obtain ⟨l, ⟨hl, hxl, hyl⟩, _⟩ := huniq hxy
      exact ⟨l, hl, Set.insert_subset hxl (Set.singleton_subset_iff.mpr hyl), hP⟩
    have htot := ncard_biUnion_const L.toFinite pairs (k.choose 2) hdisj
      (fun l hl ↦ by rw [ncard_subsets_eq_choose, hcard l hl])
    rw [hunion, ncard_univ_subsets_eq_choose] at htot; exact htot.symm
  · let triples : Set X → Set (Set X) := fun l ↦ { T : Set X | T ⊆ l ∧ T.ncard = 3 }
    have hdisj : L.PairwiseDisjoint triples := fun l₁ hl₁ l₂ hl₂ hne ↦
      Set.disjoint_left.mpr fun T ⟨hT₁, hTcard⟩ ⟨hT₂, _⟩ ↦ by
        obtain ⟨x, y, _, hxy, _, _, rfl⟩ := Set.ncard_eq_three.mp hTcard
        obtain ⟨l, _, hu⟩ := huniq hxy
        exact hne ((hu l₁ ⟨hl₁, hT₁ (by simp), hT₁ (by simp)⟩).trans
          (hu l₂ ⟨hl₂, hT₂ (by simp), hT₂ (by simp)⟩).symm)
    have hunion : (⋃ l ∈ L, triples l) = { T : Set X | T.ncard = 3 ∧ ∃ l ∈ L, T ⊆ l } := by
      ext T; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, triples]
      exact ⟨fun ⟨l, hl, hTl, hT3⟩ ↦ ⟨hT3, l, hl, hTl⟩, fun ⟨hT3, l, hl, hTl⟩ ↦ ⟨l, hl, hTl, hT3⟩⟩
    have htot := ncard_biUnion_const L.toFinite triples (k.choose 3) hdisj
      (fun l hl ↦ by rw [ncard_subsets_eq_choose, hcard l hl])
    rwa [hunion] at htot

private lemma mul_sub_two_le_of_triple_bound {m L k p : ℕ} (hp : 2 ≤ p)
    (hlines : L * k.choose 2 = p.choose 2) (htriples : m * (L * k.choose 3) ≤ p.choose 3) :
    m * (k - 2) ≤ p - 2 := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hp)
  calc p.choose 2 * (m * (k - 2))
      = m * (L * (k.choose 2 * (k - 2))) := by rw [← hlines]; ring
    _ = 3 * (m * (L * k.choose 3)) := by rw [← three_mul_choose_three]; ring
    _ ≤ 3 * p.choose 3 := Nat.mul_le_mul_left 3 htriples
    _ = p.choose 2 * (p - 2) := three_mul_choose_three p

private lemma choose_three_div_mul_choose_three_eq {p l k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k)
    (hlines : l * k.choose 2 = p.choose 2) :
    ((p.choose 3 : ℕ) : ℚ) / ((l * k.choose 3 : ℕ) : ℚ) =
      ((p.choose 3 * k.choose 2 : ℕ) : ℚ) / ((p.choose 2 * k.choose 3 : ℕ) : ℚ) := by
  have hp2 : (p.choose 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne'
  have hk3 : (k.choose 3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hlinesQ : (l : ℚ) * (k.choose 2 : ℚ) = (p.choose 2 : ℚ) := by exact_mod_cast hlines
  have hl_ne : (l : ℚ) ≠ 0 := fun h0 ↦ hp2 (by rw [← hlinesQ, h0, zero_mul])
  push_cast; rw [div_eq_div_iff (mul_ne_zero hl_ne hk3) (mul_ne_zero hp2 hk3), ← hlinesQ]; ring

private lemma choose_three_ratio_eq {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    (((p.choose 3 * k.choose 2 : ℕ) : ℚ)) / (((p.choose 2 * k.choose 3 : ℕ) : ℚ)) =
      ((p : ℚ) - 2) / ((k : ℚ) - 2) := by
  have hp2 : (p.choose 2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne'
  have hk3 : (k.choose 3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hk_sub : (k : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hp_id : (3 : ℚ) * (p.choose 3 : ℚ) = (p.choose 2 : ℚ) * ((p : ℚ) - 2) := by
    simpa [Nat.cast_mul, Nat.cast_sub hp] using
      congrArg (Nat.cast (R := ℚ)) (three_mul_choose_three p)
  have hk_id : (3 : ℚ) * (k.choose 3 : ℚ) = (k.choose 2 : ℚ) * ((k : ℚ) - 2) := by
    have hk2 : 2 ≤ k := by omega
    simpa [Nat.cast_mul, Nat.cast_sub hk2] using
      congrArg (Nat.cast (R := ℚ)) (three_mul_choose_three k)
  push_cast; rw [div_eq_div_iff (mul_ne_zero hp2 hk3) hk_sub]
  calc (p.choose 3 : ℚ) * (k.choose 2 : ℚ) * ((k : ℚ) - 2)
      = ((3 : ℚ) * (p.choose 3 : ℚ)) * (k.choose 3 : ℚ) := by rw [mul_assoc, ← hk_id]; ring
    _ = ((p : ℚ) - 2) * ((p.choose 2 : ℚ) * (k.choose 3 : ℚ)) := by rw [hp_id]; ring

/-! ### 1. Constant-Weight Johnson $3$-Packing Bound -/

/-- The constant-weight Johnson $3$-packing upper bound
$\lfloor \frac{n}{b} \lfloor \frac{n - 1}{b - 1} \lfloor \frac{n - 2}{b - 2} \rfloor \rfloor
\rfloor$. -/
def johnsonTripleBound (n b : ℕ) : ℕ :=
  (n * (((n - 1) * ((n - 2) / (b - 2))) / (b - 1))) / b

lemma johnsonTripleBound_def (n b : ℕ) :
    johnsonTripleBound n b = (n * (((n - 1) * ((n - 2) / (b - 2))) / (b - 1))) / b := by rfl

private lemma rat_floor_div_mul_natCast (a c m : ℕ) :
    ⌊((a : ℚ) / (c : ℚ)) * (m : ℚ)⌋ = (((a * m) / c : ℕ) : ℤ) := by
  have hmul : ((a : ℚ) / (c : ℚ)) * (m : ℚ) = ((a * m : ℕ) : ℚ) / (c : ℚ) := by push_cast; ring
  rw [hmul, Rat.floor_natCast_div_natCast]; norm_cast

/-- Equivalence between `johnsonTripleBound n b` and the nested rational floor formula. -/
theorem johnsonTripleBound_eq_rat_floor (n b : ℕ) :
    (johnsonTripleBound n b : ℤ) =
      ⌊((n : ℚ) / (b : ℚ)) *
        (⌊(((n - 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) *
          (⌊((n - 2 : ℕ) : ℚ) / ((b - 2 : ℕ) : ℚ)⌋ : ℚ)⌋ : ℚ)⌋ := by
  have h0 : ⌊((n - 2 : ℕ) : ℚ) / ((b - 2 : ℕ) : ℚ)⌋ = (((n - 2) / (b - 2) : ℕ) : ℤ) := by
    simpa using rat_floor_div_mul_natCast (n - 2) (b - 2) 1
  rw [h0, Int.cast_natCast, rat_floor_div_mul_natCast, Int.cast_natCast,
    rat_floor_div_mul_natCast, ← johnsonTripleBound_def]

/-- Rational-subtraction form of `johnsonTripleBound_eq_rat_floor` (`2 ≤ n`, `3 ≤ b`). -/
theorem johnsonTripleBound_eq_rat_floor_sub {n b : ℕ} (hn : 2 ≤ n) (hb : 3 ≤ b) :
    (johnsonTripleBound n b : ℤ) =
      ⌊((n : ℚ) / (b : ℚ)) *
        (⌊(((n : ℚ) - 1) / ((b : ℚ) - 1)) *
          (⌊((n : ℚ) - 2) / ((b : ℚ) - 2)⌋ : ℚ)⌋ : ℚ)⌋ := by
  have hn1 : 1 ≤ n := by omega
  have hb1 : 1 ≤ b := by omega
  have hb2 : 2 ≤ b := by omega
  rw [johnsonTripleBound_eq_rat_floor]
  simp [Nat.cast_sub hn1, Nat.cast_sub hn, Nat.cast_sub hb1, Nat.cast_sub hb2]

/-- General constant-weight Johnson $3$-packing bound (`Finset` form, `3 ≤ b`). -/
theorem card_le_johnsonTripleBound {α : Type*} [Fintype α] [DecidableEq α]
    {ℬ : Finset (Finset α)} {b : ℕ} (hb : 3 ≤ b) (hcard : ∀ B ∈ ℬ, B.card = b)
    (hinter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 2) :
    ℬ.card ≤ johnsonTripleBound (Fintype.card α) b := by
  set n := Fintype.card α
  have hpair : ∀ x y : α, x ≠ y →
      (ℬ.filter (fun B ↦ x ∈ B ∧ y ∈ B)).card ≤ (n - 2) / (b - 2) := fun x y hxy ↦ by
    let ℬ₂ := ℬ.filter (fun B ↦ x ∈ B ∧ y ∈ B)
    let rem : Finset α → Finset α := fun B ↦ (B.erase x).erase y
    have hdisj : (ℬ₂ : Set (Finset α)).PairwiseDisjoint rem := fun B₁ hB₁ B₂ hB₂ hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, ℬ₂] at hB₁ hB₂
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      simp only [rem, Finset.mem_erase] at hz₁ hz₂
      have hsub : ({x, y, z} : Finset α) ⊆ B₁ ∩ B₂ := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;>
          simp [hB₁.2.1, hB₂.2.1, hB₁.2.2, hB₂.2.2, hz₁.2.2, hz₂.2.2]
      have h3 : ({x, y, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hz₁.2.1.symm]),
          Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hz₁.1.symm),
          Finset.card_singleton]
      have hle := (h3 ▸ Finset.card_le_card hsub).trans (hinter B₁ hB₁.1 B₂ hB₂.1 hne); omega
    have hrem : ∀ B ∈ ℬ₂, (rem B).card = b - 2 := fun B hB ↦ by
      simp only [Finset.mem_filter, ℬ₂] at hB
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hB.2.2⟩),
        Finset.card_erase_of_mem hB.2.1, hcard B hB.1]; omega
    have hsub : ℬ₂.biUnion rem ⊆ (Finset.univ.erase x).erase y := fun z hz ↦ by
      rcases Finset.mem_biUnion.mp hz with ⟨B, _, hzB⟩
      simp only [rem, Finset.mem_erase] at hzB ⊢; exact ⟨hzB.1, hzB.2.1, Finset.mem_univ z⟩
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc ℬ₂.card * (b - 2)
        = (ℬ₂.biUnion rem).card := by
          rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hrem, Finset.sum_const, smul_eq_mul]
      _ ≤ ((Finset.univ.erase x).erase y).card := Finset.card_le_card hsub
      _ = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  have hpt : ∀ x : α,
      (ℬ.filter (fun B ↦ x ∈ B)).card ≤ ((n - 1) * ((n - 2) / (b - 2))) / (b - 1) := fun x ↦ by
    let ℬ₁ := ℬ.filter (fun B ↦ x ∈ B)
    have hlhs : ∑ B ∈ ℬ₁, (B.erase x).card = ℬ₁.card * (b - 1) := by
      have hc : ∀ B ∈ ℬ₁, (B.erase x).card = b - 1 := fun B hB ↦ by
        simp only [Finset.mem_filter, ℬ₁] at hB; rw [Finset.card_erase_of_mem hB.2, hcard B hB.1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hdbl : ∑ B ∈ ℬ₁, (B.erase x).card =
        ∑ y ∈ Finset.univ.erase x, (ℬ.filter (fun B ↦ x ∈ B ∧ y ∈ B)).card := by
      have h1 : ∀ B ∈ ℬ₁, (B.erase x).card =
          ∑ y ∈ Finset.univ.erase x, (if y ∈ B then (1 : ℕ) else 0) := fun B _ ↦ by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
    refine (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [← hlhs, hdbl]
      calc ∑ y ∈ Finset.univ.erase x, (ℬ.filter (fun B ↦ x ∈ B ∧ y ∈ B)).card
          ≤ ∑ _y ∈ Finset.univ.erase x, ((n - 2) / (b - 2)) :=
            Finset.sum_le_sum fun y hy ↦ hpair x y (Finset.ne_of_mem_erase hy).symm
        _ = (n - 1) * ((n - 2) / (b - 2)) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
              Finset.card_univ])
  have htot_lhs : ∑ B ∈ ℬ, B.card = ℬ.card * b := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
  have htot_dbl : ∑ B ∈ ℬ, B.card = ∑ x : α, (ℬ.filter (fun B ↦ x ∈ B)).card := by
    have h1 : ∀ B ∈ ℬ, B.card = ∑ x : α, (if x ∈ B then (1 : ℕ) else 0) := fun B _ ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
  rw [johnsonTripleBound_def]; refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  rw [← htot_lhs, htot_dbl]
  calc ∑ x : α, (ℬ.filter (fun B ↦ x ∈ B)).card
      ≤ ∑ _x : α, (((n - 1) * ((n - 2) / (b - 2))) / (b - 1)) := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = n * (((n - 1) * ((n - 2) / (b - 2))) / (b - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- General constant-weight Johnson $3$-packing bound (`Set` / `ncard` form, `3 ≤ b`). -/
theorem ncard_le_johnsonTripleBound {α : Type*} [Finite α] {ℬ : Set (Set α)} {b : ℕ}
    (hb : 3 ≤ b) (hcard : ∀ B ∈ ℬ, B.ncard = b)
    (hinter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → (B₁ ∩ B₂).ncard ≤ 2) :
    ℬ.ncard ≤ johnsonTripleBound (Nat.card α) b := by
  classical
  have := Fintype.ofFinite α
  let toFS : Set α → Finset α := fun B ↦ B.toFinset
  let ℬF : Finset (Finset α) := ℬ.toFinite.toFinset.image toFS
  have hinj : Set.InjOn toFS ℬ := fun B₁ _ B₂ _ h ↦ by
    simpa [toFS] using congrArg ((↑·) : Finset α → Set α) h
  have hcard_eq : ℬ.ncard = ℬF.card :=
    (Set.ncard_eq_toFinset_card ℬ ℬ.toFinite).trans
      (Finset.card_image_of_injOn (by simpa [Set.Finite.coe_toFinset] using hinj)).symm
  have hcardF : ∀ F ∈ ℬF, F.card = b := fun F hF ↦ by
    rcases Finset.mem_image.mp hF with ⟨B, hB, rfl⟩
    exact (Set.ncard_eq_toFinset_card' B).symm.trans (hcard B (ℬ.toFinite.mem_toFinset.mp hB))
  have hinterF : ∀ F₁ ∈ ℬF, ∀ F₂ ∈ ℬF, F₁ ≠ F₂ → (F₁ ∩ F₂).card ≤ 2 := fun F₁ hF₁ F₂ hF₂ hne ↦ by
    rcases Finset.mem_image.mp hF₁ with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨B₂, hB₂, rfl⟩
    dsimp only [toFS]; rw [← Set.toFinset_inter, ← Set.ncard_eq_toFinset_card' (B₁ ∩ B₂)]
    exact hinter B₁ (ℬ.toFinite.mem_toFinset.mp hB₁) B₂ (ℬ.toFinite.mem_toFinset.mp hB₂)
      (fun h ↦ hne (congrArg toFS h))
  rw [hcard_eq, Nat.card_eq_fintype_card]; exact card_le_johnsonTripleBound hb hcardF hinterF

private lemma johnson_ratio_le_sub_two_div {n b : ℕ} (hn : 3 ≤ n) (hb : 3 ≤ b) :
    ((b : ℚ) * ((b : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) * (johnsonTripleBound n b : ℚ) ≤
      ((n : ℚ) - 2) / ((b : ℚ) - 2) := by
  have hdiv : ∀ a c : ℕ, 0 < c → ((a / c : ℕ) : ℚ) ≤ (a : ℚ) / (c : ℚ) := fun a c hc ↦ by
    have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    rw [le_div_iff₀ hcQ]; exact_mod_cast Nat.div_mul_le_self a c
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hb1 : 1 ≤ b := by omega
  have hb2 : 2 ≤ b := by omega
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hbQ : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have h1 : (((n - 2) / (b - 2) : ℕ) : ℚ) ≤ ((n : ℚ) - 2) / ((b : ℚ) - 2) := by
    simpa [Nat.cast_sub hn2, Nat.cast_sub hb2] using hdiv (n - 2) (b - 2) (by omega)
  have h2a : ((((n - 1) * ((n - 2) / (b - 2))) / (b - 1) : ℕ) : ℚ) ≤
      (((n : ℚ) - 1) * (((n - 2) / (b - 2) : ℕ) : ℚ)) / ((b : ℚ) - 1) := by
    simpa [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub hb1] using
      hdiv ((n - 1) * ((n - 2) / (b - 2))) (b - 1) (by omega)
  have h2 : ((((n - 1) * ((n - 2) / (b - 2))) / (b - 1) : ℕ) : ℚ) ≤
      (((n : ℚ) - 1) / ((b : ℚ) - 1)) * (((n : ℚ) - 2) / ((b : ℚ) - 2)) :=
    h2a.trans (by rw [mul_div_right_comm]
                  exact mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) (by linarith)))
  let M : ℕ := ((n - 1) * ((n - 2) / (b - 2))) / (b - 1)
  have h3a : (johnsonTripleBound n b : ℚ) ≤ ((n : ℚ) * (M : ℚ)) / (b : ℚ) := by
    rw [johnsonTripleBound_def]; simpa [M, Nat.cast_mul] using hdiv (n * M) b (by omega)
  have hj : (johnsonTripleBound n b : ℚ) ≤
      ((n : ℚ) / (b : ℚ)) * (((n : ℚ) - 1) / ((b : ℚ) - 1)) * (((n : ℚ) - 2) / ((b : ℚ) - 2)) :=
    h3a.trans (by rw [mul_div_right_comm, mul_assoc]
                  exact mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) (by linarith)))
  have hcoef : (0 : ℚ) ≤ ((b : ℚ) * ((b : ℚ) - 1)) / ((n : ℚ) * ((n : ℚ) - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  refine (mul_le_mul_of_nonneg_left hj hcoef).trans_eq ?_
  have : (b : ℚ) ≠ 0 := by linarith
  have : (b : ℚ) - 1 ≠ 0 := by linarith
  have : (n : ℚ) ≠ 0 := by linarith
  have : (n : ℚ) - 1 ≠ 0 := by linarith
  field_simp

private lemma card_mul_le_johnson_of_lines {α X : Type*} [Finite X] {calS : Finset α}
    (linesOf : α → Set (Set X)) {k L : ℕ} (hk : 3 ≤ k)
    (hdisj : (calS : Set α).PairwiseDisjoint linesOf)
    (hlcount : ∀ S ∈ calS, (linesOf S).ncard = L)
    (hlmul : L * (k * (k - 1)) = Nat.card X * (Nat.card X - 1))
    (hcard : ∀ S ∈ calS, ∀ l ∈ linesOf S, l.ncard = k)
    (huniq : ∀ S ∈ calS, ∀ {x y : X}, x ≠ y → ∃! l : Set X, l ∈ linesOf S ∧ x ∈ l ∧ y ∈ l)
    (horth : ∀ S₁ ∈ calS, ∀ S₂ ∈ calS, S₁ ≠ S₂ →
      ∀ l₁ ∈ linesOf S₁, ∀ l₂ ∈ linesOf S₂, (l₁ ∩ l₂).ncard ≤ 2) :
    calS.card * (Nat.card X * (Nat.card X - 1)) ≤
      k * (k - 1) * johnsonTripleBound (Nat.card X) k := by
  let allLines : Set (Set X) := ⋃ S ∈ (calS : Set α), linesOf S
  have hall_card : allLines.ncard = calS.card * L := by
    simpa [allLines, Set.ncard_coe_finset] using ncard_biUnion_const calS.finite_toSet linesOf L
      hdisj (fun S hS ↦ hlcount S (Finset.mem_coe.mp hS))
  have hblock_card : ∀ l ∈ allLines, l.ncard = k := fun l hl ↦ by
    simp only [allLines, Set.mem_iUnion, Finset.mem_coe, exists_prop] at hl
    rcases hl with ⟨S, hS, hlS⟩; exact hcard S hS l hlS
  have hblock_inter : ∀ l₁ ∈ allLines, ∀ l₂ ∈ allLines, l₁ ≠ l₂ → (l₁ ∩ l₂).ncard ≤ 2 :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ by
      simp only [allLines, Set.mem_iUnion, Finset.mem_coe, exists_prop] at hl₁ hl₂
      rcases hl₁ with ⟨S₁, hS₁, hl₁⟩; rcases hl₂ with ⟨S₂, hS₂, hl₂⟩
      by_cases hS : S₁ = S₂
      · subst hS; by_contra hgt
        obtain ⟨u, husub, hucard⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ (l₁ ∩ l₂).ncard)
        obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hucard
        obtain ⟨l, _, hu⟩ := huniq S₁ hS₁ hxy
        have hx : x ∈ l₁ ∩ l₂ := husub (by simp)
        have hy : y ∈ l₁ ∩ l₂ := husub (by simp)
        exact hne ((hu l₁ ⟨hl₁, hx.1, hy.1⟩).trans (hu l₂ ⟨hl₂, hx.2, hy.2⟩).symm)
      · exact horth S₁ hS₁ S₂ hS₂ hS l₁ hl₁ l₂ hl₂
  have hj := ncard_le_johnsonTripleBound hk hblock_card hblock_inter
  rw [hall_card] at hj
  calc calS.card * (Nat.card X * (Nat.card X - 1))
      = k * (k - 1) * (calS.card * L) := by rw [← hlmul]; ring
    _ ≤ k * (k - 1) * johnsonTripleBound (Nat.card X) k := Nat.mul_le_mul_left _ hj

/-! ### 2. Affine Bounds (`AffineSpaceOn`) -/

namespace AffineSpaceOn

section Collinearity

variable {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}

/-- A subset `T : Set X` is *collinear* in `S : AffineSpaceOn K d X` if `T ⊆ l` for some line `l`.
-/
def IsCollinear (S : AffineSpaceOn K d X) (T : Set X) : Prop := ∃ l ∈ S.lines, T ⊆ l

lemma isCollinear_def (S : AffineSpaceOn K d X) (T : Set X) :
    S.IsCollinear T = ∃ l ∈ S.lines, T ⊆ l := by rfl

@[simp, grind =] lemma isCollinear_iff {S : AffineSpaceOn K d X} {T : Set X} :
    S.IsCollinear T ↔ ∃ l ∈ S.lines, T ⊆ l := Iff.rfl

/-- The set of $3$-element subsets of `X` that are collinear in `S : AffineSpaceOn K d X`. -/
def collinearTriples (S : AffineSpaceOn K d X) : Set (Set X) :=
  { T : Set X | T.ncard = 3 ∧ S.IsCollinear T }

lemma collinearTriples_def (S : AffineSpaceOn K d X) :
    S.collinearTriples = { T : Set X | T.ncard = 3 ∧ S.IsCollinear T } := by rfl

@[simp, grind =] lemma mem_collinearTriples_iff {S : AffineSpaceOn K d X} {T : Set X} :
    T ∈ S.collinearTriples ↔ T.ncard = 3 ∧ S.IsCollinear T := Iff.rfl

/-- No subset of size at least $3$ is collinear in two orthogoval affine spaces. -/
theorem not_isCollinear_and_isCollinear_of_isOrthogoval {S₁ S₂ : AffineSpaceOn K d X}
    (horth : S₁.IsOrthogoval S₂) {T : Set X} (hT : 3 ≤ T.ncard) :
    ¬ (S₁.IsCollinear T ∧ S₂.IsCollinear T) := by
  rintro ⟨⟨l₁, hl₁, hTl₁⟩, ⟨l₂, hl₂, hTl₂⟩⟩
  have ⟨hfin, hle⟩ :=
    (isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp horth)) l₁ hl₁ l₂ hl₂
  have := Set.ncard_le_ncard (Set.subset_inter hTl₁ hTl₂) hfin; omega

/-- Key Section 4 observation (affine case): any $3$-element subset `T ⊆ X` is collinear in at most
one member of a mutually orthogoval set `calS`. -/
theorem eq_of_mem_isMutuallyOrthogoval_of_isCollinear {calS : Set (AffineSpaceOn K d X)}
    (hcalS : IsMutuallyOrthogoval calS) {S₁ S₂ : AffineSpaceOn K d X}
    (hS₁ : S₁ ∈ calS) (hS₂ : S₂ ∈ calS) {T : Set X} (hT : T.ncard = 3)
    (h₁ : S₁.IsCollinear T) (h₂ : S₂.IsCollinear T) : S₁ = S₂ := by
  by_contra hne
  exact not_isCollinear_and_isCollinear_of_isOrthogoval (hcalS hS₁ hS₂ hne) (by omega) ⟨h₁, h₂⟩

/-- `S.collinearTriples` are pairwise disjoint across `S ∈ calS` when `IsMutuallyOrthogoval calS`.
-/
theorem pairwiseDisjoint_collinearTriples {calS : Set (AffineSpaceOn K d X)}
    (hcalS : IsMutuallyOrthogoval calS) : calS.PairwiseDisjoint collinearTriples :=
  fun _ hS₁ _ hS₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨hT3, h₁⟩ ⟨_, h₂⟩ ↦
    hne (eq_of_mem_isMutuallyOrthogoval_of_isCollinear hcalS hS₁ hS₂ hT3 h₁ h₂)

/-- Over a ring `K` with `2 < Nat.card K`, two orthogoval affine spaces share no affine line. -/
theorem disjoint_lines_of_isOrthogoval {S₁ S₂ : AffineSpaceOn K d X}
    (hK : 2 < Nat.card K) (horth : S₁.IsOrthogoval S₂) : Disjoint S₁.lines S₂.lines :=
  Set.disjoint_left.mpr fun l hl₁ hl₂ ↦ by
    have ⟨_, hle⟩ :=
      (isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp horth)) l hl₁ l hl₂
    rw [Set.inter_self, ncard_of_mem_lines hl₁] at hle; omega

end Collinearity

section FiniteFieldBounds

variable {K : Type*} [Field K] [Finite K] {d : ℕ} {X : Type*}

/-- Every `S : AffineSpaceOn K d X` over a finite field has finitely many lines. -/
theorem finite_lines (S : AffineSpaceOn K d X) : S.lines.Finite := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e; exact S.lines.toFinite

/-- Line-pair incidence identity `S.lines.ncard * q.choose 2 = (q ^ d).choose 2`. -/
theorem ncard_lines_mul_choose_two (S : AffineSpaceOn K d X) :
    S.lines.ncard * (Nat.card K).choose 2 = (Nat.card K ^ d).choose 2 := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e
  simpa [S.natCard_points] using (line_family_counts (fun _ ↦ S.ncard_of_mem_lines)
    (fun hxy ↦ S.existsUnique_line_of_ne hxy)).1

/-- Ordered-pair line-counting identity `S.lines.ncard * (q * (q - 1)) = q ^ d * (q ^ d - 1)`. -/
theorem ncard_lines_mul (S : AffineSpaceOn K d X) :
    S.lines.ncard * (Nat.card K * (Nat.card K - 1)) = Nat.card K ^ d * (Nat.card K ^ d - 1) := by
  rw [← two_mul_choose_two, ← two_mul_choose_two (Nat.card K ^ d),
    ← S.ncard_lines_mul_choose_two]; ring

/-- Exact number of lines $l = \binom{q^d}{2} / \binom{q}{2}$ in `S : AffineSpaceOn K d X`. -/
theorem ncard_lines (S : AffineSpaceOn K d X) :
    S.lines.ncard = (Nat.card K ^ d).choose 2 / (Nat.card K).choose 2 := by
  rw [← S.ncard_lines_mul_choose_two, Nat.mul_div_cancel _ (Nat.choose_pos Finite.one_lt_card)]

/-- Ordered-pair division formula $l = q^d(q^d - 1)/(q(q - 1))$ for `S.lines.ncard`. -/
theorem ncard_lines_eq_div (S : AffineSpaceOn K d X) :
    S.lines.ncard = (Nat.card K ^ d * (Nat.card K ^ d - 1)) / (Nat.card K * (Nat.card K - 1)) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [← S.ncard_lines_mul, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]

/-- Exact number of collinear triples `S.collinearTriples.ncard = S.lines.ncard * q.choose 3`. -/
theorem ncard_collinearTriples (S : AffineSpaceOn K d X) :
    S.collinearTriples.ncard = S.lines.ncard * (Nat.card K).choose 3 := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e
  exact (line_family_counts (fun _ ↦ S.ncard_of_mem_lines)
    (fun hxy ↦ S.existsUnique_line_of_ne hxy)).2

/-- Exact equality $\frac{\binom{q^d}{3}}{l \binom{q}{3}} =
\frac{\binom{q^d}{3}\binom{q}{2}}{\binom{q^d}{2}\binom{q}{3}}$ (`1 ≤ d`, `2 < Nat.card K`). -/
theorem choose_three_div_ncard_lines_mul_choose_three (S : AffineSpaceOn K d X)
    (hd : 1 ≤ d) (hK : 2 < Nat.card K) :
    (((Nat.card K ^ d).choose 3 : ℕ) : ℚ) /
        ((S.lines.ncard * (Nat.card K).choose 3 : ℕ) : ℚ) =
      (((Nat.card K ^ d).choose 3 * (Nat.card K).choose 2 : ℕ) : ℚ) /
        (((Nat.card K ^ d).choose 2 * (Nat.card K).choose 3 : ℕ) : ℚ) :=
  choose_three_div_mul_choose_three_eq
    ((by omega : 2 ≤ Nat.card K).trans (Nat.le_self_pow (by omega : d ≠ 0) _)) hK
    S.ncard_lines_mul_choose_two

/-- Multiplicative affine triple-counting bound (`1 ≤ d`). -/
theorem card_mul_sub_two_le_of_isMutuallyOrthogoval {calS : Finset (AffineSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    calS.card * (Nat.card K - 2) ≤ Nat.card K ^ d - 2 := by
  rcases calS.eq_empty_or_nonempty with rfl | ⟨S₀, _⟩
  · simp
  · obtain ⟨e, _⟩ := S₀.exists_equiv; have : Finite X := Finite.of_equiv _ e
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hunion := ncard_biUnion_const calS.finite_toSet collinearTriples
      (S₀.lines.ncard * (Nat.card K).choose 3) (pairwiseDisjoint_collinearTriples hcalS)
      (fun S _ ↦ by rw [S.ncard_collinearTriples, S.ncard_lines, S₀.ncard_lines])
    have hsub : (⋃ S ∈ (calS : Set (AffineSpaceOn K d X)), S.collinearTriples) ⊆
        { T : Set X | T.ncard = 3 } := fun T hT ↦ by
      simp only [Set.mem_iUnion, exists_prop, mem_collinearTriples_iff] at hT
      exact hT.choose_spec.2.1
    have hle : calS.card * (S₀.lines.ncard * (Nat.card K).choose 3) ≤
        (Nat.card K ^ d).choose 3 := by
      rw [← Set.ncard_coe_finset, ← hunion, ← S₀.natCard_points, ← ncard_univ_subsets_eq_choose X 3]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact mul_sub_two_le_of_triple_bound (hq.trans (Nat.le_self_pow (by omega : d ≠ 0) _))
      S₀.ncard_lines_mul_choose_two hle

/-- Integer-division affine triple-counting bound (`1 ≤ d`, `2 < Nat.card K`). -/
theorem card_le_div_of_isMutuallyOrthogoval {calS : Finset (AffineSpaceOn K d X)}
    (hd : 1 ≤ d) (hK : 2 < Nat.card K)
    (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    calS.card ≤ (Nat.card K ^ d - 2) / (Nat.card K - 2) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (card_mul_sub_two_le_of_isMutuallyOrthogoval hd hcalS)

/-- Exact rational affine triple-counting bound (`1 ≤ d`, `2 < Nat.card K`). -/
theorem cast_card_le_of_isMutuallyOrthogoval {calS : Finset (AffineSpaceOn K d X)}
    (hd : 1 ≤ d) (hK : 2 < Nat.card K)
    (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    (calS.card : ℚ) ≤ ((Nat.card K : ℚ) ^ d - 2) / ((Nat.card K : ℚ) - 2) := by
  have hq : 2 ≤ Nat.card K := by omega
  have hp : 2 ≤ Nat.card K ^ d := hq.trans (Nat.le_self_pow (by omega) _)
  have hpos : (0 : ℚ) < (Nat.card K : ℚ) - 2 := by
    have : (2 : ℚ) < (Nat.card K : ℚ) := by exact_mod_cast hK
    linarith
  rw [le_div_iff₀ hpos]
  have hc : ((calS.card * (Nat.card K - 2) : ℕ) : ℚ) ≤ ((Nat.card K ^ d - 2 : ℕ) : ℚ) := by
    exact_mod_cast card_mul_sub_two_le_of_isMutuallyOrthogoval hd hcalS
  simpa [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub hp] using hc

/-- Multiplicative affine Johnson bound (`2 < Nat.card K`). -/
theorem card_mul_le_johnsonTripleBound {calS : Finset (AffineSpaceOn K d X)}
    (hK : 2 < Nat.card K) (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    calS.card * (Nat.card K ^ d * (Nat.card K ^ d - 1)) ≤
      Nat.card K * (Nat.card K - 1) * johnsonTripleBound (Nat.card K ^ d) (Nat.card K) := by
  rcases calS.eq_empty_or_nonempty with rfl | ⟨S₀, _⟩
  · simp
  · obtain ⟨e, _⟩ := S₀.exists_equiv; have : Finite X := Finite.of_equiv _ e
    simpa [S₀.natCard_points] using card_mul_le_johnson_of_lines (calS := calS) lines
      (k := Nat.card K) (L := S₀.lines.ncard) hK
      (fun _ h₁ _ h₂ hne ↦ disjoint_lines_of_isOrthogoval hK (hcalS h₁ h₂ hne))
      (fun S _ ↦ by rw [S.ncard_lines, S₀.ncard_lines])
      (by rw [S₀.natCard_points]; exact S₀.ncard_lines_mul) (fun S _ _ ↦ S.ncard_of_mem_lines)
      (fun S _ _ _ ↦ S.existsUnique_line_of_ne) (fun _ h₁ _ h₂ hne l₁ hl₁ l₂ hl₂ ↦
        ((isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp
          (hcalS h₁ h₂ hne))) l₁ hl₁ l₂ hl₂).2)

/-- Integer-division affine Johnson bound (`1 ≤ d`, `2 < Nat.card K`). -/
theorem card_le_div_johnsonTripleBound {calS : Finset (AffineSpaceOn K d X)}
    (hd : 1 ≤ d) (hK : 2 < Nat.card K)
    (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    calS.card ≤
      (Nat.card K * (Nat.card K - 1) * johnsonTripleBound (Nat.card K ^ d) (Nat.card K)) /
        (Nat.card K ^ d * (Nat.card K ^ d - 1)) := by
  have hp : 3 ≤ Nat.card K ^ d := (by omega : 3 ≤ Nat.card K).trans (Nat.le_self_pow (by omega) _)
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
    (card_mul_le_johnsonTripleBound hK hcalS)

/-- Exact rational affine Johnson bound (`1 ≤ d`, `2 < Nat.card K`, Section 4 display (439)). -/
theorem cast_card_le_johnsonTripleBound {calS : Finset (AffineSpaceOn K d X)}
    (hd : 1 ≤ d) (hK : 2 < Nat.card K)
    (hcalS : IsMutuallyOrthogoval (calS : Set (AffineSpaceOn K d X))) :
    (calS.card : ℚ) ≤
      ((Nat.card K : ℚ) * ((Nat.card K : ℚ) - 1)) /
        ((Nat.card K : ℚ) ^ d * ((Nat.card K : ℚ) ^ d - 1)) *
        (johnsonTripleBound (Nat.card K ^ d) (Nat.card K) : ℚ) := by
  set q := Nat.card K
  have hp : 3 ≤ q ^ d := (by omega : 3 ≤ q).trans (Nat.le_self_pow (by omega) q)
  have hpQ : (0 : ℚ) < (q : ℚ) ^ d * ((q : ℚ) ^ d - 1) := by
    have : (3 : ℚ) ≤ (q : ℚ) ^ d := by exact_mod_cast hp
    exact mul_pos (by linarith) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpQ]
  have hc : ((calS.card * (q ^ d * (q ^ d - 1)) : ℕ) : ℚ) ≤
      ((q * (q - 1) * johnsonTripleBound (q ^ d) q : ℕ) : ℚ) := by
    exact_mod_cast card_mul_le_johnsonTripleBound hK hcalS
  have hq1 : 1 ≤ q := by omega
  have hp1 : 1 ≤ q ^ d := by omega
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_sub hp1] using hc

end FiniteFieldBounds

end AffineSpaceOn

/-- Binomial-ratio simplification for the affine triple bound (`1 ≤ d`, `2 < q`). -/
theorem affine_triple_ratio_eq {q d : ℕ} (hd : 1 ≤ d) (hq : 2 < q) :
    (((q ^ d).choose 3 * q.choose 2 : ℕ) : ℚ) / (((q ^ d).choose 2 * q.choose 3 : ℕ) : ℚ) =
      ((q : ℚ) ^ d - 2) / ((q : ℚ) - 2) := by
  simpa [Nat.cast_pow] using
    choose_three_ratio_eq ((by omega : 2 ≤ q).trans (Nat.le_self_pow (by omega) q)) hq

/-- Dropping the floor operations shows that the affine Johnson bound is at most the
triple-counting bound $(q^d - 2) / (q - 2)$ for all $2 < q$ and $1 \le d$ (Section 4, line 440). -/
theorem affine_johnson_bound_le_triple_bound {q d : ℕ} (hd : 1 ≤ d) (hq : 2 < q) :
    ((q : ℚ) * ((q : ℚ) - 1)) / ((q : ℚ) ^ d * ((q : ℚ) ^ d - 1)) *
        (johnsonTripleBound (q ^ d) q : ℚ) ≤ ((q : ℚ) ^ d - 2) / ((q : ℚ) - 2) := by
  simpa [Nat.cast_pow] using johnson_ratio_le_sub_two_div
    ((by omega : 3 ≤ q).trans (Nat.le_self_pow (by omega : d ≠ 0) q)) hq

/-! ### 3. Projective Bounds (`ProjectiveSpaceOn`) -/

namespace ProjectiveSpaceOn

section Collinearity

variable {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}

/-- A subset `T : Set X` is *collinear* in `S : ProjectiveSpaceOn K d X` if `T ⊆ l` for some line
`l`. -/
def IsCollinear (S : ProjectiveSpaceOn K d X) (T : Set X) : Prop := ∃ l ∈ S.lines, T ⊆ l

lemma isCollinear_def (S : ProjectiveSpaceOn K d X) (T : Set X) :
    S.IsCollinear T = ∃ l ∈ S.lines, T ⊆ l := by rfl

@[simp, grind =] lemma isCollinear_iff {S : ProjectiveSpaceOn K d X} {T : Set X} :
    S.IsCollinear T ↔ ∃ l ∈ S.lines, T ⊆ l := Iff.rfl

/-- The set of $3$-element subsets of `X` that are collinear in `S : ProjectiveSpaceOn K d X`. -/
def collinearTriples (S : ProjectiveSpaceOn K d X) : Set (Set X) :=
  { T : Set X | T.ncard = 3 ∧ S.IsCollinear T }

lemma collinearTriples_def (S : ProjectiveSpaceOn K d X) :
    S.collinearTriples = { T : Set X | T.ncard = 3 ∧ S.IsCollinear T } := by rfl

@[simp, grind =] lemma mem_collinearTriples_iff {S : ProjectiveSpaceOn K d X} {T : Set X} :
    T ∈ S.collinearTriples ↔ T.ncard = 3 ∧ S.IsCollinear T := Iff.rfl

/-- No subset of size at least $3$ is collinear in two orthogoval projective spaces. -/
theorem not_isCollinear_and_isCollinear_of_isOrthogoval {S₁ S₂ : ProjectiveSpaceOn K d X}
    (horth : S₁.IsOrthogoval S₂) {T : Set X} (hT : 3 ≤ T.ncard) :
    ¬ (S₁.IsCollinear T ∧ S₂.IsCollinear T) := by
  rintro ⟨⟨l₁, hl₁, hTl₁⟩, ⟨l₂, hl₂, hTl₂⟩⟩
  have ⟨hfin, hle⟩ :=
    (isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp horth)) l₁ hl₁ l₂ hl₂
  have := Set.ncard_le_ncard (Set.subset_inter hTl₁ hTl₂) hfin; omega

/-- Key Section 4 observation (projective case): any $3$-element subset `T ⊆ X` is collinear in at
most one member of a mutually orthogoval set `calS`. -/
theorem eq_of_mem_isMutuallyOrthogoval_of_isCollinear {calS : Set (ProjectiveSpaceOn K d X)}
    (hcalS : IsMutuallyOrthogoval calS) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (hS₁ : S₁ ∈ calS) (hS₂ : S₂ ∈ calS) {T : Set X} (hT : T.ncard = 3)
    (h₁ : S₁.IsCollinear T) (h₂ : S₂.IsCollinear T) : S₁ = S₂ := by
  by_contra hne
  exact not_isCollinear_and_isCollinear_of_isOrthogoval (hcalS hS₁ hS₂ hne) (by omega) ⟨h₁, h₂⟩

/-- `S.collinearTriples` are pairwise disjoint across `S ∈ calS` when `IsMutuallyOrthogoval calS`.
-/
theorem pairwiseDisjoint_collinearTriples {calS : Set (ProjectiveSpaceOn K d X)}
    (hcalS : IsMutuallyOrthogoval calS) : calS.PairwiseDisjoint collinearTriples :=
  fun _ hS₁ _ hS₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨hT3, h₁⟩ ⟨_, h₂⟩ ↦
    hne (eq_of_mem_isMutuallyOrthogoval_of_isCollinear hcalS hS₁ hS₂ hT3 h₁ h₂)

end Collinearity

section FiniteFieldBounds

variable {K : Type*} [Field K] [Finite K] {d : ℕ} {X : Type*}

/-- Over **any** finite field `K`, two orthogoval projective spaces share no projective line. -/
theorem disjoint_lines_of_isOrthogoval {S₁ S₂ : ProjectiveSpaceOn K d X}
    (horth : S₁.IsOrthogoval S₂) : Disjoint S₁.lines S₂.lines :=
  Set.disjoint_left.mpr fun l hl₁ hl₂ ↦ by
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have ⟨_, hle⟩ :=
      (isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp horth)) l hl₁ l hl₂
    rw [Set.inter_self, ncard_of_mem_lines hl₁] at hle; omega

/-- Every `S : ProjectiveSpaceOn K d X` over a finite field has finitely many lines. -/
theorem finite_lines (S : ProjectiveSpaceOn K d X) : S.lines.Finite := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e; exact S.lines.toFinite

/-- Line-pair incidence identity `S.lines.ncard * (q + 1).choose 2 = p'.choose 2`. -/
theorem ncard_lines_mul_choose_two (S : ProjectiveSpaceOn K d X) :
    S.lines.ncard * (Nat.card K + 1).choose 2 =
      (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 2 := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e
  simpa [S.natCard_points] using (line_family_counts (fun _ ↦ S.ncard_of_mem_lines)
    (fun hxy ↦ S.existsUnique_line_of_ne hxy)).1

/-- Ordered-pair line-counting identity for $\mathrm{PG}(d, K)$. -/
theorem ncard_lines_mul (S : ProjectiveSpaceOn K d X) :
    S.lines.ncard * ((Nat.card K + 1) * Nat.card K) =
      (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) *
        ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) - 1) := by
  have h2 : (Nat.card K + 1) * Nat.card K = 2 * (Nat.card K + 1).choose 2 := by
    rw [two_mul_choose_two (Nat.card K + 1), Nat.add_sub_cancel]
  rw [h2, ← two_mul_choose_two (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i),
    ← S.ncard_lines_mul_choose_two]; ring

/-- Exact number of lines $l' = \binom{p'}{2} / \binom{q + 1}{2}$ in `S : ProjectiveSpaceOn K d X`.
-/
theorem ncard_lines (S : ProjectiveSpaceOn K d X) :
    S.lines.ncard =
      (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 2 / (Nat.card K + 1).choose 2 := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [← S.ncard_lines_mul_choose_two, Nat.mul_div_cancel _ (Nat.choose_pos (by omega))]

/-- Ordered-pair division formula for `S.lines.ncard` in `ProjectiveSpaceOn K d X`. -/
theorem ncard_lines_eq_div (S : ProjectiveSpaceOn K d X) :
    S.lines.ncard =
      ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) *
        ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) - 1)) /
        ((Nat.card K + 1) * Nat.card K) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [← S.ncard_lines_mul, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]

/-- Exact number of collinear triples `S.collinearTriples.ncard = S.lines.ncard * (q + 1).choose 3`.
-/
theorem ncard_collinearTriples (S : ProjectiveSpaceOn K d X) :
    S.collinearTriples.ncard = S.lines.ncard * (Nat.card K + 1).choose 3 := by
  obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e
  exact (line_family_counts (fun _ ↦ S.ncard_of_mem_lines)
    (fun hxy ↦ S.existsUnique_line_of_ne hxy)).2

/-- Exact equality $\frac{\binom{p'}{3}}{l' \binom{q + 1}{3}} =
\frac{\binom{p'}{3}\binom{q + 1}{2}}{\binom{p'}{2}\binom{q + 1}{3}}$ (`1 ≤ d`). -/
theorem choose_three_div_ncard_lines_mul_choose_three (S : ProjectiveSpaceOn K d X) (hd : 1 ≤ d) :
    (((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 3 : ℕ) : ℚ) /
        ((S.lines.ncard * (Nat.card K + 1).choose 3 : ℕ) : ℚ) =
      (((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 3 *
          (Nat.card K + 1).choose 2 : ℕ) : ℚ) /
        (((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 2 *
          (Nat.card K + 1).choose 3 : ℕ) : ℚ) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hp' : 3 ≤ ∑ i ∈ Finset.range (d + 1), Nat.card K ^ i := three_le_geom_sum hq hd
  exact choose_three_div_mul_choose_three_eq (by omega) (by omega) S.ncard_lines_mul_choose_two

/-- Point-count form of the projective triple-counting bound (`1 ≤ d`). -/
theorem card_mul_sub_one_le_of_isMutuallyOrthogoval {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    calS.card * (Nat.card K - 1) ≤ (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) - 2 := by
  rcases calS.eq_empty_or_nonempty with rfl | ⟨S₀, _⟩
  · simp
  · obtain ⟨e, _⟩ := S₀.exists_equiv; have : Finite X := Finite.of_equiv _ e
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hp' : 3 ≤ ∑ i ∈ Finset.range (d + 1), Nat.card K ^ i := three_le_geom_sum hq hd
    have hunion := ncard_biUnion_const calS.finite_toSet collinearTriples
      (S₀.lines.ncard * (Nat.card K + 1).choose 3) (pairwiseDisjoint_collinearTriples hcalS)
      (fun S _ ↦ by rw [S.ncard_collinearTriples, S.ncard_lines, S₀.ncard_lines])
    have hsub : (⋃ S ∈ (calS : Set (ProjectiveSpaceOn K d X)), S.collinearTriples) ⊆
        { T : Set X | T.ncard = 3 } := fun T hT ↦ by
      simp only [Set.mem_iUnion, exists_prop, mem_collinearTriples_iff] at hT
      exact hT.choose_spec.2.1
    have hle : calS.card * (S₀.lines.ncard * (Nat.card K + 1).choose 3) ≤
        (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i).choose 3 := by
      rw [← Set.ncard_coe_finset, ← hunion, ← S₀.natCard_points, ← ncard_univ_subsets_eq_choose X 3]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hb := mul_sub_two_le_of_triple_bound (by omega) S₀.ncard_lines_mul_choose_two hle
    rwa [show (Nat.card K + 1) - 2 = Nat.card K - 1 by omega] at hb

/-- Closed-form multiplicative projective triple-counting bound (`1 ≤ d`). -/
theorem card_mul_sq_le_of_isMutuallyOrthogoval {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    calS.card * (Nat.card K - 1) ^ 2 ≤ Nat.card K ^ (d + 1) - 2 * Nat.card K + 1 := by
  set q := Nat.card K
  set p' := ∑ i ∈ Finset.range (d + 1), q ^ i
  have hq : 2 ≤ q := Finite.one_lt_card
  have hp' : 3 ≤ p' := three_le_geom_sum hq hd
  have hgeom : (q - 1) * p' = q ^ (d + 1) - 1 := mul_geom_sum_pred q (d + 1) (by omega)
  have h2q : 2 * q ≤ q ^ (d + 1) := two_mul_le_pow_succ_of_one_le hq hd
  have hmul := Nat.mul_le_mul_right (q - 1) (card_mul_sub_one_le_of_isMutuallyOrthogoval hd hcalS)
  have h1 : (p' - 2) * (q - 1) + 2 * (q - 1) = (q - 1) * p' := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), mul_comm]
  calc calS.card * (q - 1) ^ 2
      = (calS.card * (q - 1)) * (q - 1) := by rw [sq]; ring
    _ ≤ (p' - 2) * (q - 1) := hmul
    _ = q ^ (d + 1) - 2 * q + 1 := by omega

/-- Integer-division projective triple-counting bound (`1 ≤ d`). -/
theorem card_le_div_of_isMutuallyOrthogoval {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    calS.card ≤ (Nat.card K ^ (d + 1) - 2 * Nat.card K + 1) / (Nat.card K - 1) ^ 2 := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  exact (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mpr
    (card_mul_sq_le_of_isMutuallyOrthogoval hd hcalS)

/-- Exact rational projective triple-counting bound (`1 ≤ d`). -/
theorem cast_card_le_of_isMutuallyOrthogoval {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    (calS.card : ℚ) ≤
      ((Nat.card K : ℚ) ^ (d + 1) - 2 * (Nat.card K : ℚ) + 1) / ((Nat.card K : ℚ) - 1) ^ 2 := by
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have h2q : 2 * q ≤ q ^ (d + 1) := two_mul_le_pow_succ_of_one_le hq hd
  have hq1 : (0 : ℚ) < ((q : ℚ) - 1) ^ 2 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    exact pow_pos (by linarith) 2
  rw [le_div_iff₀ hq1]
  have hc : ((calS.card * (q - 1) ^ 2 : ℕ) : ℚ) ≤ ((q ^ (d + 1) - 2 * q + 1 : ℕ) : ℚ) := by
    exact_mod_cast card_mul_sq_le_of_isMutuallyOrthogoval hd hcalS
  have hq1le : 1 ≤ q := by omega
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hq1le, Nat.cast_sub h2q] using hc

/-- Multiplicative projective Johnson bound over **every** finite field `K`. -/
theorem card_mul_le_johnsonTripleBound {calS : Finset (ProjectiveSpaceOn K d X)}
    (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    calS.card *
        ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) *
          ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) - 1)) ≤
      (Nat.card K + 1) * Nat.card K *
        johnsonTripleBound (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) (Nat.card K + 1) := by
  rcases calS.eq_empty_or_nonempty with rfl | ⟨S₀, _⟩
  · simp
  · obtain ⟨e, _⟩ := S₀.exists_equiv; have : Finite X := Finite.of_equiv _ e
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    simpa [S₀.natCard_points, Nat.add_sub_cancel] using card_mul_le_johnson_of_lines
      (calS := calS) lines (k := Nat.card K + 1) (L := S₀.lines.ncard) (by omega)
      (fun _ h₁ _ h₂ hne ↦ disjoint_lines_of_isOrthogoval (hcalS h₁ h₂ hne))
      (fun S _ ↦ by rw [S.ncard_lines, S₀.ncard_lines])
      (by rw [S₀.natCard_points, Nat.add_sub_cancel]; exact S₀.ncard_lines_mul)
      (fun S _ _ ↦ S.ncard_of_mem_lines) (fun S _ _ _ ↦ S.existsUnique_line_of_ne)
      (fun _ h₁ _ h₂ hne l₁ hl₁ l₂ hl₂ ↦
        ((isKOrthogoval_iff.mp (isOrthogoval_iff_isKOrthogoval_two.mp
          (hcalS h₁ h₂ hne))) l₁ hl₁ l₂ hl₂).2)

/-- Integer-division projective Johnson bound (`1 ≤ d`). -/
theorem card_le_div_johnsonTripleBound {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    calS.card ≤
      ((Nat.card K + 1) * Nat.card K *
        johnsonTripleBound (∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) (Nat.card K + 1)) /
        ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) *
          ((∑ i ∈ Finset.range (d + 1), Nat.card K ^ i) - 1)) := by
  have hp' : 3 ≤ ∑ i ∈ Finset.range (d + 1), Nat.card K ^ i :=
    three_le_geom_sum Finite.one_lt_card hd
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
    (card_mul_le_johnsonTripleBound hcalS)

/-- Exact rational projective Johnson bound (`1 ≤ d`). -/
theorem cast_card_le_johnsonTripleBound {calS : Finset (ProjectiveSpaceOn K d X)}
    (hd : 1 ≤ d) (hcalS : IsMutuallyOrthogoval (calS : Set (ProjectiveSpaceOn K d X))) :
    let p' := ∑ i ∈ Finset.range (d + 1), Nat.card K ^ i
    (calS.card : ℚ) ≤
      (((Nat.card K : ℚ) + 1) * (Nat.card K : ℚ)) / ((p' : ℚ) * ((p' : ℚ) - 1)) *
        (johnsonTripleBound p' (Nat.card K + 1) : ℚ) := by
  intro p'
  have hp' : 3 ≤ p' := three_le_geom_sum Finite.one_lt_card hd
  have hpQ : (0 : ℚ) < (p' : ℚ) * ((p' : ℚ) - 1) := by
    have : (3 : ℚ) ≤ (p' : ℚ) := by exact_mod_cast hp'
    exact mul_pos (by linarith) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpQ]
  have hc : ((calS.card * (p' * (p' - 1)) : ℕ) : ℚ) ≤
      (((Nat.card K + 1) * Nat.card K * johnsonTripleBound p' (Nat.card K + 1) : ℕ) : ℚ) := by
    exact_mod_cast card_mul_le_johnsonTripleBound hcalS
  have hp1 : 1 ≤ p' := by omega
  simpa [p', Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp1] using hc

end FiniteFieldBounds

end ProjectiveSpaceOn

/-- Binomial-ratio simplification chain for the projective triple bound (`1 ≤ d`, `2 ≤ q`). -/
theorem projective_triple_ratio_eq {q d : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) :
    let p' := ∑ i ∈ Finset.range (d + 1), q ^ i
    (((p'.choose 3 * (q + 1).choose 2 : ℕ) : ℚ) /
        (((p'.choose 2 * (q + 1).choose 3 : ℕ) : ℚ)) = ((p' : ℚ) - 2) / ((q : ℚ) - 1)) ∧
      (((p' : ℚ) - 2) / ((q : ℚ) - 1) =
        ((q : ℚ) ^ (d + 1) - 2 * (q : ℚ) + 1) / ((q : ℚ) - 1) ^ 2) := by
  intro p'
  have hp' : 3 ≤ p' := three_le_geom_sum hq hd
  have hgeomQ : ((q : ℚ) - 1) * (p' : ℚ) = (q : ℚ) ^ (d + 1) - 1 := by
    have h1 : 1 ≤ q := by omega
    have hpow : 1 ≤ q ^ (d + 1) := Nat.one_le_pow (d + 1) q h1
    have hc := congrArg (Nat.cast (R := ℚ)) (mul_geom_sum_pred q (d + 1) h1)
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hc
    exact hc
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  refine ⟨?_, ?_⟩
  · have hr := choose_three_ratio_eq (p := p') (k := q + 1) (by omega) (by omega)
    rwa [show ((q + 1 : ℕ) : ℚ) - 2 = (q : ℚ) - 1 by push_cast; ring] at hr
  · rw [div_eq_div_iff hq1_ne (pow_ne_zero 2 hq1_ne)]
    calc ((p' : ℚ) - 2) * ((q : ℚ) - 1) ^ 2
        = (((q : ℚ) - 1) * (p' : ℚ) - 2 * ((q : ℚ) - 1)) * ((q : ℚ) - 1) := by ring
      _ = ((q : ℚ) ^ (d + 1) - 2 * (q : ℚ) + 1) * ((q : ℚ) - 1) := by rw [hgeomQ]; ring

/-- Dropping the floor operations shows that the projective Johnson bound is at most the
projective triple-counting bound $(q^{d+1} - 2q + 1) / (q - 1)^2$ (`1 ≤ d`, `2 ≤ q`). -/
theorem projective_johnson_bound_le_triple_bound {q d : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) :
    let p' := ∑ i ∈ Finset.range (d + 1), q ^ i
    (((q : ℚ) + 1) * (q : ℚ)) / ((p' : ℚ) * ((p' : ℚ) - 1)) *
        (johnsonTripleBound p' (q + 1) : ℚ) ≤
      ((q : ℚ) ^ (d + 1) - 2 * (q : ℚ) + 1) / ((q : ℚ) - 1) ^ 2 := by
  intro p'
  have hj := johnson_ratio_le_sub_two_div (n := p') (b := q + 1) (three_le_geom_sum hq hd)
    (by omega)
  have h1 : (((q + 1 : ℕ) : ℚ) - 1) = (q : ℚ) := by push_cast; ring
  have h2 : (((q + 1 : ℕ) : ℚ) - 2) = (q : ℚ) - 1 := by push_cast; ring
  have h3 : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
  rw [h1, h2, h3] at hj
  exact hj.trans_eq (projective_triple_ratio_eq hd hq).2

end Papers.arxiv_2403_12860
