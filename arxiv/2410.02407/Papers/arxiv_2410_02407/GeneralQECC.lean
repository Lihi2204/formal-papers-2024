module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.SDPICodes

/-!
# General Error-Correcting SDPI Qudit Codes for Odd `d ≥ 5`

Formalization of Theorem 10 (`ms.tex:517–530`, `supplement.tex:661–685`) of Uy and Gangloff
(`arXiv:2410.02407v1`) under standard Lean axioms, together with a refutation of the literal
coefficient formula for `α_c` in `ms.tex:528` (`supplement.tex:673`):

- Explicit weight vectors `generalVecA`, `generalVecBAt`, `generalVecB`, `generalVecC` in
  `WeightVec d ((d - 1) ^ 2)`, their membership in `Wset`, and their `orbitR` orbits.
- Repaired closed-form coefficients `generalCoeffA`, `generalCoeffB`, `generalCoeffC` with
  positivity and exact squared weighted norms.
- Construction of the covariant code `generalQECC d hd h5 : QuditSpace d →ₗᵢ[ℂ] symSpace d
  ((d - 1) ^ 2)` for every odd `d ≥ 5`, verification of `IsQuditCode`, `IsDPI`, `IsSparse`,
  `IsSDPI`, `(QF1)`, `(QF2)`, `(QF3)`, and proof of `IsQECC (generalQECC d hd h5)`.
- Disproof of normalization for the literal `α_c` formula (`ms.tex:528`):
  `one_lt_norm_literalGeneralKetZero_sq` for all `5 ≤ d` and `literal_eq528_not_normalized` at
  `d = 5`.

## Formalization Notes

- Literal Eq. (528) (`ms.tex:528`, `supplement.tex:673`) writes
  `α_c = √(M_c⁻¹ (1 - α_a² + ((1 - d)/(d² + d)) α_b²))` instead of
  `√(M_c⁻¹ (1 - α_a² - (d - 1) M_b α_b²))`. For every `d ≥ 5` this produces a vector of norm
  strictly greater than `1` (`one_lt_norm_literalGeneralKetZero_sq`,
  `literal_eq528_not_normalized`).
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Arithmetic and multinomial helpers -/

private theorem zmod_sub_one_eq_neg_one (d : ℕ) [NeZero d] :
    ((d - 1 : ℕ) : ZMod d) = -1 := by
  have h1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  apply eq_neg_of_add_eq_zero_left
  norm_cast
  rw [Nat.sub_add_cancel h1, ZMod.natCast_self]

private theorem zmod_sub_two_eq_neg_two {d : ℕ} (h2 : 2 ≤ d) :
    ((d - 2 : ℕ) : ZMod d) = -2 := by
  apply eq_neg_of_add_eq_zero_left
  norm_cast
  rw [Nat.sub_add_cancel h2, ZMod.natCast_self]

/-- For every `d ≥ 1`, `(d - 1)² ≡ 1 (mod d)`. -/
theorem sq_sub_one_zmod_eq_one (d : ℕ) [NeZero d] :
    (((d - 1) ^ 2 : ℕ) : ZMod d) = 1 := by
  push_cast
  rw [zmod_sub_one_eq_neg_one, neg_one_sq]

/-- For every `d ≥ 1`, `(d - 1)²` is coprime to `d`. -/
theorem coprime_sq_sub_one (d : ℕ) [NeZero d] : Nat.Coprime ((d - 1) ^ 2) d := by
  have h1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hcop : Nat.Coprime (d - 1) d := by
    have : d = (d - 1) + 1 := (Nat.sub_add_cancel h1).symm
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact hcop.pow_left 2

private theorem zmod_one_ne_zero {d : ℕ} (h2 : 2 ≤ d) : (1 : ZMod d) ≠ 0 := by
  simpa using (zmod_cast_ne_of_ne_lt (d := d) (by omega) (by omega) (by decide : (1 : ℕ) ≠ 0))

private theorem zmod_two_ne_zero {d : ℕ} (h3 : 3 ≤ d) : (2 : ZMod d) ≠ 0 := by
  simpa using (zmod_cast_ne_of_ne_lt (d := d) (by omega) (by omega) (by decide : (2 : ℕ) ≠ 0))

private theorem zmod_neg_one_ne_zero {d : ℕ} (h2 : 2 ≤ d) : (-1 : ZMod d) ≠ 0 :=
  neg_ne_zero.mpr (zmod_one_ne_zero h2)

private theorem zmod_neg_two_ne_zero {d : ℕ} (h3 : 3 ≤ d) : (-2 : ZMod d) ≠ 0 :=
  neg_ne_zero.mpr (zmod_two_ne_zero h3)

private theorem zmod_neg_two_ne_neg_one {d : ℕ} (h2 : 2 ≤ d) : (-2 : ZMod d) ≠ -1 := by
  intro h
  have : (1 : ZMod d) = 0 := by
    have h' := congrArg (fun x : ZMod d => x + 2) h
    ring_nf at h'
    exact h'.symm
  exact zmod_one_ne_zero h2 this

private theorem zmod_two_ne_one {d : ℕ} (h2 : 2 ≤ d) : (2 : ZMod d) ≠ 1 := by
  intro h
  have : (1 : ZMod d) = 0 := by
    have h' := congrArg (fun x : ZMod d => x - 1) h
    ring_nf at h'
    exact h'
  exact zmod_one_ne_zero h2 this

private theorem sum_zmod_eq_zero_of_odd {d : ℕ} [NeZero d] (hd : Odd d) :
    (∑ ξ : ZMod d, ξ) = 0 := by
  obtain ⟨k, hk⟩ := hd
  have h2 : (2 : ZMod d) * (∑ ξ : ZMod d, ξ) = 0 := by
    rw [two_mul]
    have hneg : (∑ ξ : ZMod d, -ξ) = ∑ ξ : ZMod d, ξ :=
      Equiv.sum_comp (Equiv.neg (ZMod d)) (fun ξ : ZMod d => ξ)
    conv_lhs => arg 2; rw [← hneg]
    rw [← Finset.sum_add_distrib]
    simp
  have hmul : ((2 * k + 1 : ℕ) : ZMod d) * (∑ ξ : ZMod d, ξ) = 0 := by
    rw [← hk, ZMod.natCast_self, zero_mul]
  push_cast at hmul
  have hcalc : (2 * (k : ZMod d) + 1) * (∑ ξ : ZMod d, ξ) =
      (k : ZMod d) * ((2 : ZMod d) * (∑ ξ : ZMod d, ξ)) + (∑ ξ : ZMod d, ξ) := by ring
  rw [hcalc, h2, mul_zero, zero_add] at hmul
  exact hmul

private theorem multinomial_pos {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    0 < Nat.multinomial Finset.univ u.1 := by
  have hspec := Nat.multinomial_spec Finset.univ u.1
  by_contra h
  push Not at h
  have h0 : Nat.multinomial Finset.univ u.1 = 0 := Nat.eq_zero_of_le_zero h
  rw [h0, mul_zero] at hspec
  exact (Nat.factorial_pos _).ne hspec

private theorem multinomial_permWeight {d N : ℕ} [NeZero d]
    (σ : Equiv.Perm (ZMod d)) (u : WeightVec d N) :
    Nat.multinomial Finset.univ (permWeight σ u).1 = Nat.multinomial Finset.univ u.1 := by
  have h1 := Nat.multinomial_spec Finset.univ (permWeight σ u).1
  have h2 := Nat.multinomial_spec Finset.univ u.1
  have hprod : (∏ i : ZMod d, Nat.factorial ((permWeight σ u).1 i)) =
      ∏ i : ZMod d, Nat.factorial (u.1 i) := by
    simpa [permWeight_apply] using Equiv.prod_comp σ (fun i : ZMod d => Nat.factorial (u.1 i))
  have hsum : (∑ i : ZMod d, (permWeight σ u).1 i) = ∑ i : ZMod d, u.1 i := by
    simpa [permWeight_apply] using Equiv.sum_comp σ (fun i : ZMod d => u.1 i)
  rw [hprod, hsum, ← h2] at h1
  have hpos : 0 < ∏ i : ZMod d, Nat.factorial (u.1 i) :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos h1

/-! ### Section 2: Weight vectors and `orbitR` orbits -/

/-- First weight vector `a = ((d - 1)², 0, …, 0)` in Theorem 10 (`ms.tex:519`). -/
def generalVecA (d : ℕ) [NeZero d] : WeightVec d ((d - 1) ^ 2) :=
  ⟨fun ξ => if ξ = 0 then (d - 1) ^ 2 else 0, by simp⟩

@[simp] theorem generalVecA_apply (d : ℕ) [NeZero d] (ξ : ZMod d) :
    (generalVecA d).1 ξ = if ξ = 0 then (d - 1) ^ 2 else 0 := by rfl

/-- Orbit element `b_j` with `d + 1` at `0`, `d(d - 3)` at `j ≠ 0`, and `0` elsewhere. -/
def generalVecBAt (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0) :
    WeightVec d ((d - 1) ^ 2) :=
  ⟨fun ξ => if ξ = 0 then d + 1 else if ξ = j then d * (d - 3) else 0, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
    simp only [↓reduceIte]
    have hj' : j ∈ Finset.univ.erase (0 : ZMod d) := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj']
    have hzero : ∑ ξ ∈ (Finset.univ.erase (0 : ZMod d)).erase j,
        (if ξ = 0 then d + 1 else if ξ = j then d * (d - 3) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      have h1 : ξ ≠ j := (Finset.mem_erase.mp hξ).1
      have h2 : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hξ).2).1
      simp [h1, h2]
    simp only [hj, ↓reduceIte, hzero, add_zero]
    zify [show 1 ≤ d by omega, show 3 ≤ d by omega]
    ring⟩

@[simp] theorem generalVecBAt_apply (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0)
    (ξ : ZMod d) :
    (generalVecBAt d h5 j hj).1 ξ =
      if ξ = 0 then d + 1 else if ξ = j then d * (d - 3) else 0 := by rfl

/-- Second weight vector `b = (d + 1, d(d - 3), 0, …, 0)` in Theorem 10 (`ms.tex:519`). -/
def generalVecB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : WeightVec d ((d - 1) ^ 2) :=
  generalVecBAt d h5 1 (zmod_one_ne_zero (by omega))

theorem generalVecB_eq_generalVecBAt (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (h1 : (1 : ZMod d) ≠ 0) :
    generalVecB d h5 = generalVecBAt d h5 1 h1 := by rfl

@[simp] theorem generalVecB_apply (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (ξ : ZMod d) :
    (generalVecB d h5).1 ξ =
      if ξ = 0 then d + 1 else if ξ = 1 then d * (d - 3) else 0 := by rfl

/-- Third weight vector `c = (0, d - 1, …, d - 1)` in Theorem 10 (`ms.tex:519`). -/
def generalVecC (d : ℕ) [NeZero d] : WeightVec d ((d - 1) ^ 2) :=
  ⟨fun ξ => if ξ = 0 then 0 else d - 1, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))]
    simp only [↓reduceIte, zero_add]
    have hconst : ∑ ξ ∈ Finset.univ.erase (0 : ZMod d), (if ξ = 0 then 0 else d - 1) =
        ∑ _ξ ∈ Finset.univ.erase (0 : ZMod d), (d - 1) :=
      Finset.sum_congr rfl fun ξ hξ => by simp [(Finset.mem_erase.mp hξ).1]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, smul_eq_mul, sq]⟩

@[simp] theorem generalVecC_apply (d : ℕ) [NeZero d] (ξ : ZMod d) :
    (generalVecC d).1 ξ = if ξ = 0 then 0 else d - 1 := by rfl

theorem generalVecA_ne_generalVecC {d : ℕ} [NeZero d] (h5 : 5 ≤ d) :
    generalVecA d ≠ generalVecC d := by
  intro h
  have h0 := congrArg (fun w : WeightVec d ((d - 1) ^ 2) => w.1 0) h
  simp only [generalVecA_apply, generalVecC_apply, ↓reduceIte] at h0
  have h4 : 4 ≤ d - 1 := by omega
  nlinarith

theorem generalVecA_ne_generalVecBAt {d : ℕ} [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0) :
    generalVecA d ≠ generalVecBAt d h5 j hj := by
  intro h
  have h0 := congrArg (fun w : WeightVec d ((d - 1) ^ 2) => w.1 0) h
  simp only [generalVecA_apply, generalVecBAt_apply, ↓reduceIte] at h0
  zify [show 1 ≤ d by omega] at h0
  nlinarith

theorem generalVecC_ne_generalVecBAt {d : ℕ} [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0) :
    generalVecC d ≠ generalVecBAt d h5 j hj := by
  intro h
  have h0 := congrArg (fun w : WeightVec d ((d - 1) ^ 2) => w.1 0) h
  simp only [generalVecC_apply, generalVecBAt_apply, ↓reduceIte] at h0
  omega

theorem generalVecBAt_inj {d : ℕ} [NeZero d] (h5 : 5 ≤ d) {j₁ j₂ : ZMod d}
    (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0)
    (heq : generalVecBAt d h5 j₁ hj₁ = generalVecBAt d h5 j₂ hj₂) : j₁ = j₂ := by
  by_contra hne
  have hval := congrArg (fun w : WeightVec d ((d - 1) ^ 2) => w.1 j₁) heq
  simp only [generalVecBAt_apply, hj₁, hne, ↓reduceIte] at hval
  have hpos : 0 < d * (d - 3) := Nat.mul_pos (by omega) (by omega)
  omega

/-- `generalVecA d ∈ Wset d ((d - 1) ^ 2)`. -/
theorem generalVecA_mem_Wset (d : ℕ) [NeZero d] :
    generalVecA d ∈ Wset d ((d - 1) ^ 2) := by
  rw [mem_Wset_iff, mem_Vset_iff, mem_Uset_iff, weightedSum_def]
  refine ⟨fun i j hi hj => by simp [hi, hj], ?_⟩
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases hξ : ξ = 0 <;> simp [hξ]

/-- `generalVecBAt d h5 j hj ∈ Wset d ((d - 1) ^ 2)`. -/
theorem generalVecBAt_mem_Wset (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0) :
    generalVecBAt d h5 j hj ∈ Wset d ((d - 1) ^ 2) := by
  have hmod : ∀ ξ : ZMod d, ξ ≠ 0 → (((generalVecBAt d h5 j hj).1 ξ : ℕ) : ZMod d) = 0 := by
    intro ξ hξ
    simp only [generalVecBAt_apply, hξ, ↓reduceIte]
    split_ifs
    · push_cast; rw [ZMod.natCast_self, zero_mul]
    · simp
  rw [mem_Wset_iff, mem_Vset_iff, mem_Uset_iff, weightedSum_def]
  refine ⟨fun i k hi hk => by rw [hmod i hi, hmod k hk], ?_⟩
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [hmod ξ hξ, mul_zero]

/-- `generalVecB d h5 ∈ Wset d ((d - 1) ^ 2)`. -/
theorem generalVecB_mem_Wset (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalVecB d h5 ∈ Wset d ((d - 1) ^ 2) :=
  generalVecBAt_mem_Wset d h5 1 (zmod_one_ne_zero (by omega))

/-- `generalVecC d ∈ Wset d ((d - 1) ^ 2)` for every odd `d`. -/
theorem generalVecC_mem_Wset {d : ℕ} [NeZero d] (hd : Odd d) :
    generalVecC d ∈ Wset d ((d - 1) ^ 2) := by
  rw [mem_Wset_iff, mem_Vset_iff, mem_Uset_iff, weightedSum_def]
  refine ⟨fun i j hi hj => by simp [hi, hj], ?_⟩
  have hterm : ∀ ξ : ZMod d,
      ξ * (((generalVecC d).1 ξ : ℕ) : ZMod d) = ξ * ((d - 1 : ℕ) : ZMod d) := by
    intro ξ
    by_cases hξ : ξ = 0 <;> simp [hξ]
  simp_rw [hterm, ← Finset.sum_mul, sum_zmod_eq_zero_of_odd hd, zero_mul]

/-- The permutation orbit of `generalVecA d` is `{generalVecA d}`. -/
theorem orbitR_generalVecA (d : ℕ) [NeZero d] :
    orbitR (generalVecA d) = {generalVecA d} := by
  ext w
  rw [mem_orbitR_iff, permRel_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    ext ξ
    rw [permWeight_apply, generalVecA_apply, generalVecA_apply]
    have hiff : σ ξ = 0 ↔ ξ = 0 := ⟨fun h => σ.injective (h.trans hσ.symm), fun h => h ▸ hσ⟩
    simp [hiff]
  · rintro rfl
    exact ⟨1, rfl, (permWeight_one _).symm⟩

/-- The permutation orbit of `generalVecC d` is `{generalVecC d}`. -/
theorem orbitR_generalVecC (d : ℕ) [NeZero d] :
    orbitR (generalVecC d) = {generalVecC d} := by
  ext w
  rw [mem_orbitR_iff, permRel_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    ext ξ
    rw [permWeight_apply, generalVecC_apply, generalVecC_apply]
    have hiff : σ ξ = 0 ↔ ξ = 0 := ⟨fun h => σ.injective (h.trans hσ.symm), fun h => h ▸ hσ⟩
    simp [hiff]
  · rintro rfl
    exact ⟨1, rfl, (permWeight_one _).symm⟩

/-- Membership characterization of `orbitR (generalVecB d h5)`. -/
theorem mem_orbitR_generalVecB_iff (d : ℕ) [NeZero d] (h5 : 5 ≤ d)
    (w : WeightVec d ((d - 1) ^ 2)) :
    w ∈ orbitR (generalVecB d h5) ↔
      ∃ (j : ZMod d) (hj : j ≠ 0), w = generalVecBAt d h5 j hj := by
  rw [mem_orbitR_iff, permRel_iff]
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero (by omega)
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hj : σ.symm 1 ≠ 0 := fun h =>
      h10 ((Equiv.apply_symm_apply σ 1).symm.trans ((congrArg σ h).trans hσ))
    refine ⟨σ.symm 1, hj, ?_⟩
    ext ξ
    rw [permWeight_apply, generalVecB_apply, generalVecBAt_apply]
    have h0 : σ ξ = 0 ↔ ξ = 0 := ⟨fun h => σ.injective (h.trans hσ.symm), fun h => h ▸ hσ⟩
    have h1 : σ ξ = 1 ↔ ξ = σ.symm 1 := (Equiv.eq_symm_apply σ).symm
    simp [h0, h1]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Equiv.swap (1 : ZMod d) j, Equiv.swap_apply_of_ne_of_ne h10.symm hj.symm, ?_⟩
    ext ξ
    rw [permWeight_apply, generalVecB_apply, generalVecBAt_apply]
    have h0 : Equiv.swap (1 : ZMod d) j ξ = 0 ↔ ξ = 0 := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne h10.symm hj.symm]
    have h1 : Equiv.swap (1 : ZMod d) j ξ = 1 ↔ ξ = j := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    simp [h0, h1]

/-- Explicit finset image description of `orbitR (generalVecB d h5)`. -/
theorem orbitR_generalVecB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    orbitR (generalVecB d h5) =
      (Finset.univ.erase (0 : ZMod d)).attach.image
        (fun j => generalVecBAt d h5 j.1 (Finset.ne_of_mem_erase j.2)) := by
  ext w
  rw [mem_orbitR_generalVecB_iff, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩, Finset.mem_attach _ _, rfl⟩
  · rintro ⟨⟨j, hj⟩, _, rfl⟩
    exact ⟨j, Finset.ne_of_mem_erase hj, rfl⟩

/-- The orbit of `generalVecB d h5` has cardinality `d - 1`. -/
theorem card_orbitR_generalVecB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    (orbitR (generalVecB d h5)).card = d - 1 := by
  rw [orbitR_generalVecB, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  · intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
    exact Subtype.ext (generalVecBAt_inj h5 (Finset.ne_of_mem_erase hj₁)
      (Finset.ne_of_mem_erase hj₂) heq)

private theorem multinomial_generalVecA (d : ℕ) [NeZero d] :
    Nat.multinomial Finset.univ (generalVecA d).1 = 1 := by
  have hspec := Nat.multinomial_spec Finset.univ (generalVecA d).1
  have hsum : ∑ i : ZMod d, (generalVecA d).1 i = (d - 1) ^ 2 := (generalVecA d).2
  have hprod : ∏ i : ZMod d, Nat.factorial ((generalVecA d).1 i) =
      Nat.factorial ((d - 1) ^ 2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod d))]
    have hrest : ∏ i ∈ Finset.univ.erase (0 : ZMod d), Nat.factorial ((generalVecA d).1 i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, mul_one, generalVecA_apply]
    simp
  rw [hprod, hsum] at hspec
  have hspec' : Nat.factorial ((d - 1) ^ 2) * Nat.multinomial Finset.univ (generalVecA d).1 =
      Nat.factorial ((d - 1) ^ 2) * 1 := by simpa using hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hspec'

private theorem multinomial_generalVecBAt (d : ℕ) [NeZero d] (h5 : 5 ≤ d)
    (j : ZMod d) (hj : j ≠ 0) :
    Nat.multinomial Finset.univ (generalVecBAt d h5 j hj).1 =
      Nat.multinomial Finset.univ (generalVecB d h5).1 := by
  have hmem : generalVecBAt d h5 j hj ∈ orbitR (generalVecB d h5) :=
    (mem_orbitR_generalVecB_iff d h5 _).mpr ⟨j, hj, rfl⟩
  rw [mem_orbitR_iff, permRel_iff] at hmem
  rcases hmem with ⟨σ, _, heq⟩
  rw [heq, multinomial_permWeight]

private theorem sum_orbitR_generalVecB (d : ℕ) [NeZero d] (h5 : 5 ≤ d)
    (f : WeightVec d ((d - 1) ^ 2) → ℝ) :
    ∑ u ∈ orbitR (generalVecB d h5), f u =
      ∑ j ∈ (Finset.univ.erase (0 : ZMod d)).attach,
        f (generalVecBAt d h5 j.1 (Finset.ne_of_mem_erase j.2)) := by
  rw [orbitR_generalVecB, Finset.sum_image]
  intro ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ heq
  exact Subtype.ext (generalVecBAt_inj h5 (Finset.ne_of_mem_erase hj₁)
    (Finset.ne_of_mem_erase hj₂) heq)

private theorem sum_orbitR_generalVecB_one {d : ℕ} [NeZero d] (h5 : 5 ≤ d)
    (f : WeightVec d ((d - 1) ^ 2) → ℝ) {a : ZMod d} (ha : a ≠ 0) (v₁ v₀ : ℝ)
    (hf : ∀ (j : ZMod d) (hj : j ≠ 0),
      f (generalVecBAt d h5 j hj) = if j = a then v₁ else v₀) :
    ∑ u ∈ orbitR (generalVecB d h5), f u = v₁ + ((d : ℝ) - 2) * v₀ := by
  rw [sum_orbitR_generalVecB]
  have h1 : ∑ j ∈ (Finset.univ.erase (0 : ZMod d)).attach,
      f (generalVecBAt d h5 j.1 (Finset.ne_of_mem_erase j.2)) =
      ∑ j ∈ Finset.univ.erase (0 : ZMod d), (if j = a then v₁ else v₀) := by
    rw [← Finset.sum_attach (Finset.univ.erase (0 : ZMod d)) (fun j => if j = a then v₁ else v₀)]
    exact Finset.sum_congr rfl fun j _ => hf j.1 (Finset.ne_of_mem_erase j.2)
  rw [h1]
  have ha' : a ∈ Finset.univ.erase (0 : ZMod d) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  rw [← Finset.add_sum_erase _ _ ha']
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ (Finset.univ.erase (0 : ZMod d)).erase a, (if j = a then v₁ else v₀) =
      ∑ _j ∈ (Finset.univ.erase (0 : ZMod d)).erase a, v₀ :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem ha',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.sub_sub, Nat.cast_sub (show 2 ≤ d by omega), Nat.cast_ofNat]

private theorem sum_orbitR_generalVecB_two {d : ℕ} [NeZero d] (h5 : 5 ≤ d)
    (f : WeightVec d ((d - 1) ^ 2) → ℝ) {a b : ZMod d} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (v₁ v₂ v₀ : ℝ)
    (hf : ∀ (j : ZMod d) (hj : j ≠ 0),
      f (generalVecBAt d h5 j hj) = if j = a then v₁ else if j = b then v₂ else v₀) :
    ∑ u ∈ orbitR (generalVecB d h5), f u = v₁ + v₂ + ((d : ℝ) - 3) * v₀ := by
  rw [sum_orbitR_generalVecB]
  have h1 : ∑ j ∈ (Finset.univ.erase (0 : ZMod d)).attach,
      f (generalVecBAt d h5 j.1 (Finset.ne_of_mem_erase j.2)) =
      ∑ j ∈ Finset.univ.erase (0 : ZMod d), (if j = a then v₁ else if j = b then v₂ else v₀) := by
    rw [← Finset.sum_attach (Finset.univ.erase (0 : ZMod d))
      (fun j => if j = a then v₁ else if j = b then v₂ else v₀)]
    exact Finset.sum_congr rfl fun j _ => hf j.1 (Finset.ne_of_mem_erase j.2)
  rw [h1]
  have ha' : a ∈ Finset.univ.erase (0 : ZMod d) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  have hb' : b ∈ (Finset.univ.erase (0 : ZMod d)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩
  rw [← Finset.add_sum_erase _ _ ha', ← Finset.add_sum_erase _ _ hb']
  simp only [hab.symm, ↓reduceIte]
  have hrest : ∑ j ∈ ((Finset.univ.erase (0 : ZMod d)).erase a).erase b,
      (if j = a then v₁ else if j = b then v₂ else v₀) =
      ∑ _j ∈ ((Finset.univ.erase (0 : ZMod d)).erase a).erase b, v₀ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [hja, hjb]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (show 3 ≤ d by omega), Nat.cast_ofNat]
  ring

/-! ### Section 3: Closed-form coefficients for Theorem 10 -/

/-- Coefficient `α_a` from `ms.tex:526`. -/
noncomputable def generalCoeffA (d : ℕ) : ℝ :=
  Real.sqrt (((d : ℝ) ^ 3 - 5 * (d : ℝ) ^ 2 + (d : ℝ) - 1) /
    (2 * (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3))

theorem generalCoeffA_def (d : ℕ) :
    generalCoeffA d =
      Real.sqrt (((d : ℝ) ^ 3 - 5 * (d : ℝ) ^ 2 + (d : ℝ) - 1) /
        (2 * (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3)) := by rfl

private theorem general_denom_pos {d : ℕ} (h5 : 5 ≤ d) :
    0 < 2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3) := by
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 3)) (by linarith)

/-- Positivity of `α_a` for `d ≥ 5`. -/
theorem generalCoeffA_pos {d : ℕ} (h5 : 5 ≤ d) : 0 < generalCoeffA d := by
  rw [generalCoeffA_def]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hfac : 2 * (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3 = 2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3) := by ring
  rw [hfac]
  exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (general_denom_pos h5))

/-- Closed form for `α_a²` (`ms.tex:526`) for `d ≥ 5`. -/
theorem generalCoeffA_sq {d : ℕ} (h5 : 5 ≤ d) :
    generalCoeffA d ^ 2 =
      ((d : ℝ) ^ 3 - 5 * (d : ℝ) ^ 2 + (d : ℝ) - 1) /
        (2 * (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3) := by
  rw [generalCoeffA_def]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hfac : 2 * (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3 = 2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3) := by ring
  exact Real.sq_sqrt (div_nonneg (by nlinarith) (hfac ▸ (general_denom_pos h5).le))

private theorem generalCoeffA_sq_factored {d : ℕ} (h5 : 5 ≤ d) :
    generalCoeffA d ^ 2 =
      ((d : ℝ) ^ 3 - 5 * (d : ℝ) ^ 2 + (d : ℝ) - 1) /
        (2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3)) := by
  rw [generalCoeffA_sq h5]
  congr 1
  ring

/-- Coefficient `α_b` from `ms.tex:527`. -/
noncomputable def generalCoeffB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : ℝ :=
  Real.sqrt ((Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ)⁻¹ *
    (((d : ℝ) - 1) * (1 - (d : ℝ) * generalCoeffA d ^ 2) / ((d : ℝ) ^ 2 + (d : ℝ))))

theorem generalCoeffB_def (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalCoeffB d h5 =
      Real.sqrt ((Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ)⁻¹ *
        (((d : ℝ) - 1) * (1 - (d : ℝ) * generalCoeffA d ^ 2) / ((d : ℝ) ^ 2 + (d : ℝ)))) := by rfl

private theorem generalCoeffB_inner_eq {d : ℕ} (h5 : 5 ≤ d) :
    ((d : ℝ) - 1) * (1 - (d : ℝ) * generalCoeffA d ^ 2) / ((d : ℝ) ^ 2 + (d : ℝ)) =
      ((d : ℝ) - 1) ^ 3 / (2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3)) := by
  rw [generalCoeffA_sq_factored h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
  have h2 : (d : ℝ) ^ 2 + (d : ℝ) ≠ 0 := by nlinarith
  field_simp [h0, h3, h2]
  ring

/-- Positivity of `α_b` for `d ≥ 5`. -/
theorem generalCoeffB_pos (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : 0 < generalCoeffB d h5 := by
  rw [generalCoeffB_def, generalCoeffB_inner_eq h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hM : (0 : ℝ) < (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) := by
    exact_mod_cast multinomial_pos (generalVecB d h5)
  exact Real.sqrt_pos.mpr
    (mul_pos (inv_pos.mpr hM) (div_pos (pow_pos (by linarith) 3) (general_denom_pos h5)))

/-- Closed form `M_b α_b² = (d - 1)³ / (2 d³ (d - 3))` for `d ≥ 5`. -/
theorem multinomial_mul_generalCoeffB_sq (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * generalCoeffB d h5 ^ 2 =
      ((d : ℝ) - 1) ^ 3 / (2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3)) := by
  rw [generalCoeffB_def, generalCoeffB_inner_eq h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hM : (0 : ℝ) < (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) := by
    exact_mod_cast multinomial_pos (generalVecB d h5)
  have hnonneg : (0 : ℝ) ≤ (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ)⁻¹ *
      (((d : ℝ) - 1) ^ 3 / (2 * (d : ℝ) ^ 3 * ((d : ℝ) - 3))) :=
    mul_nonneg (inv_nonneg.mpr hM.le)
      (div_nonneg (pow_nonneg (by linarith) 3) (general_denom_pos h5).le)
  rw [Real.sq_sqrt hnonneg, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

/-- Repaired coefficient `α_c` restoring unit normalization of `|0̄⟩` (`ms.tex:528` erratum). -/
noncomputable def generalCoeffC (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : ℝ :=
  Real.sqrt ((Nat.multinomial Finset.univ (generalVecC d).1 : ℝ)⁻¹ *
    (1 - generalCoeffA d ^ 2 -
      ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) *
        generalCoeffB d h5 ^ 2))

theorem generalCoeffC_def (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalCoeffC d h5 =
      Real.sqrt ((Nat.multinomial Finset.univ (generalVecC d).1 : ℝ)⁻¹ *
        (1 - generalCoeffA d ^ 2 -
          ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) *
            generalCoeffB d h5 ^ 2)) := by rfl

private theorem generalCoeffC_inner_eq (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    1 - generalCoeffA d ^ 2 -
      ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) *
        generalCoeffB d h5 ^ 2 =
      ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) := by
  rw [mul_assoc, multinomial_mul_generalCoeffB_sq d h5, generalCoeffA_sq_factored h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h0, h3]
  ring

/-- Positivity of repaired `α_c` for `d ≥ 5`. -/
theorem generalCoeffC_pos (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : 0 < generalCoeffC d h5 := by
  rw [generalCoeffC_def, generalCoeffC_inner_eq d h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hM : (0 : ℝ) < (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) := by
    exact_mod_cast multinomial_pos (generalVecC d)
  exact Real.sqrt_pos.mpr
    (mul_pos (inv_pos.mpr hM) (div_pos (by nlinarith) (by positivity)))

/-- Closed form `M_c α_c² = (d² - 1) / (2 d²)` for `d ≥ 5`. -/
theorem multinomial_mul_generalCoeffC_sq (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * generalCoeffC d h5 ^ 2 =
      ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) := by
  rw [generalCoeffC_def, generalCoeffC_inner_eq d h5]
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hM : (0 : ℝ) < (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) := by
    exact_mod_cast multinomial_pos (generalVecC d)
  have hnonneg : (0 : ℝ) ≤ (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ)⁻¹ *
      (((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2)) :=
    mul_nonneg (inv_nonneg.mpr hM.le) (div_nonneg (by nlinarith) (by positivity))
  rw [Real.sq_sqrt hnonneg, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

/-! ### Section 4: Logical codeword, `generalQECC`, DPI, and sparsity -/

private noncomputable def generalSupp (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    Finset (WeightVec d ((d - 1) ^ 2)) :=
  insert (generalVecA d) (insert (generalVecC d) (orbitR (generalVecB d h5)))

private theorem generalVecA_notMem_insert_C_orbitB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalVecA d ∉ insert (generalVecC d) (orbitR (generalVecB d h5)) := by
  simp only [Finset.mem_insert, mem_orbitR_generalVecB_iff, not_or, not_exists]
  exact ⟨generalVecA_ne_generalVecC h5, fun j hj => generalVecA_ne_generalVecBAt h5 j hj⟩

private theorem generalVecC_notMem_orbitB (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalVecC d ∉ orbitR (generalVecB d h5) := by
  simp only [mem_orbitR_generalVecB_iff, not_exists]
  exact fun j hj => generalVecC_ne_generalVecBAt h5 j hj

private noncomputable def generalDpiComb (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (a b c : ℝ) :
    symSpace d ((d - 1) ^ 2) :=
  (a : ℂ) • dpiVec (generalVecA d) +
  (b : ℂ) • dpiVec (generalVecB d h5) +
  (c : ℂ) • dpiVec (generalVecC d)

private noncomputable def generalUnitCoeff (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (a b c : ℝ)
    (u : WeightVec d ((d - 1) ^ 2)) : ℂ :=
  if u = generalVecA d then (a : ℂ)
  else if u = generalVecC d then
    (c : ℂ) * (Real.sqrt (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) : ℂ)
  else
    (b : ℂ) * (Real.sqrt (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) : ℂ)

private theorem generalDpiComb_eq_sum_symUnitVec (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (a b c : ℝ) :
    generalDpiComb d h5 a b c =
      ∑ u ∈ generalSupp d h5, generalUnitCoeff d h5 a b c u • symUnitVec u := by
  unfold generalDpiComb generalSupp
  rw [Finset.sum_insert (generalVecA_notMem_insert_C_orbitB d h5),
    Finset.sum_insert (generalVecC_notMem_orbitB d h5)]
  have hA : (a : ℂ) • dpiVec (generalVecA d) =
      generalUnitCoeff d h5 a b c (generalVecA d) • symUnitVec (generalVecA d) := by
    rw [dpiVec_def, orbitR_generalVecA, Finset.sum_singleton, symBasisVec_eq_smul_symUnitVec,
      multinomial_generalVecA]
    simp [generalUnitCoeff]
  have hC : (c : ℂ) • dpiVec (generalVecC d) =
      generalUnitCoeff d h5 a b c (generalVecC d) • symUnitVec (generalVecC d) := by
    rw [dpiVec_def, orbitR_generalVecC, Finset.sum_singleton, symBasisVec_eq_smul_symUnitVec,
      smul_smul]
    simp [generalUnitCoeff, (generalVecA_ne_generalVecC h5).symm]
  have hB : (b : ℂ) • dpiVec (generalVecB d h5) =
      ∑ u ∈ orbitR (generalVecB d h5), generalUnitCoeff d h5 a b c u • symUnitVec u := by
    rw [dpiVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases (mem_orbitR_generalVecB_iff d h5 u).mp hu with ⟨j, hj, rfl⟩
    rw [symBasisVec_eq_smul_symUnitVec, smul_smul, multinomial_generalVecBAt d h5 j hj]
    simp [generalUnitCoeff, (generalVecA_ne_generalVecBAt h5 j hj).symm,
      (generalVecC_ne_generalVecBAt h5 j hj).symm]
  rw [hA, hB, hC]
  abel

private theorem norm_generalDpiComb_sq (d : ℕ) [NeZero d] (h5 : 5 ≤ d) (a b c : ℝ) :
    ‖generalDpiComb d h5 a b c‖ ^ 2 =
      a ^ 2 +
      ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * b ^ 2 +
      (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * c ^ 2 := by
  rw [generalDpiComb_eq_sum_symUnitVec, norm_sum_symUnitVec_sq]
  unfold generalSupp
  rw [Finset.sum_insert (generalVecA_notMem_insert_C_orbitB d h5),
    Finset.sum_insert (generalVecC_notMem_orbitB d h5)]
  have hA : Complex.normSq (generalUnitCoeff d h5 a b c (generalVecA d)) = a ^ 2 := by
    simp [generalUnitCoeff, Complex.normSq_ofReal, sq]
  have hC : Complex.normSq (generalUnitCoeff d h5 a b c (generalVecC d)) =
      (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * c ^ 2 := by
    have hM : (0 : ℝ) ≤ (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) := Nat.cast_nonneg _
    simp only [generalUnitCoeff, (generalVecA_ne_generalVecC h5).symm, ↓reduceIte,
      map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hM]
    ring
  have hB : ∑ u ∈ orbitR (generalVecB d h5), Complex.normSq (generalUnitCoeff d h5 a b c u) =
      ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * b ^ 2 := by
    have hM : (0 : ℝ) ≤ (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) := Nat.cast_nonneg _
    have hterm : ∀ u ∈ orbitR (generalVecB d h5),
        Complex.normSq (generalUnitCoeff d h5 a b c u) =
          (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * b ^ 2 := by
      intro u hu
      rcases (mem_orbitR_generalVecB_iff d h5 u).mp hu with ⟨j, hj, rfl⟩
      simp only [generalUnitCoeff, (generalVecA_ne_generalVecBAt h5 j hj).symm,
        (generalVecC_ne_generalVecBAt h5 j hj).symm, ↓reduceIte, map_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt hM]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_orbitR_generalVecB d h5, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    ring
  rw [hA, hC, hB]
  ring

/-- Logical `|0̄⟩` codeword of Theorem 10 (`ms.tex:522`) using the repaired `α_c`. -/
noncomputable def generalKetZero (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : symSpace d ((d - 1) ^ 2) :=
  generalDpiComb d h5 (generalCoeffA d) (generalCoeffB d h5) (generalCoeffC d h5)

theorem generalKetZero_def (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    generalKetZero d h5 =
      (generalCoeffA d : ℂ) • dpiVec (generalVecA d) +
      (generalCoeffB d h5 : ℂ) • dpiVec (generalVecB d h5) +
      (generalCoeffC d h5 : ℂ) • dpiVec (generalVecC d) := by rfl

/-- `generalKetZero d h5` has unit norm for every `d ≥ 5`. -/
theorem generalKetZero_norm (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    ‖generalKetZero d h5‖ = 1 := by
  have hsq : ‖generalKetZero d h5‖ ^ 2 = 1 := by
    rw [generalKetZero, norm_generalDpiComb_sq, mul_assoc ((d : ℝ) - 1),
      multinomial_mul_generalCoeffB_sq d h5, multinomial_mul_generalCoeffC_sq d h5,
      generalCoeffA_sq_factored h5]
    have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
    have h0 : (d : ℝ) ≠ 0 := by linarith
    have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
    field_simp [h0, h3]
    ring
  nlinarith [norm_nonneg (generalKetZero d h5)]

/-- `generalKetZero d h5` is a `+1`-eigenstate of `opZ` for every odd `d ≥ 5`. -/
theorem generalKetZero_opZ (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    opZ d ((d - 1) ^ 2) (generalKetZero d h5) = generalKetZero d h5 := by
  rw [generalKetZero, generalDpiComb_eq_sum_symUnitVec]
  refine opZ_sum_symUnitVec_eq_self _ _ fun u hu => ?_
  simp only [generalSupp, Finset.mem_insert, mem_orbitR_generalVecB_iff] at hu
  rcases hu with rfl | rfl | ⟨j, hj, rfl⟩
  · exact (mem_Wset_iff.mp (generalVecA_mem_Wset d)).2
  · exact (mem_Wset_iff.mp (generalVecC_mem_Wset hd)).2
  · exact (mem_Wset_iff.mp (generalVecBAt_mem_Wset d h5 j hj)).2

/-- The general error-correcting SDPI qudit code `QuditSpace d →ₗᵢ[ℂ] symSpace d ((d - 1)²)` of
Theorem 10 (`ms.tex:517–530`) for odd `d ≥ 5`. -/
noncomputable def generalQECC (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    QuditSpace d →ₗᵢ[ℂ] symSpace d ((d - 1) ^ 2) :=
  mkCodeFromZero (coprime_sq_sub_one d) (generalKetZero d h5)
    (generalKetZero_norm d h5) (generalKetZero_opZ d hd h5)

theorem generalQECC_apply_zero (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    generalQECC d hd h5 (logicalKet 0) = generalKetZero d h5 := by
  rw [generalQECC, mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self]

/-- `generalQECC d hd h5` is a Heisenberg–Weyl covariant qudit code. -/
theorem generalQECC_isQuditCode (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    IsQuditCode (generalQECC d hd h5) :=
  mkCodeFromZero_isQuditCode (coprime_sq_sub_one d) _ _ _

/-- `generalQECC d hd h5` is a DPI code. -/
theorem generalQECC_isDPI (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    IsDPI (generalQECC d hd h5) := by
  rw [isDPI_iff_codeWord_zero_mem_dsymSpace (generalQECC_isQuditCode d hd h5),
    generalQECC_apply_zero, generalKetZero_def, dsymSpace_def]
  have hmem : ∀ w ∈ Wset d ((d - 1) ^ 2),
      dpiVec w ∈ Submodule.span ℂ (dpiVec '' Vset d ((d - 1) ^ 2)) :=
    fun w hw => Submodule.subset_span ⟨w, (mem_Wset_iff.mp hw).1, rfl⟩
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem _ (generalVecA_mem_Wset d)))
    (Submodule.smul_mem _ _ (hmem _ (generalVecB_mem_Wset d h5))))
    (Submodule.smul_mem _ _ (hmem _ (generalVecC_mem_Wset hd)))

private theorem symSupport_generalKetZero_subset (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    symSupport (generalKetZero d h5) ⊆ (generalSupp d h5 : Set (WeightVec d ((d - 1) ^ 2))) := by
  intro u hu
  rw [generalKetZero, generalDpiComb_eq_sum_symUnitVec, mem_symSupport_sum_symUnitVec_iff] at hu
  exact hu.1

private theorem l1Dist_ge_single {d N : ℕ} [NeZero d] (u v : WeightVec d N) (ξ : ZMod d) :
    Int.natAbs ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) ≤ l1Dist u v := by
  rw [l1Dist_def]
  exact Finset.single_le_sum (f := fun x : ZMod d => Int.natAbs ((u.1 x : ℤ) - (v.1 x : ℤ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ξ)

private theorem l1Dist_ge_pair {d N : ℕ} [NeZero d] (u v : WeightVec d N) {ξ₁ ξ₂ : ZMod d}
    (hne : ξ₁ ≠ ξ₂) :
    Int.natAbs ((u.1 ξ₁ : ℤ) - (v.1 ξ₁ : ℤ)) + Int.natAbs ((u.1 ξ₂ : ℤ) - (v.1 ξ₂ : ℤ)) ≤
      l1Dist u v := by
  rw [l1Dist_def]
  have hpair := Finset.sum_le_sum_of_subset
    (f := fun x : ZMod d => Int.natAbs ((u.1 x : ℤ) - (v.1 x : ℤ)))
    (Finset.subset_univ ({ξ₁, ξ₂} : Finset (ZMod d)))
  rwa [Finset.sum_pair hne] at hpair

private theorem general_nat_gaps {d : ℕ} (h5 : 5 ≤ d) :
    16 ≤ (d - 1) ^ 2 ∧
    d + 1 + 5 ≤ (d - 1) ^ 2 ∧
    d * (d - 3) + 5 ≤ (d - 1) ^ 2 ∧
    (d - 1) + 5 ≤ (d - 1) ^ 2 ∧
    (d - 1) + 5 ≤ d * (d - 3) ∧
    (d + 1) + 4 ≤ d * (d - 3) := by
  have h1 : 4 ≤ d - 1 := by omega
  have h3 : 2 ≤ d - 3 := by omega
  have hsq : (d - 1) ^ 2 = (d + 1) + d * (d - 3) := by
    zify [show 1 ≤ d by omega, show 3 ≤ d by omega]; ring
  have hbd : 10 ≤ d * (d - 3) := by nlinarith
  have hgap1 : d + 5 ≤ d * (d - 3) := by
    zify [show 3 ≤ d by omega]; nlinarith
  refine ⟨by nlinarith, by omega, by omega, by nlinarith, by omega, by omega⟩

private theorem l1Dist_A_shift_B {d : ℕ} [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0)
    (δ : ZMod d) :
    4 < l1Dist (generalVecA d) (shiftWeight (generalVecBAt d h5 j hj) δ) := by
  obtain ⟨h16, hAB1, hAB2, _, _, _⟩ := general_nat_gaps h5
  have hle := l1Dist_ge_single (generalVecA d) (shiftWeight (generalVecBAt d h5 j hj) δ) 0
  simp only [generalVecA_apply, shiftWeight_apply, generalVecBAt_apply, ↓reduceIte] at hle
  split_ifs at hle <;> omega

private theorem l1Dist_A_shift_C {d : ℕ} [NeZero d] (h5 : 5 ≤ d) (δ : ZMod d) :
    4 < l1Dist (generalVecA d) (shiftWeight (generalVecC d) δ) := by
  obtain ⟨h16, _, _, hAC, _, _⟩ := general_nat_gaps h5
  have hle := l1Dist_ge_single (generalVecA d) (shiftWeight (generalVecC d) δ) 0
  simp only [generalVecA_apply, shiftWeight_apply, generalVecC_apply, ↓reduceIte] at hle
  split_ifs at hle <;> omega

private theorem l1Dist_C_shift_B {d : ℕ} [NeZero d] (h5 : 5 ≤ d) (j : ZMod d) (hj : j ≠ 0)
    (δ : ZMod d) :
    4 < l1Dist (generalVecC d) (shiftWeight (generalVecBAt d h5 j hj) δ) := by
  obtain ⟨_, _, _, _, hCB, _⟩ := general_nat_gaps h5
  have hle := l1Dist_ge_single (generalVecC d) (shiftWeight (generalVecBAt d h5 j hj) δ) (j + δ)
  simp only [generalVecC_apply, shiftWeight_apply, add_sub_cancel_right, generalVecBAt_apply,
    hj, ↓reduceIte] at hle
  split_ifs at hle <;> omega

private theorem l1Dist_B_shift_B {d : ℕ} [NeZero d] (h5 : 5 ≤ d) {j₁ j₂ : ZMod d}
    (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) (δ : ZMod d)
    (hcond : generalVecBAt d h5 j₁ hj₁ ≠ generalVecBAt d h5 j₂ hj₂ ∨ δ ≠ 0) :
    4 < l1Dist (generalVecBAt d h5 j₁ hj₁) (shiftWeight (generalVecBAt d h5 j₂ hj₂) δ) := by
  obtain ⟨_, _, _, _, _, hBB⟩ := general_nat_gaps h5
  by_cases hδ : δ = 0
  · subst hδ
    have hjne : j₁ ≠ j₂ := by
      intro heq; subst heq; exact (hcond.resolve_right (fun h => h rfl)) rfl
    rw [shiftWeight_zero]
    have hle := l1Dist_ge_single (generalVecBAt d h5 j₁ hj₁)
      (generalVecBAt d h5 j₂ hj₂) j₁
    simp only [generalVecBAt_apply, hj₁, hjne, ↓reduceIte] at hle
    omega
  · by_cases hneg : -δ = j₂
    · have hle := l1Dist_ge_pair (generalVecBAt d h5 j₁ hj₁)
        (shiftWeight (generalVecBAt d h5 j₂ hj₂) δ) (Ne.symm hδ)
      simp only [shiftWeight_apply, zero_sub, sub_self, hneg, generalVecBAt_apply,
        hj₂, hδ, ↓reduceIte] at hle
      split_ifs at hle <;> omega
    · have hle := l1Dist_ge_single (generalVecBAt d h5 j₁ hj₁)
        (shiftWeight (generalVecBAt d h5 j₂ hj₂) δ) 0
      simp only [shiftWeight_apply, zero_sub, generalVecBAt_apply, neg_ne_zero.mpr hδ, hneg,
        ↓reduceIte] at hle
      omega

/-- `generalQECC d hd h5` is sparse (`IsSparse`). -/
theorem generalQECC_isSparse (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    IsSparse (generalQECC d hd h5) := by
  rw [isSparse_iff]
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [generalQECC_apply_zero] at hu
    have hmem := symSupport_generalKetZero_subset d h5 hu
    simp only [Finset.mem_coe, generalSupp, Finset.mem_insert, mem_orbitR_generalVecB_iff] at hmem
    rcases hmem with rfl | rfl | ⟨j, hj, rfl⟩
    · exact (mem_Wset_iff.mp (generalVecA_mem_Wset d)).2
    · exact (mem_Wset_iff.mp (generalVecC_mem_Wset hd)).2
    · exact (mem_Wset_iff.mp (generalVecBAt_mem_Wset d h5 j hj)).2
  · intro u hu v hv δ hcond
    rw [generalQECC_apply_zero] at hu hv
    have hu' := symSupport_generalKetZero_subset d h5 hu
    have hv' := symSupport_generalKetZero_subset d h5 hv
    simp only [Finset.mem_coe, generalSupp, Finset.mem_insert, mem_orbitR_generalVecB_iff]
      at hu' hv'
    rcases hu' with rfl | rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hv' with rfl | rfl | ⟨j₂, hj₂, rfl⟩
    · have hδ : δ ≠ 0 := hcond.resolve_left (fun h => h rfl)
      obtain ⟨h16, _, _, _, _, _⟩ := general_nat_gaps h5
      have hle := l1Dist_ge_single (generalVecA d) (shiftWeight (generalVecA d) δ) 0
      simp only [generalVecA_apply, shiftWeight_apply, zero_sub, neg_ne_zero.mpr hδ,
        ↓reduceIte] at hle
      omega
    · exact l1Dist_A_shift_C h5 δ
    · exact l1Dist_A_shift_B h5 j₂ hj₂ δ
    · rw [l1Dist_comm, l1Dist_shiftWeight_left]
      exact l1Dist_A_shift_C h5 (-δ)
    · have hδ : δ ≠ 0 := hcond.resolve_left (fun h => h rfl)
      have hle := l1Dist_ge_pair (generalVecC d) (shiftWeight (generalVecC d) δ) (Ne.symm hδ)
      simp only [shiftWeight_apply, zero_sub, sub_self, generalVecC_apply,
        neg_ne_zero.mpr hδ, hδ, ↓reduceIte] at hle
      omega
    · exact l1Dist_C_shift_B h5 j₂ hj₂ δ
    · rw [l1Dist_comm, l1Dist_shiftWeight_left]
      exact l1Dist_A_shift_B h5 j₁ hj₁ (-δ)
    · rw [l1Dist_comm, l1Dist_shiftWeight_left]
      exact l1Dist_C_shift_B h5 j₁ hj₁ (-δ)
    · exact l1Dist_B_shift_B h5 hj₁ hj₂ δ hcond

/-- `generalQECC d hd h5` is an SDPI code. -/
theorem generalQECC_isSDPI (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    IsSDPI (generalQECC d hd h5) :=
  (isSDPI_iff _).mpr ⟨generalQECC_isSparse d hd h5, generalQECC_isDPI d hd h5⟩

/-! ### Section 5: Verification of `(QF1)`, `(QF2)`, `(QF3)` and Theorem 10 -/

private theorem codeWeight_generalQECC_A (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    codeWeight (generalQECC d hd h5) (generalVecA d) = generalCoeffA d ^ 2 := by
  have hnotB : generalVecA d ∉ orbitR (generalVecB d h5) := by
    rw [mem_orbitR_generalVecB_iff]
    rintro ⟨j, hj, heq⟩
    exact generalVecA_ne_generalVecBAt h5 j hj heq
  rw [codeWeight_def, generalQECC_apply_zero, generalKetZero_def, map_add, map_add, map_smul,
    map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, symBasis_repr_dpiVec, symBasis_repr_dpiVec,
    symBasis_repr_dpiVec, orbitR_generalVecA, orbitR_generalVecC, multinomial_generalVecA]
  simp [hnotB, generalVecA_ne_generalVecC h5, Complex.normSq_ofReal, sq]

private theorem codeWeight_generalQECC_C (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    codeWeight (generalQECC d hd h5) (generalVecC d) =
      (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * generalCoeffC d h5 ^ 2 := by
  rw [codeWeight_def, generalQECC_apply_zero, generalKetZero_def, map_add, map_add, map_smul,
    map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, symBasis_repr_dpiVec, symBasis_repr_dpiVec,
    symBasis_repr_dpiVec, orbitR_generalVecA, orbitR_generalVecC]
  simp [(generalVecA_ne_generalVecC h5).symm, generalVecC_notMem_orbitB d h5,
    Complex.normSq_ofReal, sq, mul_comm]

private theorem codeWeight_generalQECC_BAt (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d)
    (j : ZMod d) (hj : j ≠ 0) :
    codeWeight (generalQECC d hd h5) (generalVecBAt d h5 j hj) =
      (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * generalCoeffB d h5 ^ 2 := by
  have hmemB : generalVecBAt d h5 j hj ∈ orbitR (generalVecB d h5) :=
    (mem_orbitR_generalVecB_iff d h5 _).mpr ⟨j, hj, rfl⟩
  rw [codeWeight_def, generalQECC_apply_zero, generalKetZero_def, map_add, map_add, map_smul,
    map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, symBasis_repr_dpiVec, symBasis_repr_dpiVec,
    symBasis_repr_dpiVec, orbitR_generalVecA, orbitR_generalVecC,
    multinomial_generalVecBAt d h5 j hj]
  simp [(generalVecA_ne_generalVecBAt h5 j hj).symm, (generalVecC_ne_generalVecBAt h5 j hj).symm,
    hmemB, Complex.normSq_ofReal, sq, mul_comm]

private theorem sum_codeWeight_generalQECC_mul (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d)
    (f : WeightVec d ((d - 1) ^ 2) → ℝ) :
    ∑ u : WeightVec d ((d - 1) ^ 2), codeWeight (generalQECC d hd h5) u * f u =
      generalCoeffA d ^ 2 * f (generalVecA d) +
      ((Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * generalCoeffB d h5 ^ 2) *
        (∑ u ∈ orbitR (generalVecB d h5), f u) +
      ((Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * generalCoeffC d h5 ^ 2) *
        f (generalVecC d) := by
  have hsub : ∑ u : WeightVec d ((d - 1) ^ 2), codeWeight (generalQECC d hd h5) u * f u =
      ∑ u ∈ generalSupp d h5, codeWeight (generalQECC d hd h5) u * f u := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_).symm
    have hns : u ∉ symSupport (generalQECC d hd h5 (logicalKet 0)) := fun hmem => by
      rw [generalQECC_apply_zero] at hmem
      exact hnot (symSupport_generalKetZero_subset d h5 hmem)
    have h0 : codeWeight (generalQECC d hd h5) u = 0 := by
      have hge := codeWeight_nonneg (generalQECC d hd h5) u
      have hnpos : ¬ 0 < codeWeight (generalQECC d hd h5) u := by rwa [codeWeight_pos_iff]
      linarith
    rw [h0, zero_mul]
  rw [hsub]
  unfold generalSupp
  rw [Finset.sum_insert (generalVecA_notMem_insert_C_orbitB d h5),
    Finset.sum_insert (generalVecC_notMem_orbitB d h5),
    codeWeight_generalQECC_A, codeWeight_generalQECC_C]
  have hB : ∑ u ∈ orbitR (generalVecB d h5), codeWeight (generalQECC d hd h5) u * f u =
      ((Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) * generalCoeffB d h5 ^ 2) *
        (∑ u ∈ orbitR (generalVecB d h5), f u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases (mem_orbitR_generalVecB_iff d h5 u).mp hu with ⟨j, hj, rfl⟩
    rw [codeWeight_generalQECC_BAt d hd h5 j hj]
  rw [hB]
  ring

/-- Quadratic form `(QF1)` holds for `generalQECC d hd h5`. -/
theorem generalQECC_qf1 (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    QF1 (generalQECC d hd h5) := by
  rw [qf1_iff, inner_codeWord_opD (generalQECC_isQuditCode d hd h5), Complex.ofReal_eq_zero]
  have h1 : ((d - 1 : ℕ) : ZMod d) = -1 := zmod_sub_one_eq_neg_one d
  have h2 : ((d - 2 : ℕ) : ZMod d) = -2 := zmod_sub_two_eq_neg_two (by omega)
  have hidx1 : ((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d) = -1 := by rw [h1, h2]; ring
  have hidx2 : ((d - 2 : ℕ) : ZMod d) + 1 - ((d - 1 : ℕ) : ZMod d) = 0 := by rw [h1, h2]; ring
  simp_rw [hidx1, hidx2]
  rw [sum_codeWeight_generalQECC_mul d hd h5]
  have hneg1 : (-1 : ZMod d) ≠ 0 := zmod_neg_one_ne_zero (by omega)
  have hA : ((generalVecA d).1 (-1) : ℝ) - ((generalVecA d).1 0 : ℝ) = -((d : ℝ) - 1) ^ 2 := by
    simp [hneg1, Nat.cast_sub (show 1 ≤ d by omega)]
  have hC : ((generalVecC d).1 (-1) : ℝ) - ((generalVecC d).1 0 : ℝ) = (d : ℝ) - 1 := by
    simp [hneg1, Nat.cast_sub (show 1 ≤ d by omega)]
  have hB : ∑ u ∈ orbitR (generalVecB d h5), ((u.1 (-1) : ℝ) - (u.1 0 : ℝ)) =
      -(3 * (d : ℝ) - 1) := by
    rw [sum_orbitR_generalVecB_one h5 (fun u => (u.1 (-1) : ℝ) - (u.1 0 : ℝ)) hneg1
      ((d : ℝ) * ((d : ℝ) - 3) - ((d : ℝ) + 1)) (-((d : ℝ) + 1)) (fun j _ => by
        simp only [generalVecBAt_apply, hneg1, ↓reduceIte]
        by_cases hjeq : j = -1
        · subst hjeq; simp only [↓reduceIte]; push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
        · simp only [Ne.symm hjeq, hjeq, ↓reduceIte]; push_cast; ring)]
    ring
  rw [hA, hB, hC, generalCoeffA_sq_factored h5, multinomial_mul_generalCoeffB_sq d h5,
    multinomial_mul_generalCoeffC_sq d h5]
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h0, h3]
  ring

/-- Quadratic form `(QF2)` holds for `generalQECC d hd h5`. -/
theorem generalQECC_qf2 (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    QF2 (generalQECC d hd h5) := by
  rw [qf2_iff, inner_opD_opD_codeWord (generalQECC_isQuditCode d hd h5),
    inner_opD_opD_codeWord (generalQECC_isQuditCode d hd h5)]
  congr 1
  have h1 : ((d - 1 : ℕ) : ZMod d) = -1 := zmod_sub_one_eq_neg_one d
  have h2 : ((d - 2 : ℕ) : ZMod d) = -2 := zmod_sub_two_eq_neg_two (by omega)
  have ha1 : ((d - 2 : ℕ) : ZMod d) - 0 = -2 := by rw [h2, sub_zero]
  have ha2 : ((d - 2 : ℕ) : ZMod d) + 1 - 0 = -1 := by rw [h2]; ring
  have hb1 : ((d - 2 : ℕ) : ZMod d) - ((d - 1 : ℕ) : ZMod d) = -1 := by rw [h1, h2]; ring
  have hb2 : ((d - 2 : ℕ) : ZMod d) + 1 - ((d - 1 : ℕ) : ZMod d) = 0 := by rw [h1, h2]; ring
  simp_rw [ha1, ha2, hb1, hb2]
  rw [sum_codeWeight_generalQECC_mul d hd h5, sum_codeWeight_generalQECC_mul d hd h5]
  have hneg1 : (-1 : ZMod d) ≠ 0 := zmod_neg_one_ne_zero (by omega)
  have hneg2 : (-2 : ZMod d) ≠ 0 := zmod_neg_two_ne_zero (by omega)
  have hne12 : (-1 : ZMod d) ≠ -2 := (zmod_neg_two_ne_neg_one (by omega)).symm
  have hA1 : (((generalVecA d).1 (-2) : ℝ) - ((generalVecA d).1 (-1) : ℝ)) *
      (((generalVecA d).1 (-2) : ℝ) - ((generalVecA d).1 (-1) : ℝ)) = 0 := by
    simp [hneg1, hneg2]
  have hA2 : (((generalVecA d).1 (-1) : ℝ) - ((generalVecA d).1 0 : ℝ)) *
      (((generalVecA d).1 (-1) : ℝ) - ((generalVecA d).1 0 : ℝ)) = ((d : ℝ) - 1) ^ 4 := by
    simp only [generalVecA_apply, hneg1, ↓reduceIte, Nat.cast_zero, zero_sub, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    ring
  have hC1 : (((generalVecC d).1 (-2) : ℝ) - ((generalVecC d).1 (-1) : ℝ)) *
      (((generalVecC d).1 (-2) : ℝ) - ((generalVecC d).1 (-1) : ℝ)) = 0 := by
    simp [hneg1, hneg2]
  have hC2 : (((generalVecC d).1 (-1) : ℝ) - ((generalVecC d).1 0 : ℝ)) *
      (((generalVecC d).1 (-1) : ℝ) - ((generalVecC d).1 0 : ℝ)) = ((d : ℝ) - 1) ^ 2 := by
    simp only [generalVecC_apply, hneg1, ↓reduceIte, Nat.cast_zero, sub_zero,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    ring
  have hB1 : ∑ u ∈ orbitR (generalVecB d h5),
      (((u.1 (-2) : ℝ) - (u.1 (-1) : ℝ)) * ((u.1 (-2) : ℝ) - (u.1 (-1) : ℝ))) =
      2 * ((d : ℝ) * ((d : ℝ) - 3)) ^ 2 := by
    rw [sum_orbitR_generalVecB_two h5
      (fun u => ((u.1 (-2) : ℝ) - (u.1 (-1) : ℝ)) * ((u.1 (-2) : ℝ) - (u.1 (-1) : ℝ)))
      hneg1 hneg2 hne12 (((d : ℝ) * ((d : ℝ) - 3)) ^ 2) (((d : ℝ) * ((d : ℝ) - 3)) ^ 2) 0
      (fun j _ => by
        simp only [generalVecBAt_apply, hneg2, hneg1, ↓reduceIte]
        by_cases hj1 : j = -1
        · subst hj1; simp only [hne12.symm, ↓reduceIte]
          push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
        · by_cases hj2 : j = -2
          · subst hj2; simp only [hj1, Ne.symm hj1, ↓reduceIte]
            push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
          · simp [hj1, Ne.symm hj1, hj2, Ne.symm hj2])]
    ring
  have hB2 : ∑ u ∈ orbitR (generalVecB d h5),
      (((u.1 (-1) : ℝ) - (u.1 0 : ℝ)) * ((u.1 (-1) : ℝ) - (u.1 0 : ℝ))) =
      ((d : ℝ) * ((d : ℝ) - 3) - ((d : ℝ) + 1)) ^ 2 + ((d : ℝ) - 2) * ((d : ℝ) + 1) ^ 2 := by
    rw [sum_orbitR_generalVecB_one h5
      (fun u => ((u.1 (-1) : ℝ) - (u.1 0 : ℝ)) * ((u.1 (-1) : ℝ) - (u.1 0 : ℝ))) hneg1
      (((d : ℝ) * ((d : ℝ) - 3) - ((d : ℝ) + 1)) ^ 2) (((d : ℝ) + 1) ^ 2) (fun j _ => by
        simp only [generalVecBAt_apply, hneg1, ↓reduceIte]
        by_cases hj1 : j = -1
        · subst hj1; simp only [↓reduceIte]; push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
        · simp only [hj1, Ne.symm hj1, ↓reduceIte]; push_cast; ring)]
  rw [hA1, hA2, hC1, hC2, hB1, hB2, generalCoeffA_sq_factored h5,
    multinomial_mul_generalCoeffB_sq d h5, multinomial_mul_generalCoeffC_sq d h5]
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h0, h3]
  ring

/-- Quadratic form `(QF3)` holds for `generalQECC d hd h5`. -/
theorem generalQECC_qf3 (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    QF3 (generalQECC d hd h5) := by
  have h01 : (0 : ZMod d) ≠ 1 := (zmod_one_ne_zero (by omega)).symm
  have h10 : (1 : ZMod d) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20 : (2 : ZMod d) ≠ 0 := zmod_two_ne_zero (by omega)
  have h12 : (1 : ZMod d) ≠ 2 := (zmod_two_ne_one (by omega)).symm
  have evalOpS : ∀ k : ZMod d,
      ⟪opS (0 : ZMod d) 1 (generalQECC d hd h5 (logicalKet k)),
        opS (0 : ZMod d) 1 (generalQECC d hd h5 (logicalKet k))⟫_ℂ =
        ((∑ u : WeightVec d ((d - 1) ^ 2), codeWeight (generalQECC d hd h5) u *
          (2 * (u.1 (-k) : ℝ) * (u.1 (1 - k) : ℝ) + (u.1 (-k) : ℝ) +
            (u.1 (1 - k) : ℝ)) : ℝ) : ℂ) := by
    intro k
    have hsp := inner_flipOp_flipOp_codeWord_of_sparse (generalQECC_isQuditCode d hd h5)
      (generalQECC_isSparse d hd h5) .sym .sym h01 h01 k
    simp only [flipOp_sym, inner_opS_opS_symUnitVec_self h01, shiftWeight_apply, zero_sub] at hsp
    rw [hsp]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [qf3_iff, evalOpS 0, evalOpS ((d - 1 : ℕ) : ZMod d)]
  congr 1
  have hneg : -((d - 1 : ℕ) : ZMod d) = 1 := by rw [zmod_sub_one_eq_neg_one]; ring
  have hsub : (1 : ZMod d) - ((d - 1 : ℕ) : ZMod d) = 2 := by rw [zmod_sub_one_eq_neg_one]; ring
  simp_rw [neg_zero, sub_zero, hneg, hsub]
  rw [sum_codeWeight_generalQECC_mul d hd h5, sum_codeWeight_generalQECC_mul d hd h5]
  have hA0 : 2 * ((generalVecA d).1 0 : ℝ) * ((generalVecA d).1 1 : ℝ) +
      ((generalVecA d).1 0 : ℝ) + ((generalVecA d).1 1 : ℝ) = ((d : ℝ) - 1) ^ 2 := by
    simp [h10, Nat.cast_sub (show 1 ≤ d by omega)]
  have hA1 : 2 * ((generalVecA d).1 1 : ℝ) * ((generalVecA d).1 2 : ℝ) +
      ((generalVecA d).1 1 : ℝ) + ((generalVecA d).1 2 : ℝ) = 0 := by
    simp [h10, h20]
  have hC0 : 2 * ((generalVecC d).1 0 : ℝ) * ((generalVecC d).1 1 : ℝ) +
      ((generalVecC d).1 0 : ℝ) + ((generalVecC d).1 1 : ℝ) = (d : ℝ) - 1 := by
    simp [h10, Nat.cast_sub (show 1 ≤ d by omega)]
  have hC1 : 2 * ((generalVecC d).1 1 : ℝ) * ((generalVecC d).1 2 : ℝ) +
      ((generalVecC d).1 1 : ℝ) + ((generalVecC d).1 2 : ℝ) =
      2 * ((d : ℝ) - 1) ^ 2 + 2 * ((d : ℝ) - 1) := by
    simp only [generalVecC_apply, h10, h20, ↓reduceIte, Nat.cast_sub (show 1 ≤ d by omega),
      Nat.cast_one]
    ring
  have hB0 : ∑ u ∈ orbitR (generalVecB d h5),
      (2 * (u.1 0 : ℝ) * (u.1 1 : ℝ) + (u.1 0 : ℝ) + (u.1 1 : ℝ)) =
      (2 * ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) - 3)) + ((d : ℝ) + 1) +
        (d : ℝ) * ((d : ℝ) - 3)) + ((d : ℝ) - 2) * ((d : ℝ) + 1) := by
    rw [sum_orbitR_generalVecB_one h5
      (fun u => 2 * (u.1 0 : ℝ) * (u.1 1 : ℝ) + (u.1 0 : ℝ) + (u.1 1 : ℝ)) h10
      (2 * ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) - 3)) + ((d : ℝ) + 1) +
        (d : ℝ) * ((d : ℝ) - 3)) ((d : ℝ) + 1) (fun j _ => by
        simp only [generalVecBAt_apply, h10, ↓reduceIte]
        by_cases hj1 : j = 1
        · subst hj1; simp only [↓reduceIte]; push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
        · simp only [hj1, Ne.symm hj1, ↓reduceIte]; push_cast; ring)]
  have hB1 : ∑ u ∈ orbitR (generalVecB d h5),
      (2 * (u.1 1 : ℝ) * (u.1 2 : ℝ) + (u.1 1 : ℝ) + (u.1 2 : ℝ)) =
      2 * ((d : ℝ) * ((d : ℝ) - 3)) := by
    rw [sum_orbitR_generalVecB_two h5
      (fun u => 2 * (u.1 1 : ℝ) * (u.1 2 : ℝ) + (u.1 1 : ℝ) + (u.1 2 : ℝ)) h10 h20 h12
      ((d : ℝ) * ((d : ℝ) - 3)) ((d : ℝ) * ((d : ℝ) - 3)) 0 (fun j _ => by
        simp only [generalVecBAt_apply, h10, h20, ↓reduceIte]
        by_cases hj1 : j = 1
        · subst hj1; simp only [h12.symm, ↓reduceIte]
          push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
        · by_cases hj2 : j = 2
          · subst hj2; simp only [hj1, Ne.symm hj1, ↓reduceIte]
            push_cast [Nat.cast_sub (show 3 ≤ d by omega)]; ring
          · simp [hj1, Ne.symm hj1, hj2, Ne.symm hj2])]
    ring
  rw [hA0, hA1, hC0, hC1, hB0, hB1, generalCoeffA_sq_factored h5,
    multinomial_mul_generalCoeffB_sq d h5, multinomial_mul_generalCoeffC_sq d h5]
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h0, h3]
  ring

/-- Theorem 10 (`ms.tex:517–530`): for every odd integer `d ≥ 5`, `generalQECC d hd h5` is a
quantum error-correcting SDPI code encoding a logical qudit of dimension `d` into `(d - 1)²`
physical qudits. -/
theorem generalQECC_isQECC (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    IsQECC (generalQECC d hd h5) :=
  sdpi_qecc_of_qf hd (by omega) (sq_sub_one_zmod_eq_one d) (generalQECC d hd h5)
    (generalQECC_isQuditCode d hd h5) (generalQECC_isSDPI d hd h5)
    (generalQECC_qf1 d hd h5) (generalQECC_qf2 d hd h5) (generalQECC_qf3 d hd h5)

/-- Existential formulation of Theorem 10 (`ms.tex:517–524`): for every odd `d ≥ 5`, there exists
a covariant error-correcting SDPI code `C : QuditSpace d →ₗᵢ[ℂ] symSpace d ((d - 1)²)` whose
logical `|0̄⟩` codeword is a real linear combination of `dpiVec` on `generalVecA`, `generalVecB`,
and `generalVecC`. -/
theorem general_sdpi_qecc_exists (d : ℕ) [NeZero d] (hd : Odd d) (h5 : 5 ≤ d) :
    ∃ (C : QuditSpace d →ₗᵢ[ℂ] symSpace d ((d - 1) ^ 2)) (αa αb αc : ℝ),
      IsQuditCode C ∧ IsSDPI C ∧ IsQECC C ∧
      C (logicalKet 0) =
        (αa : ℂ) • dpiVec (generalVecA d) +
        (αb : ℂ) • dpiVec (generalVecB d h5) +
        (αc : ℂ) • dpiVec (generalVecC d) :=
  ⟨generalQECC d hd h5, generalCoeffA d, generalCoeffB d h5, generalCoeffC d h5,
    generalQECC_isQuditCode d hd h5, generalQECC_isSDPI d hd h5,
    generalQECC_isQECC d hd h5, by rw [generalQECC_apply_zero, generalKetZero_def]⟩

/-! ### Section 6: Disproof of literal Eq. (528) (`ms.tex:528`) -/

/-- Literal coefficient `α_c` printed in `ms.tex:528` (`supplement.tex:673`). -/
noncomputable def literalCoeffC (d : ℕ) [NeZero d] (h5 : 5 ≤ d) : ℝ :=
  Real.sqrt ((Nat.multinomial Finset.univ (generalVecC d).1 : ℝ)⁻¹ *
    (1 - generalCoeffA d ^ 2 +
      (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) * generalCoeffB d h5 ^ 2))

theorem literalCoeffC_def (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    literalCoeffC d h5 =
      Real.sqrt ((Nat.multinomial Finset.univ (generalVecC d).1 : ℝ)⁻¹ *
        (1 - generalCoeffA d ^ 2 +
          (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) * generalCoeffB d h5 ^ 2)) := by rfl

/-- Logical `|0̄⟩` candidate built from the literal coefficients of `ms.tex:526–528`. -/
noncomputable def literalGeneralKetZero (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    symSpace d ((d - 1) ^ 2) :=
  generalDpiComb d h5 (generalCoeffA d) (generalCoeffB d h5) (literalCoeffC d h5)

theorem literalGeneralKetZero_def (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    literalGeneralKetZero d h5 =
      (generalCoeffA d : ℂ) • dpiVec (generalVecA d) +
      (generalCoeffB d h5 : ℂ) • dpiVec (generalVecB d h5) +
      (literalCoeffC d h5 : ℂ) • dpiVec (generalVecC d) := by rfl

/-- For every `d ≥ 5`, the literal Eq. (528) codeword candidate has squared norm strictly greater
than `1`. -/
theorem one_lt_norm_literalGeneralKetZero_sq (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    1 < ‖literalGeneralKetZero d h5‖ ^ 2 := by
  have hd : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h5
  have hMb_ge : (1 : ℝ) ≤ (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (multinomial_pos (generalVecB d h5))
  have hMc_pos : (0 : ℝ) < (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) := by
    exact_mod_cast multinomial_pos (generalVecC d)
  have hb_pos : 0 < generalCoeffB d h5 ^ 2 := sq_pos_of_pos (generalCoeffB_pos d h5)
  have hcoeff_lt :
      ((d : ℝ) - 1) / ((d : ℝ) ^ 2 + (d : ℝ)) <
        ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) := by
    have hdenom : (1 : ℝ) < (d : ℝ) ^ 2 + (d : ℝ) := by nlinarith
    have hnum : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdiv : ((d : ℝ) - 1) / ((d : ℝ) ^ 2 + (d : ℝ)) < (d : ℝ) - 1 :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    nlinarith
  have hinner_lt :
      ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) <
        1 - generalCoeffA d ^ 2 +
          (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) * generalCoeffB d h5 ^ 2 := by
    rw [← generalCoeffC_inner_eq d h5]
    have hneg : (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) =
        -(((d : ℝ) - 1) / ((d : ℝ) ^ 2 + (d : ℝ))) := by ring
    rw [hneg]
    nlinarith
  have hinner_pos : 0 < 1 - generalCoeffA d ^ 2 +
      (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) * generalCoeffB d h5 ^ 2 := by
    have hpos : 0 < ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) := div_pos (by nlinarith) (by positivity)
    linarith
  have hMc_sq : (Nat.multinomial Finset.univ (generalVecC d).1 : ℝ) * literalCoeffC d h5 ^ 2 =
      1 - generalCoeffA d ^ 2 +
        (1 - (d : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) * generalCoeffB d h5 ^ 2 := by
    rw [literalCoeffC_def, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hMc_pos.le) hinner_pos.le),
      ← mul_assoc, mul_inv_cancel₀ hMc_pos.ne', one_mul]
  rw [literalGeneralKetZero, norm_generalDpiComb_sq, hMc_sq]
  have h1 : generalCoeffA d ^ 2 +
      ((d : ℝ) - 1) * (Nat.multinomial Finset.univ (generalVecB d h5).1 : ℝ) *
        generalCoeffB d h5 ^ 2 +
      ((d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) = 1 := by
    rw [← generalCoeffC_inner_eq d h5]
    ring
  linarith

/-- For every `d ≥ 5`, the literal Eq. (528) codeword candidate is not normalized. -/
theorem literalGeneralKetZero_norm_ne_one (d : ℕ) [NeZero d] (h5 : 5 ≤ d) :
    ‖literalGeneralKetZero d h5‖ ≠ 1 := by
  intro h
  have hlt := one_lt_norm_literalGeneralKetZero_sq d h5
  rw [h, one_pow] at hlt
  exact lt_irrefl 1 hlt

/-- Concrete counterexample at `d = 5` refuting unit normalization of literal Eq. (528)
(`ms.tex:528`). -/
theorem literal_eq528_not_normalized :
    ‖literalGeneralKetZero 5 (by omega)‖ ≠ 1 :=
  literalGeneralKetZero_norm_ne_one 5 (by omega)

end Papers.arxiv_2410_02407
