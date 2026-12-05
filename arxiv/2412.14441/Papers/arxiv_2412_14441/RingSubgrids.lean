module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.FastScheme
public import Papers.arxiv_2412_14441.Routing
public import Papers.arxiv_2412_14441.Sim2DTo3D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Support: Trailing-Ones Subgrids, Wave Indexing, and Ring Combinators

This helper module supports `RingMatMul.lean` (Algorithm B and Theorem 2 of `arXiv:2412.14441`) by
extracting the unconditional sub-`8/3` Schönhage bilinear scheme parameters from `FastScheme.lean`,
defining Stout's pairwise-disjoint trailing-ones subgrids `G_k = {p | p_i ≡ 2^k - 1 (mod 2^(k+1))}`,
wave-to-rank indexing, block-transfer permutations, and `RingMesh3D` combinators.

## Main definitions

* `Papers.arxiv_2412_14441.ringBeta`, `ringRank`, `ringScheme`, `ringB`, `ringQ`, `ringW`:
  parameters of the fixed sub-`8/3` bilinear scheme with `ringW + 1 ≤ ringQ`.
* `Papers.arxiv_2412_14441.boxSide`, `inSubgrid`, `entryCoord`, `childPt`, `blockOfCoord`:
  disjoint recursion subgrid geometry.
* `Papers.arxiv_2412_14441.blockSendPerm`, `localRing3D`, `seqListRing3D`, `castRing3D`:
  block-transfer permutation and sequential `RingMesh3D` combinators.

## Main results

* `Papers.arxiv_2412_14441.inSubgrid_disjoint`: distinct trailing-ones subgrids are disjoint.
* `Papers.arxiv_2412_14441.sum_wave_block_eq_sum_rank`: wave/child-block sums equal rank sums.
* `Papers.arxiv_2412_14441.blockSendPerm_apply`: exact action of the block-transfer permutation.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Extracted Sub-`8/3` Scheme Parameters and Exact Recurrence Constants -/

/-- Even base parameter `β ≥ 2` extracted from `exists_sub83_ring_scheme`. -/
noncomputable def ringBeta : ℕ := Classical.choose exists_sub83_ring_scheme

/-- Rank `A ≥ 1` of the extracted exact bilinear scheme on `β^3 × β^3` matrices. -/
noncomputable def ringRank : ℕ :=
  Classical.choose (Classical.choose_spec exists_sub83_ring_scheme)

/-- Unconditional integer-weighted bilinear matrix multiplication scheme of exponent `< 8/3`. -/
noncomputable def ringScheme :
    Matrix.BilinearMulScheme (Fin (ringBeta ^ 3)) (Fin (ringBeta ^ 3)) (Fin (ringBeta ^ 3))
      ringRank :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_sub83_ring_scheme))

/-- Specification of the extracted sub-`8/3` scheme `(ringBeta, ringRank, ringScheme)`. -/
theorem ringScheme_spec :
    2 ≤ ringBeta ∧ 2 ∣ ringBeta ∧ 1 ≤ ringRank ∧ ringScheme.SatisfiesBrent ∧
      2 * ((8 * ringRank + ringBeta ^ 6 - 1) / ringBeta ^ 6) < ringBeta ^ 2 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_sub83_ring_scheme))

/-- Matrix block branching factor `B = β^3`. -/
noncomputable abbrev ringB : ℕ := ringBeta ^ 3

/-- Spatial subcube branching factor `q = β^2 / 2` along each axis. -/
noncomputable def ringQ : ℕ := ringBeta ^ 2 / 2

/-- Number of parallel child waves `W = ⌈A / q^3⌉ = ⌈8 A / β^6⌉`. -/
noncomputable def ringW : ℕ := (8 * ringRank + ringBeta ^ 6 - 1) / ringBeta ^ 6

/-- Lower bound `2 ≤ ringBeta`. -/
theorem ringBeta_ge_two : 2 ≤ ringBeta := ringScheme_spec.1

/-- Positivity `0 < ringBeta`. -/
theorem ringBeta_pos : 0 < ringBeta := by have := ringBeta_ge_two; omega

/-- Lower bound `8 ≤ ringB`. -/
theorem ringB_ge_eight : 8 ≤ ringB := by
  have h := ringBeta_ge_two
  dsimp [ringB]
  nlinarith [sq_nonneg ringBeta]

/-- Positivity `0 < ringB`. -/
theorem ringB_pos : 0 < ringB := by have := ringB_ge_eight; omega

/-- Positivity `1 ≤ ringRank`. -/
theorem ringRank_pos : 1 ≤ ringRank := ringScheme_spec.2.2.1

/-- Brent exactness equations for `ringScheme`. -/
theorem ringScheme_brent : ringScheme.SatisfiesBrent := ringScheme_spec.2.2.2.1

/-- Exact identity `2 * ringQ = ringBeta ^ 2`. -/
theorem two_mul_ringQ : 2 * ringQ = ringBeta ^ 2 := by
  obtain ⟨m, hm⟩ := ringScheme_spec.2.1
  dsimp [ringQ]
  rw [hm]
  have h : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
  rw [h, Nat.mul_div_right _ (by decide)]

/-- Lower bound `2 ≤ ringQ`. -/
theorem ringQ_ge_two : 2 ≤ ringQ := by
  have h1 := two_mul_ringQ
  have h2 := ringBeta_ge_two
  have h3 : 4 ≤ ringBeta ^ 2 := by nlinarith
  omega

/-- Positivity `0 < ringQ`. -/
theorem ringQ_pos : 0 < ringQ := by have := ringQ_ge_two; omega

/-- Exact identity `8 * ringQ ^ 3 = ringBeta ^ 6`. -/
theorem eight_mul_ringQ_cube : 8 * ringQ ^ 3 = ringBeta ^ 6 := by
  have h := two_mul_ringQ
  calc 8 * ringQ ^ 3 = (2 * ringQ) ^ 3 := by ring
    _ = (ringBeta ^ 2) ^ 3 := by rw [h]
    _ = ringBeta ^ 6 := by ring

/-- Positivity `1 ≤ ringW`. -/
theorem ringW_pos : 1 ≤ ringW := by
  have hA := ringRank_pos
  have hpos : 0 < ringBeta ^ 6 := by have := ringBeta_pos; positivity
  dsimp [ringW]
  exact Nat.div_pos (by omega) hpos

/-- Geometric contraction inequality `ringW + 1 ≤ ringQ` driving the `O(n^(2/3))` recurrence. -/
theorem ringW_add_one_le_ringQ : ringW + 1 ≤ ringQ := by
  have h1 := ringScheme_spec.2.2.2.2
  have h2 := two_mul_ringQ
  dsimp [ringW] at *
  omega

/-- Wave capacity covers every bilinear rank index: `ringRank ≤ ringW * ringQ ^ 3`. -/
theorem ringRank_le_ringW_mul_ringQ_cube : ringRank ≤ ringW * ringQ ^ 3 := by
  have hpos : 0 < ringBeta ^ 6 := by have := ringBeta_pos; positivity
  have hdiv : 8 * ringRank ≤ ringW * ringBeta ^ 6 := by
    have hrem : (8 * ringRank + ringBeta ^ 6 - 1) % ringBeta ^ 6 < ringBeta ^ 6 :=
      Nat.mod_lt _ hpos
    have hdm : ringBeta ^ 6 * ringW + (8 * ringRank + ringBeta ^ 6 - 1) % ringBeta ^ 6 =
        8 * ringRank + ringBeta ^ 6 - 1 := Nat.div_add_mod _ _
    have hcomm : ringW * ringBeta ^ 6 = ringBeta ^ 6 * ringW := Nat.mul_comm _ _
    omega
  rw [← eight_mul_ringQ_cube] at hdiv
  have hmul : ringW * (8 * ringQ ^ 3) = 8 * (ringW * ringQ ^ 3) := by ring
  omega

/-! ### Disjoint Trailing-Ones Subgrids and Box Geometry -/

/-- Side length `2^(k + 1) * β^(2 * h)` of a recursion box at depth `k` handling `B^h × B^h`
matrices. -/
@[expose] noncomputable def boxSide (k h : ℕ) : ℕ := 2 ^ (k + 1) * ringBeta ^ (2 * h)

theorem boxSide_eq (k h : ℕ) : boxSide k h = 2 ^ (k + 1) * ringBeta ^ (2 * h) := rfl

/-- Positivity of `boxSide k h`. -/
theorem boxSide_pos (k h : ℕ) : 0 < boxSide k h := by
  have := ringBeta_pos
  dsimp [boxSide]; positivity

/-- Every recursion box has side length at least `2`. -/
theorem boxSide_ge_two (k h : ℕ) : 2 ≤ boxSide k h := by
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ ringBeta ^ (2 * h) := Nat.one_le_pow _ _ ringBeta_pos
  dsimp [boxSide]
  nlinarith

/-- Spatial recursion identity `boxSide k (h + 1) = ringQ * boxSide (k + 1) h`. -/
theorem boxSide_succ (k h : ℕ) : boxSide k (h + 1) = ringQ * boxSide (k + 1) h := by
  dsimp only [boxSide]
  have hq := two_mul_ringQ
  calc 2 ^ (k + 1) * ringBeta ^ (2 * (h + 1))
      = 2 ^ (k + 1) * (ringBeta ^ 2 * ringBeta ^ (2 * h)) := by rw [← pow_add]; congr 2; ring
    _ = 2 ^ (k + 1) * (2 * ringQ * ringBeta ^ (2 * h)) := by rw [← hq]
    _ = ringQ * (2 ^ (k + 1 + 1) * ringBeta ^ (2 * h)) := by rw [pow_succ]; ring

/-- Trailing-ones subgrid `G_k`: coordinates congruent to `2^k - 1` modulo `2^(k + 1)`.
Different levels `k₁ ≠ k₂` are pairwise disjoint. -/
@[expose] def inSubgrid (k : ℕ) {L : ℕ} (p : Coord3D L) : Prop :=
  p.1.val % 2 ^ (k + 1) = 2 ^ k - 1 ∧
  p.2.1.val % 2 ^ (k + 1) = 2 ^ k - 1 ∧
  p.2.2.val % 2 ^ (k + 1) = 2 ^ k - 1

/-- Decidability of trailing-ones subgrid membership. -/
instance instDecidableInSubgrid (k L : ℕ) (p : Coord3D L) : Decidable (inSubgrid k p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Subgrids `G_{k₁}` and `G_{k₂}` at distinct depths `k₁ < k₂` are pairwise disjoint. -/
theorem inSubgrid_disjoint {k₁ k₂ L : ℕ} {p : Coord3D L} (hlt : k₁ < k₂)
    (h1 : inSubgrid k₁ p) : ¬ inSubgrid k₂ p := by
  intro h2
  have hpow_dvd : 2 ^ (k₁ + 1) ∣ 2 ^ k₂ := Nat.pow_dvd_pow 2 hlt
  have hpow_dvd2 : 2 ^ (k₁ + 1) ∣ 2 ^ (k₂ + 1) := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨m, hm⟩ := hpow_dvd
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    have hpos : 0 < 2 ^ k₂ := by positivity
    omega
  have hmod1 : p.1.val % 2 ^ (k₁ + 1) = (p.1.val % 2 ^ (k₂ + 1)) % 2 ^ (k₁ + 1) :=
    (Nat.mod_mod_of_dvd p.1.val hpow_dvd2).symm
  rw [h1.1, h2.1] at hmod1
  have hsplit : 2 ^ k₂ - 1 = 2 ^ (k₁ + 1) * (m - 1) + (2 ^ (k₁ + 1) - 1) := by
    have hp1 : 1 ≤ 2 ^ (k₁ + 1) := Nat.one_le_pow _ 2 (by decide)
    have hmul : 2 ^ (k₁ + 1) * (m - 1) + 2 ^ (k₁ + 1) = 2 ^ (k₁ + 1) * m := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hm1]
    omega
  have hpos1 : 0 < 2 ^ (k₁ + 1) := by positivity
  have hlt1 : 2 ^ (k₁ + 1) - 1 < 2 ^ (k₁ + 1) := by omega
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1] at hmod1
  have hpos0 : 0 < 2 ^ k₁ := by positivity
  have hlt2 : 2 ^ k₁ < 2 ^ (k₁ + 1) := by rw [pow_succ]; omega
  have hp0 : 1 ≤ 2 ^ k₁ := Nat.one_le_pow _ 2 (by decide)
  omega

/-- Subgrid membership `G_j` (`j ≤ k + 1`) is invariant under shifting into any child block. -/
theorem inSubgrid_gridCoord3D {k h j : ℕ} (hj : j ≤ k + 1)
    (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)) :
    inSubgrid j (gridCoord3D (L := boxSide k (h + 1)) 0 0 0
      ⟨by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega⟩
      b lp) ↔ inSubgrid j lp := by
  have hdvd : 2 ^ (j + 1) ∣ boxSide (k + 1) h := by
    dsimp [boxSide]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨m, hm⟩ := hdvd
  have hmod : ∀ (u : Fin ringQ) (v : Fin (boxSide (k + 1) h)),
      (0 + u.val * boxSide (k + 1) h + v.val) % 2 ^ (j + 1) = v.val % 2 ^ (j + 1) := by
    intro u v
    have hmul : u.val * boxSide (k + 1) h = 2 ^ (j + 1) * (u.val * m) := by
      rw [hm]; ring
    rw [Nat.zero_add, hmul, Nat.mul_add_mod]
  simp only [inSubgrid, gridCoord3D_fst_val, gridCoord3D_snd_fst_val, gridCoord3D_snd_snd_val, hmod]

/-- Canonical bijection placing every matrix entry `(i, j) : Fin (ringB ^ h) × Fin (ringB ^ h)`
onto a distinct processor of subgrid `G_k` inside `Coord3D (boxSide k h)`. -/
noncomputable def entryCoord (k h : ℕ)
    (ij : Fin (ringB ^ h) × Fin (ringB ^ h)) : Coord3D (boxSide k h) :=
  have hB3 : ringB ^ h = (ringBeta ^ h) ^ 3 := by
    dsimp [ringB]; rw [← pow_mul, ← pow_mul, mul_comm]
  have hB2 : (ringBeta ^ h) ^ 2 = ringBeta ^ (2 * h) := by rw [← pow_mul, mul_comm]
  have hpos : 0 < ringBeta ^ h := Nat.pow_pos ringBeta_pos
  let u := embed2DTo3D (ringBeta ^ h) hpos (finCongr hB3 ij.1, finCongr hB3 ij.2)
  have hbound : ∀ v : Fin ((ringBeta ^ h) ^ 2),
      v.val * 2 ^ (k + 1) + (2 ^ k - 1) < boxSide k h := fun v => by
    have hv : v.val < ringBeta ^ (2 * h) := hB2 ▸ v.isLt
    have hposk : 0 < 2 ^ k := by positivity
    have h2k : 2 ^ k - 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
    calc v.val * 2 ^ (k + 1) + (2 ^ k - 1)
        < v.val * 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
      _ = (v.val + 1) * 2 ^ (k + 1) := by ring
      _ ≤ ringBeta ^ (2 * h) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hv
      _ = boxSide k h := by dsimp [boxSide]; ring
  (⟨u.1.val * 2 ^ (k + 1) + (2 ^ k - 1), hbound u.1⟩,
   ⟨u.2.1.val * 2 ^ (k + 1) + (2 ^ k - 1), hbound u.2.1⟩,
   ⟨u.2.2.val * 2 ^ (k + 1) + (2 ^ k - 1), hbound u.2.2⟩)

/-- Every `entryCoord k h ij` lies in subgrid `G_k`. -/
theorem entryCoord_inSubgrid (k h : ℕ) (ij : Fin (ringB ^ h) × Fin (ringB ^ h)) :
    inSubgrid k (entryCoord k h ij) := by
  have hposk : 0 < 2 ^ k := by positivity
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  dsimp only [inSubgrid, entryCoord]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- `entryCoord k h` is injective on `Fin (ringB ^ h) × Fin (ringB ^ h)`. -/
theorem entryCoord_injective (k h : ℕ) : Function.Injective (entryCoord k h) := by
  intro ij₁ ij₂ hEq
  have hpowPos : 0 < 2 ^ (k + 1) := by positivity
  have hB3 : ringB ^ h = (ringBeta ^ h) ^ 3 := by
    dsimp [ringB]; rw [← pow_mul, ← pow_mul, mul_comm]
  have hpos : 0 < ringBeta ^ h := Nat.pow_pos ringBeta_pos
  dsimp only [entryCoord] at hEq
  have hdiv : ∀ a b : ℕ, a * 2 ^ (k + 1) + (2 ^ k - 1) = b * 2 ^ (k + 1) + (2 ^ k - 1) →
      a = b := fun a b hab => by
    have h1 : a * 2 ^ (k + 1) = b * 2 ^ (k + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right hpowPos h1
  have hu : embed2DTo3D (ringBeta ^ h) hpos (finCongr hB3 ij₁.1, finCongr hB3 ij₁.2) =
      embed2DTo3D (ringBeta ^ h) hpos (finCongr hB3 ij₂.1, finCongr hB3 ij₂.2) :=
    Prod.ext
      (Fin.ext (hdiv _ _ (congrArg (fun p : Coord3D (boxSide k h) => p.1.val) hEq)))
      (Prod.ext
        (Fin.ext (hdiv _ _ (congrArg (fun p : Coord3D (boxSide k h) => p.2.1.val) hEq)))
        (Fin.ext (hdiv _ _ (congrArg (fun p : Coord3D (boxSide k h) => p.2.2.val) hEq))))
  have hc := (embed2DTo3D (ringBeta ^ h) hpos).injective hu
  exact Prod.ext ((finCongr hB3).injective (congrArg Prod.fst hc))
    ((finCongr hB3).injective (congrArg Prod.snd hc))

/-! ### Child-Grid Coordinates, Wave Indexing, and Block Transfer Permutations -/

/-- Global coordinate of local point `lp` inside child block `b : Coord3D ringQ`. -/
@[expose] noncomputable def childPt (k h : ℕ) (b : Coord3D ringQ)
    (lp : Coord3D (boxSide (k + 1) h)) : Coord3D (boxSide k (h + 1)) :=
  gridCoord3D 0 0 0
    ⟨by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega⟩ b lp

theorem childPt_eq (k h : ℕ) (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)) :
    childPt k h b lp = gridCoord3D 0 0 0
      ⟨by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega, by rw [boxSide_succ]; omega⟩
      b lp := rfl

@[simp] theorem childPt_fst_val (k h : ℕ) (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)) :
    (childPt k h b lp).1.val = b.1.val * boxSide (k + 1) h + lp.1.val := by
  simp [childPt]

@[simp] theorem childPt_snd_fst_val (k h : ℕ) (b : Coord3D ringQ)
    (lp : Coord3D (boxSide (k + 1) h)) :
    (childPt k h b lp).2.1.val = b.2.1.val * boxSide (k + 1) h + lp.2.1.val := by
  simp [childPt]

@[simp] theorem childPt_snd_snd_val (k h : ℕ) (b : Coord3D ringQ)
    (lp : Coord3D (boxSide (k + 1) h)) :
    (childPt k h b lp).2.2.val = b.2.2.val * boxSide (k + 1) h + lp.2.2.val := by
  simp [childPt]

/-- Child block index containing coordinate `p : Coord3D (boxSide k (h + 1))`. -/
@[expose] noncomputable def blockOfCoord (k h : ℕ) (p : Coord3D (boxSide k (h + 1))) :
    Coord3D ringQ :=
  have hmul : ringQ * boxSide (k + 1) h = boxSide k (h + 1) := (boxSide_succ k h).symm
  (⟨p.1.val / boxSide (k + 1) h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact p.1.isLt)⟩,
   ⟨p.2.1.val / boxSide (k + 1) h,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact p.2.1.isLt)⟩,
   ⟨p.2.2.val / boxSide (k + 1) h,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact p.2.2.isLt)⟩)

@[simp] theorem blockOfCoord_fst_val (k h : ℕ) (p : Coord3D (boxSide k (h + 1))) :
    (blockOfCoord k h p).1.val = p.1.val / boxSide (k + 1) h := rfl

@[simp] theorem blockOfCoord_snd_fst_val (k h : ℕ) (p : Coord3D (boxSide k (h + 1))) :
    (blockOfCoord k h p).2.1.val = p.2.1.val / boxSide (k + 1) h := rfl

@[simp] theorem blockOfCoord_snd_snd_val (k h : ℕ) (p : Coord3D (boxSide k (h + 1))) :
    (blockOfCoord k h p).2.2.val = p.2.2.val / boxSide (k + 1) h := rfl

/-- Recovering the child block coordinate from `childPt k h b lp`. -/
theorem blockOfCoord_childPt (k h : ℕ) (b : Coord3D ringQ)
    (lp : Coord3D (boxSide (k + 1) h)) :
    blockOfCoord k h (childPt k h b lp) = b := by
  have hS : 0 < boxSide (k + 1) h := boxSide_pos (k + 1) h
  have hd : ∀ (u : Fin ringQ) (v : Fin (boxSide (k + 1) h)),
      (0 + u.val * boxSide (k + 1) h + v.val) / boxSide (k + 1) h = u.val := fun u v => by
    rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt v.isLt, zero_add]
  exact Prod.ext (Fin.ext (hd b.1 lp.1))
    (Prod.ext (Fin.ext (hd b.2.1 lp.2.1)) (Fin.ext (hd b.2.2 lp.2.2)))

/-- Origin child block `(0, 0, 0) : Coord3D ringQ`. -/
@[expose] noncomputable def childZeroBlock : Coord3D ringQ :=
  (⟨0, ringQ_pos⟩, ⟨0, ringQ_pos⟩, ⟨0, ringQ_pos⟩)

@[simp] theorem childZeroBlock_fst_val : childZeroBlock.1.val = 0 := rfl

@[simp] theorem childZeroBlock_snd_fst_val : childZeroBlock.2.1.val = 0 := rfl

@[simp] theorem childZeroBlock_snd_snd_val : childZeroBlock.2.2.val = 0 := rfl

/-- Row-major flattening of `Coord3D ringQ` to `Fin (ringQ ^ 3)`. -/
noncomputable def flatBlock (b : Coord3D ringQ) : Fin (ringQ ^ 3) :=
  ⟨(b.1.val * ringQ + b.2.1.val) * ringQ + b.2.2.val, by
    have h1 := b.1.isLt; have h2 := b.2.1.isLt; have h3 := b.2.2.isLt
    have hq := ringQ_pos
    calc (b.1.val * ringQ + b.2.1.val) * ringQ + b.2.2.val
        < (b.1.val * ringQ + b.2.1.val) * ringQ + ringQ := by omega
      _ = (b.1.val * ringQ + b.2.1.val + 1) * ringQ := by ring
      _ ≤ (b.1.val * ringQ + ringQ) * ringQ := Nat.mul_le_mul_right _ (by omega)
      _ = (b.1.val + 1) * ringQ * ringQ := by ring
      _ ≤ ringQ * ringQ * ringQ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = ringQ ^ 3 := by ring⟩

/-- `flatBlock` is a bijection between `Coord3D ringQ` and `Fin (ringQ ^ 3)`. -/
theorem flatBlock_bijective : Function.Bijective flatBlock := by
  have hq : 0 < ringQ := ringQ_pos
  have hinj : Function.Injective flatBlock := by
    intro a b hEq
    have hval := congrArg Fin.val hEq
    dsimp only [flatBlock] at hval
    have hz : a.2.2 = b.2.2 := Fin.ext (by
      have hm := congrArg (· % ringQ) hval
      rw [Nat.add_comm _ a.2.2.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2.2.isLt,
        Nat.add_comm _ b.2.2.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2.2.isLt] at hm
      exact hm)
    have hxy : a.1.val * ringQ + a.2.1.val = b.1.val * ringQ + b.2.1.val := by
      have hd := congrArg (· / ringQ) hval
      rw [Nat.add_comm _ a.2.2.val, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt a.2.2.isLt,
        zero_add, Nat.add_comm _ b.2.2.val, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt b.2.2.isLt, zero_add] at hd
      exact hd
    have hy : a.2.1 = b.2.1 := Fin.ext (by
      have hm := congrArg (· % ringQ) hxy
      rw [Nat.add_comm _ a.2.1.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2.1.isLt,
        Nat.add_comm _ b.2.1.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2.1.isLt] at hm
      exact hm)
    have hx : a.1 = b.1 := Fin.ext (by
      have hd := congrArg (· / ringQ) hxy
      rw [Nat.add_comm _ a.2.1.val, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt a.2.1.isLt,
        zero_add, Nat.add_comm _ b.2.1.val, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_of_lt b.2.1.isLt, zero_add] at hd
      exact hd)
    exact Prod.ext hx (Prod.ext hy hz)
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Coord3D ringQ) = Fintype.card (Fin (ringQ ^ 3)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  exact (Fintype.bijective_iff_injective_and_card flatBlock).mpr ⟨hinj, hcard⟩ |>.2

/-- Global bilinear rank index assigned to child block `b` during wave `w`. -/
noncomputable def waveIdx (w : Fin ringW) (b : Coord3D ringQ) : ℕ :=
  w.val * ringQ ^ 3 + (flatBlock b).val

/-- Left bilinear weight for wave `w`, child block `b`, and block coordinates `(r₁, c₁)`. -/
@[expose] noncomputable def leftW (w : Fin ringW) (b : Coord3D ringQ) (r₁ c₁ : Fin ringB) : ℤ :=
  if h : waveIdx w b < ringRank then ringScheme.leftWeight ⟨waveIdx w b, h⟩ r₁ c₁ else 0

theorem leftW_of_lt {w : Fin ringW} {b : Coord3D ringQ} (h : waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : leftW w b r₁ c₁ = ringScheme.leftWeight ⟨waveIdx w b, h⟩ r₁ c₁ := by
  simp [leftW, h]

theorem leftW_of_not_lt {w : Fin ringW} {b : Coord3D ringQ} (h : ¬ waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : leftW w b r₁ c₁ = 0 := by
  simp [leftW, h]

/-- Right bilinear weight for wave `w`, child block `b`, and block coordinates `(r₁, c₁)`. -/
@[expose] noncomputable def rightW (w : Fin ringW) (b : Coord3D ringQ) (r₁ c₁ : Fin ringB) : ℤ :=
  if h : waveIdx w b < ringRank then ringScheme.rightWeight ⟨waveIdx w b, h⟩ r₁ c₁ else 0

theorem rightW_of_lt {w : Fin ringW} {b : Coord3D ringQ} (h : waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : rightW w b r₁ c₁ = ringScheme.rightWeight ⟨waveIdx w b, h⟩ r₁ c₁ := by
  simp [rightW, h]

theorem rightW_of_not_lt {w : Fin ringW} {b : Coord3D ringQ} (h : ¬ waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : rightW w b r₁ c₁ = 0 := by
  simp [rightW, h]

/-- Output bilinear weight for wave `w`, child block `b`, and block coordinates `(r₁, c₁)`. -/
@[expose] noncomputable def outW (w : Fin ringW) (b : Coord3D ringQ) (r₁ c₁ : Fin ringB) : ℤ :=
  if h : waveIdx w b < ringRank then ringScheme.outWeight ⟨waveIdx w b, h⟩ r₁ c₁ else 0

theorem outW_of_lt {w : Fin ringW} {b : Coord3D ringQ} (h : waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : outW w b r₁ c₁ = ringScheme.outWeight ⟨waveIdx w b, h⟩ r₁ c₁ := by
  simp [outW, h]

theorem outW_of_not_lt {w : Fin ringW} {b : Coord3D ringQ} (h : ¬ waveIdx w b < ringRank)
    (r₁ c₁ : Fin ringB) : outW w b r₁ c₁ = 0 := by
  simp [outW, h]

/-- Summing over all waves `w` and child blocks `b` covers every bilinear rank index once. -/
theorem sum_wave_block_eq_sum_rank {M : Type*} [AddCommMonoid M] (f : Fin ringRank → M) :
    (∑ w : Fin ringW, ∑ b : Coord3D ringQ,
        if h : waveIdx w b < ringRank then f ⟨waveIdx w b, h⟩ else 0) =
      ∑ l : Fin ringRank, f l := by
  rw [← Fintype.sum_prod_type']
  let S : Finset (Fin ringW × Coord3D ringQ) :=
    Finset.univ.filter fun wb => waveIdx wb.1 wb.2 < ringRank
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun wb hwb =>
        ⟨waveIdx wb.1 wb.2, (Finset.mem_filter.mp hwb).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro wb₁ _ wb₂ _ hEq
      have hv := congrArg Fin.val hEq
      dsimp only [waveIdx] at hv
      have hq3 : 0 < ringQ ^ 3 := Nat.pow_pos ringQ_pos
      have hw : wb₁.1 = wb₂.1 := Fin.ext (by
        have hd := congrArg (· / ringQ ^ 3) hv
        rw [Nat.add_comm _ (flatBlock wb₁.2).val, Nat.add_mul_div_right _ _ hq3,
          Nat.div_eq_of_lt (flatBlock wb₁.2).isLt, zero_add,
          Nat.add_comm _ (flatBlock wb₂.2).val, Nat.add_mul_div_right _ _ hq3,
          Nat.div_eq_of_lt (flatBlock wb₂.2).isLt, zero_add] at hd
        exact hd)
      have hb : wb₁.2 = wb₂.2 := flatBlock_bijective.1 (Fin.ext (by
        have hm := congrArg (· % ringQ ^ 3) hv
        rw [Nat.add_comm _ (flatBlock wb₁.2).val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (flatBlock wb₁.2).isLt,
          Nat.add_comm _ (flatBlock wb₂.2).val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (flatBlock wb₂.2).isLt] at hm
        exact hm))
      exact Prod.ext hw hb
    · intro l _
      have hq3 : 0 < ringQ ^ 3 := Nat.pow_pos ringQ_pos
      have hltW : l.val / ringQ ^ 3 < ringW :=
        Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]
          exact lt_of_lt_of_le l.isLt ringRank_le_ringW_mul_ringQ_cube)
      obtain ⟨b, hb⟩ := flatBlock_bijective.2 ⟨l.val % ringQ ^ 3, Nat.mod_lt _ hq3⟩
      have hbval : (flatBlock b).val = l.val % ringQ ^ 3 := congrArg Fin.val hb
      refine ⟨(⟨l.val / ringQ ^ 3, hltW⟩, b), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [waveIdx]
        rw [hbval, Nat.mul_comm, Nat.div_add_mod]
        exact l.isLt
      · refine Fin.ext ?_
        dsimp only [waveIdx]
        rw [hbval, Nat.mul_comm, Nat.div_add_mod]
    · intro wb hwb
      have hlt : waveIdx wb.1 wb.2 < ringRank := (Finset.mem_filter.mp hwb).2
      simp only [hlt, dite_true]
  · intro wb _ hnot
    have hge : ¬ waveIdx wb.1 wb.2 < ringRank := by simpa [S] using hnot
    simp only [hge, dite_false]

/-- Combine block index `r₁ : Fin ringB` and sub-index `i' : Fin (ringB ^ h)` into
`Fin (ringB ^ (h + 1))`. -/
@[expose] noncomputable def mkBlockIdx (h : ℕ) (r₁ : Fin ringB) (i' : Fin (ringB ^ h)) :
    Fin (ringB ^ (h + 1)) :=
  ⟨r₁.val * ringB ^ h + i'.val, by
    calc r₁.val * ringB ^ h + i'.val
        < r₁.val * ringB ^ h + ringB ^ h := by omega
      _ = (r₁.val + 1) * ringB ^ h := by ring
      _ ≤ ringB * ringB ^ h := Nat.mul_le_mul_right _ r₁.isLt
      _ = ringB ^ (h + 1) := by rw [pow_succ']⟩

@[simp] theorem mkBlockIdx_val (h : ℕ) (r₁ : Fin ringB) (i' : Fin (ringB ^ h)) :
    (mkBlockIdx h r₁ i').val = r₁.val * ringB ^ h + i'.val := rfl

/-- Injectivity of `mkBlockIdx h` as a paired function. -/
theorem mkBlockIdx_injective (h : ℕ) :
    Function.Injective (fun p : Fin ringB × Fin (ringB ^ h) => mkBlockIdx h p.1 p.2) := by
  intro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ hEq
  have hv := congrArg Fin.val hEq
  dsimp only [mkBlockIdx] at hv
  have hpos : 0 < ringB ^ h := Nat.pow_pos ringB_pos
  have hr : r₁ = r₂ := Fin.ext (by
    have hd := congrArg (· / ringB ^ h) hv
    rw [Nat.add_comm _ i₁.val, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt i₁.isLt, zero_add,
      Nat.add_comm _ i₂.val, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt i₂.isLt,
      zero_add] at hd
    exact hd)
  have hi : i₁ = i₂ := Fin.ext (by
    have hm := congrArg (· % ringB ^ h) hv
    rw [Nat.add_comm _ i₁.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₁.isLt,
      Nat.add_comm _ i₂.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₂.isLt] at hm
    exact hm)
  exact Prod.ext hr hi

/-- Component-wise injectivity of `mkBlockIdx h`. -/
theorem mkBlockIdx_inj {h : ℕ} {r₁ r₂ : Fin ringB} {i₁ i₂ : Fin (ringB ^ h)}
    (hEq : mkBlockIdx h r₁ i₁ = mkBlockIdx h r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ :=
  Prod.mk.inj (mkBlockIdx_injective h (a₁ := (r₁, i₁)) (a₂ := (r₂, i₂)) hEq)

private noncomputable def blockSendSrc (k h : ℕ) (r₁ c₁ : Fin ringB)
    (ij : Fin (ringB ^ h) × Fin (ringB ^ h)) : Coord3D (boxSide k (h + 1)) :=
  entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)

private theorem blockSendSrc_injective (k h : ℕ) (r₁ c₁ : Fin ringB) :
    Function.Injective (blockSendSrc k h r₁ c₁) := by
  intro ij₁ ij₂ hEq
  have h1 := entryCoord_injective k (h + 1) hEq
  have hi := (mkBlockIdx_inj (congrArg Prod.fst h1)).2
  have hj := (mkBlockIdx_inj (congrArg Prod.snd h1)).2
  exact Prod.ext hi hj

private noncomputable def blockSendDom (k h : ℕ) (r₁ c₁ : Fin ringB) :
    Finset (Coord3D (boxSide k (h + 1))) :=
  Finset.univ.image (blockSendSrc k h r₁ c₁)

private noncomputable def blockSendFun (k h : ℕ) (r₁ c₁ : Fin ringB)
    (p : Coord3D (boxSide k (h + 1))) : Coord3D (boxSide k (h + 1)) :=
  if hmem : ∃ ij, blockSendSrc k h r₁ c₁ ij = p then
    childPt k h childZeroBlock (entryCoord (k + 1) h (Classical.choose hmem))
  else p

private theorem blockSendFun_injOn (k h : ℕ) (r₁ c₁ : Fin ringB) :
    Set.InjOn (blockSendFun k h r₁ c₁) (blockSendDom k h r₁ c₁) := by
  have hdstInj : Function.Injective (fun ij : Fin (ringB ^ h) × Fin (ringB ^ h) =>
      childPt k h childZeroBlock (entryCoord (k + 1) h ij)) := by
    intro ij₁ ij₂ hEq
    have hlp : entryCoord (k + 1) h ij₁ = entryCoord (k + 1) h ij₂ :=
      Prod.ext
        (Fin.ext (by
          have hx := congrArg (fun p : Coord3D (boxSide k (h + 1)) => p.1.val) hEq
          simp only [childPt_fst_val, childZeroBlock_fst_val, zero_mul, zero_add] at hx
          exact hx))
        (Prod.ext
          (Fin.ext (by
            have hy := congrArg (fun p : Coord3D (boxSide k (h + 1)) => p.2.1.val) hEq
            simp only [childPt_snd_fst_val, childZeroBlock_snd_fst_val, zero_mul, zero_add] at hy
            exact hy))
          (Fin.ext (by
            have hz := congrArg (fun p : Coord3D (boxSide k (h + 1)) => p.2.2.val) hEq
            simp only [childPt_snd_snd_val, childZeroBlock_snd_snd_val, zero_mul, zero_add] at hz
            exact hz)))
    exact entryCoord_injective (k + 1) h hlp
  intro p₁ hp₁ p₂ hp₂ hEq
  obtain ⟨ij₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
  obtain ⟨ij₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
  have hex1 : ∃ ij, blockSendSrc k h r₁ c₁ ij = blockSendSrc k h r₁ c₁ ij₁ := ⟨ij₁, rfl⟩
  have hex2 : ∃ ij, blockSendSrc k h r₁ c₁ ij = blockSendSrc k h r₁ c₁ ij₂ := ⟨ij₂, rfl⟩
  simp only [blockSendFun, hex1, hex2, dite_true] at hEq
  have hch1 : Classical.choose hex1 = ij₁ :=
    blockSendSrc_injective k h r₁ c₁ (Classical.choose_spec hex1)
  have hch2 : Classical.choose hex2 = ij₂ :=
    blockSendSrc_injective k h r₁ c₁ (Classical.choose_spec hex2)
  rw [hch1, hch2] at hEq
  rw [hdstInj hEq]

/-- Permutation moving the `(r₁, c₁)` subblock of parent subgrid `G_k` to subgrid `G_{k+1}` of
child block `(0, 0, 0)`. -/
noncomputable def blockSendPerm (k h : ℕ) (r₁ c₁ : Fin ringB) :
    Equiv.Perm (Coord3D (boxSide k (h + 1))) :=
  extendPartialInj (blockSendDom k h r₁ c₁) (blockSendFun k h r₁ c₁)
    (blockSendFun_injOn k h r₁ c₁)

/-- Forward action of `blockSendPerm` on the `(r₁, c₁)` subblock entries. -/
theorem blockSendPerm_apply (k h : ℕ) (r₁ c₁ : Fin ringB)
    (ij : Fin (ringB ^ h) × Fin (ringB ^ h)) :
    blockSendPerm k h r₁ c₁ (entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2)) =
      childPt k h childZeroBlock (entryCoord (k + 1) h ij) := by
  unfold blockSendPerm
  have hp : blockSendSrc k h r₁ c₁ ij ∈ blockSendDom k h r₁ c₁ :=
    Finset.mem_image.mpr ⟨ij, Finset.mem_univ ij, rfl⟩
  change extendPartialInj _ _ _ (blockSendSrc k h r₁ c₁ ij) = _
  rw [extendPartialInj_apply _ _ _ hp]
  have hex : ∃ x, blockSendSrc k h r₁ c₁ x = blockSendSrc k h r₁ c₁ ij := ⟨ij, rfl⟩
  simp only [blockSendFun, hex, dite_true]
  rw [blockSendSrc_injective k h r₁ c₁ (Classical.choose_spec hex)]

/-- Inverse action of `blockSendPerm` on child block `(0, 0, 0)` subgrid `G_{k+1}` entries. -/
theorem blockSendPerm_symm_apply (k h : ℕ) (r₁ c₁ : Fin ringB)
    (ij : Fin (ringB ^ h) × Fin (ringB ^ h)) :
    (blockSendPerm k h r₁ c₁).symm (childPt k h childZeroBlock (entryCoord (k + 1) h ij)) =
      entryCoord k (h + 1) (mkBlockIdx h r₁ ij.1, mkBlockIdx h c₁ ij.2) := by
  rw [← blockSendPerm_apply k h r₁ c₁ ij, Equiv.symm_apply_apply]

/-! ### `RingMesh3D` Combinators and Auxiliary List Helpers -/

/-- Single-step local `RingMesh3D` program applying `f p r` at every processor `p` and reg `r`. -/
def localRing3D {L R : ℕ} (f : Coord3D L → Fin R → RingOp R) : RingMesh3D L R where
  steps := 1
  prog := fun _ p r => f p r

/-- Step count of `localRing3D` is `1`. -/
@[simp] theorem steps_localRing3D {L R : ℕ} (f : Coord3D L → Fin R → RingOp R) :
    (localRing3D f).steps = 1 := by rfl

/-- Exact single-step semantics of `localRing3D`. -/
theorem run_localRing3D {L R : ℕ} (f : Coord3D L → Fin R → RingOp R)
    (α : Type*) [Ring α] (cfg : Coord3D L → Fin R → α) (p : Coord3D L) (r : Fin R) :
    ((localRing3D f).toMesh3D α).run cfg p r =
      evalRingOp (cfg p) (fun d => (neighbor3D p d).map cfg) (f p r) := by
  rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D, steps_localRing3D,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply, RingMesh3D.trans_toMesh3D]
  rfl

/-- Sequential composition of a list of `RingMesh3D` programs. -/
def seqListRing3D {L R : ℕ} : List (RingMesh3D L R) → RingMesh3D L R
  | [] => RingMesh3D.noop L R
  | P :: Ps => P.seq (seqListRing3D Ps)

/-- Step count of `seqListRing3D` equals the sum of component step counts. -/
theorem steps_seqListRing3D {L R : ℕ} (Ps : List (RingMesh3D L R)) :
    (seqListRing3D Ps).steps = (Ps.map RingMesh3D.steps).sum := by
  induction Ps with
  | nil => simp [seqListRing3D]
  | cons P Ps ih => simp [seqListRing3D, ih]

/-- Execution of `seqListRing3D` folds `Mesh3D.run` from left to right. -/
theorem run_seqListRing3D {L R : ℕ} (Ps : List (RingMesh3D L R))
    (α : Type*) [Ring α] (cfg : Coord3D L → Fin R → α) :
    ((seqListRing3D Ps).toMesh3D α).run cfg =
      Ps.foldl (fun c P => (P.toMesh3D α).run c) cfg := by
  induction Ps generalizing cfg with
  | nil => simp [seqListRing3D]
  | cons P Ps ih => simp [seqListRing3D, RingMesh3D.toMesh3D_seq, ih]

/-- Transport a `RingMesh3D` across an equality of mesh side lengths. -/
def castRing3D {L₁ L₂ R : ℕ} (h : L₁ = L₂) (P : RingMesh3D L₁ R) : RingMesh3D L₂ R :=
  h ▸ P

/-- `castRing3D` preserves step count. -/
theorem steps_castRing3D {L₁ L₂ R : ℕ} (h : L₁ = L₂) (P : RingMesh3D L₁ R) :
    (castRing3D h P).steps = P.steps := by subst h; rfl

/-- Execution of `castRing3D` transports configurations along `h`. -/
theorem run_castRing3D {L₁ L₂ R : ℕ} (h : L₁ = L₂) (P : RingMesh3D L₁ R)
    (α : Type*) [Ring α] (cfg : Coord3D L₂ → Fin R → α) (p : Coord3D L₁) :
    ((castRing3D h P).toMesh3D α).run cfg (h ▸ p) =
      (P.toMesh3D α).run (fun q => cfg (h ▸ q)) p := by
  subst h; rfl

/-- Round-trip coordinate cast cancellation. -/
theorem castCoord3D_symm_cancel {L₁ L₂ : ℕ} (h : L₁ = L₂) (p : Coord3D L₁) :
    (h.symm ▸ (h ▸ p : Coord3D L₂) : Coord3D L₁) = p := by
  subst h; rfl

/-- Casting `gridCoord3D` across `boxSide_succ` equals `childPt`. -/
theorem castCoord3D_childPt (k h : ℕ) (b : Coord3D ringQ) (lp : Coord3D (boxSide (k + 1) h)) :
    ((boxSide_succ k h).symm ▸
      gridCoord3D (L := ringQ * boxSide (k + 1) h) 0 0 0
        ⟨by omega, by omega, by omega⟩ b lp : Coord3D (boxSide k (h + 1))) =
      childPt k h b lp := by
  have hcoord : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (q : Coord3D L₁),
      (hl ▸ q : Coord3D L₂) =
        (⟨q.1.val, hl ▸ q.1.isLt⟩, ⟨q.2.1.val, hl ▸ q.2.1.isLt⟩,
         ⟨q.2.2.val, hl ▸ q.2.2.isLt⟩) := by
    intro L₁ L₂ hl; subst hl; intro _; rfl
  rw [hcoord (boxSide_succ k h).symm]
  rfl

/-- All `(r₁, c₁)` pairs in `Fin ringB × Fin ringB` listed once each. -/
noncomputable def blockPairs : List (Fin ringB × Fin ringB) :=
  (List.finRange ringB).flatMap fun r₁ => (List.finRange ringB).map fun c₁ => (r₁, c₁)

/-- `blockPairs` has length `ringB * ringB`. -/
theorem blockPairs_length : blockPairs.length = ringB * ringB := by
  simp [blockPairs, List.length_flatMap]

/-- `blockPairs` contains no duplicate pairs. -/
theorem blockPairs_nodup : blockPairs.Nodup := by
  dsimp only [blockPairs]
  rw [List.nodup_flatMap]
  refine ⟨fun r₁ _ => (List.nodup_finRange ringB).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange ringB).pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_
  intro x hx1 hx2
  simp only [List.mem_map] at hx1 hx2
  obtain ⟨_, _, rfl⟩ := hx1
  obtain ⟨_, _, hEq⟩ := hx2
  exact hne (Prod.mk.inj hEq).1.symm

/-- Every pair `(r₁, c₁) : Fin ringB × Fin ringB` appears in `blockPairs`. -/
theorem mem_blockPairs (rc : Fin ringB × Fin ringB) : rc ∈ blockPairs := by
  simp only [blockPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨rc.1, rc.2, rfl⟩

private theorem list_map_sum_eq_finset_sum {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (L : List ι) (hnodup : L.Nodup) (f : ι → M) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [hnodup.1]), ih hnodup.2]

/-- Summing a function over a duplicate-free exhaustive list equals the `Fintype` sum. -/
theorem list_map_sum_eq_fintype_sum {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (L : List ι) (hnodup : L.Nodup) (hmem : ∀ x : ι, x ∈ L) (f : ι → M) :
    (L.map f).sum = ∑ x : ι, f x := by
  classical
  rw [list_map_sum_eq_finset_sum L hnodup f]
  have hset : L.toFinset = Finset.univ := by ext x; simp [hmem x]
  rw [hset]

end Papers.arxiv_2412_14441
