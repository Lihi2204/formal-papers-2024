module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi

/-!
# Half-Integer Nearest-Point Distance in the Permutohedral Lattice

Closed-form nearest-lattice-point squared distance in the permutohedral lattice $A^*_m$ for
mean-centered projections of half-integer vectors in $\mathbb{R}^{m+1}$, proved under standard
Lean axioms:

* If every coordinate of $w \in \mathbb{R}^{m+1}$ satisfies $2 w_k = z_k \in \mathbb{Z}$, with
  $a$ odd entries among $z_k$ and $b = m + 1 - a$ even entries, then
  $D_m(T_{m+1}(w))^2 = \frac{a b}{4(m + 1)}$.
* Boolean-parity specialization for vectors of the form $q_k + \frac{1}{2} \mathbf{1}_{f(k)}$.

## Main declarations

* `Papers.«arxiv-2408.07112».permutohedralLatticeDist_meanCenterProj_halfInt_sq`,
  `Papers.«arxiv-2408.07112».permutohedralLatticeDist_meanCenterProj_bool_sq`.

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`, Section 5,
  *Another possible generalization*).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

section HalfIntegerDistance

private theorem two_mul_dim_mul_norm_sq (m : ℕ) (u : Euclidean.zeroSumHyperplane m) :
    2 * ((m : ℝ) + 1) * ‖u‖ ^ 2 = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((u : EuclideanSpace ℝ (Fin (m + 1))) i -
        (u : EuclideanSpace ℝ (Fin (m + 1))) j) ^ 2 := by
  let uF : Fin (m + 1) → ℝ := fun i ↦ (u : EuclideanSpace ℝ (Fin (m + 1))) i
  have hsum : ∑ i : Fin (m + 1), uF i = 0 := Euclidean.sum_coe_zeroSumHyperplane u
  have hnorm : ∑ i : Fin (m + 1), uF i ^ 2 = ‖u‖ ^ 2 := by
    change ∑ i : Fin (m + 1), (u : EuclideanSpace ℝ (Fin (m + 1))) i ^ 2 =
      ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
  have hexp : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (uF i - uF j) ^ 2) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF i ^ 2) -
        2 * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF i * uF j) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF j ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF i ^ 2) = ((m : ℝ) + 1) * ‖u‖ ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, ← Finset.mul_sum, hnorm]
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF i * uF j) = 0 := by
    simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
  have h3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), uF j ^ 2) = ((m : ℝ) + 1) * ‖u‖ ^ 2 := by
    simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hexp, h1, h2, h3]; ring

private theorem sum_sdiff_sq_sub_le (m : ℕ) (S : Finset (Fin (m + 1)))
    (u : Euclidean.zeroSumHyperplane m) :
    ∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
        ((u : EuclideanSpace ℝ (Fin (m + 1))) i -
          (u : EuclideanSpace ℝ (Fin (m + 1))) j) ^ 2 ≤ ((m : ℝ) + 1) * ‖u‖ ^ 2 := by
  let uF : Fin (m + 1) → ℝ := fun i ↦ (u : EuclideanSpace ℝ (Fin (m + 1))) i
  let T : Finset (Fin (m + 1)) := Finset.univ \ S
  have hsplit : ∀ f : Fin (m + 1) → ℝ,
      (∑ k : Fin (m + 1), f k) = (∑ k ∈ S, f k) + (∑ k ∈ T, f k) := fun f ↦
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hdouble : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (uF i - uF j) ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S, (uF i - uF j) ^ 2) + (∑ i ∈ S, ∑ j ∈ T, (uF i - uF j) ^ 2) +
        (∑ i ∈ T, ∑ j ∈ S, (uF i - uF j) ^ 2) + (∑ i ∈ T, ∑ j ∈ T, (uF i - uF j) ^ 2) := by
    rw [hsplit]; simp_rw [hsplit (fun j ↦ (uF _ - uF j) ^ 2), Finset.sum_add_distrib]; ring
  have hswap : (∑ i ∈ T, ∑ j ∈ S, (uF i - uF j) ^ 2) = ∑ i ∈ S, ∑ j ∈ T, (uF i - uF j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hSS : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (uF i - uF j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hTT : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, (uF i - uF j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2le : 2 * (∑ i ∈ S, ∑ j ∈ T, (uF i - uF j) ^ 2) ≤ 2 * ((m : ℝ) + 1) * ‖u‖ ^ 2 := by
    rw [two_mul_dim_mul_norm_sq, hdouble, hswap]; linarith
  linarith

/-- Exact squared-distance formula from `Euclidean.meanCenterProj m w` to the permutohedral
lattice `A^*_m` when every coordinate of `w : EuclideanSpace ℝ (Fin (m + 1))` is a half-integer
(`2 * w k = z k` for `z k : ℤ`): letting `a` be the number of indices `k` with `¬ Even (z k)` and
`b = m + 1 - a`, the squared distance equals `a * b / (4 * (m + 1))`. -/
theorem permutohedralLatticeDist_meanCenterProj_halfInt_sq (m : ℕ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (z : Fin (m + 1) → ℤ)
    (hz : ∀ k : Fin (m + 1), 2 * w k = z k) :
    let a : ℕ := (Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ Even (z k)).card
    let b : ℕ := m + 1 - a
    Euclidean.permutohedralLatticeDist m (Euclidean.meanCenterProj m w) ^ 2 =
      (a : ℝ) * (b : ℝ) / (4 * ((m : ℝ) + 1)) := by
  classical
  intro a b
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ Even (z k)
  let T : Finset (Fin (m + 1)) := Finset.univ \ S
  have ha_def : a = S.card := rfl
  have ha_le : a ≤ m + 1 := by simpa [ha_def] using (Finset.card_le_univ S)
  have hbR : (b : ℝ) = (m : ℝ) + 1 - (a : ℝ) := by
    have hb_eq : b = m + 1 - a := rfl
    rw [hb_eq, Nat.cast_sub ha_le, Nat.cast_add, Nat.cast_one]
  have hT_card : T.card = b := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ← ha_def]
  let q : Fin (m + 1) → ℤ := fun k ↦ z k / 2
  have hw_decomp : ∀ k : Fin (m + 1), w k - (q k : ℝ) = if k ∈ S then (1 / 2 : ℝ) else 0 := by
    intro k
    have hdiv : 2 * q k + z k % 2 = z k := Int.mul_ediv_add_emod (z k) 2
    by_cases hk : k ∈ S
    · have hmod : z k % 2 = 1 := Int.not_even_iff.1 (Finset.mem_filter.1 hk).2
      have hz_eq : (z k : ℝ) = 2 * (q k : ℝ) + 1 := by exact_mod_cast (hmod ▸ hdiv).symm
      simp only [hk, ↓reduceIte]; linarith [hz k]
    · have hev : Even (z k) := by
        by_contra hnot; exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, hnot⟩)
      have hmod : z k % 2 = 0 := Int.even_iff.1 hev
      have hz_eq : (z k : ℝ) = 2 * (q k : ℝ) := by
        have h2 : 2 * q k = z k := by omega
        exact_mod_cast h2.symm
      simp only [hk, ↓reduceIte]; linarith [hz k]
  let y : Euclidean.zeroSumHyperplane m :=
    Euclidean.meanCenterProj m (WithLp.toLp 2 fun k ↦ (q k : ℝ))
  have hy_mem : y ∈ Euclidean.permutohedralLattice m :=
    Euclidean.meanCenterProj_intCast_mem_permutohedralLattice m q
  let zStar : Euclidean.zeroSumHyperplane m := Euclidean.meanCenterProj m w - y
  have hzStar_eq : zStar = Euclidean.meanCenterProj m (w - WithLp.toLp 2 fun k ↦ (q k : ℝ)) :=
    (map_sub (Euclidean.meanCenterProj m) w _).symm
  have hsum_diff :
      ∑ j : Fin (m + 1), (w - WithLp.toLp 2 fun k ↦ (q k : ℝ)) j = (a : ℝ) / 2 := by
    have hterm : ∀ j : Fin (m + 1),
        (w - WithLp.toLp 2 fun k ↦ (q k : ℝ)) j = if j ∈ S then (1 / 2 : ℝ) else 0 := hw_decomp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ← ha_def]; ring
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
  have hzStar_mem : ∀ k ∈ S,
      (zStar : EuclideanSpace ℝ (Fin (m + 1))) k = (b : ℝ) / (2 * ((m : ℝ) + 1)) := by
    intro k hk
    rw [hzStar_eq, Euclidean.coe_meanCenterProj_apply, hsum_diff, PiLp.sub_apply, hw_decomp k]
    simp only [hk, ↓reduceIte, hbR]; field_simp
  have hzStar_notMem : ∀ k ∈ T,
      (zStar : EuclideanSpace ℝ (Fin (m + 1))) k = -(a : ℝ) / (2 * ((m : ℝ) + 1)) := by
    intro k hk
    rw [hzStar_eq, Euclidean.coe_meanCenterProj_apply, hsum_diff, PiLp.sub_apply, hw_decomp k]
    simp only [(Finset.mem_sdiff.1 hk).2, ↓reduceIte]; field_simp; ring
  have hnorm_sq : ‖zStar‖ ^ 2 = (a : ℝ) * (b : ℝ) / (4 * ((m : ℝ) + 1)) := by
    change ‖(zStar : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_sum : (∑ k ∈ S, ((zStar : EuclideanSpace ℝ (Fin (m + 1))) k) ^ 2) =
        (a : ℝ) * ((b : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hzStar_mem k hk], Finset.sum_const,
        nsmul_eq_mul, ← ha_def]
    have hT_sum : (∑ k ∈ T, ((zStar : EuclideanSpace ℝ (Fin (m + 1))) k) ^ 2) =
        (b : ℝ) * (-(a : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hzStar_notMem k hk], Finset.sum_const,
        nsmul_eq_mul, hT_card]
    change (∑ k ∈ T, _) + (∑ k ∈ S, _) = _
    rw [hT_sum, hS_sum]
    have hab : (a : ℝ) + (b : ℝ) = (m : ℝ) + 1 := by linarith [hbR]
    field_simp; rw [hab]; ring
  have hvor : zStar ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice m) := by
    rw [ZLattice.mem_voronoiCell_iff]
    intro u hu
    have hinner : 2 * ((m : ℝ) + 1) * ⟪zStar, u⟫ = ∑ i ∈ S, ∑ j ∈ T,
        ((u : EuclideanSpace ℝ (Fin (m + 1))) i - (u : EuclideanSpace ℝ (Fin (m + 1))) j) := by
      change 2 * ((m : ℝ) + 1) *
        ⟪(zStar : EuclideanSpace ℝ (Fin (m + 1))), (u : EuclideanSpace ℝ (Fin (m + 1)))⟫ = _
      rw [PiLp.inner_apply, ← Finset.sum_sdiff (Finset.subset_univ S)]
      simp_rw [RCLike.inner_apply, conj_trivial]
      have hS_in : (∑ i ∈ S, (u : EuclideanSpace ℝ (Fin (m + 1))) i *
            (zStar : EuclideanSpace ℝ (Fin (m + 1))) i) =
          ((b : ℝ) / (2 * ((m : ℝ) + 1))) * ∑ i ∈ S, (u : EuclideanSpace ℝ (Fin (m + 1))) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hzStar_mem i hi, mul_comm]
      have hT_in : (∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j *
            (zStar : EuclideanSpace ℝ (Fin (m + 1))) j) =
          (-(a : ℝ) / (2 * ((m : ℝ) + 1))) * ∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hzStar_notMem j hj, mul_comm]
      change 2 * ((m : ℝ) + 1) * ((∑ j ∈ T, _) + (∑ i ∈ S, _)) = _
      rw [hT_in, hS_in]
      have hmul : 2 * ((m : ℝ) + 1) *
            ((-(a : ℝ) / (2 * ((m : ℝ) + 1))) * ∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j +
             ((b : ℝ) / (2 * ((m : ℝ) + 1))) * ∑ i ∈ S, (u : EuclideanSpace ℝ (Fin (m + 1))) i) =
          (b : ℝ) * ∑ i ∈ S, (u : EuclideanSpace ℝ (Fin (m + 1))) i -
            (a : ℝ) * ∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j := by field_simp; ring
      rw [hmul]
      have h1 : (b : ℝ) * ∑ i ∈ S, (u : EuclideanSpace ℝ (Fin (m + 1))) i =
          ∑ i ∈ S, ∑ _j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) i := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, hT_card, ← Finset.mul_sum]
      have h2 : (a : ℝ) * ∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j =
          ∑ i ∈ S, ∑ j ∈ T, (u : EuclideanSpace ℝ (Fin (m + 1))) j := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_const, nsmul_eq_mul, ← ha_def, ← Finset.mul_sum]
      rw [h1, h2]; simp only [Finset.sum_sub_distrib]
    have hdiff_nonneg : 0 ≤ ((m : ℝ) + 1) * (‖u‖ ^ 2 - 2 * ⟪zStar, u⟫) := by
      have hle := sum_sdiff_sq_sub_le m S u
      change ∑ i ∈ S, ∑ j ∈ T, _ ≤ _ at hle
      have hring : (∑ i ∈ S, ∑ j ∈ T,
            ((u : EuclideanSpace ℝ (Fin (m + 1))) i - (u : EuclideanSpace ℝ (Fin (m + 1))) j) *
            (((u : EuclideanSpace ℝ (Fin (m + 1))) i -
              (u : EuclideanSpace ℝ (Fin (m + 1))) j) - 1)) =
          (∑ i ∈ S, ∑ j ∈ T,
            ((u : EuclideanSpace ℝ (Fin (m + 1))) i -
              (u : EuclideanSpace ℝ (Fin (m + 1))) j) ^ 2) -
          (∑ i ∈ S, ∑ j ∈ T,
            ((u : EuclideanSpace ℝ (Fin (m + 1))) i -
              (u : EuclideanSpace ℝ (Fin (m + 1))) j)) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hsub_ge : ∑ i ∈ S, ∑ j ∈ T,
            ((u : EuclideanSpace ℝ (Fin (m + 1))) i - (u : EuclideanSpace ℝ (Fin (m + 1))) j) *
            (((u : EuclideanSpace ℝ (Fin (m + 1))) i -
              (u : EuclideanSpace ℝ (Fin (m + 1))) j) - 1) ≤
          ((m : ℝ) + 1) * (‖u‖ ^ 2 - 2 * ⟪zStar, u⟫) := by rw [hring, ← hinner]; linarith
      refine le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) hsub_ge
      obtain ⟨k, hk⟩ := Euclidean.mem_permutohedralLattice_iff.1 hu i j
      rw [hk]
      have hk_int : (0 : ℤ) ≤ k * (k - 1) := by rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith
      exact_mod_cast hk_int
    have hinner_le : 2 * ⟪zStar, u⟫ ≤ ‖u‖ ^ 2 := by
      have hpos := nonneg_of_mul_nonneg_right hdiff_nonneg hm1_pos
      change 2 * ⟪zStar, u⟫ ≤ ‖u‖ ^ 2; linarith
    have hsq : ‖zStar‖ ^ 2 ≤ ‖zStar - u‖ ^ 2 := by
      rw [norm_sub_sq_real (x := zStar) (y := u)]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hdist_eq : Euclidean.permutohedralLatticeDist m zStar = ‖zStar‖ :=
    ((Euclidean.mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist m zStar).1 hvor).symm
  rw [← Euclidean.permutohedralLatticeDist_sub_mem m (Euclidean.meanCenterProj m w) hy_mem]
  change Euclidean.permutohedralLatticeDist m zStar ^ 2 = _
  rw [hdist_eq, hnorm_sq]

/-- Boolean-parity version of the half-integer distance formula in $A^*_m$: if each coordinate
`w k` has the form `q k + (if f k then 1 / 2 else 0)` for `q k : ℤ` and `f k : Bool`, then
`permutohedralLatticeDist m (meanCenterProj m w) ^ 2 = a * b / (4 * (m + 1))` where `a` is the
count of `k` with `f k = true` and `b = m + 1 - a`. -/
theorem permutohedralLatticeDist_meanCenterProj_bool_sq (m : ℕ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (f : Fin (m + 1) → Bool)
    (hf : ∀ k : Fin (m + 1), ∃ q : ℤ, w k = (q : ℝ) + if f k then (1 / 2 : ℝ) else 0) :
    let a : ℕ := (Finset.univ.filter fun k : Fin (m + 1) ↦ f k = true).card
    let b : ℕ := m + 1 - a
    Euclidean.permutohedralLatticeDist m (Euclidean.meanCenterProj m w) ^ 2 =
      (a : ℝ) * (b : ℝ) / (4 * ((m : ℝ) + 1)) := by
  choose q hq using hf
  let z : Fin (m + 1) → ℤ := fun k ↦ 2 * q k + if f k then 1 else 0
  have hz : ∀ k : Fin (m + 1), 2 * w k = z k := fun k ↦ by
    rw [hq k]; dsimp only [z]; cases f k <;> simp; ring
  have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ Even (z k)) =
      Finset.univ.filter fun k : Fin (m + 1) ↦ f k = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
    cases hf_k : f k <;> simp
  simpa only [hfilt] using permutohedralLatticeDist_meanCenterProj_halfInt_sq m w z hz

end HalfIntegerDistance

end Papers.arxiv_2408_07112

end
