module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.Defs

import Mathlib.Topology.Sequences

/-!
# Conditional Existence of the Convex Peano Curve and Prefix-Suffix Doubling

Formalizes Chapter 2 (conditional construction of a non-resting convex Peano curve from a refining
hierarchy of set populations with vanishing maximum cell diameter) and the Section 1.2 Pach–Rogers
prefix-suffix doubling construction under standard Lean axioms.

## Main declarations

* `subinterval`, `subinterval_def`, `mem_subinterval_iff`, `subinterval_nonempty`,
  `iUnion_subinterval`, `subinterval_eq_biUnion`, `strictSubinterval_subset_interior_subinterval`,
  `eq_of_mem_subinterval_of_lt`: equal closed subintervals $I(j; K) = [K/N, (K+1)/N]$ of $[0, 1]$,
  covering, block refinement, interior inclusion, and index uniqueness on open subintervals.
* `cell_eq_biUnion_of_le`, `tendsto_N_atTop`, `closure_inter_eq_of_subinterval_inter_nonempty`,
  `subset_closure_of_subinterval_inter_nonempty`, `closure_eq_of_subinterval_inter_nonempty`:
  multi-step block refinement, unbounded growth $N(j) \to \infty$, and the subinterval intersection
  density criterion.
* `exists_continuous_subinterval_image_eq`: continuous parameterization $f : [0, 1] \to T$ mapping
  every subinterval $I(j; K)$ onto $t(j; K)$.
* `exists_nonResting_convexPeanoCurve_of_populations`: existence of a non-resting convex Peano
  curve filling $T \in \mathcal{T}$ from a refining sequence of set populations with diameters
  tending to zero.
* `pachRogersDouble`, `pachRogersDouble_continuous_surjective_convex`: the Pach–Rogers doubling
  map $f_1$ turning prefix-convexity $f([0, \alpha])$ into simultaneous convexity of
  $f_1([0, \alpha])$ and $f_1([\beta, 1])$.

## Source correspondence

* `pachRogersDouble`, `pachRogersDouble_continuous_surjective_convex`: Section 1.2 remark,
  `main.tex` lines 271–278.
* `subinterval`, `cell_eq_biUnion_of_le`, `closure_inter_eq_of_subinterval_inter_nonempty`:
  , `main.tex` lines 579–589.
* `exists_continuous_subinterval_image_eq`: Step I, ,
  `main.tex` lines 572–595.
* `exists_nonResting_convexPeanoCurve_of_populations`:  and Step II,
  `main.tex` lines 530–628.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. Equal subintervals $I(j; K)$ of $[0, 1]$ -/

/-- The $K$-th closed subinterval $[K/N, (K+1)/N]$ of $[0, 1]$ for $0 \le K < N$. -/
noncomputable def subinterval (N : ℕ) (K : Fin N) : Set (Set.Icc (0 : ℝ) 1) :=
  { u : Set.Icc (0 : ℝ) 1 | (K.val : ℝ) / (N : ℝ) ≤ u.1 ∧ u.1 ≤ ((K.val : ℝ) + 1) / (N : ℝ) }

theorem subinterval_def (N : ℕ) (K : Fin N) :
    subinterval N K =
      { u : Set.Icc (0 : ℝ) 1 |
        (K.val : ℝ) / (N : ℝ) ≤ u.1 ∧ u.1 ≤ ((K.val : ℝ) + 1) / (N : ℝ) } := by rfl

@[simp, grind =]
theorem mem_subinterval_iff {N : ℕ} {K : Fin N} {u : Set.Icc (0 : ℝ) 1} :
    u ∈ subinterval N K ↔ (K.val : ℝ) / (N : ℝ) ≤ u.1 ∧ u.1 ≤ ((K.val : ℝ) + 1) / (N : ℝ) := by rfl

theorem isClosed_subinterval (N : ℕ) (K : Fin N) : IsClosed (subinterval N K) := by
  change IsClosed (Subtype.val ⁻¹' Set.Icc ((K.val : ℝ) / (N : ℝ)) (((K.val : ℝ) + 1) / (N : ℝ)))
  exact isClosed_Icc.preimage continuous_subtype_val

theorem isCompact_subinterval (N : ℕ) (K : Fin N) : IsCompact (subinterval N K) :=
  (isClosed_subinterval N K).isCompact

private noncomputable def subintervalMidpoint (N : ℕ) (K : Fin N) : Set.Icc (0 : ℝ) 1 :=
  ⟨((K.val : ℝ) + 1 / 2) / (N : ℝ), by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt K.isLt)
    have hK : (K.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt K.isLt
    exact ⟨div_nonneg (by positivity) hN.le, (div_le_one hN).mpr (by linarith)⟩⟩

private theorem subintervalMidpoint_lt (N : ℕ) (K : Fin N) :
    (K.val : ℝ) / (N : ℝ) < (subintervalMidpoint N K).1 ∧
      (subintervalMidpoint N K).1 < ((K.val : ℝ) + 1) / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt K.isLt)
  dsimp only [subintervalMidpoint]
  exact ⟨div_lt_div_of_pos_right (by linarith) hN, div_lt_div_of_pos_right (by linarith) hN⟩

theorem subinterval_nonempty (N : ℕ) (K : Fin N) : (subinterval N K).Nonempty :=
  ⟨subintervalMidpoint N K, (subintervalMidpoint_lt N K).1.le, (subintervalMidpoint_lt N K).2.le⟩

/-- Canonical index $K_u = \min(N - 1, \lfloor u N \rfloor)$ placing $u \in [0, 1]$ in
`subinterval N K_u`. -/
private noncomputable def subintervalIndex (N : ℕ) (hN : 0 < N) (u : Set.Icc (0 : ℝ) 1) : Fin N :=
  ⟨min (N - 1) ⌊u.1 * (N : ℝ)⌋₊, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩

private theorem mem_subinterval_subintervalIndex {N : ℕ} (hN : 0 < N) (u : Set.Icc (0 : ℝ) 1) :
    u ∈ subinterval N (subintervalIndex N hN u) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hu0 : 0 ≤ u.1 * (N : ℝ) := mul_nonneg u.2.1 hNR.le
  rw [mem_subinterval_iff]; dsimp only [subintervalIndex]
  constructor
  · rw [div_le_iff₀ hNR]
    exact (Nat.cast_le.mpr (min_le_right (N - 1) ⌊u.1 * (N : ℝ)⌋₊)).trans (Nat.floor_le hu0)
  · rw [le_div_iff₀ hNR]
    rcases le_total (N - 1) ⌊u.1 * (N : ℝ)⌋₊ with hmin | hmin
    · rw [min_eq_left hmin]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      rw [hN1]; exact mul_le_of_le_one_left hNR.le u.2.2
    · rw [min_eq_right hmin]
      exact (Nat.lt_floor_add_one (u.1 * (N : ℝ))).le

private theorem subintervalIndex_mono {N : ℕ} (hN : 0 < N) {u₁ u₂ : Set.Icc (0 : ℝ) 1}
    (hle : u₁.1 ≤ u₂.1) : subintervalIndex N hN u₁ ≤ subintervalIndex N hN u₂ := by
  rw [Fin.le_def]; dsimp only [subintervalIndex]
  exact min_le_min_left (N - 1)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N)))

theorem iUnion_subinterval {N : ℕ} (hN : 0 < N) :
    (⋃ K : Fin N, subinterval N K) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun u ↦
    Set.mem_iUnion.mpr ⟨subintervalIndex N hN u, mem_subinterval_subintervalIndex hN u⟩

/-- Exact characterization of subinterval inclusion when $N_2 = N_1 m$. -/
theorem subinterval_subset_iff {N₁ N₂ m : ℕ} (hN₁ : 0 < N₁) (hm : 0 < m) (hN₂ : N₂ = N₁ * m)
    {K₁ : Fin N₁} {K₂ : Fin N₂} :
    subinterval N₂ K₂ ⊆ subinterval N₁ K₁ ↔
      K₁.val * m ≤ K₂.val ∧ K₂.val < (K₁.val + 1) * m := by
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN₂R : (N₂ : ℝ) = (N₁ : ℝ) * (m : ℝ) := by exact_mod_cast hN₂
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := hN₂R ▸ mul_pos hN₁R hmR
  constructor
  · intro hsub
    have hmid_in := mem_subinterval_iff.mp
      (hsub ⟨(subintervalMidpoint_lt N₂ K₂).1.le, (subintervalMidpoint_lt N₂ K₂).2.le⟩)
    dsimp only [subintervalMidpoint] at hmid_in
    rcases hmid_in with ⟨hlo, hhi⟩
    rw [div_le_div_iff₀ hN₁R hN₂_pos, hN₂R] at hlo
    rw [div_le_div_iff₀ hN₂_pos hN₁R, hN₂R] at hhi
    have hlo' : ((K₁.val * m : ℕ) : ℝ) ≤ (K₂.val : ℝ) + 1 / 2 := by push_cast; nlinarith
    have hhi' : (K₂.val : ℝ) + 1 / 2 ≤ (((K₁.val + 1) * m : ℕ) : ℝ) := by push_cast; nlinarith
    refine ⟨?_, by exact_mod_cast (by linarith : (K₂.val : ℝ) < (((K₁.val + 1) * m : ℕ) : ℝ))⟩
    by_contra hlt
    have hsuccR : (K₂.val : ℝ) + 1 ≤ ((K₁.val * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (not_le.mp hlt)
    linarith
  · rintro ⟨hlo, hhi⟩ u hu
    rw [mem_subinterval_iff] at hu ⊢
    have hloR : (K₁.val : ℝ) * (m : ℝ) ≤ (K₂.val : ℝ) := by exact_mod_cast hlo
    have hhiR : (K₂.val : ℝ) + 1 ≤ ((K₁.val : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hhi
    exact ⟨le_trans (by rw [div_le_div_iff₀ hN₁R hN₂_pos, hN₂R]; nlinarith) hu.1,
      hu.2.trans (by rw [div_le_div_iff₀ hN₂_pos hN₁R, hN₂R]; nlinarith)⟩

/-- Contiguous union of subintervals $[K_1/N, (K_2+1)/N]$ for $K_1 \le K_2$. -/
theorem biUnion_Icc_subinterval {N : ℕ} {K₁ K₂ : Fin N} (hle : K₁ ≤ K₂) :
    (⋃ i ∈ Finset.Icc K₁ K₂, subinterval N i) =
      { u : Set.Icc (0 : ℝ) 1 |
        (K₁.val : ℝ) / (N : ℝ) ≤ u.1 ∧ u.1 ≤ ((K₂.val : ℝ) + 1) / (N : ℝ) } := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt K₁.isLt)
  ext u
  simp only [Set.mem_iUnion, Finset.mem_Icc, mem_subinterval_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, ⟨hi₁, hi₂⟩, hu₁, hu₂⟩
    have hi₁R : (K₁.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hi₁)
    have hi₂R : (i.val : ℝ) + 1 ≤ (K₂.val : ℝ) + 1 := by
      linarith [Nat.cast_le (α := ℝ).mpr (Fin.le_def.mp hi₂)]
    exact ⟨(div_le_div_of_nonneg_right hi₁R hNR.le).trans hu₁,
      hu₂.trans (div_le_div_of_nonneg_right hi₂R hNR.le)⟩
  · rintro ⟨hu₁, hu₂⟩
    let k_nat : ℕ := min K₂.val ⌊u.1 * (N : ℝ)⌋₊
    have hk_lt : k_nat < N := lt_of_le_of_lt (min_le_left _ _) K₂.isLt
    have hk_ge : K₁.val ≤ k_nat :=
      le_min (Fin.le_def.mp hle) (Nat.le_floor ((div_le_iff₀ hNR).mp hu₁))
    refine ⟨⟨k_nat, hk_lt⟩, ⟨Fin.le_def.mpr hk_ge, Fin.le_def.mpr (min_le_left _ _)⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hNR]; dsimp only
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg u.2.1 hNR.le))
    · rw [le_div_iff₀ hNR]; dsimp only [k_nat]
      rcases le_total K₂.val ⌊u.1 * (N : ℝ)⌋₊ with hmin | hmin
      · rw [min_eq_left hmin]; exact (le_div_iff₀ hNR).mp hu₂
      · rw [min_eq_right hmin]; exact (Nat.lt_floor_add_one (u.1 * (N : ℝ))).le

/-- Block refinement of equal subintervals when $N(j + 1) = N(j) n(j)$. -/
theorem subinterval_eq_biUnion {N n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j)
    (hN_mul : ∀ j, N (j + 1) = N j * n j) (j : ℕ) (K : Fin (N j)) :
    subinterval (N j) K =
      ⋃ (k : Fin (N (j + 1))) (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j),
        subinterval (N (j + 1)) k := by
  have hk_lo_lt : K.val * n j < N (j + 1) :=
    (hN_mul j) ▸ Nat.mul_lt_mul_of_pos_right K.isLt (hn_pos j)
  have hk_hi_lt : (K.val + 1) * n j - 1 < N (j + 1) := by
    rw [hN_mul j]
    exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) (hn_pos j)) zero_lt_one)
      (Nat.mul_le_mul_right (n j) (Nat.succ_le_of_lt K.isLt))
  let k₁ : Fin (N (j + 1)) := ⟨K.val * n j, hk_lo_lt⟩
  let k₂ : Fin (N (j + 1)) := ⟨(K.val + 1) * n j - 1, hk_hi_lt⟩
  have hpos_block : 1 ≤ (K.val + 1) * n j := Nat.mul_pos (Nat.succ_pos _) (hn_pos j)
  have hk₁₂ : k₁ ≤ k₂ := by
    rw [Fin.le_def]; dsimp only [k₁, k₂]
    have hn1 : 1 ≤ n j := hn_pos j
    have hmul : K.val * n j + n j = (K.val + 1) * n j := by ring
    omega
  have h_iUnion :
      (⋃ (k : Fin (N (j + 1))) (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j),
        subinterval (N (j + 1)) k) =
        ⋃ k ∈ Finset.Icc k₁ k₂, subinterval (N (j + 1)) k := by
    ext u
    simp only [Set.mem_iUnion, Finset.mem_Icc, Fin.le_def, exists_prop, k₁, k₂]
    refine exists_congr fun k ↦ and_congr_left fun _ ↦ ?_
    omega
  rw [h_iUnion, biUnion_Icc_subinterval hk₁₂, subinterval_def]
  have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (hn_pos j)
  have hN1R : (N (j + 1) : ℝ) = (N j : ℝ) * (n j : ℝ) := by exact_mod_cast hN_mul j
  have hl : (k₁.val : ℝ) / (N (j + 1) : ℝ) = (K.val : ℝ) / (N j : ℝ) := by
    dsimp only [k₁]; rw [hN1R, Nat.cast_mul, mul_div_mul_right _ _ hnjR.ne']
  have hr : ((k₂.val : ℝ) + 1) / (N (j + 1) : ℝ) = ((K.val : ℝ) + 1) / (N j : ℝ) := by
    dsimp only [k₂]
    have hsub : (((K.val + 1) * n j - 1 : ℕ) : ℝ) + 1 = ((K.val : ℝ) + 1) * (n j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos_block
    rw [hsub, hN1R, mul_div_mul_right _ _ hnjR.ne']
  rw [hl, hr]

/-- The open subinterval $(K/N, (K+1)/N)$ lies inside the interior of `subinterval N K`. -/
theorem strictSubinterval_subset_interior_subinterval (N : ℕ) (K : Fin N) :
    { u : Set.Icc (0 : ℝ) 1 | (K.val : ℝ) / (N : ℝ) < u.1 ∧ u.1 < ((K.val : ℝ) + 1) / (N : ℝ) } ⊆
      interior (subinterval N K) := by
  refine interior_maximal (fun u hu ↦ ⟨hu.1.le, hu.2.le⟩) ?_
  change IsOpen (Subtype.val ⁻¹' Set.Ioo ((K.val : ℝ) / (N : ℝ)) (((K.val : ℝ) + 1) / (N : ℝ)))
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- Any point strictly inside $(K_0/N, (K_0+1)/N)$ belongs to `subinterval N K` only for
$K = K_0$. -/
theorem eq_of_mem_subinterval_of_lt {N : ℕ} {K₀ K : Fin N} {u : Set.Icc (0 : ℝ) 1}
    (hlo : (K₀.val : ℝ) / (N : ℝ) < u.1) (hhi : u.1 < ((K₀.val : ℝ) + 1) / (N : ℝ))
    (hu : u ∈ subinterval N K) : K = K₀ := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt K₀.isLt)
  rw [mem_subinterval_iff] at hu
  have h1 : K₀.val < K.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hNR).mp (hlo.trans_le hu.2)
  have h2 : K.val < K₀.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hNR).mp (hu.1.trans_lt hhi)
  exact Fin.ext (by omega)

private theorem closure_strictSubinterval (N : ℕ) (K : Fin N) :
    closure { u : Set.Icc (0 : ℝ) 1 |
      (K.val : ℝ) / (N : ℝ) < u.1 ∧ u.1 < ((K.val : ℝ) + 1) / (N : ℝ) } = subinterval N K := by
  refine Set.Subset.antisymm
    ((isClosed_subinterval N K).closure_subset_iff.mpr fun u hu ↦ ⟨hu.1.le, hu.2.le⟩) fun u hu ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m := subintervalMidpoint N K
  have hm := subintervalMidpoint_lt N K
  rw [mem_subinterval_iff] at hu
  let θ : ℝ := min (1 / 2) (ε / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hε)
  have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let v_val : ℝ := (1 - θ) * u.1 + θ * m.1
  have hv_lo : (K.val : ℝ) / (N : ℝ) < v_val := by
    calc (K.val : ℝ) / (N : ℝ)
        = (1 - θ) * ((K.val : ℝ) / (N : ℝ)) + θ * ((K.val : ℝ) / (N : ℝ)) := by ring
      _ < (1 - θ) * u.1 + θ * m.1 := by nlinarith [hu.1, hm.1]
  have hv_hi : v_val < ((K.val : ℝ) + 1) / (N : ℝ) := by
    calc (1 - θ) * u.1 + θ * m.1
        < (1 - θ) * (((K.val : ℝ) + 1) / (N : ℝ)) + θ * (((K.val : ℝ) + 1) / (N : ℝ)) := by
          nlinarith [hu.2, hm.2]
      _ = ((K.val : ℝ) + 1) / (N : ℝ) := by ring
  let v : Set.Icc (0 : ℝ) 1 := ⟨v_val, by nlinarith [u.2.1, m.2.1], by nlinarith [u.2.2, m.2.2]⟩
  refine ⟨v, ⟨hv_lo, hv_hi⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hdiff : u.1 - v.1 = θ * (u.1 - m.1) := by dsimp only [v, v_val]; ring
  have habs_um : |u.1 - m.1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [u.2.1, m.2.2], by linarith [u.2.2, m.2.1]⟩
  rw [hdiff, abs_mul, abs_of_pos hθ_pos]
  calc θ * |u.1 - m.1| ≤ θ * 1 := mul_le_mul_of_nonneg_left habs_um hθ_pos.le
    _ ≤ ε / 2 := by linarith [min_le_right (1 / 2) (ε / 2)]
    _ < ε := half_lt_self hε

/-- Every `subinterval N K` equals the closure of its subspace interior. -/
theorem closure_interior_subinterval (N : ℕ) (K : Fin N) :
    closure (interior (subinterval N K)) = subinterval N K :=
  Set.Subset.antisymm ((isClosed_subinterval N K).closure_subset_iff.mpr interior_subset) <|
    (closure_strictSubinterval N K).symm.subset.trans
      (closure_mono (strictSubinterval_subset_interior_subinterval N K))

/-! ### 2. Multi-step refinement, $N(j) \to \infty$, and density criterion -/

private theorem exists_mul_of_le {N n : ℕ → ℕ} (hn_pos : ∀ j, 0 < n j)
    (hN_mul : ∀ j, N (j + 1) = N j * n j) {j₀ j : ℕ} (hj : j₀ ≤ j) :
    ∃ m : ℕ, 0 < m ∧ N j = N j₀ * m := by
  induction hj with
  | refl => exact ⟨1, zero_lt_one, (Nat.mul_one _).symm⟩
  | @step k _ ih =>
    rcases ih with ⟨m, hm, hk⟩
    exact ⟨m * n k, Nat.mul_pos hm (hn_pos k), by rw [hN_mul k, hk, Nat.mul_assoc]⟩

private theorem div_range_of_lt_mul {k N n : ℕ} (hn : 0 < n) (hk : k < N * n) :
    k / n < N ∧ (k / n) * n ≤ k ∧ k < (k / n + 1) * n := by
  have hlt_N : k / n < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod := Nat.div_add_mod k n
  have hlt_mod := Nat.mod_lt k hn
  have hmul1 : (k / n + 1) * n = n * (k / n) + n := by ring
  have hmul0 : (k / n) * n = n * (k / n) := Nat.mul_comm _ _
  exact ⟨hlt_N, by omega, by omega⟩

/-- Multi-step cell refinement indexed by subinterval inclusion for $j \ge j_0$. -/
theorem cell_eq_biUnion_of_le {N n : ℕ → ℕ} {t : ∀ j : ℕ, Fin (N j) → Set Plane}
    (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j) (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    {j₀ j : ℕ} (hj : j₀ ≤ j) (K₀ : Fin (N j₀)) :
    t j₀ K₀ = ⋃ (K : Fin (N j)) (_ : subinterval (N j) K ⊆ subinterval (N j₀) K₀), t j K := by
  induction hj with
  | refl =>
    ext x; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ⟨K₀, Set.Subset.rfl, hx⟩, fun ⟨K, hsub, hx⟩ ↦ ?_⟩
    have hmid := subintervalMidpoint_lt (N j₀) K
    exact (eq_of_mem_subinterval_of_lt hmid.1 hmid.2 (hsub ⟨hmid.1.le, hmid.2.le⟩)) ▸ hx
  | @step j hj₀ ih =>
    rw [ih]; ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K, hsub, hx⟩
      rw [href j K] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hk_range, hxk⟩
      exact ⟨k, ((subinterval_subset_iff (hN_pos j) (hn_pos j) (hN_mul j)).mpr hk_range).trans hsub,
        hxk⟩
    · rintro ⟨k, hsub_k, hxk⟩
      obtain ⟨m, hm_pos, hNj⟩ := exists_mul_of_le hn_pos hN_mul hj₀
      have hN1 : N (j + 1) = N j₀ * (m * n j) := by rw [hN_mul j, hNj, Nat.mul_assoc]
      have hk_range0 :=
        (subinterval_subset_iff (hN_pos j₀) (Nat.mul_pos hm_pos (hn_pos j)) hN1).mp hsub_k
      obtain ⟨hdiv_lt, hk_in_K⟩ :=
        div_range_of_lt_mul (hn_pos j) (Nat.lt_of_lt_of_eq k.isLt (hN_mul j))
      let K : Fin (N j) := ⟨k.val / n j, hdiv_lt⟩
      have hK_in_K₀ : K₀.val * m ≤ K.val ∧ K.val < (K₀.val + 1) * m :=
        ⟨(Nat.le_div_iff_mul_le (hn_pos j)).mpr (by simpa [Nat.mul_assoc] using hk_range0.1),
          (Nat.div_lt_iff_lt_mul (hn_pos j)).mpr (by simpa [Nat.mul_assoc] using hk_range0.2)⟩
      refine ⟨K, (subinterval_subset_iff (hN_pos j₀) hm_pos hNj).mpr hK_in_K₀, ?_⟩
      rw [href j K]; exact Set.mem_iUnion₂.mpr ⟨k, hk_in_K, hxk⟩

private theorem seqFullUnion_eq_of_refining {T : Set Plane} {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hn_pos : ∀ j, 0 < n j)
    (hfull : seqFullUnion (t 0) = T) (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (j : ℕ) : seqFullUnion (t j) = T := by
  induction j with
  | zero => exact hfull
  | succ j ih =>
    rw [← ih]; ext x; simp only [mem_seqFullUnion_iff]
    constructor
    · rintro ⟨k, hxk⟩
      obtain ⟨hdiv_lt, hk_in_K⟩ :=
        div_range_of_lt_mul (hn_pos j) (Nat.lt_of_lt_of_eq k.isLt (hN_mul j))
      refine ⟨⟨k.val / n j, hdiv_lt⟩, ?_⟩
      rw [href j ⟨k.val / n j, hdiv_lt⟩]
      exact Set.mem_iUnion₂.mpr ⟨k, hk_in_K, hxk⟩
    · rintro ⟨K, hxK⟩
      rw [href j K] at hxK
      rcases Set.mem_iUnion₂.mp hxK with ⟨k, _, hxk⟩
      exact ⟨k, hxk⟩

private theorem diam_seqFullUnion_le_mul_seqDiam {m : ℕ} (hm : 0 < m)
    {s : Fin m → Set Plane} (hs : IsSetPopulation s) :
    Metric.diam (seqFullUnion s) ≤ (m : ℝ) * seqDiam s := by
  have hs_pop := isSetPopulation_iff.mp hs
  have hprefix : ∀ (k : ℕ) (hk : k < m),
      Metric.diam (seqUnion s ⟨0, hm⟩ ⟨k, hk⟩) ≤ ((k + 1 : ℕ) : ℝ) * seqDiam s := by
    intro k
    induction k with
    | zero =>
      intro hk; rw [seqUnion_self]; simpa using diam_le_seqDiam s ⟨0, hm⟩
    | succ k ih =>
      intro hk1
      have hk : k < m := Nat.lt_of_succ_lt hk1
      let A := seqUnion s ⟨0, hm⟩ ⟨k, hk⟩
      let B := s ⟨k + 1, hk1⟩
      have hunion : seqUnion s ⟨0, hm⟩ ⟨k + 1, hk1⟩ = A ∪ B := by
        ext x; simp only [A, B, mem_seqUnion_iff, Set.mem_union, Fin.le_def]
        refine ⟨fun ⟨i, _, hi, hx⟩ ↦ ?_, ?_⟩
        · rcases Nat.of_le_succ hi with hik | hi_eq
          · exact Or.inl ⟨i, Nat.zero_le _, hik, hx⟩
          · have hi_fin : i = ⟨k + 1, hk1⟩ := Fin.ext hi_eq
            exact Or.inr (hi_fin ▸ hx)
        · rintro (⟨i, _, hik, hx⟩ | hxB)
          · exact ⟨i, Nat.zero_le _, Nat.le_succ_of_le hik, hx⟩
          · exact ⟨⟨k + 1, hk1⟩, Nat.zero_le _, le_rfl, hxB⟩
      have hA_mem : A ∈ compactConvexBodies :=
        hs_pop ⟨0, hm⟩ ⟨k, hk⟩ (Fin.le_def.mpr (Nat.zero_le k))
      have hB_mem : B ∈ compactConvexBodies := mem_IsSetPopulation_single hs ⟨k + 1, hk1⟩
      have hAB_mem : A ∪ B ∈ compactConvexBodies :=
        hunion ▸ hs_pop ⟨0, hm⟩ ⟨k + 1, hk1⟩ (Fin.le_def.mpr (Nat.zero_le _))
      obtain ⟨z, hzA, hzB⟩ :=
        inter_nonempty_of_convex_union hA_mem hB_mem (convex_of_mem_compactConvexBodies hAB_mem)
      rw [hunion]
      have hnonneg : 0 ≤ ((k + 1 + 1 : ℕ) : ℝ) * seqDiam s :=
        mul_nonneg (Nat.cast_nonneg _) (seqDiam_nonneg s)
      refine Metric.diam_le_of_forall_dist_le hnonneg fun p hp q hq ↦ ?_
      have hdA := ih hk
      have hdB := diam_le_seqDiam s ⟨k + 1, hk1⟩
      have hbA := isBounded_of_mem_compactConvexBodies hA_mem
      have hbB := isBounded_of_mem_compactConvexBodies hB_mem
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) * seqDiam s =
          ((k + 1 : ℕ) : ℝ) * seqDiam s + seqDiam s := by push_cast; ring
      rw [hcast]
      rcases hp with hpA | hpB <;> rcases hq with hqA | hqB
      · linarith [Metric.dist_le_diam_of_mem hbA hpA hqA, seqDiam_nonneg s]
      · linarith [dist_triangle p z q, Metric.dist_le_diam_of_mem hbA hpA hzA,
          Metric.dist_le_diam_of_mem hbB hzB hqB]
      · linarith [dist_triangle p z q, Metric.dist_le_diam_of_mem hbB hpB hzB,
          Metric.dist_le_diam_of_mem hbA hzA hqA]
      · linarith [Metric.dist_le_diam_of_mem hbB hpB hqB, seqDiam_nonneg s,
          mul_nonneg (Nat.cast_nonneg (k + 1)) (seqDiam_nonneg s)]
  rw [← seqUnion_eq_full hm s]
  have hlast := hprefix (m - 1) (Nat.sub_lt hm zero_lt_one)
  have hm_eq : m - 1 + 1 = m := by omega
  rwa [hm_eq] at hlast

/-- Since $T \in \mathcal{T}$ has positive diameter and `seqDiam (t j)` tends to $0$, the population
sizes $N(j)$ necessarily grow without bound. -/
theorem tendsto_N_atTop {T : Set Plane} (hT : T ∈ compactConvexBodies) {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j)) (hfull : seqFullUnion (t 0) = T)
    (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ (N j : ℝ)) Filter.atTop Filter.atTop := by
  have hdT : 0 < Metric.diam T := diam_pos_of_mem_compactConvexBodies hT
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  filter_upwards [(Metric.tendsto_nhds.mp hdiam) (Metric.diam T / M) (div_pos hdT hM_pos)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiam_nonneg (t j))] at hj
  have hmul_lt : seqDiam (t j) * M < Metric.diam T := (lt_div_iff₀ hM_pos).mp hj
  have hdiam_le : Metric.diam T ≤ (N j : ℝ) * seqDiam (t j) := by
    rw [← seqFullUnion_eq_of_refining hn_pos hfull hN_mul href j]
    exact diam_seqFullUnion_le_mul_seqDiam (hN_pos j) (hpop j)
  have hNR_nonneg : (0 : ℝ) ≤ (N j : ℝ) := Nat.cast_nonneg (N j)
  nlinarith [seqDiam_nonneg (t j), le_max_left B 1]

/-- Density criterion: if $S$ meets $t(j; K)$ whenever $j \ge j_0$ and
$I(j; K) \subseteq I(j_0; K_0)$, then $\overline{S \cap t(j_0; K_0)} = t(j_0; K_0)$. -/
theorem closure_inter_eq_of_subinterval_inter_nonempty {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j)) (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0))
    {S : Set Plane} {j₀ : ℕ} {K₀ : Fin (N j₀)}
    (hinter : ∀ j ≥ j₀, ∀ K : Fin (N j),
      subinterval (N j) K ⊆ subinterval (N j₀) K₀ → (S ∩ t j K).Nonempty) :
    closure (S ∩ t j₀ K₀) = t j₀ K₀ := by
  have ht₀_closed : IsClosed (t j₀ K₀) :=
    isClosed_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j₀) K₀)
  refine Set.Subset.antisymm
    (ht₀_closed.closure_subset_iff.mpr Set.inter_subset_right) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hdiam ε hε
  let j : ℕ := max j₀ J
  have hj₀ : j₀ ≤ j := le_max_left j₀ J
  have hdiam_j : seqDiam (t j) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (seqDiam_nonneg (t j))] using hJ j (le_max_right j₀ J)
  have hcell := cell_eq_biUnion_of_le hN_pos hn_pos hN_mul href hj₀ K₀
  rw [hcell] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨K, hsub, hxK⟩
  obtain ⟨y, hyS, hyK⟩ := hinter j hj₀ K hsub
  have hy_t₀ : y ∈ t j₀ K₀ := hcell.symm ▸ Set.mem_iUnion₂.mpr ⟨K, hsub, hyK⟩
  have hbK := isBounded_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j) K)
  exact ⟨y, ⟨hyS, hy_t₀⟩, (Metric.dist_le_diam_of_mem hbK hxK hyK).trans_lt
    ((diam_le_seqDiam (t j) K).trans_lt hdiam_j)⟩

/-- Consequence of `closure_inter_eq_of_subinterval_inter_nonempty`: $t(j_0; K_0) \subseteq
\overline{S}$. -/
theorem subset_closure_of_subinterval_inter_nonempty {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j)) (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0))
    {S : Set Plane} {j₀ : ℕ} {K₀ : Fin (N j₀)}
    (hinter : ∀ j ≥ j₀, ∀ K : Fin (N j),
      subinterval (N j) K ⊆ subinterval (N j₀) K₀ → (S ∩ t j K).Nonempty) :
    t j₀ K₀ ⊆ closure S :=
  (closure_inter_eq_of_subinterval_inter_nonempty hN_pos hn_pos hpop hN_mul href hdiam
    hinter).symm.subset.trans (closure_mono Set.inter_subset_left)

/-- Consequence of `closure_inter_eq_of_subinterval_inter_nonempty`: if $S \subseteq t(j_0; K_0)$
also holds, then $\overline{S} = t(j_0; K_0)$. -/
theorem closure_eq_of_subinterval_inter_nonempty {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j)) (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0))
    {S : Set Plane} {j₀ : ℕ} {K₀ : Fin (N j₀)} (hS : S ⊆ t j₀ K₀)
    (hinter : ∀ j ≥ j₀, ∀ K : Fin (N j),
      subinterval (N j) K ⊆ subinterval (N j₀) K₀ → (S ∩ t j K).Nonempty) :
    closure S = t j₀ K₀ := by
  simpa [Set.inter_eq_self_of_subset_left hS] using
    closure_inter_eq_of_subinterval_inter_nonempty hN_pos hn_pos hpop hN_mul href hdiam hinter

/-! ### 3. Step I: Continuous subinterval-parameterizing curve -/

private theorem subintervalIndex_step {N n : ℕ → ℕ} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hN_mul : ∀ j, N (j + 1) = N j * n j) (u : Set.Icc (0 : ℝ) 1) (j : ℕ) :
    (subintervalIndex (N j) (hN_pos j) u).val * n j ≤
        (subintervalIndex (N (j + 1)) (hN_pos (j + 1)) u).val ∧
      (subintervalIndex (N (j + 1)) (hN_pos (j + 1)) u).val <
        ((subintervalIndex (N j) (hN_pos j) u).val + 1) * n j := by
  have hNjR : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.mpr (hN_pos j)
  have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (hn_pos j)
  have hN1R : (N (j + 1) : ℝ) = (N j : ℝ) * (n j : ℝ) := by exact_mod_cast hN_mul j
  rcases lt_or_eq_of_le u.2.2 with hu_lt | hu_eq
  · have hfloor_lt : ∀ m : ℕ, ⌊u.1 * (N m : ℝ)⌋₊ ≤ N m - 1 := fun m ↦ by
      have hmR : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (hN_pos m)
      exact Nat.le_sub_one_of_lt
        ((Nat.floor_lt (mul_nonneg u.2.1 hmR.le)).mpr (mul_lt_of_lt_one_left hmR hu_lt))
    rw [show (subintervalIndex (N j) (hN_pos j) u).val = ⌊u.1 * (N j : ℝ)⌋₊ from
        min_eq_right (hfloor_lt j),
      show (subintervalIndex (N (j + 1)) (hN_pos (j + 1)) u).val = ⌊u.1 * (N (j + 1) : ℝ)⌋₊ from
        min_eq_right (hfloor_lt (j + 1))]
    constructor
    · refine Nat.le_floor ?_
      have hfl := Nat.floor_le (mul_nonneg u.2.1 hNjR.le)
      rw [Nat.cast_mul, hN1R]; nlinarith
    · refine (Nat.floor_lt (mul_nonneg u.2.1 (Nat.cast_nonneg _))).mpr ?_
      have hfl := Nat.lt_floor_add_one (u.1 * (N j : ℝ))
      rw [hN1R, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith
  · have hk_eq : ∀ m : ℕ, (subintervalIndex (N m) (hN_pos m) u).val = N m - 1 := fun m ↦ by
      dsimp only [subintervalIndex]; rw [hu_eq, one_mul, Nat.floor_natCast]
      exact min_eq_left (Nat.sub_le (N m) 1)
    rw [hk_eq j, hk_eq (j + 1), hN_mul j, Nat.sub_add_cancel (hN_pos j)]
    have hmul : (N j - 1) * n j + n j = N j * n j := by
      simpa [Nat.add_mul] using congrArg (· * n j) (Nat.sub_add_cancel (hN_pos j))
    have h2 : 1 ≤ n j := hn_pos j
    exact ⟨by omega, Nat.sub_lt (Nat.mul_pos (hN_pos j) (hn_pos j)) zero_lt_one⟩

/-- Given a refining sequence of set populations with `seqDiam (t j) → 0` and
`seqFullUnion (t 0) = T`, there exists a continuous curve $f : [0, 1] \to T$ such that
$f(I(j; K)) = t(j; K)$ for all $j$ and $K$. -/
theorem exists_continuous_subinterval_image_eq {T : Set Plane} {N n : ℕ → ℕ}
    {t : ∀ j : ℕ, Fin (N j) → Set Plane} (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j)) (hfull : seqFullUnion (t 0) = T)
    (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0)) :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane,
      Continuous f ∧ (∀ u, f u ∈ T) ∧
        ∀ (j : ℕ) (K : Fin (N j)), f '' subinterval (N j) K = t j K := by
  let K_of : Set.Icc (0 : ℝ) 1 → ∀ j : ℕ, Fin (N j) := fun u j ↦
    subintervalIndex (N j) (hN_pos j) u
  have hnest : ∀ (u : Set.Icc (0 : ℝ) 1) (j : ℕ),
      t (j + 1) (K_of u (j + 1)) ⊆ t j (K_of u j) := fun u j x hx ↦ by
    rw [href j (K_of u j)]
    exact Set.mem_iUnion₂.mpr ⟨K_of u (j + 1), subintervalIndex_step hN_pos hn_pos hN_mul u j, hx⟩
  have h_iInter_ne : ∀ u : Set.Icc (0 : ℝ) 1, (⋂ j : ℕ, t j (K_of u j)).Nonempty := fun u ↦
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun j ↦ t j (K_of u j)) (hnest u)
      (fun j ↦ nonempty_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j) _))
      (isCompact_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop 0) _))
      (fun j ↦ isClosed_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j) _))
  let f : Set.Icc (0 : ℝ) 1 → Plane := fun u ↦ (h_iInter_ne u).some
  have hf_cell : ∀ (u : Set.Icc (0 : ℝ) 1) (j : ℕ), f u ∈ t j (K_of u j) := fun u j ↦
    Set.mem_iInter.mp (h_iInter_ne u).some_mem j
  have hf_T : ∀ u : Set.Icc (0 : ℝ) 1, f u ∈ T := fun u ↦
    hfull ▸ mem_seqFullUnion_iff.mpr ⟨K_of u 0, hf_cell u 0⟩
  have hf_dist : ∀ (j₀ : ℕ) (u u' : Set.Icc (0 : ℝ) 1),
      |u.1 - u'.1| < 1 / (N j₀ : ℝ) → dist (f u) (f u') ≤ 2 * seqDiam (t j₀) := by
    intro j₀ u u' hclose
    have hNR : (0 : ℝ) < (N j₀ : ℝ) := Nat.cast_pos.mpr (hN_pos j₀)
    have hu_mem := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos j₀) u)
    have hu'_mem := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos j₀) u')
    let K₁ := K_of u j₀
    let K₂ := K_of u' j₀
    have hadj₁ : K₁.val ≤ K₂.val + 1 := by
      by_contra hlt
      have hgeR : (K₂.val : ℝ) + 2 ≤ (K₁.val : ℝ) := by
        exact_mod_cast (by omega : K₂.val + 2 ≤ K₁.val)
      have hlo : ((K₂.val : ℝ) + 2) / (N j₀ : ℝ) ≤ u.1 :=
        (div_le_div_of_nonneg_right hgeR hNR.le).trans hu_mem.1
      have hdiff : ((K₂.val : ℝ) + 2) / (N j₀ : ℝ) - ((K₂.val : ℝ) + 1) / (N j₀ : ℝ) =
          1 / (N j₀ : ℝ) := by ring
      linarith [hu'_mem.2, le_abs_self (u.1 - u'.1)]
    have hadj₂ : K₂.val ≤ K₁.val + 1 := by
      by_contra hlt
      have hgeR : (K₁.val : ℝ) + 2 ≤ (K₂.val : ℝ) := by
        exact_mod_cast (by omega : K₁.val + 2 ≤ K₂.val)
      have hlo : ((K₁.val : ℝ) + 2) / (N j₀ : ℝ) ≤ u'.1 :=
        (div_le_div_of_nonneg_right hgeR hNR.le).trans hu'_mem.1
      have hdiff : ((K₁.val : ℝ) + 2) / (N j₀ : ℝ) - ((K₁.val : ℝ) + 1) / (N j₀ : ℝ) =
          1 / (N j₀ : ℝ) := by ring
      have habs : u'.1 - u.1 ≤ |u.1 - u'.1| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [hu_mem.2]
    let kMin := min K₁ K₂
    let kMax := max K₁ K₂
    have hk_le : kMin ≤ kMax := min_le_max
    have hk_step : kMax.val ≤ kMin.val + 1 := by
      dsimp only [kMin, kMax]
      rcases le_total K₁ K₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hadj₂
      · rw [min_eq_right hle, max_eq_left hle]; exact hadj₁
    have hseq_eq : seqUnion (t j₀) kMin kMax = t j₀ kMin ∪ t j₀ kMax := by
      ext x; simp only [mem_seqUnion_iff, Set.mem_union, Fin.le_def]
      refine ⟨fun ⟨i, hi₁, hi₂, hxi⟩ ↦ ?_, ?_⟩
      · rcases (by omega : i.val = kMin.val ∨ i.val = kMax.val) with hmin_eq | hmax_eq
        · exact Or.inl ((Fin.ext hmin_eq) ▸ hxi)
        · exact Or.inr ((Fin.ext hmax_eq) ▸ hxi)
      · rintro (hxmin | hxmax)
        · exact ⟨kMin, le_rfl, Fin.le_def.mp hk_le, hxmin⟩
        · exact ⟨kMax, Fin.le_def.mp hk_le, le_rfl, hxmax⟩
    have hconv : Convex ℝ (t j₀ kMin ∪ t j₀ kMax) :=
      hseq_eq ▸ convex_of_mem_compactConvexBodies ((isSetPopulation_iff.mp (hpop j₀)) _ _ hk_le)
    obtain ⟨z, hzMin, hzMax⟩ := inter_nonempty_of_convex_union
      (mem_IsSetPopulation_single (hpop j₀) kMin)
      (mem_IsSetPopulation_single (hpop j₀) kMax) hconv
    have hz₁₂ : z ∈ t j₀ K₁ ∧ z ∈ t j₀ K₂ := by
      dsimp only [kMin, kMax] at hzMin hzMax
      rcases le_total K₁ K₂ with hle | hle
      · rw [min_eq_left hle] at hzMin; rw [max_eq_right hle] at hzMax; exact ⟨hzMin, hzMax⟩
      · rw [min_eq_right hle] at hzMin; rw [max_eq_left hle] at hzMax; exact ⟨hzMax, hzMin⟩
    have hb₁ := isBounded_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j₀) K₁)
    have hb₂ := isBounded_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop j₀) K₂)
    calc dist (f u) (f u') ≤ dist (f u) z + dist z (f u') := dist_triangle (f u) z (f u')
      _ ≤ Metric.diam (t j₀ K₁) + Metric.diam (t j₀ K₂) :=
        add_le_add (Metric.dist_le_diam_of_mem hb₁ (hf_cell u j₀) hz₁₂.1)
          (Metric.dist_le_diam_of_mem hb₂ hz₁₂.2 (hf_cell u' j₀))
      _ ≤ seqDiam (t j₀) + seqDiam (t j₀) :=
        add_le_add (diam_le_seqDiam (t j₀) K₁) (diam_le_seqDiam (t j₀) K₂)
      _ = 2 * seqDiam (t j₀) := by ring
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro u ε hε
    obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hdiam (ε / 3) (by positivity)
    have hdiam₀ : seqDiam (t j₀) < ε / 3 := by
      have h := hj₀ j₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiam_nonneg (t j₀))] at h
    refine ⟨1 / (N j₀ : ℝ), div_pos zero_lt_one (Nat.cast_pos.mpr (hN_pos j₀)), fun u' hu' ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hu'
    linarith [hf_dist j₀ u' u hu']
  refine ⟨f, hf_cont, hf_T, fun j₀ K₀ ↦ ?_⟩
  let U₀ : Set (Set.Icc (0 : ℝ) 1) :=
    { u | (K₀.val : ℝ) / (N j₀ : ℝ) < u.1 ∧ u.1 < ((K₀.val : ℝ) + 1) / (N j₀ : ℝ) }
  let S : Set Plane := f '' U₀
  have hS_sub : S ⊆ t j₀ K₀ := by
    rintro _ ⟨u, ⟨hlo, hhi⟩, rfl⟩
    exact (eq_of_mem_subinterval_of_lt hlo hhi
      (mem_subinterval_subintervalIndex (hN_pos j₀) u)) ▸ hf_cell u j₀
  have hS_inter : ∀ j ≥ j₀, ∀ K : Fin (N j),
      subinterval (N j) K ⊆ subinterval (N j₀) K₀ → (S ∩ t j K).Nonempty := by
    intro j _ K hsub
    let m := subintervalMidpoint (N j) K
    have hm_lt := subintervalMidpoint_lt (N j) K
    have hNjR : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.mpr (hN_pos j)
    have hlo_mem : (⟨(K.val : ℝ) / (N j : ℝ), by positivity,
        (div_le_one hNjR).mpr (Nat.cast_le.mpr K.isLt.le)⟩ : Set.Icc (0 : ℝ) 1) ∈
        subinterval (N j) K :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNjR.le⟩
    have hhi_mem : (⟨((K.val : ℝ) + 1) / (N j : ℝ), by positivity,
        (div_le_one hNjR).mpr (by exact_mod_cast Nat.succ_le_of_lt K.isLt)⟩ :
        Set.Icc (0 : ℝ) 1) ∈ subinterval (N j) K :=
      ⟨div_le_div_of_nonneg_right (by linarith) hNjR.le, le_rfl⟩
    have hm_U₀ : m ∈ U₀ := ⟨(mem_subinterval_iff.mp (hsub hlo_mem)).1.trans_lt hm_lt.1,
      hm_lt.2.trans_le (mem_subinterval_iff.mp (hsub hhi_mem)).2⟩
    have hK_eq : K_of m j = K :=
      eq_of_mem_subinterval_of_lt hm_lt.1 hm_lt.2 (mem_subinterval_subintervalIndex (hN_pos j) m)
    exact ⟨f m, ⟨m, hm_U₀, rfl⟩, hK_eq ▸ hf_cell m j⟩
  have hcl_S : closure S = t j₀ K₀ :=
    closure_eq_of_subinterval_inter_nonempty hN_pos hn_pos hpop hN_mul href hdiam hS_sub hS_inter
  have himg_compact : IsCompact (f '' subinterval (N j₀) K₀) :=
    (isCompact_subinterval (N j₀) K₀).image hf_cont
  refine Set.Subset.antisymm ?_ ?_
  · calc f '' subinterval (N j₀) K₀
        = f '' closure U₀ := by dsimp only [U₀]; rw [closure_strictSubinterval]
      _ ⊆ closure S := image_closure_subset_closure_image hf_cont
      _ = t j₀ K₀ := hcl_S
  · rw [← hcl_S]
    exact himg_compact.isClosed.closure_subset_iff.mpr
      (Set.image_mono fun u hu ↦ ⟨hu.1.le, hu.2.le⟩)

/-! ### 4. Step II and conditional existence of a non-resting convex Peano curve -/

/-- Conditional existence of a non-resting convex Peano curve filling $T \in \mathcal{T}$ from a
refining hierarchy of set populations with vanishing maximum diameter. -/
theorem exists_nonResting_convexPeanoCurve_of_populations
    {T : Set Plane} (hT : T ∈ compactConvexBodies)
    {N n : ℕ → ℕ} {t : ∀ j : ℕ, Fin (N j) → Set Plane}
    (hN_pos : ∀ j, 0 < N j) (hn_pos : ∀ j, 0 < n j)
    (hpop : ∀ j, IsSetPopulation (t j))
    (hfull : seqFullUnion (t 0) = T)
    (hN_mul : ∀ j, N (j + 1) = N j * n j)
    (href : ∀ (j : ℕ) (K : Fin (N j)),
      t j K = ⋃ (k : Fin (N (j + 1)))
        (_ : K.val * n j ≤ k.val ∧ k.val < (K.val + 1) * n j), t (j + 1) k)
    (hdiam : Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0)) :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane, IsConvexPeanoCurve T f ∧ IsNonResting f := by
  obtain ⟨f, hf_cont, _, hf_sub⟩ :=
    exists_continuous_subinterval_image_eq hN_pos hn_pos hpop hfull hN_mul href hdiam
  have hN_top : Filter.Tendsto (fun j ↦ (N j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_N_atTop hT hN_pos hn_pos hpop hfull hN_mul href hdiam
  have hf_range : Set.range f = T := by
    rw [← Set.image_univ, ← iUnion_subinterval (hN_pos 0), Set.image_iUnion]
    simp_rw [hf_sub 0]; rw [← seqFullUnion_def, hfull]
  refine ⟨f, isConvexPeanoCurve_iff_closed_subintervals.mpr ⟨hf_cont, hf_range, ?_⟩,
    isNonResting_iff.mpr ?_⟩
  · intro a b ha hab hb
    let ua : Set.Icc (0 : ℝ) 1 := ⟨a, ha, hab.le.trans hb⟩
    let ub : Set.Icc (0 : ℝ) 1 := ⟨b, ha.trans hab.le, hb⟩
    let Ka : ∀ j : ℕ, Fin (N j) := fun j ↦ subintervalIndex (N j) (hN_pos j) ua
    let Kb : ∀ j : ℕ, Fin (N j) := fun j ↦ subintervalIndex (N j) (hN_pos j) ub
    let I_approx : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun j ↦
      { u : Set.Icc (0 : ℝ) 1 |
        ((Ka j).val : ℝ) / (N j : ℝ) ≤ u.1 ∧ u.1 ≤ (((Kb j).val : ℝ) + 1) / (N j : ℝ) }
    have hKa_le_Kb : ∀ j : ℕ, Ka j ≤ Kb j := fun j ↦ subintervalIndex_mono (hN_pos j) hab.le
    have himg_approx : ∀ j : ℕ, f '' I_approx j = seqUnion (t j) (Ka j) (Kb j) := fun j ↦ by
      dsimp only [I_approx]
      rw [← biUnion_Icc_subinterval (hKa_le_Kb j), Set.image_iUnion₂]
      simp_rw [hf_sub j]; rw [← seqUnion_def]
    have hconv_s : Convex ℝ (⋂ j : ℕ, f '' I_approx j) :=
      convex_iInter fun j ↦ himg_approx j ▸
        convex_of_mem_compactConvexBodies ((isSetPopulation_iff.mp (hpop j)) _ _ (hKa_le_Kb j))
    suffices h_eq :
        f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Icc a b } = ⋂ j : ℕ, f '' I_approx j by
      rwa [h_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, ⟨hua, hub⟩, rfl⟩
      refine Set.mem_iInter.mpr fun j ↦ ⟨u, ?_, rfl⟩
      have ha_in := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos j) ua)
      have hb_in := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos j) ub)
      exact ⟨ha_in.1.trans hua, hub.trans hb_in.2⟩
    · intro y hy
      choose u_seq hu_in hu_eq using fun j : ℕ ↦ Set.mem_iInter.mp hy j
      obtain ⟨x_lim, hx_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).tendsto_subseq fun j ↦ (u_seq j).2
      let u_lim : Set.Icc (0 : ℝ) 1 := ⟨x_lim, hx_lim_mem⟩
      have hu_lim : Filter.Tendsto (u_seq ∘ φ) Filter.atTop (nhds u_lim) :=
        tendsto_subtype_rng.mpr hφ_lim
      have hinv_zero : Filter.Tendsto (fun k : ℕ ↦ 1 / (N (φ k) : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (hN_top.comp hφ_mono.tendsto_atTop)
      have ha_le : a ≤ x_lim := by
        have hlo_seq : ∀ k : ℕ, a - 1 / (N (φ k) : ℝ) ≤ (u_seq (φ k)).1 := fun k ↦ by
          have ha_in := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos (φ k)) ua)
          have h1 : (((Ka (φ k)).val : ℝ) + 1) / (N (φ k) : ℝ) - 1 / (N (φ k) : ℝ) =
              ((Ka (φ k)).val : ℝ) / (N (φ k) : ℝ) := by ring
          linarith [(hu_in (φ k)).1, ha_in.2]
        exact le_of_tendsto_of_tendsto'
          (by simpa using tendsto_const_nhds.sub hinv_zero) hφ_lim hlo_seq
      have hb_ge : x_lim ≤ b := by
        have hhi_seq : ∀ k : ℕ, (u_seq (φ k)).1 ≤ b + 1 / (N (φ k) : ℝ) := fun k ↦ by
          have hb_in := mem_subinterval_iff.mp (mem_subinterval_subintervalIndex (hN_pos (φ k)) ub)
          have h1 : ((Kb (φ k)).val : ℝ) / (N (φ k) : ℝ) + 1 / (N (φ k) : ℝ) =
              (((Kb (φ k)).val : ℝ) + 1) / (N (φ k) : ℝ) := by ring
          linarith [(hu_in (φ k)).2, hb_in.1]
        exact le_of_tendsto_of_tendsto' hφ_lim
          (by simpa using tendsto_const_nhds.add hinv_zero) hhi_seq
      have hf_lim : f u_lim = y := tendsto_nhds_unique ((hf_cont.tendsto u_lim).comp hu_lim)
        (by simp_rw [Function.comp_def, hu_eq]; exact tendsto_const_nhds)
      exact ⟨u_lim, ⟨ha_le, hb_ge⟩, hf_lim⟩
  · intro a b ha hab hb
    have hba : 0 < b - a := sub_pos.mpr hab
    obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hN_top (2 / (b - a) + 1)).exists
    have hNjR : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.mpr (hN_pos j)
    have hgap : 2 < (N j : ℝ) * (b - a) := (div_lt_iff₀ hba).mp (by linarith)
    let k_nat : ℕ := ⌊a * (N j : ℝ)⌋₊ + 1
    have hfl_le : (⌊a * (N j : ℝ)⌋₊ : ℝ) ≤ a * (N j : ℝ) := Nat.floor_le (mul_nonneg ha hNjR.le)
    have hfl_lt : a * (N j : ℝ) < (⌊a * (N j : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one (a * (N j : ℝ))
    have hk_hi_lt_b : (k_nat : ℝ) + 1 < b * (N j : ℝ) := by
      dsimp only [k_nat]; push_cast; nlinarith
    have hk_lt_N : k_nat < N j := by
      have hbN : b * (N j : ℝ) ≤ (N j : ℝ) := mul_le_of_le_one_left hNjR.le hb
      exact_mod_cast (by linarith : (k_nat : ℝ) < (N j : ℝ))
    let K : Fin (N j) := ⟨k_nat, hk_lt_N⟩
    have hsub_Ioo : subinterval (N j) K ⊆ { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Ioo a b } := by
      intro u hu; rw [mem_subinterval_iff] at hu; dsimp only [K] at hu
      exact ⟨((lt_div_iff₀ hNjR).mpr (by dsimp only [k_nat]; push_cast; linarith)).trans_le hu.1,
        hu.2.trans_lt ((div_lt_iff₀ hNjR).mpr hk_hi_lt_b)⟩
    have himg_sub : t j K ⊆ f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ∈ Set.Ioo a b } :=
      hf_sub j K ▸ Set.image_mono hsub_Ioo
    exact (interior_nonempty_of_mem_compactConvexBodies
      (mem_IsSetPopulation_single (hpop j) K)).mono (interior_mono himg_sub)

/-! ### 5. Section 1.2 remark: Pach–Rogers prefix-suffix doubling -/

/-- The Pach–Rogers doubling curve $f_1(u) = f(2u)$ for $u \in [0, 1/2]$ and $f(2 - 2u)$ for
$u \in (1/2, 1]$. -/
noncomputable def pachRogersDouble (f : Set.Icc (0 : ℝ) 1 → Plane)
    (u : Set.Icc (0 : ℝ) 1) : Plane :=
  if h : u.1 ≤ 1 / 2 then
    f ⟨2 * u.1, by linarith [u.2.1], by linarith⟩
  else
    f ⟨2 - 2 * u.1, by linarith [u.2.2], by linarith⟩

theorem pachRogersDouble_def (f : Set.Icc (0 : ℝ) 1 → Plane) (u : Set.Icc (0 : ℝ) 1) :
    pachRogersDouble f u =
      if h : u.1 ≤ 1 / 2 then
        f ⟨2 * u.1, by linarith [u.2.1], by linarith⟩
      else
        f ⟨2 - 2 * u.1, by linarith [u.2.2], by linarith⟩ := by rfl

theorem pachRogersDouble_apply_of_le (f : Set.Icc (0 : ℝ) 1 → Plane)
    {u : Set.Icc (0 : ℝ) 1} (h : u.1 ≤ 1 / 2) :
    pachRogersDouble f u = f ⟨2 * u.1, by linarith [u.2.1], by linarith⟩ := by
  rw [pachRogersDouble_def]; split_ifs; rfl

theorem pachRogersDouble_apply_of_gt (f : Set.Icc (0 : ℝ) 1 → Plane)
    {u : Set.Icc (0 : ℝ) 1} (h : 1 / 2 < u.1) :
    pachRogersDouble f u = f ⟨2 - 2 * u.1, by linarith [u.2.2], by linarith⟩ := by
  rw [pachRogersDouble_def]; split_ifs with hle
  · linarith
  · rfl

private noncomputable def tentMap (u : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (2 * u.1) (2 - 2 * u.1), le_min (by linarith [u.2.1]) (by linarith [u.2.2]),
    min_le_iff.mpr <| (le_total u.1 (1 / 2)).imp (by intro; linarith) (by intro; linarith)⟩

private theorem pachRogersDouble_eq_comp_tentMap (f : Set.Icc (0 : ℝ) 1 → Plane)
    (u : Set.Icc (0 : ℝ) 1) : pachRogersDouble f u = f (tentMap u) := by
  rw [pachRogersDouble_def]; split_ifs with h
  · congr 1; ext; dsimp only [tentMap]; exact (min_eq_left (by linarith)).symm
  · congr 1; ext; dsimp only [tentMap]; exact (min_eq_right (by linarith)).symm

private theorem pachRogersDouble_symm (f : Set.Icc (0 : ℝ) 1 → Plane) (u : Set.Icc (0 : ℝ) 1) :
    pachRogersDouble f ⟨1 - u.1, by linarith [u.2.2], by linarith [u.2.1]⟩ =
      pachRogersDouble f u := by
  rw [pachRogersDouble_eq_comp_tentMap, pachRogersDouble_eq_comp_tentMap]
  congr 1; ext; dsimp only [tentMap]; rw [min_comm]; congr 1 <;> ring

/-- If $f : [0, 1] \to T$ is a continuous surjection such that $f([0, \alpha])$ is convex for every
$\alpha \in [0, 1]$, then $f_1 = \mathrm{pachRogersDouble}\ f$ is a continuous surjection onto $T$
for which both $f_1([0, \alpha])$ and $f_1([\beta, 1])$ are convex for all $\alpha, \beta \in
[0, 1]$. -/
theorem pachRogersDouble_continuous_surjective_convex {T : Set Plane}
    {f : Set.Icc (0 : ℝ) 1 → Plane} (hf_cont : Continuous f) (hf_range : Set.range f = T)
    (hf_conv : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Convex ℝ (f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ≤ α })) :
    Continuous (pachRogersDouble f) ∧
      Set.range (pachRogersDouble f) = T ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        Convex ℝ (pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ≤ α })) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        Convex ℝ (pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | β ≤ u.1 })) := by
  have htent_cont : Continuous tentMap :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))) _
  have hf1_cont : Continuous (pachRogersDouble f) :=
    (funext (pachRogersDouble_eq_comp_tentMap f)) ▸ hf_cont.comp htent_cont
  have hprefix_img : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ≤ α } =
        f '' { w : Set.Icc (0 : ℝ) 1 | w.1 ≤ min 1 (2 * α) } := by
    intro α _; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, huα, rfl⟩
      rw [pachRogersDouble_eq_comp_tentMap]
      exact ⟨tentMap u, le_min (tentMap u).2.2 ((min_le_left _ _).trans (by linarith)), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      let u : Set.Icc (0 : ℝ) 1 := ⟨w.1 / 2, by linarith [w.2.1], by linarith [w.2.2]⟩
      have hu_le_half : u.1 ≤ 1 / 2 := by dsimp only [u]; linarith [w.2.2]
      refine ⟨u, by dsimp only [u]; linarith [hw.trans (min_le_right 1 (2 * α))], ?_⟩
      rw [pachRogersDouble_apply_of_le f hu_le_half]; congr 1; ext; dsimp only [u]; ring
  have hprefix_conv : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Convex ℝ (pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ≤ α }) := fun α hα ↦ by
    rw [hprefix_img α hα]
    exact hf_conv (min 1 (2 * α)) ⟨le_min zero_le_one (by linarith [hα.1]), min_le_left _ _⟩
  have hf1_range : Set.range (pachRogersDouble f) = T := by
    have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = { u | u.1 ≤ 1 } :=
      (Set.eq_univ_of_forall fun u ↦ u.2.2).symm
    rw [← Set.image_univ, huniv, hprefix_img 1 ⟨zero_le_one, le_rfl⟩,
      min_eq_left (by norm_num : (1 : ℝ) ≤ 2 * 1), ← huniv, Set.image_univ, hf_range]
  refine ⟨hf1_cont, hf1_range, hprefix_conv, fun β hβ ↦ ?_⟩
  have hsymm : pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | β ≤ u.1 } =
      pachRogersDouble f '' { u : Set.Icc (0 : ℝ) 1 | u.1 ≤ 1 - β } := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, h, hy⟩ ↦ ⟨⟨1 - u.1, by linarith [u.2.2], by linarith [u.2.1]⟩,
        by dsimp only; linarith, (pachRogersDouble_symm f u).trans hy⟩,
      fun ⟨v, h, hy⟩ ↦ ⟨⟨1 - v.1, by linarith [v.2.2], by linarith [v.2.1]⟩,
        by dsimp only; linarith, (pachRogersDouble_symm f v).trans hy⟩⟩
  rw [hsymm]
  exact hprefix_conv (1 - β) ⟨by linarith [hβ.2], by linarith [hβ.1]⟩

end Papers.arxiv_2407_03016
