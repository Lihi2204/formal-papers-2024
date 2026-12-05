module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Papers.arxiv_2408_16108.BlockTransform
public import Papers.arxiv_2408_16108.HermiteBlock
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Existence of Block-Mordell (Slide) Reduced Bases

Proves `exists_blockMordell_basis` and defines the deterministic `blockReduceBasis` for every
full-rank integer basis `B : Vector (Vector ℤ n) n` and block size `w ≥ 2`, via well-founded
descent on the positive integer slide potential followed by Gram–Schmidt-preserving size
reduction (Gama–Nguyen 2008; Nguyen–Vallée 2010, Chapter 2, Algorithm 6).

## Main definitions

* `Papers.arxiv_2408_16108.blockReduceBasis`: deterministic slide-reduced basis selection.

## Main results

* `Papers.arxiv_2408_16108.exists_blockMordell_basis`: unconditional existence of a
  block-Mordell-reduced basis spanning any full-rank integer lattice.
* `Papers.arxiv_2408_16108.blockReduceBasis_spec`: full specification including `(1, 1/2)`-LLL
  reducedness.
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction InnerProductSpace Matrix Module

private theorem minimum_projBlockBasis_congr_len {n s k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h1 : s + k₁ ≤ n) (h2 : s + k₂ ≤ n) (B : Fin n → EuclideanSpace ℝ (Fin n)) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis B s k₁ h1))) =
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis B s k₂ h2))) := by
  subst hk; rfl

private theorem exists_block_hkz {n : ℕ} :
    ∀ (len s : ℕ) (hsl : s + len ≤ n) (B : Vector (Vector ℤ n) n),
      LinearIndependent ℝ (realRows B) →
      ∃ B' : Vector (Vector ℤ n) n,
        LinearIndependent ℝ (realRows B') ∧
        Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
        (∀ i : Fin n, ¬ (s ≤ i.val ∧ i.val < s + len) → rows B' i = rows B i) ∧
        (∀ m : ℕ, m ≤ s ∨ s + len ≤ m →
          Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ realRows B' i.1) =
            Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m} ↦ realRows B i.1)) ∧
        (∀ (t : ℕ), s ≤ t → (ht2 : t < s + len) →
          ‖gramSchmidt ℝ (realRows B') ⟨t, by omega⟩‖ =
            ZLattice.minimum (Submodule.span ℤ (Set.range
              (projBlockBasis (realRows B') t (s + len - t) (by omega)))))
  | 0, s, hsl, B, hB =>
    ⟨B, hB, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ht1 ht2 ↦ by omega⟩
  | len + 1, s, hsl, B, hB => by
    let P := projBlockBasis (realRows B) s (len + 1) hsl
    have hliP := linearIndependent_projBlockBasis hB s (len + 1) hsl
    obtain ⟨hdiscP, _⟩ := discrete_and_isZLattice_span hliP
    have hne_bot : Submodule.span ℤ (Set.range P) ≠ ⊥ := by
      intro hbot
      have hmem : P ⟨0, Nat.succ_pos len⟩ ∈
          (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin (len + 1)))) :=
        hbot ▸ Submodule.subset_span ⟨⟨0, Nat.succ_pos len⟩, rfl⟩
      exact hliP.ne_zero ⟨0, Nat.succ_pos len⟩ (by simpa using hmem)
    obtain ⟨v, hv_mem, hv0, hv_min⟩ := ZLattice.exists_norm_eq_minimum hne_bot
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    rcases hv_mem with ⟨c, rfl⟩
    let g : ℕ := Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c t).natAbs)
    have hg_pos : 0 < g := by
      by_contra hg0
      have h0 : g = 0 := by omega
      apply hv0
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hdvd : (c t).natAbs = 0 :=
        Nat.eq_zero_of_zero_dvd (h0 ▸ Finset.gcd_dvd (Finset.mem_univ t))
      have hct0 : c t = 0 := Int.natAbs_eq_zero.mp hdvd
      rw [hct0, zero_smul]
    let c' : Fin (len + 1) → ℤ := fun t ↦ c t / (g : ℤ)
    have hc_eq : ∀ t : Fin (len + 1), c t = (g : ℤ) * c' t := by
      intro t
      have hdvd : (g : ℤ) ∣ c t := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ t))
      exact (Int.mul_ediv_cancel' hdvd).symm
    have hprim : Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c' t).natAbs) = 1 := by
      have hmul : g * Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c' t).natAbs) = g := by
        calc g * Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c' t).natAbs)
            = normalize g * Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c' t).natAbs) := by
              simp
          _ = Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ g * (c' t).natAbs) :=
              Finset.gcd_mul_left.symm
          _ = Finset.gcd Finset.univ (fun t : Fin (len + 1) ↦ (c t).natAbs) := by
              refine Finset.gcd_congr rfl fun t _ ↦ ?_
              rw [hc_eq t, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
    obtain ⟨U, hUdet, hU0⟩ := exists_unimodular_first_row (Nat.succ_pos len) c' hprim
    let B₁ := applyBlockMatrix s hsl U B
    have hB₁ := linearIndependent_applyBlockMatrix s hsl hUdet hB
    have hgs_s : ‖gramSchmidt ℝ (realRows B₁) ⟨s, by omega⟩‖ =
        ZLattice.minimum (Submodule.span ℤ (Set.range P)) := by
      have hdiag : ‖gramSchmidt ℝ (realRows B₁) ⟨s, by omega⟩‖ =
          ‖projBlockBasis (realRows B₁) s (len + 1) hsl ⟨0, Nat.succ_pos len⟩‖ := by
        have hgs0 := gramSchmidt_projBlockBasis hB₁ s (len + 1) hsl ⟨0, Nat.succ_pos len⟩
        have hdef0 : gramSchmidt ℝ (projBlockBasis (realRows B₁) s (len + 1) hsl)
            ⟨0, Nat.succ_pos len⟩ =
            projBlockBasis (realRows B₁) s (len + 1) hsl ⟨0, Nat.succ_pos len⟩ := by
          rw [gramSchmidt_def]
          have hempty : Finset.Iio (⟨0, Nat.succ_pos len⟩ : Fin (len + 1)) = ∅ := by
            ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
            exact Fin.zero_le j
          rw [hempty, Finset.sum_empty, sub_zero]
        rw [hdef0] at hgs0
        rw [hgs0, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        congr 2
      have hnorm0 : ‖projBlockBasis (realRows B₁) s (len + 1) hsl ⟨0, Nat.succ_pos len⟩‖ =
          ‖∑ t : Fin (len + 1), c' t • P t‖ := by
        let e0 : Fin (len + 1) → ℤ := Pi.single ⟨0, Nat.succ_pos len⟩ 1
        have h := norm_sum_projBlockBasis_applyBlockMatrix s hsl hUdet hB e0
        have hl : ∑ t : Fin (len + 1), e0 t •
            projBlockBasis (realRows B₁) s (len + 1) hsl t =
            projBlockBasis (realRows B₁) s (len + 1) hsl ⟨0, Nat.succ_pos len⟩ := by
          rw [Finset.sum_eq_single ⟨0, Nat.succ_pos len⟩]
          · simp only [e0, Pi.single_eq_same, one_smul]
          · intro t _ ht; simp only [e0, Pi.single_apply, ht, ↓reduceIte, zero_smul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hr : ∀ r : Fin (len + 1), (∑ t : Fin (len + 1), e0 t * U t r) = c' r := by
          intro r
          rw [Finset.sum_eq_single ⟨0, Nat.succ_pos len⟩]
          · simp only [e0, Pi.single_eq_same, one_mul, hU0 r]
          · intro t _ ht; simp only [e0, Pi.single_apply, ht, ↓reduceIte, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [hl] at h
        simpa [hr, P] using h
      have hvec_eq : ∑ t : Fin (len + 1), c t • P t =
          (g : ℝ) • ∑ t : Fin (len + 1), c' t • P t := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hc_eq t, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul,
          Int.cast_natCast, mul_smul]
      have hnorm_c' : ‖∑ t : Fin (len + 1), c' t • P t‖ ≤ ‖∑ t : Fin (len + 1), c t • P t‖ := by
        rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Nat.cast_pos.mpr hg_pos)]
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        nlinarith [norm_nonneg (∑ t : Fin (len + 1), c' t • P t)]
      have hc'_ne : ∑ t : Fin (len + 1), c' t • P t ≠ 0 := by
        intro h0
        apply hv0
        rw [hvec_eq, h0, smul_zero]
      have hc'_mem : ∑ t : Fin (len + 1), c' t • P t ∈ Submodule.span ℤ (Set.range P) :=
        Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      have hge_min := ZLattice.minimum_le_norm hc'_mem hc'_ne
      rw [hdiag, hnorm0]
      linarith
    -- Recurse on `[s + 1, s + len + 1)`.
    obtain ⟨B', hB', hspan', hout', hpref', hhkz'⟩ :=
      exists_block_hkz len (s + 1) (by omega) B₁ hB₁
    refine ⟨B', hB', hspan'.trans (span_applyBlockMatrix_eq s hsl hUdet B), ?_, ?_, ?_⟩
    · intro i hi
      rw [hout' i (by omega), rows_applyBlockMatrix_of_not_mem s hsl U B hi]
    · intro m hm
      rw [hpref' m (by rcases hm with h | h <;> [left; right] <;> omega),
        span_prefix_applyBlockMatrix s hsl hUdet B hm]
    · intro t ht1 ht2
      by_cases hts : t = s
      · subst hts
        have hgs_eq : gramSchmidt ℝ (realRows B') ⟨t, by omega⟩ =
            gramSchmidt ℝ (realRows B₁) ⟨t, by omega⟩ := by
          refine gramSchmidt_congr_Iic fun j hj ↦ ?_
          rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, hout' j (by
            have : j.val ≤ t := hj; omega)]
        rw [hgs_eq, hgs_s]
        have hmin1 := (minimum_projBlockBasis_eq_of_span_prefix t hsl hB hB₁
          (span_prefix_applyBlockMatrix t hsl hUdet B (Or.inl le_rfl))
          (span_prefix_applyBlockMatrix t hsl hUdet B (Or.inr le_rfl))).1.symm
        rw [hmin1]
        have hmin2 := (minimum_projBlockBasis_eq_of_span_prefix t hsl hB₁ hB'
          (hpref' t (Or.inl (by omega))) (hpref' (t + (len + 1)) (Or.inr (by omega)))).1
        rw [← hmin2]
        exact minimum_projBlockBasis_congr_len (by omega) hsl (by omega) (realRows B')
      · rw [hhkz' t (by omega) (by omega)]
        exact minimum_projBlockBasis_congr_len (by omega) (by omega) (by omega) (realRows B')

/-- HKZ-reduce the first `r` primal blocks `[0, w), [w, 2w), …, [(r-1)w, min(rw, n))`, leaving all
block-boundary prefix spans `m * w` invariant. -/
private theorem exists_prefix_blocks_hkz {n w : ℕ} (hw : 0 < w) :
    ∀ (r : ℕ) (B : Vector (Vector ℤ n) n),
      LinearIndependent ℝ (realRows B) →
      ∃ B' : Vector (Vector ℤ n) n,
        LinearIndependent ℝ (realRows B') ∧
        Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
        (∀ m : ℕ, Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m * w} ↦
            realRows B' i.1) =
          Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m * w} ↦
            realRows B i.1)) ∧
        (∀ (q s : ℕ), q < r → q * w ≤ s → (hs2 : s < min ((q + 1) * w) n) →
          let k := min ((q + 1) * w) n - s
          ∀ hsk : s + k ≤ n,
            ‖gramSchmidt ℝ (realRows B') ⟨s, by omega⟩‖ =
              ZLattice.minimum (Submodule.span ℤ (Set.range
                (projBlockBasis (realRows B') s k hsk))))
  | 0, B, hB => ⟨B, hB, rfl, fun _ ↦ rfl, fun _ _ hq _ _ ↦ by omega⟩
  | r + 1, B, hB => by
    obtain ⟨B₁, hB₁, hspan₁, hpref₁, hhkz₁⟩ := exists_prefix_blocks_hkz hw r B hB
    by_cases hr : r * w < n
    · let e : ℕ := min ((r + 1) * w) n
      let len : ℕ := e - r * w
      have hr_le : r * w ≤ (r + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ r)
      have hlen : r * w + len ≤ n := by omega
      obtain ⟨B', hB', hspan', hout', hpref', hhkz'⟩ := exists_block_hkz len (r * w) hlen B₁ hB₁
      refine ⟨B', hB', hspan'.trans hspan₁, ?_, ?_⟩
      · intro m
        have hm_cases : m * w ≤ r * w ∨ r * w + len ≤ m * w := by
          by_cases hmr : m ≤ r
          · left; exact Nat.mul_le_mul_right w hmr
          · right
            have h1 : (r + 1) * w ≤ m * w := Nat.mul_le_mul_right w (by omega)
            omega
        rw [hpref' (m * w) hm_cases, hpref₁ m]
      · intro q s hq hs1 hs2 k hsk
        by_cases hqr : q = r
        · subst hqr
          rw [hhkz' s hs1 (by omega)]
          exact minimum_projBlockBasis_congr_len (by omega) (by omega) hsk (realRows B')
        · have hqlt : q < r := by omega
          have hs_lt : s < r * w := by
            have : (q + 1) * w ≤ r * w := Nat.mul_le_mul_right w (by omega)
            omega
          have hsk_le : s + k ≤ r * w := by
            have : (q + 1) * w ≤ r * w := Nat.mul_le_mul_right w (by omega)
            omega
          have hgs_eq : gramSchmidt ℝ (realRows B') ⟨s, by omega⟩ =
              gramSchmidt ℝ (realRows B₁) ⟨s, by omega⟩ := by
            refine gramSchmidt_congr_Iic fun j hj ↦ ?_
            have hj_lt : j.val < r * w := lt_of_le_of_lt hj hs_lt
            rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, hout' j (by omega)]
          have hmin_eq := (minimum_projBlockBasis_eq_of_span_prefix s hsk hB₁ hB'
            (hpref' s (Or.inl hs_lt.le)) (hpref' (s + k) (Or.inl hsk_le))).1
          rw [hgs_eq, hmin_eq]
          exact hhkz₁ q s hqlt hs1 hs2 hsk
    · refine ⟨B₁, hB₁, hspan₁, hpref₁, fun q s hq hs1 hs2 hsk ↦ ?_⟩
      have hqlt : q < r := by
        by_contra hge
        have hqr : q = r := by omega
        subst hqr
        omega
      exact hhkz₁ q s hqlt hs1 hs2 hsk

/-- Positive integer slide potential `∏_{m=1}^{⌊(n-1)/w⌋} det(Gram(b_0, …, b_{mw-1}))`. -/
private noncomputable def slidePotential {n : ℕ} (w : ℕ) (B : Vector (Vector ℤ n) n) : ℕ :=
  ∏ m ∈ Finset.Icc 1 ((n - 1) / w),
    if hm : m * w ≤ n then prefixGramDet (m * w) hm B else 1

private theorem slidePotential_eq_of_block_prefix_eq {n w : ℕ}
    {B B' : Vector (Vector ℤ n) n} (hB : LinearIndependent ℝ (realRows B))
    (hpref : ∀ m : ℕ,
      Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m * w} ↦ realRows B' i.1) =
        Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < m * w} ↦ realRows B i.1)) :
    slidePotential w B' = slidePotential w B := by
  unfold slidePotential
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases hm : m * w ≤ n
  · simp only [hm, ↓reduceDIte]
    exact prefixGramDet_eq_of_span_prefix_eq (m * w) hm hB (hpref m)
  · simp only [hm, ↓reduceDIte]

/-- Dual DSVP improvement step: if block `q` (`(q+1) w < n`) fails `dualDSVP`, there is a
unimodular transform on `[q w + 1, (q+1) w]` strictly decreasing `slidePotential w B`. -/
private theorem exists_dual_dsvp_decrease {n w : ℕ} (hw : 2 ≤ w)
    {B : Vector (Vector ℤ n) n} (hB : LinearIndependent ℝ (realRows B))
    {q : ℕ} (hq : (q + 1) * w < n)
    (hfail : ¬ ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖⁻¹ =
      ZLattice.minimum (Submodule.span ℤ (Set.range
        (revDualBasis (projBlockBasis (realRows B) (q * w + 1) w
          (by have := add_one_mul q w; omega)))))) :
    ∃ B' : Vector (Vector ℤ n) n,
      LinearIndependent ℝ (realRows B') ∧
      Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
      slidePotential w B' < slidePotential w B := by
  let s : ℕ := q * w + 1
  have hsw : s + w ≤ n := by
    have : (q + 1) * w = q * w + w := by ring
    omega
  let P := projBlockBasis (realRows B) s w hsw
  have hliP := linearIndependent_projBlockBasis hB s w hsw
  have hliR := linearIndependent_revDualBasis hliP
  obtain ⟨hdiscR, _⟩ := discrete_and_isZLattice_span hliR
  have hw_pos : 0 < w := by omega
  have hne_bot : Submodule.span ℤ (Set.range (revDualBasis P)) ≠ ⊥ := by
    intro hbot
    have hmem : revDualBasis P ⟨0, hw_pos⟩ ∈
        (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin w))) :=
      hbot ▸ Submodule.subset_span ⟨⟨0, hw_pos⟩, rfl⟩
    exact hliR.ne_zero ⟨0, hw_pos⟩ (by simpa using hmem)
  obtain ⟨y, hy_mem, hy0, hy_min⟩ := ZLattice.exists_norm_eq_minimum hne_bot
  -- Note `‖b*_{(q+1)*w}‖⁻¹ = ‖revDualBasis P 0‖ ≥ λ₁ = ‖y‖`, so `hfail` gives strict `<`.
  have hlast_norm : ‖revDualBasis P ⟨0, hw_pos⟩‖ =
      ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖⁻¹ := by
    rw [norm_revDualBasis_zero_eq_inv_last hw_pos hliP, gramSchmidt_projBlockBasis hB s w hsw,
      norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    congr 3; ext; dsimp [s]
    have : (q + 1) * w = q * w + w := by ring
    omega
  have hy_lt : ‖y‖ < ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖⁻¹ := by
    have hle : ‖y‖ ≤ ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖⁻¹ := by
      rw [hy_min, ← hlast_norm]
      exact ZLattice.minimum_le_norm (Submodule.subset_span ⟨⟨0, hw_pos⟩, rfl⟩)
        (hliR.ne_zero ⟨0, hw_pos⟩)
    exact lt_of_le_of_ne hle (fun h ↦ hfail (hy_min ▸ h.symm))
  -- Expand `y` in `dualBasis P`, make primitive `c'`, extend to unimodular `V`,
  -- and set `U = (V_rev⁻¹)ᵀ`.
  have hy_dual : y ∈ Submodule.span ℤ (Set.range (dualBasis P)) := by
    rwa [span_dualBasis_eq_dualSubmodule hliP, ← span_revDualBasis_eq_dualSubmodule hliP]
  rw [Submodule.mem_span_range_iff_exists_fun] at hy_dual
  rcases hy_dual with ⟨c, rfl⟩
  let g : ℕ := Finset.gcd Finset.univ (fun t : Fin w ↦ (c t).natAbs)
  have hg_pos : 0 < g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    apply hy0
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hdvd : (c t).natAbs = 0 :=
      Nat.eq_zero_of_zero_dvd (h0 ▸ Finset.gcd_dvd (Finset.mem_univ t))
    rw [Int.natAbs_eq_zero.mp hdvd, zero_smul]
  let c' : Fin w → ℤ := fun t ↦ c t / (g : ℤ)
  have hc_eq : ∀ t : Fin w, c t = (g : ℤ) * c' t := by
    intro t
    have hdvd : (g : ℤ) ∣ c t := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ t))
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hprim : Finset.gcd Finset.univ (fun t : Fin w ↦ (c' t).natAbs) = 1 := by
    have hmul : g * Finset.gcd Finset.univ (fun t : Fin w ↦ (c' t).natAbs) = g := by
      calc g * Finset.gcd Finset.univ (fun t : Fin w ↦ (c' t).natAbs)
          = normalize g * Finset.gcd Finset.univ (fun t : Fin w ↦ (c' t).natAbs) := by simp
        _ = Finset.gcd Finset.univ (fun t : Fin w ↦ g * (c' t).natAbs) :=
            Finset.gcd_mul_left.symm
        _ = Finset.gcd Finset.univ (fun t : Fin w ↦ (c t).natAbs) := by
            refine Finset.gcd_congr rfl fun t _ ↦ ?_
            rw [hc_eq t, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  obtain ⟨V0, hV0det, hV0_row0⟩ := exists_unimodular_first_row hw_pos c' hprim
  let V : Matrix (Fin w) (Fin w) ℤ := Matrix.of fun i j ↦ V0 (Fin.rev i) j
  have hVdet : |V.det| = 1 := by
    let σ : Equiv.Perm (Fin w) := Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
    have hV_eq : V = V0.submatrix σ id := by ext i j; rfl
    rw [hV_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute',
      Matrix.det_transpose, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hV0det]
  have hVunit : IsUnit V.det := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hVdet with h1 | h1
    · rw [h1]; exact isUnit_one
    · rw [h1]; exact isUnit_neg_one
  let U : Matrix (Fin w) (Fin w) ℤ := (V⁻¹)ᵀ
  have hUdet : |U.det| = 1 := by
    have hmul : V.det * (V⁻¹).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv V hVunit, Matrix.det_one]
    have hinv_abs : |(V⁻¹).det| = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    simpa [U, Matrix.det_transpose] using hinv_abs
  let B' := applyBlockMatrix s hsw U B
  have hB' := linearIndependent_applyBlockMatrix s hsw hUdet hB
  let P' := projBlockBasis (realRows B') s w hsw
  have hliP' := linearIndependent_projBlockBasis hB' s w hsw
  -- Use the orthogonal isometry `Q = gsoProj B' ∘ gsoEmbed B` to identify `dualBasis P' (w - 1)`.
  have hpref_s := span_prefix_applyBlockMatrix s hsw hUdet B (Or.inl le_rfl)
  have hpref_sw := span_prefix_applyBlockMatrix s hsw hUdet B (Or.inr le_rfl)
  let Q : EuclideanSpace ℝ (Fin w) →ₗ[ℝ] EuclideanSpace ℝ (Fin w) :=
    (gsoProj (realRows B') s w hsw).comp (gsoEmbed (realRows B) s w hsw)
  have hQ_inner : ∀ u v, inner ℝ (Q u) (Q v) = inner ℝ u v := by
    intro u v
    -- `B'` agrees with `B` on `< s`, so `gsoEmbed B u` lies in the `(s+w)`-prefix and `⊥ < s`.
    have hRs : Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s} ↦ realRows B' i.1) =
        Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s} ↦ realRows B i.1) := by
      congr 1; ext x; constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨⟨i, hi⟩, by dsimp only; rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
          rows_applyBlockMatrix_of_not_mem s hsw U B (by omega)]⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨⟨i, hi⟩, by dsimp only; rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
          rows_applyBlockMatrix_of_not_mem s hsw U B (by omega)]⟩
    have hRsw :
        Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + w} ↦ realRows B' i.1) =
          Submodule.span ℝ (Set.range fun i : {i : Fin n // i.val < s + w} ↦ realRows B i.1) := by
      apply le_antisymm <;> rw [Submodule.span_le]
      · rintro _ ⟨i, rfl⟩
        dsimp only
        have hm : realRows B' i.1 ∈ Submodule.span ℤ
            (Set.range fun j : {j : Fin n // j.val < s + w} ↦ realRows B j.1) :=
          hpref_sw ▸ Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        rcases hm with ⟨a, ha⟩
        rw [← ha]
        exact Submodule.sum_mem _ fun j _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        dsimp only
        have hm : realRows B i.1 ∈ Submodule.span ℤ
            (Set.range fun j : {j : Fin n // j.val < s + w} ↦ realRows B' j.1) :=
          hpref_sw.symm ▸ Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        rcases hm with ⟨a, ha⟩
        rw [← ha]
        exact Submodule.sum_mem _ fun j _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hQe : ∀ t : EuclideanSpace ℝ (Fin w),
        gsoEmbed (realRows B') s w hsw (Q t) = gsoEmbed (realRows B) s w hsw t := by
      intro t
      refine gsoEmbed_gsoProj_eq_self_of_mem hB' s w hsw ?_ ?_
      · rw [hRsw]
        rw [gsoEmbed_apply]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [gsoFrame_eq]
        refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
        refine Submodule.span_mono ?_ (gramSchmidt_mem_span ℝ (realRows B)
          (le_refl (⟨s + r.val, by omega⟩ : Fin n)))
        rintro _ ⟨j, hj, rfl⟩
        have : j.val ≤ s + r.val := hj
        exact ⟨⟨j, by omega⟩, rfl⟩
      · intro i hi
        rw [realRows_eq_intToEuclidean, rows_applyBlockMatrix_of_not_mem s hsw U B (by omega),
          ← realRows_eq_intToEuclidean]
        rw [gsoEmbed_apply, inner_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [inner_smul_right, gsoFrame_eq, inner_smul_right, real_inner_comm,
          gramSchmidt_inv_triangular ℝ (realRows B) (Fin.mk_lt_mk.mpr (by omega)),
          mul_zero, mul_zero]
    rw [← inner_gsoEmbed hB' s w hsw, hQe u, hQe v, inner_gsoEmbed hB s w hsw]
  have hQ_norm : ∀ u, ‖Q u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖Q u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hQ_inner]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  -- Relate `P' i` to `Q (∑ r, U i r • P r)`.
  have hP'_eq : ∀ i : Fin w, P' i = Q (∑ r : Fin w, U i r • P r) := by
    intro i
    have hrow := realRows_applyBlockMatrix_of_mem s hsw U B i
    have hproj_eq : P' i = gsoProj (realRows B') s w hsw (realRows B' ⟨s + i.val, by omega⟩) :=
      (gsoProj_self_eq_projBlockBasis (realRows B') s w hsw i).symm
    rw [hproj_eq, hrow, map_sum]
    simp_rw [map_zsmul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_zsmul]
    congr 1
    -- Show `gsoProj B' (b_{s+r}) = Q (P r)`.
    have hdiff : realRows B ⟨s + r.val, by omega⟩ - gsoEmbed (realRows B) s w hsw (P r) ∈
        Submodule.span ℝ (Set.range fun j : {j : Fin n // j.val < s} ↦ realRows B' j.1) := by
      have htri := gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) ⟨s + r.val, by omega⟩
      -- Expand `b_{s+r}` into `< s` and `≥ s` parts; the `≥ s` part IS `gsoEmbed B (P r)`.
      have hge_part : gsoEmbed (realRows B) s w hsw (P r) =
          gramSchmidt ℝ (realRows B) ⟨s + r.val, by omega⟩ +
            ∑ j ∈ Finset.Iio (⟨s + r.val, by omega⟩ : Fin n) with s ≤ j.val,
              gramSchmidtCoeff ℝ (realRows B) ⟨s + r.val, by omega⟩ j •
                gramSchmidt ℝ (realRows B) j := by
        rw [gsoEmbed_apply]
        have hsub_r : Finset.Iic r ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub_r]
        · have hsplit_r : Finset.Iic r = insert r (Finset.Iio r) := by
            ext t
            simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
            exact le_iff_eq_or_lt
          rw [hsplit_r, Finset.sum_insert (by simp)]
          congr 1
          · have hpos := norm_pos_iff.mpr (gramSchmidt_ne_zero (⟨s + r.val, by omega⟩ : Fin n) hB)
            rw [projBlockBasis_diag hB s w hsw r, gsoFrame_eq, smul_smul, mul_inv_cancel₀ hpos.ne',
              one_smul]
          · refine Finset.sum_bij (fun t _ ↦ (⟨s + t.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
            · intro t ht
              have htr : t < r := Finset.mem_Iio.mp ht
              simp only [Finset.mem_filter, Finset.mem_Iio]
              exact ⟨Fin.mk_lt_mk.mpr (by omega), by omega⟩
            · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_Iio] at hj
              have hlt : j.val < s + r.val := hj.1
              exact ⟨⟨j.val - s, by omega⟩, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (by omega)),
                Fin.ext (by dsimp; omega)⟩
            · intro t ht
              have htr : t < r := Finset.mem_Iio.mp ht
              have hpos := norm_pos_iff.mpr (gramSchmidt_ne_zero (⟨s + t.val, by omega⟩ : Fin n) hB)
              rw [projBlockBasis_lower hB s w hsw htr, gsoFrame_eq, smul_smul, mul_assoc,
                mul_inv_cancel₀ hpos.ne', mul_one]
        · intro t _ ht
          have hrt : r < t := lt_of_not_ge (by simpa using ht)
          rw [projBlockBasis_eq_zero_of_lt (realRows B) s w hsw hrt, zero_smul]
      have hdiff_eq : realRows B ⟨s + r.val, by omega⟩ - gsoEmbed (realRows B) s w hsw (P r) =
          ∑ j ∈ Finset.Iio (⟨s + r.val, by omega⟩ : Fin n) with j.val < s,
            gramSchmidtCoeff ℝ (realRows B) ⟨s + r.val, by omega⟩ j •
              gramSchmidt ℝ (realRows B) j := by
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Finset.Iio (⟨s + r.val, by omega⟩ : Fin n))
          (fun j : Fin n ↦ j.val < s)
          (fun j ↦ gramSchmidtCoeff ℝ (realRows B) ⟨s + r.val, by omega⟩ j •
            gramSchmidt ℝ (realRows B) j)).symm
        have hnot_eq : Finset.filter (fun j : Fin n ↦ ¬ j.val < s)
            (Finset.Iio (⟨s + r.val, by omega⟩ : Fin n)) =
            Finset.filter (fun j : Fin n ↦ s ≤ j.val)
            (Finset.Iio (⟨s + r.val, by omega⟩ : Fin n)) := by
          ext j; simp only [Finset.mem_filter, not_lt]
        rw [hnot_eq] at hpart
        rw [htri, hge_part, hpart]
        abel
      rw [hdiff_eq]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      have hj_lt : j.val < s := (Finset.mem_filter.mp hj).2
      refine Submodule.span_mono ?_ (gramSchmidt_mem_span ℝ (realRows B) (le_refl j))
      rintro _ ⟨m, hm, rfl⟩
      have hm_lt : m.val < s := lt_of_le_of_lt hm hj_lt
      exact ⟨⟨m, hm_lt⟩, by dsimp only; rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
        rows_applyBlockMatrix_of_not_mem s hsw U B (by omega)]⟩
    have hzero : gsoProj (realRows B') s w hsw
        (realRows B ⟨s + r.val, by omega⟩ - gsoEmbed (realRows B) s w hsw (P r)) = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun a c _ _ ha hc ↦ by rw [map_add, ha, hc, add_zero])
        (fun t a _ ha ↦ by rw [map_smul, ha, smul_zero]) hdiff
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact gsoProj_apply_lt_eq_zero s w hsw hj
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  -- Identify `Q z = revDualBasis P' 0`, where `z = ∑ r, c' r • dualBasis P r`.
  let z : EuclideanSpace ℝ (Fin w) := ∑ r : Fin w, c' r • dualBasis P r
  have hQz_eq : Q z = revDualBasis P' ⟨0, hw_pos⟩ := by
    have hrev0 : Fin.rev (⟨0, hw_pos⟩ : Fin w) = ⟨w - 1, by omega⟩ := by
      ext; simp only [Fin.val_rev]
    have hinner_eq : ∀ i : Fin w,
        inner ℝ (P' i) (Q z - revDualBasis P' ⟨0, hw_pos⟩) = 0 := by
      intro i
      rw [inner_sub_right, inner_revDualBasis hliP' i ⟨0, hw_pos⟩, hrev0, hP'_eq i, hQ_inner]
      have h1 : inner ℝ (∑ r : Fin w, U i r • P r) z =
          ((U * Vᵀ) i ⟨w - 1, by omega⟩ : ℝ) := by
        simp only [z, sum_inner, inner_sum]
        have hVlast : ∀ r : Fin w, V ⟨w - 1, by omega⟩ r = c' r := fun r ↦ by
          have hrev_last : Fin.rev (⟨w - 1, by omega⟩ : Fin w) = ⟨0, hw_pos⟩ := by
            ext; simp only [Fin.val_rev]; omega
          simp [V, hrev_last, hV0_row0 r]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real, inner_dualBasis hliP r r, hVlast r]
          simp
        · intro m _ hmr
          rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real, inner_dualBasis hliP m r]
          simp [hmr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hUV : U * Vᵀ = 1 := by
        have hmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVunit
        have ht := congrArg Matrix.transpose hmul
        simpa [U, Matrix.transpose_mul] using ht
      rw [h1, hUV, Matrix.one_apply]
      by_cases hi : i = ⟨w - 1, by omega⟩ <;> simp [hi]
    have htop : Submodule.span ℝ (Set.range P') = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hliP']; simp)
    have hall : ∀ v : EuclideanSpace ℝ (Fin w),
        inner ℝ v (Q z - revDualBasis P' ⟨0, hw_pos⟩) = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range P') := by rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨a, rfl⟩
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hinner_eq i, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
  -- Strict GSO norm increase at index `(q + 1) * w`.
  have hnorm_inc : ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖ <
      ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖ := by
    have hlast' : ‖revDualBasis P' ⟨0, hw_pos⟩‖ =
        ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖⁻¹ := by
      rw [norm_revDualBasis_zero_eq_inv_last hw_pos hliP', gramSchmidt_projBlockBasis hB' s w hsw,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      congr 3; ext; dsimp [s]
      have : (q + 1) * w = q * w + w := by ring
      omega
    have hz_le : ‖z‖ ≤ ‖∑ t : Fin w, c t • dualBasis P t‖ := by
      have hvec : ∑ t : Fin w, c t • dualBasis P t = (g : ℝ) • z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hc_eq t, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul,
          Int.cast_natCast, mul_smul]
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (Nat.cast_pos.mpr hg_pos)]
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      nlinarith [norm_nonneg z]
    have hinv_lt : ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖⁻¹ <
        ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖⁻¹ := by
      rw [← hlast', ← hQz_eq, hQ_norm z]
      exact lt_of_le_of_lt hz_le hy_lt
    have hposB := norm_pos_iff.mpr (gramSchmidt_ne_zero (⟨(q + 1) * w, hq⟩ : Fin n) hB)
    have hposB' := norm_pos_iff.mpr (gramSchmidt_ne_zero (⟨(q + 1) * w, hq⟩ : Fin n) hB')
    exact (inv_lt_inv₀ hposB' hposB).mp hinv_lt
  -- Show `slidePotential w B' < slidePotential w B` strictly in `ℕ`.
  refine ⟨B', hB', span_applyBlockMatrix_eq s hsw hUdet B, ?_⟩
  unfold slidePotential
  have hmem_q1 : q + 1 ∈ Finset.Icc 1 ((n - 1) / w) := by
    rw [Finset.mem_Icc]
    refine ⟨by omega, (Nat.le_div_iff_mul_le hw_pos).mpr (by omega)⟩
  have hdet_lt : prefixGramDet ((q + 1) * w) hq.le B' < prefixGramDet ((q + 1) * w) hq.le B := by
    have hsw_eq : (q + 1) * w + 1 = s + w := by dsimp [s]; ring
    have hdet_sw : prefixGramDet ((q + 1) * w + 1) (by omega) B' =
        prefixGramDet ((q + 1) * w + 1) (by omega) B := by
      refine prefixGramDet_eq_of_span_prefix_eq _ (by omega) hB ?_
      exact span_prefix_applyBlockMatrix s hsw hUdet B (Or.inr (by omega))
    have hsplit_det : ∀ (C : Vector (Vector ℤ n) n) (hC : LinearIndependent ℝ (realRows C)),
        (prefixGramDet ((q + 1) * w + 1) (by omega) C : ℝ) =
          (prefixGramDet ((q + 1) * w) hq.le C : ℝ) *
            ‖gramSchmidt ℝ (realRows C) ⟨(q + 1) * w, hq⟩‖ ^ 2 := by
      intro C hC
      rw [prefixGramDet_cast _ _ C, prefixGramDet_cast _ _ C]
      rw [Fin.prod_univ_castSucc]
      rfl
    have heq_mul : (prefixGramDet ((q + 1) * w) hq.le B' : ℝ) *
          ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖ ^ 2 =
        (prefixGramDet ((q + 1) * w) hq.le B : ℝ) *
          ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖ ^ 2 := by
      rw [← hsplit_det B' hB', ← hsplit_det B hB, hdet_sw]
    have hsq_lt : ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖ ^ 2 <
        ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖ ^ 2 :=
      pow_lt_pow_left₀ hnorm_inc (norm_nonneg _) two_ne_zero
    have hpos' : (0 : ℝ) < (prefixGramDet ((q + 1) * w) hq.le B' : ℝ) :=
      Nat.cast_pos.mpr (prefixGramDet_pos _ hq.le hB')
    have hpos_sq : 0 < ‖gramSchmidt ℝ (realRows B) ⟨(q + 1) * w, hq⟩‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero _ hB))
    have hltR : (prefixGramDet ((q + 1) * w) hq.le B' : ℝ) <
        (prefixGramDet ((q + 1) * w) hq.le B : ℝ) := by nlinarith
    exact_mod_cast hltR
  rw [← Finset.mul_prod_erase _ _ hmem_q1, ← Finset.mul_prod_erase _ _ hmem_q1]
  have hrest_eq :
      ∏ m ∈ (Finset.Icc 1 ((n - 1) / w)).erase (q + 1),
          (if hm : m * w ≤ n then prefixGramDet (m * w) hm B' else 1) =
        ∏ m ∈ (Finset.Icc 1 ((n - 1) / w)).erase (q + 1),
          (if hm : m * w ≤ n then prefixGramDet (m * w) hm B else 1) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hne : m ≠ q + 1 := (Finset.mem_erase.mp hm).1
    by_cases hmn : m * w ≤ n
    · simp only [hmn, ↓reduceDIte]
      have hcases : m * w ≤ s ∨ s + w ≤ m * w := by
        by_cases hlt : m ≤ q
        · left
          have := Nat.mul_le_mul_right w hlt
          dsimp [s]; omega
        · right
          have hge : q + 2 ≤ m := by omega
          have := Nat.mul_le_mul_right w hge
          have h2 : (q + 2) * w = q * w + 2 * w := by ring
          dsimp [s]; omega
      exact prefixGramDet_eq_of_span_prefix_eq (m * w) hmn hB
        (span_prefix_applyBlockMatrix s hsw hUdet B hcases)
    · simp only [hmn, ↓reduceDIte]
  have hrest_pos : 0 < ∏ m ∈ (Finset.Icc 1 ((n - 1) / w)).erase (q + 1),
      (if hm : m * w ≤ n then prefixGramDet (m * w) hm B else 1) := by
    refine Finset.prod_pos fun m _ ↦ ?_
    by_cases hmn : m * w ≤ n
    · simp only [hmn, ↓reduceDIte]; exact prefixGramDet_pos _ hmn hB
    · simp only [hmn, ↓reduceDIte]; exact one_pos
  rw [hrest_eq]
  simp only [hq.le, ↓reduceDIte]
  exact Nat.mul_lt_mul_of_pos_right hdet_lt hrest_pos

/-- Well-founded slide descent: every full-rank integer basis spans a lattice having a basis
satisfying both `primalHKZ` and `dualDSVP`. -/
private theorem exists_primal_dual_reduced {n w : ℕ} (hw : 2 ≤ w) :
    ∀ (pot : ℕ) (B : Vector (Vector ℤ n) n),
      LinearIndependent ℝ (realRows B) → slidePotential w B = pot →
      ∃ B' : Vector (Vector ℤ n) n,
        LinearIndependent ℝ (realRows B') ∧
        Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
        (∀ (q s : ℕ), q * w ≤ s → (hs2 : s < min ((q + 1) * w) n) →
          let k := min ((q + 1) * w) n - s
          ∀ hsk : s + k ≤ n,
            ‖gramSchmidt ℝ (realRows B') ⟨s, by omega⟩‖ =
              ZLattice.minimum (Submodule.span ℤ (Set.range
                (projBlockBasis (realRows B') s k hsk)))) ∧
        (∀ (q : ℕ) (hq : (q + 1) * w < n),
          let s := q * w + 1
          ∀ hsw : s + w ≤ n,
            ‖gramSchmidt ℝ (realRows B') ⟨(q + 1) * w, hq⟩‖⁻¹ =
              ZLattice.minimum (Submodule.span ℤ (Set.range
                (revDualBasis (projBlockBasis (realRows B') s w hsw))))) := by
  classical
  intro pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro B hB hpot
    -- First HKZ-reduce all primal blocks (preserving `slidePotential w B`).
    obtain ⟨B₁, hB₁, hspan₁, hpref₁, hhkz₁⟩ :=
      exists_prefix_blocks_hkz (by omega : 0 < w) (n + 1) B hB
    have hpot₁ : slidePotential w B₁ = pot :=
      (slidePotential_eq_of_block_prefix_eq hB hpref₁).trans hpot
    by_cases hdual : ∀ (q : ℕ) (hq : (q + 1) * w < n),
        ‖gramSchmidt ℝ (realRows B₁) ⟨(q + 1) * w, hq⟩‖⁻¹ =
          ZLattice.minimum (Submodule.span ℤ (Set.range
            (revDualBasis (projBlockBasis (realRows B₁) (q * w + 1) w
              (by have := add_one_mul q w; omega)))))
    · refine ⟨B₁, hB₁, hspan₁, ?_, ?_⟩
      · intro q s hs1 hs2 k hsk
        have hqlt : q < n + 1 := by
          have : q * 1 ≤ q * w := Nat.mul_le_mul_left q (by omega)
          omega
        exact hhkz₁ q s hqlt hs1 hs2 hsk
      · intro q hq s hsw
        exact hdual q hq
    · push Not at hdual
      rcases hdual with ⟨q, hq, hfail⟩
      obtain ⟨B₂, hB₂, hspan₂, hpot_lt⟩ := exists_dual_dsvp_decrease hw hB₁ hq hfail
      rw [hpot₁] at hpot_lt
      obtain ⟨B', hB', hspan', hhkz', hdual'⟩ := ih (slidePotential w B₂) hpot_lt B₂ hB₂ rfl
      exact ⟨B', hB', hspan'.trans (hspan₂.trans hspan₁), hhkz', hdual'⟩

/-- Elementary row subtraction: replace row `i` of `B` by `row i - c • row j` (`j < i`), leaving
all prefix spans and all Gram–Schmidt vectors `gramSchmidt ℝ (realRows B)` invariant. -/
private def subRowMul {n : ℕ} (B : Vector (Vector ℤ n) n) (i j : Fin n) (c : ℤ) :
    Vector (Vector ℤ n) n :=
  Vector.ofFn fun r : Fin n ↦
    if r = i then Vector.ofFn fun col : Fin n ↦ rows B i col - c * rows B j col
    else B[r]

private theorem subRowMul_invariants {n : ℕ} {B : Vector (Vector ℤ n) n}
    (hB : LinearIndependent ℝ (realRows B)) {i j : Fin n} (hji : j < i) (c : ℤ) :
    let B' := subRowMul B i j c
    LinearIndependent ℝ (realRows B') ∧
    Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
    (∀ m : ℕ, Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B' r.1) =
      Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B r.1)) ∧
    gramSchmidt ℝ (realRows B') = gramSchmidt ℝ (realRows B) ∧
    (∀ r : Fin n, r ≠ i → realRows B' r = realRows B r) ∧
    realRows B' i = realRows B i - c • realRows B j := by
  intro B'
  have hrow_ne : ∀ r : Fin n, r ≠ i → realRows B' r = realRows B r := by
    intro r hr
    rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean]
    congr 1; ext col
    simp [B', subRowMul, hr]
  have hrow_i : realRows B' i = realRows B i - c • realRows B j := by
    rw [realRows_eq_intToEuclidean, realRows_eq_intToEuclidean, realRows_eq_intToEuclidean,
      ← map_zsmul, ← map_sub]
    congr 1; ext col
    simp [B', subRowMul, zsmul_eq_mul]
  have hpref : ∀ m : ℕ,
      Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B' r.1) =
        Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B r.1) := by
    intro m
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨r, hr⟩, rfl⟩
      dsimp only
      by_cases hri : r = i
      · subst hri
        rw [hrow_i]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, lt_trans hji hr⟩, rfl⟩))
      · rw [hrow_ne r hri]
        exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    · rintro _ ⟨⟨r, hr⟩, rfl⟩
      dsimp only
      by_cases hri : r = i
      · subst hri
        have hadd : realRows B r = realRows B' r + c • realRows B' j := by
          rw [hrow_i, hrow_ne j (ne_of_lt hji), sub_add_cancel]
        rw [hadd]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
          (Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, lt_trans hji hr⟩, rfl⟩))
      · rw [← hrow_ne r hri]
        exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
  have hspan : Submodule.span ℤ (Set.range (realRows B')) =
      Submodule.span ℤ (Set.range (realRows B)) := by
    have hr : ∀ C : Vector (Vector ℤ n) n,
        Set.range (realRows C) = Set.range (fun r : {r : Fin n // r.val < n} ↦ realRows C r.1) := by
      intro C; ext x; constructor
      · rintro ⟨r, rfl⟩; exact ⟨⟨r, r.isLt⟩, rfl⟩
      · rintro ⟨⟨r, _⟩, rfl⟩; exact ⟨r, rfl⟩
    rw [hr B', hr B, hpref n]
  have hli : LinearIndependent ℝ (realRows B') := by
    have htop : Submodule.span ℝ (Set.range (realRows B')) = ⊤ := by
      have hBtop : Submodule.span ℝ (Set.range (realRows B)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hB]; simp)
      rw [eq_top_iff, ← hBtop, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hm : realRows B r ∈ Submodule.span ℤ (Set.range (realRows B')) :=
        hspan.symm ▸ Submodule.subset_span ⟨r, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨a, ha⟩
      rw [← ha]
      exact Submodule.sum_mem _ fun k _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
  have hgs : gramSchmidt ℝ (realRows B') = gramSchmidt ℝ (realRows B) := by
    refine gramSchmidt_eq_of_sub_mem_span fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      rw [hrow_i, sub_sub_cancel_left]
      exact neg_mem (by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩))
    · rw [hrow_ne k hki, sub_self]
      exact Submodule.zero_mem _
  exact ⟨hli, hspan, hpref, hgs, hrow_ne, hrow_i⟩

/-- Size-reduce a single row `i` at indices `j` with `a ≤ j < i`, going downwards from `i - 1`. -/
private theorem exists_sizeReduce_row_tail {n : ℕ} (i : Fin n) :
    ∀ (d : ℕ), d ≤ i.val → ∀ (B : Vector (Vector ℤ n) n),
      LinearIndependent ℝ (realRows B) →
      ∃ B' : Vector (Vector ℤ n) n,
        LinearIndependent ℝ (realRows B') ∧
        (∀ m : ℕ, Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B' r.1) =
          Submodule.span ℤ (Set.range fun r : {r : Fin n // r.val < m} ↦ realRows B r.1)) ∧
        gramSchmidt ℝ (realRows B') = gramSchmidt ℝ (realRows B) ∧
        (∀ r : Fin n, r ≠ i → realRows B' r = realRows B r) ∧
        (∀ j : Fin n, i.val - d ≤ j.val → j < i → |gramSchmidtCoeff ℝ (realRows B') i j| ≤ 1 / 2)
  | 0, _, B, hB =>
    ⟨B, hB, fun _ ↦ rfl, rfl, fun _ _ ↦ rfl, fun j hj1 hj2 ↦ by
      have : j.val < i.val := hj2; omega⟩
  | d + 1, hd, B, hB => by
    obtain ⟨B₁, hB₁, hpref₁, hgs₁, hne₁, htail₁⟩ := exists_sizeReduce_row_tail i d (by omega) B hB
    let j₀ : Fin n := ⟨i.val - (d + 1), by omega⟩
    have hj₀_lt : j₀ < i := Fin.mk_lt_mk.mpr (by omega)
    let μ₀ : ℝ := gramSchmidtCoeff ℝ (realRows B₁) i j₀
    let c : ℤ := round μ₀
    let B' := subRowMul B₁ i j₀ c
    obtain ⟨hB', _, hpref', hgs', hne', hrow_i'⟩ := subRowMul_invariants hB₁ hj₀_lt c
    refine ⟨B', hB', fun m ↦ (hpref' m).trans (hpref₁ m), hgs'.trans hgs₁,
      fun r hr ↦ (hne' r hr).trans (hne₁ r hr), fun j hj1 hj2 ↦ ?_⟩
    have hcoeff_formula : ∀ k : Fin n, k < i →
        gramSchmidtCoeff ℝ (realRows B') i k =
          gramSchmidtCoeff ℝ (realRows B₁) i k -
            (c : ℝ) * (inner ℝ (gramSchmidt ℝ (realRows B₁) k) (realRows B₁ j₀) /
              ‖gramSchmidt ℝ (realRows B₁) k‖ ^ 2) := by
      intro k _
      simp only [gramSchmidtCoeff, B', hgs', hrow_i', RCLike.ofReal_real_eq_id, id_eq,
        inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, sub_div, mul_div_assoc]
    by_cases hkj : j = j₀
    · subst hkj
      have hpos : 0 < ‖gramSchmidt ℝ (realRows B₁) j₀‖ :=
        norm_pos_iff.mpr (gramSchmidt_ne_zero j₀ hB₁)
      have hself : inner ℝ (gramSchmidt ℝ (realRows B₁) j₀) (realRows B₁ j₀) =
          ‖gramSchmidt ℝ (realRows B₁) j₀‖ ^ 2 := by
        have hsub : realRows B₁ j₀ - gramSchmidt ℝ (realRows B₁) j₀ ∈
            Submodule.span ℝ (realRows B₁ '' Set.Iio j₀) := by
          simpa using neg_mem (gramSchmidt_sub_mem_span_Iio ℝ (realRows B₁) j₀)
        have h0 : inner ℝ (gramSchmidt ℝ (realRows B₁) j₀)
            (realRows B₁ j₀ - gramSchmidt ℝ (realRows B₁) j₀) = 0 := by
          refine Submodule.span_induction ?_ (by simp)
            (fun a e _ _ ha he ↦ by rw [inner_add_right, ha, he, add_zero])
            (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hsub
          rintro _ ⟨m, hm, rfl⟩
          exact gramSchmidt_inv_triangular ℝ (realRows B₁) hm
        rw [inner_sub_right, real_inner_self_eq_norm_sq] at h0
        linarith
      rw [hcoeff_formula j₀ hj2, hself, div_self (pow_ne_zero 2 hpos.ne'), mul_one]
      exact abs_sub_round μ₀
    · have hj_gt : j₀ < j := by
        have : j.val ≠ j₀.val := fun h ↦ hkj (Fin.ext h)
        exact Fin.mk_lt_mk.mpr (by dsimp [j₀] at this ⊢; omega)
      have hzero : inner ℝ (gramSchmidt ℝ (realRows B₁) j) (realRows B₁ j₀) = 0 :=
        gramSchmidt_inv_triangular ℝ (realRows B₁) hj_gt
      rw [hcoeff_formula j hj2, hzero, zero_div, mul_zero, sub_zero]
      have hj_val : i.val - d ≤ j.val := by
        have hlt : j₀.val < j.val := hj_gt
        have hj0 : j₀.val = i.val - (d + 1) := rfl
        omega
      exact htail₁ j hj_val hj2

/-- Size-reduce all rows `0, …, n - 1` while preserving prefix spans and Gram–Schmidt vectors. -/
private theorem exists_sizeReduced_same_gso {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → ∀ (B : Vector (Vector ℤ n) n),
      LinearIndependent ℝ (realRows B) →
      ∃ B' : Vector (Vector ℤ n) n,
        LinearIndependent ℝ (realRows B') ∧
        (∀ r : ℕ, Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < r} ↦ realRows B' i.1) =
          Submodule.span ℤ (Set.range fun i : {i : Fin n // i.val < r} ↦ realRows B i.1)) ∧
        gramSchmidt ℝ (realRows B') = gramSchmidt ℝ (realRows B) ∧
        (∀ i j : Fin n, i.val < m → j < i → |gramSchmidtCoeff ℝ (realRows B') i j| ≤ 1 / 2)
  | 0, _, B, hB => ⟨B, hB, fun _ ↦ rfl, rfl, fun _ _ hi _ ↦ by omega⟩
  | m + 1, hm, B, hB => by
    obtain ⟨B₁, hB₁, hpref₁, hgs₁, hsr₁⟩ := exists_sizeReduced_same_gso m (by omega) B hB
    let i₀ : Fin n := ⟨m, by omega⟩
    obtain ⟨B', hB', hpref', hgs', hne', hrow'⟩ :=
      exists_sizeReduce_row_tail i₀ m le_rfl B₁ hB₁
    refine ⟨B', hB', fun r ↦ (hpref' r).trans (hpref₁ r), hgs'.trans hgs₁, fun i j hi hji ↦ ?_⟩
    by_cases him : i = i₀
    · subst him
      exact hrow' j (by dsimp [i₀]; omega) hji
    · have hilt : i.val < m := by
        have : i.val ≠ m := fun h ↦ him (Fin.ext h)
        omega
      have hcoeff_eq : gramSchmidtCoeff ℝ (realRows B') i j =
          gramSchmidtCoeff ℝ (realRows B₁) i j := by
        simp only [gramSchmidtCoeff, hgs', hne' i him]
      rw [hcoeff_eq]
      exact hsr₁ i j hilt hji

/-- Unconditional existence of a block-Mordell-reduced (slide-reduced) basis spanning the same
lattice as any full-rank integer basis `B : Vector (Vector ℤ n) n` (`w ≥ 2`). -/
theorem exists_blockMordell_basis {n w : ℕ} (hw : 2 ≤ w) {B : Vector (Vector ℤ n) n}
    (hB : LinearIndependent ℝ (realRows B)) :
    ∃ B' : Vector (Vector ℤ n) n,
      LinearIndependent ℝ (realRows B') ∧
      Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
      IsBlockMordellReduced w (realRows B') := by
  obtain ⟨B₁, hB₁, hspan₁, hhkz₁, hdual₁⟩ :=
    exists_primal_dual_reduced hw (slidePotential w B) B hB rfl
  obtain ⟨B', hB', hpref', hgs', hsr'⟩ := exists_sizeReduced_same_gso n le_rfl B₁ hB₁
  have hspan' : Submodule.span ℤ (Set.range (realRows B')) =
      Submodule.span ℤ (Set.range (realRows B₁)) := by
    have hr : ∀ C : Vector (Vector ℤ n) n,
        Set.range (realRows C) = Set.range (fun i : {i : Fin n // i.val < n} ↦ realRows C i.1) := by
      intro C; ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, i.isLt⟩, rfl⟩
      · rintro ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [hr B', hr B₁, hpref' n]
  refine ⟨B', hB', hspan'.trans hspan₁, ?_⟩
  refine ⟨fun i j hji ↦ hsr' i j i.isLt hji, ?_, ?_⟩
  · intro q s hs1 hs2 k hsk
    rw [hgs',
      (minimum_projBlockBasis_eq_of_span_prefix s hsk hB₁ hB' (hpref' s) (hpref' (s + k))).1]
    exact hhkz₁ q s hs1 hs2 hsk
  · intro q hq s hsw
    rw [hgs',
      (minimum_projBlockBasis_eq_of_span_prefix s hsw hB₁ hB' (hpref' s) (hpref' (s + w))).2]
    exact hdual₁ q hq hsw

/-- Deterministic block-Mordell (slide) reduction selecting a reduced integer basis for any
full-rank input `B` (returning `B` unchanged if `B` is rank-deficient). -/
noncomputable def blockReduceBasis {n : ℕ} (w : ℕ) (B : Vector (Vector ℤ n) n) :
    Vector (Vector ℤ n) n := by
  classical
  exact if h : 2 ≤ w ∧ LinearIndependent ℝ (realRows B) then
    Classical.choose (exists_blockMordell_basis h.1 h.2)
  else B

/-- Specification of `blockReduceBasis`: on any full-rank integer basis `B` with `w ≥ 2`, the
output is linearly independent, spans the exact same lattice, is `IsBlockMordellReduced w`, and
is `(1, 1/2)`-LLL reduced. -/
theorem blockReduceBasis_spec {n w : ℕ} (hw : 2 ≤ w) {B : Vector (Vector ℤ n) n}
    (hB : LinearIndependent ℝ (realRows B)) :
    let B' := blockReduceBasis w B
    LinearIndependent ℝ (realRows B') ∧
    Submodule.span ℤ (Set.range (realRows B')) = Submodule.span ℤ (Set.range (realRows B)) ∧
    IsBlockMordellReduced w (realRows B') ∧
    IsLLLReduced 1 (1 / 2) (realRows B') := by
  classical
  have hspec := Classical.choose_spec (exists_blockMordell_basis hw hB)
  have heq : blockReduceBasis w B = Classical.choose (exists_blockMordell_basis hw hB) := by
    unfold blockReduceBasis; simp only [hw, hB, and_self, ↓reduceDIte]
  rw [heq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, hspec.2.2.isLLLReduced_one hw hspec.1⟩

end Papers.arxiv_2408_16108
