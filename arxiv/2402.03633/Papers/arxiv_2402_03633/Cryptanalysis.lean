module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.KernelVector
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
public import Papers.arxiv_2402_03633.SparseDualDistLower

import CslibFrontier.Computability.Circuit.FullArithmetic
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (Part 3): Polynomial-Size Circuit Attack on Sparse LPN & Dense-Sparse Cryptanalysis

Formalizes Theorem 7.3 (`sparseLpnAttackDistinguisher`,
`complexity_sparseLpnAttackDistinguisher_le`, `sparseLpn_broken_in_compression_regime`) and
Section 7.2 (`denseSparse_submatrix_uniform_of_dualDistance`, `square_mask_zero_equations_prob`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-- Iterated `firstFlags` column peeling: starting from the `{0, 1}`-indicator `inS` of columns
supported in the first `t` rows, `peelRem inS r` removes the first `r` ones, and
`peelSel inS r =
  Cslib.LinearAlgebra.firstFlags (peelRem inS r)` selects the `r`-th column of `T`. -/
def peelRem {m : ℕ} (inS : Fin m → ZMod 2) : ℕ → (Fin m → ZMod 2)
  | 0 => inS
  | r + 1 => peelRem inS r - Cslib.LinearAlgebra.firstFlags (peelRem inS r)

/-- Unit-flag selector extracting the `r`-th nonzero coordinate of `inS` via `peelRem`. -/
def peelSel {m : ℕ} (inS : Fin m → ZMod 2) (r : ℕ) : Fin m → ZMod 2 :=
  Cslib.LinearAlgebra.firstFlags (peelRem inS r)

/-- Helper vector extractor for the Sparse LPN attack (`7-cryptanalysis.tex:71-76`,
`fig:sparse-lpn-attack`): given `M`, extracts the first `t + 1` columns supported in
`{0, ..., t - 1}` via `peelSel`, computes `u := Cslib.LinearAlgebra.kernelVec B`, and lifts `u`
to `x ∈ 𝔽₂^m` paired with the flag `foundAll`. -/
def sparseLpnAttackVec {n m : ℕ} (t : ℕ) (ht : t ≤ n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Bool × (Fin m → ZMod 2) :=
  let inS : Fin m → ZMod 2 := fun j ↦
    if ∀ i : Fin n, t ≤ i.1 → M i j = 0 then 1 else 0
  let foundAll : Bool := decide ((∑ j : Fin m, peelSel inS t j) = 1)
  let B : Matrix (Fin t) (Fin (t + 1)) (ZMod 2) :=
    Matrix.of fun i r ↦ ∑ j : Fin m, M ⟨i.1, i.2.trans_le ht⟩ j * peelSel inS r.1 j
  let u : Fin (t + 1) → ZMod 2 := Cslib.LinearAlgebra.kernelVec B
  let x : Fin m → ZMod 2 := fun j ↦ ∑ r : Fin (t + 1), peelSel inS r.1 j * u r
  (foundAll, x)

/-- Boolean Sparse LPN distinguisher (`fig:sparse-lpn-attack`): decodes `(M, b)` from bits, runs
`sparseLpnAttackVec`, and outputs `true` iff at least `t + 1` columns were found and `⟨b, x⟩ = 0`.
-/
def sparseLpnAttackDistinguisher (n m t : ℕ) (ht : t ≤ n)
    (mbBits : Fin (n * m + m) → Bool) : Bool :=
  let p := (lpnBitsEquiv n m).symm mbBits
  let res := sparseLpnAttackVec t ht p.1
  res.1 && decide (dotProduct p.2 res.2 = 0)

/-- Correctness of `sparseLpnAttackVec`: whenever `t < (sparseLpnAttackCols t M).card`, `foundAll`
is `true`, `x ≠ 0`, `hammingNorm x ≤ t + 1`, and `M *ᵥ x = 0` (`foundAll = false` otherwise). -/
theorem sparseLpnAttackVec_spec {n m t : ℕ} (ht : t ≤ n)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (t < (sparseLpnAttackCols t M).card →
      (sparseLpnAttackVec t ht M).1 = true ∧
      (sparseLpnAttackVec t ht M).2 ≠ 0 ∧
      hammingNorm (sparseLpnAttackVec t ht M).2 ≤ t + 1 ∧
      M *ᵥ (sparseLpnAttackVec t ht M).2 = 0) ∧
    ((sparseLpnAttackCols t M).card ≤ t →
      (sparseLpnAttackVec t ht M).1 = false) := by
  let inS : Fin m → ZMod 2 := fun j ↦ if ∀ i : Fin n, t ≤ i.1 → M i j = 0 then 1 else 0
  -- Track the remaining subset `S_r := Finset.univ.filter (fun j ↦ peelRem inS r j = 1)` by
  -- induction on `r`!
  have hpeel_inv : ∀ r : ℕ,
      (∀ j : Fin m, peelRem inS r j = 0 ∨ peelRem inS r j = 1) ∧
      (Finset.univ.filter fun j ↦ peelRem inS r j ≠ 0) ⊆ sparseLpnAttackCols t M ∧
      (Finset.univ.filter fun j ↦ peelRem inS r j ≠ 0).card =
        (sparseLpnAttackCols t M).card - r := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun j ↦ by dsimp [peelRem, inS]; split_ifs <;> simp, ?_, ?_⟩
      · intro j hj
        have hne : peelRem inS 0 j ≠ 0 := (Finset.mem_filter.mp hj).2
        dsimp [peelRem, inS] at hne
        rw [mem_sparseLpnAttackCols]
        by_contra hnot; simp [hnot] at hne
      · simp only [Nat.sub_zero]
        congr 1; ext j
        simp [peelRem, inS]
    | succ r ih =>
      obtain ⟨h01, hsub, hcard⟩ := ih
      let rem := peelRem inS r
      by_cases hrem0 : rem = 0
      · have hflags0 : Cslib.LinearAlgebra.firstFlags rem = 0 :=
          Cslib.LinearAlgebra.firstFlags_of_eq_zero hrem0
        have hnext0 : peelRem inS (r + 1) = 0 := by
          change rem - Cslib.LinearAlgebra.firstFlags rem = 0
          rw [hflags0, hrem0, sub_self]
        have hrem0' : peelRem inS r = 0 := hrem0
        have hc0 : (Finset.univ.filter fun j ↦ peelRem inS r j ≠ 0).card = 0 := by simp [hrem0']
        refine ⟨fun j ↦ Or.inl (by simp [hnext0]),
          fun j hj ↦ by simp [hnext0] at hj, ?_⟩
        have h1 : (Finset.univ.filter fun j ↦ peelRem inS (r + 1) j ≠ 0).card = 0 := by
          simp [hnext0]
        rw [hc0] at hcard
        rw [h1]
        omega
      · obtain ⟨j_r, hj_ne, _, hflags⟩ := Cslib.LinearAlgebra.exists_firstFlags_eq_single hrem0
        have hj_eq1 : rem j_r = 1 := (h01 j_r).resolve_left hj_ne
        have hstep : ∀ j, peelRem inS (r + 1) j = if j = j_r then 0 else rem j := by
          intro j
          change rem j - Cslib.LinearAlgebra.firstFlags rem j = _
          rw [hflags]
          by_cases hj : j = j_r
          · subst hj; simp [hj_eq1]
          · simp [hj]
        have hfilt_eq :
            (Finset.univ.filter fun j ↦ peelRem inS (r + 1) j ≠ 0) =
              (Finset.univ.filter fun j ↦ rem j ≠ 0).erase j_r := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hstep]
          by_cases hj : j = j_r <;> simp [hj]
        have hj_mem : j_r ∈ Finset.univ.filter (fun j ↦ rem j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩
        refine ⟨fun j ↦ by rw [hstep]; split_ifs with hj; exacts [Or.inl rfl, h01 j],
          by rw [hfilt_eq]; exact (Finset.erase_subset _ _).trans hsub, ?_⟩
        rw [hfilt_eq, Finset.card_erase_of_mem hj_mem, hcard]
        omega
  constructor
  · intro hgt
    -- For every `r : Fin (t + 1)`, `peelRem inS r.1 ≠ 0`, so `peelSel inS r.1 = Pi.single (idx r)
    -- 1`!
    have hrem_ne : ∀ r : Fin (t + 1), peelRem inS r.1 ≠ 0 := by
      intro r h0
      have hc := (hpeel_inv r.1).2.2
      have hc0 : (Finset.univ.filter fun j ↦ peelRem inS r.1 j ≠ 0).card = 0 := by simp [h0]
      have := r.2
      omega
    choose idx hidx_ne _ hidx_sel using fun r : Fin (t + 1) ↦
      Cslib.LinearAlgebra.exists_firstFlags_eq_single (hrem_ne r)
    -- `idx : Fin (t + 1) → Fin m` lands in `sparseLpnAttackCols t M` and is injective!
    have hidx_inT : ∀ r : Fin (t + 1), idx r ∈ sparseLpnAttackCols t M := fun r ↦
      (hpeel_inv r.1).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_ne r⟩)
    have hmono_zero : ∀ {a b : ℕ} (hab : a ≤ b) (j : Fin m),
        peelRem inS a j = 0 → peelRem inS b j = 0 := by
      intro a b hab j h0
      have hnot_b : j ∉ Finset.univ.filter (fun j' ↦ peelRem inS b j' ≠ 0) := by
        -- Prove one-step subset `(filter (r + 1)) ⊆ (filter r)` by induction on `b - a`!
        have hstep_sub : ∀ k,
            (Finset.univ.filter fun j' ↦ peelRem inS (k + 1) j' ≠ 0) ⊆
              Finset.univ.filter fun j' ↦ peelRem inS k j' ≠ 0 := by
          intro k j' hj'
          have hne := (Finset.mem_filter.mp hj').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j', fun hz ↦ hne ?_⟩
          change peelRem inS k j' - Cslib.LinearAlgebra.firstFlags (peelRem inS k) j' = 0
          simp [Cslib.LinearAlgebra.firstFlags, hz]
        have hle_sub : ∀ d,
            (Finset.univ.filter fun j' ↦ peelRem inS (a + d) j' ≠ 0) ⊆
              Finset.univ.filter fun j' ↦ peelRem inS a j' ≠ 0 := by
          intro d
          induction d with
          | zero => exact Finset.Subset.rfl
          | succ d ihd => exact (hstep_sub (a + d)).trans ihd
        intro hmem
        have hmem_a := hle_sub (b - a) (by rwa [Nat.add_sub_of_le hab])
        exact (Finset.mem_filter.mp hmem_a).2 h0
      by_contra hne
      exact hnot_b (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    have hidx_inj : Function.Injective idx := by
      intro r₁ r₂ heq
      by_contra hne
      wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂
      · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.not_lt.mp hlt)
          (fun hv ↦ hne (Fin.ext hv.symm)))
      have hz1 : peelRem inS (r₁.1 + 1) (idx r₁) = 0 := by
        change peelRem inS r₁.1 (idx r₁) -
          Cslib.LinearAlgebra.firstFlags (peelRem inS r₁.1) (idx r₁) = 0
        have h1 : peelRem inS r₁.1 (idx r₁) = 1 :=
          ((hpeel_inv r₁.1).1 (idx r₁)).resolve_left (hidx_ne r₁)
        rw [h1, hidx_sel r₁, Pi.single_eq_same, sub_self]
      have hz2 : peelRem inS r₂.1 (idx r₁) = 0 := hmono_zero (by omega) _ hz1
      rw [heq] at hz2
      exact hidx_ne r₂ hz2
    -- Unfold `sparseLpnAttackVec`:
    dsimp only [sparseLpnAttackVec]
    have hsel_eq : ∀ r : Fin (t + 1), peelSel inS r.1 = Pi.single (idx r) 1 := hidx_sel
    -- (a) `foundAll = true`:
    have hfound : decide ((∑ j : Fin m, peelSel inS t j) = 1) = true := by
      have ht_fin : peelSel inS (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).1 =
          Pi.single (idx ⟨t, Nat.lt_succ_self t⟩) 1 := hsel_eq ⟨t, Nat.lt_succ_self t⟩
      dsimp only at ht_fin
      rw [ht_fin]
      simp
    -- (b) `B i r = M ⟨i.1, _⟩ (idx r)` and `u := kernelVec B ≠ 0`, `B *ᵥ u = 0`!
    set B : Matrix (Fin t) (Fin (t + 1)) (ZMod 2) :=
      Matrix.of fun i r ↦ ∑ j : Fin m, M ⟨i.1, i.2.trans_le ht⟩ j * peelSel inS r.1 j
    have hB_entry : ∀ (i : Fin t) (r : Fin (t + 1)), B i r = M ⟨i.1, i.2.trans_le ht⟩ (idx r) := by
      intro i r
      dsimp only [B, Matrix.of_apply]
      rw [hsel_eq r]
      simp [Pi.single_apply]
    have hB_ker_nontriv : ∃ v : Fin (t + 1) → ZMod 2, v ≠ 0 ∧ B *ᵥ v = 0 := by
      have hne_bot := checkedBy_ne_bot_of_lt (Nat.lt_succ_self t) B
      obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨v, hv0, (Matrix.mem_checkedBy_iff (H := B) (x := v)).mp hv_mem⟩
    set u := Cslib.LinearAlgebra.kernelVec B
    have hu_ne : u ≠ 0 := Cslib.LinearAlgebra.kernelVec_ne_zero B hB_ker_nontriv
    have hBu : B *ᵥ u = 0 := Cslib.LinearAlgebra.mulVec_kernelVec B
    set x : Fin m → ZMod 2 := fun j ↦ ∑ r : Fin (t + 1), peelSel inS r.1 j * u r
    -- Since `idx` is injective, `x (idx r) = u r`, so `x ≠ 0` and `supp x ⊆ image idx` (`wt x ≤ t +
    -- 1`)!
    have hx_at_idx : ∀ r : Fin (t + 1), x (idx r) = u r := by
      intro r
      dsimp only [x]
      rw [Finset.sum_eq_single r]
      · rw [hsel_eq r, Pi.single_eq_same, one_mul]
      · intro r' _ hr'
        rw [hsel_eq r', Pi.single_eq_of_ne (fun h ↦ hr' (hidx_inj h.symm)), zero_mul]
      · simp
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hu_ne
      ext r
      simp [← hx_at_idx r, hx0]
    have hx_wt : hammingNorm x ≤ t + 1 := by
      have hsub : (Finset.univ.filter fun j ↦ x j ≠ 0) ⊆ Finset.univ.image idx := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        dsimp only [x] at hne
        obtain ⟨r, -, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [hsel_eq r] at hr_ne
        have hj_eq : j = idx r := by
          by_contra hne_j; simp [Pi.single_eq_of_ne hne_j] at hr_ne
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hj_eq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hMx : M *ᵥ x = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, x]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcol_r : ∀ r : Fin (t + 1),
          (∑ j : Fin m, M i j * (peelSel inS r.1 j * u r)) = M i (idx r) * u r := by
        intro r
        rw [hsel_eq r, Finset.sum_eq_single (idx r)]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      simp_rw [hcol_r]
      by_cases hilt : i.1 < t
      · have hi_eq : i = ⟨(⟨i.1, hilt⟩ : Fin t).1, hilt.trans_le ht⟩ := Fin.ext rfl
        rw [hi_eq]
        simpa [Matrix.mulVec, dotProduct, hB_entry] using congrFun hBu ⟨i.1, hilt⟩
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hzero_i := (mem_sparseLpnAttackCols.mp (hidx_inT r)) i (by omega)
        simp [hzero_i]
    exact ⟨hfound, hx_ne, hx_wt, hMx⟩
  · intro hle
    dsimp only [sparseLpnAttackVec]
    have hc0 : (Finset.univ.filter fun j ↦ peelRem inS t j ≠ 0).card = 0 := by
      rw [(hpeel_inv t).2.2]; omega
    have hrem0 : peelRem inS t = 0 := by
      ext j
      by_contra hne
      have : j ∈ Finset.univ.filter (fun j' ↦ peelRem inS t j' ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [Finset.card_eq_zero.mp hc0] at this
      exact Finset.notMem_empty j this
    have hsel0 : peelSel inS t = 0 := Cslib.LinearAlgebra.firstFlags_of_eq_zero hrem0
    change decide ((∑ j : Fin m, peelSel inS t j) = 1) = false
    simp [hsel0]

/-- Polynomial De Morgan Boolean circuit complexity of `sparseLpnAttackDistinguisher n m t ht`. -/
theorem complexity_sparseLpnAttackDistinguisher_le (n m t : ℕ) (ht : t ≤ n) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (sparseLpnAttackDistinguisher n m t ht)) ≤
    25 * (m * (n + 1) + (t + 1) * (3 * m + 1) + (2 * m + 1) +
      t * (t + 1) * (2 * m + 1) + Cslib.Circuits.kernelVecCost t (t + 1) +
      m * (2 * (t + 1) + 1) + (2 * m + 1) + 2) := by
  set N := n * m + m
  let mEntry (i : Fin n) (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 :=
    w (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))
  let bEntry (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 :=
    w (finSumFinEquiv (Sum.inr j))
  -- Step 1: `inSFn j w := if ∀ i : Fin n, t ≤ i.1 → mEntry i j w = 0 then 1 else 0` (`m * (n + 1)`
  -- gates)
  let inSFn (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 :=
    if ∀ i : Fin n, t ≤ i.1 → mEntry i j w = 0 then 1 else 0
  have hinS_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs N) (Set.range inSFn) (m * (n + 1)) := by
    refine (Cslib.Circuits.Synthesis.family inSFn (fun _ ↦ n + 1) ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    intro j
    let g_col' (k : ℕ) (w : Fin N → ZMod 2) : ZMod 2 :=
      if hk : k < n then mEntry ⟨k, hk⟩ j w else 0
    let op_z' (k : ℕ) (acc vi : ZMod 2) : ZMod 2 :=
      if k < t then acc else if vi = 0 then acc else 0
    have hch := Cslib.Circuits.Synthesis.full_chain (s := Cslib.Circuits.inputs N)
      (1 : ZMod 2) op_z' g_col' n
      (fun k hk ↦ by simp only [g_col', hk, ↓reduceDIte]; exact ⟨_, rfl⟩)
    have hspec : ∀ (k : ℕ) (hk : k ≤ n) (w : Fin N → ZMod 2),
        Cslib.Circuits.Synthesis.chainValue (1 : ZMod 2) op_z' g_col' k w =
          if ∀ i : Fin n, t ≤ i.1 → i.1 < k → mEntry i j w = 0 then 1 else 0 := by
      intro k hk w
      induction k with
      | zero => simp [Cslib.Circuits.Synthesis.chainValue]
      | succ k ih =>
        have hk' : k < n := hk
        change op_z' k _ (g_col' k w) = _
        rw [ih (Nat.le_of_succ_le hk)]
        simp only [op_z', g_col', hk', ↓reduceDIte]
        by_cases hkt : k < t
        · rw [ite_eq_left hkt]
          congr 1
          exact propext ⟨fun h i hti hik ↦ (Nat.lt_succ_iff_lt_or_eq.mp hik).elim (h i hti)
            (fun heq ↦ absurd (heq ▸ hti) (Nat.not_le_of_lt hkt)),
            fun h i hti hik ↦ h i hti (Nat.lt_succ_of_lt hik)⟩
        · rw [ite_eq_right hkt]
          have htk : t ≤ k := Nat.le_of_not_lt hkt
          by_cases hm0 : mEntry ⟨k, hk'⟩ j w = 0
          · rw [ite_eq_left hm0]
            congr 1
            exact propext ⟨fun h i hti hik ↦ (Nat.lt_succ_iff_lt_or_eq.mp hik).elim (h i hti)
              (fun heq ↦ (Fin.ext heq : i = ⟨k, hk'⟩) ▸ hm0),
              fun h i hti hik ↦ h i hti (Nat.lt_succ_of_lt hik)⟩
          · rw [ite_eq_right hm0, ite_eq_right fun h ↦ hm0 (h ⟨k, hk'⟩ htk (Nat.lt_succ_self k))]
    refine hch.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨Fin.last n, ?_⟩) le_rfl
    funext w
    change Cslib.Circuits.Synthesis.chainValue 1 op_z' g_col' (Fin.last n : ℕ) w = inSFn j w
    rw [Fin.val_last, hspec n le_rfl w]
    dsimp [inSFn]
    congr 1
    exact propext ⟨fun h i hti ↦ h i hti i.2, fun h i hti _ ↦ h i hti⟩
  set S1 := Cslib.Circuits.inputs N ∪ Set.range inSFn
  -- Step 2: By induction on `K ≤ t + 1`, synthesize `peelSel` for `r < K` and `peelRem` at `K`
  -- in `K * (3 * m + 1)` gates!
  let remFn (r : ℕ) (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 := peelRem (fun j' ↦ inSFn j' w) r j
  let selFn (r : ℕ) (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 := peelSel (fun j' ↦ inSFn j' w) r j
  have hpeel_syn : ∀ K : ℕ,
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S1
        ((⋃ r < K, Set.range (selFn r)) ∪ Set.range (remFn K))
        (K * (3 * m + 1)) := by
    intro K
    induction K with
    | zero =>
      refine (Cslib.Circuits.Synthesis.of_subset (s := S1) ?_).mono
        Set.Subset.rfl Set.Subset.rfl (by simp)
      rintro f (hf | hf)
      · simp at hf
      · exact Set.mem_union_right _ hf
    | succ K ih =>
      set SK := S1 ∪ ((⋃ r < K, Set.range (selFn r)) ∪ Set.range (remFn K))
      have hrem_avail : ∀ j : Fin m, remFn K j ∈ SK := fun j ↦
        Set.mem_union_right _ (Set.mem_union_right _ ⟨j, rfl⟩)
      have hflags := Cslib.Circuits.Synthesis.full_firstFlags (s := SK) (remFn K) hrem_avail
      have hflags_eq : (Set.range fun j w ↦
          Cslib.LinearAlgebra.firstFlags (fun j' ↦ remFn K j' w) j) = Set.range (selFn K) := rfl
      rw [hflags_eq] at hflags
      have hnext := Cslib.Circuits.Synthesis.family (s := SK ∪ Set.range (selFn K))
        (remFn (K + 1)) (fun _ ↦ 1) (fun j ↦ by
          change Cslib.Circuits.Synthesis _ _ {fun w ↦ remFn K j w - selFn K j w} 1
          exact Cslib.Circuits.Synthesis.full_binary_mem (· - ·)
            (Set.mem_union_left _ (hrem_avail j))
            (Set.mem_union_right _ ⟨j, rfl⟩))
      refine (ih.comp (hflags.comp hnext)).mono Set.Subset.rfl ?_
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one];
            nlinarith)
      rintro f (hf_sel | hf_rem)
      · simp only [Set.mem_iUnion] at hf_sel
        obtain ⟨r, hr, hfr⟩ := hf_sel
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact Set.mem_union_left _
            (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨r, hlt, hfr⟩))
        · exact Set.mem_union_right _ (Set.mem_union_left _ hfr)
      · exact Set.mem_union_right _ (Set.mem_union_right _ hf_rem)
  have hp_all := hpeel_syn (t + 1)
  set S2 := S1 ∪ ((⋃ r < t + 1, Set.range (selFn r)) ∪ Set.range (remFn (t + 1)))
  have hsel_avail : ∀ (r : Fin (t + 1)) (j : Fin m), selFn r.1 j ∈ S2 := fun r j ↦
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨r.1, r.2, ⟨j, rfl⟩⟩))
  -- Step 3: `foundFn w := ∑ j : Fin m, selFn t j w` (`2 * m + 1` gates)
  let foundFn (w : Fin N → ZMod 2) : ZMod 2 := ∑ j : Fin m, selFn t j w
  have hfound_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S2 {foundFn} (2 * m + 1) := by
    have hs := Cslib.Circuits.Synthesis.full_sum (s := S2) Finset.univ (selFn t)
      (fun j _ ↦ hsel_avail ⟨t, Nat.lt_succ_self t⟩ j)
    refine hs.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  set S3 := S2 ∪ {foundFn}
  -- Step 4: `bMatEntry (i, r) w := ∑ j : Fin m, mEntry ⟨i.1, _⟩ j w * selFn r.1 j w` (`t * (t + 1)
  -- * (2 * m + 1)` gates)
  let bMatEntry (ir : Fin t × Fin (t + 1)) (w : Fin N → ZMod 2) : ZMod 2 :=
    ∑ j : Fin m, mEntry ⟨ir.1.1, ir.1.2.trans_le ht⟩ j w * selFn ir.2.1 j w
  have hbMat_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S3 (Set.range bMatEntry) (t * (t + 1) * (2 * m + 1)) := by
    refine (Cslib.Circuits.Synthesis.family bMatEntry (fun _ ↦ 2 * m + 1) ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_assoc])
    intro ir
    simpa [bMatEntry] using Cslib.Circuits.Synthesis.full_dot (s := S3) Finset.univ
      (fun j w ↦ mEntry ⟨ir.1.1, ir.1.2.trans_le ht⟩ j w) (selFn ir.2.1)
      (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨_, rfl⟩)))
      (fun j _ ↦ Set.mem_union_left _ (hsel_avail ir.2 j))
  set S4 := S3 ∪ Set.range bMatEntry
  -- Step 5: `uFn r w := kernelVec (fun i r' ↦ bMatEntry (i, r') w) r` (`kernelVecCost t (t + 1)`
  -- gates)
  let uFn (r : Fin (t + 1)) (w : Fin N → ZMod 2) : ZMod 2 :=
    Cslib.LinearAlgebra.kernelVec (fun i r' ↦ bMatEntry (i, r') w) r
  have hu_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S4 (Set.range uFn) (Cslib.Circuits.kernelVecCost t (t + 1)) :=
    Cslib.Circuits.Synthesis.full_kernelVec (s := S4)
      (fun i r' w ↦ bMatEntry (i, r') w)
      (fun i r' ↦ Set.mem_union_right _ ⟨(i, r'), rfl⟩)
  set S5 := S4 ∪ Set.range uFn
  -- Step 6: `xFn j w := ∑ r : Fin (t + 1), selFn r.1 j w * uFn r w` (`m * (2 * (t + 1) + 1)` gates)
  let xFn (j : Fin m) (w : Fin N → ZMod 2) : ZMod 2 :=
    ∑ r : Fin (t + 1), selFn r.1 j w * uFn r w
  have hx_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S5 (Set.range xFn) (m * (2 * (t + 1) + 1)) := by
    refine (Cslib.Circuits.Synthesis.family xFn (fun _ ↦ 2 * (t + 1) + 1) ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    intro j
    simpa [xFn] using Cslib.Circuits.Synthesis.full_dot (s := S5) Finset.univ
      (fun r : Fin (t + 1) ↦ selFn r.1 j) uFn
      (fun r _ ↦ Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_left _ (hsel_avail r j))))
      (fun r _ ↦ Set.mem_union_right _ ⟨r, rfl⟩)
  set S6 := S5 ∪ Set.range xFn
  -- Step 7: `dotFn w := ∑ j : Fin m, bEntry j w * xFn j w` (`2 * m + 1` gates) + final binary gate
  -- (`2` gates)
  let dotFn (w : Fin N → ZMod 2) : ZMod 2 := ∑ j : Fin m, bEntry j w * xFn j w
  have hdot_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S6 {dotFn} (2 * m + 1) := by
    simpa [dotFn] using Cslib.Circuits.Synthesis.full_dot (s := S6) Finset.univ
      bEntry xFn
      (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨_, rfl⟩))))))
      (fun j _ ↦ Set.mem_union_right _ ⟨j, rfl⟩)
  set S7 := S6 ∪ {dotFn}
  let outFn : Fin 1 → (Fin N → ZMod 2) → ZMod 2 := fun _ w ↦
    if foundFn w = 1 ∧ dotFn w = 0 then 1 else 0
  have hout_syn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        S7 (Set.range outFn) 2 := by
    have hbin := Cslib.Circuits.Synthesis.full_binary_mem (s := S7)
      (fun a d : ZMod 2 ↦ if a = 1 ∧ d = 0 then (1 : ZMod 2) else 0)
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_right _ rfl)))))
      (Set.mem_union_right _ rfl)
    refine hbin.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨o, rfl⟩; rfl
  have htot := hinS_syn.comp (hp_all.comp (hfound_syn.comp (hbMat_syn.comp
    (hu_syn.comp (hx_syn.comp (hdot_syn.comp hout_syn))))))
  have hfin := htot.mono Set.Subset.rfl
    (fun _ hf ↦ Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _
      (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _
        (Set.mem_union_right _ hf)))))))
    le_rfl
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hfin
  refine (le_of_eq ?_).trans (hbridge.trans_eq (by ring))
  congr 1; funext mbBits o; fin_cases o
  dsimp +zetaDelta only [Cslib.Circuits.single, sparseLpnAttackDistinguisher, sparseLpnAttackVec]
  -- Match bit-decoded matrix `M` and vector `b`!
  set M := ((lpnBitsEquiv n m).symm mbBits).1
  set b := ((lpnBitsEquiv n m).symm mbBits).2
  have hM_eq : ∀ (i : Fin n) (j : Fin m),
      Cslib.BitString.bitEquiv.symm
        (mbBits (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))) = M i j :=
    fun i j ↦ by simp [M]
  have hb_eq : ∀ j : Fin m,
      Cslib.BitString.bitEquiv.symm (mbBits (finSumFinEquiv (Sum.inr j))) = b j :=
    fun j ↦ by simp [b]
  simp only [Function.comp_apply, hM_eq, hb_eq]
  let inS : Fin m → ZMod 2 := fun j ↦ if ∀ i : Fin n, t ≤ i.1 → M i j = 0 then 1 else 0
  let xVec : Fin m → ZMod 2 := fun j ↦
    ∑ r : Fin (t + 1), peelSel inS r.1 j *
      Cslib.LinearAlgebra.kernelVec
        (Matrix.of fun (i : Fin t) (r' : Fin (t + 1)) ↦
          ∑ j' : Fin m, M ⟨i.1, i.2.trans_le ht⟩ j' * peelSel inS r'.1 j') r
  let p1 : Prop := (∑ j : Fin m, peelSel inS t j) = 1
  let p2 : Prop := dotProduct b xVec = 0
  change (decide p1 && decide p2) = Cslib.BitString.bitEquiv (if p1 ∧ p2 then 1 else 0)
  have hbit2 : ∀ (b1 b2 : Bool),
      (b1 && b2) =
        Cslib.BitString.bitEquiv (if b1 = true ∧ b2 = true then (1 : ZMod 2) else 0) := by decide
  rw [if_congr (Iff.symm (and_congr decide_eq_true_iff decide_eq_true_iff)) rfl rfl]
  exact hbit2 _ _

/-- **Theorem 7.3 (`thm:sparse-lpn-attack`, `7-cryptanalysis.tex:66-77`)**: Sparse LPN with
distinct random $k$-sparse columns is broken in polynomial time (`¬ IsLPNPolyHard`) in the
compression regime $m(n) \ge c_0 \, m_{\mathrm{compress}}(n, k, D, \delta)$ ($D > 1$,
$\delta \in (\delta_{\mathrm{compress}}(k, D), 1)$, $m(n)$ polynomially bounded with
$m(n) \le \binom{n}{k}$ for $n \ge k$) whenever the noise rate satisfies $\varepsilon(n) \le
C_\varepsilon / \lfloor n^\delta \rfloor$ (`ε = O(1 / t)`). -/
theorem sparseLpn_broken_in_compression_regime
    {k : ℕ} (hk : 3 ≤ k) {D δ c_0 C_ε : ℝ}
    (hD : 1 < D) (hδ_lo : deltaCompress k D < δ) (hδ_hi : δ < 1)
    (hc0 : 0 < c_0) (hCε : 0 < C_ε)
    (m : ℕ → ℕ) (hm_poly : Cslib.PolynomiallyBounded m)
    (hm_lo : ∀ᶠ n in Filter.atTop, c_0 * mCompress n k D δ ≤ (m n : ℝ))
    (hm_hi : ∀ n, k ≤ n → m n ≤ n.choose k)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hε_O : ∀ᶠ n in Filter.atTop, ε n * (⌊(n : ℝ) ^ δ⌋₊ : ℝ) ≤ C_ε) :
    ¬ IsLPNPolyHard id m
        (fun n ↦
          if hkn : k ≤ n then distinctKSparseMatrixPMF n (m n) k (hm_hi n hkn)
          else PMF.uniformOfFintype _)
        ε hε0 hε1 := by
  intro hLPN
  -- Construct the polynomial-size De Morgan distinguisher family `D_atk`!
  have ht_le_n : ∀ n : ℕ, 1 ≤ n → ⌊(n : ℝ) ^ δ⌋₊ ≤ n := by
    intro n hn1
    have hle : (n : ℝ) ^ δ ≤ (n : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hn1) hδ_hi.le
    have hle' := (Nat.floor_le (by positivity)).trans hle
    exact_mod_cast hle'
  let D_atk : (n : ℕ) → (Fin (n * m n + m n) → Bool) → Bool := fun n ↦
    if hn1 : 1 ≤ n then
      sparseLpnAttackDistinguisher n (m n) ⌊(n : ℝ) ^ δ⌋₊ (ht_le_n n hn1)
    else fun _ ↦ false
  have hD_adm :
      Cslib.PolynomiallyBounded (fun n ↦
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (D_atk n))) := by
    -- Bound `t(n) ≤ n`, so the gate budget is polynomial in `n` and `m n`!
    have hbound :
        Cslib.PolynomiallyBounded (fun n ↦
          25 * (m n * (n + 1) + (n + 1) * (3 * m n + 1) + (2 * m n + 1) +
            n * (n + 1) * (2 * m n + 1) + Cslib.Circuits.kernelVecCost n (n + 1) +
            m n * (2 * (n + 1) + 1) + (2 * m n + 1) + 2) + 1) := by
      dsimp only [Cslib.Circuits.kernelVecCost]
      fun_prop
    refine hbound.mono_of_le fun n ↦ ?_
    dsimp only [D_atk]
    split_ifs with hn1
    · have hc := complexity_sparseLpnAttackDistinguisher_le n (m n) ⌊(n : ℝ) ^ δ⌋₊ (ht_le_n n hn1)
      have ht_n := ht_le_n n hn1
      have hkvc : Cslib.Circuits.kernelVecCost ⌊(n : ℝ) ^ δ⌋₊ (⌊(n : ℝ) ^ δ⌋₊ + 1) ≤
          Cslib.Circuits.kernelVecCost n (n + 1) := by
        dsimp [Cslib.Circuits.kernelVecCost]
        gcongr
      refine hc.trans ?_
      have hmono :
          m n * (n + 1) + (⌊(n : ℝ) ^ δ⌋₊ + 1) * (3 * m n + 1) + (2 * m n + 1) +
            ⌊(n : ℝ) ^ δ⌋₊ * (⌊(n : ℝ) ^ δ⌋₊ + 1) * (2 * m n + 1) +
            Cslib.Circuits.kernelVecCost ⌊(n : ℝ) ^ δ⌋₊ (⌊(n : ℝ) ^ δ⌋₊ + 1) +
            m n * (2 * (⌊(n : ℝ) ^ δ⌋₊ + 1) + 1) + (2 * m n + 1) + 2 ≤
          m n * (n + 1) + (n + 1) * (3 * m n + 1) + (2 * m n + 1) +
            n * (n + 1) * (2 * m n + 1) + Cslib.Circuits.kernelVecCost n (n + 1) +
            m n * (2 * (n + 1) + 1) + (2 * m n + 1) + 2 := by
        gcongr
      exact (Nat.mul_le_mul_left 25 hmono).trans (Nat.le_succ _)
    · have hconst := (Cslib.Circuits.Synthesis.of_forall_eq_const
        (s := Cslib.Circuits.inputs (n * m n + m n)) false (fun _ ↦ rfl)).complexity_le
      exact hconst.trans (Nat.le_add_left 1 _)
  have hneg := hLPN D_atk hD_adm
  -- Show `D_atk` achieves constant positive advantage `c_adv > 0` eventually!
  let E_pow : ℕ := ⌈4 * C_ε⌉₊ + 1
  let c_adv : ℝ≥0 := ⟨(1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ E_pow), by positivity⟩
  have hc_adv_ne : c_adv ≠ 0 := by
    intro hz
    have hval : (c_adv : ℝ) = 0 := congrArg NNReal.toReal hz
    change (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) = 0 at hval
    exact (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ E_pow)).ne' hval
  apply Cslib.Crypto.not_negligible_const hc_adv_ne
  refine Cslib.Crypto.negligible_of_eventually_le hneg ?_
  -- Use `sparseLpnAttack_high_prob` (`Pr[|T| > t] → 1`, so eventually `≥ 1 / 2`)!
  have hprob_tendsto := sparseLpnAttack_high_prob hk hD hδ_lo hδ_hi hc0 m hm_lo hm_hi
  have hev_half := hprob_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨hδ_half, -⟩ := deltaCompress_mem_Ioo hk hD
  have htend_nd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev_half, hε_O, Filter.eventually_ge_atTop (k + 1),
    htend_nd.eventually_ge_atTop (4 * C_ε + 2)] with n hprob_gt hε_bound hn_k hnd_big
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  rw [dite_eq_left hkn] at hprob_gt
  -- Evaluate `Pr[D_atk n (M, s ᵥ* M + e) = true] - Pr[D_atk n (M, u) = true]`!
  rw [← NNReal.coe_le_coe, Cslib.Crypto.Game.coe_advantage,
    Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.coe_succProbability]
  dsimp only [D_atk, id]
  rw [dite_eq_left hn1, dite_eq_left hkn]
  set t := ⌊(n : ℝ) ^ δ⌋₊
  have ht_n : t ≤ n := ht_le_n n hn1
  set P_M := distinctKSparseMatrixPMF n (m n) k (hm_hi n hkn)
  set D_n := sparseLpnAttackDistinguisher n (m n) t ht_n
  -- Conditioned on `M`:
  -- - If `|T| ≤ t`: `D_n (M, b) = false` for ALL `b`, so `real_prob M = 0` and `unif_prob M = 0`!
  -- - If `t < |T|`: `foundAll = true`, `x ≠ 0`, `wt(x) ≤ t + 1`, `M *ᵥ x = 0`:
  --   `unif_prob M = 1 / 2` and `real_prob M = 1 / 2 + (1 / 2) * (1 - 2 * ε n) ^ wt(x)`!
  have ht_ge_4C : 4 * C_ε ≤ (t : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ δ)
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have h2ε_le_half : 2 * ε n ≤ 1 / 2 := by
    have : ε n * (t : ℝ) ≤ C_ε := hε_bound
    have h4 : 4 * (ε n * (t : ℝ)) ≤ (t : ℝ) := by linarith
    nlinarith
  -- Lower bound `(1 - 2 * ε n) ^ (t + 1) ≥ (1 / 2) ^ E_pow`:
  -- Using `(1 - 2 * ε n) ≥ (1 / 2) ^ (4 * ε n)` (`2 ^ (-4 * ε) ≤ 1 - 2 * ε` for `0 ≤ ε ≤ 1 / 4`!
  -- Wait:
  -- check convexity at `ε = 1 / 4`: `2 ^ (-1) = 1 / 2 = 1 - 2 * (1 / 4)`! For `0 ≤ a ≤ 1`,
  -- `2 ^ (-a) = exp (-a * log 2) ≤ (1 - a) * 1 + a * (1 / 2) = 1 - a / 2` by convexity of `exp`!)
  have h1m2ε_ge : ((1 / 2 : ℝ) ^ E_pow) ≤ (1 - 2 * ε n) ^ (t + 1) := by
    -- By convexity of `exp` on `[-log 2, 0]`: for `a = 4 * ε n ∈ [0, 1]`, `(1 / 2) ^ a ≤ 1 - a / 2
    -- = 1 - 2 * ε n`!
    let a : ℝ := 4 * ε n
    have ha0 : 0 ≤ a := by dsimp [a]; linarith [hε0 n]
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hstep : (2 : ℝ) ^ (-a) ≤ 1 - 2 * ε n := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
        (by linarith : 0 ≤ 1 - a) ha0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
      have hlhs : Real.exp (a * -Real.log 2) = (2 : ℝ) ^ (-a) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrhs : 1 - a + a * (2 : ℝ)⁻¹ = 1 - 2 * ε n := by dsimp [a]; ring
      rwa [hlhs, hrhs] at hconv
    have hpow := pow_le_pow_left₀ (by positivity) hstep (t + 1)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-a)) (t + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have hexp_ge : -(E_pow : ℝ) ≤ -a * ((t + 1 : ℕ) : ℝ) := by
      have h1 : a * ((t + 1 : ℕ) : ℝ) = 4 * (ε n * (t : ℝ)) + 4 * ε n := by
        dsimp [a]; push_cast; ring
      have h2 : 4 * (ε n * (t : ℝ)) + 4 * ε n ≤ 4 * C_ε + 1 := by linarith
      have h3 : 4 * C_ε + 1 ≤ (E_pow : ℝ) := by
        dsimp [E_pow]; push_cast; linarith [Nat.le_ceil (4 * C_ε)]
      linarith
    have hrpow_E : ((1 / 2 : ℝ) ^ E_pow) = (2 : ℝ) ^ (-(E_pow : ℝ)) := by
      rw [one_div, inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrpow_E]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge).trans hpow
  -- Compute conditional acceptance difference on each `M`:
  have hcond_diff : ∀ M : Matrix (Fin n) (Fin (m n)) (ZMod 2),
      ((((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
        (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
          D_n (lpnBitsEquiv n (m n) (M, s ᵥ* M + e))) true).toReal) -
      ((((PMF.uniformOfFintype (Fin (m n) → ZMod 2)).map fun u ↦
        D_n (lpnBitsEquiv n (m n) (M, u))) true).toReal) ≥
      if t < (sparseLpnAttackCols t M).card then
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow)
      else 0 := by
    intro M
    obtain ⟨hgood_M, hbad_M⟩ := sparseLpnAttackVec_spec ht_n M
    by_cases hgt : t < (sparseLpnAttackCols t M).card
    · rw [ite_eq_left hgt]
      obtain ⟨hfound, hx_ne, hx_wt, hMx⟩ := hgood_M hgt
      set x := (sparseLpnAttackVec t ht_n M).2
      -- Real world: `D_n (lpnBitsEquiv (M, s ᵥ* M + e)) = decide (dotProduct e x = 0)`!
      have hreal_eq :
          ((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
            (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
              D_n (lpnBitsEquiv n (m n) (M, s ᵥ* M + e))) =
          (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
            decide (dotProduct x e = 0) := by
        have hconst : ∀ s : Fin n → ZMod 2,
            ((vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
              D_n (lpnBitsEquiv n (m n) (M, s ᵥ* M + e))) =
            (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
              decide (dotProduct x e = 0) := by
          intro s
          congr 1; funext e
          dsimp only [D_n, sparseLpnAttackDistinguisher]
          simp only [Equiv.symm_apply_apply, hfound, Bool.true_and]
          have hdot : dotProduct (s ᵥ* M + e) x = dotProduct x e := by
            rw [add_dotProduct, vecMul_dotProduct_eq, hMx, dotProduct_zero, zero_add,
              dotProduct_comm]
          rw [hdot]
        simp_rw [hconst, PMF.bind_const]
      have hreal_val :
          (((vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
            decide (dotProduct x e = 0)) true).toReal =
          1 / 2 + (1 / 2 : ℝ) * (1 - 2 * ε n) ^ hammingNorm x := by
        rw [vecBernoulli_dotProduct_zero_prob x (hε0 n) (hε1 n)]
        have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
        rw [bernoulliBiasFactor_eq, hc]
        ring
      -- Uniform world: `u ~ Unif = Ber(1 / 2)^m`, so `Pr[dotProduct x u = 0] = 1 / 2`!
      have hunif_val :
          (((PMF.uniformOfFintype (Fin (m n) → ZMod 2)).map fun u ↦
            D_n (lpnBitsEquiv n (m n) (M, u))) true).toReal = 1 / 2 := by
        have hrew :
            ((PMF.uniformOfFintype (Fin (m n) → ZMod 2)).map fun u ↦
              D_n (lpnBitsEquiv n (m n) (M, u))) =
            (vecBernoulliPMF (ZMod 2) (Fin (m n)) (1 / 2) (by norm_num) (by norm_num)).map
              fun u ↦ decide (dotProduct x u = 0) := by
          have hunif_ber :
              PMF.uniformOfFintype (Fin (m n) → ZMod 2) =
                vecBernoulliPMF (ZMod 2) (Fin (m n)) (1 / 2) (by norm_num) (by norm_num) := by
            ext u
            rw [PMF.uniformOfFintype_apply, vecBernoulliPMF_apply]
            have heach : ∀ a : ZMod 2,
                fieldBernoulliPMF (ZMod 2) (1 / 2) (by norm_num) (by norm_num) a =
                  (2 : ℝ≥0∞)⁻¹ := by
              intro a
              rw [fieldBernoulliPMF_apply]
              rcases zmod2_eq_zero_or_one a with rfl | rfl
              · rw [fieldBernoulliWeight_zero, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
                  ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
              · have h1 : (1 : ZMod 2) ≠ 0 := by decide
                rw [fieldBernoulliWeight_of_ne_zero _ _ h1]
                have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
                rw [hc, show (1 / 2 : ℝ) / (2 - 1) = 2⁻¹ by norm_num,
                  ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
            simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
              ENNReal.inv_pow]
          rw [hunif_ber]
          congr 1; funext u
          dsimp only [D_n, sparseLpnAttackDistinguisher]
          simp only [Equiv.symm_apply_apply]
          change ((sparseLpnAttackVec t ht_n M).1 && decide (dotProduct u x = 0)) =
            decide (dotProduct x u = 0)
          rw [hfound, Bool.true_and, dotProduct_comm]
        rw [hrew, vecBernoulli_dotProduct_zero_prob x (by norm_num) (by norm_num)]
        have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
        have hwt_pos : 1 ≤ hammingNorm x := by
          by_contra h0; exact hx_ne (hammingNorm_eq_zero.mp (by omega))
        rw [bernoulliBiasFactor_eq, hc, show (1 - (2 : ℝ) / (2 - 1) * (1 / 2)) = 0 by ring,
          zero_pow (by omega)]
        norm_num
      rw [hreal_eq, hreal_val, hunif_val]
      have hpow_ge : (1 - 2 * ε n) ^ (t + 1) ≤ (1 - 2 * ε n) ^ hammingNorm x :=
        pow_le_pow_of_le_one (by linarith) (by linarith [hε0 n]) hx_wt
      linarith [h1m2ε_ge]
    · rw [ite_eq_right hgt]
      have hf := hbad_M (Nat.le_of_not_gt hgt)
      have h1 : ∀ b, D_n (lpnBitsEquiv n (m n) (M, b)) = false := by
        intro b
        dsimp only [D_n, sparseLpnAttackDistinguisher]
        simp [Equiv.symm_apply_apply, hf]
      simp [h1, PMF.bind_const]
  -- Average `hcond_diff` over `M ← P_M`!
  have hlhs_real :
      ((((lpnSamplePMF P_M (ε n) (hε0 n) (hε1 n)).map (lpnBitsEquiv n (m n))).map D_n)
        true).toReal =
      ∑ M, (P_M M).toReal *
        ((((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
          (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
            D_n (lpnBitsEquiv n (m n) (M, s ᵥ* M + e))) true).toReal) := by
    simp only [lpnSamplePMF_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun M _ ↦ ENNReal.toReal_mul
  have hlhs_unif :
      ((((lpnUniformPMF P_M).map (lpnBitsEquiv n (m n))).map D_n) true).toReal =
      ∑ M, (P_M M).toReal *
        ((((PMF.uniformOfFintype (Fin (m n) → ZMod 2)).map fun u ↦
          D_n (lpnBitsEquiv n (m n) (M, u))) true).toReal) := by
    simp only [lpnUniformPMF_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun M _ ↦ ENNReal.toReal_mul
  rw [hlhs_real, hlhs_unif]
  have hdiff_ge :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) *
        (P_M.toOuterMeasure {M | t < (sparseLpnAttackCols t M).card}).toReal ≤
      (∑ M, (P_M M).toReal *
        ((((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
          (vecBernoulliPMF (ZMod 2) (Fin (m n)) (ε n) (hε0 n) (hε1 n)).map fun e ↦
            D_n (lpnBitsEquiv n (m n) (M, s ᵥ* M + e))) true).toReal)) -
      (∑ M, (P_M M).toReal *
        ((((PMF.uniformOfFintype (Fin (m n) → ZMod 2)).map fun u ↦
          D_n (lpnBitsEquiv n (m n) (M, u))) true).toReal)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ = ∑ M, (P_M M).toReal *
            (if t < (sparseLpnAttackCols t M).card then
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) else 0) := by
          rw [PMF.toOuterMeasure_apply_fintype,
            ENNReal.toReal_sum (fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
              ((Set.indicator_le_self _ _ x).trans (PMF.coe_le_one _ _))),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          by_cases hgt : t < (sparseLpnAttackCols t M).card <;> simp [hgt, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun M _ ↦
          mul_le_mul_of_nonneg_left (hcond_diff M) ENNReal.toReal_nonneg
  have hc_adv_le :
      (c_adv : ℝ) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) *
        (P_M.toOuterMeasure {M | t < (sparseLpnAttackCols t M).card}).toReal := by
    change (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) ≤ _
    calc
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ E_pow)
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) * (1 / 2 : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ E_pow) *
            (P_M.toOuterMeasure {M | t < (sparseLpnAttackCols t M).card}).toReal :=
          mul_le_mul_of_nonneg_left hprob_gt.le (by positivity)
  exact (hc_adv_le.trans hdiff_ge).trans (le_abs_self _)

/-! ### Section 7.2: $(d - 1)$-wise Column Independence of $T M$ & Square-$T$ Unmasking -/

/-- **$(d - 1)$-wise Column Independence of $T M$ (`7-cryptanalysis.tex:103`)**: over any finite
field $F$, if $M \in F^{n \times m}$ has `HasDualDistanceAtLeast M (r + 1)`, then for every column
subset $R \subseteq \mathrm{Fin}\,m$ of size $|R| \le r$ and every row dimension $n'$, as
$T \leftarrow \mathrm{Unif}(F^{n' \times n})$, the restricted submatrix $(T M)|_{n' \times R}$ is
exactly uniformly distributed over $F^{n' \times R}$. -/
theorem denseSparse_submatrix_uniform_of_dualDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n' n m r : ℕ}
    {M : Matrix (Fin n) (Fin m) F}
    (hM : InformationTheory.HasDualDistanceAtLeast M (r + 1))
    {R : Finset (Fin m)} (hR : R.card ≤ r) :
    (PMF.uniformOfFintype (Matrix (Fin n') (Fin n) F)).map
      (fun T ↦ Matrix.of fun (i : Fin n') (j : R) ↦ (T * M) i j.1) =
    PMF.uniformOfFintype (Matrix (Fin n') R F) := by
  -- The `F`-linear map `L : Matrix (Fin n') (Fin n) F →ₗ[F] Matrix (Fin n') R F` (`T ↦ (T * M)|_R`)
  -- is surjective because the `R`-columns of `M` are linearly independent!
  have hli := (InformationTheory.hasDualDistanceAtLeast_iff_linearIndependent_cols M r).mp hM R hR
  -- Row-level linear map `rowMap : (Fin n → F) →ₗ[F] (R → F)` (`t ↦ fun j : R ↦ dotProduct t (M.col
  -- j.1)`)
  -- is transpose to `v ↦ ∑ j : R, v j • M.col j.1`, which has trivial kernel by `hli`!
  let colMap : (R → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v ↦ ∑ j : R, v j • M.col j.1
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hker_col : LinearMap.ker colMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact funext ((Fintype.linearIndependent_iff.mp hli) v (LinearMap.mem_ker.mp hv))
  -- Dual/transpose surjectivity: `rowMap` has `finrank range = R.card = finrank (R → F)`!
  -- Construct right-inverse directly via `LinearMap.exists_leftInverse_of_injective`!
  have hinj_col : Function.Injective colMap := LinearMap.ker_eq_bot.mp hker_col
  -- Over a field `F`, every injective linear map `colMap : (R → F) →ₗ[F] (Fin n → F)` has a linear
  -- left inverse `g : (Fin n → F) →ₗ[F] (R → F)` (`g ∘ₗ colMap = id`)!
  -- Hence for any `w : R → F`, consider `f_w : (R → F) →ₗ[F] F := fun v ↦ ∑ j : R, w j * v j`,
  -- extend `f_w ∘ₗ g : (Fin n → F) →ₗ[F] F` to a vector `t : Fin n → F` by `t i := (f_w ∘ₗ g)
  -- (Pi.single i 1)`!
  obtain ⟨g_left, hg_left⟩ := colMap.exists_leftInverse_of_injective hker_col
  have hrow_surj : ∀ w : R → F, ∃ row : Fin n → F, ∀ j : R, dotProduct row (M.col j.1) = w j := by
    intro w
    let φ : (Fin n → F) →ₗ[F] F :=
      { toFun := fun u ↦ ∑ j : R, w j * g_left u j
        map_add' := fun u₁ u₂ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by simp [map_smul, mul_left_comm, Finset.mul_sum] }
    let row : Fin n → F := fun i ↦ φ (Pi.single i 1)
    refine ⟨row, fun j₀ ↦ ?_⟩
    -- Notice `dotProduct row (M.col j₀.1) = φ (M.col j₀.1) = φ (colMap (Pi.single j₀ 1)) = w j₀`!
    have hlin : ∀ z : Fin n → F, dotProduct row z = φ z := by
      intro z
      have hz : z = ∑ i : Fin n, z i • Pi.single i 1 := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz, map_sum]
      simp only [dotProduct, row]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin (M.col j₀.1)]
    have hcolMap_apply (v : R → F) : colMap v = ∑ j : R, v j • M.col j.1 := rfl
    have hφ_apply (u : Fin n → F) : φ u = ∑ j : R, w j * g_left u j := rfl
    have hcol_single : M.col j₀.1 = colMap (Pi.single j₀ 1) := by
      rw [hcolMap_apply, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hcol_single, hφ_apply]
    have hg_id : g_left (colMap (Pi.single j₀ 1)) = Pi.single j₀ 1 :=
      LinearMap.congr_fun hg_left (Pi.single j₀ 1)
    rw [hg_id, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  -- Lift `hrow_surj` to `L : Matrix (Fin n') (Fin n) F →ₗ[F] Matrix (Fin n') R F`!
  classical
  let L : Matrix (Fin n') (Fin n) F →ₗ[F] Matrix (Fin n') R F :=
    { toFun := fun T ↦ Matrix.of fun i j ↦ (T * M) i j.1
      map_add' := fun T₁ T₂ ↦ by ext i j; simp [Matrix.add_mul]
      map_smul' := fun c T ↦ by ext i j; simp [Matrix.smul_mul] }
  let _ := Fintype.ofFinite (LinearMap.ker L)
  have hL_surj : Function.Surjective L := by
    intro Y
    choose rows hrows using fun i : Fin n' ↦ hrow_surj (fun j : R ↦ Y i j)
    refine ⟨Matrix.of fun i t ↦ rows i t, ?_⟩
    ext i j
    simpa [L, Matrix.mul_apply, dotProduct, Matrix.col] using hrows i j
  ext Y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  obtain ⟨T₀, hT₀⟩ := hL_surj Y
  have hfib :
      (Finset.univ.filter fun T : Matrix (Fin n') (Fin n) F ↦ Y = L T).card =
        Fintype.card (LinearMap.ker L) := by
    let eFib : {K // K ∈ LinearMap.ker L} ≃
        {T // T ∈ Finset.univ.filter fun T ↦ Y = L T} :=
      { toFun := fun ⟨K, hK⟩ ↦
          ⟨T₀ + K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_add, LinearMap.mem_ker.mp hK, add_zero, hT₀]⟩⟩
        invFun := fun ⟨T, hT⟩ ↦
          ⟨T - T₀, LinearMap.mem_ker.mpr (by
            rw [map_sub, ← (Finset.mem_filter.mp hT).2, hT₀, sub_self])⟩
        left_inv := fun ⟨K, _⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun ⟨T, _⟩ ↦ by apply Subtype.ext; simp }
    exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eFib).symm
  have htot :
      Fintype.card (Matrix (Fin n') (Fin n) F) =
        Fintype.card (Matrix (Fin n') R F) * Fintype.card (LinearMap.ker L) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top] at hdim
    rw [Module.card_eq_pow_finrank (K := F) (V := Matrix (Fin n') (Fin n) F),
      Module.card_eq_pow_finrank (K := F) (V := Matrix (Fin n') R F),
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L),
      ← pow_add, hdim]
  rw [← Finset.sum_filter]
  change (∑ _T ∈ Finset.univ.filter (fun T ↦ Y = L T), _) = _
  rw [Finset.sum_const, hfib, nsmul_eq_mul, htot, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Fintype.card (Matrix (Fin n') R F) : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- **Square-$T$ Unmasking Zero-Equation Probability (`7-cryptanalysis.tex:109-113`)**: when
$T \in \mathbb{F}_2^{n \times n}$ has left inverse $Z \in \mathbb{F}_2^{n \times n}$ ($Z T = I_n$),
for every row $i_0 \in \mathrm{Fin}\,n$ the vector $z = Z_{i_0, \cdot} \neq 0$ satisfies
$z (T M) = M_{i_0, \cdot}$, and for $n$ independent random $k$-sparse columns $a_1, \dots, a_n \sim
\mathrm{SpMat}(n, 1, k, \mathbb{F}_2)$ ($k \le n$, $1 \le n$),
$\Pr[\forall r,\, \langle z, T a_r \rangle = 0] = (1 - k / n)^n$. -/
theorem square_mask_zero_equations_prob
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (T Z : Matrix (Fin n) (Fin n) (ZMod 2)) (hZT : Z * T = 1)
    (i₀ : Fin n) :
    let z : Fin n → ZMod 2 := fun i ↦ Z i₀ i
    z ≠ 0 ∧
    (∀ (m : ℕ) (M : Matrix (Fin n) (Fin m) (ZMod 2)), z ᵥ* (T * M) = fun j ↦ M i₀ j) ∧
    (((randomKSparseMatrixPMF (ZMod 2) n n k hkn).toOuterMeasure
      {M | ∀ j : Fin n, dotProduct z (fun i ↦ (T * M) i j) = 0}).toReal =
      (1 - (k : ℝ) / (n : ℝ)) ^ n) := by
  intro z
  have hzT : z ᵥ* T = Pi.single i₀ 1 := by
    ext j
    have hij := congrFun (congrFun hZT i₀) j
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hij
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : z ᵥ* T = 0 := by rw [hz0, Matrix.zero_vecMul]
    rw [hzT] at h0
    have := congrFun h0 i₀
    simp at this
  have hunmask : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin m) (ZMod 2)),
      z ᵥ* (T * M) = fun j ↦ M i₀ j := by
    intro m M
    rw [← Matrix.vecMul_vecMul, hzT]
    ext j
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨hz_ne, hunmask, ?_⟩
  -- For any `M`, `dotProduct z (fun i ↦ (T * M) i j) = (z ᵥ* (T * M)) j = M i₀ j`!
  have hevent :
      ({M : Matrix (Fin n) (Fin n) (ZMod 2) |
        ∀ j : Fin n, dotProduct z (fun i ↦ (T * M) i j) = 0} : Set _) =
      {M | ∀ j : Fin n, M i₀ j = 0} := by
    ext M
    have hrow := hunmask n M
    have hj_eq : ∀ j : Fin n, dotProduct z (fun i ↦ (T * M) i j) = M i₀ j := fun j ↦ by
      simpa [Matrix.vecMul, dotProduct] using congrFun hrow j
    simp [hj_eq]
  rw [hevent]
  -- Count matrices in `spMatFinset (ZMod 2) n n k` with row `i₀` equal to `0`:
  -- Each column has `M i₀ j = 0`, which means its `k` ones lie in `Finset.univ.erase i₀` (`(n -
  -- 1).choose k` choices per column)!
  let V_zero := (spVecFinset (ZMod 2) n k).filter fun v ↦ v i₀ = 0
  have hV_zero_card : (V_zero.card : ℝ) / ((spVecFinset (ZMod 2) n k).card : ℝ) =
      1 - (k : ℝ) / (n : ℝ) := by
    -- Bijection between `V_zero` and `(Finset.univ.erase i₀).powersetCard k`!
    have hcard_Vz : V_zero.card = (n - 1).choose k := by
      have h1 : V_zero.card = ((Finset.univ.erase i₀ : Finset (Fin n)).powersetCard k).card := by
        refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i ↦ v i ≠ 0)
          (fun v hv ↦ ?_)
          (fun v₁ _ v₂ _ heq ↦ ?_)
          (fun S hS ↦ ?_)
        · obtain ⟨hv_sp, hvi0⟩ := Finset.mem_filter.mp hv
          refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, (Finset.mem_filter.mp hv_sp).2⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ hvi0),
            Finset.mem_univ i⟩
        · ext i
          have hiff := Finset.ext_iff.mp heq i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          rcases zmod2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (v₂ i) with h2 | h2 <;>
            simp_all
        · obtain ⟨hS_er, hS_card⟩ := Finset.mem_powersetCard.mp hS
          refine ⟨fun i ↦ if i ∈ S then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · have hf : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) =
            S := by
              ext i; by_cases hi : i ∈ S <;> simp [hi]
            change (Finset.univ.filter _).card = k
            rw [hf]; exact hS_card
          · have hnot : i₀ ∉ S := fun hi ↦ (Finset.mem_erase.mp (hS_er hi)).1 rfl
            simp [hnot]
          · ext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    have hsp_card : (spVecFinset (ZMod 2) n k).card = n.choose k := by
      simp [card_spVecFinset]
    rw [hcard_Vz, hsp_card]
    -- `(n - 1).choose k * n = n.choose k * (n - k)`!
    have hid : (n - 1).choose k * n = n.choose k * (n - k) := by
      rcases n with _ | n'
      · omega
      · simp only [Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hA : (n' + 1) * n'.choose k' = (n' + 1).choose (k' + 1) * (k' + 1) :=
            Nat.add_one_mul_choose_eq n' k'
          have hB : n'.choose (k' + 1) * (k' + 1) = n'.choose k' * (n' - k') :=
            Nat.choose_succ_right_eq n' k'
          have hmul : n'.choose (k' + 1) * (n' + 1) * (k' + 1) =
              (n' + 1).choose (k' + 1) * (n' + 1 - (k' + 1)) * (k' + 1) := by
            rw [Nat.succ_sub_succ_eq_sub]
            calc
              n'.choose (k' + 1) * (n' + 1) * (k' + 1)
                  = (n'.choose (k' + 1) * (k' + 1)) * (n' + 1) := by ring
              _ = (n'.choose k' * (n' - k')) * (n' + 1) := by rw [hB]
              _ = ((n' + 1) * n'.choose k') * (n' - k') := by ring
              _ = (n' + 1).choose (k' + 1) * (n' - k') * (k' + 1) := by rw [hA]; ring
          exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    have hidR : ((n - 1).choose k : ℝ) * (n : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
      rw [← Nat.cast_sub hkn]
      exact_mod_cast hid
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    field_simp [hn_pos.ne', hnch_pos.ne']
    linarith
  -- Product over the `n` independent columns via `randomKSparseMatrixPMF_eq_pi_cols`!
  let P_col := PMF.uniformOfFinset (spVecFinset (ZMod 2) n k) (spVecFinset_nonempty (ZMod 2) hkn)
  rw [randomKSparseMatrixPMF_eq_pi_cols, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Set.indicator_le_self _ _ x).trans (PMF.coe_le_one _ _)))]
  let E_cols : Set (Fin n → Fin n → ZMod 2) :=
    (fun cols ↦ Matrix.of fun i j ↦ cols j i) ⁻¹' {M | ∀ j : Fin n, M i₀ j = 0}
  have hfact : ∀ cols : Fin n → Fin n → ZMod 2,
      (E_cols.indicator (Cslib.Probability.PMF.pi fun _ ↦ P_col) cols).toReal =
        ∏ j : Fin n, if cols j i₀ = 0 then (P_col (cols j)).toReal else 0 := by
    intro cols
    have hmem_iff : cols ∈ E_cols ↔ ∀ j : Fin n, cols j i₀ = 0 := by
      simp [E_cols]
    by_cases hall : ∀ j : Fin n, cols j i₀ = 0
    · rw [Set.indicator_of_mem (hmem_iff.mpr hall), Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [ite_eq_left (hall j)]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hall), ENNReal.toReal_zero]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm
  rw [Finset.sum_congr rfl fun cols _ ↦ hfact cols,
    ← Fintype.prod_sum (f := fun _ v ↦ if v i₀ = 0 then (P_col v).toReal else 0)]
  have hcol_p : (∑ v : Fin n → ZMod 2, if v i₀ = 0 then (P_col v).toReal else 0) =
      1 - (k : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_filter]
    have h1 :
        (∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ v i₀ = 0), (P_col v).toReal) =
          ∑ v ∈ V_zero, ((spVecFinset (ZMod 2) n k).card : ℝ)⁻¹ := by
      rw [← Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_sp := (Finset.mem_filter.mp hv).1
        simp [P_col, PMF.uniformOfFinset_apply, hv_sp]
      · intro v hv hnot
        have hv_sp : v ∉ spVecFinset (ZMod 2) n k := fun hs ↦
          hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hv).2⟩)
        simp [P_col, PMF.uniformOfFinset_apply, hv_sp]
    rw [h1, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, hV_zero_card]
  simp [hcol_p]

end Papers.arxiv_2402_03633

end
