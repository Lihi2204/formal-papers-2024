module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.RatioLifting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measure Lifting, Asymptotic Corollaries, and Sparsity Non-Composition

This module formalizes Corollary `lift_intro` (Section 3.1), Corollaries `hsc vs mbslog` and
`fmbs(f^l) ≤ mbs(f^l)^{1 + c}` (Appendix B), and the sparsity composition counterexample
`OR_2 ∘ AND_m` (Section 3.1) of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`).

## Main results

* `fmbsFor_false_le_rpow_of_submultiplicative`, `fmbs_le_rpow_two_mul_of_submultiplicative`,
  `fmbs_le_rpow_of_submultiplicative_not` (**Corollary `lift_intro`**):
  lifting `mbs(f) ≤ C · M(f)^α` for any submultiplicative, reindexing-invariant measure `M` to
  `fmbs^0(f) ≤ M(f)^α`, `fmbs(f) ≤ M(f)^{2α}`, and `fmbs(f) ≤ max 1 (K^α) · M(f)^α` when
  `M(!f) ≤ K · M(f)`.
* `monotoneCertificate_iterComp_le_ratioBound_mul_mbs_mul_log_sparsity_add_one`,
  `monotoneCertificate_iterComp_le_const_mul_mbs_mul_log_sparsity`
  (**Corollary `hsc vs mbslog`**): `MCC(f^l) = O_n(mbs(f^l) · log(spar(f^l)))`.
* `eventually_fmbs_iterComp_le_mbs_rpow` (**Corollary**, Appendix B):
  for every `f` and `c > 0`, eventually `fmbs(f^l) ≤ mbs(f^l)^{1 + c}`.
* `sparsity_pow_degree_le_sparsity_blockCompose`, `orAndHalf`, `sparsity_orAndHalf`,
  `degree_orAndHalf`, `sparsity_iterComp_two_orAndHalf_ge` (Section 3.1 counterexample):
  `spar(g)^{deg(f)} ≤ spar(f ∘ g)` and `spar((OR_2 ∘ AND_m)^2) ≥ 3^{2m}` while `spar = 3`.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Filter Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Corollary `lift_intro` (Section 3.1): Lifting `mbs ≤ O(M^α)` to `fmbs` -/

/-- For any Boolean function `f` and `l ≥ 1`, `(fmbs^0(f))^l ≤ fmbs^0(f^l)`. -/
theorem pow_fmbsFor_false_le_iterComp {n : ℕ} (f : BooleanFunction n) :
    ∀ l : ℕ, 1 ≤ l →
      (fractionalMonotoneBlockSensitivityFor f false) ^ l ≤
        fractionalMonotoneBlockSensitivityFor (iterComp f l) false := by
  intro l
  induction l with
  | zero => omega
  | succ l ih =>
    intro _
    cases l with
    | zero =>
      rw [pow_one, iterComp_one_eq_reindex, fractionalMonotoneBlockSensitivityFor_reindexFun]
    | succ l =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le l))
      rw [iterComp_succ_eq_reindex, fractionalMonotoneBlockSensitivityFor_reindexFun, pow_succ']
      exact (mul_le_mul_of_nonneg_left hprev
        (fractionalMonotoneBlockSensitivityFor_nonneg f false)).trans
        (fractionalMonotoneBlockSensitivityFor_false_blockCompose_ge f (iterComp f (l + 1)))

/-- For any measure `M` submultiplicative under `blockCompose` and invariant under `reindexFun`,
`M (iterComp f l) ≤ (M f)^l` for all `l ≥ 1`. -/
private theorem measure_iterComp_le_pow {M : ∀ {n : ℕ}, BooleanFunction n → ℝ}
    (hM0 : ∀ {n : ℕ} (f : BooleanFunction n), 0 ≤ M f)
    (hM_reindex : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n),
      M (reindexFun e f) = M f)
    (hM_comp : ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      M (blockCompose f g) ≤ M f * M g)
    {n : ℕ} (f : BooleanFunction n) :
    ∀ l : ℕ, 1 ≤ l → M (iterComp f l) ≤ (M f) ^ l := by
  intro l
  induction l with
  | zero => omega
  | succ l ih =>
    intro _
    cases l with
    | zero =>
      rw [iterComp_one_eq_reindex, hM_reindex, pow_one]
    | succ l =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le l))
      rw [iterComp_succ_eq_reindex, hM_reindex]
      conv_rhs => rw [pow_succ']
      exact (hM_comp f (iterComp f (l + 1))).trans
        (mul_le_mul_of_nonneg_left hprev (hM0 f))

/-- **Corollary `lift_intro`, Part 1** (`arXiv:2406.07859`, Section 3.1):
if `M` is nonnegative, reindexing-invariant, submultiplicative under composition, and
`mbs(f) ≤ C · M(f)^α` (`0 ≤ α`) for all `f`, then `fmbs^0(f) ≤ M(f)^α` (with constant `1`). -/
theorem fmbsFor_false_le_rpow_of_submultiplicative
    {M : ∀ {n : ℕ}, BooleanFunction n → ℝ} {C α : ℝ}
    (hM0 : ∀ {n : ℕ} (f : BooleanFunction n), 0 ≤ M f)
    (hM_reindex : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n),
      M (reindexFun e f) = M f)
    (hM_comp : ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      M (blockCompose f g) ≤ M f * M g)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ {n : ℕ} (f : BooleanFunction n),
      (monotoneBlockSensitivity f : ℝ) ≤ C * (M f) ^ α)
    {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivityFor f false ≤ (M f) ^ α := by
  have hchain : ∀ l : ℕ, 1 ≤ l →
      (fractionalMonotoneBlockSensitivityFor f false) ^ l ≤
        (ratioBound n * C) * ((M f) ^ α) ^ l := by
    intro l hl
    have hp := one_le_ratioBound n
    calc (fractionalMonotoneBlockSensitivityFor f false) ^ l
        ≤ fractionalMonotoneBlockSensitivityFor (iterComp f l) false :=
          pow_fmbsFor_false_le_iterComp f l hl
      _ ≤ fractionalMonotoneBlockSensitivity (iterComp f l) :=
          fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity _ _
      _ ≤ ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ) :=
          fmbs_iterComp_le_ratioBound_mul_mbs_iterComp f l
      _ ≤ ratioBound n * (C * (M (iterComp f l)) ^ α) :=
          mul_le_mul_of_nonneg_left (hbound (iterComp f l)) (by linarith)
      _ ≤ ratioBound n * (C * ((M f) ^ l) ^ α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hM0 _)
                (measure_iterComp_le_pow hM0 hM_reindex hM_comp f l hl) hα)
              hC.le)
            (by linarith)
      _ = (ratioBound n * C) * ((M f) ^ α) ^ l := by
          rw [← Real.rpow_natCast (M f) l, ← Real.rpow_mul (hM0 f), mul_comm (l : ℝ) α,
            Real.rpow_mul (hM0 f), Real.rpow_natCast, mul_assoc]
  by_contra hlt
  push Not at hlt
  by_cases hMf0 : (M f) ^ α = 0
  · have h1 := hchain 1 le_rfl
    rw [pow_one, hMf0, pow_one, mul_zero] at h1
    linarith
  · have hMf_pos : 0 < (M f) ^ α :=
      lt_of_le_of_ne (Real.rpow_nonneg (hM0 f) α) (Ne.symm hMf0)
    set q := fractionalMonotoneBlockSensitivityFor f false / (M f) ^ α
    have hq_gt1 : 1 < q := (one_lt_div hMf_pos).mpr hlt
    obtain ⟨l₀, hl₀⟩ := Filter.tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt hq_gt1) (ratioBound n * C + 1)
    let l := max l₀ 1
    have hl : ratioBound n * C + 1 ≤ q ^ l := hl₀ l (le_max_left l₀ 1)
    have hl1 : 1 ≤ l := le_max_right l₀ 1
    have hbad := hchain l hl1
    have hpow_pos : 0 < ((M f) ^ α) ^ l := pow_pos hMf_pos l
    have hq_le : q ^ l ≤ ratioBound n * C := by
      dsimp only [q]
      rw [div_pow, div_le_iff₀ hpow_pos]
      exact hbad
    linarith

/-- Helper for antitone functions: `fmbs^1(f) ≤ fmbs^0(f ∘ f)`. -/
private theorem fmbsFor_true_le_fmbsFor_false_self_comp_of_antitone {n : ℕ}
    {f : BooleanFunction n} (hf : Antitone f) :
    fractionalMonotoneBlockSensitivityFor f true ≤
      fractionalMonotoneBlockSensitivityFor (blockCompose f f) false := by
  classical
  by_cases hconst : ∀ u v, f u = f v
  · have hf0 : f = fun _ ↦ f (fun _ ↦ false) := funext fun u ↦ hconst u _
    have h0 : fractionalMonotoneBlockSensitivityFor f true = 0 := by
      refine le_antisymm ?_ (fractionalMonotoneBlockSensitivityFor_nonneg f true)
      calc fractionalMonotoneBlockSensitivityFor f true
          ≤ (monotoneCertificate f : ℝ) :=
            (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity f
              true).trans (fractionalMonotoneBlockSensitivity_le_monotoneCertificate f)
        _ = 0 := by rw [hf0, monotoneCertificate_const]; norm_num
    rw [h0]; exact fractionalMonotoneBlockSensitivityFor_nonneg _ _
  have hf_zero : f (fun _ ↦ false) = true := by
    by_contra hne
    have h0 : f (fun _ ↦ false) = false := by cases hv : f (fun _ ↦ false) <;> simp_all
    apply hconst
    intro u v
    have hall : ∀ w : BitString n, f w = false := fun w ↦ by
      have hle := hf (fun i ↦ Bool.false_le (w i))
      rw [h0] at hle
      cases hv : f w
      · rfl
      · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
    rw [hall u, hall v]
  have hf_one : f (fun _ ↦ true) = false := by
    by_contra hne
    have h1 : f (fun _ ↦ true) = true := by cases hv : f (fun _ ↦ true) <;> simp_all
    apply hconst
    intro u v
    have hall : ∀ w : BitString n, f w = true := fun w ↦ by
      have hle := hf (fun i ↦ Bool.le_true (w i))
      rw [h1] at hle
      cases hv : f w
      · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
      · rfl
    rw [hall u, hall v]
  obtain ⟨y, k, hyk, hfy, hfy'⟩ := exists_step_of_le_ne f (x := fun _ ↦ false)
    (y := fun _ ↦ true) (fun _ ↦ Bool.false_le _) (by rw [hf_zero, hf_one]; decide)
  rw [hf_zero] at hfy
  rw [hf_one] at hfy'
  obtain ⟨x, hfx, hx_opt⟩ :=
    exists_fractionalMonotoneBlockSensitivityFor_eq ⟨fun _ ↦ false, hf_zero⟩
  obtain ⟨c, hc, hc_opt⟩ := exists_optimal_fractionalMonotoneBlockWeight f x
  let v := Function.update y k true
  let γ : BitString (n * n) := packBlocks fun i ↦ if v i then x else fun _ ↦ true
  have hγ_vec : (fun i : Fin n ↦ f (unpackBlocks γ i)) = v := by
    funext i
    simp only [γ, unpackBlocks_packBlocks]
    cases hv : v i <;> simp [hfx, hf_one]
  have hγ_val : blockCompose f f γ = false := by
    rw [blockCompose_apply, hγ_vec]; exact hfy'
  let emb : Fin n ↪ Fin (n * n) :=
    ⟨fun j ↦ finProdFinEquiv (k, j),
      fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  let mapEmb : Block n ↪ Block (n * n) :=
    ⟨fun B ↦ B.map emb, fun _ _ h ↦ Finset.map_injective emb h⟩
  have hemb : ∀ j, emb j = finProdFinEquiv (k, j) := fun _ ↦ rfl
  have hmapEmb : ∀ B, mapEmb B = B.map emb := fun _ ↦ rfl
  have hvk : v k = true := by simp [v]
  have hlift : ∀ B : Block n, IsMonotoneSensitiveBlock f x B →
      IsMonotoneSensitiveBlock (blockCompose f f) γ (B.map emb) := by
    intro B hB
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
      rw [hemb]
      simp only [γ, packBlocks_apply, Equiv.symm_apply_apply, hvk, ↓reduceIte, hB.1 j hj]
    · rw [isSensitiveBlock_iff, blockCompose_apply, hγ_val]
      have hvec1 : (fun i : Fin n ↦ f (unpackBlocks (flipBlock (B.map emb) γ) i)) = y := by
        funext i
        rw [unpackBlocks_flipBlock]
        by_cases hi : i = k
        · subst hi
          have hsl : blockSlice (B.map emb) i = B := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, true_and, exists_eq_right]
          have hunp : unpackBlocks γ i = x := by simp [γ, hvk]
          rw [hsl, hunp, hyk]
          have hs := hB.2
          rw [isSensitiveBlock_iff, hfx] at hs
          cases hv : f (flipBlock B x) <;> simp_all
        · have hsl : blockSlice (B.map emb) i = ∅ := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, Finset.notMem_empty, iff_false]
            rintro ⟨_, -, hki, -⟩; exact hi hki.symm
          rw [hsl, flipBlock_empty]
          have hvi : v i = y i := by simp [v, hi]
          rw [← hvi]
          exact congrFun hγ_vec i
      rw [hvec1, hfy]; decide
  let w : Block (n * n) → ℝ := fun W ↦
    if W = (blockSlice W k).map emb then c (blockSlice W k) else 0
  have hw0 : ∀ W, 0 ≤ w W := fun W ↦ by dsimp [w]; split_ifs; exacts [hc.1 _, le_rfl]
  have hw1 : ∀ W, w W ≤ 1 := fun W ↦ by dsimp [w]; split_ifs; exacts [hc.2.1 _, zero_le_one]
  have hwsupp : ∀ W, ¬IsMonotoneSensitiveBlock (blockCompose f f) γ W → w W = 0 := by
    intro W hW
    dsimp [w]
    split_ifs with hEq
    · apply hc.2.2.1; intro hB; exact hW (hEq ▸ hlift (blockSlice W k) hB)
    · rfl
  have hwcap : ∀ p : Fin (n * n),
      ∑ W ∈ Finset.univ.filter (fun W : Block (n * n) ↦ p ∈ W), w W ≤ 1 := by
    intro p
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective p
    by_cases hi : i₀ = k
    · subst hi
      have hsub : (Finset.univ.filter fun B : Block n ↦ j₀ ∈ B).map mapEmb ⊆
          Finset.univ.filter fun W : Block (n * n) ↦ finProdFinEquiv (i₀, j₀) ∈ W := by
        intro W hW
        obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hW
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨j₀, hB.2, rfl⟩⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hcongr : ∀ B ∈ Finset.univ.filter (fun B : Block n ↦ j₀ ∈ B),
            w (mapEmb B) = c B := fun B _ ↦ by
          have hsl : blockSlice (B.map emb) i₀ = B := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, true_and, exists_eq_right]
          dsimp only [w]; rw [hmapEmb, hsl]; simp only [↓reduceIte]
        rw [Finset.sum_congr rfl hcongr]; exact hc.2.2.2 j₀
      · intro W hW hWnot
        dsimp [w]; split_ifs with hEq
        · exfalso; apply hWnot; rw [Finset.mem_map]
          refine ⟨blockSlice W i₀, ?_, hEq.symm⟩
          rw [Finset.mem_filter] at hW ⊢
          exact ⟨Finset.mem_univ _, mem_blockSlice.mpr hW.2⟩
        · rfl
    · have hzero : ∀ W ∈ Finset.univ.filter (fun W : Block (n * n) ↦ finProdFinEquiv (i₀, j₀) ∈ W),
          w W = 0 := by
        intro W hW; rw [Finset.mem_filter] at hW; dsimp [w]; split_ifs with hEq
        · exfalso
          obtain ⟨j', -, hj'⟩ := Finset.mem_map.mp (hEq ▸ hW.2)
          exact hi ((Prod.ext_iff.mp (finProdFinEquiv.injective hj')).1).symm
        · rfl
      rw [Finset.sum_eq_zero hzero]; exact zero_le_one
  have hsum : ∑ W : Block (n * n), w W = ∑ B : Block n, c B := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map mapEmb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hsl : blockSlice (B.map emb) k = B := by
        ext j
        simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
          Prod.mk.injEq, true_and, exists_eq_right]
      dsimp only [w]; rw [hmapEmb, hsl]; simp only [↓reduceIte]
    · intro W _ hWnot
      dsimp [w]; split_ifs with hEq
      · exfalso
        exact hWnot (Finset.mem_map.mpr ⟨blockSlice W k, Finset.mem_univ _, hEq.symm⟩)
      · rfl
  rw [← hx_opt, ← hc_opt, ← hsum]
  exact (sum_le_fractionalMonotoneBlockSensitivityAt ⟨hw0, hw1, hwsupp, hwcap⟩).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hγ_val)

/-- **Corollary `lift_intro`, Part 2** (`arXiv:2406.07859`, Section 3.1):
under the hypotheses of `fmbsFor_false_le_rpow_of_submultiplicative`,
`fmbs(f) ≤ M(f)^{2α}` for every Boolean function `f`. -/
theorem fmbs_le_rpow_two_mul_of_submultiplicative
    {M : ∀ {n : ℕ}, BooleanFunction n → ℝ} {C α : ℝ}
    (hM0 : ∀ {n : ℕ} (f : BooleanFunction n), 0 ≤ M f)
    (hM_reindex : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n),
      M (reindexFun e f) = M f)
    (hM_comp : ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      M (blockCompose f g) ≤ M f * M g)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ {n : ℕ} (f : BooleanFunction n),
      (monotoneBlockSensitivity f : ℝ) ≤ C * (M f) ^ α)
    {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ (M f) ^ (2 * α) := by
  have h0_comp : fractionalMonotoneBlockSensitivityFor (blockCompose f f) false ≤
      (M f) ^ (2 * α) := by
    calc fractionalMonotoneBlockSensitivityFor (blockCompose f f) false
        ≤ (M (blockCompose f f)) ^ α :=
          fmbsFor_false_le_rpow_of_submultiplicative hM0 hM_reindex hM_comp hC hα hbound
            (blockCompose f f)
      _ ≤ (M f * M f) ^ α :=
          Real.rpow_le_rpow (hM0 _) (hM_comp f f) hα
      _ = (M f) ^ (2 * α) := by
          rw [← sq, ← Real.rpow_natCast (M f) 2, ← Real.rpow_mul (hM0 f), Nat.cast_ofNat]
  by_cases hmon : IsMonotoneBool f
  · rcases hmon with hmono | hanti
    · have h1_zero : fractionalMonotoneBlockSensitivityFor f true = 0 := by
        refine le_antisymm ?_ (fractionalMonotoneBlockSensitivityFor_nonneg f true)
        refine fractionalMonotoneBlockSensitivityFor_le_of_nonneg le_rfl fun x hfx ↦ ?_
        have hcert0 : IsMonotoneCertificate f x ∅ := by
          refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hxy _ ↦ ?_⟩
          have hle := hmono hxy; rw [hfx] at hle
          cases hv : f y
          · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
          · exact hfx.symm
        have hcc0 : monotoneCertificateAt f x = 0 :=
          Nat.eq_zero_of_le_zero ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty)
        simpa [hcc0] using fractionalMonotoneBlockSensitivityAt_le_monotoneCertificateAt f x
      have hfm0 : fractionalMonotoneBlockSensitivity f =
          fractionalMonotoneBlockSensitivityFor f false := by
        rw [fractionalMonotoneBlockSensitivity_eq_max, h1_zero,
          max_eq_left (fractionalMonotoneBlockSensitivityFor_nonneg f false)]
      rw [hfm0]
      by_cases hconst : ∀ u v, f u = f v
      · have hf0 : f = fun _ ↦ f (fun _ ↦ false) := funext fun u ↦ hconst u _
        have hz : fractionalMonotoneBlockSensitivityFor f false = 0 := by
          refine le_antisymm ?_ (fractionalMonotoneBlockSensitivityFor_nonneg f false)
          calc fractionalMonotoneBlockSensitivityFor f false
              ≤ (monotoneCertificate f : ℝ) :=
                (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity f
                  false).trans (fractionalMonotoneBlockSensitivity_le_monotoneCertificate f)
            _ = 0 := by rw [hf0, monotoneCertificate_const]; norm_num
        rw [hz]; exact Real.rpow_nonneg (hM0 f) _
      · have hle_alpha := fmbsFor_false_le_rpow_of_submultiplicative hM0 hM_reindex hM_comp hC hα
          hbound f
        by_cases hα0 : α = 0
        · subst hα0; simpa using hle_alpha
        · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          have hMf_ge1 : 1 ≤ M f := by
            by_contra hlt1
            push Not at hlt1
            have hnc_l : ∀ l : ℕ, 1 ≤ l → 1 ≤ monotoneBlockSensitivity (iterComp f l) := by
              intro l hl
              have hf0 : f (fun _ ↦ false) = false := by
                by_contra hne
                have ht : f (fun _ ↦ false) = true := by
                  cases hv : f (fun _ ↦ false) <;> simp_all
                apply hconst; intro u v
                have hall : ∀ w : BitString n, f w = true := fun w ↦ by
                  have h := hmono (fun i ↦ Bool.false_le (w i)); rw [ht] at h
                  cases hv : f w
                  · rw [hv] at h; exact absurd h (show ¬(true ≤ false) by decide)
                  · rfl
                rw [hall u, hall v]
              have hf1 : f (fun _ ↦ true) = true := by
                by_contra hne
                have ht : f (fun _ ↦ true) = false := by
                  cases hv : f (fun _ ↦ true) <;> simp_all
                apply hconst; intro u v
                have hall : ∀ w : BitString n, f w = false := fun w ↦ by
                  have h := hmono (fun i ↦ Bool.le_true (w i)); rw [ht] at h
                  cases hv : f w
                  · rfl
                  · rw [hv] at h; exact absurd h (show ¬(true ≤ false) by decide)
                rw [hall u, hall v]
              have hvals : ∀ k : ℕ, iterComp f k (fun _ ↦ false) = false ∧
                  iterComp f k (fun _ ↦ true) = true := by
                intro k
                induction k with
                | zero => exact ⟨iterComp_zero f _, iterComp_zero f _⟩
                | succ k ihk =>
                  constructor
                  · rw [iterComp_succ_eq_reindex, reindexFun_apply, blockCompose_apply]
                    have hu : ∀ i, unpackBlocks (fun _ : Fin (n * n ^ k) ↦ false) i =
                        fun _ ↦ false := fun i ↦ funext fun j ↦ unpackBlocks_apply _ _ _
                    simp only [hu, ihk.1, hf0]
                  · rw [iterComp_succ_eq_reindex, reindexFun_apply, blockCompose_apply]
                    have hu : ∀ i, unpackBlocks (fun _ : Fin (n * n ^ k) ↦ true) i =
                        fun _ ↦ true := fun i ↦ funext fun j ↦ unpackBlocks_apply _ _ _
                    simp only [hu, ihk.2, hf1]
              by_contra hm0
              have hz : monotoneBlockSensitivity (iterComp f l) = 0 := by omega
              have hceq := (monotoneBlockSensitivity_eq_zero_iff (iterComp f l)).mp hz
                (fun _ ↦ false) (fun _ ↦ true)
              rw [(hvals l).1, (hvals l).2] at hceq
              exact Bool.false_ne_true hceq
            by_cases hM0eq : M f = 0
            · have h1 := hbound f
              have hm1 : (1 : ℝ) ≤ (monotoneBlockSensitivity f : ℝ) := by
                have := hnc_l 1 le_rfl
                rw [iterComp_one_eq_reindex, monotoneBlockSensitivity_reindexFun] at this
                exact_mod_cast this
              rw [hM0eq, Real.zero_rpow hαpos.ne', mul_zero] at h1
              linarith
            · have hMpos : 0 < M f := lt_of_le_of_ne (hM0 f) (Ne.symm hM0eq)
              have hq_gt1 : 1 < ((M f) ^ α)⁻¹ := by
                rw [one_lt_inv₀ (Real.rpow_pos_of_pos hMpos α)]
                exact Real.rpow_lt_one hMpos.le hlt1 hαpos
              obtain ⟨l₀, hl₀⟩ := Filter.tendsto_atTop_atTop.mp
                (tendsto_pow_atTop_atTop_of_one_lt hq_gt1) (C + 1)
              let l := max l₀ 1
              have hl : C + 1 ≤ (((M f) ^ α)⁻¹) ^ l := hl₀ l (le_max_left l₀ 1)
              have hl1 : 1 ≤ l := le_max_right l₀ 1
              have h1 : (1 : ℝ) ≤ C * ((M f) ^ α) ^ l := by
                calc (1 : ℝ) ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) := by
                      exact_mod_cast hnc_l l hl1
                  _ ≤ C * (M (iterComp f l)) ^ α := hbound (iterComp f l)
                  _ ≤ C * ((M f) ^ l) ^ α :=
                      mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow (hM0 _)
                          (measure_iterComp_le_pow hM0 hM_reindex hM_comp f l hl1) hα)
                        hC.le
                  _ = C * ((M f) ^ α) ^ l := by
                      rw [← Real.rpow_natCast (M f) l, ← Real.rpow_mul (hM0 f),
                        mul_comm (l : ℝ) α, Real.rpow_mul (hM0 f), Real.rpow_natCast]
              have hinv_le : (((M f) ^ α)⁻¹) ^ l ≤ C := by
                rw [inv_pow, inv_le_comm₀ (pow_pos (Real.rpow_pos_of_pos hMpos α) l) hC]
                rw [inv_le_iff_one_le_mul₀' hC]
                linarith
              linarith
          exact hle_alpha.trans (Real.rpow_le_rpow_of_exponent_le hMf_ge1 (by linarith))
    · have h0_zero : fractionalMonotoneBlockSensitivityFor f false = 0 := by
        refine le_antisymm ?_ (fractionalMonotoneBlockSensitivityFor_nonneg f false)
        refine fractionalMonotoneBlockSensitivityFor_le_of_nonneg le_rfl fun x hfx ↦ ?_
        have hcert0 : IsMonotoneCertificate f x ∅ := by
          refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hxy _ ↦ ?_⟩
          have hle := hanti hxy; rw [hfx] at hle
          cases hv : f y
          · exact hfx.symm
          · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
        have hcc0 : monotoneCertificateAt f x = 0 :=
          Nat.eq_zero_of_le_zero ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty)
        simpa [hcc0] using fractionalMonotoneBlockSensitivityAt_le_monotoneCertificateAt f x
      rw [fractionalMonotoneBlockSensitivity_eq_max, h0_zero,
        max_eq_right (fractionalMonotoneBlockSensitivityFor_nonneg f true)]
      exact (fmbsFor_true_le_fmbsFor_false_self_comp_of_antitone hanti).trans h0_comp
  · have hf : IsNonMonotoneBool f := (isNonMonotoneBool_iff_not_isMonotoneBool f).mpr hmon
    exact (fractionalMonotoneBlockSensitivityFor_blockCompose_ge hf f false).trans h0_comp

/-- **Corollary `lift_intro`, Part 3** (`arXiv:2406.07859`, Section 3.1):
if `M(!f) ≤ K · M(f)` (`0 < K`), then `fmbs(f) ≤ max 1 (K^α) · M(f)^α`. In particular, if
`M(!f) = M(f)`, then `fmbs(f) ≤ M(f)^α`. -/
theorem fmbs_le_rpow_of_submultiplicative_not
    {M : ∀ {n : ℕ}, BooleanFunction n → ℝ} {C α K : ℝ}
    (hM0 : ∀ {n : ℕ} (f : BooleanFunction n), 0 ≤ M f)
    (hM_reindex : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n),
      M (reindexFun e f) = M f)
    (hM_comp : ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      M (blockCompose f g) ≤ M f * M g)
    (hC : 0 < C) (hα : 0 ≤ α) (hK : 0 < K)
    (hM_not : ∀ {n : ℕ} (f : BooleanFunction n), M (fun x ↦ !f x) ≤ K * M f)
    (hbound : ∀ {n : ℕ} (f : BooleanFunction n),
      (monotoneBlockSensitivity f : ℝ) ≤ C * (M f) ^ α)
    {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ max 1 (K ^ α) * (M f) ^ α := by
  rw [fractionalMonotoneBlockSensitivity_eq_max]
  refine max_le ?_ ?_
  · calc fractionalMonotoneBlockSensitivityFor f false
        ≤ (M f) ^ α :=
          fmbsFor_false_le_rpow_of_submultiplicative hM0 hM_reindex hM_comp hC hα hbound f
      _ = 1 * (M f) ^ α := (one_mul _).symm
      _ ≤ max 1 (K ^ α) * (M f) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hM0 f) α)
  · calc fractionalMonotoneBlockSensitivityFor f true
        = fractionalMonotoneBlockSensitivityFor (fun x ↦ !f x) false := by
          rw [fractionalMonotoneBlockSensitivityFor_not]; rfl
      _ ≤ (M (fun x ↦ !f x)) ^ α :=
          fmbsFor_false_le_rpow_of_submultiplicative hM0 hM_reindex hM_comp hC hα hbound _
      _ ≤ (K * M f) ^ α := Real.rpow_le_rpow (hM0 _) (hM_not f) hα
      _ = K ^ α * (M f) ^ α := Real.mul_rpow hK.le (hM0 f)
      _ ≤ max 1 (K ^ α) * (M f) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hM0 f) α)

/-! ### Corollaries `hsc vs mbslog` and `fmbs(f^l) ≤ mbs(f^l)^{1+c}` (Appendix B) -/

/-- **Corollary `hsc vs mbslog`** (`arXiv:2406.07859`, Appendix B), unconditional form:
`MCC(f^l) ≤ ratioBound n · mbs(f^l) · (log(spar(f^l)) + 1)`. -/
theorem monotoneCertificate_iterComp_le_ratioBound_mul_mbs_mul_log_sparsity_add_one
    {n : ℕ} (f : BooleanFunction n) (l : ℕ) :
    (monotoneCertificate (iterComp f l) : ℝ) ≤
      ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ) *
        (Real.log (sparsity (iterComp f l) : ℝ) + 1) := by
  have h1 := monotoneCertificate_le_fmbs_mul_log_sparsity_add_one (iterComp f l)
  have h2 := fmbs_iterComp_le_ratioBound_mul_mbs_iterComp f l
  by_cases hsp0 : sparsity (iterComp f l) = 0
  · have hconst : ∀ x y, iterComp f l x = iterComp f l y := by
      by_contra hnc; push Not at hnc
      have := sparsity_pos_of_nonconstant hnc; omega
    have h0 : iterComp f l = fun _ ↦ iterComp f l (fun _ ↦ false) := funext fun x ↦ hconst x _
    have hmcc0 : monotoneCertificate (iterComp f l) = 0 := by
      rw [h0]; exact monotoneCertificate_const _
    have hmbs0 : monotoneBlockSensitivity (iterComp f l) = 0 :=
      (monotoneBlockSensitivity_eq_zero_iff _).mpr hconst
    rw [hmcc0, hmbs0, hsp0]; simp
  · have hlog0 : 0 ≤ Real.log (sparsity (iterComp f l) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hsp0)
    calc (monotoneCertificate (iterComp f l) : ℝ)
        ≤ fractionalMonotoneBlockSensitivity (iterComp f l) *
            (Real.log (sparsity (iterComp f l) : ℝ) + 1) := h1
      _ ≤ (ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ)) *
            (Real.log (sparsity (iterComp f l) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)

/-- **Corollary (Appendix B)**:
for EVERY Boolean function `f` and every `c > 0`, there exists `l₀` such that for all `l ≥ l₀`,
`fmbs(f^l) ≤ mbs(f^l)^{1 + c}`. -/
theorem eventually_fmbs_iterComp_le_mbs_rpow {n : ℕ} (f : BooleanFunction n) {c : ℝ} (hc : 0 < c) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀,
      fractionalMonotoneBlockSensitivity (iterComp f l) ≤
        (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ (1 + c) := by
  by_cases hmon : IsMonotoneBool f
  · refine ⟨0, fun l _ ↦ ?_⟩
    have hmonl := isMonotoneBool_iterComp hmon l
    have heq := (monotone_measures_eq_of_isMonotoneBool_or_isSymmetric (Or.inl hmonl)).2.1
    rw [← heq]
    by_cases hm0 : monotoneBlockSensitivity (iterComp f l) = 0
    · rw [hm0, Nat.cast_zero, Real.zero_rpow (by linarith)]
    · have hm1 : (1 : ℝ) ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hm0
      calc (monotoneBlockSensitivity (iterComp f l) : ℝ)
          = (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ (1 + c) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  · have hf : IsNonMonotoneBool f := (isNonMonotoneBool_iff_not_isMonotoneBool f).mpr hmon
    have htend := tendsto_monotoneBlockSensitivity_iterComp_of_isNonMonotoneBool hf
    obtain ⟨M, hM⟩ := exists_nat_gt ((ratioBound n) ^ c⁻¹)
    obtain ⟨l₀, hl₀⟩ := tendsto_atTop_atTop.mp htend (max M 1)
    refine ⟨l₀, fun l hl ↦ ?_⟩
    have hm_ge := hl₀ l hl
    have hm_pos : (0 : ℝ) < (monotoneBlockSensitivity (iterComp f l) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hm_ge))
    have hrb_le : ratioBound n ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ c := by
      have hrb_pos : 0 < ratioBound n := lt_of_lt_of_le zero_lt_one (one_le_ratioBound n)
      have h1 : (ratioBound n) ^ c⁻¹ ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) :=
        hM.le.trans (by exact_mod_cast (le_max_left M 1).trans hm_ge)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hrb_pos.le c⁻¹) h1 hc.le
      rw [← Real.rpow_mul hrb_pos.le, inv_mul_cancel₀ hc.ne', Real.rpow_one] at h2
      exact h2
    calc fractionalMonotoneBlockSensitivity (iterComp f l)
        ≤ ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ) :=
          fmbs_iterComp_le_ratioBound_mul_mbs_iterComp f l
      _ ≤ (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ c *
            (monotoneBlockSensitivity (iterComp f l) : ℝ) :=
          mul_le_mul_of_nonneg_right hrb_le hm_pos.le
      _ = (monotoneBlockSensitivity (iterComp f l) : ℝ) ^ (1 + c) := by
          rw [Real.rpow_add hm_pos, Real.rpow_one, mul_comm]

/-! ### Sparsity Composition Lower Bound & Counterexample (Section 3.1) -/

/-- For any `f : {0, 1}^n → {0, 1}` with `1 ≤ deg(f)` and any `g : {0, 1}^m → {0, 1}`,
`spar(g)^{deg(f)} ≤ spar(f ∘ g)`. -/
theorem sparsity_pow_degree_le_sparsity_blockCompose {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) (hd : 1 ≤ QueryComplexity.degree f) :
    (sparsity g) ^ (QueryComplexity.degree f) ≤ sparsity (blockCompose f g) := by
  classical
  obtain ⟨S₀, hS₀card, hS₀nz⟩ := exists_card_eq_degree_monomialCoeff_ne_zero hd
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let coeff (W : Block (n * m)) : ℝ :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ blockOuter W ⊆ S),
      monomialCoeff f S * ∏ i ∈ S, monomialCoeff g (blockSlice W i)
  have hcoeff_eq : ∀ W : Block (n * m), monomialCoeff (blockCompose f g) W = coeff W := by
    apply monomialCoeff_eq_of_eq_sum (blockCompose f g) coeff
    intro x
    rw [blockCompose_apply, bitVal_eq_sum_monomialCoeff]
    have hexpand : ∀ S : Finset (Fin n),
        monomial ℝ S (fun i ↦ g (unpackBlocks x i)) =
          ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦ ∀ i, i ∉ S → D i = ∅),
            (∏ i ∈ S, monomialCoeff g (D i)) *
              monomial ℝ ((blockSliceEquiv n m).symm D) x := by
      intro S
      have hprod : monomial ℝ S (fun i ↦ g (unpackBlocks x i)) =
          ∏ i : S, ∑ U : Block m, monomialCoeff g U * monomial ℝ U (unpackBlocks x i) := by
        rw [monomial, ← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun i _ ↦ bitVal_eq_sum_monomialCoeff g _
      rw [hprod, Fintype.prod_sum]
      refine Finset.sum_bij (fun D' _ i ↦ if hi : i ∈ S then D' ⟨i, hi⟩ else ∅) ?_ ?_ ?_ ?_
      · intro D' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩
      · intro D₁ _ D₂ _ heq
        funext ⟨i, hi⟩
        have := congrFun heq i
        simpa [hi] using this
      · intro D hD
        refine ⟨fun i ↦ D i.1, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, (Finset.mem_filter.mp hD).2 i hi]
      · intro D' _
        rw [Finset.prod_mul_distrib]
        congr 1
        · rw [← Finset.prod_coe_sort S]
          refine Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
        · let D : Fin n → Block m := fun i ↦ if hi : i ∈ S then D' ⟨i, hi⟩ else ∅
          rw [monomial_apply]
          have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D := by
            rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
          have hiff : (∀ p ∈ (blockSliceEquiv n m).symm D, x p = true) ↔
              ∀ i ∈ S, ∀ j ∈ D i, unpackBlocks x i j = true := by
            constructor
            · intro h i _ j hj
              rw [unpackBlocks_apply]
              apply h (finProdFinEquiv (i, j))
              rw [← mem_blockSlice, hslice]; exact hj
            · intro h p hp
              obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
              have hj : j ∈ D i := by rw [← hslice, mem_blockSlice]; exact hp
              have hiS : i ∈ S := by
                by_contra hnot
                have : D i = ∅ := by simp [D, hnot]
                rw [this] at hj; exact Finset.notMem_empty _ hj
              simpa [unpackBlocks_apply] using h i hiS j hj
          have hprod_lhs : (∏ i : S, monomial ℝ (D' i) (unpackBlocks x i.1)) =
              if ∀ i ∈ S, ∀ j ∈ D i, unpackBlocks x i j = true then 1 else 0 := by
            split_ifs with hall
            · refine Finset.prod_eq_one fun i _ ↦ ?_
              rw [monomial_apply]
              have h1 : ∀ j ∈ D' i, unpackBlocks x i.1 j = true := fun j hj ↦
                hall i.1 i.2 j (by simpa [D, i.2] using hj)
              simpa using h1
            · push Not at hall
              obtain ⟨i, hi, j, hj, hne⟩ := hall
              refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : S)) ?_
              rw [monomial_apply]
              have hnot : ¬∀ j' ∈ D' ⟨i, hi⟩, unpackBlocks x i j' = true := fun h ↦
                hne (h j (by simpa [D, hi] using hj))
              simp [hnot]
          rw [hprod_lhs]
          convert if_congr hiff.symm rfl rfl
    calc ∑ S : Finset (Fin n), monomialCoeff f S * monomial ℝ S (fun i ↦ g (unpackBlocks x i))
        = ∑ S : Finset (Fin n),
            ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦ ∀ i, i ∉ S → D i = ∅),
              (monomialCoeff f S * ∏ i ∈ S, monomialCoeff g (D i)) *
                monomial ℝ ((blockSliceEquiv n m).symm D) x := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [hexpand S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ ↦ by ring
      _ = ∑ S : Finset (Fin n),
            ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ blockOuter W ⊆ S),
              (monomialCoeff f S * ∏ i ∈ S, monomialCoeff g (blockSlice W i)) *
                monomial ℝ W x := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          refine Finset.sum_bij (fun D _ ↦ (blockSliceEquiv n m).symm D) ?_ ?_ ?_ ?_
          · intro D hD
            have hD' := (Finset.mem_filter.mp hD).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
            by_contra hnot
            have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D := by
              rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
            have hne := mem_blockOuter.mp hi
            rw [hslice, hD' i hnot] at hne
            exact Finset.not_nonempty_empty hne
          · intro _ _ _ _ h; exact (blockSliceEquiv n m).symm.injective h
          · intro W hW
            have hsub := (Finset.mem_filter.mp hW).2
            refine ⟨blockSlice W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩, by
              rw [← blockSliceEquiv_apply]; exact (blockSliceEquiv n m).symm_apply_apply W⟩
            by_contra hne
            exact hi (hsub (mem_blockOuter.mpr (Finset.nonempty_iff_ne_empty.mpr hne)))
          · intro D _
            have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D := by
              rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
            rw [hslice]
      _ = ∑ W : Block (n * m), coeff W * monomial ℝ W x := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          dsimp only [coeff]
          rw [Finset.sum_mul, Finset.sum_filter]
  let mkW (T : S₀ → monomialSupport g) : Block (n * m) :=
    (blockSliceEquiv n m).symm fun i ↦ if hi : i ∈ S₀ then (T ⟨i, hi⟩).1 else ∅
  have hmkW_slice : ∀ T (i : Fin n),
      blockSlice (mkW T) i = if hi : i ∈ S₀ then (T ⟨i, hi⟩).1 else ∅ := fun T i ↦ by
    have h1 : blockSlice (mkW T) = fun j ↦ if hj : j ∈ S₀ then (T ⟨j, hj⟩).1 else ∅ := by
      dsimp only [mkW]; rw [← blockSliceEquiv_apply, Equiv.apply_symm_apply]
    exact congrFun h1 i
  have hmkW_outer : ∀ T, blockOuter (mkW T) = S₀ := fun T ↦ by
    ext i
    rw [mem_blockOuter, hmkW_slice]
    split_ifs with hi
    · exact ⟨fun _ ↦ hi, fun _ ↦ (mem_monomialSupport.mp (T ⟨i, hi⟩).2).1⟩
    · exact ⟨fun h ↦ absurd h Finset.not_nonempty_empty, fun h ↦ absurd h hi⟩
  have hmkW_inj : Function.Injective mkW := by
    intro T₁ T₂ heq
    funext ⟨i, hi⟩
    have hs := congrArg (fun W ↦ blockSlice W i) heq
    rw [hmkW_slice, hmkW_slice] at hs
    simp only [hi, ↓reduceDIte] at hs
    exact Subtype.ext hs
  have hmkW_mem : ∀ T, mkW T ∈ monomialSupport (blockCompose f g) := by
    intro T
    rw [mem_monomialSupport]
    refine ⟨?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hS₀ne
      obtain ⟨j₀, hj₀⟩ := (mem_monomialSupport.mp (T ⟨i₀, hi₀⟩).2).1
      refine ⟨finProdFinEquiv (i₀, j₀), ?_⟩
      rw [← mem_blockSlice, hmkW_slice]
      simp only [hi₀, ↓reduceDIte, hj₀]
    · rw [hcoeff_eq]
      dsimp only [coeff]
      rw [hmkW_outer]
      rw [Finset.sum_eq_single S₀]
      · refine mul_ne_zero hS₀nz (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
        rw [hmkW_slice]
        simp only [hi, ↓reduceDIte]
        exact (mem_monomialSupport.mp (T ⟨i, hi⟩).2).2
      · intro S hS hSne
        have hsub : S₀ ⊆ S := (Finset.mem_filter.mp hS).2
        have hlt : QueryComplexity.degree f < S.card := by
          rw [← hS₀card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSne.symm⟩)
        rw [degree_le_iff_monomialCoeff_eq_zero.mp le_rfl S hlt, zero_mul]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl⟩) hnot
  have hcard_dom : Fintype.card (S₀ → monomialSupport g) =
      (sparsity g) ^ (QueryComplexity.degree f) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hS₀card,
      sparsity_eq_card_monomialSupport]
  rw [← hcard_dom, sparsity_eq_card_monomialSupport]
  calc Fintype.card (S₀ → monomialSupport g)
      = (Finset.univ.image mkW).card := by
        rw [Finset.card_image_of_injective _ hmkW_inj, Finset.card_univ]
    _ ≤ (monomialSupport (blockCompose f g)).card :=
        Finset.card_le_card fun W hW ↦ by
          obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hW
          exact hmkW_mem T

/-- Multiplicative form of **Corollary `hsc vs mbslog`** when `2 ≤ spar(f)` and `1 ≤ l`:
`MCC(f^l) ≤ (1 + (log 2)⁻¹) · ratioBound n · mbs(f^l) · log(spar(f^l))`. -/
theorem monotoneCertificate_iterComp_le_const_mul_mbs_mul_log_sparsity {n : ℕ}
    {f : BooleanFunction n} (hspar : 2 ≤ sparsity f) {l : ℕ} (hl : 1 ≤ l) :
    (monotoneCertificate (iterComp f l) : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * ratioBound n *
        (monotoneBlockSensitivity (iterComp f l) : ℝ) *
        Real.log (sparsity (iterComp f l) : ℝ) := by
  have hdeg_pos : 1 ≤ QueryComplexity.degree f := by
    by_contra h0
    have hd0 : QueryComplexity.degree f = 0 := by omega
    have hsp0 : sparsity f = 0 := by
      rw [sparsity_eq_card_monomialSupport, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨hne, hnz⟩ := mem_monomialSupport.mp hS
      exact hnz (degree_le_iff_monomialCoeff_eq_zero.mp (le_of_eq hd0) S
        (Finset.card_pos.mpr hne))
    omega
  have hspar_l : 2 ≤ sparsity (iterComp f l) := by
    induction l with
    | zero => omega
    | succ l ih =>
      cases l with
      | zero => rwa [iterComp_one_eq_reindex, sparsity_reindexFun]
      | succ l =>
        have hprev := ih (Nat.succ_le_succ (Nat.zero_le l))
        rw [iterComp_succ_eq_reindex, sparsity_reindexFun]
        calc 2 ≤ sparsity (iterComp f (l + 1)) := hprev
          _ = (sparsity (iterComp f (l + 1))) ^ 1 := (pow_one _).symm
          _ ≤ (sparsity (iterComp f (l + 1))) ^ (QueryComplexity.degree f) :=
              Nat.pow_le_pow_right (by omega) hdeg_pos
          _ ≤ sparsity (blockCompose f (iterComp f (l + 1))) :=
              sparsity_pow_degree_le_sparsity_blockCompose f _ hdeg_pos
  have h1 := monotoneCertificate_le_const_mul_fmbs_mul_log_sparsity hspar_l
  have h2 := fmbs_iterComp_le_ratioBound_mul_mbs_iterComp f l
  have hlog_nn : 0 ≤ Real.log (sparsity (iterComp f l) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sparsity (iterComp f l)))
  have hc_nn : 0 ≤ 1 + (Real.log 2)⁻¹ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  calc (monotoneCertificate (iterComp f l) : ℝ)
      ≤ (1 + (Real.log 2)⁻¹) * fractionalMonotoneBlockSensitivity (iterComp f l) *
          Real.log (sparsity (iterComp f l) : ℝ) := h1
    _ ≤ (1 + (Real.log 2)⁻¹) *
          (ratioBound n * (monotoneBlockSensitivity (iterComp f l) : ℝ)) *
          Real.log (sparsity (iterComp f l) : ℝ) := by
        gcongr
    _ = (1 + (Real.log 2)⁻¹) * ratioBound n *
          (monotoneBlockSensitivity (iterComp f l) : ℝ) *
          Real.log (sparsity (iterComp f l) : ℝ) := by ring

/-- Counterexample function `OR_2 ∘ AND_m` on `2 * m` variables (Section 3.1):
`spar = 3` and `deg = 2m`, hence `spar((OR_2 ∘ AND_m)^2) ≥ 3^{2m}`, showing that `log(spar)` is
not submultiplicative under composition. -/
def orAndHalf (m : ℕ) : BooleanFunction (2 * m) :=
  blockCompose (orFun 2) (andFun m)

/-- Multilinear coefficients of `AND_m`: `α_{univ} = 1` and `α_S = 0` for `S ≠ univ`. -/
theorem monomialCoeff_andFun (m : ℕ) (S : Finset (Fin m)) :
    monomialCoeff (andFun m) S = if S = Finset.univ then 1 else 0 := by
  classical
  apply monomialCoeff_eq_of_eq_sum (andFun m) (fun U ↦ if U = Finset.univ then 1 else 0)
  intro x
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [↓reduceIte, one_mul, andFun_apply, monomial_apply]
    by_cases hall : ∀ i : Fin m, x i = true
    · simp [hall]
    · simp [hall]
  · intro U _ hU; simp [hU]
  · simp

private lemma orAndHalf_halves {m : ℕ} (hm : 1 ≤ m) :
    let A₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 0
    let A₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 1
    (∀ (i : Fin 2) (j : Fin m), finProdFinEquiv (i, j) ∈ A₀ ↔ i = 0) ∧
    (∀ (i : Fin 2) (j : Fin m), finProdFinEquiv (i, j) ∈ A₁ ↔ i = 1) ∧
    A₀ ≠ A₁ ∧ A₀ ≠ Finset.univ ∧ A₁ ≠ Finset.univ := by
  intro A₀ A₁
  have hfst : ∀ (i : Fin 2) (j : Fin m),
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i := fun i j ↦ by
    rw [Equiv.symm_apply_apply]
  have h0 : ∀ (i : Fin 2) (j : Fin m), finProdFinEquiv (i, j) ∈ A₀ ↔ i = 0 := fun i j ↦ by
    simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, hfst]
  have h1 : ∀ (i : Fin 2) (j : Fin m), finProdFinEquiv (i, j) ∈ A₁ ↔ i = 1 := fun i j ↦ by
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, hfst]
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · intro h
    have hm0 : finProdFinEquiv (0, ⟨0, hm⟩) ∈ A₀ := (h0 0 ⟨0, hm⟩).mpr rfl
    rw [h, h1] at hm0; exact absurd hm0 (by decide)
  · intro h
    have hm1 : finProdFinEquiv (1, ⟨0, hm⟩) ∈ A₀ := by rw [h]; exact Finset.mem_univ _
    exact absurd ((h0 1 ⟨0, hm⟩).mp hm1) (by decide)
  · intro h
    have hm0 : finProdFinEquiv (0, ⟨0, hm⟩) ∈ A₁ := by rw [h]; exact Finset.mem_univ _
    exact absurd ((h1 0 ⟨0, hm⟩).mp hm0) (by decide)

/-- Multilinear coefficients of `orAndHalf m` for `1 ≤ m`. -/
theorem monomialCoeff_orAndHalf {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 * m))) :
    monomialCoeff (orAndHalf m) S =
      if S = Finset.univ.filter (fun p ↦ (finProdFinEquiv.symm p).1 = 0) then 1
      else if S = Finset.univ.filter (fun p ↦ (finProdFinEquiv.symm p).1 = 1) then 1
      else if S = Finset.univ then -1 else 0 := by
  classical
  obtain ⟨hmemA₀, hmemA₁, hA₀_ne_A₁, hA₀_ne_univ, hA₁_ne_univ⟩ := orAndHalf_halves hm
  set A₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 0
  set A₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 1
  let c : Finset (Fin (2 * m)) → ℝ := fun U ↦
    if U = A₀ then 1 else if U = A₁ then 1 else if U = Finset.univ then -1 else 0
  apply monomialCoeff_eq_of_eq_sum (orAndHalf m) c
  intro x
  have hsum : ∑ U : Finset (Fin (2 * m)), c U * monomial ℝ U x =
      monomial ℝ A₀ x + monomial ℝ A₁ x - monomial ℝ Finset.univ x := by
    rw [← Finset.sum_subset (Finset.subset_univ ({A₀, A₁, Finset.univ} : Finset _))]
    · rw [Finset.sum_insert (by simp [hA₀_ne_A₁, hA₀_ne_univ]),
        Finset.sum_insert (by simp [hA₁_ne_univ]), Finset.sum_singleton]
      simp only [c, ↓reduceIte, hA₀_ne_A₁.symm, hA₀_ne_univ.symm, hA₁_ne_univ.symm]
      ring
    · intro U _ hUnot
      have h1 : U ≠ A₀ := fun h ↦ hUnot (by simp [h])
      have h2 : U ≠ A₁ := fun h ↦ hUnot (by simp [h])
      have h3 : U ≠ Finset.univ := fun h ↦ hUnot (by simp [h])
      simp [c, h1, h2, h3]
  rw [hsum, orAndHalf, blockCompose_apply, orFun_apply]
  have h0_iff : (∀ j : Fin m, unpackBlocks x 0 j = true) ↔ ∀ p ∈ A₀, x p = true := by
    constructor
    · intro h p hp
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      have hi : i = 0 := (hmemA₀ i j).mp hp
      subst hi; simpa [unpackBlocks_apply] using h j
    · intro h j; rw [unpackBlocks_apply]; exact h _ ((hmemA₀ 0 j).mpr rfl)
  have h1_iff : (∀ j : Fin m, unpackBlocks x 1 j = true) ↔ ∀ p ∈ A₁, x p = true := by
    constructor
    · intro h p hp
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      have hi : i = 1 := (hmemA₁ i j).mp hp
      subst hi; simpa [unpackBlocks_apply] using h j
    · intro h j; rw [unpackBlocks_apply]; exact h _ ((hmemA₁ 1 j).mpr rfl)
  have hu_iff : ((∀ p ∈ A₀, x p = true) ∧ (∀ p ∈ A₁, x p = true)) ↔
      ∀ p : Fin (2 * m), x p = true := by
    constructor
    · rintro ⟨h0, h1⟩ p
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      fin_cases i
      · exact h0 _ ((hmemA₀ 0 j).mpr rfl)
      · exact h1 _ ((hmemA₁ 1 j).mpr rfl)
    · intro h; exact ⟨fun p _ ↦ h p, fun p _ ↦ h p⟩
  have hex_iff : (∃ i : Fin 2, andFun m (unpackBlocks x i) = true) ↔
      (∀ p ∈ A₀, x p = true) ∨ (∀ p ∈ A₁, x p = true) := by
    constructor
    · rintro ⟨i, hi⟩
      rw [andFun_apply, decide_eq_true_eq] at hi
      fin_cases i
      · exact Or.inl (h0_iff.mp hi)
      · exact Or.inr (h1_iff.mp hi)
    · rintro (h0 | h1)
      · exact ⟨0, by rw [andFun_apply, decide_eq_true_eq]; exact h0_iff.mpr h0⟩
      · exact ⟨1, by rw [andFun_apply, decide_eq_true_eq]; exact h1_iff.mpr h1⟩
  have hm1 : ∀ U : Finset (Fin (2 * m)), (∀ p ∈ U, x p = true) → monomial ℝ U x = 1 :=
    fun U h ↦ by rw [monomial_apply]; simpa using h
  have hm0 : ∀ U : Finset (Fin (2 * m)), (¬∀ p ∈ U, x p = true) → monomial ℝ U x = 0 :=
    fun U h ↦ by rw [monomial_apply]; simpa using h
  by_cases h0 : ∀ p ∈ A₀, x p = true <;> by_cases h1 : ∀ p ∈ A₁, x p = true
  · have hu : ∀ p ∈ (Finset.univ : Finset (Fin (2 * m))), x p = true := fun p _ ↦
      hu_iff.mp ⟨h0, h1⟩ p
    have hex : ∃ i : Fin 2, andFun m (unpackBlocks x i) = true := hex_iff.mpr (Or.inl h0)
    rw [hm1 A₀ h0, hm1 A₁ h1, hm1 Finset.univ hu, decide_eq_true_eq.mpr hex, bitVal_true]; ring
  · have hu : ¬∀ p ∈ (Finset.univ : Finset (Fin (2 * m))), x p = true := fun h ↦
      h1 (hu_iff.mpr fun p ↦ h p (Finset.mem_univ p)).2
    have hex : ∃ i : Fin 2, andFun m (unpackBlocks x i) = true := hex_iff.mpr (Or.inl h0)
    rw [hm1 A₀ h0, hm0 A₁ h1, hm0 Finset.univ hu, decide_eq_true_eq.mpr hex, bitVal_true]; ring
  · have hu : ¬∀ p ∈ (Finset.univ : Finset (Fin (2 * m))), x p = true := fun h ↦
      h0 (hu_iff.mpr fun p ↦ h p (Finset.mem_univ p)).1
    have hex : ∃ i : Fin 2, andFun m (unpackBlocks x i) = true := hex_iff.mpr (Or.inr h1)
    rw [hm0 A₀ h0, hm1 A₁ h1, hm0 Finset.univ hu, decide_eq_true_eq.mpr hex, bitVal_true]; ring
  · have hu : ¬∀ p ∈ (Finset.univ : Finset (Fin (2 * m))), x p = true := fun h ↦
      h0 (hu_iff.mpr fun p ↦ h p (Finset.mem_univ p)).1
    have hex : ¬∃ i : Fin 2, andFun m (unpackBlocks x i) = true := fun h ↦
      (hex_iff.mp h).elim h0 h1
    rw [hm0 A₀ h0, hm0 A₁ h1, hm0 Finset.univ hu, decide_eq_false_iff_not.mpr hex, bitVal_false]
    ring

/-- Sparsity of `orAndHalf m` is `3` for `1 ≤ m`. -/
theorem sparsity_orAndHalf {m : ℕ} (hm : 1 ≤ m) : sparsity (orAndHalf m) = 3 := by
  classical
  obtain ⟨hmemA₀, hmemA₁, hA₀_ne_A₁, hA₀_ne_univ, hA₁_ne_univ⟩ := orAndHalf_halves hm
  set A₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 0
  set A₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 1
  have hcoeff : ∀ S, monomialCoeff (orAndHalf m) S =
      if S = A₀ then 1 else if S = A₁ then 1 else if S = Finset.univ then -1 else 0 :=
    monomialCoeff_orAndHalf hm
  have hsupp : monomialSupport (orAndHalf m) = {A₀, A₁, Finset.univ} := by
    ext S
    rw [mem_monomialSupport, hcoeff S]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hnz⟩
      by_cases h1 : S = A₀
      · exact Or.inl h1
      · by_cases h2 : S = A₁
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : S = Finset.univ
          · exact Or.inr (Or.inr h3)
          · simp only [h1, h2, h3, ↓reduceIte, ne_eq, not_true_eq_false] at hnz
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨finProdFinEquiv (0, ⟨0, hm⟩), (hmemA₀ 0 ⟨0, hm⟩).mpr rfl⟩,
          by simp only [↓reduceIte]; norm_num⟩
      · exact ⟨⟨finProdFinEquiv (1, ⟨0, hm⟩), (hmemA₁ 1 ⟨0, hm⟩).mpr rfl⟩,
          by simp only [hA₀_ne_A₁.symm, ↓reduceIte]; norm_num⟩
      · exact ⟨⟨finProdFinEquiv (0, ⟨0, hm⟩), Finset.mem_univ _⟩,
          by simp only [hA₀_ne_univ.symm, hA₁_ne_univ.symm, ↓reduceIte]; norm_num⟩
  rw [sparsity_eq_card_monomialSupport, hsupp,
    Finset.card_insert_of_notMem (by simp [hA₀_ne_A₁, hA₀_ne_univ]),
    Finset.card_insert_of_notMem (by simp [hA₁_ne_univ]), Finset.card_singleton]

/-- Degree of `orAndHalf m` is `2 * m` for `1 ≤ m`. -/
theorem degree_orAndHalf {m : ℕ} (hm : 1 ≤ m) :
    QueryComplexity.degree (orAndHalf m) = 2 * m := by
  classical
  refine le_antisymm ?_ ?_
  · rw [degree_le_iff_monomialCoeff_eq_zero]
    intro S hS
    have hle : S.card ≤ 2 * m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
    omega
  · obtain ⟨_, _, _, hA₀_ne_u, hA₁_ne_u⟩ := orAndHalf_halves hm
    set A₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 0
    set A₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun p ↦ (finProdFinEquiv.symm p).1 = 1
    have hnz : monomialCoeff (orAndHalf m) Finset.univ ≠ 0 := by
      have hc : monomialCoeff (orAndHalf m) Finset.univ =
          if Finset.univ = A₀ then (1 : ℝ) else if Finset.univ = A₁ then 1 else
            if (Finset.univ : Finset (Fin (2 * m))) = Finset.univ then -1 else 0 :=
        monomialCoeff_orAndHalf hm Finset.univ
      rw [hc]
      simp only [hA₀_ne_u.symm, hA₁_ne_u.symm, ↓reduceIte]
      norm_num
    simpa using card_le_degree_of_monomialCoeff_ne_zero hnz

/-- **Section 3.1 Counterexample** (`arXiv:2406.07859`, Section 3.1):
`orAndHalf m` has `spar = 3`, while `spar((orAndHalf m)^2) ≥ 3^{2m}`. -/
theorem sparsity_iterComp_two_orAndHalf_ge {m : ℕ} (hm : 1 ≤ m) :
    3 ^ (2 * m) ≤ sparsity (iterComp (orAndHalf m) 2) := by
  obtain ⟨e, he⟩ := exists_equiv_iterComp_add (orAndHalf m) 1 1
  have h2 : iterComp (orAndHalf m) 2 =
      reindexFun e (blockCompose (iterComp (orAndHalf m) 1) (iterComp (orAndHalf m) 1)) := he
  rw [h2, sparsity_reindexFun]
  have h1 : sparsity (iterComp (orAndHalf m) 1) = 3 := by
    rw [iterComp_one_eq_reindex, sparsity_reindexFun]
    exact sparsity_orAndHalf hm
  have hdeg : QueryComplexity.degree (iterComp (orAndHalf m) 1) = 2 * m := by
    have heq := iterComp_one_eq_reindex (orAndHalf m)
    rw [heq]
    refine le_antisymm ?_ ?_
    · rw [degree_le_iff_monomialCoeff_eq_zero]
      intro S hS
      rw [monomialCoeff_reindexFun]
      exact degree_le_iff_monomialCoeff_eq_zero.mp (le_of_eq (degree_orAndHalf hm)) _
        (by simpa using hS)
    · have hnz : monomialCoeff (reindexFun (finCongr (pow_one (2 * m))) (orAndHalf m))
          Finset.univ ≠ 0 := by
        rw [monomialCoeff_reindexFun]
        have hmap : Finset.univ.map (finCongr (pow_one (2 * m))).toEmbedding = Finset.univ := by
          ext i; simp
        rw [hmap]
        have hpos : 0 < QueryComplexity.degree (orAndHalf m) := by rw [degree_orAndHalf hm]; omega
        obtain ⟨S, hSc, hSnz⟩ := exists_card_eq_degree_monomialCoeff_ne_zero hpos
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
          rw [hSc, degree_orAndHalf hm, Fintype.card_fin])
        exact hSu ▸ hSnz
      simpa using card_le_degree_of_monomialCoeff_ne_zero hnz
  calc 3 ^ (2 * m) = (sparsity (iterComp (orAndHalf m) 1)) ^
          (QueryComplexity.degree (iterComp (orAndHalf m) 1)) := by rw [h1, hdeg]
    _ ≤ sparsity (blockCompose (iterComp (orAndHalf m) 1) (iterComp (orAndHalf m) 1)) :=
        sparsity_pow_degree_le_sparsity_blockCompose _ _ (by rw [hdeg]; omega)

end Papers.arxiv_2406_07859
