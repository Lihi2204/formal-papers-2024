module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.HSBuildMPC

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Longest Common Subsequence and Semi-Local LCS in `O(log n)` MPC Rounds

This module composes the `O_δ(1)`-round distributed Hunt–Szymanski reduction (`hsBuildProto`) with
the `O_δ(log n)`-round LIS binary merge-tree protocol (`lisTreeCoreProto`) at parameter
`δ' = (1 + δ) / 2` and scale `N = (max 2 n) ^ 2` to prove the two LCS corollaries
(`\label{cor:main_semilocal_lcs}`, `\label{cor:main_lcs}`, `main.tex:238-241, 252-255`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`), wired directly to `Cslib.Algorithms.Lean.EditDistance.lcsLength`.

## Main definitions

- `lcsConstRounds`, `lcsConstSpace`, `lcsWordCoeff`: `O_δ(1)` scaling constants at
  `δ' = (1 + δ) / 2`.

## Main results

- `cor_main_semilocal_lcs`: formalization of `\label{cor:main_semilocal_lcs}` (`main.tex:252-255`).
- `cor_main_lcs`: formalization of `\label{cor:main_lcs}` (`main.tex:238-241`).
-/

public section

namespace Papers.arxiv_2404_13486

section LCSScalingHelpers

private lemma lcs_rpow_machine_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    let N₁ := max 1 n
    let N₂ := max 2 n
    ⌈((N₂ ^ 2 : ℕ) : ℝ) ^ ((1 + δ) / 2)⌉₊ ≤ 4 * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ := by
  intro N₁ N₂
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
  have hN2_nonneg : (0 : ℝ) ≤ (N₂ : ℝ) := by positivity
  have hN2_le : (N₂ : ℝ) ≤ 2 * (N₁ : ℝ) := by exact_mod_cast (show N₂ ≤ 2 * N₁ by omega)
  have h1d_nonneg : (0 : ℝ) ≤ 1 + δ := by linarith
  have hpow : ((N₂ ^ 2 : ℕ) : ℝ) ^ ((1 + δ) / 2) = (N₂ : ℝ) ^ (1 + δ) := by
    push_cast
    rw [← Real.rpow_natCast (N₂ : ℝ) 2, ← Real.rpow_mul hN2_nonneg]
    congr 1; push_cast; ring
  have h2pow : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hle : ((N₂ ^ 2 : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ (4 * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ : ℕ) := by
    rw [hpow]
    calc (N₂ : ℝ) ^ (1 + δ) ≤ (2 * (N₁ : ℝ)) ^ (1 + δ) :=
          Real.rpow_le_rpow hN2_nonneg hN2_le h1d_nonneg
      _ = (2 : ℝ) ^ (1 + δ) * (N₁ : ℝ) ^ (1 + δ) :=
          Real.mul_rpow (by norm_num) (le_of_lt hN1_pos)
      _ ≤ 4 * (N₁ : ℝ) ^ (1 + δ) := by
          have hpos : (0 : ℝ) ≤ (N₁ : ℝ) ^ (1 + δ) := Real.rpow_nonneg (le_of_lt hN1_pos) _
          nlinarith
      _ ≤ 4 * (⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ : ℝ) := by
          have := Nat.le_ceil ((N₁ : ℝ) ^ (1 + δ)); linarith
      _ = (4 * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ : ℕ) := by push_cast; ring
  exact Nat.ceil_le.mpr hle

private lemma lcs_rpow_space_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    let N₁ := max 1 n
    let N₂ := max 2 n
    ⌈((N₂ ^ 2 : ℕ) : ℝ) ^ (1 - (1 + δ) / 2)⌉₊ ≤ 2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ := by
  intro N₁ N₂
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
  have hN2_nonneg : (0 : ℝ) ≤ (N₂ : ℝ) := by positivity
  have hN2_le : (N₂ : ℝ) ≤ 2 * (N₁ : ℝ) := by exact_mod_cast (show N₂ ≤ 2 * N₁ by omega)
  have h1d_nonneg : (0 : ℝ) ≤ 1 - δ := by linarith
  have hpow : ((N₂ ^ 2 : ℕ) : ℝ) ^ (1 - (1 + δ) / 2) = (N₂ : ℝ) ^ (1 - δ) := by
    push_cast
    rw [← Real.rpow_natCast (N₂ : ℝ) 2, ← Real.rpow_mul hN2_nonneg]
    congr 1; push_cast; ring
  have h2pow : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := by norm_num
  have hle : ((N₂ ^ 2 : ℕ) : ℝ) ^ (1 - (1 + δ) / 2) ≤ (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ : ℕ) := by
    rw [hpow]
    calc (N₂ : ℝ) ^ (1 - δ) ≤ (2 * (N₁ : ℝ)) ^ (1 - δ) :=
          Real.rpow_le_rpow hN2_nonneg hN2_le h1d_nonneg
      _ = (2 : ℝ) ^ (1 - δ) * (N₁ : ℝ) ^ (1 - δ) :=
          Real.mul_rpow (by norm_num) (le_of_lt hN1_pos)
      _ ≤ 2 * (N₁ : ℝ) ^ (1 - δ) := by
          have hpos : (0 : ℝ) ≤ (N₁ : ℝ) ^ (1 - δ) := Real.rpow_nonneg (le_of_lt hN1_pos) _
          nlinarith
      _ ≤ 2 * (⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ : ℝ) := by
          have := Nat.le_ceil ((N₁ : ℝ) ^ (1 - δ)); linarith
      _ = (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ : ℕ) := by push_cast; ring
  exact Nat.ceil_le.mpr hle

private lemma lcs_log_bound (n : ℕ) :
    Nat.log 2 ((max 2 n) ^ 2 + 2) + 1 ≤ 4 * (Nat.log 2 (max 1 n + 2) + 1) := by
  let N₁ := max 1 n
  let N₂ := max 2 n
  let l₁ := Nat.log 2 (N₁ + 2) + 1
  have hl1_ge : 2 ≤ l₁ := by
    have h1 : 2 ^ 1 ≤ N₁ + 2 := by dsimp only [N₁]; omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (show 1 < 2 by decide)] at h2
    dsimp only [l₁]; omega
  have hlt1 : N₁ + 2 < 2 ^ l₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N₁ + 2)
  have hN2_le : N₂ ≤ 2 * N₁ := by dsimp only [N₁, N₂]; omega
  have hlt_sq : N₂ ^ 2 + 2 < 2 ^ (2 * l₁ + 2) := by
    have h1 : N₂ ^ 2 + 2 ≤ 4 * (N₁ + 2) ^ 2 := by nlinarith
    have h2 : (N₁ + 2) ^ 2 < (2 ^ l₁) ^ 2 := by nlinarith
    have h3 : 4 * (2 ^ l₁) ^ 2 = 2 ^ (2 * l₁ + 2) := by
      rw [← pow_mul, mul_comm l₁ 2, pow_add]; ring
    omega
  have hlog : Nat.log 2 (N₂ ^ 2 + 2) < 2 * l₁ + 2 :=
    Nat.log_lt_of_lt_pow (by omega) hlt_sq
  dsimp only [N₁, N₂, l₁] at hlog hl1_ge ⊢
  omega

/-- `O_δ(1)` round multiplier for `cor_main_semilocal_lcs` and `cor_main_lcs`. -/
noncomputable def lcsConstRounds (δ : ℝ) : ℕ :=
  let δ' := (1 + δ) / 2
  let D := scaleDepthBound δ'
  let L := D + 1
  4 * (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20)

/-- `O_δ(1)` local-space coefficient for `cor_main_semilocal_lcs` and `cor_main_lcs`. -/
noncomputable def lcsConstSpace (δ : ℝ) : ℕ :=
  let δ' := (1 + δ) / 2
  let N0' := scaleSmallBound δ'
  2 * (3 * lisConstSpace δ' + 20 * max 2 N0')

/-- `O_δ(1)` word-width coefficient for `cor_main_semilocal_lcs` and `cor_main_lcs`. -/
noncomputable def lcsWordCoeff (δ : ℝ) : ℕ :=
  4 * lisWordCoeff ((1 + δ) / 2)

end LCSScalingHelpers

section MainLCSCorollaries

/-- **Semi-Local Longest Common Subsequence in `O(log n)` MPC Rounds**
(`\label{cor:main_semilocal_lcs}`, `main.tex:252-255`):
for every constant `0 < δ < 1`, there exist constants `C_r, C_m, C_s, C_w` (`1 ≤ C_w`) such that
for every sequence length `n` (setting `N₁ = max 1 n`) and every word bit-width
`w ≥ C_w * (Nat.log 2 (N₁ + 2) + 1)` (in particular `w = Θ_δ(log N₁)` bits, guaranteeing
`n ^ 2 + 2 < 2 ^ w`), there is a deterministic `R`-round MPC protocol on
`m ≤ C_m * ⌈N₁ ^ (1 + δ)⌉₊` machines, `s ≤ C_s * ⌈N₁ ^ (1 - δ)⌉₊` local space (`O_δ(N₁^2)` total
space), and `R ≤ C_r * (Nat.log 2 (N₁ + 2) + 1)` rounds that, given any two distributed sequences
`A, B : Fin n → Fin (2 ^ w)` encoded as `packPair w (distArray b A u) (distArray b B u)`,
outputs the implicit subunit-Monge semi-local LCS matrix `M = intervalLISMat (tieBreakRank
(hsPad w A B)) 0 (n ^ 2) _` (`subPermDistWords b w M`) paired with the distributed prefix-offset
table `matchPrefixCount A B`, determining `Cslib.Algorithms.Lean.EditDistance.lcsLength` between
`A` and every subsegment `B[l..r)` simultaneously. -/
theorem cor_main_semilocal_lcs (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_r C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n : ℕ),
      let N₁ := max 1 n
      ∀ (w : ℕ), C_w * (Nat.log 2 (N₁ + 2) + 1) ≤ w →
        ∃ (m b s R : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ n ^ 2 ≤ m * b ∧ n + 1 ≤ m * b ∧
          R ≤ C_r * (Nat.log 2 (N₁ + 2) + 1) ∧
          m ≤ C_m * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ ∧
          s ≤ C_s * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ (A B : Fin n → Fin (2 ^ w)),
            let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
              packPair w (distArray b A u) (distArray b B u)
            let M := intervalLISMat (tieBreakRank (hsPad w A B)) 0 (n ^ 2) (by omega)
            (∀ u : Fin m, P.run init R u =
              packPair w (subPermDistWords b w M u)
                (distArray b
                  (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u)) ∧
            P.RespectsSpace init R s ∧
            (∀ l r : Fin (n + 1), l ≤ r →
              let l' : Fin (n ^ 2 + 1) := ⟨matchPrefixCount A B l.val,
                Nat.lt_succ_of_le (matchPrefixCount_le_sq A B l.val)⟩
              let r' : Fin (n ^ 2 + 1) := ⟨matchPrefixCount A B r.val,
                Nat.lt_succ_of_le (matchPrefixCount_le_sq A B r.val)⟩
              distMatrix (M.toMatrix : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ) l' r' +
                Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A)
                  (((List.ofFn B).drop l.val).take (r.val - l.val)) = r'.val - l'.val) := by
  let δ' : ℝ := (1 + δ) / 2
  have hδ'0 : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'1 : δ' < 1 := by dsimp only [δ']; linarith
  refine ⟨lcsConstRounds δ, 8, lcsConstSpace δ, lcsWordCoeff δ,
    by dsimp only [lcsWordCoeff]; rw [lisWordCoeff_eq]; omega, fun n ↦ ?_⟩
  intro N₁ w hw
  let N₂ := max 2 n
  let N := N₂ ^ 2
  have hN : 1 ≤ N := by dsimp only [N, N₂]; nlinarith [le_max_left 2 n]
  have hn2_N : n ^ 2 ≤ N := Nat.pow_le_pow_left (le_max_right 2 n) 2
  have hn1_N : n + 1 ≤ N := by
    have h2 : 2 ≤ N₂ := le_max_left 2 n
    have hn : n ≤ N₂ := le_max_right 2 n
    dsimp only [N]; nlinarith
  let sch := chooseScaleSchedule δ' hδ'0 hδ'1 N hN
  have hspec := chooseScaleSchedule_spec hδ'0 hδ'1 hN
  let D := scaleDepthBound δ'
  let N0' := scaleSmallBound δ'
  let L := D + 1
  let T := sch.cs.length + 16
  let K := Nat.log 2 (N + 2) + 1
  have hK_ge : 1 ≤ K := by dsimp only [K]; omega
  have hK_pow : n ^ 2 ≤ 2 ^ K := le_trans (by omega : n ^ 2 ≤ N + 2)
    (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)))
  have hw_lis : lisWordCoeff δ' * K ≤ w := by
    have hlog := lcs_log_bound n
    have h1 : lisWordCoeff δ' * K ≤ lcsWordCoeff δ * (Nat.log 2 (N₁ + 2) + 1) := by
      dsimp only [K, lcsWordCoeff, N, N₂, N₁, δ']
      calc lisWordCoeff ((1 + δ) / 2) * (Nat.log 2 (max 2 n ^ 2 + 2) + 1)
          ≤ lisWordCoeff ((1 + δ) / 2) * (4 * (Nat.log 2 (max 1 n + 2) + 1)) :=
              Nat.mul_le_mul_left _ hlog
        _ = 4 * lisWordCoeff ((1 + δ) / 2) * (Nat.log 2 (max 1 n + 2) + 1) := by ring
    exact le_trans h1 hw
  have hw_unit : unitMongeWordCoeff δ' * K ≤ w :=
    le_trans (Nat.mul_le_mul_right K (by rw [lisWordCoeff_eq]; omega)) hw_lis
  have h2w_mono : 2 ^ (lisWordCoeff δ' * K) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw_lis
  have hcap := unitMongeSchedule_word_capacity hδ'0 hδ'1 hN hw_unit
  have hsb := lisTreeSchedule_bounds hδ'0 hδ'1 hN
  have hlen_le : sch.cs.length ≤ D := hspec.1
  let hcs2 : ∀ c ∈ sch.cs, 2 ≤ c := fun c hc ↦ (sch.hcs c hc).1
  let hcs1 : ∀ c ∈ sch.cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  have hcs2b : ∀ c ∈ sch.cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * sch.b := fun c hc ↦ by
    have hne : sch.cs ≠ [] := fun hnil ↦ by rw [hnil] at hc; cases hc
    rcases sch.hgrid hne with ⟨hbEq, hqG, _⟩
    rcases sch.hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ sch.G := by
      rw [sch.hG]
      calc c ^ 2 ≤ sch.H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ sch.H ^ 10 := Nat.pow_le_pow_right (by have := sch.hH; omega) (by omega)
    have hG_le : sch.G ≤ sch.b := by rw [hbEq]; exact Nat.le_mul_of_pos_left sch.G hqG
    omega
  let rHS := hsBuildRounds L sch.cs.length
  let rCore := lisTreeCoreRounds L T sch.cs.length K
  let rExt := extractSemilocalLISRounds sch.cs.length
  let pHS := hsBuildProto n sch.b sch.H L w sch.cs hcs1
  let pCore :=
    (lisTreeCoreProto (n ^ 2) sch.H sch.G sch.qG sch.b T sch.H L w K sch.cs hcs2).withSaved rCore
  let pDrop : MPCProtocol sch.cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (topW, rest) := unpackPair mem
    let (_, prefW) := unpackPair rest
    packPair w topW prefW
  let pExt := (extractSemilocalLISProto (n ^ 2) sch.b w sch.cs hcs1).withSaved rExt
  let P := pHS.seq rHS (pCore.seq (rCore + 2) (pDrop.seq 1 pExt))
  let R := rHS + ((rCore + 2) + (1 + (rExt + 2)))
  let S_core := lisTreeCoreSpace sch.H L sch.b sch.cs.length
  let S_lcs := 3 * S_core + 20 * sch.b
  have hm_le : sch.cs.prod ≤ 8 * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ := by
    have h1 := hspec.2.1
    have h2 := lcs_rpow_machine_bound hδ0 hδ1 n
    dsimp only [sch, N, N₂, N₁, δ'] at h1 h2 ⊢; omega
  have hS_le : S_lcs ≤ lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ := by
    have h1 := hsb.1
    have h2 := hspec.2.2.1
    have h3 := lcs_rpow_space_bound hδ0 hδ1 n
    have hExpand : lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ =
        (3 * lisConstSpace δ' + 20 * max 2 N0') * (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊) := by
      dsimp only [lcsConstSpace, δ', N0']; ring
    have hstep : 3 * S_core + 20 * sch.b ≤
        (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ := by
      have h3' : (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ =
          3 * (lisConstSpace δ' * ⌈(N : ℝ) ^ (1 - δ')⌉₊) +
          20 * (max 2 N0' * ⌈(N : ℝ) ^ (1 - δ')⌉₊) := by ring
      dsimp only [S_core, sch, D, L, N0'] at h1 h2 h3' ⊢; omega
    have hmul : (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ ≤
        (3 * lisConstSpace δ' + 20 * max 2 N0') * (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊) :=
      Nat.mul_le_mul_left _ h3
    dsimp only [S_lcs]; omega
  have hR_le : R ≤ lcsConstRounds δ * (Nat.log 2 (N₁ + 2) + 1) := by
    have hlog := lcs_log_bound n
    have hcs_mono := colSortRounds_mono hlen_le
    have hu_mono := unitMongeRecRounds_mono (L₁ := L) (L₂ := L) (T₁ := T) (T₂ := D + 16)
      le_rfl (by dsimp only [T]; omega) hlen_le
    have hhs_le : rHS ≤ hsBuildRounds L D := by
      dsimp only [rHS]
      simp only [hsBuildRounds_eq, hsGridBitRounds_eq, hsCompactRounds_eq]; omega
    have hstep_le : lisTreeStepRounds L T sch.cs.length ≤ lisTreeStepRounds L (D + 16) D := by
      simp only [lisTreeStepRounds_eq, lisTreeRelabelRounds_eq, batchedBlockBoxdotRounds_eq]; omega
    have hcore_ext : rCore + rExt ≤ lisConstRounds δ' * K := by
      have hmul := Nat.mul_le_mul_left K hstep_le
      have hinit_le : tieBreakInitRounds sch.cs.length ≤ tieBreakInitRounds D := by
        simp only [tieBreakInitRounds_eq]; omega
      have hext_le : rExt ≤ max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) := by
        refine le_trans ?_ (le_max_left ..)
        dsimp only [rExt]; simp only [extractSemilocalLISRounds_eq]; omega
      have hdist : lisConstRounds δ' * K =
          tieBreakInitRounds D * K + lisTreeStepRounds L (D + 16) D * K +
            max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K := by
        rw [lisConstRounds_eq]; dsimp only [D, L]; ring
      have h1' : tieBreakInitRounds D ≤ tieBreakInitRounds D * K := Nat.le_mul_of_pos_right _ hK_ge
      have h2' : max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) ≤
          max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K :=
        Nat.le_mul_of_pos_right _ hK_ge
      have hcomm : K * lisTreeStepRounds L (D + 16) D =
          lisTreeStepRounds L (D + 16) D * K := mul_comm ..
      dsimp only [rCore]; simp only [lisTreeCoreRounds_eq]; omega
    have hR_K : R ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K := by
      have hdist : (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K =
          hsBuildRounds L D * K + lisConstRounds δ' * K + (4 * L + 20) * K := by ring
      have h1' : hsBuildRounds L D ≤ hsBuildRounds L D * K := Nat.le_mul_of_pos_right _ hK_ge
      have h2' : 4 * L + 20 ≤ (4 * L + 20) * K := Nat.le_mul_of_pos_right _ hK_ge
      dsimp only [R]; omega
    calc R ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K := hR_K
      _ ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) *
            (4 * (Nat.log 2 (N₁ + 2) + 1)) := Nat.mul_le_mul_left _ hlog
      _ = lcsConstRounds δ * (Nat.log 2 (N₁ + 2) + 1) := by
            dsimp only [lcsConstRounds, δ', D, L]; ring
  refine ⟨sch.cs.prod, sch.b, lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊, R, P,
    sch.prod_pos, sch.hb, le_trans hn2_N sch.hnm, le_trans hn1_N sch.hnm,
    hR_le, hm_le, le_rfl, fun A B ↦ ?_⟩
  intro init M
  have hhs_le_core : hsBuildSpace sch.H L sch.b ≤ S_core := by
    dsimp only [S_core]
    simp only [hsBuildSpace_eq, lisTreeCoreSpace_eq, lisTreeStepSpace_eq,
      batchedBlockBoxdotSpace_eq, batchedExtSpace_eq, segBitScanSpace_eq, blockBoundsSpace_eq,
      lisTreeRelabelSpace_eq]; omega
  have hS_core_w : S_core < 2 ^ w := lt_of_lt_of_le hsb.2.2.2.1 h2w_mono
  have h10S_w : 10 * S_core + 100 * sch.b < 2 ^ w := lt_of_lt_of_le hsb.2.2.2.2 h2w_mono
  have hhs_w : hsBuildSpace sch.H L sch.b < 2 ^ w := lt_of_le_of_lt hhs_le_core hS_core_w
  have hn2_w : n ^ 2 + 2 < 2 ^ w := by
    have hnm := sch.hnm; have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at hnm hcap_mb ⊢; omega
  have h2b_w : 2 * sch.b < 2 ^ w := by
    have : 2 * sch.b ≤ 2 * (sch.cs.prod * sch.b) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left sch.b sch.prod_pos)
    have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at this hcap_mb ⊢; omega
  have hmL : sch.cs.prod ≤ sch.H ^ L :=
    le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _)))
  have hhs := hsBuild_correct_and_space sch.hb (by have := sch.hH; omega) (by omega)
    sch.cs hcs2b hmL (le_trans hn2_N sch.hnm) (le_trans hn1_N sch.hnm)
    (by have := hcap.1; omega) hcap.2.1 hcap.2.2.1 hhs_w hn2_w A B
  let prefW : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    distArray sch.b (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u
  let saved1 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    packPair w [encodeNatWord w (matchPrefixCount A B n)] (prefW u)
  have hsaved1_len : ∀ u, (saved1 u).length ≤ sch.b + 2 := fun u ↦ by
    dsimp only [saved1, prefW]; rw [packPair_length, List.length_singleton]
    have := distArray_length_le sch.hb
      (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u
    omega
  have hcore := lisTreeCore_correct_and_space sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by omega) sch.cs sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans hn2_N sch.hnm) hmL hK_pow hcap.2.2.2.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.1
    hcap.2.2.2.1 hcap.2.2.2.2.1 hS_core_w (hsPad w A B)
  have hpCore_res := MPCProtocol.withSaved_run_and_space (by have := hcap.1; omega)
    hS_core_w hcore.2 hsaved1_len
  let topW : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    (distArray sch.b (topLISVec w M) u).flatMap WVec.toList
  have htop_len : ∀ u, (topW u).length ≤ 3 * sch.b := fun u ↦ by
    dsimp only [topW]; rw [length_flatMap_wvec]
    have := distArray_length_le sch.hb (topLISVec w M) u; omega
  let st1 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    packPair w (distArray sch.b (hsPad w A B) u) (saved1 u)
  let st2 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦ packPair w (topW u) (saved1 u)
  let st3 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦ packPair w (topW u) (prefW u)
  have hpHS_run : pHS.run init rHS = st1 := funext hhs.1
  have hpCore_run : pCore.run st1 (rCore + 2) = st2 := funext fun u ↦ by
    have h := hpCore_res.1 u; rw [hcore.1 u] at h; exact h
  have hpDrop_run : pDrop.run st2 1 = st3 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2, st3, saved1]
    have hlt1 : (topW u).length < 2 ^ w := by have := htop_len u; omega
    have hlt2 :
        ([encodeNatWord w (matchPrefixCount A B n)] : List (Fin (2 ^ w))).length < 2 ^ w := by
      have := hcap.1; rw [List.length_singleton]; omega
    rw [unpackPair_packPair hlt1, unpackPair_packPair hlt2]
  have hpDrop_sp : pDrop.RespectsSpace st2 1 S_lcs :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2, S_lcs]; rw [packPair_length]
        have := htop_len u; have := hsaved1_len u; have := sch.hb; omega)
      (fun u ↦ by
        have h' := congrFun hpDrop_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3, prefW, S_lcs]; rw [packPair_length]
        have := htop_len u; have := sch.hb
        have := distArray_length_le sch.hb
          (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u
        omega)
  have hext := extractSemilocalLIS_correct_and_space sch.hb sch.cs hcs2b
    (le_trans hn2_N sch.hnm) (by have := hcap.1; omega) h2b_w (by omega) M
  have hpExt_res := MPCProtocol.withSaved_run_and_space (by have := hcap.1; omega)
    (lt_of_le_of_lt hsb.2.2.1 hS_core_w) hext.2
    (distArray_length_le sch.hb
      (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)))
  refine ⟨fun u ↦ ?_, ?_, fun l r hlr ↦ ?_⟩
  · dsimp only [P, R]
    rw [MPCProtocol.run_seq, hpHS_run, MPCProtocol.run_seq, hpCore_run,
      MPCProtocol.run_seq, hpDrop_run]
    have h := hpExt_res.1 u; rw [hext.1 u] at h; exact h
  · refine MPCProtocol.respectsSpace_mono ?_ hS_le
    dsimp only [P, R]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hhs.2 (by dsimp only [S_lcs]; omega)) ?_
    rw [hpHS_run]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hpCore_res.2
        (by have := sch.hb; dsimp only [S_lcs]; omega)) ?_
    rw [hpCore_run]
    refine MPCProtocol.respectsSpace_seq hpDrop_sp ?_
    rw [hpDrop_run]
    exact MPCProtocol.respectsSpace_mono hpExt_res.2
      (by have := hsb.2.2.1; have := sch.hb; dsimp only [S_lcs, S_core, sch, D, L] at *; omega)
  · have hn1_w : n + 1 < 2 ^ w := by
      have : n ≤ n ^ 2 ∨ n = 0 := by cases n with | zero => right; rfl | succ k => left; nlinarith
      omega
    exact semilocal_lcs_distMatrix_hsPad hn1_w A B l r hlr

/-- **Longest Common Subsequence in `O(log n)` MPC Rounds**
(`\label{cor:main_lcs}`, `main.tex:238-241`):
for every constant `0 < δ < 1`, there exist constants `C_r, C_m, C_s, C_w` (`1 ≤ C_w`) such that
for every sequence length `n` (setting `N₁ = max 1 n`) and every word bit-width
`w ≥ C_w * (Nat.log 2 (N₁ + 2) + 1)` (in particular `w = Θ_δ(log N₁)` bits, guaranteeing
`n ^ 2 + 2 < 2 ^ w`), there is a deterministic `R`-round MPC protocol on
`m ≤ C_m * ⌈N₁ ^ (1 + δ)⌉₊` machines, `s ≤ C_s * ⌈N₁ ^ (1 - δ)⌉₊` local space (`O_δ(N₁^2)` total
space), and `R ≤ C_r * (Nat.log 2 (N₁ + 2) + 1)` rounds computing the exact length
`Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B)` (broadcast to every
machine) from any two distributed sequences `A, B : Fin n → Fin (2 ^ w)` encoded as
`packPair w (distArray b A u) (distArray b B u)`. -/
theorem cor_main_lcs (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_r C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n : ℕ),
      let N₁ := max 1 n
      ∀ (w : ℕ), C_w * (Nat.log 2 (N₁ + 2) + 1) ≤ w →
        ∃ (m b s R : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ n ^ 2 ≤ m * b ∧ n + 1 ≤ m * b ∧
          R ≤ C_r * (Nat.log 2 (N₁ + 2) + 1) ∧
          m ≤ C_m * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ ∧
          s ≤ C_s * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ (A B : Fin n → Fin (2 ^ w)),
            let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
              packPair w (distArray b A u) (distArray b B u)
            (∀ u : Fin m, P.run init R u =
              [encodeNatWord w
                (Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B))]) ∧
            P.RespectsSpace init R s := by
  let δ' : ℝ := (1 + δ) / 2
  have hδ'0 : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'1 : δ' < 1 := by dsimp only [δ']; linarith
  refine ⟨lcsConstRounds δ, 8, lcsConstSpace δ, lcsWordCoeff δ,
    by dsimp only [lcsWordCoeff]; rw [lisWordCoeff_eq]; omega, fun n ↦ ?_⟩
  intro N₁ w hw
  let N₂ := max 2 n
  let N := N₂ ^ 2
  have hN : 1 ≤ N := by dsimp only [N, N₂]; nlinarith [le_max_left 2 n]
  have hn2_N : n ^ 2 ≤ N := Nat.pow_le_pow_left (le_max_right 2 n) 2
  have hn1_N : n + 1 ≤ N := by
    have h2 : 2 ≤ N₂ := le_max_left 2 n
    have hn : n ≤ N₂ := le_max_right 2 n
    dsimp only [N]; nlinarith
  let sch := chooseScaleSchedule δ' hδ'0 hδ'1 N hN
  have hspec := chooseScaleSchedule_spec hδ'0 hδ'1 hN
  let D := scaleDepthBound δ'
  let N0' := scaleSmallBound δ'
  let L := D + 1
  let T := sch.cs.length + 16
  let K := Nat.log 2 (N + 2) + 1
  let z := encodeNatWord w 0
  have hK_ge : 1 ≤ K := by dsimp only [K]; omega
  have hK_pow : n ^ 2 ≤ 2 ^ K := le_trans (by omega : n ^ 2 ≤ N + 2)
    (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)))
  have hw_lis : lisWordCoeff δ' * K ≤ w := by
    have hlog := lcs_log_bound n
    have h1 : lisWordCoeff δ' * K ≤ lcsWordCoeff δ * (Nat.log 2 (N₁ + 2) + 1) := by
      dsimp only [K, lcsWordCoeff, N, N₂, N₁, δ']
      calc lisWordCoeff ((1 + δ) / 2) * (Nat.log 2 (max 2 n ^ 2 + 2) + 1)
          ≤ lisWordCoeff ((1 + δ) / 2) * (4 * (Nat.log 2 (max 1 n + 2) + 1)) :=
              Nat.mul_le_mul_left _ hlog
        _ = 4 * lisWordCoeff ((1 + δ) / 2) * (Nat.log 2 (max 1 n + 2) + 1) := by ring
    exact le_trans h1 hw
  have hw_unit : unitMongeWordCoeff δ' * K ≤ w :=
    le_trans (Nat.mul_le_mul_right K (by rw [lisWordCoeff_eq]; omega)) hw_lis
  have h2w_mono : 2 ^ (lisWordCoeff δ' * K) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw_lis
  have hcap := unitMongeSchedule_word_capacity hδ'0 hδ'1 hN hw_unit
  have hsb := lisTreeSchedule_bounds hδ'0 hδ'1 hN
  have hlen_le : sch.cs.length ≤ D := hspec.1
  let hcs2 : ∀ c ∈ sch.cs, 2 ≤ c := fun c hc ↦ (sch.hcs c hc).1
  let hcs1 : ∀ c ∈ sch.cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  have hcs2b : ∀ c ∈ sch.cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * sch.b := fun c hc ↦ by
    have hne : sch.cs ≠ [] := fun hnil ↦ by rw [hnil] at hc; cases hc
    rcases sch.hgrid hne with ⟨hbEq, hqG, _⟩
    rcases sch.hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ sch.G := by
      rw [sch.hG]
      calc c ^ 2 ≤ sch.H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ sch.H ^ 10 := Nat.pow_le_pow_right (by have := sch.hH; omega) (by omega)
    have hG_le : sch.G ≤ sch.b := by rw [hbEq]; exact Nat.le_mul_of_pos_left sch.G hqG
    omega
  let rHS := hsBuildRounds L sch.cs.length
  let rCore := lisTreeCoreRounds L T sch.cs.length K
  let pHS := hsBuildProto n sch.b sch.H L w sch.cs hcs1
  let pCore :=
    (lisTreeCoreProto (n ^ 2) sch.H sch.G sch.qG sch.b T sch.H L w K sch.cs hcs2).withSaved rCore
  let pCnt : MPCProtocol sch.cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (topW, rest) := unpackPair mem
    let (mW, _) := unpackPair rest
    let tot := (mW.getD 0 z).val
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) topW
    let cnt := (vs.filter fun v ↦ decide ((v.toList.getD 2 z).val < tot)).length
    packPair w [encodeNatWord w cnt] [encodeNatWord w tot]
  let pBcast := (fwBroadcastTotalProto sch.cs.prod sch.H L w sch.prod_pos).withSaved (4 * L + 11)
  let pSub : MPCProtocol sch.cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (dW, mW) := unpackPair mem
    [encodeNatWord w ((mW.getD 0 z).val - (dW.getD 0 z).val)]
  let P := pHS.seq rHS (pCore.seq (rCore + 2) (pCnt.seq 1 (pBcast.seq (4 * L + 13) pSub)))
  let R := rHS + ((rCore + 2) + (1 + ((4 * L + 13) + 1)))
  let S_core := lisTreeCoreSpace sch.H L sch.b sch.cs.length
  let S_lcs := 3 * S_core + 20 * sch.b
  have hm_le : sch.cs.prod ≤ 8 * ⌈(N₁ : ℝ) ^ (1 + δ)⌉₊ := by
    have h1 := hspec.2.1; have h2 := lcs_rpow_machine_bound hδ0 hδ1 n
    dsimp only [sch, N, N₂, N₁, δ'] at h1 h2 ⊢; omega
  have hS_le : S_lcs ≤ lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ := by
    have h1 := hsb.1; have h2 := hspec.2.2.1; have h3 := lcs_rpow_space_bound hδ0 hδ1 n
    have hExpand : lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊ =
        (3 * lisConstSpace δ' + 20 * max 2 N0') * (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊) := by
      dsimp only [lcsConstSpace, δ', N0']; ring
    have hstep : 3 * S_core + 20 * sch.b ≤
        (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ := by
      have h3' : (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ =
          3 * (lisConstSpace δ' * ⌈(N : ℝ) ^ (1 - δ')⌉₊) +
          20 * (max 2 N0' * ⌈(N : ℝ) ^ (1 - δ')⌉₊) := by ring
      dsimp only [S_core, sch, D, L, N0'] at h1 h2 h3' ⊢; omega
    have hmul : (3 * lisConstSpace δ' + 20 * max 2 N0') * ⌈(N : ℝ) ^ (1 - δ')⌉₊ ≤
        (3 * lisConstSpace δ' + 20 * max 2 N0') * (2 * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊) :=
      Nat.mul_le_mul_left _ h3
    dsimp only [S_lcs]; omega
  have hR_le : R ≤ lcsConstRounds δ * (Nat.log 2 (N₁ + 2) + 1) := by
    have hlog := lcs_log_bound n
    have hcs_mono := colSortRounds_mono hlen_le
    have hu_mono := unitMongeRecRounds_mono (L₁ := L) (L₂ := L) (T₁ := T) (T₂ := D + 16)
      le_rfl (by dsimp only [T]; omega) hlen_le
    have hhs_le : rHS ≤ hsBuildRounds L D := by
      dsimp only [rHS]
      simp only [hsBuildRounds_eq, hsGridBitRounds_eq, hsCompactRounds_eq]; omega
    have hstep_le : lisTreeStepRounds L T sch.cs.length ≤ lisTreeStepRounds L (D + 16) D := by
      simp only [lisTreeStepRounds_eq, lisTreeRelabelRounds_eq, batchedBlockBoxdotRounds_eq]; omega
    have hcore_le : rCore ≤ lisConstRounds δ' * K := by
      have hmul := Nat.mul_le_mul_left K hstep_le
      have hinit_le : tieBreakInitRounds sch.cs.length ≤ tieBreakInitRounds D := by
        simp only [tieBreakInitRounds_eq]; omega
      have hdist : lisConstRounds δ' * K =
          tieBreakInitRounds D * K + lisTreeStepRounds L (D + 16) D * K +
            max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K := by
        rw [lisConstRounds_eq]; dsimp only [D, L]; ring
      have h1' : tieBreakInitRounds D ≤ tieBreakInitRounds D * K := Nat.le_mul_of_pos_right _ hK_ge
      have hcomm : K * lisTreeStepRounds L (D + 16) D =
          lisTreeStepRounds L (D + 16) D * K := mul_comm ..
      dsimp only [rCore]; simp only [lisTreeCoreRounds_eq]; omega
    have hR_K : R ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K := by
      have hdist : (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K =
          hsBuildRounds L D * K + lisConstRounds δ' * K + (4 * L + 20) * K := by ring
      have h1' : hsBuildRounds L D ≤ hsBuildRounds L D * K := Nat.le_mul_of_pos_right _ hK_ge
      have h2' : 4 * L + 20 ≤ (4 * L + 20) * K := Nat.le_mul_of_pos_right _ hK_ge
      dsimp only [R]; omega
    calc R ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) * K := hR_K
      _ ≤ (hsBuildRounds L D + lisConstRounds δ' + 4 * L + 20) *
            (4 * (Nat.log 2 (N₁ + 2) + 1)) := Nat.mul_le_mul_left _ hlog
      _ = lcsConstRounds δ * (Nat.log 2 (N₁ + 2) + 1) := by
            dsimp only [lcsConstRounds, δ', D, L]; ring
  refine ⟨sch.cs.prod, sch.b, lcsConstSpace δ * ⌈(N₁ : ℝ) ^ (1 - δ)⌉₊, R, P,
    sch.prod_pos, sch.hb, le_trans hn2_N sch.hnm, le_trans hn1_N sch.hnm,
    hR_le, hm_le, le_rfl, fun A B ↦ ?_⟩
  intro init
  let M := intervalLISMat (tieBreakRank (hsPad w A B)) 0 (n ^ 2) (by omega)
  let tot := matchPrefixCount A B n
  have hhs_le_core : hsBuildSpace sch.H L sch.b ≤ S_core := by
    dsimp only [S_core]
    simp only [hsBuildSpace_eq, lisTreeCoreSpace_eq, lisTreeStepSpace_eq,
      batchedBlockBoxdotSpace_eq, batchedExtSpace_eq, segBitScanSpace_eq, blockBoundsSpace_eq,
      lisTreeRelabelSpace_eq]; omega
  have hS_core_w : S_core < 2 ^ w := lt_of_lt_of_le hsb.2.2.2.1 h2w_mono
  have h10S_w : 10 * S_core + 100 * sch.b < 2 ^ w := lt_of_lt_of_le hsb.2.2.2.2 h2w_mono
  have hhs_w : hsBuildSpace sch.H L sch.b < 2 ^ w := lt_of_le_of_lt hhs_le_core hS_core_w
  have hn2_w : n ^ 2 + 2 < 2 ^ w := by
    have hnm := sch.hnm; have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at hnm hcap_mb ⊢; omega
  have htot_le : tot ≤ n ^ 2 := matchPrefixCount_le_sq A B n
  have htot_w : tot < 2 ^ w := lt_of_le_of_lt htot_le (by omega)
  have hmL : sch.cs.prod ≤ sch.H ^ L :=
    le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _)))
  have hhs := hsBuild_correct_and_space sch.hb (by have := sch.hH; omega) (by omega)
    sch.cs hcs2b hmL (le_trans hn2_N sch.hnm) (le_trans hn1_N sch.hnm)
    (by have := hcap.1; omega) hcap.2.1 hcap.2.2.1 hhs_w hn2_w A B
  let prefW : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    distArray sch.b (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u
  let saved1 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    packPair w [encodeNatWord w tot] (prefW u)
  have hsaved1_len : ∀ u, (saved1 u).length ≤ sch.b + 2 := fun u ↦ by
    dsimp only [saved1, prefW]; rw [packPair_length, List.length_singleton]
    have := distArray_length_le sch.hb
      (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A B k.val)) u
    omega
  have hcore := lisTreeCore_correct_and_space sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by omega) sch.cs sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans hn2_N sch.hnm) hmL hK_pow hcap.2.2.2.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.1
    hcap.2.2.2.1 hcap.2.2.2.2.1 hS_core_w (hsPad w A B)
  have hpCore_res := MPCProtocol.withSaved_run_and_space (by have := hcap.1; omega)
    hS_core_w hcore.2 hsaved1_len
  let topW : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    (distArray sch.b (topLISVec w M) u).flatMap WVec.toList
  have htop_len : ∀ u, (topW u).length ≤ 3 * sch.b := fun u ↦ by
    dsimp only [topW]; rw [length_flatMap_wvec]
    have := distArray_length_le sch.hb (topLISVec w M) u; omega
  let st1 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    packPair w (distArray sch.b (hsPad w A B) u) (saved1 u)
  let st2 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦ packPair w (topW u) (saved1 u)
  let cntF : Fin sch.cs.prod → ℕ := fun u ↦
    ((distArray sch.b (topLISVec w M) u).filter fun v ↦
      decide ((v.toList.getD 2 z).val < tot)).length
  let st3 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
    packPair w [encodeNatWord w (cntF u)] [encodeNatWord w tot]
  have hpHS_run : pHS.run init rHS = st1 := funext hhs.1
  have hpCore_run : pCore.run st1 (rCore + 2) = st2 := funext fun u ↦ by
    have h := hpCore_res.1 u; rw [hcore.1 u] at h; exact h
  have hpCnt_run : pCnt.run st2 1 = st3 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2, st3, saved1, topW, cntF]
    have hlt1 : ((distArray sch.b (topLISVec w M) u).flatMap WVec.toList).length < 2 ^ w := by
      have := htop_len u; dsimp only [topW] at this; omega
    have hlt2 : ([encodeNatWord w tot] : List (Fin (2 ^ w))).length < 2 ^ w := by
      have := hcap.1; rw [List.length_singleton]; omega
    rw [unpackPair_packPair hlt1, unpackPair_packPair hlt2, decodeStream_wvec (by decide)]
    simp [encodeNatWord_val htot_w]
  have hpCnt_sp : pCnt.RespectsSpace st2 1 S_lcs :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2, S_lcs]; rw [packPair_length]
        have := htop_len u; have := hsaved1_len u; have := sch.hb; omega)
      (fun u ↦ by
        have h' := congrFun hpCnt_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3, S_lcs, S_core]; rw [lisTreeCoreSpace_eq, lisTreeStepSpace_eq]
        rw [packPair_length, List.length_singleton, List.length_singleton]; omega)
  let Dval := (Finset.univ.filter fun x : Fin (n ^ 2) ↦
    (match M x with | some c => decide (c.val < tot) | none => false) = true).card
  have hcnt_sum : ((List.finRange sch.cs.prod).map cntF).sum = Dval := by
    have hfl : ((List.finRange sch.cs.prod).map cntF).sum =
        (((List.finRange sch.cs.prod).flatMap (distArray sch.b (topLISVec w M))).filter
          fun v ↦ decide ((v.toList.getD 2 z).val < tot)).length := by
      dsimp only [cntF]; rw [List.filter_flatMap, List.length_flatMap]
    rw [hfl, distArray_flatMap_eq sch.hb (le_trans hn2_N sch.hnm), List.ofFn_eq_map,
      List.filter_map, List.length_map]
    have hpred : ((fun v : WVec w 3 ↦ decide ((v.toList.getD 2 z).val < tot)) ∘ topLISVec w M) =
        fun x : Fin (n ^ 2) ↦ match M x with | some c => decide (c.val < tot) | none => false :=
      funext fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [topLISVec_eq, wvec3_getD_2]
        cases hMx : M x with
        | none =>
          rw [Option.elim_none, encodeNatWord_val (by omega : n ^ 2 < 2 ^ w)]
          exact decide_eq_false (by omega)
        | some c =>
          rw [Option.elim_some, encodeNatWord_val (lt_trans c.isLt (by omega))]
    rw [hpred]
    have hnd : ((List.finRange (n ^ 2)).filter fun x : Fin (n ^ 2) ↦
        match M x with | some c => decide (c.val < tot) | none => false).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
  have hD_lt : Dval < 2 ^ w := by
    have hle : Dval ≤ n ^ 2 := by
      calc Dval ≤ (Finset.univ : Finset (Fin (n ^ 2))).card := Finset.card_filter_le ..
        _ = n ^ 2 := Fintype.card_fin _
    omega
  have hbcast := fwBroadcastTotal_correct_and_space sch.prod_pos (by have := sch.hH; omega)
    (by omega) hmL (by have := hcap.1; omega) hcap.2.1 hcap.2.2.1 cntF (by rwa [hcnt_sum])
  have hbcast_sp_w : 7 * ((L + 1) * sch.H + 2) < 2 ^ w := by
    have := hhs_w; rw [hsBuildSpace_eq] at this; omega
  have hsaved_bcast : ∀ _ : Fin sch.cs.prod,
      ([encodeNatWord w tot] : List (Fin (2 ^ w))).length ≤ 1 := fun _ ↦ by simp
  have hpBcast_res := MPCProtocol.withSaved_run_and_space
    (by have := hcap.1; omega) hbcast_sp_w hbcast.2 hsaved_bcast
  let st4 : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun _ ↦
    packPair w [encodeNatWord w Dval] [encodeNatWord w tot]
  have hpBcast_run : pBcast.run st3 (4 * L + 13) = st4 := funext fun u ↦ by
    have h := hpBcast_res.1 u; rw [hbcast.1 u, hcnt_sum] at h; exact h
  have hlcs_eq : Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B) =
      tot - Dval := by
    have hn1_w : n + 1 < 2 ^ w := by
      have : n ≤ n ^ 2 ∨ n = 0 := by cases n with | zero => right; rfl | succ k => left; nlinarith
      omega
    exact global_lcs_eq_sub_count_hsPad hn1_w A B
  have hpSub_run : pSub.run st4 1 = fun _ ↦
      [encodeNatWord w
        (Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B))] :=
    funext fun u ↦ by
      rw [MPCProtocol.run_localStep]; dsimp only [st4]
      rw [unpackPair_packPair (by have := hcap.1; rw [List.length_singleton]; omega)]
      simp [encodeNatWord_val htot_w, encodeNatWord_val hD_lt, hlcs_eq]
  have hpSub_sp : pSub.RespectsSpace st4 1 S_lcs :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4, S_lcs, S_core]; rw [lisTreeCoreSpace_eq, lisTreeStepSpace_eq]
        rw [packPair_length, List.length_singleton, List.length_singleton]; omega)
      (fun u ↦ by
        have h' := congrFun hpSub_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [S_lcs, S_core]; rw [lisTreeCoreSpace_eq, lisTreeStepSpace_eq]; simp; omega)
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [P, R]
    rw [MPCProtocol.run_seq, hpHS_run, MPCProtocol.run_seq, hpCore_run,
      MPCProtocol.run_seq, hpCnt_run, MPCProtocol.run_seq, hpBcast_run, hpSub_run]
  · refine MPCProtocol.respectsSpace_mono ?_ hS_le
    dsimp only [P, R]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hhs.2 (by dsimp only [S_lcs]; omega)) ?_
    rw [hpHS_run]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hpCore_res.2
        (by have := sch.hb; dsimp only [S_lcs]; omega)) ?_
    rw [hpCore_run]
    refine MPCProtocol.respectsSpace_seq hpCnt_sp ?_
    rw [hpCnt_run]
    refine MPCProtocol.respectsSpace_seq
      (MPCProtocol.respectsSpace_mono hpBcast_res.2 (by
        have h1 := hhs_le_core; have := sch.hb
        dsimp only [S_lcs] at h1 ⊢; rw [hsBuildSpace_eq] at h1; omega)) ?_
    rw [hpBcast_run]
    exact hpSub_sp

end MainLCSCorollaries

end Papers.arxiv_2404_13486
