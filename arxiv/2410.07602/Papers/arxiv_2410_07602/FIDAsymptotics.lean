module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FID Block Parameters and Asymptotic `o(n)` Space Overhead

Block parameters and asymptotic analysis of the auxiliary space overhead for the Jacobson–Clark
Fully Indexable Dictionary (Property 5, `pro:fid`, `main.tex:520-523`) in Shibata, Ishihata, and
Inenaga, *Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`).

## Main definitions

* `Papers.arxiv_2410_07602.fidL`, `fidL2`, `fidBlock`, `fidSuperblock`, `fidSCSize`,
  `fidSCThresh`, `fidSubSize`: block and chunk size parameters as functions of `n`.
* `Papers.arxiv_2410_07602.fidOverheadBound`: closed-form upper bound on the auxiliary bit
  overhead of `FID.build B`.

## Main results

* `Papers.arxiv_2410_07602.property5_fid_space_isLittleO`: `fidOverheadBound n = o(n)` as
  `n → ∞` (Property 5, `pro:fid`).
* `Papers.arxiv_2410_07602.fidOverheadBound_le_linear`: uniform linear bound
  `∃ C, ∀ n, fidOverheadBound n ≤ C * n`.
-/

public section

namespace Papers.arxiv_2410_07602

/-- Logarithm parameter `L = ⌊log₂ n⌋`. -/
def fidL (n : ℕ) : ℕ := Nat.log 2 n

/-- Double logarithm parameter `L₂ = ⌊log₂ L⌋`. -/
def fidL2 (n : ℕ) : ℕ := Nat.log 2 (fidL n)

/-- Jacobson block size `b = ⌊L / 2⌋`. -/
def fidBlock (n : ℕ) : ℕ := fidL n / 2

/-- Jacobson superblock size `S = b · L`. -/
def fidSuperblock (n : ℕ) : ℕ := fidBlock n * fidL n

/-- Clark super-chunk size `s₁ = L²` (in number of `1`-bits). -/
def fidSCSize (n : ℕ) : ℕ := fidL n * fidL n

/-- Clark sparse super-chunk threshold `T₁ = L⁴`. -/
def fidSCThresh (n : ℕ) : ℕ := (fidL n) ^ 4

/-- Clark sub-chunk size `s₂ = L₂²` (in number of `1`-bits). -/
def fidSubSize (n : ℕ) : ℕ := fidL2 n * fidL2 n

theorem fidSuperblock_eq (n : ℕ) : fidSuperblock n = fidBlock n * fidL n := by rw [fidSuperblock]

theorem fidSCSize_eq (n : ℕ) : fidSCSize n = fidL n * fidL n := by rw [fidSCSize]

theorem fidSCThresh_eq (n : ℕ) : fidSCThresh n = (fidL n) ^ 4 := by rw [fidSCThresh]

theorem fidSubSize_eq (n : ℕ) : fidSubSize n = fidL2 n * fidL2 n := by rw [fidSubSize]

/-- Positivity and lower bounds on all FID block parameters for `n ≥ 16`. -/
theorem fidParams_pos {n : ℕ} (hn : 16 ≤ n) :
    4 ≤ fidL n ∧ 2 ≤ fidL2 n ∧ 2 ≤ fidBlock n ∧ 8 ≤ fidSuperblock n ∧
    16 ≤ fidSCSize n ∧ 4 ≤ fidSubSize n := by
  have hL : 4 ≤ fidL n := by
    unfold fidL
    exact Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hL2 : 2 ≤ fidL2 n := by
    unfold fidL2
    exact Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hb : 2 ≤ fidBlock n := by unfold fidBlock; omega
  have hS : 8 ≤ fidSuperblock n := by
    unfold fidSuperblock
    exact Nat.mul_le_mul hb hL
  have hs1 : 16 ≤ fidSCSize n := by
    unfold fidSCSize
    exact Nat.mul_le_mul hL hL
  have hs2 : 4 ≤ fidSubSize n := by
    unfold fidSubSize
    exact Nat.mul_le_mul hL2 hL2
  exact ⟨hL, hL2, hb, hS, hs1, hs2⟩

/-- Closed-form upper bound on the auxiliary bit overhead `(FID.build B).extraBits` as a function
of `n = B.length`. Zero for `n < 16`, and `o(n)` as `n → ∞`. -/
def fidOverheadBound (n : ℕ) : ℕ :=
  if n < 16 then 0
  else
    let b := fidBlock n
    let S := fidSuperblock n
    let s₁ := fidSCSize n
    let T₁ := fidSCThresh n
    let s₂ := fidSubSize n
    let wN := Nat.clog 2 (n + 1)
    let wS := Nat.clog 2 (S + 1)
    let wB := Nat.clog 2 (b + 1)
    let wT := Nat.clog 2 (T₁ + 1)
    (n / S + 1) * wN +
    (n / b + 1) * wS +
    2 ^ b * (b + 1) * wB +
    (n / s₁ + 1) * (wN + 1) +
    (n / T₁ + 1) * s₁ * wN +
    (n / s₂ + 2 * (n / s₁ + 1)) * (wT + 1) +
    (n / b + n / s₁ + 1) * s₂ * wT +
    2 ^ b * b * (wB + 1)

theorem fidOverheadBound_of_lt {n : ℕ} (hn : n < 16) : fidOverheadBound n = 0 := by
  unfold fidOverheadBound
  simp [hn]

theorem fidOverheadBound_of_ge {n : ℕ} (hn : 16 ≤ n) :
    fidOverheadBound n =
      (n / fidSuperblock n + 1) * Nat.clog 2 (n + 1) +
      (n / fidBlock n + 1) * Nat.clog 2 (fidSuperblock n + 1) +
      2 ^ fidBlock n * (fidBlock n + 1) * Nat.clog 2 (fidBlock n + 1) +
      (n / fidSCSize n + 1) * (Nat.clog 2 (n + 1) + 1) +
      (n / fidSCThresh n + 1) * fidSCSize n * Nat.clog 2 (n + 1) +
      (n / fidSubSize n + 2 * (n / fidSCSize n + 1)) * (Nat.clog 2 (fidSCThresh n + 1) + 1) +
      (n / fidBlock n + n / fidSCSize n + 1) * fidSubSize n * Nat.clog 2 (fidSCThresh n + 1) +
      2 ^ fidBlock n * fidBlock n * (Nat.clog 2 (fidBlock n + 1) + 1) := by
  unfold fidOverheadBound
  have hnot : ¬ n < 16 := by omega
  simp only [hnot, ↓reduceIte]

private theorem nat_clog_succ_le_log_add_two (m : ℕ) : Nat.clog 2 (m + 1) ≤ Nat.log 2 m + 2 := by
  apply Nat.clog_le_of_le_pow
  have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (Nat.log 2 m + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Elementary exponential-beats-polynomial helper: for any `C : ℕ`, `C * k ^ 4 ≤ 2 ^ k` for all
sufficiently large `k`. -/
private theorem exists_pow_two_ge_mul_pow_four (C : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * k ^ 4 ≤ 2 ^ k := by
  have h24 : ∀ t ≥ 24, t ^ 4 ≤ 2 ^ (t - 4) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have heq : t + 1 - 4 = (t - 4) + 1 := by omega
      have hrhs : 2 ^ (t + 1 - 4) = 2 * 2 ^ (t - 4) := by
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hlhs : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
        have hstep : 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 ≤ t ^ 4 := by
          have h1 : 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 ≤ 24 * t ^ 3 := by
            have ha : 6 * t ^ 2 ≤ 6 * t ^ 3 :=
              Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by omega) (by omega))
            have hb : 4 * t ≤ 4 * t ^ 3 :=
              Nat.mul_le_mul_left 4 (by
                have : t ^ 1 ≤ t ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this)
            have hc : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t (by omega)
            omega
          have h2 : 24 * t ^ 3 ≤ t * t ^ 3 := Nat.mul_le_mul_right _ ht
          have h3 : t * t ^ 3 = t ^ 4 := by ring
          omega
        have hexp : (t + 1) ^ 4 = t ^ 4 + (4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1) := by ring
        omega
      omega
  refine ⟨2 * C + 48, fun k hk ↦ ?_⟩
  set u := k - C
  have hu24 : 24 ≤ u := by omega
  have hk_le : k ≤ 2 * u := by omega
  have h1 : k ^ 4 ≤ (2 * u) ^ 4 := Nat.pow_le_pow_left hk_le 4
  have h2 : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
  have h3 : u ^ 4 ≤ 2 ^ (u - 4) := h24 u hu24
  have h4 : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have h5 : 16 * 2 ^ (u - 4) = 2 ^ u := by
    have : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [this, ← Nat.pow_add]
    congr 1
    omega
  have h6 : 2 ^ C * 2 ^ u = 2 ^ k := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc C * k ^ 4 ≤ C * (16 * u ^ 4) := Nat.mul_le_mul_left C (h2 ▸ h1)
    _ ≤ C * (16 * 2 ^ (u - 4)) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left 16 h3)
    _ = C * 2 ^ u := by rw [h5]
    _ ≤ 2 ^ C * 2 ^ u := Nat.mul_le_mul_right _ h4
    _ = 2 ^ k := h6

private theorem div_mul_le_of_mul_le {n d x y : ℕ} (h : x * y ≤ d) :
    x * (n / d) * y ≤ n := by
  calc x * (n / d) * y = (n / d) * (x * y) := by ring
    _ ≤ (n / d) * d := Nat.mul_le_mul_left _ h
    _ ≤ n := Nat.div_mul_le_self n d

/-- Key natural-number inequality driving `property5_fid_space_isLittleO`: for every `M ≥ 1`,
there is `N` such that `M * fidOverheadBound n ≤ 100 * n` for all `n ≥ N`. -/
private theorem exists_mul_fidOverheadBound_le (M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, M * fidOverheadBound n ≤ 100 * n := by
  obtain ⟨K, hK⟩ := exists_pow_two_ge_mul_pow_four (40 * M)
  set K₀ := max K (max (40 * M) 24)
  refine ⟨2 ^ (2 ^ K₀), fun n hn ↦ ?_⟩
  have hK0_K : K ≤ K₀ := le_max_left _ _
  have hK0_M : 40 * M ≤ K₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK0_24 : 24 ≤ K₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn16 : 16 ≤ n := by
    have h1 : 4 ≤ 2 ^ K₀ := by
      have : 2 ^ 2 ≤ 2 ^ K₀ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : 2 ^ 4 ≤ 2 ^ (2 ^ K₀) := Nat.pow_le_pow_right (by omega) h1
    omega
  have hL_ge : 2 ^ K₀ ≤ fidL n := by
    unfold fidL
    exact Nat.le_log_of_pow_le (by omega) hn
  have hL2_ge : K₀ ≤ fidL2 n := by
    unfold fidL2
    exact Nat.le_log_of_pow_le (by omega) hL_ge
  obtain ⟨hL4, hL2_2, hb2, hS8, hs1_16, hs2_4⟩ := fidParams_pos hn16
  set L := fidL n
  set L2 := fidL2 n
  set b := fidBlock n
  set S := fidSuperblock n
  set s₁ := fidSCSize n
  set T₁ := fidSCThresh n
  set s₂ := fidSubSize n
  have hS_eq : S = b * L := fidSuperblock_eq n
  have hs1_eq : s₁ = L * L := fidSCSize_eq n
  have hT1_eq : T₁ = L ^ 4 := fidSCThresh_eq n
  have hs2_eq : s₂ = L2 * L2 := fidSubSize_eq n
  have hL2_pow : 2 ^ L2 ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_big : 40 * M * L2 ^ 4 ≤ L := (hK L2 (le_trans hK0_K hL2_ge)).trans hL2_pow
  have hL_ge_K : K ≤ L := by
    have : K₀ ≤ 2 ^ K₀ := Nat.le_of_lt Nat.lt_two_pow_self
    omega
  have hn_pow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_big : 40 * M * L ^ 4 ≤ n := (hK L hL_ge_K).trans hn_pow
  have hb_eq : L / 2 = b := rfl
  have h2b_le : 2 ^ b * 2 ^ b ≤ n := by
    rw [← Nat.pow_add]
    exact (Nat.pow_le_pow_right (by omega) (by omega : b + b ≤ L)).trans hn_pow
  have h2b_big : 40 * M * b ^ 4 ≤ 2 ^ b := by
    have hK0_le_pow : 2 * K₀ ≤ 2 ^ K₀ := by
      have h1 : 1 ≤ K₀ ^ 3 := Nat.one_le_pow 3 K₀ (by omega)
      have h2 : 2 * K₀ ≤ 40 * M * K₀ := by
        have : 2 ≤ 40 * M := by omega
        exact Nat.mul_le_mul_right K₀ this
      have h3 : 40 * M * K₀ ≤ 40 * M * K₀ * K₀ ^ 3 := Nat.le_mul_of_pos_right _ h1
      have h4 : 40 * M * K₀ * K₀ ^ 3 = 40 * M * K₀ ^ 4 := by ring
      exact (h2.trans (h4 ▸ h3)).trans (hK K₀ hK0_K)
    have hb_ge_K : K ≤ b := by omega
    exact hK b hb_ge_K
  have hM_L2 : 40 * M ≤ L2 := le_trans hK0_M hL2_ge
  have hL2_pos : 1 ≤ L2 := by omega
  have hL2_pow4 : 1 ≤ L2 ^ 4 := Nat.one_le_pow 4 L2 hL2_pos
  have hM_L : 40 * M ≤ L := (Nat.le_mul_of_pos_right _ hL2_pow4).trans hL_big
  have hL2_le_b : L2 ≤ b := by
    have h1 : 2 * L2 ≤ 40 * M * L2 := Nat.mul_le_mul_right L2 (by omega)
    have h2 : 40 * M * L2 ≤ 40 * M * L2 * L2 ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 L2 hL2_pos)
    have h3 : 40 * M * L2 * L2 ^ 3 = 40 * M * L2 ^ 4 := by ring
    have h4 : 2 * L2 ≤ L := (h1.trans (h3 ▸ h2)).trans hL_big
    omega
  -- Bit-width upper bounds
  have hwN : Nat.clog 2 (n + 1) ≤ 2 * L := by
    have := nat_clog_succ_le_log_add_two n
    change Nat.clog 2 (n + 1) ≤ L + 2 at this
    omega
  have hwS : Nat.clog 2 (S + 1) ≤ 4 * L2 := by
    have hS_le : S ≤ L ^ 2 := by
      rw [hS_eq]
      have : b ≤ L := Nat.div_le_self L 2
      simpa [sq] using Nat.mul_le_mul_right L this
    have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hS_lt : S < 2 ^ (2 * L2 + 2) := by
      have h1 : L ^ 2 < (2 ^ (L2 + 1)) ^ 2 := Nat.pow_lt_pow_left hL_lt (by omega)
      have h2 : (2 ^ (L2 + 1)) ^ 2 = 2 ^ (2 * L2 + 2) := by rw [← Nat.pow_mul]; congr 1; ring
      omega
    have hlogS : Nat.log 2 S < 2 * L2 + 2 := Nat.log_lt_of_lt_pow (by omega) hS_lt
    have := nat_clog_succ_le_log_add_two S
    omega
  have hwB : Nat.clog 2 (b + 1) ≤ 2 * L2 := by
    have hlogb : Nat.log 2 b ≤ L2 := Nat.log_mono_right (Nat.div_le_self L 2)
    have := nat_clog_succ_le_log_add_two b
    omega
  have hwT : Nat.clog 2 (T₁ + 1) ≤ 6 * L2 := by
    have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hT_lt : T₁ < 2 ^ (4 * L2 + 4) := by
      rw [hT1_eq]
      have h1 : L ^ 4 < (2 ^ (L2 + 1)) ^ 4 := Nat.pow_lt_pow_left hL_lt (by omega)
      have h2 : (2 ^ (L2 + 1)) ^ 4 = 2 ^ (4 * L2 + 4) := by rw [← Nat.pow_mul]; congr 1; ring
      omega
    have hT_pos : T₁ ≠ 0 := by rw [hT1_eq]; positivity
    have hlogT : Nat.log 2 T₁ < 4 * L2 + 4 := Nat.log_lt_of_lt_pow hT_pos hT_lt
    have := nat_clog_succ_le_log_add_two T₁
    omega
  -- Auxiliary size comparisons
  have hML_le_n : M * (3 * L) ≤ n := by
    have h1 : M * (3 * L) ≤ 40 * M * L := by
      have : 3 ≤ 40 := by omega
      calc M * (3 * L) = 3 * (M * L) := by ring
        _ ≤ 40 * (M * L) := Nat.mul_le_mul_right _ this
        _ = 40 * M * L := by ring
    have h2 : 40 * M * L ≤ 40 * M * L * L ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 L (by omega))
    have h3 : 40 * M * L * L ^ 3 = 40 * M * L ^ 4 := by ring
    exact (h1.trans (h3 ▸ h2)).trans hn_big
  have hML2_le_b : M * (14 * L2) ≤ b := by
    have h1 : 2 * (M * (14 * L2)) ≤ 40 * M * L2 := by
      calc 2 * (M * (14 * L2)) = 28 * (M * L2) := by ring
        _ ≤ 40 * (M * L2) := Nat.mul_le_mul_right _ (by omega)
        _ = 40 * M * L2 := by ring
    have h2 : 40 * M * L2 ≤ 40 * M * L2 * L2 ^ 3 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 L2 hL2_pos)
    have h3 : 40 * M * L2 * L2 ^ 3 = 40 * M * L2 ^ 4 := by ring
    have h4 : 2 * (M * (14 * L2)) ≤ L := (h1.trans (h3 ▸ h2)).trans hL_big
    omega
  have hMs1L_le_n : M * s₁ * (2 * L) ≤ n := by
    have h1 : M * s₁ * (2 * L) ≤ 40 * M * L ^ 4 := by
      rw [hs1_eq]
      have hL1 : 1 ≤ L := by omega
      calc M * (L * L) * (2 * L) = 2 * (M * L ^ 3) := by ring
        _ ≤ 40 * (M * L ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 40 * (M * L ^ 3) * L := Nat.le_mul_of_pos_right _ hL1
        _ = 40 * M * L ^ 4 := by ring
    exact h1.trans hn_big
  have hMs2L2_le_b : M * s₂ * (6 * L2) ≤ b := by
    have h1 : 2 * (M * s₂ * (6 * L2)) ≤ 40 * M * L2 ^ 4 := by
      rw [hs2_eq]
      calc 2 * (M * (L2 * L2) * (6 * L2)) = 12 * (M * L2 ^ 3) := by ring
        _ ≤ 40 * (M * L2 ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 40 * (M * L2 ^ 3) * L2 := Nat.le_mul_of_pos_right _ hL2_pos
        _ = 40 * M * L2 ^ 4 := by ring
    have h2 : 2 * (M * s₂ * (6 * L2)) ≤ L := h1.trans hL_big
    omega
  rw [fidOverheadBound_of_ge hn16]
  -- Bound each of the 8 summands by 10 * n
  have ht1 : M * ((n / S + 1) * Nat.clog 2 (n + 1)) ≤ 10 * n := by
    have hle : M * (2 * L) ≤ S := by
      rw [hS_eq]
      have : 2 * M ≤ b := by omega
      calc M * (2 * L) = (2 * M) * L := by ring
        _ ≤ b * L := Nat.mul_le_mul_right L this
    have h1 : M * (n / S) * (2 * L) ≤ n := div_mul_le_of_mul_le hle
    have h2 : M * (2 * L) ≤ n := le_trans (by
      have : 2 ≤ 3 := by omega
      calc M * (2 * L) = 2 * (M * L) := by ring
        _ ≤ 3 * (M * L) := Nat.mul_le_mul_right _ this
        _ = M * (3 * L) := by ring) hML_le_n
    calc M * ((n / S + 1) * Nat.clog 2 (n + 1))
        ≤ M * ((n / S + 1) * (2 * L)) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hwN)
      _ = M * (n / S) * (2 * L) + M * (2 * L) := by ring
      _ ≤ 10 * n := by omega
  have ht2 : M * ((n / b + 1) * Nat.clog 2 (S + 1)) ≤ 10 * n := by
    have hle : M * (4 * L2) ≤ b := le_trans (by
      calc M * (4 * L2) = 4 * (M * L2) := by ring
        _ ≤ 14 * (M * L2) := Nat.mul_le_mul_right _ (by omega)
        _ = M * (14 * L2) := by ring) hML2_le_b
    have h1 : M * (n / b) * (4 * L2) ≤ n := div_mul_le_of_mul_le hle
    have hb_le_n : b ≤ n := le_trans (Nat.div_le_self L 2) (Nat.log_le_self 2 n)
    calc M * ((n / b + 1) * Nat.clog 2 (S + 1))
        ≤ M * ((n / b + 1) * (4 * L2)) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hwS)
      _ = M * (n / b) * (4 * L2) + M * (4 * L2) := by ring
      _ ≤ 10 * n := by omega
  have ht3 : M * (2 ^ b * (b + 1) * Nat.clog 2 (b + 1)) ≤ 10 * n := by
    have h1 : M * (b + 1) * (2 * L2) ≤ 2 ^ b := by
      have ha : b + 1 ≤ 2 * b := by omega
      have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
      have hc : M * (b + 1) * (2 * L2) ≤ 40 * M * b ^ 4 := by
        calc M * (b + 1) * (2 * L2) ≤ M * (2 * b) * (2 * b) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M ha) (Nat.mul_le_mul_left 2 hL2_le_b)
          _ = 4 * (M * b ^ 2) := by ring
          _ ≤ 40 * (M * b ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 40 * (M * b ^ 2) * b ^ 2 := Nat.le_mul_of_pos_right _ hb1
          _ = 40 * M * b ^ 4 := by ring
      exact hc.trans h2b_big
    calc M * (2 ^ b * (b + 1) * Nat.clog 2 (b + 1))
        ≤ M * (2 ^ b * (b + 1) * (2 * L2)) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hwB)
      _ = 2 ^ b * (M * (b + 1) * (2 * L2)) := by ring
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ h1
      _ ≤ n := h2b_le
      _ ≤ 10 * n := by omega
  have ht4 : M * ((n / s₁ + 1) * (Nat.clog 2 (n + 1) + 1)) ≤ 10 * n := by
    have hle : M * (3 * L) ≤ s₁ := by
      rw [hs1_eq]
      calc M * (3 * L) = (3 * M) * L := by ring
        _ ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have h1 : M * (n / s₁) * (3 * L) ≤ n := div_mul_le_of_mul_le hle
    calc M * ((n / s₁ + 1) * (Nat.clog 2 (n + 1) + 1))
        ≤ M * ((n / s₁ + 1) * (3 * L)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ (by omega))
      _ = M * (n / s₁) * (3 * L) + M * (3 * L) := by ring
      _ ≤ 10 * n := by omega
  have ht5 : M * ((n / T₁ + 1) * s₁ * Nat.clog 2 (n + 1)) ≤ 10 * n := by
    have hle : (M * s₁) * (2 * L) ≤ T₁ := by
      rw [hT1_eq, hs1_eq]
      calc M * (L * L) * (2 * L) = (2 * M) * L ^ 3 := by ring
        _ ≤ L * L ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = L ^ 4 := by ring
    have h1 : (M * s₁) * (n / T₁) * (2 * L) ≤ n := div_mul_le_of_mul_le hle
    calc M * ((n / T₁ + 1) * s₁ * Nat.clog 2 (n + 1))
        ≤ M * ((n / T₁ + 1) * s₁ * (2 * L)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hwN)
      _ = (M * s₁) * (n / T₁) * (2 * L) + M * s₁ * (2 * L) := by ring
      _ ≤ 10 * n := by omega
  have ht6 : M * ((n / s₂ + 2 * (n / s₁ + 1)) * (Nat.clog 2 (T₁ + 1) + 1)) ≤ 10 * n := by
    have hle2 : M * (7 * L2) ≤ s₂ := by
      rw [hs2_eq]
      calc M * (7 * L2) = (7 * M) * L2 := by ring
        _ ≤ L2 * L2 := Nat.mul_le_mul_right L2 (by omega)
    have hle1 : M * (14 * L2) ≤ s₁ := by
      have hb_le_s1 : b ≤ s₁ := by
        rw [hs1_eq]
        have : b ≤ L := Nat.div_le_self L 2
        exact this.trans (Nat.le_mul_of_pos_right L (by omega))
      exact hML2_le_b.trans hb_le_s1
    have h1 : M * (n / s₂) * (7 * L2) ≤ n := div_mul_le_of_mul_le hle2
    have h2 : M * (n / s₁) * (14 * L2) ≤ n := div_mul_le_of_mul_le hle1
    have hb_le_n : b ≤ n := le_trans (Nat.div_le_self L 2) (Nat.log_le_self 2 n)
    calc M * ((n / s₂ + 2 * (n / s₁ + 1)) * (Nat.clog 2 (T₁ + 1) + 1))
        ≤ M * ((n / s₂ + 2 * (n / s₁ + 1)) * (7 * L2)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ (by omega))
      _ = M * (n / s₂) * (7 * L2) + M * (n / s₁) * (14 * L2) + M * (14 * L2) := by ring
      _ ≤ 10 * n := by omega
  have ht7 : M * ((n / b + n / s₁ + 1) * s₂ * Nat.clog 2 (T₁ + 1)) ≤ 10 * n := by
    have h1 : (M * s₂) * (n / b) * (6 * L2) ≤ n := div_mul_le_of_mul_le hMs2L2_le_b
    have hb_le_s1 : b ≤ s₁ := by
      rw [hs1_eq]
      exact (Nat.div_le_self L 2).trans (Nat.le_mul_of_pos_right L (by omega))
    have h2 : (M * s₂) * (n / s₁) * (6 * L2) ≤ n :=
      div_mul_le_of_mul_le (hMs2L2_le_b.trans hb_le_s1)
    have hb_le_n : b ≤ n := le_trans (Nat.div_le_self L 2) (Nat.log_le_self 2 n)
    calc M * ((n / b + n / s₁ + 1) * s₂ * Nat.clog 2 (T₁ + 1))
        ≤ M * ((n / b + n / s₁ + 1) * s₂ * (6 * L2)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hwT)
      _ = (M * s₂) * (n / b) * (6 * L2) + (M * s₂) * (n / s₁) * (6 * L2) +
          M * s₂ * (6 * L2) := by ring
      _ ≤ 10 * n := by omega
  have ht8 : M * (2 ^ b * b * (Nat.clog 2 (b + 1) + 1)) ≤ 10 * n := by
    have h1 : M * b * (3 * L2) ≤ 2 ^ b := by
      have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
      have hc : M * b * (3 * L2) ≤ 40 * M * b ^ 4 := by
        calc M * b * (3 * L2) ≤ M * b * (3 * b) :=
              Nat.mul_le_mul_left (M * b) (Nat.mul_le_mul_left 3 hL2_le_b)
          _ = 3 * (M * b ^ 2) := by ring
          _ ≤ 40 * (M * b ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 40 * (M * b ^ 2) * b ^ 2 := Nat.le_mul_of_pos_right _ hb1
          _ = 40 * M * b ^ 4 := by ring
      exact hc.trans h2b_big
    calc M * (2 ^ b * b * (Nat.clog 2 (b + 1) + 1))
        ≤ M * (2 ^ b * b * (3 * L2)) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ (by omega))
      _ = 2 ^ b * (M * b * (3 * L2)) := by ring
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ h1
      _ ≤ n := h2b_le
      _ ≤ 10 * n := by omega
  linarith

/-- **Property 5 (`pro:fid`, `main.tex:520-523`)**: The auxiliary overhead `fidOverheadBound n` of
our concrete Jacobson + Clark `FID` is `o(n)` as `n → ∞`, so `FID` consumes `n + o(n)` bits
while supporting `O(1)`-time `access`, `rank`, and `select`. -/
theorem property5_fid_space_isLittleO :
    (fun n : ℕ ↦ (fidOverheadBound n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  obtain ⟨M, hM⟩ := exists_nat_gt (100 / c)
  have hM_pos : 1 ≤ M := by
    have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity : (0 : ℝ) < 100 / c) hM
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  obtain ⟨N, hN⟩ := exists_mul_fidOverheadBound_le M hM_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h100_le : (100 : ℝ) ≤ c * (M : ℝ) := by
    have := (div_lt_iff₀ hc).mp hM
    linarith
  have hcast : (M : ℝ) * (fidOverheadBound n : ℝ) ≤ 100 * (n : ℝ) := by
    exact_mod_cast hN n hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Uniform linear upper bound on `fidOverheadBound n`, derived immediately from
`property5_fid_space_isLittleO`. -/
theorem fidOverheadBound_le_linear : ∃ C : ℕ, ∀ n : ℕ, fidOverheadBound n ≤ C * n := by
  have h := (Asymptotics.isLittleO_iff.mp property5_fid_space_isLittleO)
    (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  let M := ((List.range N).map fidOverheadBound).sum + 1
  refine ⟨M, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have h1 := hN n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      one_mul] at h1
    have hnat : fidOverheadBound n ≤ n := by exact_mod_cast h1
    have hM1 : 1 ≤ M := by omega
    nlinarith
  · by_cases h0 : n = 0
    · subst h0; simp [fidOverheadBound]
    · have hmem : fidOverheadBound n ∈ (List.range N).map fidOverheadBound :=
        List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩
      have hle : fidOverheadBound n ≤ ((List.range N).map fidOverheadBound).sum :=
        List.le_sum_of_mem hmem
      have hleM : fidOverheadBound n ≤ M := by omega
      have h1 : 1 ≤ n := by omega
      nlinarith

end Papers.arxiv_2410_07602
