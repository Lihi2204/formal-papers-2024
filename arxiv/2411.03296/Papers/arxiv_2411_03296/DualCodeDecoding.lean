module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
public import CslibFrontier.Probability.Chernoff
public import Papers.arxiv_2411_03296.FoldedRSListRecovery

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Code Decoding and Parameters for Folded Reed–Solomon Codes

This module proves `lem: GRS list-decode`, `lem:code` (Parts 1 and 2), `lem: good error`, and
`lem: unique decodability` of *Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset Polynomial
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 4. List-decodability of GRS codes (`lem: GRS list-decode`) and `lem:code` -/

section GRSDecodingAndLemCode

/-- Deterministic list-decoding algorithm for Generalized Reed–Solomon codes `grsCode α v dim`
(`lem: GRS list-decode`, [GS99]), built directly on `Cslib.Code.guruswamiSudan`. -/
def grsListDecode {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (α : ι → F) (v : ι → Fˣ) (dim e : ℕ) (z : ι → F) : Finset (ι → F) :=
  let n := Fintype.card ι
  let m := n * (dim - 1) / ((n - e) ^ 2 - n * (dim - 1)) + 1
  let D := m * (n - e) - 1
  let z' : ι → F := fun i => ((v i)⁻¹ : F) * z i
  (Cslib.Code.guruswamiSudan α z' m dim D).image fun P i => (v i : F) * P.eval (α i)

/-- **List-decodability of the GRS code** (`lem: GRS list-decode`, [GS99]): whenever
`n * (dim - 1) < (n - e)^2` (the exact Johnson bound, covering `e ≤ n - √((dim - 1) * n)`),
`grsListDecode` returns every GRS codeword within Hamming distance `e` of `z`. -/
theorem mem_grsListDecode_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {dim e : ℕ}
    (hdim : 2 ≤ dim) (he : Fintype.card ι * (dim - 1) < (Fintype.card ι - e) ^ 2)
    (z w : ι → F) :
    w ∈ grsListDecode α v dim e z ↔
      w ∈ TauCeti.grsCode α v dim ∧ hammingDist w z ≤ e := by
  classical
  simp only [grsListDecode, Finset.mem_image]
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hiff := Cslib.Code.mem_guruswamiSudan_johnson_iff (P := P)
      (w := fun i => ((v i)⁻¹ : F) * z i) hα hdim he
    dsimp only at hiff
    rw [hiff] at hP
    refine ⟨TauCeti.mem_grsCode.mpr ⟨P, Polynomial.mem_degreeLT.mpr hP.1, fun _ => rfl⟩, ?_⟩
    have hdist : hammingDist (fun i => (v i : F) * P.eval (α i)) z =
        hammingDist (fun i => P.eval (α i)) (fun i => ((v i)⁻¹ : F) * z i) := by
      simp only [hammingDist]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not]
      constructor
      · intro h
        calc P.eval (α i) = ((v i)⁻¹ : F) * ((v i : F) * P.eval (α i)) := by
              rw [← mul_assoc]; simp
          _ = ((v i)⁻¹ : F) * z i := by rw [h]
      · intro h
        calc (v i : F) * P.eval (α i) = (v i : F) * (((v i)⁻¹ : F) * z i) := by rw [h]
          _ = z i := by rw [← mul_assoc]; simp
    exact hdist ▸ hP.2
  · rintro ⟨hw, hdist⟩
    obtain ⟨P, hPdeg, hPw⟩ := TauCeti.mem_grsCode.mp hw
    refine ⟨P, ?_, funext hPw⟩
    have hiff := Cslib.Code.mem_guruswamiSudan_johnson_iff (P := P)
      (w := fun i => ((v i)⁻¹ : F) * z i) hα hdim he
    dsimp only at hiff
    rw [hiff]
    refine ⟨Polynomial.mem_degreeLT.mp hPdeg, ?_⟩
    have hdist' : hammingDist (fun i => P.eval (α i)) (fun i => ((v i)⁻¹ : F) * z i) =
        hammingDist w z := by
      simp only [hammingDist]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not, ← hPw i]
      constructor
      · intro h
        calc (v i : F) * P.eval (α i) = (v i : F) * (((v i)⁻¹ : F) * z i) := by rw [h]
          _ = z i := by rw [← mul_assoc]; simp
      · intro h
        calc P.eval (α i) = ((v i)⁻¹ : F) * ((v i : F) * P.eval (α i)) := by
              rw [← mul_assoc]; simp
          _ = ((v i)⁻¹ : F) * z i := by rw [h]
    exact hdist' ▸ hdist

/-- The single-coordinate error distribution `𝒟_1` on `Alpha` (`lem:code`): `0` with probability
`1 - p`, and uniform over `Alpha \ {0}` with total probability `p`. -/
def dualSingleErrorDist (Alpha : Type*) [Fintype Alpha] [Zero Alpha] [DecidableEq Alpha]
    (hcard : 2 ≤ Fintype.card Alpha) (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Alpha :=
  have hne : (Finset.univ.erase (0 : Alpha)).Nonempty := by
    have : 0 < (Finset.univ.erase (0 : Alpha)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Alpha)), Finset.card_univ]
      omega
    exact Finset.card_pos.mp this
  (pBiasedBit p hp1).bind fun b =>
    if b then Cslib.Probability.PMF.uniformOfFinset (Finset.univ.erase (0 : Alpha)) hne
    else PMF.pure 0

theorem dualSingleErrorDist_zero {Alpha : Type*} [Fintype Alpha] [Zero Alpha] [DecidableEq Alpha]
    (hcard : 2 ≤ Fintype.card Alpha) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dualSingleErrorDist Alpha hcard p hp0 hp1 0).toReal = 1 - p := by
  simp only [dualSingleErrorDist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [Cslib.Probability.PMF.uniformOfFinset_apply, pBiasedBit_false hp0 hp1]

theorem dualSingleErrorDist_ne_zero {Alpha : Type*} [Fintype Alpha] [Zero Alpha]
    [DecidableEq Alpha] (hcard : 2 ≤ Fintype.card Alpha) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {e : Alpha} (he : e ≠ 0) :
    (dualSingleErrorDist Alpha hcard p hp0 hp1 e).toReal = p / (Fintype.card Alpha - 1 : ℕ) := by
  simp only [dualSingleErrorDist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, he, mul_zero, add_zero]
  simp only [Cslib.Probability.PMF.uniformOfFinset_apply,
    Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, ↓reduceIte,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Alpha)), Finset.card_univ,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, pBiasedBit_true hp0 hp1,
    div_eq_mul_inv]

/-- The product error distribution `𝒟_n` on `Alpha^n` (`lem:code`). -/
@[expose] def dualErrorDist (n : ℕ) (Alpha : Type*) [Fintype Alpha] [Zero Alpha] [DecidableEq Alpha]
    (hcard : 2 ≤ Fintype.card Alpha) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin n → Alpha) :=
  Cslib.Probability.PMF.pi fun _ : Fin n => dualSingleErrorDist Alpha hcard p hp0 hp1

theorem dualErrorDist_apply (n : ℕ) (Alpha : Type*) [Fintype Alpha] [Zero Alpha]
    [DecidableEq Alpha] (hcard : 2 ≤ Fintype.card Alpha) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Fin n → Alpha) :
    dualErrorDist n Alpha hcard p hp0 hp1 e =
      ∏ i : Fin n, dualSingleErrorDist Alpha hcard p hp0 hp1 (e i) := by
  simp [dualErrorDist, Cslib.Probability.PMF.pi_apply]

/-- The set `𝒢 = {e ∈ Alpha^n | hw(e) ≤ (p + ε) n}` of good error vectors (`lem:code`). -/
def goodErrors {n : ℕ} {Alpha : Type*} [Zero Alpha] [DecidableEq Alpha] (p ε : ℝ) :
    Set (Fin n → Alpha) :=
  {e | (hammingNorm e : ℝ) ≤ (p + ε) * n}

/-- **Claim `lem: good error`** (`main.tex:543-550`): for `p ≤ 0.04`, `ε = 0.01`, any good error
`e ∈ 𝒢`, and any nonzero dual codeword `y ∈ C_n^⊥ \ {0}`, we have
`hw(unfold(e) - unfold(y)) > (p + ε) * N`. -/
theorem good_error_dist_gt (P : CodeParams) {p : ℝ} (hp : p ≤ 0.04)
    {e y : Fin P.n → P.Alphabet} (he : e ∈ goodErrors p 0.01)
    (hy : y ∈ dualFoldedCode P.code) (hy0 : y ≠ 0) :
    (p + 0.01) * P.N < (hammingNorm (unfoldWord e - unfoldWord y) : ℝ) := by
  -- Step 1: `hw(unfold(e)) ≤ m * hw(e) ≤ (p + 0.01) * N`.
  have he_unfold : (hammingNorm (unfoldWord e) : ℝ) ≤ (p + 0.01) * P.N := by
    have hcard : hammingNorm (unfoldWord e) ≤ P.m * hammingNorm e := by
      let S := Finset.univ.filter fun t : Fin (P.n * P.m) => unfoldWord e t ≠ 0
      let T := (Finset.univ.filter fun i : Fin P.n => e i ≠ 0) ×ˢ (Finset.univ : Finset (Fin P.m))
      have hsub : S.image (foldIndexEquiv P.n P.m).symm ⊆ T := by
        intro ij hij
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hij
        have hne : unfoldWord e t ≠ 0 := (Finset.mem_filter.mp ht).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩
        intro he0
        apply hne
        simp [unfoldWord_apply, he0]
      calc hammingNorm (unfoldWord e)
          = S.card := rfl
        _ = (S.image (foldIndexEquiv P.n P.m).symm).card :=
            (Finset.card_image_of_injective _ (foldIndexEquiv P.n P.m).symm.injective).symm
        _ ≤ T.card := Finset.card_le_card hsub
        _ = hammingNorm e * P.m := by simp [T, hammingNorm]
        _ = P.m * hammingNorm e := mul_comm _ _
    have h1 : (hammingNorm (unfoldWord e) : ℝ) ≤ P.m * (hammingNorm e : ℝ) := by
      exact_mod_cast hcard
    have h2 : (P.n : ℝ) * (P.m : ℝ) = (P.N : ℝ) := by exact_mod_cast P.n_mul_m_eq_N
    have he' : (hammingNorm e : ℝ) ≤ (p + 0.01) * P.n := he
    calc (hammingNorm (unfoldWord e) : ℝ)
        ≤ P.m * (hammingNorm e : ℝ) := h1
      _ ≤ P.m * ((p + 0.01) * P.n) := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)
      _ = (p + 0.01) * ((P.n : ℝ) * P.m) := by ring
      _ = (p + 0.01) * P.N := by rw [h2]
  -- Step 2: `hw(unfold(y)) ≥ N - (N - (k + 1)) + 1 = k + 2 > 0.1 * N`.
  have hy_wt : P.k + 2 ≤ hammingNorm (unfoldWord y) := by
    rw [P.dualCode_eq_foldedGRS, mem_foldedLinearCode] at hy
    have hy_ne : unfoldWord y ≠ 0 := fun h0 => hy0 (by
      have := congrArg foldWord h0
      rw [foldWord_unfoldWord] at this
      exact this.trans (by ext i j; rfl))
    obtain ⟨f, hfdeg, hfy⟩ := TauCeti.mem_grsCode.mp hy
    have hf0 : f ≠ 0 := by
      intro h0
      apply hy_ne
      ext t
      simpa [h0] using (hfy t).symm
    have hroots : #{t : Fin (P.n * P.m) | f.eval (P.gen ^ (t : ℕ)) = 0} ≤ f.natDegree :=
      Cslib.Code.card_filter_eval_eq_zero_le P.injective_gen_pow hf0
    have hdeg_lt : f.natDegree < P.n * P.m - (P.k + 1) :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hfdeg)
    have hwt_eq : #{t : Fin (P.n * P.m) | f.eval (P.gen ^ (t : ℕ)) = 0} +
        hammingNorm (unfoldWord y) = P.n * P.m := by
      have hiff : ∀ t : Fin (P.n * P.m),
          unfoldWord y t = 0 ↔ f.eval (P.gen ^ (t : ℕ)) = 0 := by
        intro t
        rw [← hfy t, mul_eq_zero, or_iff_right (Units.ne_zero _)]
      have h1 : #{t : Fin (P.n * P.m) | unfoldWord y t = 0} =
          #{t : Fin (P.n * P.m) | f.eval (P.gen ^ (t : ℕ)) = 0} := by
        congr 1; ext t; simp [hiff]
      rw [← h1]
      simpa [hammingNorm] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (P.n * P.m)))) (fun t => unfoldWord y t = 0)
    have hN_eq := P.n_mul_m_eq_N
    have hk1 := P.k_add_one_le_N
    omega
  -- Step 3: triangle inequality `hw(unfold(y)) ≤ hw(unfold(e) - unfold(y)) + hw(unfold(e))`.
  have htri : hammingNorm (unfoldWord y) ≤
      hammingNorm (unfoldWord e - unfoldWord y) + hammingNorm (unfoldWord e) := by
    have h := hammingDist_triangle (unfoldWord y) (unfoldWord e) (0 : Fin (P.n * P.m) → P.Field)
    have h1 : hammingDist (unfoldWord y) (0 : Fin (P.n * P.m) → P.Field) =
        hammingNorm (unfoldWord y) := rfl
    have h2 : hammingDist (unfoldWord e) (0 : Fin (P.n * P.m) → P.Field) =
        hammingNorm (unfoldWord e) := rfl
    have h3 : hammingDist (unfoldWord y) (unfoldWord e) =
        hammingNorm (unfoldWord e - unfoldWord y) := by
      simp only [hammingDist, hammingNorm]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, ne_eq, not_iff_not]
      rw [sub_eq_zero, eq_comm]
    omega
  have hk_bound : (0.1 : ℝ) * P.N < (P.k + 2 : ℝ) := by
    have hdiv : P.N < 10 * P.k + 10 := by
      rw [CodeParams.k_eq]
      omega
    have hdivR : (P.N : ℝ) < 10 * (P.k : ℝ) + 10 := by exact_mod_cast hdiv
    linarith
  have htriR : (P.k + 2 : ℝ) ≤
      (hammingNorm (unfoldWord e - unfoldWord y) : ℝ) + (hammingNorm (unfoldWord e) : ℝ) := by
    exact_mod_cast (hy_wt.trans htri)
  have hNposR : (0 : ℝ) < (P.N : ℝ) := by exact_mod_cast P.N_pos
  nlinarith

/-- The deterministic dual decoder `Decode : Σ^n → Option Σ^n` (`lem:code`, `main.tex:528-530`):
unfolds `z`, runs `grsListDecode` for `C_n^⊥` with radius `e = ⌊(p + 0.01) * N⌋₊`, and returns
the unique codeword within Hamming distance `(p + 0.01) * N` (folded back to `Σ^n`), or `none`. -/
def dualDecode (P : CodeParams) (p : ℝ) (z : Fin P.n → P.Alphabet) :
    Option (Fin P.n → P.Alphabet) :=
  let e : ℕ := ⌊(p + 0.01) * P.N⌋₊
  let list := grsListDecode (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ))
    (TauCeti.grsNodalUnit P.injective_gen_pow) (P.n * P.m - (P.k + 1)) e (unfoldWord z)
  let cands := list.filter fun x => hammingDist (unfoldWord z) x ≤ e
  if h : cands.card = 1 then
    some (foldWord (Finset.card_eq_one.mp h).choose)
  else none

/-- **Claim `lem: unique decodability`** (`main.tex:553-564`): for `0 ≤ p ≤ 0.04`, any
`x ∈ C_n^⊥`, and any `e ∈ 𝒢`, `dualDecode P p (x + e) = some x`. -/
theorem dualDecode_eq_of_mem_goodErrors (P : CodeParams) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04)
    {x e : Fin P.n → P.Alphabet} (hx : x ∈ dualFoldedCode P.code) (he : e ∈ goodErrors p 0.01) :
    dualDecode P p (x + e) = some x := by
  classical
  set errRad : ℕ := ⌊(p + 0.01) * P.N⌋₊
  set dim : ℕ := P.n * P.m - (P.k + 1)
  have hN15 : 15 ≤ P.N := by
    have ht : 4 ≤ 2 ^ P.t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
    have hq : P.q = 2 ^ P.t * 2 ^ P.t := by rw [CodeParams.q_eq, two_mul, pow_add]
    have hq16 : 16 ≤ P.q := by nlinarith
    rw [CodeParams.N_eq]
    omega
  have hdim2 : 2 ≤ dim := by
    have hnm := P.n_mul_m_eq_N
    dsimp only [dim]; rw [CodeParams.k_eq]
    omega
  have herr_le : (errRad : ℝ) ≤ (p + 0.01) * P.N := Nat.floor_le (by positivity)
  have herr_le_half : (errRad : ℝ) ≤ 0.05 * P.N := by
    have hN0 : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
    nlinarith
  -- Johnson condition: `N * (dim - 1) < (N - errRad)^2`.
  have hjohnson : Fintype.card (Fin (P.n * P.m)) * (dim - 1) <
      (Fintype.card (Fin (P.n * P.m)) - errRad) ^ 2 := by
    rw [Fintype.card_fin, P.n_mul_m_eq_N]
    have hN_eq : P.n * P.m = P.N := P.n_mul_m_eq_N
    have hdim_le : ((dim - 1 : ℕ) : ℝ) ≤ 0.9 * P.N := by
      have h1 : P.N ≤ 10 * P.k + 9 := by rw [CodeParams.k_eq]; omega
      have h2 : dim - 1 = P.N - (P.k + 2) := by unfold dim; omega
      have h1R : (P.N : ℝ) ≤ 10 * (P.k : ℝ) + 9 := by exact_mod_cast h1
      have h2R : ((dim - 1 : ℕ) : ℝ) = (P.N : ℝ) - (P.k : ℝ) - 2 := by
        have hk2 : P.k + 2 ≤ P.N := by rw [CodeParams.k_eq]; omega
        rw [h2, Nat.cast_sub hk2]
        push_cast; ring
      linarith
    have herr_nat_le : errRad ≤ P.N := by
      have hN0 : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
      have : (errRad : ℝ) ≤ P.N := by nlinarith
      exact_mod_cast this
    have hNR : (0 : ℝ) < (P.N : ℝ) := by exact_mod_cast P.N_pos
    have hineqR : (P.N : ℝ) * ((dim - 1 : ℕ) : ℝ) < ((P.N - errRad : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sub herr_nat_le]
      nlinarith
    exact_mod_cast hineqR
  -- Show `unfoldWord x` is the unique element of `cands`.
  have hx_grs : unfoldWord x ∈
      TauCeti.grsCode (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ))
        (TauCeti.grsNodalUnit P.injective_gen_pow) dim := by
    rw [P.dualCode_eq_foldedGRS, mem_foldedLinearCode] at hx
    exact hx
  have hdist_x : hammingDist (unfoldWord x) (unfoldWord (x + e)) ≤ errRad := by
    have hdist_eq : hammingDist (unfoldWord x) (unfoldWord (x + e)) =
      hammingNorm (unfoldWord e) := by
      simp only [hammingDist, hammingNorm]
      congr 1; ext t
      have hadd : unfoldWord (x + e) t = unfoldWord x t + unfoldWord e t := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd]
      simp [eq_comm]
    rw [hdist_eq]
    have hcard : hammingNorm (unfoldWord e) ≤ P.m * hammingNorm e := by
      let S := Finset.univ.filter fun t : Fin (P.n * P.m) => unfoldWord e t ≠ 0
      let T := (Finset.univ.filter fun i : Fin P.n => e i ≠ 0) ×ˢ (Finset.univ : Finset (Fin P.m))
      have hsub : S.image (foldIndexEquiv P.n P.m).symm ⊆ T := by
        intro ij hij
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hij
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩
        intro he0
        exact (Finset.mem_filter.mp ht).2 (by simp [unfoldWord_apply, he0])
      calc hammingNorm (unfoldWord e) = S.card := rfl
        _ = (S.image (foldIndexEquiv P.n P.m).symm).card :=
            (Finset.card_image_of_injective _ (foldIndexEquiv P.n P.m).symm.injective).symm
        _ ≤ T.card := Finset.card_le_card hsub
        _ = P.m * hammingNorm e := by simp [T, hammingNorm, mul_comm]
    refine Nat.le_floor ?_
    have h1 : (hammingNorm (unfoldWord e) : ℝ) ≤ P.m * (hammingNorm e : ℝ) := by
      exact_mod_cast hcard
    have h2 : (P.n : ℝ) * P.m = P.N := by exact_mod_cast P.n_mul_m_eq_N
    have he' : (hammingNorm e : ℝ) ≤ (p + 0.01) * P.n := he
    calc (hammingNorm (unfoldWord e) : ℝ) ≤ P.m * (hammingNorm e : ℝ) := h1
      _ ≤ P.m * ((p + 0.01) * P.n) := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)
      _ = (p + 0.01) * ((P.n : ℝ) * P.m) := by ring
      _ = (p + 0.01) * P.N := by rw [h2]
  set list := grsListDecode (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ))
    (TauCeti.grsNodalUnit P.injective_gen_pow) dim errRad (unfoldWord (x + e))
  set cands := list.filter fun w => hammingDist (unfoldWord (x + e)) w ≤ errRad
  have hcands_eq : cands = {unfoldWord x} := by
    ext w
    simp only [cands, list, Finset.mem_filter, Finset.mem_singleton,
      mem_grsListDecode_iff P.injective_gen_pow _ hdim2 hjohnson]
    constructor
    · rintro ⟨⟨hw_grs, hdw⟩, _⟩
      by_contra hne
      have hy_mem : foldWord w - x ∈ dualFoldedCode P.code := by
        refine Submodule.sub_mem _ ?_ hx
        rw [P.dualCode_eq_foldedGRS, mem_foldedLinearCode, unfoldWord_foldWord]
        exact hw_grs
      have hy_ne : foldWord w - x ≠ 0 := by
        intro h0
        apply hne
        have := congrArg unfoldWord (sub_eq_zero.mp h0)
        simpa using this
      have hgt := good_error_dist_gt P hp he hy_mem hy_ne
      have hdist_eq : hammingNorm (unfoldWord e - unfoldWord (foldWord w - x)) =
          hammingDist w (unfoldWord (x + e)) := by
        simp only [hammingNorm, hammingDist]
        congr 1; ext t
        have h1 : unfoldWord (foldWord w - x) t = w t - unfoldWord x t := by
          change foldWord w _ _ - x _ _ = _
          simp [foldWord_apply, unfoldWord_apply]
        have h2 : unfoldWord (x + e) t = unfoldWord x t + unfoldWord e t := rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, h1, h2]
        constructor <;> intro h h0 <;> apply h
        · rw [h0]; ring
        · linear_combination -h0
      rw [hdist_eq] at hgt
      have hdwR : (hammingDist w (unfoldWord (x + e)) : ℝ) ≤ errRad := by exact_mod_cast hdw
      linarith
    · rintro rfl
      exact ⟨⟨hx_grs, hdist_x⟩, by rwa [hammingDist_comm]⟩
  unfold dualDecode
  dsimp only
  have hcard1 : cands.card = 1 := by rw [hcands_eq, Finset.card_singleton]
  change (if h : cands.card = 1 then some (foldWord (Finset.card_eq_one.mp h).choose) else none) =
    some x
  simp only [hcard1, ↓reduceDIte]
  congr 1
  have huniq : (Finset.card_eq_one.mp hcard1).choose = unfoldWord x := by
    set w₀ := (Finset.card_eq_one.mp hcard1).choose
    have hspec : cands = {w₀} := (Finset.card_eq_one.mp hcard1).choose_spec
    have hmem : w₀ ∈ ({unfoldWord x} : Finset _) := by
      rw [← hcands_eq, hspec]
      exact Finset.mem_singleton_self w₀
    exact Finset.mem_singleton.mp hmem
  rw [huniq, foldWord_unfoldWord]

/-- Chernoff tail bound (`equ: good errors`, `main.tex:539-541`): under `𝒟_n` with `p ≤ 0.04`,
`Pr[e ∉ 𝒢] ≤ exp (-n / 2700)`. -/
theorem prob_not_goodErrors_le (n : ℕ) (Alpha : Type*) [Fintype Alpha] [Zero Alpha]
    [DecidableEq Alpha] (hcard : 2 ≤ Fintype.card Alpha) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04) :
    ((dualErrorDist n Alpha hcard p hp0 (by linarith)).toOuterMeasure
      (goodErrors p 0.01)ᶜ).toReal ≤ Real.exp (-(n : ℝ) / 2700) := by
  classical
  let score : Fin n → Alpha → ℝ := fun _ e => if e = 0 then 0 else 1
  have hscore : ∀ i a, a ∈ (dualSingleErrorDist Alpha hcard p hp0 (by linarith)).support →
      score i a ∈ Set.Icc 0 1 := by
    intro _ a _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_i : ∀ i : Fin n,
      ∑ a : Alpha, (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal * score i a =
        p := by
    intro i
    have hsum1 : ∑ a : Alpha, (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    have hsplit :
        ∑ a : Alpha, (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal * score i a =
          (∑ a : Alpha, (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal) -
            (dualSingleErrorDist Alpha hcard p hp0 (by linarith) 0).toReal := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Alpha))]
      have h0 : score i 0 = 0 := by simp [score]
      have herase :
          ∑ a ∈ Finset.univ.erase (0 : Alpha),
            (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal * score i a =
          ∑ a ∈ Finset.univ.erase (0 : Alpha),
            (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
        simp [score, hne]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Alpha)), h0, mul_zero, zero_add, herase]
      ring
    rw [hsplit, hsum1, dualSingleErrorDist_zero hcard hp0 (by linarith)]
    ring
  set q : ℝ := max p ((p + 0.01) / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (by linarith) (le_max_right p _)
  have hp_le_q : p ≤ q := le_max_left p _
  have hq_le : q ≤ 0.04 := max_le hp (by linarith)
  have hmean_le :
      ∑ i : Fin n, ∑ a : Alpha,
        (dualSingleErrorDist Alpha hcard p hp0 (by linarith) a).toReal * score i a
        ≤ q * n := by
    simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set μ : ℝ := q * n
  set δ : ℝ := (p + 0.01 - q) / q
  have hδ0 : 0 ≤ δ := by
    apply div_nonneg _ hq_pos.le
    exact sub_nonneg.mpr (max_le (by linarith) (by linarith))
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one hq_pos]
    have hhalf : (p + 0.01) / 2 ≤ q := le_max_right p _
    linarith
  have hsub :
      (goodErrors p 0.01 : Set (Fin n → Alpha))ᶜ ⊆
        {e | (1 + δ) * μ ≤ ∑ i : Fin n, score i (e i)} := by
    intro e he
    have hgt : (p + 0.01) * n < (hammingNorm e : ℝ) := lt_of_not_ge he
    have hsum_eq : ∑ i : Fin n, score i (e i) = (hammingNorm e : ℝ) := by
      simp only [score, hammingNorm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmul : (1 + δ) * μ = (p + 0.01) * n := by
      dsimp only [δ, μ]
      field_simp
      ring
    rw [Set.mem_ofPred_eq, hsum_eq, hmul]
    exact hgt.le
  have hmono :
      ((dualErrorDist n Alpha hcard p hp0 (by linarith)).toOuterMeasure
        (goodErrors p 0.01)ᶜ).toReal ≤
        ((dualErrorDist n Alpha hcard p hp0 (by linarith)).toOuterMeasure
          {e | (1 + δ) * μ ≤ ∑ i : Fin n, score i (e i)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  refine hmono.trans <| (Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one _ score hscore
    hmean_le hδ0 hδ1).trans (Real.exp_le_exp.mpr ?_)
  have hprod : (n : ℝ) / 2700 ≤ δ ^ 2 * μ / 3 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (1 : ℝ) / 900 ≤ δ ^ 2 * q := by
      by_cases hp1 : p ≤ 0.01
      · have hq_eq : q = (p + 0.01) / 2 := max_eq_right (by linarith)
        have hδ_eq : δ = 1 := by
          dsimp only [δ]
          rw [hq_eq]
          have hpos' : (0 : ℝ) < (p + 0.01) / 2 := by linarith
          field_simp; ring
        rw [hδ_eq, one_pow, one_mul, hq_eq]
        linarith
      · push Not at hp1
        have hq_eq : q = p := max_eq_left (by linarith)
        have hδ_eq : δ = 0.01 / p := by
          dsimp only [δ]; rw [hq_eq]; ring
        rw [hδ_eq, hq_eq]
        have hp_pos : (0 : ℝ) < p := by linarith
        have hsimp : (0.01 / p) ^ 2 * p = (0.01 : ℝ) ^ 2 / p := by field_simp
        rw [hsimp, div_le_div_iff₀ (by norm_num) hp_pos]
        nlinarith
    have h2 : (n : ℝ) / 900 ≤ δ ^ 2 * μ := by
      dsimp only [μ]
      nlinarith
    linarith
  linarith

/-- **Part 2 of `lem:code`** (`main.tex:507-511`): for `0 ≤ p ≤ 0.04`, `dualDecode` uniquely
decodes `x ∈ C_n^⊥` corrupted by `e ~ 𝒟_n` with failure probability at most `exp(-n / 2700)`. -/
theorem code_dual_unique_decodable (P : CodeParams) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04) :
    have hcard : 2 ≤ Fintype.card P.Alphabet := by
      rw [P.card_alphabet]
      have hq : 16 ≤ P.q := by
        have : 4 ≤ 2 * P.t := by have := P.ht; omega
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 * P.t) := Nat.pow_le_pow_right (by norm_num) this
      exact le_trans (by norm_num) (Nat.le_self_pow P.m_pos.ne' P.q |>.trans' hq)
    1 - Real.exp (-(P.n : ℝ) / 2700) ≤
      ((dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith)).toOuterMeasure
        {e | ∀ x ∈ dualFoldedCode P.code, dualDecode P p (x + e) = some x}).toReal := by
  intro hcard
  have hsub : goodErrors p 0.01 ⊆
      {e : Fin P.n → P.Alphabet | ∀ x ∈ dualFoldedCode P.code, dualDecode P p (x + e) = some x} :=
    fun e he x hx => dualDecode_eq_of_mem_goodErrors P hp0 hp hx he
  have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith)) (goodErrors p 0.01)
  have h2 := prob_not_goodErrors_le P.n P.Alphabet hcard hp0 hp
  have h3 :
      ((dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith)).toOuterMeasure
        (goodErrors p 0.01)).toReal ≤
      ((dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith)).toOuterMeasure
        {e | ∀ x ∈ dualFoldedCode P.code, dualDecode P p (x + e) = some x}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  linarith

/-- **Part 1 of `lem:code`** (`main.tex:506`, `main.tex:516-521`): for sufficiently large `t`
(explicitly `t ≥ 2000`), the folded Reed–Solomon code `C_n` from `CodeParams` is
`(0.4, ⌊2^{n^{0.8}}⌋₊, ⌊2^{n^{0.9}}⌋₊)` list-recoverable. -/
theorem code_list_recoverable (P : CodeParams) (ht : 2000 ≤ P.t) :
    IsListRecoverableCode (P.code : Set (Fin P.n → P.Alphabet))
      (0.4 : ℝ) ⌊(2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ))⌋₊ ⌊(2 : ℝ) ^ ((P.n : ℝ) ^ (0.9 : ℝ))⌋₊ := by
  -- Instantiate `frs_list_recoverable` with `s = ⌊n^{0.89}⌋₊` and `r = ⌊n^{0.95}⌋₊`.
  set nR : ℝ := (P.n : ℝ)
  set qR : ℝ := (P.q : ℝ)
  set NR : ℝ := (P.N : ℝ)
  set mR : ℝ := (P.m : ℝ)
  set kR : ℝ := (P.k : ℝ)
  have ht200 : 200 ≤ P.t := by omega
  have h2t_ge : (2 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ P.t :=
    pow_le_pow_right₀ (by norm_num) ht200
  have hn_large : (10 : ℝ) ^ 50 ≤ nR := by
    have h2 : (10 : ℝ) ^ 50 + 1 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
    have h1 : (2 : ℝ) ^ P.t - 1 = nR := by
      dsimp only [nR]; rw [CodeParams.n_eq]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      simp
    linarith
  have hn_pos : (0 : ℝ) < nR := by linarith
  have h1_lt_n : (1 : ℝ) < nR := by linarith
  -- Choose `s = ⌊n^{0.89}⌋₊`, `r = ⌊n^{0.95}⌋₊`, `ℓ = ⌊2^{n^{0.8}}⌋₊`.
  set s : ℕ := ⌊nR ^ (0.89 : ℝ)⌋₊
  set r : ℕ := ⌊nR ^ (0.95 : ℝ)⌋₊
  set ℓ : ℕ := ⌊(2 : ℝ) ^ (nR ^ (0.8 : ℝ))⌋₊
  have hn089_ge : (10 : ℝ) ^ 40 ≤ nR ^ (0.89 : ℝ) := by
    calc (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 50) ^ (0.8 : ℝ) := by
          rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ nR ^ (0.8 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
      _ ≤ nR ^ (0.89 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_lt_n.le (by norm_num)
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hs_le_r : s ≤ r := by
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h1_lt_n.le (by norm_num))
  have hr_pos : 1 ≤ r := hs_pos.trans hs_le_r
  have hℓ_pos : 1 ≤ ℓ := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ?_).ne'
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hs_le_m : s ≤ P.m := by
    have h1 : (s : ℝ) ≤ nR ^ (0.89 : ℝ) := Nat.floor_le (by positivity)
    have h2 : nR ^ (0.89 : ℝ) ≤ nR := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1_lt_n.le (show (0.89 : ℝ) ≤ 1 by norm_num)
    have h3 : (P.n : ℝ) ≤ P.m := by
      have hnat : P.n ≤ P.m := by
        rw [CodeParams.n_eq, CodeParams.m_eq]
        exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
      exact_mod_cast hnat
    exact_mod_cast (h1.trans (h2.trans h3))
  have hk_pos : 1 ≤ P.k := by
    have : 10 ≤ P.N := by
      have h10R : (10 : ℝ) ≤ (P.n : ℝ) := by dsimp only [nR] at hn_large; linarith
      have : 10 ≤ P.n := by exact_mod_cast h10R
      rw [← P.n_mul_m_eq_N]
      have := P.m_pos
      nlinarith
    rw [CodeParams.k_eq]
    omega
  -- Key exponent ratios:
  -- 1. `n^{0.8} / (s + 1) ≤ 1 / n^{0.09} ≤ 10^{-4}`.
  have hs1_gt : nR ^ (0.89 : ℝ) < (s + 1 : ℝ) := by
    simpa [s] using Nat.lt_floor_add_one (nR ^ (0.89 : ℝ))
  have hexp_small : nR ^ (0.8 : ℝ) / (s + 1 : ℝ) ≤ (1 : ℝ) / 10000 := by
    rw [div_le_iff₀ (by positivity)]
    have hratio : nR ^ (0.8 : ℝ) * (10000 : ℝ) ≤ nR ^ (0.89 : ℝ) := by
      have h009 : (10000 : ℝ) ≤ nR ^ (0.09 : ℝ) := by
        calc (10000 : ℝ) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
          _ ≤ ((10 : ℝ) ^ 50) ^ (0.09 : ℝ) := by
            rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ nR ^ (0.09 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
      calc nR ^ (0.8 : ℝ) * 10000 ≤ nR ^ (0.8 : ℝ) * nR ^ (0.09 : ℝ) :=
            mul_le_mul_of_nonneg_left h009 (by positivity)
        _ = nR ^ ((0.8 : ℝ) + 0.09) := (Real.rpow_add hn_pos _ _).symm
        _ = nR ^ (0.89 : ℝ) := by norm_num
    linarith
  -- 2. `N / k ≤ 11` and `(N * ℓ / k)^{1 / (s + 1)} ≤ 2`.
  have hNk_le : NR / kR ≤ 11 := by
    have hN_ge : 100 ≤ P.N := by
      have h100R : (100 : ℝ) ≤ (P.n : ℝ) := by dsimp only [nR] at hn_large; linarith
      have : 100 ≤ P.n := by exact_mod_cast h100R
      rw [← P.n_mul_m_eq_N]; have := P.m_pos; nlinarith
    have h1 : P.N < 10 * P.k + 10 := by rw [CodeParams.k_eq]; omega
    have h2 : 10 ≤ P.k := by rw [CodeParams.k_eq]; omega
    have h1R : NR < 10 * kR + 10 := by dsimp only [NR, kR]; exact_mod_cast h1
    have h2R : 10 ≤ kR := by dsimp only [kR]; exact_mod_cast h2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfactor_le_two : ((NR * (ℓ : ℝ)) / kR) ^ (1 / (s + 1 : ℝ)) ≤ 2 := by
    have hℓ_le : (ℓ : ℝ) ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) := Nat.floor_le (by positivity)
    have hbase : (NR * (ℓ : ℝ)) / kR ≤ (2 : ℝ) ^ (4 + nR ^ (0.8 : ℝ)) := by
      have h11 : (11 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      calc (NR * (ℓ : ℝ)) / kR = (NR / kR) * (ℓ : ℝ) := by ring
        _ ≤ 11 * (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) :=
            mul_le_mul hNk_le hℓ_le (Nat.cast_nonneg _) (by norm_num)
        _ ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) :=
            mul_le_mul_of_nonneg_right h11 (by positivity)
        _ = (2 : ℝ) ^ (4 + nR ^ (0.8 : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
    have hpow_le : (4 + nR ^ (0.8 : ℝ)) / (s + 1 : ℝ) ≤ 1 := by
      have h4 : (4 : ℝ) / (s + 1 : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (8 : ℝ) ≤ (s + 1 : ℝ) := by linarith
        linarith
      rw [add_div]
      linarith
    calc ((NR * (ℓ : ℝ)) / kR) ^ (1 / (s + 1 : ℝ))
        ≤ ((2 : ℝ) ^ (4 + nR ^ (0.8 : ℝ))) ^ (1 / (s + 1 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (2 : ℝ) ^ ((4 + nR ^ (0.8 : ℝ)) * (1 / (s + 1 : ℝ))) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          simpa [div_eq_mul_inv] using hpow_le
      _ = 2 := Real.rpow_one 2
  -- Verify Guruswami–Rudra inequality (1) and (2).
  have hGR1 :
      (1 + (s : ℝ) / r) * (((Fintype.card P.Field - 1 : ℕ) * ℓ * P.k ^ s : ℕ) : ℝ) ^
        (1 / (s + 1 : ℝ)) / ((P.m - s + 1 : ℕ) : ℝ) ≤
        (0.4 : ℝ) * (Fintype.card P.Field - 1 : ℕ) / P.m := by
    have hN_card : Fintype.card P.Field - 1 = P.N := by rw [P.card_field]; rfl
    rw [hN_card]
    have hsr : (s : ℝ) / r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hs_le_r)
    have hsplit : (((P.N * ℓ * P.k ^ s : ℕ) : ℝ)) ^ (1 / (s + 1 : ℝ)) =
        kR * ((NR * (ℓ : ℝ)) / kR) ^ (1 / (s + 1 : ℝ)) := by
      have hk0 : (0 : ℝ) < kR := by dsimp only [kR]; exact_mod_cast hk_pos
      have heq : ((P.N * ℓ * P.k ^ s : ℕ) : ℝ) = kR ^ (s + 1) * ((NR * (ℓ : ℝ)) / kR) := by
        push_cast [NR, kR]
        field_simp
        ring
      rw [heq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast kR,
        ← Real.rpow_mul hk0.le]
      have : ((s + 1 : ℕ) : ℝ) * (1 / (s + 1 : ℝ)) = 1 := by push_cast; field_simp
      rw [this, Real.rpow_one]
    have hnum_le : (1 + (s : ℝ) / r) * (((P.N * ℓ * P.k ^ s : ℕ) : ℝ)) ^ (1 / (s + 1 : ℝ)) ≤
        4 * kR := by
      rw [hsplit]
      calc (1 + (s : ℝ) / r) * (kR * ((NR * (ℓ : ℝ)) / kR) ^ (1 / (s + 1 : ℝ)))
          ≤ 2 * (kR * 2) := by
            have hk0 : (0 : ℝ) ≤ kR := Nat.cast_nonneg _
            have h1 : 1 + (s : ℝ) / r ≤ 2 := by linarith
            gcongr
        _ = 4 * kR := by ring
    have hk_le : kR ≤ 0.1 * NR := by
      have : 10 * P.k ≤ P.N := Nat.mul_div_le P.N 10
      have : 10 * kR ≤ NR := by dsimp only [kR, NR]; exact_mod_cast this
      linarith
    have hden_ge : 0.99 * mR ≤ ((P.m - s + 1 : ℕ) : ℝ) := by
      have hs_le_001 : (s : ℝ) ≤ 0.01 * mR := by
        have h1 : (s : ℝ) ≤ nR ^ (0.89 : ℝ) := Nat.floor_le (by positivity)
        have h2 : nR ^ (0.89 : ℝ) ≤ 0.01 * nR := by
          have h011 : (100 : ℝ) ≤ nR ^ (0.11 : ℝ) := by
            calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ ((10 : ℝ) ^ 50) ^ (0.11 : ℝ) := by
                rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ ≤ nR ^ (0.11 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
          have hmul : nR ^ (0.89 : ℝ) * 100 ≤ nR := by
            calc nR ^ (0.89 : ℝ) * 100 ≤ nR ^ (0.89 : ℝ) * nR ^ (0.11 : ℝ) :=
                  mul_le_mul_of_nonneg_left h011 (by positivity)
              _ = nR ^ ((0.89 : ℝ) + 0.11) := (Real.rpow_add hn_pos _ _).symm
              _ = nR := by norm_num
          linarith
        have hnm_le : nR ≤ mR := by
          have hnat : P.n ≤ P.m := by
            rw [CodeParams.n_eq, CodeParams.m_eq]
            exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
          dsimp only [nR, mR]; exact_mod_cast hnat
        linarith
      have hcast : ((P.m - s + 1 : ℕ) : ℝ) = mR - (s : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hs_le_m]; simp [mR]
      rw [hcast]
      linarith
    have hsr_tiny : (s : ℝ) / r ≤ 0.1 := by
      have hr_ge : 10 * (s : ℝ) ≤ (r : ℝ) := by
        have h1 : (s : ℝ) ≤ nR ^ (0.89 : ℝ) := Nat.floor_le (by positivity)
        have h2 : nR ^ (0.95 : ℝ) - 1 < (r : ℝ) := by
          have hlt := Nat.lt_floor_add_one (nR ^ (0.95 : ℝ))
          change nR ^ (0.95 : ℝ) < (r : ℝ) + 1 at hlt
          linarith
        have h006 : (100 : ℝ) ≤ nR ^ (0.06 : ℝ) := by
          calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ ((10 : ℝ) ^ 50) ^ (0.06 : ℝ) := by
              rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ nR ^ (0.06 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
        have h3 : 100 * nR ^ (0.89 : ℝ) ≤ nR ^ (0.95 : ℝ) := by
          calc 100 * nR ^ (0.89 : ℝ) ≤ nR ^ (0.06 : ℝ) * nR ^ (0.89 : ℝ) :=
                mul_le_mul_of_nonneg_right h006 (by positivity)
            _ = nR ^ ((0.06 : ℝ) + 0.89) := (Real.rpow_add hn_pos _ _).symm
            _ = nR ^ (0.95 : ℝ) := by norm_num
        linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hnum_sharp : (1 + (s : ℝ) / r) * (((P.N * ℓ * P.k ^ s : ℕ) : ℝ)) ^ (1 / (s + 1 : ℝ)) ≤
        2.2 * kR := by
      rw [hsplit]
      calc (1 + (s : ℝ) / r) * (kR * ((NR * (ℓ : ℝ)) / kR) ^ (1 / (s + 1 : ℝ)))
          ≤ 1.1 * (kR * 2) := by
            have hk0 : (0 : ℝ) ≤ kR := Nat.cast_nonneg _
            have h1 : 1 + (s : ℝ) / r ≤ 1.1 := by linarith
            gcongr
        _ = 2.2 * kR := by ring
    have hm_posR : (0 : ℝ) < mR := by dsimp only [mR]; exact_mod_cast P.m_pos
    have hden_pos : (0 : ℝ) < ((P.m - s + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos hm_posR]
    change _ * mR ≤ 0.4 * NR * ((P.m - s + 1 : ℕ) : ℝ)
    have hNR0 : (0 : ℝ) ≤ NR := Nat.cast_nonneg _
    nlinarith
  have hGR2 :
      ((r + s : ℕ) : ℝ) * (((Fintype.card P.Field - 1 : ℕ) * ℓ : ℝ) / P.k) ^ (1 / (s + 1 : ℝ)) <
        (Fintype.card P.Field : ℝ) := by
    rw [P.card_field]
    have hN_card : (P.q - 1 : ℕ) = P.N := rfl
    rw [hN_card]
    have hr_le : (r : ℝ) ≤ nR :=
      (Nat.floor_le (by positivity)).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le h1_lt_n.le (show (0.95 : ℝ) ≤
          1 by norm_num))
    have hs_le : (s : ℝ) ≤ nR := (by exact_mod_cast hs_le_r : (s : ℝ) ≤ r).trans hr_le
    have h4n_lt_q : 4 * nR < qR := by
      have hq_eq : qR = (nR + 1) ^ 2 := by
        dsimp only [qR, nR]; rw [CodeParams.q_eq, CodeParams.n_eq]
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast [two_mul, pow_add]
        ring
      rw [hq_eq]
      nlinarith
    calc ((r + s : ℕ) : ℝ) * (((P.N : ℝ) * (ℓ : ℝ)) / P.k) ^ (1 / (s + 1 : ℝ))
        ≤ (2 * nR) * 2 := by
          have hrs : ((r + s : ℕ) : ℝ) ≤ 2 * nR := by push_cast; linarith
          exact mul_le_mul hrs hfactor_le_two (by positivity) (by positivity)
      _ = 4 * nR := by ring
      _ < qR := h4n_lt_q
  -- Finally show `q ^ s ≤ ⌊2^{n^{0.9}}⌋₊`.
  have hL_ge : Fintype.card P.Field ^ s ≤ ⌊(2 : ℝ) ^ (nR ^ (0.9 : ℝ))⌋₊ := by
    rw [P.card_field]
    refine Nat.le_floor ?_
    have hq_pow : (P.q : ℝ) ^ s = (2 : ℝ) ^ ((2 * P.t * s : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      change (((2 ^ (2 * P.t) : ℕ) : ℝ)) ^ s = (2 : ℝ) ^ (2 * P.t * s)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    push_cast
    rw [hq_pow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h2t_le : (2 * P.t : ℝ) ≤ nR ^ (0.01 : ℝ) := by
      -- Show `(2 * t) ^ 100 ≤ n = 2 ^ t - 1` for `t ≥ 2000`.
      have hpow_nat : (2 * P.t) ^ 100 ≤ P.n := by
        have h2t_le_pow : 2 * P.t ≤ 2 ^ (P.t / 100 - 1) := by
          have hgen : ∀ a : ℕ, 20 ≤ a → 200 * (a + 1) ≤ 2 ^ (a - 1) := by
            intro a ha
            induction a with
            | zero => omega
            | succ a iha =>
              by_cases ha20 : a < 20
              · have : a = 19 := by omega
                subst this; norm_num
              · have hih := iha (by omega)
                have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
                  conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
                have hstep : 200 * (a + 1 + 1) ≤ 2 * (200 * (a + 1)) := by omega
                have hmul : 2 * (200 * (a + 1)) ≤ 2 * 2 ^ (a - 1) := Nat.mul_le_mul_left 2 hih
                calc 200 * (a + 1 + 1) ≤ 2 * 2 ^ (a - 1) := hstep.trans hmul
                  _ = 2 ^ a := hpow.symm
          have h1 : 20 ≤ P.t / 100 := by omega
          have h2 := hgen (P.t / 100) h1
          have h3 : P.t < 100 * (P.t / 100 + 1) := by omega
          omega
        have h100 : (2 * P.t) ^ 100 ≤ 2 ^ (100 * (P.t / 100 - 1)) := by
          calc (2 * P.t) ^ 100 ≤ (2 ^ (P.t / 100 - 1)) ^ 100 := Nat.pow_le_pow_left h2t_le_pow 100
            _ = 2 ^ ((P.t / 100 - 1) * 100) := (pow_mul _ _ _).symm
            _ = 2 ^ (100 * (P.t / 100 - 1)) := by rw [mul_comm]
        have hlt_t : 100 * (P.t / 100 - 1) + 1 ≤ P.t := by omega
        have hpow_le : 2 ^ (100 * (P.t / 100 - 1)) * 2 ≤ 2 ^ P.t := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) hlt_t
        have hpos2 : 1 ≤ 2 ^ (100 * (P.t / 100 - 1)) := Nat.one_le_pow _ _ (by norm_num)
        rw [CodeParams.n_eq]
        omega
      have hpow_real : (2 * P.t : ℝ) ^ (100 : ℕ) ≤ nR := by dsimp only [nR]; exact_mod_cast hpow_nat
      calc (2 * P.t : ℝ) = ((2 * P.t : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ nR ^ (0.01 : ℝ) := Real.rpow_le_rpow (by positivity) hpow_real (by norm_num)
    have hs_le : (s : ℝ) ≤ nR ^ (0.89 : ℝ) := Nat.floor_le (by positivity)
    push_cast
    calc (2 : ℝ) * (P.t : ℝ) * (s : ℝ) ≤ nR ^ (0.01 : ℝ) * nR ^ (0.89 : ℝ) :=
          mul_le_mul h2t_le hs_le (Nat.cast_nonneg _) (by positivity)
      _ = nR ^ ((0.01 : ℝ) + 0.89) := (Real.rpow_add hn_pos _ _).symm
      _ = nR ^ (0.9 : ℝ) := by norm_num
  have hfrs := frs_list_recoverable P.gen_ne_zero (by rw [P.card_field]; exact P.orderOf_gen)
    (by rw [P.card_field]; exact P.n_mul_m_eq_N) hk_pos hℓ_pos hr_pos hs_pos hs_le_m
    (ζ := 0.4) (by norm_num) (by simpa [Nat.cast_mul, Nat.cast_pow] using hGR1) hGR2
  intro S hS
  exact (hfrs S hS).trans hL_ge

end GRSDecodingAndLemCode

/-! ### 5. Formalization Note witness (`main.tex:384`) -/

section FormalizationNoteWitness

/-- Witness for the Formalization Note on `main.tex:384`: replacing `f(γ^0) = f(1)` by `f(0)` in
the first coordinate of the Reed–Solomon evaluation sequence breaks the `γ`-shift invariance
`(f(γ^0), f(γ^1), …) ↦ (f(γ^1), f(γ^2), …)` required for folded Reed–Solomon list-recovery
(`lem: list recover of FRS`). Over `𝔽_4` (or `ZMod 5` with generator `γ = 2`), `0 ≠ γ^0 = 1`, so
`f(X) = X` evaluates to `0` at `0` while `f(1) = 1`. -/
theorem rs_zero_eval_ne_pow_zero {F : Type*} [Field F] (γ : F) :
    (X : F[X]).eval 0 ≠ (X : F[X]).eval (γ ^ 0) := by
  simp

end FormalizationNoteWitness

end Papers.arxiv_2411_03296
