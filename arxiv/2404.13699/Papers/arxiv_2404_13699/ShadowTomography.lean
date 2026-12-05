module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.QuantumOR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aaronson's Shadow Tomography Theorem

This module provides a complete, unconditional proof of Aaronson's shadow tomography theorem
(Theorem 1 / `lem:ST` in `arXiv:2404.13699`, `main.tex:1123`) under standard Lean axioms,
combining `mmwu_mistake_bound` (`GoldenThompson.lean`) with dyadic-interval binary search over
amplified Quantum OR tests (`QuantumOR.lean`).

## Main results

* `Papers.arxiv_2404_13699.shadow_tomography` (`lem:ST`, `main.tex:1123`): unconditional proof of
  Aaronson's shadow tomography theorem with explicit copy complexity
  `t = O(((log(1/ω) + log log d + log log M + log(1/ε) + 1) / ε^4) * log^4 M * log d)`.
* `Papers.arxiv_2404_13699.shadowTomographySolvable_mono_copies`: monotonicity of shadow
  tomography solvability in the number of copies `t`.
-/

namespace Papers.arxiv_2404_13699

public section

open Matrix Cslib.Quantum Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

/-! ### Dyadic Binary-Search + MMWU Protocol State Machine -/

/-- Classical state tracked across rounds of the MMWU shadow tomography protocol. -/
private structure STState (ι : Type*) [Fintype ι] [DecidableEq ι] where
  done : Bool
  exponent : Matrix ι ι ℂ

/-- Candidate key index extracted from the `K` binary-search outcomes `bits : Fin K → Bool`. -/
private def dyadicLo (K : ℕ) (bits : Fin K → Bool) : ℕ :=
  ∑ s : Fin K, if bits s then 0 else 2 ^ (K - 1 - s.1)

private def dyadicPrefixLo (K : ℕ) {u : ℕ} (bits : Fin u → Bool) : ℕ :=
  ∑ s : Fin u, if bits s then 0 else 2 ^ (K - 1 - s.1)

private theorem dyadicPrefixLo_zero (K : ℕ) (bits : Fin 0 → Bool) :
    dyadicPrefixLo K bits = 0 := by
  simp [dyadicPrefixLo]

private theorem dyadicPrefixLo_succ (K : ℕ) {u : ℕ} (bits : Fin (u + 1) → Bool) :
    dyadicPrefixLo K bits =
      dyadicPrefixLo K (fun i : Fin u => bits i.castSucc) +
        (if bits (Fin.last u) then 0 else 2 ^ (K - 1 - u)) := by
  simp [dyadicPrefixLo, Fin.sum_univ_castSucc]

private theorem dyadicPrefixLo_congr (K : ℕ) {u v : ℕ} (h : u = v)
    (b₁ : Fin u → Bool) (b₂ : Fin v → Bool)
    (hb : ∀ (i : ℕ) (hi₁ : i < u) (hi₂ : i < v), b₁ ⟨i, hi₁⟩ = b₂ ⟨i, hi₂⟩) :
    dyadicPrefixLo K b₁ = dyadicPrefixLo K b₂ := by
  subst h
  congr 1; funext j; exact hb j.1 j.2 j.2

/-- Update the MMWU cumulative exponent given a completed round's `K + 1` boolean test outcomes. -/
private noncomputable def stepRound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K : ℕ) (η : ℝ)
    (st : STState ι) (roundBits : Fin (K + 1) → Bool) : STState ι :=
  if st.done then st
  else if !roundBits 0 then
    { st with done := true }
  else
    let lo := dyadicLo K (fun i : Fin K => roundBits ⟨i.1 + 1, by omega⟩)
    let Mstep := if hlo : lo < m then -Q ⟨lo, hlo⟩ else 0
    { done := false, exponent := st.exponent + ((-η : ℝ) : ℂ) • Mstep }

/-- Compute the MMWU state entering round `r` from the prefix of `r * (K + 1)` earlier outcomes. -/
private noncomputable def stateAtRound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K : ℕ) (η : ℝ) :
    (r : ℕ) → (Fin (r * (K + 1)) → Bool) → STState ι
  | 0, _ => ⟨false, 0⟩
  | r + 1, hist =>
    let prev := stateAtRound Q K η r (fun i => hist ⟨i.1, by nlinarith [i.2]⟩)
    let roundBits : Fin (K + 1) → Bool := fun j => hist ⟨r * (K + 1) + j.1, by nlinarith [j.2]⟩
    stepRound Q K η prev roundBits

private theorem stateAtRound_exponent_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (hQ0 : ∀ k, (Q k).PosSemidef) (K : ℕ) (η : ℝ) :
    ∀ (r : ℕ) (hist : Fin (r * (K + 1)) → Bool), (stateAtRound Q K η r hist).exponent.IsHermitian
  | 0, _ => Matrix.isHermitian_zero
  | r + 1, hist => by
    have ih := stateAtRound_exponent_isHermitian Q hQ0 K η r
      (fun i => hist ⟨i.1, by nlinarith [i.2]⟩)
    simp only [stateAtRound, stepRound]
    split_ifs with h1 h2 h3
    · exact ih
    · exact ih
    · refine ih.add ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        conjTranspose_neg, (hQ0 _).isHermitian.eq]
    · refine ih.add ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        conjTranspose_zero]

private theorem stateAtRound_prefix_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K : ℕ) (η : ℝ) :
    ∀ (r : ℕ) (h₁ h₂ : Fin (r * (K + 1)) → Bool),
      (∀ i, h₁ i = h₂ i) → stateAtRound Q K η r h₁ = stateAtRound Q K η r h₂
  | 0, _, _, _ => rfl
  | r + 1, h₁, h₂, heq => by
    have hprev := stateAtRound_prefix_indep Q K η r
      (fun i => h₁ ⟨i.1, by nlinarith [i.2]⟩) (fun i => h₂ ⟨i.1, by nlinarith [i.2]⟩)
      (fun i => heq _)
    have hrb : (fun j : Fin (K + 1) => h₁ ⟨r * (K + 1) + j.1, by nlinarith [j.2]⟩) =
        (fun j : Fin (K + 1) => h₂ ⟨r * (K + 1) + j.1, by nlinarith [j.2]⟩) :=
      funext fun j => heq _
    simp only [stateAtRound, hprev, hrb]

private theorem stateAtRound_done_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K : ℕ) (η : ℝ)
    {R : ℕ} (w : Fin (R * (K + 1)) → Bool) :
    ∀ {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2R : r₂ ≤ R),
      (stateAtRound Q K η r₁ (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.mul_le_mul_right (K + 1) (h12.trans h2R))⟩)).done = true →
        stateAtRound Q K η r₂ (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2
          (Nat.mul_le_mul_right (K + 1) h2R)⟩) =
          stateAtRound Q K η r₁ (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2
            (Nat.mul_le_mul_right (K + 1) (h12.trans h2R))⟩) := by
  intro r₁ r₂ h12 h2R hdone
  induction h12 with
  | refl => rfl
  | @step r h1r ih =>
    have hrR : r ≤ R := Nat.le_of_succ_le h2R
    have hprev := ih hrR hdone
    simp only [stateAtRound, stepRound]
    rw [stateAtRound_prefix_indep Q K η r _
      (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.mul_le_mul_right (K + 1) hrR)⟩) (fun _ => rfl),
      hprev, hdone]
    simp

private theorem stateAtRound_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K : ℕ) (η : ℝ)
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (h₁ : Fin (r₁ * (K + 1)) → Bool) (h₂ : Fin (r₂ * (K + 1)) → Bool)
    (heq : ∀ (i : Fin (r₁ * (K + 1))), h₁ i = h₂ ⟨i.1, hr ▸ i.2⟩) :
    stateAtRound Q K η r₁ h₁ = stateAtRound Q K η r₂ h₂ := by
  subst hr
  exact stateAtRound_prefix_indep Q K η r₁ h₁ h₂ heq

/-- Stage specification `(inactive, st, S, θ)` for stage `s < R * (K + 1)` given earlier
outcomes. -/
private noncomputable def stStageSpec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (K R : ℕ) (ε Δ η : ℝ)
    (s : Fin (R * (K + 1))) (hist : Fin s.1 → Bool) :
    Bool × STState ι × Finset (Fin m) × ℝ :=
  let r : ℕ := s.1 / (K + 1)
  let u : ℕ := s.1 % (K + 1)
  have hr_le : r * (K + 1) ≤ s.1 := Nat.div_mul_le_self s.1 (K + 1)
  let st := stateAtRound Q K η r (fun i => hist ⟨i.1, Nat.lt_of_lt_of_le i.2 hr_le⟩)
  if st.done then (true, st, ∅, 0)
  else if hu0 : u = 0 then
    (false, st, Finset.univ, ε)
  else
    have hr0_lt : r * (K + 1) < s.1 := by
      have hdm := Nat.div_add_mod s.1 (K + 1)
      have : r * (K + 1) + u = s.1 := by rw [mul_comm]; exact hdm
      omega
    if !hist ⟨r * (K + 1), hr0_lt⟩ then
      (true, st, ∅, 0)
    else
      let v : ℕ := u - 1
      let prevBits : Fin v → Bool := fun j =>
        hist ⟨r * (K + 1) + (1 + j.1), by
          have hdm := Nat.div_add_mod s.1 (K + 1)
          have : r * (K + 1) + u = s.1 := by rw [mul_comm]; exact hdm
          omega⟩
      let lo := dyadicPrefixLo K prevBits
      let Sleft : Finset (Fin m) :=
        Finset.univ.filter fun k : Fin m => lo ≤ k.1 ∧ k.1 < lo + 2 ^ (K - 1 - v)
      (false, st, Sleft, ε - ((v + 1 : ℕ) : ℝ) * Δ)

private noncomputable def stStagePOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (hQ0 : ∀ k, (Q k).PosSemidef) (hQ1 : ∀ k, Q k ≤ 1)
    (K R B L : ℕ) (ε Δ η : ℝ) (s : Fin (R * (K + 1))) (hist : Fin s.1 → Bool) :
    POVM Bool (Fin (L * B) → ι) :=
  let sp := stStageSpec Q K R ε Δ η s hist
  if sp.1 then binaryPOVM 1 Matrix.PosSemidef.one le_rfl
  else
    let σ := gibbsDensity sp.2.1.exponent
    let q : Fin m → ℝ := fun k => (Q k * σ).trace.re
    ampORPOVM Q hQ0 hQ1 q B L Δ sp.2.2.1 sp.2.2.2

private theorem round_idx_lt {r R K : ℕ} (hr : r < R) (j : ℕ) (hj : j < K + 1) :
    r * (K + 1) + j < R * (K + 1) := by
  have h1 : (r + 1) * (K + 1) ≤ R * (K + 1) := Nat.mul_le_mul_right (K + 1) hr
  have h2 : (r + 1) * (K + 1) = r * (K + 1) + (K + 1) := by ring
  omega

/-- Deterministic correctness of a bad-free outcome string `w : Fin (R * (K + 1)) → Bool`. -/
private theorem st_good_run_accurate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℕ} (E : Fin M → Matrix ι ι ℂ) (hE : ∀ j, (E j).PosSemidef ∧ E j ≤ 1)
    {K R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm_le_pow : 2 * M ≤ 2 ^ K)
    (hR_gt : 16 * Real.log (Fintype.card ι : ℝ) / ε ^ 2 < (R : ℝ))
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (w : Fin (R * (K + 1)) → Bool) :
    let m := 2 * M
    let Q : Fin m → Matrix ι ι ℂ := fun k =>
      if hk : k.1 < M then E ⟨k.1, hk⟩ else 1 - E ⟨k.1 - M, by omega⟩
    let Δ := ε / (2 * ((K + 1 : ℕ) : ℝ))
    let η := ε / 4
    let bad : (s : Fin (R * (K + 1))) → (Fin s.1 → Bool) → Bool → Prop := fun s hist b =>
      let sp := stStageSpec Q K R ε Δ η s hist
      if sp.1 then False
      else
        let σ := gibbsDensity sp.2.1.exponent
        let q : Fin m → ℝ := fun k => (Q k * σ).trace.re
        ((∃ k ∈ sp.2.2.1, q k + sp.2.2.2 ≤ (Q k * ρ).trace.re) ∧ b = false) ∨
        ((∀ k ∈ sp.2.2.1, (Q k * ρ).trace.re ≤ q k + sp.2.2.2 - Δ) ∧ b = true)
    (∀ s : Fin (R * (K + 1)), ¬bad s (prefixBits w s) (w s)) →
      ∀ j : Fin M,
        |(E j * gibbsDensity (stateAtRound Q K η R w).exponent).trace.re - (E j * ρ).trace.re| ≤
          ε := by
  intro m Q Δ η bad hgood
  have hQ0 : ∀ k, (Q k).PosSemidef := fun k => by
    dsimp only [Q]; split_ifs with hk
    · exact (hE _).1
    · exact Matrix.le_iff.mp (hE _).2
  have hQ1 : ∀ k, Q k ≤ 1 := fun k => by
    dsimp only [Q]; split_ifs with hk
    · exact (hE _).2
    · rw [Matrix.le_iff]; simpa using (hE _).1
  have hΔ0 : 0 < Δ := by positivity
  let wPrefix (r : ℕ) (hr : r ≤ R) : Fin (r * (K + 1)) → Bool :=
    fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.mul_le_mul_right (K + 1) hr)⟩
  -- Helper: active non-terminating round finds a key `lo < m` with mistake `≥ ε / 2`
  have hround_mistake : ∀ (r : ℕ) (hr : r < R),
      (stateAtRound Q K η r (wPrefix r hr.le)).done = false →
      w ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩ = true →
        let st := stateAtRound Q K η r (wPrefix r hr.le)
        let lo := dyadicLo K (fun i : Fin K =>
          w ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩)
        ∃ hlo : lo < m,
          ε / 2 ≤ (Q ⟨lo, hlo⟩ * ρ).trace.re -
            (Q ⟨lo, hlo⟩ * gibbsDensity st.exponent).trace.re := by
    intro r hr hnotdone hw0
    set st := stateAtRound Q K η r (wPrefix r hr.le)
    set σ := gibbsDensity st.exponent
    set q : Fin m → ℝ := fun k => (Q k * σ).trace.re
    have hex0 : ∃ k : Fin m, q k + (ε - Δ) < (Q k * ρ).trace.re := by
      let s0 : Fin (R * (K + 1)) := ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩
      have hdiv : s0.1 / (K + 1) = r := Nat.mul_div_cancel r (Nat.succ_pos K)
      have hmod : s0.1 % (K + 1) = 0 := Nat.mul_mod_left r (K + 1)
      have hsp : stStageSpec Q K R ε Δ η s0 (prefixBits w s0) = (false, st, Finset.univ, ε) := by
        simp only [stStageSpec, hmod, ↓reduceDIte]
        have hst_eq :
            stateAtRound Q K η (s0.1 / (K + 1))
              (fun i => prefixBits w s0 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.div_mul_le_self _ _)⟩) =
              st :=
          stateAtRound_congr Q K η hdiv _ (wPrefix r hr.le) (fun i => prefixBits_apply w s0 _)
        rw [hst_eq]
        simp [hnotdone]
      have hns0 := hgood s0
      by_contra hnone
      push Not at hnone
      apply hns0
      simp only [bad, hsp, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨fun k _ => by linarith [hnone k], hw0⟩
    have hdyadic : ∀ (u : ℕ) (hu : u ≤ K),
        let lo := dyadicPrefixLo K (fun j : Fin u =>
          w ⟨r * (K + 1) + (1 + j.1), round_idx_lt (K := K) hr (1 + j.1) (by have := j.2; omega)⟩)
        ∃ k : Fin m, lo ≤ k.1 ∧ k.1 < lo + 2 ^ (K - u) ∧
          q k + (ε - ((u + 1 : ℕ) : ℝ) * Δ) < (Q k * ρ).trace.re := by
      intro u
      induction u with
      | zero =>
        intro _
        rw [dyadicPrefixLo_zero]
        obtain ⟨k, hk⟩ := hex0
        refine ⟨k, Nat.zero_le _, ?_, ?_⟩
        · simp only [Nat.sub_zero, zero_add]; exact Nat.lt_of_lt_of_le k.2 hm_le_pow
        · simpa using hk
      | succ v ih =>
        intro hv1
        have hv : v < K := by omega
        obtain ⟨k, hklo, hkhi, hkgap⟩ := ih hv.le
        let prevBits : Fin v → Bool := fun j =>
          w ⟨r * (K + 1) + (1 + j.1), round_idx_lt (K := K) hr (1 + j.1) (by have := j.2; omega)⟩
        let lo := dyadicPrefixLo K prevBits
        let mid := lo + 2 ^ (K - 1 - v)
        have hpow_split : 2 ^ (K - v) = 2 ^ (K - 1 - v) + 2 ^ (K - 1 - v) := by
          have hsub : K - v = (K - 1 - v) + 1 := by omega
          rw [hsub, pow_succ]; ring
        let sv : Fin (R * (K + 1)) := ⟨r * (K + 1) + (v + 1), round_idx_lt hr (v + 1) (by omega)⟩
        have hdiv : sv.1 / (K + 1) = r := by
          have : sv.1 = (v + 1) + (K + 1) * r := by dsimp [sv]; ring
          rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos K), Nat.div_eq_of_lt (by omega),
            zero_add]
        have hmod : sv.1 % (K + 1) = v + 1 := by
          have : sv.1 = (v + 1) + (K + 1) * r := by dsimp [sv]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        let Sleft : Finset (Fin m) :=
          Finset.univ.filter fun k' : Fin m => lo ≤ k'.1 ∧ k'.1 < mid
        have hsp : stStageSpec Q K R ε Δ η sv (prefixBits w sv) =
            (false, st, Sleft, ε - ((v + 1 : ℕ) : ℝ) * Δ) := by
          have hst_eq :
              stateAtRound Q K η (sv.1 / (K + 1))
                (fun i => prefixBits w sv ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.div_mul_le_self _ _)⟩) =
                st :=
            stateAtRound_congr Q K η hdiv _ (wPrefix r hr.le) (fun i => prefixBits_apply w sv _)
          have hpb0 :
              prefixBits w sv ⟨sv.1 / (K + 1) * (K + 1), by
                have hdm := Nat.div_add_mod sv.1 (K + 1)
                rw [hmod] at hdm
                rw [mul_comm]; omega⟩ = true := by
            rw [prefixBits_apply]
            simpa [hdiv] using hw0
          have hne0 : sv.1 % (K + 1) ≠ 0 := by omega
          have hsp_raw : stStageSpec Q K R ε Δ η sv (prefixBits w sv) =
              (false, st,
                Finset.univ.filter fun k' : Fin m =>
                  dyadicPrefixLo K (fun j : Fin (sv.1 % (K + 1) - 1) =>
                    prefixBits w sv ⟨sv.1 / (K + 1) * (K + 1) + (1 + j.1), by
                      have hdm := Nat.div_add_mod sv.1 (K + 1)
                      have : sv.1 / (K + 1) * (K + 1) + sv.1 % (K + 1) = sv.1 := by
                        rw [mul_comm]; exact hdm
                      omega⟩) ≤ k'.1 ∧
                  k'.1 < dyadicPrefixLo K (fun j : Fin (sv.1 % (K + 1) - 1) =>
                    prefixBits w sv ⟨sv.1 / (K + 1) * (K + 1) + (1 + j.1), by
                      have hdm := Nat.div_add_mod sv.1 (K + 1)
                      have : sv.1 / (K + 1) * (K + 1) + sv.1 % (K + 1) = sv.1 := by
                        rw [mul_comm]; exact hdm
                      omega⟩) + 2 ^ (K - 1 - (sv.1 % (K + 1) - 1)),
                ε - ((sv.1 % (K + 1) - 1 + 1 : ℕ) : ℝ) * Δ) := by
            simp only [stStageSpec]
            rw [hst_eq, hnotdone]
            simp only [Bool.false_eq_true, ↓reduceIte, hne0, ↓reduceDIte, hpb0, Bool.not_true]
          rw [hsp_raw]
          have hlo_eq :
              dyadicPrefixLo K (fun j : Fin (sv.1 % (K + 1) - 1) =>
                prefixBits w sv ⟨sv.1 / (K + 1) * (K + 1) + (1 + j.1), by
                  have hdm := Nat.div_add_mod sv.1 (K + 1)
                  have : sv.1 / (K + 1) * (K + 1) + sv.1 % (K + 1) = sv.1 := by
                    rw [mul_comm]; exact hdm
                  omega⟩) = lo :=
            dyadicPrefixLo_congr K (by omega) _ prevBits fun i hi₁ hi₂ => by
              rw [prefixBits_apply]
              dsimp only [prevBits]
              congr 1; exact Fin.ext (by simp [hdiv])
          have hv_eq : sv.1 % (K + 1) - 1 = v := by omega
          simp only [hlo_eq, hv_eq, Sleft, mid]
        have hnsv := hgood sv
        have hlo_next : dyadicPrefixLo K (fun j : Fin (v + 1) =>
            w ⟨r * (K + 1) + (1 + j.1), round_idx_lt (K := K) hr (1 + j.1)
              (by have := j.2; omega)⟩) =
            lo + if w sv then 0 else 2 ^ (K - 1 - v) := by
          rw [dyadicPrefixLo_succ K]
          congr 1
          have hidx : (⟨r * (K + 1) + (1 + (Fin.last v).1),
              round_idx_lt (K := K) hr (1 + (Fin.last v).1) (by simp; omega)⟩ : Fin (R * (K + 1))) =
              sv :=
            Fin.ext (by dsimp [sv]; omega)
          rw [hidx]
        cases hbit : w sv
        · have hno_left : ∀ k' ∈ Sleft,
              (Q k' * ρ).trace.re < q k' + (ε - ((v + 1 : ℕ) : ℝ) * Δ) := by
            intro k' hk'
            by_contra hge
            push Not at hge
            apply hnsv
            simp only [bad, hsp, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨⟨k', hk', hge⟩, hbit⟩
          have hk_not_left : k ∉ Sleft := fun hmem => (hno_left k hmem).not_ge hkgap.le
          have hk_ge_mid : mid ≤ k.1 := by
            by_contra hlt; push Not at hlt
            exact hk_not_left (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hklo, hlt⟩)
          refine ⟨k, ?_, ?_, ?_⟩
          · simp only [hlo_next, hbit, Bool.false_eq_true, ↓reduceIte]; exact hk_ge_mid
          · simp only [hlo_next, hbit, Bool.false_eq_true, ↓reduceIte]
            have : K - (v + 1) = K - 1 - v := by omega
            rw [this]
            rw [hpow_split] at hkhi
            dsimp only [lo, prevBits] at *
            omega
          · push_cast at hkgap ⊢; linarith
        · have hex_left : ∃ k' ∈ Sleft,
              q k' + (ε - ((v + 1 : ℕ) : ℝ) * Δ) - Δ < (Q k' * ρ).trace.re := by
            by_contra hnone
            push Not at hnone
            apply hnsv
            simp only [bad, hsp, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr ⟨fun k' hk' => hnone k' hk', hbit⟩
          obtain ⟨k', hk'mem, hk'gap⟩ := hex_left
          have hk'bounds := (Finset.mem_filter.mp hk'mem).2
          refine ⟨k', ?_, ?_, ?_⟩
          · simp only [hlo_next, hbit, ↓reduceIte, add_zero]; exact hk'bounds.1
          · simp only [hlo_next, hbit, ↓reduceIte, add_zero]
            have : K - (v + 1) = K - 1 - v := by omega
            rw [this]; exact hk'bounds.2
          · push_cast at hk'gap ⊢; linarith
    obtain ⟨k, hklo, hkhi, hkgap⟩ := hdyadic K le_rfl
    have hlo_eq : dyadicPrefixLo K (fun j : Fin K =>
        w ⟨r * (K + 1) + (1 + j.1), round_idx_lt (K := K) hr (1 + j.1)
          (by have := j.2; omega)⟩) =
        dyadicLo K (fun i : Fin K =>
          w ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩) := by
      simp only [dyadicPrefixLo, dyadicLo]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfeq : (⟨r * (K + 1) + (1 + i.1), round_idx_lt (K := K) hr (1 + i.1)
          (by have := i.2; omega)⟩ : Fin (R * (K + 1))) =
          ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hfeq]
    rw [hlo_eq] at hklo hkhi
    simp only [Nat.sub_self, pow_zero] at hkhi
    have hkeq : k.1 = dyadicLo K (fun i : Fin K =>
        w ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩) := by omega
    have hlo_lt : dyadicLo K (fun i : Fin K =>
        w ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩) < m := hkeq ▸ k.2
    refine ⟨hlo_lt, ?_⟩
    have hkeq' : (⟨dyadicLo K (fun i : Fin K =>
        w ⟨r * (K + 1) + (i.1 + 1), round_idx_lt hr (i.1 + 1) (by omega)⟩), hlo_lt⟩ : Fin m) = k :=
      Fin.ext hkeq.symm
    rw [hkeq']
    have hKΔ : ((K + 1 : ℕ) : ℝ) * Δ = ε / 2 := by
      simp only [Δ]
      have hpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
      field_simp [hpos]
    linarith
  -- Show termination must occur at some round `r < R`
  have hterm : ∃ r : Fin R,
      (stateAtRound Q K η r.1 (wPrefix r.1 r.2.le)).done = false ∧
      w ⟨r.1 * (K + 1), round_idx_lt r.2 0 (Nat.succ_pos K)⟩ = false := by
    by_contra hnone
    push Not at hnone
    have hall_active : ∀ r (hr : r ≤ R), (stateAtRound Q K η r (wPrefix r hr)).done = false := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hprev := ih (Nat.le_of_succ_le hr)
        have hwtrue : w ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩ = true := by
          cases h : w ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩
          · exfalso; exact hnone ⟨r, hr⟩ hprev h
          · rfl
        simp only [stateAtRound, stepRound]
        rw [stateAtRound_prefix_indep Q K η r _ (wPrefix r (Nat.le_of_succ_le hr)) (fun _ => rfl),
          hprev]
        simp [wPrefix, hwtrue]
    let loss : Fin R → Matrix ι ι ℂ := fun r =>
      let lo := dyadicLo K (fun i : Fin K =>
        w ⟨r.1 * (K + 1) + (i.1 + 1), round_idx_lt r.2 (i.1 + 1) (by omega)⟩)
      if hlo : lo < m then -Q ⟨lo, hlo⟩ else 0
    have hA_eq : ∀ r (hr : r ≤ R),
        (stateAtRound Q K η r (wPrefix r hr)).exponent =
          ∑ s : Fin R, if s.1 < r then ((-η : ℝ) : ℂ) • loss s else 0 := by
      intro r
      induction r with
      | zero => intro _; simp [stateAtRound]
      | succ r ih =>
        intro hr
        have hprev_done := hall_active r (Nat.le_of_succ_le hr)
        have hwtrue : w ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩ = true := by
          cases h : w ⟨r * (K + 1), round_idx_lt hr 0 (Nat.succ_pos K)⟩
          · exfalso; exact hnone ⟨r, hr⟩ hprev_done h
          · rfl
        simp only [stateAtRound, stepRound]
        rw [stateAtRound_prefix_indep Q K η r _ (wPrefix r (Nat.le_of_succ_le hr)) (fun _ => rfl),
          hprev_done]
        simp only [Bool.false_eq_true, ↓reduceIte, wPrefix, Fin.val_zero, Nat.add_zero, hwtrue,
          Bool.not_true]
        rw [ih (Nat.le_of_succ_le hr)]
        let r₀ : Fin R := ⟨r, hr⟩
        have hsum_split :
            (∑ s : Fin R, if s.1 < r + 1 then ((-η : ℝ) : ℂ) • loss s else 0) =
            (∑ s : Fin R, if s.1 < r then ((-η : ℝ) : ℂ) • loss s else 0) +
              ((-η : ℝ) : ℂ) • loss r₀ := by
          have h1 :
              (∑ s : Fin R, if s.1 < r + 1 then ((-η : ℝ) : ℂ) • loss s else 0) =
              (∑ s : Fin R, if s.1 < r then ((-η : ℝ) : ℂ) • loss s else 0) +
                ∑ s : Fin R, if s = r₀ then ((-η : ℝ) : ℂ) • loss s else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases h1 : s.1 < r
            · have h2 : s.1 < r + 1 := by omega
              have h3 : s ≠ r₀ := fun h => by
                have := congrArg Fin.val h; dsimp [r₀] at this; omega
              simp [h1, h2, h3]
            · by_cases h3 : s = r₀
              · subst h3; simp [r₀]
              · have h2 : ¬(s.1 < r + 1) := by
                  intro hlt; apply h3; exact Fin.ext (by dsimp [r₀]; omega)
                simp [h1, h2, h3]
          rw [h1, Finset.sum_ite_eq' Finset.univ r₀]
          simp
        rw [hsum_split]
    have hloss_H (r : Fin R) : (loss r).IsHermitian := by
      dsimp only [loss]; split_ifs
      · rw [Matrix.IsHermitian, conjTranspose_neg, (hQ0 _).isHermitian.eq]
      · exact Matrix.isHermitian_zero
    have hloss_lo (r : Fin R) : -(1 : Matrix ι ι ℂ) ≤ loss r := by
      dsimp only [loss]; split_ifs with hlo
      · rw [Matrix.le_iff]
        have : -Q ⟨_, hlo⟩ - -(1 : Matrix ι ι ℂ) = 1 - Q ⟨_, hlo⟩ := by abel
        rw [this]; exact Matrix.le_iff.mp (hQ1 ⟨_, hlo⟩)
      · rw [Matrix.le_iff]; simpa using Matrix.PosSemidef.one
    have hloss_hi (r : Fin R) : loss r ≤ 1 := by
      dsimp only [loss]; split_ifs with hlo
      · rw [Matrix.le_iff]
        have : (1 : Matrix ι ι ℂ) - -Q ⟨_, hlo⟩ = 1 + Q ⟨_, hlo⟩ := by abel
        rw [this]; exact Matrix.PosSemidef.one.add (hQ0 ⟨_, hlo⟩)
      · rw [Matrix.le_iff]; simpa using Matrix.PosSemidef.one
    have hmistake (r : Fin R) :
        ε / 2 ≤
          (gibbsDensity
            (∑ s : Fin R, if s.1 < r.1 then ((-(ε / 2 / 2) : ℝ) : ℂ) • loss s else 0) *
            loss r).trace.re - (ρ * loss r).trace.re := by
      have hact := hall_active r.1 r.2.le
      have hwtrue : w ⟨r.1 * (K + 1), round_idx_lt r.2 0 (Nat.succ_pos K)⟩ = true := by
        cases h : w ⟨r.1 * (K + 1), round_idx_lt r.2 0 (Nat.succ_pos K)⟩
        · exfalso; exact hnone r hact h
        · rfl
      obtain ⟨hlo, hgap⟩ := hround_mistake r.1 r.2 hact hwtrue
      have hηeq : (-(ε / 2 / 2) : ℝ) = -η := by dsimp [η]; ring
      simp_rw [hηeq]
      rw [← hA_eq r.1 r.2.le]
      have hloss_val : loss r = -Q ⟨_, hlo⟩ := dite_eq_left hlo
      rw [hloss_val]
      have htr1 :
          (gibbsDensity (stateAtRound Q K η r.1 (wPrefix r.1 r.2.le)).exponent *
            -Q ⟨_, hlo⟩).trace.re =
          -(Q ⟨_, hlo⟩ *
            gibbsDensity (stateAtRound Q K η r.1 (wPrefix r.1 r.2.le)).exponent).trace.re := by
        rw [mul_neg, trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
      have htr2 : (ρ * -Q ⟨_, hlo⟩).trace.re = -(Q ⟨_, hlo⟩ * ρ).trace.re := by
        rw [mul_neg, trace_neg, Complex.neg_re, Matrix.trace_mul_comm]
      rw [htr1, htr2]
      linarith
    have hmb := mmwu_mistake_bound loss hloss_H hloss_lo hloss_hi (γ := ε / 2)
      (by linarith) (by linarith) hρ hmistake
    have h1 : 4 * Real.log (Fintype.card ι : ℝ) / (ε / 2) ^ 2 =
        16 * Real.log (Fintype.card ι : ℝ) / ε ^ 2 := by field_simp [hε0.ne']; ring
    linarith
  obtain ⟨r, hr_notdone, hr_w0⟩ := hterm
  let st_r := stateAtRound Q K η r.1 (wPrefix r.1 r.2.le)
  have hnext_eq : stateAtRound Q K η (r.1 + 1) (wPrefix (r.1 + 1) r.2) =
      { st_r with done := true } := by
    simp only [stateAtRound, stepRound]
    rw [stateAtRound_prefix_indep Q K η r.1 _ (wPrefix r.1 r.2.le) (fun _ => rfl)]
    simp [st_r, wPrefix, hr_notdone, hr_w0]
  have hfinal_eq : (stateAtRound Q K η R w).exponent = st_r.exponent := by
    have hmono := stateAtRound_done_mono Q K η w (r₁ := r.1 + 1) (r₂ := R) r.2 le_rfl
      (by simpa [wPrefix] using congrArg STState.done hnext_eq)
    have h1 : stateAtRound Q K η (r.1 + 1)
        (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.mul_le_mul_right (K + 1) r.2)⟩) =
        { st_r with done := true } := hnext_eq
    rw [h1] at hmono
    have hsub : stateAtRound Q K η R w =
        stateAtRound Q K η R (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2
          (Nat.mul_le_mul_right (K + 1) le_rfl)⟩) :=
      stateAtRound_prefix_indep Q K η R _ _ (fun _ => rfl)
    rw [hsub, hmono]
  let s0 : Fin (R * (K + 1)) := ⟨r.1 * (K + 1), round_idx_lt r.2 0 (Nat.succ_pos K)⟩
  have hdiv : s0.1 / (K + 1) = r.1 := Nat.mul_div_cancel r.1 (Nat.succ_pos K)
  have hmod : s0.1 % (K + 1) = 0 := Nat.mul_mod_left r.1 (K + 1)
  have hsp : stStageSpec Q K R ε Δ η s0 (prefixBits w s0) = (false, st_r, Finset.univ, ε) := by
    simp only [stStageSpec, hmod, ↓reduceDIte]
    have hst_eq :
        stateAtRound Q K η (s0.1 / (K + 1))
          (fun i => prefixBits w s0 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.div_mul_le_self _ _)⟩) =
          st_r :=
      stateAtRound_congr Q K η hdiv _ (wPrefix r.1 r.2.le) (fun i => prefixBits_apply w s0 _)
    rw [hst_eq]
    simp [st_r, hr_notdone]
  have hallQ : ∀ k : Fin m,
      (Q k * ρ).trace.re < (Q k * gibbsDensity st_r.exponent).trace.re + ε := by
    intro k
    by_contra hge
    push Not at hge
    apply hgood s0
    simp only [bad, hsp, Bool.false_eq_true, ↓reduceIte]
    exact Or.inl ⟨⟨k, Finset.mem_univ k, by linarith⟩, hr_w0⟩
  intro j
  rw [hfinal_eq]
  have h1 := hallQ ⟨j.1, by omega⟩
  have h2 := hallQ ⟨M + j.1, by omega⟩
  simp only [Q, j.2, ↓reduceDIte] at h1
  have hnotlt : ¬(M + j.1 < M) := by omega
  simp only [Q, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at h2
  have hσ := isDensityMatrix_gibbsDensity
    (stateAtRound_exponent_isHermitian Q hQ0 K η r.1 (wPrefix r.1 r.2.le))
  rw [sub_mul, one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re,
    sub_mul, one_mul, trace_sub, hσ.trace_eq_one, Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Explicit algebraic bound on the copy complexity `t = R * (K + 1) * L * B`. -/
private theorem st_copy_count_bound {cardI M K R_max B L : ℕ} {ε ω Δ : ℝ}
    (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hK_eq : K = Nat.clog 2 (2 * M))
    (hR_eq : R_max = ⌊16 * Real.log ((max 2 cardI : ℕ) : ℝ) / ε ^ 2⌋₊ + 1)
    (hΔ_eq : Δ = ε / (2 * ((K + 1 : ℕ) : ℝ)))
    (hB_eq : B = ⌈16 * Real.log (8 * ((2 * M : ℕ) : ℝ)) / (3 * Δ ^ 2)⌉₊ + 1)
    (hL_eq : L = ⌈256 * Real.log (2 * ((R_max * (K + 1) : ℕ) : ℝ) / ω) / 3⌉₊ + 1) :
    ((R_max * (K + 1) * (L * B) : ℕ) : ℝ) ≤ (300000000 : ℝ) *
      ((Real.log (1 / ω) + Real.log (Real.log (max 2 (cardI : ℝ)) + 2) +
        Real.log (Real.log (max 2 (M : ℝ)) + 2) + Real.log (1 / ε) + 1) / ε ^ 4) *
      (Real.log (max 2 (M : ℝ))) ^ 4 * Real.log (max 2 (cardI : ℝ)) := by
  set m : ℕ := 2 * M
  set d : ℕ := max 2 cardI
  set M' : ℕ := max 2 M
  set N : ℕ := R_max * (K + 1)
  have hm_pos : 0 < m := by omega
  have hK_pos : 0 < K := hK_eq ▸ Nat.clog_pos (by norm_num) (by omega)
  have hR_pos : 0 < R_max := hR_eq ▸ Nat.succ_pos _
  have hN_pos : 0 < N := Nat.mul_pos hR_pos (Nat.succ_pos K)
  have hd_cast : (d : ℝ) = max 2 (cardI : ℝ) := by dsimp [d]; push_cast; rfl
  have hM'_cast : (M' : ℝ) = max 2 (M : ℝ) := by dsimp [M']; push_cast; rfl
  rw [← hd_cast, ← hM'_cast]
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 2 cardI
  have hM'_ge2 : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast le_max_left 2 M
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set ld : ℝ := Real.log (d : ℝ)
  set lM : ℝ := Real.log (M' : ℝ)
  have hlogd_ge : (1 / 2 : ℝ) < ld :=
    (by linarith : (1 / 2 : ℝ) < Real.log 2).trans_le (Real.log_le_log (by norm_num) hd_ge2)
  have hlogM'_ge : (2 / 3 : ℝ) < lM :=
    hlog2_gt.trans_le (Real.log_le_log (by norm_num) hM'_ge2)
  set F : ℝ := Real.log (1 / ω) + Real.log (ld + 2) + Real.log (lM + 2) + Real.log (1 / ε) + 1
  have hld_pos : 0 < ld := by linarith
  have hlM_pos : 0 < lM := by linarith
  have hF_ge1 : 1 ≤ F := by
    have h1 : 0 ≤ Real.log (1 / ω) := Real.log_nonneg ((one_le_div hω0).mpr hω1)
    have h2 : 0 ≤ Real.log (ld + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (lM + 2) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    dsimp only [F]; linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 6 * lM := by
    have hpow : 2 ^ (K - 1) < m := by
      have hlt : K - 1 < Nat.clog 2 m := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
    have h2M' : (m : ℝ) ≤ 2 * (M' : ℝ) := by
      have : M ≤ M' := le_max_right 2 M
      exact_mod_cast (show 2 * M ≤ 2 * M' by omega)
    have hpowR : (2 : ℝ) ^ (K - 1) < 2 * (M' : ℝ) := by
      have h1 : ((2 ^ (K - 1) : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hpow
      push_cast at h1; linarith
    have hlog_lt := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog_lt
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hK_pos), Nat.cast_one]
    rw [hK_cast] at hlog_lt
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hK_le : (K : ℝ) ≤ 2 + lM / Real.log 2 := by
      have h1 : ((K : ℝ) - 1) ≤ 1 + lM / Real.log 2 := by
        rw [le_iff_lt_or_eq]; left
        have := (div_lt_div_iff_of_pos_right hlog2_pos).mpr hlog_lt
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div, div_self hlog2_pos.ne'] at this
        exact this
      linarith
    have hinv2 : 1 / Real.log 2 < 3 / 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
    have hdiv_le : lM / Real.log 2 ≤ (3 / 2) * lM := by
      rw [div_eq_mul_inv] at hinv2 ⊢
      rw [one_mul] at hinv2
      nlinarith only [hinv2, hlM_pos]
    push_cast; linarith only [hK_le, hdiv_le, hlogM'_ge]
  have hR_le : (R_max : ℝ) ≤ 18 * ld / ε ^ 2 := by
    have hfl : (⌊16 * ld / ε ^ 2⌋₊ : ℝ) ≤ 16 * ld / ε ^ 2 := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ 2 * ld / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      linarith only [hεsq, hlogd_ge]
    have hR_cast : (R_max : ℝ) = (⌊16 * ld / ε ^ 2⌋₊ : ℝ) + 1 := by
      rw [hR_eq, Nat.cast_add, Nat.cast_one]
    have hadd : 16 * ld / ε ^ 2 + 2 * ld / ε ^ 2 = 18 * ld / ε ^ 2 := by ring
    rw [hR_cast]; linarith only [hfl, h1, hadd]
  have hB_le : (B : ℝ) ≤ 4500 * lM ^ 3 / ε ^ 2 := by
    have h8m : 8 * (m : ℝ) ≤ (M' : ℝ) ^ 5 := by
      have h2M' : (m : ℝ) ≤ 2 * (M' : ℝ) := by
        have : M ≤ M' := le_max_right 2 M
        exact_mod_cast (show 2 * M ≤ 2 * M' by omega)
      have h16 : (16 : ℝ) ≤ (M' : ℝ) ^ 4 := by
        have : (2 : ℝ) ^ 4 ≤ (M' : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hM'_ge2 4
        norm_num at this; exact this
      have hM'pos : (0 : ℝ) ≤ (M' : ℝ) := by linarith only [hM'_ge2]
      have h5 : (M' : ℝ) ^ 5 = (M' : ℝ) ^ 4 * (M' : ℝ) := by ring
      nlinarith only [h2M', h16, hM'pos, h5]
    have hlog8m : Real.log (8 * (m : ℝ)) ≤ 5 * lM := by
      calc Real.log (8 * (m : ℝ))
          ≤ Real.log ((M' : ℝ) ^ 5) := Real.log_le_log (by positivity) h8m
        _ = 5 * lM := by rw [Real.log_pow]; ring
    have hlog8m_nn : 0 ≤ Real.log (8 * (m : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      exact Real.log_nonneg (by linarith only [hm1])
    have hΔ0 : 0 < Δ := by rw [hΔ_eq]; positivity
    have hceil : (⌈16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2)⌉₊ : ℝ) ≤
        16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hinvΔ2 : 1 / Δ ^ 2 ≤ 144 * lM ^ 2 / ε ^ 2 := by
      have h1 : 1 / Δ ^ 2 = 4 * ((K + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by
        rw [hΔ_eq]; field_simp [hε0.ne', (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K))]; ring
      rw [h1]
      have hKsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (6 * lM) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hK1_le 2
      have : 4 * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 144 * lM ^ 2 := by nlinarith only [hKsq]
      gcongr
    have hB_cast : (B : ℝ) = (⌈16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2)⌉₊ : ℝ) + 1 := by
      rw [hB_eq, Nat.cast_add, Nat.cast_one]
    have h2_le : (2 : ℝ) ≤ 16 * lM ^ 3 / ε ^ 2 := by
      have h1 : (1 / 8 : ℝ) ≤ lM ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ lM ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hlogM'_ge]) 3
        norm_num at this; exact this
      have hεsq : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      linarith only [h1, hεsq]
    have hterm : 16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2) ≤ 4000 * lM ^ 3 / ε ^ 2 := by
      have h1 : 16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2) =
          (16 / 3 : ℝ) * Real.log (8 * (m : ℝ)) * (1 / Δ ^ 2) := by ring
      rw [h1]
      calc (16 / 3 : ℝ) * Real.log (8 * (m : ℝ)) * (1 / Δ ^ 2)
          ≤ (16 / 3 : ℝ) * (5 * lM) * (144 * lM ^ 2 / ε ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog8m (by norm_num)) hinvΔ2
              (by positivity) (by positivity)
        _ = 3840 * lM ^ 3 / ε ^ 2 := by ring
        _ ≤ 4000 * lM ^ 3 / ε ^ 2 := by gcongr; norm_num
    have hsum : 4000 * lM ^ 3 / ε ^ 2 + 16 * lM ^ 3 / ε ^ 2 ≤ 4500 * lM ^ 3 / ε ^ 2 := by
      have hpos : 0 ≤ lM ^ 3 / ε ^ 2 := by positivity
      have h1 : 4000 * lM ^ 3 / ε ^ 2 + 16 * lM ^ 3 / ε ^ 2 = 4016 * (lM ^ 3 / ε ^ 2) := by ring
      have h2 : 4500 * lM ^ 3 / ε ^ 2 = 4500 * (lM ^ 3 / ε ^ 2) := by ring
      linarith only [hpos, h1, h2]
    rw [hB_cast]
    linarith only [hceil, h2_le, hterm, hsum]
  have hL_le : (L : ℝ) ≤ 600 * F := by
    have hN_le : (N : ℝ) ≤ 108 * ld * lM / ε ^ 2 := by
      have hNcast : (N : ℝ) = (R_max : ℝ) * ((K + 1 : ℕ) : ℝ) := by dsimp [N]; push_cast; rfl
      rw [hNcast]
      calc (R_max : ℝ) * ((K + 1 : ℕ) : ℝ)
          ≤ (18 * ld / ε ^ 2) * (6 * lM) :=
            mul_le_mul hR_le hK1_le (by positivity) (by positivity)
        _ = 108 * ld * lM / ε ^ 2 := by ring
    have harg_le : 2 * (N : ℝ) / ω ≤ 216 * (ld + 2) * (lM + 2) * (1 / ε) ^ 2 * (1 / ω) := by
      have h1 : 2 * (108 * ld * lM / ε ^ 2) / ω = 216 * ld * lM * (1 / ε) ^ 2 * (1 / ω) := by
        ring
      calc 2 * (N : ℝ) / ω
          ≤ 2 * (108 * ld * lM / ε ^ 2) / ω := by gcongr
        _ = 216 * ld * lM * (1 / ε) ^ 2 * (1 / ω) := h1
        _ ≤ 216 * (ld + 2) * (lM + 2) * (1 / ε) ^ 2 * (1 / ω) := by gcongr <;> linarith
    have hlog_arg : Real.log (2 * (N : ℝ) / ω) ≤ 6 * F := by
      have h216 : Real.log 216 ≤ 6 := by
        have : (216 : ℝ) ≤ Real.exp 6 := by
          have he2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h6 : (5 / 2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
            pow_le_pow_left₀ (by norm_num) he2 6
          rw [← Real.exp_nat_mul] at h6
          norm_num at h6 ⊢; linarith
        calc Real.log 216 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) this
          _ = 6 := Real.log_exp 6
      have hle := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at hle
      have h1 : 0 ≤ Real.log (1 / ω) := Real.log_nonneg ((one_le_div hω0).mpr hω1)
      have h2 : 0 ≤ Real.log (ld + 2) := Real.log_nonneg (by linarith)
      have h3 : 0 ≤ Real.log (lM + 2) := Real.log_nonneg (by linarith)
      have h4 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
      push_cast at hle
      dsimp only [F]
      linarith
    have hceil : (⌈256 * Real.log (2 * (N : ℝ) / ω) / 3⌉₊ : ℝ) ≤
        256 * Real.log (2 * (N : ℝ) / ω) / 3 + 1 := by
      have harg1 : (1 : ℝ) ≤ 2 * (N : ℝ) / ω := by
        rw [le_div_iff₀ hω0]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        linarith
      exact (Nat.ceil_lt_add_one (by have := Real.log_nonneg harg1; positivity)).le
    have hL_cast : (L : ℝ) = (⌈256 * Real.log (2 * (N : ℝ) / ω) / 3⌉₊ : ℝ) + 1 := by
      rw [hL_eq, Nat.cast_add, Nat.cast_one]
    rw [hL_cast]
    linarith only [hceil, hlog_arg, hF_ge1]
  have ht_cast :
      ((R_max * (K + 1) * (L * B) : ℕ) : ℝ) =
        (R_max : ℝ) * ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (B : ℝ) := by
    push_cast; ring
  rw [ht_cast]
  calc (R_max : ℝ) * ((K + 1 : ℕ) : ℝ) * (L : ℝ) * (B : ℝ)
      ≤ (18 * ld / ε ^ 2) * (6 * lM) * (600 * F) * (4500 * lM ^ 3 / ε ^ 2) := by
        gcongr
    _ = (291600000 : ℝ) * (F / ε ^ 4) * lM ^ 4 * ld := by ring
    _ ≤ (300000000 : ℝ) * (F / ε ^ 4) * lM ^ 4 * ld := by
        gcongr; norm_num

/-- Auxiliary shadow tomography construction for `M ≥ 1`. -/
private theorem shadow_tomography_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℕ} (hM : 0 < M) (E : Fin M → Matrix ι ι ℂ)
    (hE : ∀ j, (E j).PosSemidef ∧ E j ≤ 1) {ε ω : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ t : ℕ, ShadowTomographySolvable ι M t ε ω E ∧
      (t : ℝ) ≤ (300000000 : ℝ) *
        ((Real.log (1 / ω) + Real.log (Real.log (max 2 (Fintype.card ι : ℝ)) + 2) +
          Real.log (Real.log (max 2 (M : ℝ)) + 2) + Real.log (1 / ε) + 1) / ε ^ 4) *
        (Real.log (max 2 (M : ℝ))) ^ 4 * Real.log (max 2 (Fintype.card ι : ℝ)) := by
  classical
  let m : ℕ := 2 * M
  have hm_pos : 0 < m := by omega
  let Q : Fin m → Matrix ι ι ℂ := fun k =>
    if hk : k.1 < M then E ⟨k.1, hk⟩ else 1 - E ⟨k.1 - M, by omega⟩
  have hQ0 : ∀ k, (Q k).PosSemidef := fun k => by
    dsimp only [Q]; split_ifs with hk
    · exact (hE _).1
    · exact Matrix.le_iff.mp (hE _).2
  have hQ1 : ∀ k, Q k ≤ 1 := fun k => by
    dsimp only [Q]; split_ifs with hk
    · exact (hE _).2
    · rw [Matrix.le_iff]; simpa using (hE _).1
  let d : ℕ := max 2 (Fintype.card ι)
  let K : ℕ := Nat.clog 2 m
  have hm_le_pow : m ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) m
  let R_max : ℕ := ⌊16 * Real.log (d : ℝ) / ε ^ 2⌋₊ + 1
  let N : ℕ := R_max * (K + 1)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos K)
  let Δ : ℝ := ε / (2 * ((K + 1 : ℕ) : ℝ))
  have hΔ0 : 0 < Δ := by positivity
  have hΔ2 : Δ ≤ 2 := by
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    have : ε / (2 * ((K + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  let B : ℕ := ⌈16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2)⌉₊ + 1
  let L : ℕ := ⌈256 * Real.log (2 * (N : ℝ) / ω) / 3⌉₊ + 1
  let W : ℕ := L * B
  let t : ℕ := N * W
  let η : ℝ := ε / 4
  have hB_err : Real.exp (-(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ)) ≤ 1 / (8 * (m : ℝ)) := by
    have hB_ge : 16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2) ≤ (B : ℝ) := by
      have h1 := Nat.le_ceil (16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2))
      have h2 : (⌈16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2)⌉₊ : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith
      exact h1.trans h2
    have hmul : Real.log (8 * (m : ℝ)) ≤ (3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hB_ge (show 0 ≤ (3 / 16 : ℝ) * Δ ^ 2 by positivity)
      have h2 : (3 / 16 : ℝ) * Δ ^ 2 * (16 * Real.log (8 * (m : ℝ)) / (3 * Δ ^ 2)) =
          Real.log (8 * (m : ℝ)) := by field_simp [hΔ0.ne']
      linarith
    have h8m : (0 : ℝ) < 8 * (m : ℝ) := by positivity
    calc Real.exp (-(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ))
        ≤ Real.exp (-Real.log (8 * (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (8 * (m : ℝ)) := by rw [Real.exp_neg, Real.exp_log h8m, one_div]
  have hB_err16 : Real.exp (-(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ)) ≤ 1 / 16 := by
    refine hB_err.trans ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have hL_err : Real.exp (-(3 / 256 : ℝ) * (L : ℝ)) ≤ ω / (2 * (N : ℝ)) := by
    have hL_ge : 256 * Real.log (2 * (N : ℝ) / ω) / 3 ≤ (L : ℝ) := by
      have h1 := Nat.le_ceil (256 * Real.log (2 * (N : ℝ) / ω) / 3)
      have h2 : (⌈256 * Real.log (2 * (N : ℝ) / ω) / 3⌉₊ : ℝ) ≤ (L : ℝ) := by
        dsimp only [L]; push_cast; linarith
      exact h1.trans h2
    have hmul : Real.log (2 * (N : ℝ) / ω) ≤ (3 / 256 : ℝ) * (L : ℝ) := by linarith
    have h2Nω : (0 : ℝ) < 2 * (N : ℝ) / ω := by positivity
    calc Real.exp (-(3 / 256 : ℝ) * (L : ℝ))
        ≤ Real.exp (-Real.log (2 * (N : ℝ) / ω)) := Real.exp_le_exp.mpr (by linarith)
      _ = ω / (2 * (N : ℝ)) := by rw [Real.exp_neg, Real.exp_log h2Nω, inv_div]
  let protoPOVM : POVM (Fin N → Bool) (Fin t → ι) :=
    reindexPOVM (prodFinEquiv N W ι).symm
      (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η))
  let est (w : Fin N → Bool) (j : Fin M) : ℝ :=
    (E j * gibbsDensity (stateAtRound Q K η R_max w).exponent).trace.re
  let P : ShadowTomographyProtocol ι M t :=
    { Outcome := Fin N → Bool
      povm := protoPOVM
      est := est
      est_mem_Icc := fun w j =>
        trace_re_effect_bounds (hE j).1 (hE j).2
          (isDensityMatrix_gibbsDensity (stateAtRound_exponent_isHermitian Q hQ0 K η R_max w)) }
  refine ⟨t, ⟨P, fun ρ hρ => ?_⟩,
    st_copy_count_bound hM hε0 hε1 hω0 hω1 rfl rfl rfl rfl rfl⟩
  let bad (s : Fin N) (hist : Fin s.1 → Bool) (b : Bool) : Prop :=
    let sp := stStageSpec Q K R_max ε Δ η s hist
    if sp.1 then False
    else
      let σ := gibbsDensity sp.2.1.exponent
      let q : Fin m → ℝ := fun k => (Q k * σ).trace.re
      ((∃ k ∈ sp.2.2.1, q k + sp.2.2.2 ≤ (Q k * ρ).trace.re) ∧ b = false) ∨
      ((∀ k ∈ sp.2.2.1, (Q k * ρ).trace.re ≤ q k + sp.2.2.2 - Δ) ∧ b = true)
  have hbad_bound (s : Fin N) (hist : Fin s.1 → Bool) :
      (∑ b : Bool, if bad s hist b then
        (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η s hist).densityProb (tensorPowerMatrix W ρ) b
      else 0) ≤ ω / (2 * (N : ℝ)) := by
    by_cases hdone : (stStageSpec Q K R_max ε Δ η s hist).1 = true
    · simp only [bad, hdone, ↓reduceIte, Finset.sum_const_zero]
      positivity
    · have hdoneF : (stStageSpec Q K R_max ε Δ η s hist).1 = false :=
        Bool.eq_false_iff.mpr hdone
      simp only [bad, stStagePOVM, hdoneF, Bool.false_eq_true, ↓reduceIte]
      set σ := gibbsDensity (stStageSpec Q K R_max ε Δ η s hist).2.1.exponent
      set q : Fin m → ℝ := fun k => (Q k * σ).trace.re
      set S := (stStageSpec Q K R_max ε Δ η s hist).2.2.1
      set θ := (stStageSpec Q K R_max ε Δ η s hist).2.2.2
      rw [Fintype.sum_bool]
      by_cases hyes : ∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re
      · have hnotno : ¬(∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) := by
          intro hno; obtain ⟨k, hkS, hky⟩ := hyes; linarith [hno k hkS]
        have htrue : ¬(((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ true = false) ∨
            ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ true = true)) := by
          simp [hnotno]
        have hfalse : ((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ false = false) ∨
            ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ false = true) :=
          Or.inl ⟨hyes, rfl⟩
        rw [ite_eq_right htrue, ite_eq_left hfalse, zero_add]
        exact (ampORPOVM_yes_err Q hQ0 hQ1 q hΔ0 hΔ2 hB_err16 S θ hρ hyes).trans hL_err
      · by_cases hno : ∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ
        · have htrue : ((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ true = false) ∨
              ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ true = true) :=
            Or.inr ⟨hno, rfl⟩
          have hfalse : ¬(((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ false = false) ∨
              ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ false = true)) := by
            simp [hyes]
          rw [ite_eq_left htrue, ite_eq_right hfalse, add_zero]
          exact (ampORPOVM_no_err Q hQ0 hQ1 q hΔ0 hΔ2 hm_pos hB_err S θ hρ hno).trans hL_err
        · have htrue : ¬(((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ true = false) ∨
              ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ true = true)) := by
            simp [hno]
          have hfalse : ¬(((∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) ∧ false = false) ∨
              ((∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) ∧ false = true)) := by
            simp [hyes]
          rw [ite_eq_right htrue, ite_eq_right hfalse, add_zero]
          positivity
  have hunion := adaptivePOVM_union_bound N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η) bad
    (isDensityMatrix_tensorPower W hρ) hbad_bound
  have hNδ : (N : ℝ) * (ω / (2 * (N : ℝ))) = ω / 2 := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp [hNne]
  rw [hNδ] at hunion
  have hR_gt : 16 * Real.log (Fintype.card ι : ℝ) / ε ^ 2 < (R_max : ℝ) := by
    have hlog_le : Real.log (Fintype.card ι : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast le_max_right 2 _)
    have h1 : 16 * Real.log (Fintype.card ι : ℝ) / ε ^ 2 ≤ 16 * Real.log (d : ℝ) / ε ^ 2 := by
      gcongr
    have h2 : 16 * Real.log (d : ℝ) / ε ^ 2 < (R_max : ℝ) := by
      dsimp only [R_max]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (16 * Real.log (d : ℝ) / ε ^ 2)
    linarith
  have hre : tensorPowerMatrix t ρ =
      Matrix.reindex (prodFinEquiv N W ι).symm (prodFinEquiv N W ι).symm
        (tensorPowerMatrix N (tensorPowerMatrix W ρ)) := by
    dsimp only [t]
    rw [← reindex_tensorPowerMatrix_mul N W ρ]
    ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hprob_eq (w : Fin N → Bool) :
      protoPOVM.densityProb (tensorPowerMatrix t ρ) w =
        (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η)).densityProb
          (tensorPowerMatrix N (tensorPowerMatrix W ρ)) w := by
    rw [hre]; exact reindexPOVM_densityProb _ _ _ _
  have hsum1 :
      ∑ w : Fin N → Bool,
        (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η)).densityProb
          (tensorPowerMatrix N (tensorPowerMatrix W ρ)) w = 1 := by
    rw [POVM.sum_densityProb,
      (isDensityMatrix_tensorPower N (isDensityMatrix_tensorPower W hρ)).trace_eq_one,
      Complex.one_re]
  have hgood_ge :
      (∑ w : Fin N → Bool,
        if ¬(∃ s : Fin N, bad s (prefixBits w s) (w s)) then
          (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η)).densityProb
            (tensorPowerMatrix N (tensorPowerMatrix W ρ)) w
        else 0) ≤
      ∑ w : Fin N → Bool,
        if ∀ j : Fin M, |est w j - (E j * ρ).trace.re| ≤ ε then
          protoPOVM.densityProb (tensorPowerMatrix t ρ) w
        else 0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [hprob_eq w]
    have hnn := POVM.densityProb_nonneg (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η))
      (tensorPowerMatrix_posSemidef N (tensorPowerMatrix_posSemidef W hρ.posSemidef)) w
    by_cases h1 : ∃ s : Fin N, bad s (prefixBits w s) (w s)
    · simp only [h1, not_true_eq_false, ↓reduceIte]
      split_ifs
      · exact hnn
      · exact le_rfl
    · have hall : ∀ j : Fin M, |est w j - (E j * ρ).trace.re| ≤ ε :=
        st_good_run_accurate E hE hε0 hε1 hm_le_pow hR_gt hρ w (not_exists.mp h1)
      simp [h1, hall]
  have hcomp :
      (∑ w : Fin N → Bool,
        if ∃ s : Fin N, bad s (prefixBits w s) (w s) then
          (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η)).densityProb
            (tensorPowerMatrix N (tensorPowerMatrix W ρ)) w
        else 0) +
      (∑ w : Fin N → Bool,
        if ¬(∃ s : Fin N, bad s (prefixBits w s) (w s)) then
          (adaptivePOVM N (stStagePOVM Q hQ0 hQ1 K R_max B L ε Δ η)).densityProb
            (tensorPowerMatrix N (tensorPowerMatrix W ρ)) w
        else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum1]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  change 1 - ω ≤ ∑ w : Fin N → Bool,
    if ∀ j : Fin M, |est w j - (E j * ρ).trace.re| ≤ ε then
      protoPOVM.densityProb (tensorPowerMatrix t ρ) w
    else 0
  linarith

/-- Theorem 1 (`lem:ST`, `main.tex:1123`; Aaronson 2018): the shadow tomography problem for `M`
binary POVM elements `0 ≤ E_j ≤ I` on a `|ι|`-dimensional quantum system is solvable to additive
error `ε ∈ (0, 1]` and failure probability `ω ∈ (0, 1]` using
`t = O(((log(1/ω) + log log d + log log M + log(1/ε) + 1) / ε^4) * log^4 M * log d)` copies. -/
theorem shadow_tomography :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ)
        (E : Fin M → Matrix ι ι ℂ),
        (∀ j, (E j).PosSemidef ∧ E j ≤ 1) →
        ∀ {ε ω : ℝ}, 0 < ε → ε ≤ 1 → 0 < ω → ω ≤ 1 →
          ∃ t : ℕ, ShadowTomographySolvable ι M t ε ω E ∧
            (t : ℝ) ≤ C *
              ((Real.log (1 / ω) +
                Real.log (Real.log (max 2 (Fintype.card ι : ℝ)) + 2) +
                Real.log (Real.log (max 2 (M : ℝ)) + 2) +
                Real.log (1 / ε) + 1) / ε ^ 4) *
              (Real.log (max 2 (M : ℝ))) ^ 4 * Real.log (max 2 (Fintype.card ι : ℝ)) := by
  refine ⟨300000000, by norm_num, ?_⟩
  intro ι _ _ _ M E hE ε ω hε0 hε1 hω0 hω1
  by_cases hM : M = 0
  · subst hM
    let P : ShadowTomographyProtocol ι 0 0 :=
      { Outcome := Unit
        povm :=
          { effect := fun _ => 1
            posSemidef := fun _ => Matrix.PosSemidef.one
            sum_effect := by simp }
        est := fun _ j => Fin.elim0 j
        est_mem_Icc := fun _ j => Fin.elim0 j }
    refine ⟨0, ⟨P, fun ρ _ => ?_⟩, ?_⟩
    · simp only [P, Finset.univ_unique, Finset.sum_singleton, POVM.densityProb, one_mul]
      have htr : (tensorPowerMatrix 0 ρ).trace = 1 := by
        rw [tensorPowerMatrix_trace, pow_zero]
      simp only [htr, Complex.one_re, IsEmpty.forall_iff, ↓reduceIte]
      linarith
    · have h1 : 0 ≤ Real.log (1 / ω) := Real.log_nonneg ((one_le_div hω0).mpr hω1)
      have h2 : 0 ≤ Real.log (max 2 (Fintype.card ι : ℝ)) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 _))
      have h3 : 0 ≤ Real.log (max 2 (0 : ℝ)) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 _))
      have h4 : 0 ≤ Real.log (Real.log (max 2 (Fintype.card ι : ℝ)) + 2) :=
        Real.log_nonneg (by linarith)
      have h5 : 0 ≤ Real.log (Real.log (max 2 (0 : ℝ)) + 2) :=
        Real.log_nonneg (by linarith)
      have h6 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
      simp only [Nat.cast_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity)))
          (pow_nonneg h3 4)) h2
  · exact shadow_tomography_pos (Nat.pos_of_ne_zero hM) E hE hε0 hε1 hω0 hω1

/-- Monotonicity of shadow tomography solvability in the number of copies `t`: any protocol using
`t₁` copies extends to `t₂ ≥ t₁` copies by ignoring the remaining `t₂ - t₁` copies. -/
theorem shadowTomographySolvable_mono_copies {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M t₁ t₂ : ℕ} {ε ω : ℝ} {E : Fin M → Matrix ι ι ℂ}
    (h : ShadowTomographySolvable ι M t₁ ε ω E) (hle : t₁ ≤ t₂) :
    ShadowTomographySolvable ι M t₂ ε ω E := by
  obtain ⟨P, hP⟩ := h
  let d := t₂ - t₁
  have htd : t₁ + d = t₂ := Nat.add_sub_of_le hle
  let e : (Fin t₂ → ι) ≃ (Fin t₁ → ι) × (Fin d → ι) :=
    { toFun := fun x =>
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩,
         fun j => x ⟨t₁ + j.1, by omega⟩)
      invFun := fun p r =>
        if hr : r.1 < t₁ then p.1 ⟨r.1, hr⟩ else p.2 ⟨r.1 - t₁, by omega⟩
      left_inv := fun x => by
        funext r
        by_cases hr : r.1 < t₁
        · simp [hr]
        · simp only [hr, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp [d]; omega)
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · have : ¬(t₁ + i.1 < t₁) := by omega
          simp only [this, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left t₁ i.1)) }
  let Qprod : POVM P.Outcome ((Fin t₁ → ι) × (Fin d → ι)) :=
    { effect := fun w => P.povm.effect w ⊗ₖ (1 : Matrix (Fin d → ι) (Fin d → ι) ℂ)
      posSemidef := fun w => (P.povm.posSemidef w).kronecker Matrix.PosSemidef.one
      sum_effect := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [← Finset.sum_mul]
        have h1 := congrFun (congrFun P.povm.sum_effect x₁) y₁
        simp only [Matrix.sum_apply, Matrix.one_apply] at h1
        rw [h1]
        by_cases h1eq : x₁ = y₁ <;> by_cases h2eq : x₂ = y₂ <;> simp [h1eq, h2eq] }
  let Q : POVM P.Outcome (Fin t₂ → ι) := reindexPOVM e.symm Qprod
  let P' : ShadowTomographyProtocol ι M t₂ :=
    { Outcome := P.Outcome
      povm := Q
      est := P.est
      est_mem_Icc := P.est_mem_Icc }
  refine ⟨P', fun ρ hρ => ?_⟩
  have hre : tensorPowerMatrix t₂ ρ =
      Matrix.reindex e.symm e.symm (tensorPowerMatrix t₁ ρ ⊗ₖ tensorPowerMatrix d ρ) := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, tensorPowerMatrix_apply]
    let eFin : Fin t₁ ⊕ Fin d ≃ Fin t₂ := (finSumFinEquiv).trans (finCongr htd)
    rw [← eFin.prod_comp, Fintype.prod_sum_type]
    rfl
  have hprob (w : P.Outcome) :
      Q.densityProb (tensorPowerMatrix t₂ ρ) w = P.povm.densityProb (tensorPowerMatrix t₁ ρ) w := by
    rw [hre, reindexPOVM_densityProb]
    simp only [POVM.densityProb, Qprod]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
      tensorPowerMatrix_trace, hρ.trace_eq_one, one_pow, mul_one]
  simpa only [P', hprob] using hP ρ hρ

end

end Papers.arxiv_2404_13699
