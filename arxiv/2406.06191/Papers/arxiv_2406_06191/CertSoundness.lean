module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertCheb

/-!
# Soundness of the Kernel-Checked Algorithm 1 Certificate Verifier

This module connects the pure `Nat`/`Bool` verifier in `CertDefs.lean` (`verifyBDPower`,
`checkSecondLoop`, `checkCandidateX`, `runCandLoop`, `checkSingleB`, and `verifyNode`) to the
real-analytic and Diophantine bounds in `Procedure.lean`, `CertMatveev.lean`, `CertLog.lean`,
`CertPQA.lean`, and `CertCheb.lean`, proving `verifyNode_sound`: if `verifyNode node lo hi = true`,
then `AtMostOneSolution a b` holds for all `lo ≤ b ≤ hi` (`2 ≤ b ≤ 10000`) and `b < a`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2406_06191

/-! ### Part 1: Fixed-Point Interval Division, Square Root, and Distance-to-Integer Helpers -/

private lemma shiftLeft_add_eq_mul_pow (k a : ℕ) :
    k <<< (a + a) = k * 2 ^ a * 2 ^ a := by
  rw [Nat.shiftLeft_eq, pow_add, ← mul_assoc]

private lemma shiftLeft_448_eq (k : ℕ) : k <<< 448 = k * oneFP * oneFP := by
  have h := shiftLeft_add_eq_mul_pow k 224
  rw [← oneFP_eq_pow] at h
  exact h

private lemma one_shiftLeft_eq_pow (n : ℕ) : 1 <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

private lemma fp_sqrt_bounds {k sf : ℕ}
    (hlo : sf * sf ≤ k <<< 448) (hhi : k <<< 448 < (sf + 1) * (sf + 1)) :
    (sf : ℝ) / (oneFP : ℝ) ≤ Real.sqrt k ∧
      Real.sqrt k < ((sf + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
  rw [shiftLeft_448_eq] at hlo hhi
  have hloR : (sf : ℝ) * (sf : ℝ) ≤ (k : ℝ) * (oneFP : ℝ) * (oneFP : ℝ) := by exact_mod_cast hlo
  have hhiR : (k : ℝ) * (oneFP : ℝ) * (oneFP : ℝ) <
      ((sf + 1 : ℕ) : ℝ) * ((sf + 1 : ℕ) : ℝ) := by exact_mod_cast hhi
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (pow_pos oneFP_pos 2)]
    nlinarith only [hloR]
  · refine (Real.sqrt_lt' (div_pos (by positivity) oneFP_pos)).mpr ?_
    rw [div_pow, lt_div_iff₀ (pow_pos oneFP_pos 2)]
    nlinarith only [hhiR]

private lemma fp_div_interval_bounds {aLo aHi bLo bHi : ℕ} {A B : ℝ}
    (hA_nn : 0 ≤ A) (hB_pos : 0 < B) (hbLo : 1 ≤ bLo)
    (ha_lo : (aLo : ℝ) / (oneFP : ℝ) ≤ A) (ha_hi : A ≤ (aHi : ℝ) / (oneFP : ℝ))
    (hb_lo : (bLo : ℝ) / (oneFP : ℝ) ≤ B) (hb_hi : B ≤ (bHi : ℝ) / (oneFP : ℝ)) :
    (((aLo <<< 224) / bHi : ℕ) : ℝ) / (oneFP : ℝ) ≤ A / B ∧
      A / B ≤ ((((aHi <<< 224) + bLo - 1) / bLo : ℕ) : ℝ) / (oneFP : ℝ) := by
  have hbHi_posR : (0 : ℝ) < bHi :=
    (div_pos_iff_of_pos_right oneFP_pos).mp (hB_pos.trans_le hb_hi)
  have hbLo_posR : (0 : ℝ) < bLo := by exact_mod_cast hbLo
  constructor
  · set qLo := (aLo <<< 224) / bHi
    have hsh : aLo <<< 224 = aLo * oneFP := by rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]
    have hmul : (qLo : ℝ) * (bHi : ℝ) ≤ (aLo : ℝ) * (oneFP : ℝ) := by
      have : qLo * bHi ≤ aLo * oneFP := by
        dsimp only [qLo]; rw [hsh]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hstep1 : (qLo : ℝ) / (oneFP : ℝ) ≤
        ((aLo : ℝ) / (oneFP : ℝ)) / ((bHi : ℝ) / (oneFP : ℝ)) := by
      have hrhs : ((aLo : ℝ) / (oneFP : ℝ)) / ((bHi : ℝ) / (oneFP : ℝ)) =
          (aLo : ℝ) / (bHi : ℝ) := div_div_div_cancel_right₀ oneFP_pos.ne' _ _
      rw [hrhs, div_le_div_iff₀ oneFP_pos hbHi_posR]
      linarith only [hmul]
    have hstep2 : ((aLo : ℝ) / (oneFP : ℝ)) / ((bHi : ℝ) / (oneFP : ℝ)) ≤ A / B := by
      have h1 : (aLo : ℝ) / (oneFP : ℝ) / ((bHi : ℝ) / (oneFP : ℝ)) ≤
          A / ((bHi : ℝ) / (oneFP : ℝ)) :=
        div_le_div_of_nonneg_right ha_lo (div_pos hbHi_posR oneFP_pos).le
      have h2 : A / ((bHi : ℝ) / (oneFP : ℝ)) ≤ A / B :=
        div_le_div_of_nonneg_left hA_nn hB_pos hb_hi
      exact h1.trans h2
    exact hstep1.trans hstep2
  · set qHi := ((aHi <<< 224) + bLo - 1) / bLo
    have hsh : aHi <<< 224 = aHi * oneFP := by rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]
    have hceil : aHi * oneFP ≤ qHi * bLo := by
      have hlt : (aHi <<< 224) + bLo - 1 < (qHi + 1) * bLo := by
        dsimp only [qHi]; exact (Nat.div_lt_iff_lt_mul hbLo).mp (Nat.lt_succ_self _)
      rw [hsh] at hlt
      have : qHi * bLo + bLo = (qHi + 1) * bLo := by ring
      omega
    have hceilR : (aHi : ℝ) * (oneFP : ℝ) ≤ (qHi : ℝ) * (bLo : ℝ) := by exact_mod_cast hceil
    have hstep1 : A / B ≤ ((aHi : ℝ) / (oneFP : ℝ)) / ((bLo : ℝ) / (oneFP : ℝ)) := by
      have h1 : A / B ≤ ((aHi : ℝ) / (oneFP : ℝ)) / B :=
        div_le_div_of_nonneg_right ha_hi hB_pos.le
      have h2 : ((aHi : ℝ) / (oneFP : ℝ)) / B ≤
          ((aHi : ℝ) / (oneFP : ℝ)) / ((bLo : ℝ) / (oneFP : ℝ)) :=
        div_le_div_of_nonneg_left (hA_nn.trans ha_hi) (div_pos hbLo_posR oneFP_pos) hb_lo
      exact h1.trans h2
    have hstep2 : ((aHi : ℝ) / (oneFP : ℝ)) / ((bLo : ℝ) / (oneFP : ℝ)) ≤
        (qHi : ℝ) / (oneFP : ℝ) := by
      have hlhs : ((aHi : ℝ) / (oneFP : ℝ)) / ((bLo : ℝ) / (oneFP : ℝ)) =
          (aHi : ℝ) / (bLo : ℝ) := div_div_div_cancel_right₀ oneFP_pos.ne' _ _
      rw [hlhs, div_le_div_iff₀ hbLo_posR oneFP_pos]
      linarith only [hceilR]
    exact hstep1.trans hstep2

private lemma natAbsDiff_cast_eq (x y : ℕ) :
    (natAbsDiff x y : ℝ) = |(x : ℝ) - (y : ℝ)| := by
  rw [natAbsDiff_def]
  split_ifs with h
  · have hR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, abs_of_nonneg (by linarith only [hR])]
  · have hle : x ≤ y := by omega
    have hR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (by linarith only [hR])]

private lemma abs_sub_le_max_natAbsDiff {xLo xHi P : ℕ} {X : ℝ}
    (hlo : (xLo : ℝ) ≤ X) (hhi : X ≤ (xHi : ℝ)) :
    |X - (P : ℝ)| ≤
      ((if natAbsDiff xLo P >= natAbsDiff xHi P then natAbsDiff xLo P
        else natAbsDiff xHi P : ℕ) : ℝ) := by
  set dLo := natAbsDiff xLo P
  set dHi := natAbsDiff xHi P
  set dMax := if dLo >= dHi then dLo else dHi
  have hdLo_le : (dLo : ℝ) ≤ (dMax : ℝ) := by
    dsimp only [dMax]; split_ifs with h
    · exact le_rfl
    · exact_mod_cast (by omega : dLo ≤ dHi)
  have hdHi_le : (dHi : ℝ) ≤ (dMax : ℝ) := by
    dsimp only [dMax]; split_ifs with h
    · exact_mod_cast h
    · exact le_rfl
  have heqLo : (dLo : ℝ) = |(xLo : ℝ) - (P : ℝ)| := natAbsDiff_cast_eq xLo P
  have heqHi : (dHi : ℝ) = |(xHi : ℝ) - (P : ℝ)| := natAbsDiff_cast_eq xHi P
  rw [abs_le]
  constructor
  · have h1 : (P : ℝ) - (xLo : ℝ) ≤ |(xLo : ℝ) - (P : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith only [hlo, hdLo_le, heqLo, h1]
  · have h1 : (xHi : ℝ) - (P : ℝ) ≤ |(xHi : ℝ) - (P : ℝ)| := le_abs_self _
    linarith only [hhi, hdHi_le, heqHi, h1]

private lemma log_le_of_fp_bounds {a b k : ℕ} {X : ℝ}
    (ha : oneFP ≤ a) (hle : a ≤ b)
    (hlo : (a : ℝ) / (oneFP : ℝ) ≤ X) (hhi : X ≤ (b : ℝ) / (oneFP : ℝ))
    (hsub : (b - a) * oneFP ≤ k * a) :
    Real.log X ≤ Real.log ((a : ℝ) / (oneFP : ℝ)) + (k : ℝ) / (oneFP : ℝ) := by
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le oneFP_pos (by exact_mod_cast ha)
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le ha_pos (by exact_mod_cast hle)
  have hX_pos : 0 < X := lt_of_lt_of_le (div_pos ha_pos oneFP_pos) hlo
  have hl1 : Real.log X ≤ Real.log ((b : ℝ) / (oneFP : ℝ)) := Real.log_le_log hX_pos hhi
  have hprod : (b : ℝ) / (oneFP : ℝ) = ((a : ℝ) / (oneFP : ℝ)) * ((b : ℝ) / (a : ℝ)) := by
    field_simp [oneFP_pos.ne', ha_pos.ne']
  rw [hprod, Real.log_mul (div_pos ha_pos oneFP_pos).ne' (div_pos hb_pos ha_pos).ne'] at hl1
  have h1 : Real.log ((b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  have h2 : (b : ℝ) / (a : ℝ) - 1 = ((b - a : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_sub hle]; field_simp [ha_pos.ne']
  have h3 : ((b - a : ℕ) : ℝ) / (a : ℝ) ≤ (k : ℝ) / (oneFP : ℝ) := by
    rw [div_le_div_iff₀ ha_pos oneFP_pos]
    exact_mod_cast hsub
  linarith only [hl1, h1, h2, h3]

/-! ### Part 2: Baker–Davenport Power Reduction Soundness (`verifyBDPower_sound`) -/

/-- **Soundness of `verifyBDPower`**:
when `verifyBDPower` returns `true` on valid 224-bit enclosures for `log γ`, `log ε / log γ`, and
`(l * log √b) / log γ` together with `(l * n₂ : ℝ) < nBd` and `\label{eq:linearform_gamma}`, we have
`n₂ ≤ cn2`. -/
theorem verifyBDPower_sound {b M N l qNext cn2 lGamLo muNLo muNHi tauLo tauHi nBd m₂ n₂ : ℕ}
    {γ : ℝ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    (hl : 1 ≤ l) (hγ1 : 1 < γ) (hGamLo_pos : 0 < lGamLo)
    (hGam_lo : (lGamLo : ℝ) / (oneFP : ℝ) ≤ Real.log γ)
    (hmuN_lo : (muNLo : ℝ) / (oneFP : ℝ) ≤ Real.log (quadFieldUnit b) / Real.log γ)
    (hmuN_hi : Real.log (quadFieldUnit b) / Real.log γ ≤ (muNHi : ℝ) / (oneFP : ℝ))
    (htau_lo : (tauLo : ℝ) / (oneFP : ℝ) ≤ ((l : ℝ) * Real.log (Real.sqrt b)) / Real.log γ)
    (htau_hi : ((l : ℝ) * Real.log (Real.sqrt b)) / Real.log γ ≤ (tauHi : ℝ) / (oneFP : ℝ))
    (hnBd : ((l * n₂ : ℕ) : ℝ) < (nBd : ℝ))
    (hlow : 0 < -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log (quadFieldUnit b) -
      (l : ℝ) * Real.log (Real.sqrt b))
    (hup : -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log (quadFieldUnit b) -
      (l : ℝ) * Real.log (Real.sqrt b) <
      (l : ℝ) * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
        (quadFieldUnit b) ^ (-2 * (n₂ : ℤ)))
    (hok : verifyBDPower b M N l qNext cn2 lGamLo muNLo muNHi tauLo tauHi nBd = true) :
    n₂ ≤ cn2 := by
  rw [verifyBDPower_def] at hok
  dsimp only [] at hok
  set muMid := (muNLo + muNHi) >>> 1
  set pMu := (qNext * muMid + (1 <<< 223)) >>> 224
  set pShift := pMu <<< 224
  set dLo := natAbsDiff (qNext * muNLo) pShift
  set dHi := natAbsDiff (qNext * muNHi) pShift
  set dMuHi := if dLo >= dHi then dLo else dHi
  set kTau := (qNext * tauLo) >>> 224
  set remLo := qNext * tauLo - (kTau <<< 224)
  set remHi := ((kTau + 1) <<< 224) - qNext * tauHi
  set dTauLo := if remLo <= remHi then remLo else remHi
  cases hcond : (qNext >= 1 && cn2 < 120 && muNLo <= muNHi && tauLo <= tauHi &&
      (((qNext * tauHi) >>> 224) == kTau) && dTauLo > 0 && 3 * nBd * dMuHi < dTauLo)
  · rw [hcond] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
  rw [hcond] at hok
  simp only [↓reduceIte] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hok
  rcases hcond with ⟨⟨⟨⟨⟨⟨hq1, hcn2_lt⟩, _⟩, htau_le⟩, hfloor⟩, hdTau_pos⟩, h3nBd⟩
  rcases hok with ⟨huk2, hrhs_le⟩
  set ukp := pellUkFast b M N (cn2 + 1)
  have hop_pos : 0 < oneFP := by rw [oneFP_eq_pow]; positivity
  have hkTau_lo : kTau * oneFP ≤ qNext * tauLo := by
    have : kTau = (qNext * tauLo) / oneFP := by
      dsimp only [kTau]; rw [Nat.shiftRight_eq_div_pow, oneFP_eq_pow]
    rw [this]; exact Nat.div_mul_le_self _ _
  have hkTau_hi : qNext * tauHi < (kTau + 1) * oneFP := by
    have hdiv : (qNext * tauHi) / oneFP = kTau := by
      rw [oneFP_eq_pow, ← Nat.shiftRight_eq_div_pow]; exact hfloor
    have := (Nat.div_lt_iff_lt_mul hop_pos).mp (Nat.lt_succ_self ((qNext * tauHi) / oneFP))
    rwa [hdiv] at this
  have hsh_k : kTau <<< 224 = kTau * oneFP := by rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]
  have hsh_k1 : (kTau + 1) <<< 224 = (kTau + 1) * oneFP := by
    rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]
  have hdTau_le_lo : dTauLo ≤ remLo := by dsimp only [dTauLo]; split_ifs <;> omega
  have hdTau_le_hi : dTauLo ≤ remHi := by dsimp only [dTauLo]; split_ifs <;> omega
  have h2dTau_le : 2 * dTauLo ≤ oneFP := by
    have hq_le : qNext * tauLo ≤ qNext * tauHi := Nat.mul_le_mul_left qNext htau_le
    have hsum_le : remLo + remHi ≤ oneFP := by
      dsimp only [remLo, remHi]
      rw [hsh_k, hsh_k1]
      have : (kTau + 1) * oneFP = kTau * oneFP + oneFP := by ring
      omega
    omega
  have hdTau_posR : (0 : ℝ) < dTauLo := by exact_mod_cast hdTau_pos
  set κ : ℝ := (3 * (oneFP : ℝ)) / (2 * (dTauLo : ℝ))
  have hκ1 : 1 < κ := by
    dsimp only [κ]
    rw [one_lt_div (by positivity)]
    have hR : 2 * (dTauLo : ℝ) ≤ (oneFP : ℝ) := by exact_mod_cast h2dTau_le
    linarith only [hR, oneFP_pos]
  have hnBd_posR : (0 : ℝ) < nBd := lt_of_le_of_lt (Nat.cast_nonneg _) hnBd
  have hdistμ :
      distInt ((qNext : ℝ) * (Real.log (quadFieldUnit b) / Real.log γ)) <
        1 / (2 * κ * (nBd : ℝ)) := by
    set X : ℝ := (qNext : ℝ) * (Real.log (quadFieldUnit b) / Real.log γ)
    have hX_lo : ((qNext * muNLo : ℕ) : ℝ) ≤ X * (oneFP : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hmuN_lo (Nat.cast_nonneg qNext)
      rw [mul_div_assoc'] at hm
      have h1 := (div_le_iff₀ oneFP_pos).mp hm
      push_cast; exact h1
    have hX_hi : X * (oneFP : ℝ) ≤ ((qNext * muNHi : ℕ) : ℝ) := by
      have hm : X ≤ (qNext : ℝ) * ((muNHi : ℝ) / (oneFP : ℝ)) :=
        mul_le_mul_of_nonneg_left hmuN_hi (Nat.cast_nonneg qNext)
      rw [mul_div_assoc'] at hm
      have h1 := (le_div_iff₀ oneFP_pos).mp hm
      push_cast; exact h1
    have habs_fp := abs_sub_le_max_natAbsDiff (P := pShift) hX_lo hX_hi
    change |X * (oneFP : ℝ) - (pShift : ℝ)| ≤ (dMuHi : ℝ) at habs_fp
    have hpShift_eq : (pShift : ℝ) = ((pMu : ℤ) : ℝ) * (oneFP : ℝ) := by
      dsimp only [pShift]; rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]; push_cast; rfl
    have habs_X : |X - ((pMu : ℤ) : ℝ)| ≤ (dMuHi : ℝ) / (oneFP : ℝ) := by
      rw [le_div_iff₀ oneFP_pos]
      have hid : |X - ((pMu : ℤ) : ℝ)| * (oneFP : ℝ) = |X * (oneFP : ℝ) - (pShift : ℝ)| := by
        calc |X - ((pMu : ℤ) : ℝ)| * (oneFP : ℝ)
            = |X - ((pMu : ℤ) : ℝ)| * |(oneFP : ℝ)| := by rw [abs_of_pos oneFP_pos]
          _ = |(X - ((pMu : ℤ) : ℝ)) * (oneFP : ℝ)| := (abs_mul _ _).symm
          _ = |X * (oneFP : ℝ) - (pShift : ℝ)| := by rw [sub_mul, hpShift_eq]
      linarith only [habs_fp, hid]
    have hd_le := (Real.distInt_le_abs_sub_int X (pMu : ℤ)).trans habs_X
    have hrhs_eq : 1 / (2 * κ * (nBd : ℝ)) = (dTauLo : ℝ) / (3 * (oneFP : ℝ) * (nBd : ℝ)) := by
      dsimp only [κ]
      field_simp [oneFP_pos.ne', hdTau_posR.ne', hnBd_posR.ne']
    rw [hrhs_eq]
    have hlt_div : (dMuHi : ℝ) / (oneFP : ℝ) < (dTauLo : ℝ) / (3 * (oneFP : ℝ) * (nBd : ℝ)) := by
      rw [div_lt_div_iff₀ oneFP_pos (by positivity)]
      have h3R : 3 * (nBd : ℝ) * (dMuHi : ℝ) < (dTauLo : ℝ) := by exact_mod_cast h3nBd
      nlinarith only [h3R, oneFP_pos]
    exact hd_le.trans_lt hlt_div
  have hdistτ :
      1 / κ < distInt ((qNext : ℝ) * (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ)) := by
    set Y : ℝ := (qNext : ℝ) * (((l : ℝ) * Real.log (Real.sqrt b)) / Real.log γ)
    have hnegY : (qNext : ℝ) * (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ) = -Y := by
      dsimp only [Y]; ring
    rw [hnegY]
    have hY_lo : (kTau : ℝ) + (dTauLo : ℝ) / (oneFP : ℝ) ≤ Y := by
      have hd1 : (dTauLo : ℝ) ≤ (remLo : ℝ) := by exact_mod_cast hdTau_le_lo
      have hrem_eq : ((qNext * tauLo : ℕ) : ℝ) = (kTau : ℝ) * (oneFP : ℝ) + (remLo : ℝ) := by
        have : kTau * oneFP + remLo = qNext * tauLo := by
          dsimp only [remLo]; rw [hsh_k]; omega
        exact_mod_cast this.symm
      have h1 := mul_le_mul_of_nonneg_left htau_lo (Nat.cast_nonneg qNext)
      rw [mul_div_assoc', ← Nat.cast_mul, hrem_eq, add_div,
        mul_div_cancel_right₀ _ oneFP_pos.ne'] at h1
      have hd_div : (dTauLo : ℝ) / (oneFP : ℝ) ≤ (remLo : ℝ) / (oneFP : ℝ) :=
        div_le_div_of_nonneg_right hd1 oneFP_pos.le
      linarith only [h1, hd_div]
    have hY_hi : Y ≤ (kTau : ℝ) + 1 - (dTauLo : ℝ) / (oneFP : ℝ) := by
      have hd2 : (dTauLo : ℝ) ≤ (remHi : ℝ) := by exact_mod_cast hdTau_le_hi
      have hrem_eq : ((qNext * tauHi : ℕ) : ℝ) =
          ((kTau : ℝ) + 1) * (oneFP : ℝ) - (remHi : ℝ) := by
        have : qNext * tauHi + remHi = (kTau + 1) * oneFP := by
          dsimp only [remHi]; rw [hsh_k1]; omega
        have hR : ((qNext * tauHi : ℕ) : ℝ) + (remHi : ℝ) =
            ((kTau : ℝ) + 1) * (oneFP : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have h1 : Y ≤ (qNext : ℝ) * ((tauHi : ℝ) / (oneFP : ℝ)) :=
        mul_le_mul_of_nonneg_left htau_hi (Nat.cast_nonneg qNext)
      rw [mul_div_assoc', ← Nat.cast_mul, hrem_eq, sub_div,
        mul_div_cancel_right₀ _ oneFP_pos.ne'] at h1
      have hd_div : (dTauLo : ℝ) / (oneFP : ℝ) ≤ (remHi : ℝ) / (oneFP : ℝ) :=
        div_le_div_of_nonneg_right hd2 oneFP_pos.le
      linarith only [h1, hd_div]
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (-Y)
    have hdist_ge : (dTauLo : ℝ) / (oneFP : ℝ) ≤ distInt (-Y) := by
      rw [hm]
      have habs_eq : |-Y - (m : ℝ)| = |Y - ((-m : ℤ) : ℝ)| := by
        push_cast
        have : -Y - (m : ℝ) = -(Y - -(m : ℝ)) := by ring
        rw [this, abs_neg]
      rw [habs_eq]
      have hd_pos_div : 0 < (dTauLo : ℝ) / (oneFP : ℝ) := div_pos hdTau_posR oneFP_pos
      rcases (by omega : -m ≤ (kTau : ℤ) ∨ (kTau : ℤ) + 1 ≤ -m) with hle | hge
      · have hmR : ((-m : ℤ) : ℝ) ≤ (kTau : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith only [hY_lo, hmR, hd_pos_div])]
        linarith only [hY_lo, hmR]
      · have hmR : (kTau : ℝ) + 1 ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hY_hi, hmR, hd_pos_div])]
        linarith only [hY_hi, hmR]
    have hκ_lt : 1 / κ < (dTauLo : ℝ) / (oneFP : ℝ) := by
      dsimp only [κ]
      rw [one_div_div, div_lt_div_iff₀ (by positivity) oneFP_pos]
      nlinarith only [hdTau_posR, oneFP_pos]
    exact hκ_lt.trans_le hdist_ge
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hc1_pos : 0 < cOne b (quadFieldUnit b) :=
    zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hc1_lt2 : cOne b (quadFieldUnit b) < 2 := cOne_lt_two hb hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set c2 : ℝ := (l : ℝ) *
    (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) / Real.log γ
  set c3 : ℝ := 2 * Real.log (quadFieldUnit b) / (l : ℝ)
  have hc2_pos : 0 < c2 := div_pos (mul_pos hl_pos
    (add_pos (mul_pos (pow_pos hc1_pos 2) hb_pos) hc1_pos)) hlogγ_pos
  have hc3_pos : 0 < c3 := div_pos (mul_pos zero_lt_two hlogε_pos) hl_pos
  have hdiv_up :
      |((l * n₂ : ℕ) : ℝ) * (Real.log (quadFieldUnit b) / Real.log γ) +
          (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ) - ((m₂ : ℤ) : ℝ)| <
        c2 * Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) := by
    have heq_lhs :
        ((l * n₂ : ℕ) : ℝ) * (Real.log (quadFieldUnit b) / Real.log γ) +
          (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ) - ((m₂ : ℤ) : ℝ) =
        (-(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log (quadFieldUnit b) -
          (l : ℝ) * Real.log (Real.sqrt b)) / Real.log γ := by
      push_cast; field_simp [hlogγ_pos.ne']; ring
    have heq_rhs :
        c2 * Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) =
          ((l : ℝ) * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
            (quadFieldUnit b) ^ (-2 * (n₂ : ℤ))) / Real.log γ := by
      have hexp : Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) = (quadFieldUnit b) ^ (-2 * (n₂ : ℤ)) := by
        have harg : -c3 * ((l * n₂ : ℕ) : ℝ) =
            Real.log (quadFieldUnit b) * (((-2 * (n₂ : ℤ) : ℤ) : ℝ)) := by
          dsimp only [c3]; push_cast; field_simp [hl_pos.ne']
        rw [harg, Real.exp_mul, Real.exp_log hε_pos, Real.rpow_intCast]
      dsimp only [c2]; rw [hexp]; ring
    rw [heq_lhs, abs_of_pos (div_pos hlow hlogγ_pos), heq_rhs]
    exact div_lt_div_of_pos_right hup hlogγ_pos
  have hbd := bakerDavenportReduction hc2_pos hc3_pos hq1 hnBd hκ1 hdistμ hdistτ hdiv_up
  have hmul_bd : (2 * (n₂ : ℝ)) * Real.log (quadFieldUnit b) ≤
      Real.log (2 * κ * (qNext : ℝ) * c2) := by
    have h1 := (le_div_iff₀ hc3_pos).mp hbd
    have h2 : ((l * n₂ : ℕ) : ℝ) * c3 = (2 * (n₂ : ℝ)) * Real.log (quadFieldUnit b) := by
      dsimp only [c3]; push_cast; field_simp [hl_pos.ne']
    linarith only [h1, h2]
  have hq_posR : (0 : ℝ) < qNext := by exact_mod_cast hq1
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ1
  have hpow_le : (quadFieldUnit b) ^ (2 * n₂) ≤ 2 * κ * (qNext : ℝ) * c2 := by
    have hexp := Real.exp_le_exp.mpr hmul_bd
    rw [Real.exp_log (mul_pos (mul_pos (mul_pos zero_lt_two hκ_pos) hq_posR) hc2_pos),
      mul_comm (2 * (n₂ : ℝ)), Real.exp_mul, Real.exp_log hε_pos,
      show (2 * (n₂ : ℝ)) = ((2 * n₂ : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hexp
    exact hexp
  have hc1_bound : cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b) <
      ((4 * b + 2 : ℕ) : ℝ) := by
    have hsq_c1 : cOne b (quadFieldUnit b) ^ 2 < 4 := by nlinarith only [hc1_pos, hc1_lt2]
    have hm : cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) < 4 * (b : ℝ) :=
      mul_lt_mul_of_pos_right hsq_c1 hb_pos
    push_cast; linarith only [hm, hc1_lt2]
  have hGamLo_posR : (0 : ℝ) < lGamLo := by exact_mod_cast hGamLo_pos
  have hinv_gam : 1 / Real.log γ ≤ (oneFP : ℝ) / (lGamLo : ℝ) := by
    rw [div_le_div_iff₀ hlogγ_pos hGamLo_posR]
    have h1 := (div_le_iff₀ oneFP_pos).mp hGam_lo
    linarith only [h1]
  have hrhs_lt : 2 * κ * (qNext : ℝ) * c2 <
      ((3 * oneFP * qNext * l * (4 * b + 2) * oneFP : ℕ) : ℝ) /
        ((dTauLo : ℝ) * (lGamLo : ℝ)) := by
    have h2κ : 2 * κ = (3 * (oneFP : ℝ)) / (dTauLo : ℝ) := by
      dsimp only [κ]; field_simp [hdTau_posR.ne']
    have hc2_lt : c2 < (l : ℝ) * ((4 * b + 2 : ℕ) : ℝ) * ((oneFP : ℝ) / (lGamLo : ℝ)) := by
      dsimp only [c2]
      rw [div_eq_mul_one_div]
      have hm1 : (l : ℝ) * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) <
          (l : ℝ) * ((4 * b + 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hc1_bound hl_pos
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hm1 (one_div_pos.mpr hlogγ_pos))
        (mul_le_mul_of_nonneg_left hinv_gam (by positivity))
    calc 2 * κ * (qNext : ℝ) * c2
        < ((3 * (oneFP : ℝ)) / (dTauLo : ℝ)) * (qNext : ℝ) *
            ((l : ℝ) * ((4 * b + 2 : ℕ) : ℝ) * ((oneFP : ℝ) / (lGamLo : ℝ))) := by
          rw [h2κ]
          exact mul_lt_mul_of_pos_left hc2_lt
            (mul_pos (div_pos (mul_pos (by norm_num) oneFP_pos) hdTau_posR) hq_posR)
      _ = ((3 * oneFP * qNext * l * (4 * b + 2) * oneFP : ℕ) : ℝ) /
            ((dTauLo : ℝ) * (lGamLo : ℝ)) := by
          push_cast; field_simp [hdTau_posR.ne', hGamLo_posR.ne']
  have huk_bound :
      ((3 * oneFP * qNext * l * (4 * b + 2) * oneFP : ℕ) : ℝ) /
        ((dTauLo : ℝ) * (lGamLo : ℝ)) ≤ ((ukp - 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hdTau_posR hGamLo_posR)]
    have hR : ((3 * oneFP * qNext * l * (4 * b + 2) * oneFP : ℕ) : ℝ) ≤
        (((ukp - 1) * (ukp - 1) * dTauLo * lGamLo : ℕ) : ℝ) := by exact_mod_cast hrhs_le
    push_cast at hR ⊢
    nlinarith only [hR]
  have huk_lt_pow := pellUkFast_lt_pow hb hsq hM hN (by omega : 1 ≤ cn2 + 1)
    (by omega : cn2 + 1 < 128) huk2
  change ((ukp - 1 : ℕ) : ℝ) < (quadFieldUnit b) ^ (cn2 + 1) at huk_lt_pow
  have huk_sq_lt : ((ukp - 1 : ℕ) : ℝ) ^ 2 < (quadFieldUnit b) ^ (2 * (cn2 + 1)) := by
    have h1 := pow_lt_pow_left₀ huk_lt_pow (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
    rwa [← pow_mul, mul_comm (cn2 + 1) 2] at h1
  have hpow_lt : (quadFieldUnit b) ^ (2 * n₂) < (quadFieldUnit b) ^ (2 * (cn2 + 1)) :=
    lt_trans (lt_of_lt_of_le (lt_of_le_of_lt hpow_le hrhs_lt) huk_bound) huk_sq_lt
  have hexp_lt : 2 * n₂ < 2 * (cn2 + 1) := (pow_lt_pow_iff_right₀ hε1).mp hpow_lt
  omega

/-! ### Part 3: Inner Square-Ratio Elimination Loop Soundness (`checkSecondLoop_sound`) -/

private lemma not_isSquare_rat_of_reduced_non_square {x x2 srn srd : ℕ}
    (hx : 2 ≤ x) (hlt : x < x2)
    (hsrn_lo : srn * srn ≤ (x2 * x2 - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1))
    (hsrn_hi : (x2 * x2 - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1) < (srn + 1) * (srn + 1))
    (hsrd_lo : srd * srd ≤ (x * x - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1))
    (hsrd_hi : (x * x - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1) < (srd + 1) * (srd + 1))
    (hnot_both : ¬ (srn * srn = (x2 * x2 - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1) ∧
      srd * srd = (x * x - 1) / Nat.gcd (x2 * x2 - 1) (x * x - 1))) :
    ¬ IsSquare (((x2 : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1)) := by
  rintro ⟨r, hr⟩
  set numSq := x2 * x2 - 1
  set denSq := x * x - 1
  set g := Nat.gcd numSq denSq
  set rn := numSq / g
  set rd := denSq / g
  have hx_sq : 4 ≤ x * x := by nlinarith only [hx]
  have hx2_sq : 4 < x2 * x2 := by nlinarith only [hx, hlt]
  have hden_pos : 0 < denSq := by dsimp only [denSq]; omega
  have hnum_pos : 0 < numSq := by dsimp only [numSq]; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right numSq hden_pos
  have hrn_mul : rn * g = numSq := Nat.div_mul_cancel (Nat.gcd_dvd_left numSq denSq)
  have hrd_mul : rd * g = denSq := Nat.div_mul_cancel (Nat.gcd_dvd_right numSq denSq)
  have hrn_pos : 0 < rn :=
    Nat.div_pos (Nat.le_of_dvd hnum_pos (Nat.gcd_dvd_left numSq denSq)) hg_pos
  have hrd_pos : 0 < rd :=
    Nat.div_pos (Nat.le_of_dvd hden_pos (Nat.gcd_dvd_right numSq denSq)) hg_pos
  have hcop_rn : Nat.Coprime rn rd := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat_eq : ((x2 : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1) = (rn : ℚ) / (rd : ℚ) := by
    have hnQ : ((x2 : ℚ) ^ 2 - 1) = (rn : ℚ) * (g : ℚ) := by
      have h1 : (numSq : ℚ) = (rn : ℚ) * (g : ℚ) := by exact_mod_cast hrn_mul.symm
      have hn_def : (numSq : ℚ) = (x2 : ℚ) ^ 2 - 1 := by
        dsimp only [numSq]; rw [Nat.cast_sub (by nlinarith only [hx, hlt] : 1 ≤ x2 * x2)]
        push_cast; ring
      linarith only [h1, hn_def]
    have hdQ : ((x : ℚ) ^ 2 - 1) = (rd : ℚ) * (g : ℚ) := by
      have h1 : (denSq : ℚ) = (rd : ℚ) * (g : ℚ) := by exact_mod_cast hrd_mul.symm
      have hd_def : (denSq : ℚ) = (x : ℚ) ^ 2 - 1 := by
        dsimp only [denSq]; rw [Nat.cast_sub (by nlinarith only [hx] : 1 ≤ x * x)]
        push_cast; ring
      linarith only [h1, hd_def]
    have hgQ : (g : ℚ) ≠ 0 := by positivity
    rw [hnQ, hdQ, mul_div_mul_right _ _ hgQ]
  set a := r.num.natAbs
  set c := r.den
  have hc_pos : 0 < c := r.pos
  have hrr_eq : r * r = ((a * a : ℕ) : ℚ) / ((c * c : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [div_mul_div_comm]
    have hnum_sq : (r.num : ℚ) * (r.num : ℚ) = ((a * a : ℕ) : ℚ) := by
      have hZ : r.num * r.num = ((a * a : ℕ) : ℤ) := by
        dsimp only [a]; exact Int.natAbs_mul_self.symm
      exact_mod_cast hZ
    rw [hnum_sq]; push_cast; rfl
  rw [hrat_eq, hrr_eq] at hr
  have hcQ : ((c * c : ℕ) : ℚ) ≠ 0 := by positivity
  have hrdQ : (rd : ℚ) ≠ 0 := by positivity
  have hcrossQ : (rn : ℚ) * ((c * c : ℕ) : ℚ) = (rd : ℚ) * ((a * a : ℕ) : ℚ) := by
    field_simp [hcQ, hrdQ] at hr; exact hr
  have hcrossN : rn * (c * c) = rd * (a * a) := by exact_mod_cast hcrossQ
  have hcop_ac : Nat.Coprime (a * a) (c * c) := by
    have h1 : Nat.Coprime a c := r.reduced
    exact (h1.mul_left h1).mul_right (h1.mul_left h1)
  have hrn_dvd : rn ∣ a * a :=
    hcop_rn.dvd_of_dvd_mul_left ⟨c * c, hcrossN.symm⟩
  have haa_dvd : a * a ∣ rn :=
    hcop_ac.dvd_of_dvd_mul_right ⟨rd, by rw [mul_comm (a * a) rd]; exact hcrossN⟩
  have hrn_eq : rn = a * a := Nat.dvd_antisymm hrn_dvd haa_dvd
  have hrd_eq : rd = c * c := by
    apply Nat.eq_of_mul_eq_mul_left hrn_pos
    calc rn * rd = rd * (a * a) := by rw [mul_comm, hrn_eq]
      _ = rn * (c * c) := hcrossN.symm
  have hsrn_eq : srn = a := by nlinarith only [hsrn_lo, hsrn_hi, hrn_eq]
  have hsrd_eq : srd = c := by nlinarith only [hsrd_lo, hsrd_hi, hrd_eq]
  exact hnot_both ⟨by rw [hsrn_eq, hrn_eq], by rw [hsrd_eq, hrd_eq]⟩

private def Loop2Inv (b n x maxN2 : ℕ) (st : Loop2State) : Prop :=
  match st with
  | .stop false => True
  | .stop true =>
    ∀ n₂ z₂ x₂ : ℕ, n < n₂ → n₂ ≤ maxN2 →
      (z₂ : ℝ) + (x₂ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₂ →
      z₂ * z₂ = b * x₂ * x₂ + 1 → x < x₂ →
      ¬ IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1))
  | .run idx uk vk =>
    1 ≤ idx ∧ IsPellPair b uk vk ((quadFieldUnit b) ^ (idx - 1)) ∧
      (∀ n₂ z₂ x₂ : ℕ, n < n₂ → n₂ < idx →
        (z₂ : ℝ) + (x₂ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₂ →
        z₂ * z₂ = b * x₂ * x₂ + 1 → x < x₂ →
        ¬ IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1)))

private lemma step2One_preserves {b M N n x maxN2 : ℕ} (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b) (hx2 : 2 ≤ x)
    {st : Loop2State} (hinv : Loop2Inv b n x maxN2 st) :
    Loop2Inv b n x maxN2 (step2One b M N n x maxN2 st) := by
  cases st with
  | stop ok => exact hinv
  | run idx uk vk =>
    rcases hinv with ⟨hidx1, hpair, hprev⟩
    rw [step2One_run]
    dsimp only []
    by_cases hgt : idx > maxN2
    · simp only [hgt, ↓reduceIte, Loop2Inv]
      intro n₂ z₂ x₂ hn_lt hn2_le hpell hsol hlt_x
      exact hprev n₂ z₂ x₂ hn_lt (by omega) hpell hsol hlt_x
    · simp only [hgt, ↓reduceIte]
      set uk' := (uk * M + b * vk * N) >>> 1
      set vk' := (uk * N + vk * M) >>> 1
      have hpair' : IsPellPair b uk' vk' ((quadFieldUnit b) ^ idx) := by
        have hstep := pell_step_isPellPair hsq hM hN hpair
        rwa [show idx - 1 + 1 = idx by omega] at hstep
      set okHere : Bool :=
        if idx > n && (uk' &&& 1) == 0 && (vk' &&& 1) == 0 then
          let z2 := uk' >>> 1
          let x2 := vk' >>> 1
          if z2 * z2 == b * x2 * x2 + 1 && x2 > x then
            let numSq := x2 * x2 - 1
            let denSq := x * x - 1
            let g := Nat.gcd numSq denSq
            let rn := numSq / g
            let rd := denSq / g
            let srn := isqrt70 rn
            let srd := isqrt70 rd
            srn * srn <= rn && rn < (srn + 1) * (srn + 1) &&
            srd * srd <= rd && rd < (srd + 1) * (srd + 1) &&
            !(srn * srn == rn && srd * srd == rd)
          else true
        else true
      cases hokHere : okHere
      · simp only [Bool.false_eq_true, ↓reduceIte, Loop2Inv]
      · simp only [↓reduceIte, Loop2Inv]
        refine ⟨by omega, by simpa using hpair', ?_⟩
        intro n₂ z₂ x₂ hn_lt hn2_lt hpell hsol hlt_x
        rcases eq_or_lt_of_le (by omega : n₂ ≤ idx) with rfl | hlt_idx
        · dsimp only [okHere] at hokHere
          obtain ⟨huk_eq, hvk_eq⟩ := pellPair_eq_two_mul_of_pell_one hsq hpair' hpell
          have heven_u : (uk' &&& 1) = 0 := by
            rw [Nat.and_one_is_mod, huk_eq]; omega
          have heven_v : (vk' &&& 1) = 0 := by
            rw [Nat.and_one_is_mod, hvk_eq]; omega
          have hz2_eq : uk' >>> 1 = z₂ := by
            rw [Nat.shiftRight_eq_div_pow, huk_eq]; omega
          have hx2_eq : vk' >>> 1 = x₂ := by
            rw [Nat.shiftRight_eq_div_pow, hvk_eq]; omega
          have hcond1 : (n₂ > n && (uk' &&& 1) == 0 && (vk' &&& 1) == 0) = true := by
            simp [hn_lt, heven_u, heven_v]
          simp only [hcond1, ↓reduceIte] at hokHere
          rw [hz2_eq, hx2_eq] at hokHere
          have hcond2 : (z₂ * z₂ == b * x₂ * x₂ + 1 && x₂ > x) = true := by
            simp [hsol, hlt_x]
          simp only [hcond2, ↓reduceIte] at hokHere
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hokHere
          rcases hokHere with ⟨⟨⟨⟨hsrn_lo, hsrn_hi⟩, hsrd_lo⟩, hsrd_hi⟩, hnot⟩
          exact not_isSquare_rat_of_reduced_non_square hx2 hlt_x hsrn_lo hsrn_hi
            hsrd_lo hsrd_hi (fun ⟨h1, h2⟩ ↦ by rcases hnot with hn1 | hn2 <;> contradiction)
        · exact hprev n₂ z₂ x₂ hn_lt hlt_idx hpell hsol hlt_x

private lemma step2Tree_preserves {b M N n x maxN2 : ℕ} (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b) (hx2 : 2 ≤ x) :
    ∀ (d : ℕ) {st : Loop2State},
      Loop2Inv b n x maxN2 st → Loop2Inv b n x maxN2 (step2Tree b M N n x maxN2 d st)
  | 0, _, h => step2One_preserves hsq hM hN hx2 h
  | d + 1, st, h => by
    rw [step2Tree_succ]
    have h1 := step2Tree_preserves hsq hM hN hx2 d h
    cases htree : step2Tree b M N n x maxN2 d st with
    | stop ok => rwa [htree] at h1
    | run idx uk vk =>
      rw [htree] at h1
      exact step2Tree_preserves hsq hM hN hx2 d h1

/-- **Soundness of `checkSecondLoop`**:
if `checkSecondLoop b M N n x maxN2 = true` (`2 ≤ x`), then no index `n < n₂ ≤ maxN2` yields a
positive Pell-1 solution `(z₂, x₂)` (`x < x₂`) whose ratio `(x₂^2 - 1) / (x^2 - 1)` is a rational
square. -/
theorem checkSecondLoop_sound {b M N n x maxN2 : ℕ} (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b) (hx2 : 2 ≤ x)
    (hok : checkSecondLoop b M N n x maxN2 = true) :
    ∀ n₂ z₂ x₂ : ℕ, n < n₂ → n₂ ≤ maxN2 →
      (z₂ : ℝ) + (x₂ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₂ →
      z₂ * z₂ = b * x₂ * x₂ + 1 → x < x₂ →
      ¬ IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1)) := by
  rw [checkSecondLoop_def] at hok
  split_ifs at hok with hle
  · intro n₂ _ _ hn_lt hn2_le; omega
  · have hinv0 : Loop2Inv b n x maxN2 (.run 1 2 0) :=
      ⟨le_rfl, ⟨by norm_num, Or.inl (by norm_num)⟩, fun _ _ _ _ hlt ↦ by omega⟩
    have hinv_fin := step2Tree_preserves hsq hM hN hx2 7 hinv0
    cases htree : step2Tree b M N n x maxN2 7 (.run 1 2 0) with
    | run _ _ _ =>
      rw [htree] at hok
      exact Bool.noConfusion hok
    | stop ok_b =>
      rw [htree] at hok hinv_fin
      subst hok
      exact hinv_fin

/-! ### Part 4: Candidate Verification (`checkCandidateX_sound` & `runCandLoop_sound`) -/

private lemma mul_n2_lt_nBd {a b l m₂ n₂ lGamHi lEpsLo l2sbHi : ℕ} {γ : ℝ}
    (hb : 2 ≤ b) (hba : b < a) (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hl : 1 ≤ l) (hm2_lt : m₂ < cmMax)
    (hγ_eq : γ = (pellOneUnit a) ^ l) (hGam_hi : Real.log γ ≤ (lGamHi : ℝ) / (oneFP : ℝ))
    (hlEps_pos : 0 < lEpsLo)
    (hlEps_lo : (lEpsLo : ℝ) / (oneFP : ℝ) ≤ Real.log (quadFieldUnit b))
    (hl2sb_hi : Real.log (2 * Real.sqrt b) ≤ (l2sbHi : ℝ) / (oneFP : ℝ))
    (hpow_c1 : (quadFieldUnit b) ^ n₂ / Real.sqrt b <
      cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m₂) :
    ((l * n₂ : ℕ) : ℝ) < (((cmMax * lGamHi + l * l2sbHi) / lEpsLo + 1 : ℕ) : ℝ) := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hδ_pos : 0 < pellOneUnit a := zero_lt_one.trans hδ1
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hc1_lt2 : cOne b (quadFieldUnit b) < 2 := cOne_lt_two hb hε1
  have hm2_le : m₂ ≤ cmMax := hm2_lt.le
  have hpow_lt : (quadFieldUnit b) ^ n₂ < (2 * Real.sqrt b) * (pellOneUnit a) ^ cmMax := by
    have h1 : (quadFieldUnit b) ^ n₂ <
        (cOne b (quadFieldUnit b) * Real.sqrt b) * (pellOneUnit a) ^ m₂ := by
      have := (div_lt_iff₀ hsb_pos).mp hpow_c1
      linarith [show cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m₂ * Real.sqrt b =
        (cOne b (quadFieldUnit b) * Real.sqrt b) * (pellOneUnit a) ^ m₂ by ring]
    have h2 : cOne b (quadFieldUnit b) * Real.sqrt b < 2 * Real.sqrt b :=
      mul_lt_mul_of_pos_right hc1_lt2 hsb_pos
    have h3 : (pellOneUnit a) ^ m₂ ≤ (pellOneUnit a) ^ cmMax := pow_le_pow_right₀ hδ1.le hm2_le
    have h4 : (cOne b (quadFieldUnit b) * Real.sqrt b) * (pellOneUnit a) ^ m₂ <
        (2 * Real.sqrt b) * (pellOneUnit a) ^ cmMax :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (pow_pos hδ_pos m₂))
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    exact h1.trans h4
  have hlog_lt := Real.log_lt_log (pow_pos hε_pos n₂) hpow_lt
  rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hδ_pos cmMax).ne',
    Real.log_pow] at hlog_lt
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hmul_l := mul_lt_mul_of_pos_left hlog_lt hl_pos
  have hlogγ_eq : Real.log γ = (l : ℝ) * Real.log (pellOneUnit a) := by
    rw [hγ_eq, Real.log_pow]
  have hlhs_eq : (l : ℝ) * ((n₂ : ℝ) * Real.log (quadFieldUnit b)) =
      ((l * n₂ : ℕ) : ℝ) * Real.log (quadFieldUnit b) := by push_cast; ring
  have hrhs_eq : (l : ℝ) * (Real.log (2 * Real.sqrt b) + (cmMax : ℝ) * Real.log (pellOneUnit a)) =
      (cmMax : ℝ) * Real.log γ + (l : ℝ) * Real.log (2 * Real.sqrt b) := by
    rw [hlogγ_eq]; ring
  rw [hlhs_eq, hrhs_eq] at hmul_l
  have h1 := mul_le_mul_of_nonneg_left hlEps_lo (Nat.cast_nonneg (l * n₂))
  have h2 := mul_le_mul_of_nonneg_left hGam_hi (Nat.cast_nonneg cmMax)
  have h3 := mul_le_mul_of_nonneg_left hl2sb_hi hl_pos.le
  have hnum_lt : ((l * n₂ : ℕ) : ℝ) * (lEpsLo : ℝ) ≤
      ((cmMax * lGamHi + l * l2sbHi : ℕ) : ℝ) := by
    have hsum : ((l * n₂ : ℕ) : ℝ) * ((lEpsLo : ℝ) / (oneFP : ℝ)) ≤
        (cmMax : ℝ) * ((lGamHi : ℝ) / (oneFP : ℝ)) +
          (l : ℝ) * ((l2sbHi : ℝ) / (oneFP : ℝ)) := by
      linarith only [hmul_l, h1, h2, h3]
    have hmul_fp := mul_le_mul_of_nonneg_right hsum oneFP_pos.le
    have hl_fp : ((l * n₂ : ℕ) : ℝ) * ((lEpsLo : ℝ) / (oneFP : ℝ)) * (oneFP : ℝ) =
        ((l * n₂ : ℕ) : ℝ) * (lEpsLo : ℝ) := by field_simp [oneFP_pos.ne']
    have hr_fp : ((cmMax : ℝ) * ((lGamHi : ℝ) / (oneFP : ℝ)) +
        (l : ℝ) * ((l2sbHi : ℝ) / (oneFP : ℝ))) * (oneFP : ℝ) =
        ((cmMax * lGamHi + l * l2sbHi : ℕ) : ℝ) := by
      push_cast; field_simp [oneFP_pos.ne']
    rwa [hl_fp, hr_fp] at hmul_fp
  have hnat_le : (l * n₂) * lEpsLo ≤ cmMax * lGamHi + l * l2sbHi := by exact_mod_cast hnum_lt
  have hdiv_le : l * n₂ ≤ (cmMax * lGamHi + l * l2sbHi) / lEpsLo :=
    (Nat.le_div_iff_mul_le hlEps_pos).mpr hnat_le
  exact_mod_cast Nat.lt_succ_of_le hdiv_le

private lemma checkCandidateX_sound {a b M N sB1 n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi stream : ℕ}
    (hb : 2 ≤ b) (hba : b < a) (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    (hsB1_lo : sB1 * sB1 ≤ b + 1) (hsB1_hi : b + 1 < (sB1 + 1) * (sB1 + 1))
    (hlEps_pos : 0 < lEpsLo)
    (hlEps_lo : (lEpsLo : ℝ) / (oneFP : ℝ) ≤ Real.log (quadFieldUnit b))
    (hlEps_hi : Real.log (quadFieldUnit b) ≤ (lEpsHi : ℝ) / (oneFP : ℝ))
    (hlSb_lo : (lSbLo : ℝ) / (oneFP : ℝ) ≤ Real.log (Real.sqrt b))
    (hlSb_hi : Real.log (Real.sqrt b) ≤ (lSbHi : ℝ) / (oneFP : ℝ))
    (hl2sb_hi : Real.log (2 * Real.sqrt b) ≤ (l2sbHi : ℝ) / (oneFP : ℝ))
    (hx_gt : 1 + b < x * x)
    (hok : (checkCandidateX b M N (sB1 + 1) n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi stream).2 = true)
    {m₁ m₂ n₂ y₁ z₂ x₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm2_lt : m₂ < cmMax) (hn_lt : n < n₂) (hx_lt : x < x₂)
    (ha_eq : (x : ℤ) ^ 2 - (a : ℤ) * (y₁ : ℤ) ^ 2 = 1)
    (hadd_a1 : (x : ℝ) + (y₁ : ℝ) * Real.sqrt a = (pellOneUnit a) ^ m₁)
    (hx_cheb : (x : ℝ) = ((pellOneUnit a) ^ m₁ + (pellOneUnit a) ^ (-(m₁ : ℤ))) / 2)
    (hz2_pell : (z₂ : ℝ) + (x₂ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₂)
    (hz2_eq : z₂ * z₂ = b * x₂ * x₂ + 1)
    (h2_low : 0 < -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (quadFieldUnit b) -
      Real.log (Real.sqrt b))
    (h2_up : -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (quadFieldUnit b) -
      Real.log (Real.sqrt b) <
      (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
        (quadFieldUnit b) ^ (-2 * (n₂ : ℤ)))
    (h2_c1 : (quadFieldUnit b) ^ n₂ / Real.sqrt b <
      cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m₂) :
    ¬ IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x : ℚ) ^ 2 - 1)) := by
  have hx2 : 2 ≤ x := by nlinarith only [hb, hx_gt]
  rw [checkCandidateX_def] at hok
  dsimp only [] at hok
  set sf := fpSqrtPredSq x
  set nPred := (x * x - 1) <<< 448
  set gamLo := (x <<< 224) + sf
  set gLn := fpLnBounds gamLo
  set lGamLo := gLn.lo
  set lGamHi := gLn.hi + 2
  set muNLo := (lEpsLo <<< 224) / lGamHi
  set muNHi := ((lEpsHi <<< 224) + lGamLo - 1) / lGamLo
  set cl := (popBits stream 6).1
  set s1 := (popBits stream 6).2
  set s2 := (checkOddPrimesAll x cl s1).1
  set okOdd := (checkOddPrimesAll x cl s1).2
  set w2 := isqrt70 ((x + 1) >>> 1)
  set isT2 := 2 * w2 * w2 == x + 1
  set q1 := (popQ s2).1
  set s3 := (popQ s2).2
  set cn2_1 := (popBits s3 7).1
  set s4 := (popBits s3 7).2
  set nBd1 := (cmMax * lGamHi + l2sbHi) / lEpsLo + 1
  set tauLo1 := (lSbLo <<< 224) / lGamHi
  set tauHi1 := ((lSbHi <<< 224) + lGamLo - 1) / lGamLo
  set okBd1 := verifyBDPower b M N 1 q1 cn2_1 lGamLo muNLo muNHi tauLo1 tauHi1 nBd1
  -- Extract common validity flags regardless of branch:
  have hcommon :
      (sf * sf ≤ nPred ∧ nPred < (sf + 1) * (sf + 1)) ∧
      gLn.ok = true ∧ 0 < lGamLo ∧
      (cl >= 1 && chebT (cl + 1) (sB1 + 1) > x) = true ∧
      okOdd = true ∧
      (w2 * w2 <= ((x + 1) >>> 1) && ((x + 1) >>> 1) < (w2 + 1) * (w2 + 1)) = true ∧
      okBd1 = true := by
    have hok_copy := hok
    cases hbr : (cl >= 2 && isT2)
    · rw [hbr] at hok_copy
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok_copy
      rcases hok_copy with ⟨⟨⟨⟨⟨⟨⟨h_sf, h_gok⟩, h_lg⟩, h_cl⟩, h_odd⟩, h_w2⟩, h_bd1⟩, _⟩
      exact ⟨by simpa [decide_eq_true_eq] using h_sf, h_gok, by simpa using h_lg,
        by rw [Bool.and_eq_true]; exact h_cl, h_odd,
        by rw [Bool.and_eq_true]; exact h_w2, h_bd1⟩
    · rw [hbr] at hok_copy
      simp only [↓reduceIte, Bool.and_eq_true] at hok_copy
      rcases hok_copy with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨h_sf, h_gok⟩, h_lg⟩, h_cl⟩, h_odd⟩, h_w2⟩, h_bd1⟩, _⟩, _⟩, _⟩
      exact ⟨by simpa [decide_eq_true_eq] using h_sf, h_gok, by simpa using h_lg,
        by rw [Bool.and_eq_true]; exact h_cl, h_odd,
        by rw [Bool.and_eq_true]; exact h_w2, h_bd1⟩
  rcases hcommon with ⟨hokSf, hgLn_ok, hlGamLo_pos, hokCl, hokOdd, hokW2, hokBd1⟩
  -- Establish γ = x + √(x^2 - 1) = (pellOneUnit a) ^ m₁ and its log interval:
  set γ : ℝ := (x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1)
  have hγ_eq_pow : γ = (pellOneUnit a) ^ m₁ := by
    have hya : (y₁ : ℝ) * Real.sqrt a = Real.sqrt ((x : ℝ) ^ 2 - 1) := by
      have hyR : (0 : ℝ) ≤ y₁ := Nat.cast_nonneg y₁
      have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hsq_id : (x : ℝ) ^ 2 - 1 = (y₁ : ℝ) ^ 2 * (a : ℝ) := by
        have hZ : (x : ℤ) ^ 2 - 1 = (y₁ : ℤ) ^ 2 * (a : ℤ) := by linarith only [ha_eq]
        exact_mod_cast hZ
      rw [hsq_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hyR]
    dsimp only [γ]; rw [← hya, hadd_a1]
  have hγ1 : 1 < γ := by
    dsimp only [γ]
    have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hs_nn : 0 ≤ Real.sqrt ((x : ℝ) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith only [hxR, hs_nn]
  obtain ⟨hsf_lo, hsf_hi⟩ := fp_sqrt_bounds hokSf.1 hokSf.2
  have hpred_eq : ((x * x - 1 : ℕ) : ℝ) = (x : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith only [hx2] : 1 ≤ x * x)]; push_cast; ring
  rw [hpred_eq] at hsf_lo hsf_hi
  have hgam_loR : (gamLo : ℝ) / (oneFP : ℝ) ≤ γ := by
    have hg_cast : (gamLo : ℝ) / (oneFP : ℝ) = (x : ℝ) + (sf : ℝ) / (oneFP : ℝ) := by
      dsimp only [gamLo]; rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]; push_cast
      field_simp [oneFP_pos.ne']
    dsimp only [γ]; linarith only [hg_cast, hsf_lo]
  have hgam_hiR : γ ≤ ((gamLo + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
    have hg_cast : ((gamLo + 1 : ℕ) : ℝ) / (oneFP : ℝ) =
        (x : ℝ) + ((sf + 1 : ℕ) : ℝ) / (oneFP : ℝ) := by
      dsimp only [gamLo]; rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]; push_cast
      field_simp [oneFP_pos.ne']; ring
    dsimp only [γ]; linarith only [hg_cast, hsf_hi.le]
  obtain ⟨hgam_ge_fp, _, hgLn_lo, hgLn_hi⟩ := fpLnBounds_sound hgLn_ok
  have hlGam_lo : (lGamLo : ℝ) / (oneFP : ℝ) ≤ Real.log γ :=
    hgLn_lo.trans (Real.log_le_log (div_pos (lt_of_lt_of_le oneFP_pos
      (by exact_mod_cast hgam_ge_fp)) oneFP_pos) hgam_loR)
  have hlGam_hi : Real.log γ ≤ (lGamHi : ℝ) / (oneFP : ℝ) := by
    have hlog_step := log_le_of_fp_bounds (k := 1) hgam_ge_fp (Nat.le_succ _) hgam_loR hgam_hiR
      (by simpa using hgam_ge_fp)
    have hcast2 : (lGamHi : ℝ) / (oneFP : ℝ) =
        (gLn.hi : ℝ) / (oneFP : ℝ) + 2 / (oneFP : ℝ) := by
      dsimp only [lGamHi]; push_cast; ring
    have h12 : 1 / (oneFP : ℝ) ≤ 2 / (oneFP : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) oneFP_pos.le
    linarith only [hlog_step, hgLn_hi, hcast2, h12]
  -- Interval bounds on log ε / log γ and (l * log √b) / log γ:
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hlogε_nn : 0 ≤ Real.log (quadFieldUnit b) := (Real.log_pos hε1).le
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hlsb_nn : 0 ≤ Real.log (Real.sqrt b) :=
    Real.log_nonneg (by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg b)]; norm_num
      exact_mod_cast (by omega : 1 ≤ b))
  obtain ⟨hmuN_lo, hmuN_hi⟩ := fp_div_interval_bounds hlogε_nn hlogγ_pos hlGamLo_pos
    hlEps_lo hlEps_hi hlGam_lo hlGam_hi
  have h1sb_lo : (lSbLo : ℝ) / (oneFP : ℝ) ≤ ((1 : ℕ) : ℝ) * Real.log (Real.sqrt b) := by
    rw [Nat.cast_one, one_mul]; exact hlSb_lo
  have h1sb_hi : ((1 : ℕ) : ℝ) * Real.log (Real.sqrt b) ≤ (lSbHi : ℝ) / (oneFP : ℝ) := by
    rw [Nat.cast_one, one_mul]; exact hlSb_hi
  obtain ⟨htau1_lo, htau1_hi⟩ := fp_div_interval_bounds
    (mul_nonneg (Nat.cast_nonneg 1) hlsb_nn) hlogγ_pos hlGamLo_pos
    h1sb_lo h1sb_hi hlGam_lo hlGam_hi
  -- Chebyshev exponent reduction:
  obtain ⟨u₀, hu₀_ge, hx_eq_cheb⟩ := exists_chebT_of_pellOneUnit_power hb hba hsq_a hsB1_lo hx_cheb
  have hsB1_ge1 : 1 ≤ sB1 := by
    by_contra! h0
    have hz : sB1 = 0 := by omega
    rw [hz] at hsB1_hi; omega
  obtain ⟨hm1_else, hm12_then⟩ := cheb_candidate_exponent_cases (by omega : 2 ≤ sB1 + 1)
    hu₀_ge hm₁ hx_eq_cheb hokCl hokOdd hokW2
  cases hbr : (cl >= 2 && isT2)
  · -- Branch `cl >= 2 && isT2 = false`: `m₁ = 1`
    rw [hbr] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    have hm1_eq := hm1_else hbr
    subst hm1_eq
    have hok2Loop := hok.2
    have hnBd1 := mul_n2_lt_nBd hb hba hsq_a hsq_b le_rfl hm2_lt hγ_eq_pow hlGam_hi
      hlEps_pos hlEps_lo hl2sb_hi h2_c1
    rw [one_mul l2sbHi] at hnBd1
    obtain ⟨hlin_low, hlin_up⟩ := linearForm_gamma_of_second_sol le_rfl hγ_eq_pow h2_low h2_up
    have hn2_1 := verifyBDPower_sound hb hsq_b hM hN le_rfl hγ1 hlGamLo_pos hlGam_lo
      hmuN_lo hmuN_hi htau1_lo htau1_hi hnBd1 hlin_low hlin_up hokBd1
    exact checkSecondLoop_sound hsq_b hM hN hx2 hok2Loop n₂ z₂ x₂ hn_lt hn2_1
      hz2_pell hz2_eq hx_lt
  · -- Branch `cl >= 2 && isT2 = true`: `m₁ = 1 ∨ m₁ = 2`
    rw [hbr] at hok
    simp only [↓reduceIte] at hok
    set w4 := isqrt70 ((w2 + 1) >>> 1)
    set q2 := (popQ s4).1
    set s5 := (popQ s4).2
    set cn2_2 := (popBits s5 7).1
    set nBd2 := (cmMax * lGamHi + 2 * l2sbHi) / lEpsLo + 1
    set tauLo2 := ((2 * lSbLo) <<< 224) / lGamHi
    set tauHi2 := (((2 * lSbHi) <<< 224) + lGamLo - 1) / lGamLo
    set maxN2 := if cn2_2 > cn2_1 then cn2_2 else cn2_1
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨_, hokNo4⟩, hokBd2⟩, hok2Loop⟩
    have hokNo4' : (w4 * w4 <= ((w2 + 1) >>> 1) &&
        ((w2 + 1) >>> 1) < (w4 + 1) * (w4 + 1) && !(2 * w4 * w4 == w2 + 1)) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨hokNo4.1, hokNo4.2⟩
    have hm12 := hm12_then w4 hokNo4'
    have hn2_le_max : n₂ ≤ maxN2 := by
      rcases hm12 with rfl | rfl
      · have hnBd1 := mul_n2_lt_nBd hb hba hsq_a hsq_b le_rfl hm2_lt hγ_eq_pow hlGam_hi
          hlEps_pos hlEps_lo hl2sb_hi h2_c1
        rw [one_mul l2sbHi] at hnBd1
        obtain ⟨hlin_low, hlin_up⟩ := linearForm_gamma_of_second_sol le_rfl hγ_eq_pow h2_low h2_up
        have hn2_1 := verifyBDPower_sound hb hsq_b hM hN le_rfl hγ1 hlGamLo_pos hlGam_lo
          hmuN_lo hmuN_hi htau1_lo htau1_hi hnBd1 hlin_low hlin_up hokBd1
        dsimp only [maxN2]; split_ifs <;> omega
      · have h2sb_lo : (((2 * lSbLo : ℕ) : ℝ) / (oneFP : ℝ)) ≤
            ((2 : ℕ) : ℝ) * Real.log (Real.sqrt b) := by
          rw [Nat.cast_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hlSb_lo (Nat.cast_nonneg 2)
        have h2sb_hi : ((2 : ℕ) : ℝ) * Real.log (Real.sqrt b) ≤
            (((2 * lSbHi : ℕ) : ℝ) / (oneFP : ℝ)) := by
          rw [Nat.cast_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hlSb_hi (Nat.cast_nonneg 2)
        obtain ⟨htau2_lo, htau2_hi⟩ := fp_div_interval_bounds
          (mul_nonneg (Nat.cast_nonneg 2) hlsb_nn) hlogγ_pos hlGamLo_pos
          h2sb_lo h2sb_hi hlGam_lo hlGam_hi
        have hnBd2 := mul_n2_lt_nBd hb hba hsq_a hsq_b (by decide : 1 ≤ 2) hm2_lt hγ_eq_pow hlGam_hi
          hlEps_pos hlEps_lo hl2sb_hi h2_c1
        obtain ⟨hlin_low, hlin_up⟩ := linearForm_gamma_of_second_sol (by decide : 1 ≤ 2)
          hγ_eq_pow h2_low h2_up
        have hn2_2 := verifyBDPower_sound hb hsq_b hM hN (by decide : 1 ≤ 2) hγ1 hlGamLo_pos
          hlGam_lo hmuN_lo hmuN_hi htau2_lo htau2_hi hnBd2 hlin_low hlin_up hokBd2
        dsimp only [maxN2]; split_ifs <;> omega
    exact checkSecondLoop_sound hsq_b hM hN hx2 hok2Loop n₂ z₂ x₂ hn_lt hn2_le_max
      hz2_pell hz2_eq hx_lt

private def CandInv (b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 : ℕ)
    (st : CandState) : Prop :=
  match st with
  | .stop false => True
  | .stop true =>
    ∀ n₁ z₁ x₁ : ℕ, 1 ≤ n₁ → n₁ ≤ cn1 →
      (z₁ : ℝ) + (x₁ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₁ →
      z₁ * z₁ = b * x₁ * x₁ + 1 → 1 + b < x₁ * x₁ →
      ∃ strm : ℕ,
        (checkCandidateX b M N uMin n₁ x₁ lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm).2 = true
  | .run n uk vk _ =>
    1 ≤ n ∧ IsPellPair b uk vk ((quadFieldUnit b) ^ (n - 1)) ∧
      (∀ n₁ z₁ x₁ : ℕ, 1 ≤ n₁ → n₁ < n →
        (z₁ : ℝ) + (x₁ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₁ →
        z₁ * z₁ = b * x₁ * x₁ + 1 → 1 + b < x₁ * x₁ →
        ∃ strm : ℕ,
          (checkCandidateX b M N uMin n₁ x₁ lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm).2 = true)

private lemma candOne_preserves {b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 : ℕ}
    (hsq : ¬ IsSquare (b : ℤ)) (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    {st : CandState}
    (hinv : CandInv b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 st) :
    CandInv b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1
      (candOne b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 st) := by
  cases st with
  | stop ok => exact hinv
  | run n uk vk strm =>
    rcases hinv with ⟨hn1, hpair, hprev⟩
    rw [candOne_run]
    dsimp only []
    by_cases hgt : n > cn1
    · simp only [hgt, ↓reduceIte, CandInv]
      intro n₁ z₁ x₁ h1 hn_le hpell hsol hgt_x
      exact hprev n₁ z₁ x₁ h1 (by omega) hpell hsol hgt_x
    · simp only [hgt, ↓reduceIte]
      set uk' := (uk * M + b * vk * N) >>> 1
      set vk' := (uk * N + vk * M) >>> 1
      have hpair' : IsPellPair b uk' vk' ((quadFieldUnit b) ^ n) := by
        have hstep := pell_step_isPellPair hsq hM hN hpair
        rwa [show n - 1 + 1 = n by omega] at hstep
      by_cases heven : ((uk' &&& 1) == 0 && (vk' &&& 1) == 0) = true
      · simp only [heven, ↓reduceIte]
        set z := uk' >>> 1
        set x := vk' >>> 1
        by_cases hcand : (z * z == b * x * x + 1 && x * x > 1 + b) = true
        · simp only [hcand, ↓reduceIte]
          rcases hres : checkCandidateX b M N uMin n x lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm
            with ⟨strm', okX⟩
          cases okX
          · simp only [Bool.false_eq_true, ↓reduceIte, CandInv]
          · simp only [↓reduceIte, CandInv]
            refine ⟨by omega, by simpa using hpair', ?_⟩
            intro n₁ z₁ x₁ h1 hn_lt hpell hsol hgt_x
            rcases eq_or_lt_of_le (by omega : n₁ ≤ n) with rfl | hlt_n
            · obtain ⟨huk_eq, hvk_eq⟩ := pellPair_eq_two_mul_of_pell_one hsq hpair' hpell
              have hx_eq : x = x₁ := by
                dsimp only [x]; rw [Nat.shiftRight_eq_div_pow, hvk_eq]; omega
              rw [hx_eq] at hres
              exact ⟨strm, by rw [hres]⟩
            · exact hprev n₁ z₁ x₁ h1 hlt_n hpell hsol hgt_x
        · simp only [hcand, CandInv]
          refine ⟨by omega, by simpa using hpair', ?_⟩
          intro n₁ z₁ x₁ h1 hn_lt hpell hsol hgt_x
          rcases eq_or_lt_of_le (by omega : n₁ ≤ n) with rfl | hlt_n
          · obtain ⟨huk_eq, hvk_eq⟩ := pellPair_eq_two_mul_of_pell_one hsq hpair' hpell
            have hz_eq : z = z₁ := by
              dsimp only [z]; rw [Nat.shiftRight_eq_div_pow, huk_eq]; omega
            have hx_eq : x = x₁ := by
              dsimp only [x]; rw [Nat.shiftRight_eq_div_pow, hvk_eq]; omega
            rw [hz_eq, hx_eq] at hcand
            exfalso; apply hcand; simp [hsol, hgt_x]
          · exact hprev n₁ z₁ x₁ h1 hlt_n hpell hsol hgt_x
      · simp only [heven, CandInv]
        refine ⟨by omega, by simpa using hpair', ?_⟩
        intro n₁ z₁ x₁ h1 hn_lt hpell hsol hgt_x
        rcases eq_or_lt_of_le (by omega : n₁ ≤ n) with rfl | hlt_n
        · obtain ⟨huk_eq, hvk_eq⟩ := pellPair_eq_two_mul_of_pell_one hsq hpair' hpell
          have heu : (uk' &&& 1) = 0 := by rw [Nat.and_one_is_mod, huk_eq]; omega
          have hev : (vk' &&& 1) = 0 := by rw [Nat.and_one_is_mod, hvk_eq]; omega
          exfalso; apply heven; simp [heu, hev]
        · exact hprev n₁ z₁ x₁ h1 hlt_n hpell hsol hgt_x

private lemma candTree_preserves {b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 : ℕ}
    (hsq : ¬ IsSquare (b : ℤ)) (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b) :
    ∀ (d : ℕ) {st : CandState},
      CandInv b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 st →
      CandInv b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1
        (candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st)
  | 0, _, h => candOne_preserves hsq hM hN h
  | d + 1, st, h => by
    rw [candTree_succ]
    have h1 := candTree_preserves hsq hM hN d h
    cases htree : candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 d st with
    | stop ok => rwa [htree] at h1
    | run n uk vk strm =>
      rw [htree] at h1
      exact candTree_preserves hsq hM hN d h1

private lemma runCandLoop_sound {b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2 : ℕ}
    (hsq : ¬ IsSquare (b : ℤ)) (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    (hok : runCandLoop b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 s2 = true) :
    ∀ n₁ z₁ x₁ : ℕ, 1 ≤ n₁ → n₁ ≤ cn1 →
      (z₁ : ℝ) + (x₁ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₁ →
      z₁ * z₁ = b * x₁ * x₁ + 1 → 1 + b < x₁ * x₁ →
      ∃ strm : ℕ,
        (checkCandidateX b M N uMin n₁ x₁ lEpsLo lEpsHi lSbLo lSbHi l2sbHi strm).2 = true := by
  rw [runCandLoop_def] at hok
  have hinv0 : CandInv b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 (.run 1 2 0 s2) :=
    ⟨le_rfl, ⟨by norm_num, Or.inl (by norm_num)⟩, fun _ _ _ h1 hlt ↦ by omega⟩
  have hinv_fin := candTree_preserves hsq hM hN 7 hinv0
  cases htree : candTree b M N uMin lEpsLo lEpsHi lSbLo lSbHi l2sbHi cn1 7 (.run 1 2 0 s2) with
  | run _ _ _ _ =>
    rw [htree] at hok
    exact Bool.noConfusion hok
  | stop ok_b =>
    rw [htree] at hok hinv_fin
    subst hok
    exact hinv_fin

/-! ### Part 5: Single-`b` Soundness (`checkSingleB_sound`) and Range Tree (`verifyNode_sound`) -/

private lemma smaller_exp_le_cn1_of_cert
    {b M N lEpsLo muLo muHi qStep1 pStep1 cn1 m₁ n₁ m₂ n₂ : ℕ}
    (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ))
    (hM_eq : M = Pell.minPellFourM b) (hN_eq : N = Pell.minPellFourN b)
    (hlEps_pos_b : 0 < lEpsLo)
    (hlEps_lo : (lEpsLo : ℝ) / (oneFP : ℝ) ≤ Real.log (quadFieldUnit b))
    (hmu_lo : (muLo : ℝ) / (oneFP : ℝ) ≤ cfMu b)
    (hmu_hi : cfMu b ≤ (muHi : ℝ) / (oneFP : ℝ))
    (hq1_ge : cmMax ≤ qStep1)
    (herr_lt : (if natAbsDiff (qStep1 * muLo) (pStep1 <<< 224) >=
        natAbsDiff (qStep1 * muHi) (pStep1 <<< 224)
      then natAbsDiff (qStep1 * muLo) (pStep1 <<< 224)
      else natAbsDiff (qStep1 * muHi) (pStep1 <<< 224)) * 2 * cmMax < oneFP)
    (hcop_pq : Nat.gcd pStep1 qStep1 = 1)
    (hcn1_lt : cn1 < 120)
    (huk1_ge2 : 2 ≤ pellUkFast b M N (cn1 + 1))
    (hrhs_cn1 : 2 * qStep1 * cmMax * (4 * b + 2) * oneFP ≤
      (pellUkFast b M N (cn1 + 1) - 1) * (pellUkFast b M N (cn1 + 1) - 1) * lEpsLo)
    (hm_lt : m₁ < m₂) (hm2_lt_cm : m₂ < cmMax)
    (hcf : |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
        ((m₂ - m₁ : ℕ) : ℝ) * cfMu b| <
      cfConstC0 b (2 ^ 64 : ℝ) * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ))) :
    n₁ ≤ cn1 := by
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
  set pShift := pStep1 <<< 224
  set errLo := natAbsDiff (qStep1 * muLo) pShift
  set errHi := natAbsDiff (qStep1 * muHi) pShift
  set errMax := if errLo >= errHi then errLo else errHi
  set ukCn1 := pellUkFast b M N (cn1 + 1)
  set q : ℕ := m₂ - m₁
  set p : ℤ := (m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ)
  have hq_pos : 1 ≤ q := by omega
  have hq_lt_cm : q < cmMax := by omega
  have hq_lt_q1 : q < qStep1 := hq_lt_cm.trans_le hq1_ge
  have hqp_ne : (q : ℤ) * (pStep1 : ℤ) ≠ p * (qStep1 : ℤ) := by
    intro heq
    have habs_eq : q * pStep1 = p.natAbs * qStep1 := by
      have hZ := congrArg Int.natAbs heq
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natAbs_natCast] at hZ
    have hdvd_prod : qStep1 ∣ q * pStep1 := ⟨p.natAbs, by rw [habs_eq, mul_comm]⟩
    have hcop' : Nat.Coprime qStep1 pStep1 := Nat.Coprime.symm hcop_pq
    have hdvd_q : qStep1 ∣ q := hcop'.dvd_of_dvd_mul_right hdvd_prod
    have hle_q : qStep1 ≤ q := Nat.le_of_dvd (by omega) hdvd_q
    omega
  have hint_ge1 : (1 : ℝ) ≤ |(q : ℝ) * (pStep1 : ℝ) - (p : ℝ) * (qStep1 : ℝ)| := by
    have hneZ : (q : ℤ) * (pStep1 : ℤ) - p * (qStep1 : ℤ) ≠ 0 := sub_ne_zero.mpr hqp_ne
    have h1Z : (1 : ℤ) ≤ |(q : ℤ) * (pStep1 : ℤ) - p * (qStep1 : ℤ)| :=
      Int.one_le_abs hneZ
    have hR : (1 : ℝ) ≤ (((|(q : ℤ) * (pStep1 : ℤ) - p * (qStep1 : ℤ)| : ℤ)) : ℝ) := by
      exact_mod_cast h1Z
    rwa [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast] at hR
  have herr_mu : |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| < 1 / (2 * (cmMax : ℝ)) := by
    have hm_lo : ((qStep1 * muLo : ℕ) : ℝ) ≤ (qStep1 : ℝ) * cfMu b * (oneFP : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hmu_lo (Nat.cast_nonneg qStep1)
      rw [mul_div_assoc'] at hm
      have h1 := (div_le_iff₀ oneFP_pos).mp hm
      push_cast; exact h1
    have hm_hi : (qStep1 : ℝ) * cfMu b * (oneFP : ℝ) ≤ ((qStep1 * muHi : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hmu_hi (Nat.cast_nonneg qStep1)
      rw [mul_div_assoc'] at hm
      have h1 := (le_div_iff₀ oneFP_pos).mp hm
      push_cast; exact h1
    have habs_fp := abs_sub_le_max_natAbsDiff (P := pShift) hm_lo hm_hi
    change |(qStep1 : ℝ) * cfMu b * (oneFP : ℝ) - (pShift : ℝ)| ≤ (errMax : ℝ) at habs_fp
    have hp_eq : (pShift : ℝ) = (pStep1 : ℝ) * (oneFP : ℝ) := by
      dsimp only [pShift]; rw [Nat.shiftLeft_eq, ← oneFP_eq_pow]; push_cast; rfl
    have hdiv : |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| ≤ (errMax : ℝ) / (oneFP : ℝ) := by
      rw [le_div_iff₀ oneFP_pos]
      have hid : |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| * (oneFP : ℝ) =
          |(qStep1 : ℝ) * cfMu b * (oneFP : ℝ) - (pShift : ℝ)| := by
        calc |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| * (oneFP : ℝ)
            = |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| * |(oneFP : ℝ)| := by
              rw [abs_of_pos oneFP_pos]
          _ = |((qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)) * (oneFP : ℝ)| := (abs_mul _ _).symm
          _ = |(qStep1 : ℝ) * cfMu b * (oneFP : ℝ) - (pShift : ℝ)| := by
              rw [sub_mul, hp_eq]
      linarith only [habs_fp, hid]
    have hcm_pos : (0 : ℝ) < cmMax := by rw [cmMax_cast_eq]; positivity
    have hlt_fp : (errMax : ℝ) / (oneFP : ℝ) < 1 / (2 * (cmMax : ℝ)) := by
      rw [div_lt_div_iff₀ oneFP_pos (mul_pos zero_lt_two hcm_pos)]
      have hR : (errMax : ℝ) * 2 * (cmMax : ℝ) < (oneFP : ℝ) := by exact_mod_cast herr_lt
      linarith only [hR]
    exact hdiv.trans_lt hlt_fp
  have hcf_lb : 1 / (2 * (qStep1 : ℝ)) < |(p : ℝ) - (q : ℝ) * cfMu b| := by
    have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
    have hq1_abs : |(qStep1 : ℝ)| = (qStep1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg qStep1)
    have htri : |(q : ℝ) * (pStep1 : ℝ) - (p : ℝ) * (qStep1 : ℝ)| ≤
        (q : ℝ) * |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| +
          (qStep1 : ℝ) * |(p : ℝ) - (q : ℝ) * cfMu b| := by
      have hid : (q : ℝ) * (pStep1 : ℝ) - (p : ℝ) * (qStep1 : ℝ) =
          -((q : ℝ) * ((qStep1 : ℝ) * cfMu b - (pStep1 : ℝ))) -
            (qStep1 : ℝ) * ((p : ℝ) - (q : ℝ) * cfMu b) := by ring
      rw [hid]
      calc |-((q : ℝ) * ((qStep1 : ℝ) * cfMu b - (pStep1 : ℝ))) -
              (qStep1 : ℝ) * ((p : ℝ) - (q : ℝ) * cfMu b)|
          ≤ |-((q : ℝ) * ((qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)))| +
              |(qStep1 : ℝ) * ((p : ℝ) - (q : ℝ) * cfMu b)| := abs_sub _ _
        _ = (q : ℝ) * |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| +
              (qStep1 : ℝ) * |(p : ℝ) - (q : ℝ) * cfMu b| := by
              rw [abs_neg, abs_mul, abs_mul, hq_abs, hq1_abs]
    have hcm_pos : (0 : ℝ) < cmMax := by rw [cmMax_cast_eq]; positivity
    have hq_le_cmR : (q : ℝ) ≤ (cmMax : ℝ) := by exact_mod_cast hq_lt_cm.le
    have hterm1 : (q : ℝ) * |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)| < 1 / 2 := by
      calc (q : ℝ) * |(qStep1 : ℝ) * cfMu b - (pStep1 : ℝ)|
          < (cmMax : ℝ) * (1 / (2 * (cmMax : ℝ))) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le_cmR (abs_nonneg _))
              (mul_lt_mul_of_pos_left herr_mu hcm_pos)
        _ = 1 / 2 := by field_simp [hcm_pos.ne']
    have hq1_posR : (0 : ℝ) < qStep1 := lt_of_lt_of_le hcm_pos (by exact_mod_cast hq1_ge)
    rw [div_lt_iff₀ (mul_pos zero_lt_two hq1_posR)]
    nlinarith only [hint_ge1, htri, hterm1]
  -- Combine 1 / (2 * qStep1) < |p - q * cfMu b| < cfConstC0 b (2^64) * ε^{-2 n₁}:
  have hcf' : |(p : ℝ) - (q : ℝ) * cfMu b| <
      cfConstC0 b (cmMax : ℝ) * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) := by
    rw [cmMax_cast_eq]; simpa [p, q] using hcf
  have hlt_comb := hcf_lb.trans hcf'
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hpow_pos : 0 < (quadFieldUnit b) ^ (2 * n₁) := pow_pos hε_pos _
  have hzpow_eq : (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) =
      1 / ((quadFieldUnit b) ^ (2 * n₁)) := by
    rw [show (-2 * (n₁ : ℤ)) = -(((2 * n₁ : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  rw [hzpow_eq, mul_one_div] at hlt_comb
  have hc1_pos : 0 < cOne b (quadFieldUnit b) :=
    zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hc1_lt2 : cOne b (quadFieldUnit b) < 2 := cOne_lt_two hb hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcm_pos : (0 : ℝ) < cmMax := by rw [cmMax_cast_eq]; positivity
  have hq1_posR : (0 : ℝ) < qStep1 := lt_of_lt_of_le hcm_pos (by exact_mod_cast hq1_ge)
  have hlEps_posR : (0 : ℝ) < lEpsLo := by exact_mod_cast hlEps_pos_b
  have hc0_lt : cfConstC0 b (cmMax : ℝ) <
      (cmMax : ℝ) * ((4 * b + 2 : ℕ) : ℝ) * ((oneFP : ℝ) / (lEpsLo : ℝ)) := by
    rw [cfConstC0_def, div_eq_mul_one_div]
    have hc1_b : cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b) <
        ((4 * b + 2 : ℕ) : ℝ) := by
      have hs : cOne b (quadFieldUnit b) ^ 2 < 4 := by nlinarith only [hc1_pos, hc1_lt2]
      have hm := mul_lt_mul_of_pos_right hs hb_pos
      push_cast; linarith only [hm, hc1_lt2]
    have hinv_e : 1 / Real.log (quadFieldUnit b) ≤ (oneFP : ℝ) / (lEpsLo : ℝ) := by
      rw [div_le_div_iff₀ hlogε_pos hlEps_posR]
      have h1 := (div_le_iff₀ oneFP_pos).mp hlEps_lo
      linarith only [h1]
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc1_b hcm_pos)
        (one_div_pos.mpr hlogε_pos))
      (mul_le_mul_of_nonneg_left hinv_e (by positivity))
  have hpow_lt1 : (quadFieldUnit b) ^ (2 * n₁) <
      2 * (qStep1 : ℝ) * cfConstC0 b (cmMax : ℝ) := by
    have h := (div_lt_div_iff₀ (mul_pos zero_lt_two hq1_posR) hpow_pos).mp hlt_comb
    linarith only [h]
  have hpow_lt2 : (quadFieldUnit b) ^ (2 * n₁) <
      ((2 * qStep1 * cmMax * (4 * b + 2) * oneFP : ℕ) : ℝ) / (lEpsLo : ℝ) := by
    calc (quadFieldUnit b) ^ (2 * n₁)
        < 2 * (qStep1 : ℝ) *
            ((cmMax : ℝ) * ((4 * b + 2 : ℕ) : ℝ) * ((oneFP : ℝ) / (lEpsLo : ℝ))) :=
          hpow_lt1.trans (mul_lt_mul_of_pos_left hc0_lt (mul_pos zero_lt_two hq1_posR))
      _ = ((2 * qStep1 * cmMax * (4 * b + 2) * oneFP : ℕ) : ℝ) / (lEpsLo : ℝ) := by
          push_cast; field_simp [hlEps_posR.ne']
  have huk_ge :
      ((2 * qStep1 * cmMax * (4 * b + 2) * oneFP : ℕ) : ℝ) / (lEpsLo : ℝ) ≤
        ((ukCn1 - 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ hlEps_posR]
    have hR : ((2 * qStep1 * cmMax * (4 * b + 2) * oneFP : ℕ) : ℝ) ≤
        (((ukCn1 - 1) * (ukCn1 - 1) * lEpsLo : ℕ) : ℝ) := by exact_mod_cast hrhs_cn1
    push_cast at hR ⊢
    nlinarith only [hR]
  have huk_pow := pellUkFast_lt_pow hb hsq_b hM_eq hN_eq (by omega : 1 ≤ cn1 + 1)
    (by omega : cn1 + 1 < 128) huk1_ge2
  change ((ukCn1 - 1 : ℕ) : ℝ) < (quadFieldUnit b) ^ (cn1 + 1) at huk_pow
  have huk_sq_lt : ((ukCn1 - 1 : ℕ) : ℝ) ^ 2 < (quadFieldUnit b) ^ (2 * (cn1 + 1)) := by
    have h1 := pow_lt_pow_left₀ huk_pow (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
    rwa [← pow_mul, mul_comm (cn1 + 1) 2] at h1
  have hlt_exp : 2 * n₁ < 2 * (cn1 + 1) :=
    (pow_lt_pow_iff_right₀ hε1).mp (lt_trans (lt_of_lt_of_le hpow_lt2 huk_ge) huk_sq_lt)
  omega

/-- **Soundness of `checkSingleB`**:
if `checkSingleB b stream0 = true` for `2 ≤ b ≤ 10000`, then `AtMostOneSolution a b` holds for all
`a > b`. -/
theorem checkSingleB_sound {b stream0 : ℕ} (hb : 2 ≤ b) (hb_hi : b ≤ 10000)
    (hok : checkSingleB b stream0 = true) :
    ∀ a : ℕ, b < a → AtMostOneSolution a b := by
  rw [checkSingleB_def] at hok
  dsimp only [] at hok
  set s := isqrtSmall b
  cases hsq_eq : (s * s == b)
  · rw [hsq_eq] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    set mp := pqaMinPellFour b s
    set M := mp.M
    set N := mp.N
    set sbLo := fpSqrtB b s
    set bShift := b <<< 448
    set epsLo := (M * oneFP + N * sbLo) >>> 1
    set epsHi := ((M * oneFP + N * (sbLo + 1)) >>> 1) + 1
    set eLn := fpLnBounds epsLo
    set lEpsLo := eLn.lo
    set lEpsHi := eLn.hi + 4
    set bLn := fpLnBounds (b <<< 224)
    set lSbLo := bLn.lo >>> 1
    set lSbHi := (bLn.hi + 1) >>> 1
    set muLo := (lSbLo <<< 224) / lEpsHi
    set muHi := ((lSbHi <<< 224) + lEpsLo - 1) / lEpsLo
    set muMid := (muLo + muHi) >>> 1
    set qStep1 := (popQ stream0).1
    set s1 := (popQ stream0).2
    set cn1 := (popBits s1 7).1
    set s2 := (popBits s1 7).2
    set pStep1 := (qStep1 * muMid + (1 <<< 223)) >>> 224
    set pShift := pStep1 <<< 224
    set errLo := natAbsDiff (qStep1 * muLo) pShift
    set errHi := natAbsDiff (qStep1 * muHi) pShift
    set errMax := if errLo >= errHi then errLo else errHi
    set ukCn1 := pellUkFast b M N (cn1 + 1)
    set sB1 := isqrtSmall (b + 1)
    set uMin := sB1 + 1
    set l2sbHi := cLn2Hi + lSbHi
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hokSq, hmp_ok⟩, hokMN⟩, hokSb⟩, hokEps⟩, heLn_ok⟩, hbLn_ok⟩,
      hokQ1⟩, hokCn1⟩, hokSB1⟩, hlEps_pos_b⟩, hcandLoop⟩
    simp only [decide_eq_true_eq] at hokSq hokSb hokEps hokCn1 hokSB1 hlEps_pos_b
    simp only [decide_eq_true_eq, beq_iff_eq] at hokQ1
    have hnot53 : !(b == 5 && M == 3) = true := hokMN.1.2
    have hM_lt350 : M < 2 ^ 350 := by
      have h1 : M < 1 <<< 350 := by simpa [decide_eq_true_eq] using hokMN.1.1.1.2
      exact Eq.mp (congrArg (M < ·) (one_shiftLeft_eq_pow 350)) h1
    have hN_lt350 : N < 2 ^ 350 := by
      have h1 : N < 1 <<< 350 := by simpa [decide_eq_true_eq] using hokMN.1.1.2
      exact Eq.mp (congrArg (N < ·) (one_shiftLeft_eq_pow 350)) h1
    obtain ⟨hM_eq, hN_eq⟩ := pqaMinPellFour_sound hb hokSq.1 hokSq.2 hmp_ok hnot53
    change M = Pell.minPellFourM b at hM_eq
    change N = Pell.minPellFourN b at hN_eq
    have hsq_b : ¬ IsSquare (b : ℤ) := by
      rintro ⟨k, hk⟩
      have hk_abs : k.natAbs * k.natAbs = b := by
        have hZ : ((k.natAbs * k.natAbs : ℕ) : ℤ) = (b : ℤ) := by
          rw [Int.natAbs_mul_self, ← hk]
        exact_mod_cast hZ
      rcases le_or_gt k.natAbs s with hle | hgt
      · have hmul := Nat.mul_le_mul hle hle
        omega
      · have h1 : s + 1 ≤ k.natAbs := hgt
        have hmul := Nat.mul_le_mul h1 h1
        omega
    -- Interval bounds on √b, ε, log ε, log √b, log(2 √b), and cfMu b:
    obtain ⟨hsb_lo, hsb_hi⟩ := fp_sqrt_bounds hokSb.1 hokSb.2
    have heps_lo : (epsLo : ℝ) / (oneFP : ℝ) ≤ quadFieldUnit b := by
      have hdiv : epsLo * 2 ≤ M * oneFP + N * sbLo := by
        dsimp only [epsLo]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ 2
      have hdivR : (epsLo : ℝ) * 2 ≤ (M : ℝ) * (oneFP : ℝ) + (N : ℝ) * (sbLo : ℝ) := by
        exact_mod_cast hdiv
      have hε_eq : quadFieldUnit b = ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
        rw [hM_eq, hN_eq, quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
      have hsb_mul := mul_le_mul_of_nonneg_left hsb_lo (Nat.cast_nonneg N)
      rw [mul_div_assoc'] at hsb_mul
      have hsb_mul' := (div_le_iff₀ oneFP_pos).mp hsb_mul
      rw [hε_eq, div_le_div_iff₀ oneFP_pos zero_lt_two]
      linarith only [hdivR, hsb_mul']
    have heps_hi : quadFieldUnit b ≤ (epsHi : ℝ) / (oneFP : ℝ) := by
      have hdiv : M * oneFP + N * (sbLo + 1) < epsHi * 2 := by
        dsimp only [epsHi]; rw [Nat.shiftRight_eq_div_pow]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_succ_self _)
      have hdivR : (M : ℝ) * (oneFP : ℝ) + (N : ℝ) * ((sbLo + 1 : ℕ) : ℝ) < (epsHi : ℝ) * 2 := by
        exact_mod_cast hdiv
      have hε_eq : quadFieldUnit b = ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
        rw [hM_eq, hN_eq, quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
      have hsb_mul := mul_le_mul_of_nonneg_left hsb_hi.le (Nat.cast_nonneg N)
      rw [mul_div_assoc'] at hsb_mul
      have hsb_mul' := (le_div_iff₀ oneFP_pos).mp hsb_mul
      rw [hε_eq, div_le_div_iff₀ zero_lt_two oneFP_pos]
      linarith only [hdivR, hsb_mul']
    obtain ⟨heps_ge_fp, _, heLn_lo, heLn_hi⟩ := fpLnBounds_sound heLn_ok
    have hlEps_lo : (lEpsLo : ℝ) / (oneFP : ℝ) ≤ Real.log (quadFieldUnit b) :=
      heLn_lo.trans (Real.log_le_log (div_pos (lt_of_lt_of_le oneFP_pos
        (by exact_mod_cast heps_ge_fp)) oneFP_pos) heps_lo)
    have hlEps_hi : Real.log (quadFieldUnit b) ≤ (lEpsHi : ℝ) / (oneFP : ℝ) := by
      have hstep := log_le_of_fp_bounds heps_ge_fp hokEps.1.2 heps_lo heps_hi hokEps.2
      have hcast : (lEpsHi : ℝ) / (oneFP : ℝ) = (eLn.hi : ℝ) / (oneFP : ℝ) + 4 / (oneFP : ℝ) := by
        dsimp only [lEpsHi]; push_cast; ring
      linarith only [hstep, heLn_hi, hcast]
    obtain ⟨_, _, hbLn_lo, hbLn_hi⟩ := fpLnBounds_sound hbLn_ok
    have hb_div_eq : (((b <<< 224 : ℕ) : ℝ) / (oneFP : ℝ)) = (b : ℝ) := by
      rw [Nat.shiftLeft_eq, ← oneFP_eq_pow, Nat.cast_mul, mul_div_cancel_right₀ _ oneFP_pos.ne']
    have hlogb_eq : Real.log (b : ℝ) = 2 * Real.log (Real.sqrt b) := by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      conv_lhs => rw [← Real.sq_sqrt hb_pos.le, Real.log_pow]
      push_cast; rfl
    rw [hb_div_eq, hlogb_eq] at hbLn_lo hbLn_hi
    have hlSb_lo : (lSbLo : ℝ) / (oneFP : ℝ) ≤ Real.log (Real.sqrt b) := by
      have hdiv : lSbLo * 2 ≤ bLn.lo := by
        dsimp only [lSbLo]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ 2
      have hR : (lSbLo : ℝ) * 2 ≤ (bLn.lo : ℝ) := by exact_mod_cast hdiv
      have hR' : 2 * ((lSbLo : ℝ) / (oneFP : ℝ)) ≤ (bLn.lo : ℝ) / (oneFP : ℝ) := by
        rw [← mul_div_assoc, mul_comm]; exact div_le_div_of_nonneg_right hR oneFP_pos.le
      linarith only [hR', hbLn_lo]
    have hlSb_hi : Real.log (Real.sqrt b) ≤ (lSbHi : ℝ) / (oneFP : ℝ) := by
      have hdiv : bLn.hi ≤ lSbHi * 2 := by
        have hlt : bLn.hi + 1 < (lSbHi + 1) * 2 := by
          dsimp only [lSbHi]; rw [Nat.shiftRight_eq_div_pow]
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_succ_self _)
        omega
      have hR : (bLn.hi : ℝ) ≤ (lSbHi : ℝ) * 2 := by exact_mod_cast hdiv
      have hR' : (bLn.hi : ℝ) / (oneFP : ℝ) ≤ 2 * ((lSbHi : ℝ) / (oneFP : ℝ)) := by
        rw [← mul_div_assoc, mul_comm]; exact div_le_div_of_nonneg_right hR oneFP_pos.le
      linarith only [hR', hbLn_hi]
    have hl2sb_hi : Real.log (2 * Real.sqrt b) ≤ (l2sbHi : ℝ) / (oneFP : ℝ) := by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      rw [Real.log_mul two_ne_zero hsb_pos.ne']
      obtain ⟨⟨_, hLn2_hi⟩, _⟩ := cLn2_and_cB2_bounds
      have hcast : (l2sbHi : ℝ) / (oneFP : ℝ) =
          (cLn2Hi : ℝ) / (oneFP : ℝ) + (lSbHi : ℝ) / (oneFP : ℝ) := by
        dsimp only [l2sbHi]; push_cast; ring
      linarith only [hLn2_hi, hlSb_hi, hcast]
    have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
    have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
    have hlsb_nn : 0 ≤ Real.log (Real.sqrt b) :=
      Real.log_nonneg (by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg b)]; norm_num
      exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨hmu_lo, hmu_hi⟩ := fp_div_interval_bounds hlsb_nn hlogε_pos hlEps_pos_b
      hlSb_lo hlSb_hi hlEps_lo hlEps_hi
    rw [← cfMu_def] at hmu_lo hmu_hi
    -- Prove AtMostOneSolution a b for all a > b:
    intro a hba
    apply atMostOneSolution_of_no_square_ratio (by omega : 1 ≤ a)
    intro x₁ y₁ z₁ x₂ y₂ z₂ h₁ h₂ hx_lt
    rcases isSimultaneousSol_iff.mp h₁ with ⟨hx1_pos, hy1_pos, hz1_pos, ha1_eq, hb1_eq⟩
    rcases isSimultaneousSol_iff.mp h₂ with ⟨_, _, _, ha2_eq, hb2_eq⟩
    have hsq_a : ¬ IsSquare (a : ℤ) := not_isSquare_of_pell_one (by omega) hx1_pos hy1_pos ha1_eq
    have hx1_gt : 1 + b < x₁ * x₁ := by
      have hy_sq : (1 : ℤ) ≤ (y₁ : ℤ) ^ 2 := by
        nlinarith only [show (1 : ℤ) ≤ y₁ by exact_mod_cast hy1_pos]
      have ha_mul : (b : ℤ) + 1 ≤ (a : ℤ) * (y₁ : ℤ) ^ 2 := by
        have haZ : (b : ℤ) + 1 ≤ a := by omega
        nlinarith only [haZ, hy_sq]
      have hxZ : (1 : ℤ) + b < (x₁ : ℤ) * x₁ := by
        have hsq : (x₁ : ℤ) ^ 2 = (x₁ : ℤ) * x₁ := sq _
        linarith only [ha1_eq, ha_mul, hsq]
      exact_mod_cast hxZ
    have hz1_nat : z₁ * z₁ = b * x₁ * x₁ + 1 := by
      have hZ : ((z₁ * z₁ : ℕ) : ℤ) = ((b * x₁ * x₁ + 1 : ℕ) : ℤ) := by
        push_cast; linarith only [hb1_eq]
      exact_mod_cast hZ
    have hz2_nat : z₂ * z₂ = b * x₂ * x₂ + 1 := by
      have hZ : ((z₂ * z₂ : ℕ) : ℤ) = ((b * x₂ * x₂ + 1 : ℕ) : ℤ) := by
        push_cast; linarith only [hb2_eq]
      exact_mod_cast hZ
    obtain ⟨m₁, n₁, m₂, n₂, hm₁, hn₁, hm_lt, hn_lt, hm2_lt64,
      hadd_a1, hxm1, hadd_b1, hadd_b2, hcf, h2_low, h2_up, h2_c1⟩ :=
      two_simultaneousSol_quadFieldUnit_bounds hb hb_hi hba
        (by rw [← hM_eq]; exact hM_lt350) (by rw [← hN_eq]; exact hN_lt350) h₁ h₂ hx_lt
    -- Deduce n₁ ≤ cn1 from okQ1 and okCn1:
    rcases hokQ1 with ⟨⟨⟨_, hq1_ge⟩, herr_lt⟩, hcop_pq⟩
    rcases hokCn1 with ⟨⟨hcn1_lt, huk1_ge2⟩, hrhs_cn1⟩
    have hm2_lt_cm : m₂ < cmMax := by rw [cmMax_eq_pow]; exact hm2_lt64
    have hn1_le_cn1 : n₁ ≤ cn1 :=
      smaller_exp_le_cn1_of_cert hb hsq_b hM_eq hN_eq hlEps_pos_b hlEps_lo
        hmu_lo hmu_hi hq1_ge herr_lt hcop_pq hcn1_lt huk1_ge2 hrhs_cn1
        hm_lt hm2_lt_cm hcf
    -- Extract the candidate stream for n₁ from runCandLoop and refute the rational square ratio:
    obtain ⟨strm_n1, hok_n1⟩ := runCandLoop_sound hsq_b hM_eq hN_eq hcandLoop
      n₁ z₁ x₁ hn₁ hn1_le_cn1 hadd_b1 hz1_nat hx1_gt
    exact checkCandidateX_sound hb hba hsq_a hsq_b hM_eq hN_eq hokSB1.1 hokSB1.2
      hlEps_pos_b hlEps_lo hlEps_hi hlSb_lo hlSb_hi hl2sb_hi hx1_gt hok_n1
      hm₁ hm2_lt_cm hn_lt hx_lt ha1_eq hadd_a1 hxm1 hadd_b2 hz2_nat
      h2_low h2_up h2_c1
  · simp only [beq_iff_eq] at hsq_eq
    intro a _ x₁ y₁ z₁ _ _ _ h₁ _
    have hsqZ : IsSquare (b : ℤ) := ⟨(s : ℤ), by exact_mod_cast hsq_eq.symm⟩
    exact absurd h₁ (not_isSimultaneousSol_of_isSquare_right (by omega) hsqZ)

/-- **Main Soundness Theorem for `verifyNode`**:
if `verifyNode node lo hi = true`, then `AtMostOneSolution a b` holds for all `lo ≤ b ≤ hi`
(`2 ≤ b ≤ 10000`) and all `b < a`. -/
theorem verifyNode_sound :
    ∀ {node : CertNode} {lo hi : ℕ},
      verifyNode node lo hi = true →
      ∀ b a : ℕ, lo ≤ b → b ≤ hi → 2 ≤ b → b ≤ 10000 → b < a → AtMostOneSolution a b
  | .leaf b0 w, lo, hi, hv, b, a, hlo, hhi, hb, hb_hi, hba => by
    rw [verifyNode_leaf] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨rfl, hhi_eq⟩, hsingle⟩
    have hb_eq : b = lo := by omega
    subst hb_eq
    exact checkSingleB_sound hb hb_hi hsingle a hba
  | .node l r, lo, hi, hv, b, a, hlo, hhi, hb, hb_hi, hba => by
    rw [verifyNode_node] at hv
    dsimp only [] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hvl⟩, hvr⟩
    set mid := (lo + hi) >>> 1
    rcases le_or_gt b mid with hb_le | hb_gt
    · exact verifyNode_sound hvl b a hlo hb_le hb hb_hi hba
    · exact verifyNode_sound hvr b a (by omega) hhi hb hb_hi hba

end Papers.arxiv_2406_06191
