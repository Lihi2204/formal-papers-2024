module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.Preliminaries
public import Papers.arxiv_2408_14182.SpecialSequence

import Papers.arxiv_2408_14182.DobinskiCert
import Papers.arxiv_2408_14182.LambertWCert

/-!
# Certified Finite-Index Bounds for Bell Numbers and Their Ratios

This module formalizes the finite-index inequalities verified computationally in the Appendix of
`arXiv:2408.14182`, proving all initial-range assertions under standard Lean axioms by combining
the rational transcendental enclosures from `LambertWCert` with the binary-tree Dobiński and
squared asymptotic-form enclosures from `DobinskiCert`:

* Second-order asymptotic bound
  $\left|\frac{B_n}{E_n} - q_n\right| \le 1.6 e^{-2 W_0(n + 1)}$ for $1 \le n \le 741$
  (`abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite`).
* First-order relative error bound
  $\left|\frac{B_n}{E_n} - 1\right| \le \frac{e^{-W_0(n + 1)}}{11}$ for $11 \le n \le 741$
  (`abs_bell_div_bellAsympE_sub_one_le_finite`).
* Sharp upper bound $B_n \le E_n$ for $311 \le n \le 741$ (`bell_le_bellAsympE_finite`).
* Two-sided bounds $\left(1 - \frac{\ln n}{5 n}\right) E_n^* \le B_n \le E_n^*$ for
  $2 \le n \le 310$ (`bell_bounds_bellAsympEStar_finite`).
* Consecutive-Bell ratio bound
  $\left|\frac{B_n}{B_{n - 1}} - e^{W_0(n)}\right| \le \frac{8}{7 W_0(n)}$ for $1 \le n \le 742$
  (`abs_bell_div_pred_sub_exp_lambertW_le_finite`).

## Main declarations

* `abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite`: certified second-order Bell bound for
  $1 \le n \le 741$.
* `abs_bell_div_bellAsympE_sub_one_le_finite`: certified first-order Bell bound for
  $11 \le n \le 741$.
* `bell_le_bellAsympE_finite`: certified upper bound $B_n \le E_n$ for $311 \le n \le 741$.
* `bell_bounds_bellAsympEStar_finite`: certified two-sided $E_n^*$ bounds for $2 \le n \le 310$.
* `abs_bell_div_pred_sub_exp_lambertW_le_finite`: certified consecutive Bell ratio bound for
  $1 \le n \le 742$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - `\label{thm:master}` finite range (line 737) and Appendix lines 1050–1084:
    `abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite`.
  - `\label{prop:main}` finite ranges (lines 751, 753) and Appendix lines 1086–1134:
    `abs_bell_div_bellAsympE_sub_one_le_finite`, `bell_le_bellAsympE_finite`.
  - `\label{prop:main2}` finite range (line 816) and Appendix lines 1136–1161:
    `bell_bounds_bellAsympEStar_finite`.
  - `\label{thm:B/B}` finite range (line 994) and Appendix lines 1222–1251:
    `abs_bell_div_pred_sub_exp_lambertW_le_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Real

/-! ### Single-pass binary-tree scanner and integer certificate predicates -/

private def withTriple {β : Type*} (v : ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ → β) : β :=
  Prod.casesOn v fun a rest ↦
    Prod.casesOn rest fun b c ↦
      forceNat a fun a' ↦
        forceNat b fun b' ↦
          forceNat c fun c' ↦
            k (a', b', c')

private lemma withTriple_eq {β : Type*} (v : ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ → β) :
    withTriple v k = k v := by
  rcases v with ⟨a, b, c⟩
  simp only [withTriple, forceNat_eq]

private def scanTree :
    ℕ → (ℕ → ℕ × ℕ × ℕ) → (ℕ → ℕ × ℕ × ℕ → Bool) →
      (ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool) → ℕ →
        Bool × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  Nat.rec
    (fun f ok1 _ i ↦ withTriple (f i) fun v ↦ (ok1 i v, v, v))
    (fun d ih f ok1 ok2 i ↦
      Prod.casesOn (ih f ok1 ok2 (2 * i)) fun bL pL ↦
        Prod.casesOn pL fun firstL lastL ↦
          Prod.casesOn (ih f ok1 ok2 (2 * i + 1)) fun bR pR ↦
            Prod.casesOn pR fun firstR lastR ↦
              (bL && bR && ok2 (2 ^ d * (2 * i + 1)) lastL firstR, firstL, lastR))

private lemma scanTree_endpoints (d : ℕ) (f : ℕ → ℕ × ℕ × ℕ)
    (ok1 : ℕ → ℕ × ℕ × ℕ → Bool) (ok2 : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool) (i : ℕ) :
    (scanTree d f ok1 ok2 i).2.1 = f (2 ^ d * i) ∧
      (scanTree d f ok1 ok2 i).2.2 = f (2 ^ d * i + 2 ^ d - 1) := by
  induction d generalizing i with
  | zero =>
    simp only [scanTree, withTriple_eq, pow_zero, one_mul, Nat.add_sub_cancel]
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    let resL := scanTree d f ok1 ok2 (2 * i)
    let resR := scanTree d f ok1 ok2 (2 * i + 1)
    change (resL.1 && resR.1 && ok2 (2 ^ d * (2 * i + 1)) resL.2.2 resR.2.1,
      resL.2.1, resR.2.2).2.1 = f (2 ^ (d + 1) * i) ∧
      (resL.1 && resR.1 && ok2 (2 ^ d * (2 * i + 1)) resL.2.2 resR.2.1,
        resL.2.1, resR.2.2).2.2 = f (2 ^ (d + 1) * i + 2 ^ (d + 1) - 1)
    dsimp only [resL, resR]
    rw [(ih (2 * i)).1, (ih (2 * i + 1)).2]
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    refine ⟨?_, ?_⟩
    · congr 1
      rw [pow_succ]
      ring
    · congr 1
      have hmul : 2 ^ d * (2 * i + 1) = 2 ^ d * (2 * i) + 2 ^ d := by ring
      have hmul2 : 2 ^ (d + 1) * i = 2 ^ d * (2 * i) := by rw [pow_succ]; ring
      have hp2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      omega

private lemma scanTree_sound (d : ℕ) (f : ℕ → ℕ × ℕ × ℕ)
    (ok1 : ℕ → ℕ × ℕ × ℕ → Bool) (ok2 : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool) (i : ℕ)
    (h : (scanTree d f ok1 ok2 i).1 = true) :
    (∀ j < 2 ^ d, ok1 (2 ^ d * i + j) (f (2 ^ d * i + j)) = true) ∧
      (∀ j, 1 ≤ j → j < 2 ^ d →
        ok2 (2 ^ d * i + j) (f (2 ^ d * i + j - 1)) (f (2 ^ d * i + j)) = true) := by
  induction d generalizing i with
  | zero =>
    simp only [scanTree, withTriple_eq, pow_zero, one_mul] at h ⊢
    refine ⟨fun j hj ↦ ?_, fun j hj1 hj2 ↦ by omega⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using h
  | succ d ih =>
    let resL := scanTree d f ok1 ok2 (2 * i)
    let resR := scanTree d f ok1 ok2 (2 * i + 1)
    change (resL.1 && resR.1 && ok2 (2 ^ d * (2 * i + 1)) resL.2.2 resR.2.1) = true at h
    dsimp only [resL, resR] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hbL, hbR⟩, hseam⟩ := h
    rw [(scanTree_endpoints d f ok1 ok2 (2 * i)).2,
      (scanTree_endpoints d f ok1 ok2 (2 * i + 1)).1] at hseam
    obtain ⟨ih1L, ih2L⟩ := ih (2 * i) hbL
    obtain ⟨ih1R, ih2R⟩ := ih (2 * i + 1) hbR
    have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
    have hmulL : 2 ^ (d + 1) * i = 2 ^ d * (2 * i) := by rw [pow_succ]; ring
    have hmulR : 2 ^ d * (2 * i + 1) = 2 ^ d * (2 * i) + 2 ^ d := by ring
    refine ⟨fun j hj ↦ ?_, fun j hj1 hj ↦ ?_⟩
    · by_cases hlt : j < 2 ^ d
      · rw [hmulL]
        exact ih1L j hlt
      · have hsub : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
        have hidx : 2 ^ (d + 1) * i + j = 2 ^ d * (2 * i + 1) + (j - 2 ^ d) := by omega
        rw [hidx]
        exact ih1R (j - 2 ^ d) hsub
    · by_cases hlt : j < 2 ^ d
      · rw [hmulL]
        exact ih2L j hj1 hlt
      · by_cases heq : j = 2 ^ d
        · subst heq
          have h1 : 2 ^ (d + 1) * i + 2 ^ d = 2 ^ d * (2 * i + 1) := by omega
          have h2 : 2 ^ (d + 1) * i + 2 ^ d - 1 = 2 ^ d * (2 * i) + 2 ^ d - 1 := by omega
          rw [h2, h1]
          exact hseam
        · have hsub1 : 1 ≤ j - 2 ^ d := by omega
          have hsub2 : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
          have hidx1 : 2 ^ (d + 1) * i + j = 2 ^ d * (2 * i + 1) + (j - 2 ^ d) := by omega
          have hidx2 : 2 ^ (d + 1) * i + j - 1 =
            2 ^ d * (2 * i + 1) + (j - 2 ^ d) - 1 := by omega
          rw [hidx2, hidx1]
          exact ih2R (j - 2 ^ d) hsub1 hsub2

private def seqQRatBounds (sw n rL rH : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  forceNat (sw * sw) fun sw2 ↦
    forceNat (sw2 * sw) fun sw3 ↦
      forceNat (sw2 * sw2) fun sw4 ↦
        forceNat (rL + sw) fun sL ↦
          forceNat (rH + sw) fun sH ↦
            forceNat (24 * (n + 1) * sw * (sL * sL * sL)) fun denHi ↦
              forceNat (24 * (n + 1) * sw * (sH * sH * sH)) fun denLo ↦
                forceNat (denLo + 3 * sw * (rH * rH * rH) +
                  20 * sw2 * (rH * rH) + 18 * sw3 * rH) fun posH ↦
                  forceNat (2 * (rL * rL * rL * rL) + 2 * sw4) fun negL ↦
                    forceNat (denHi + 3 * sw * (rL * rL * rL) +
                      20 * sw2 * (rL * rL) + 18 * sw3 * rL) fun posL ↦
                      forceNat (2 * (rH * rH * rH * rH) + 2 * sw4) fun negH ↦
                        (posL - negH, denLo, posH - negL, denHi,
                          Nat.ble (negH + 1) posL && Nat.ble (negL + 1) posH)

private def checkMasterAt (sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD : ℕ) : Bool :=
  Prod.casesOn (seqQRatBounds sw n rL (rL + 1)) fun qLoN restQ1 ↦
    Prod.casesOn restQ1 fun qLoD restQ2 ↦
      Prod.casesOn restQ2 fun qHiN restQ3 ↦
        Prod.casesOn restQ3 fun qHiD qOk ↦
          forceNat (8 * (rL * rL)) fun outLoN ↦
            forceNat (5 * ((n + 1) * (n + 1)) * (sw * sw)) fun outLoD ↦
              forceNat (qHiN * outLoD - outLoN * qHiD) fun cLoN ↦
                forceNat (qHiD * outLoD) fun cLoD ↦
                  forceNat (qLoN * outLoD + outLoN * qLoD) fun cHiN ↦
                    forceNat (qLoD * outLoD) fun cHiD ↦
                      qOk &&
                        Nat.ble (outLoN * qHiD + 1) (qHiN * outLoD) &&
                        Nat.ble ((cLoN * cLoN) * e2HiN * bDen2)
                          (bLo2 * (cLoD * cLoD) * e2HiD) &&
                        Nat.ble (bHi2 * (cHiD * cHiD) * e2LoD)
                          ((cHiN * cHiN) * e2LoN * bDen2)

private lemma checkMasterAt_def (sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD : ℕ) :
    checkMasterAt sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD =
      Prod.casesOn (seqQRatBounds sw n rL (rL + 1)) fun qLoN restQ1 ↦
        Prod.casesOn restQ1 fun qLoD restQ2 ↦
          Prod.casesOn restQ2 fun qHiN restQ3 ↦
            Prod.casesOn restQ3 fun qHiD qOk ↦
              forceNat (8 * (rL * rL)) fun outLoN ↦
                forceNat (5 * ((n + 1) * (n + 1)) * (sw * sw)) fun outLoD ↦
                  forceNat (qHiN * outLoD - outLoN * qHiD) fun cLoN ↦
                    forceNat (qHiD * outLoD) fun cLoD ↦
                      forceNat (qLoN * outLoD + outLoN * qLoD) fun cHiN ↦
                        forceNat (qLoD * outLoD) fun cHiD ↦
                          qOk &&
                            Nat.ble (outLoN * qHiD + 1) (qHiN * outLoD) &&
                            Nat.ble ((cLoN * cLoN) * e2HiN * bDen2)
                              (bLo2 * (cLoD * cLoD) * e2HiD) &&
                            Nat.ble (bHi2 * (cHiD * cHiD) * e2LoD)
                              ((cHiN * cHiN) * e2LoN * bDen2) := rfl

private def checkRelOneAt (sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD : ℕ) : Bool :=
  cond (Nat.ble 11 n)
    (forceNat (11 * (n + 1) * sw) fun mDen ↦
      Nat.ble (rL + 1) mDen &&
        Nat.ble (((mDen - rL) * (mDen - rL)) * e2HiN * bDen2)
          (bLo2 * (mDen * mDen) * e2HiD) &&
        Nat.ble (bHi2 * (mDen * mDen) * e2LoD)
          (((mDen + rL) * (mDen + rL)) * e2LoN * bDen2))
    true

private lemma checkRelOneAt_def (sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD : ℕ) :
    checkRelOneAt sw n rL bLo2 bHi2 bDen2 e2LoN e2LoD e2HiN e2HiD =
      cond (Nat.ble 11 n)
        (forceNat (11 * (n + 1) * sw) fun mDen ↦
          Nat.ble (rL + 1) mDen &&
            Nat.ble (((mDen - rL) * (mDen - rL)) * e2HiN * bDen2)
              (bLo2 * (mDen * mDen) * e2HiD) &&
            Nat.ble (bHi2 * (mDen * mDen) * e2LoD)
              (((mDen + rL) * (mDen + rL)) * e2LoN * bDen2))
        true := rfl

private def checkUpperEAt (n bHi2 bDen2 e2LoN e2LoD : ℕ) : Bool :=
  cond (Nat.ble 311 n) (Nat.ble (bHi2 * e2LoD) (e2LoN * bDen2)) true

private lemma checkUpperEAt_def (n bHi2 bDen2 e2LoN e2LoD : ℕ) :
    checkUpperEAt n bHi2 bDen2 e2LoN e2LoD =
      cond (Nat.ble 311 n) (Nat.ble (bHi2 * e2LoD) (e2LoN * bDen2)) true := rfl

private def checkEStarAt (lsw lLo esLoN esLoD esHiN esHiD n bLo2 bHi2 bDen2 : ℕ) : Bool :=
  forceNat (5 * n * lsw) fun fDen ↦
    Nat.ble (lLo + 1) fDen &&
      Nat.ble (bHi2 * esLoD) (esLoN * bDen2) &&
      Nat.ble (((fDen - lLo) * (fDen - lLo)) * esHiN * bDen2)
        (bLo2 * (fDen * fDen) * esHiD)

private lemma checkEStarAt_def (lsw lLo esLoN esLoD esHiN esHiD n bLo2 bHi2 bDen2 : ℕ) :
    checkEStarAt lsw lLo esLoN esLoD esHiN esHiD n bLo2 bHi2 bDen2 =
      forceNat (5 * n * lsw) fun fDen ↦
        Nat.ble (lLo + 1) fDen &&
          Nat.ble (bHi2 * esLoD) (esLoN * bDen2) &&
          Nat.ble (((fDen - lLo) * (fDen - lLo)) * esHiN * bDen2)
            (bLo2 * (fDen * fDen) * esHiD) := rfl

private def checkSingleIdxGen
    (sw lsw : ℕ)
    (fAsym fStar : ℕ → ℕ × ℕ × ℕ × ℕ)
    (fWLo fLLo : ℕ → ℕ)
    (n : ℕ) (dob : ℕ × ℕ × ℕ) : Bool :=
  cond (Nat.ble 1 n && Nat.ble n 741)
    (Prod.casesOn dob fun bLo restB ↦
      Prod.casesOn restB fun bHi bDen ↦
        forceNat (bLo * bLo) fun bLo2 ↦
          forceNat (bHi * bHi) fun bHi2 ↦
            forceNat (bDen * bDen) fun bDen2 ↦
              Prod.casesOn (fAsym n) fun e2LoN restE1 ↦
                Prod.casesOn restE1 fun e2LoD restE2 ↦
                  Prod.casesOn restE2 fun e2HiN e2HiD ↦
                    forceNat e2LoN fun e2LoN' ↦
                      forceNat e2LoD fun e2LoD' ↦
                        forceNat e2HiN fun e2HiN' ↦
                          forceNat e2HiD fun e2HiD' ↦
                            forceNat (fWLo (n + 1)) fun rL ↦
                              checkMasterAt sw n rL bLo2 bHi2 bDen2
                                  e2LoN' e2LoD' e2HiN' e2HiD' &&
                                checkRelOneAt sw n rL bLo2 bHi2 bDen2
                                  e2LoN' e2LoD' e2HiN' e2HiD' &&
                                checkUpperEAt n bHi2 bDen2 e2LoN' e2LoD' &&
                                cond (Nat.ble 2 n && Nat.ble n 310)
                                  (Prod.casesOn (fStar n) fun esLoN restS1 ↦
                                    Prod.casesOn restS1 fun esLoD restS2 ↦
                                      Prod.casesOn restS2 fun esHiN esHiD ↦
                                        forceNat esLoN fun esLoN' ↦
                                          forceNat esLoD fun esLoD' ↦
                                            forceNat esHiN fun esHiN' ↦
                                              forceNat esHiD fun esHiD' ↦
                                                forceNat (fLLo n) fun lLo ↦
                                                  checkEStarAt lsw lLo
                                                    esLoN' esLoD' esHiN' esHiD'
                                                    n bLo2 bHi2 bDen2)
                                  true)
    true

private def checkAdjIdxAt (sw rL n pbLo pbHi pbDen bLo bHi bDen : ℕ) : Bool :=
  Nat.ble ((7 * n - 8) * pbHi * sw * bDen) (7 * rL * bLo * pbDen) &&
    Nat.ble (7 * (rL + 1) * bHi * pbDen) ((7 * n + 8) * pbLo * sw * bDen)

private lemma checkAdjIdxAt_def (sw rL n pbLo pbHi pbDen bLo bHi bDen : ℕ) :
    checkAdjIdxAt sw rL n pbLo pbHi pbDen bLo bHi bDen =
      (Nat.ble ((7 * n - 8) * pbHi * sw * bDen) (7 * rL * bLo * pbDen) &&
        Nat.ble (7 * (rL + 1) * bHi * pbDen) ((7 * n + 8) * pbLo * sw * bDen)) := rfl

private def checkAdjIdxGen
    (sw : ℕ) (fWLo : ℕ → ℕ) (n : ℕ) (prevDob curDob : ℕ × ℕ × ℕ) : Bool :=
  cond (Nat.ble 2 n && Nat.ble n 742)
    (Prod.casesOn prevDob fun pbLo restP ↦
      Prod.casesOn restP fun pbHi pbDen ↦
        Prod.casesOn curDob fun bLo restC ↦
          Prod.casesOn restC fun bHi bDen ↦
            forceNat (fWLo n) fun rL ↦
              checkAdjIdxAt sw rL n pbLo pbHi pbDen bLo bHi bDen)
    true

private abbrev checkSingleIdx : ℕ → ℕ × ℕ × ℕ → Bool :=
  checkSingleIdxGen lambertWScale logNatScale asympESqBounds asympEStarSqBounds lambertWLo logNatLo

private abbrev checkAdjIdx : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool :=
  checkAdjIdxGen lambertWScale lambertWLo

private def c0_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 0).1 = true) := ⟨rfl⟩
private def c1_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 1).1 = true) := ⟨rfl⟩
private def c2_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 2).1 = true) := ⟨rfl⟩
private def c3_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 3).1 = true) := ⟨rfl⟩
private def c4_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 4).1 = true) := ⟨rfl⟩
private def c5_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 5).1 = true) := ⟨rfl⟩
private def c6_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 6).1 = true) := ⟨rfl⟩
private def c7_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 7).1 = true) := ⟨rfl⟩
private def c8_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 8).1 = true) := ⟨rfl⟩
private def c9_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 9).1 = true) := ⟨rfl⟩
private def c10_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 10).1 = true) := ⟨rfl⟩
private def c11_cert :
    PLift ((scanTree 6 dobBounds checkSingleIdx checkAdjIdx 11).1 = true) := ⟨rfl⟩

private def mid_seams_cert :
    PLift ((checkAdjIdx 64 (dobBounds 63) (dobBounds 64) &&
      checkAdjIdx 192 (dobBounds 191) (dobBounds 192) &&
      checkAdjIdx 320 (dobBounds 319) (dobBounds 320) &&
      checkAdjIdx 448 (dobBounds 447) (dobBounds 448) &&
      checkAdjIdx 576 (dobBounds 575) (dobBounds 576) &&
      checkAdjIdx 704 (dobBounds 703) (dobBounds 704)) = true) := ⟨rfl⟩

private def seams_cert :
    PLift ((checkAdjIdx 128 (dobBounds 127) (dobBounds 128) &&
      checkAdjIdx 256 (dobBounds 255) (dobBounds 256) &&
      checkAdjIdx 384 (dobBounds 383) (dobBounds 384) &&
      checkAdjIdx 512 (dobBounds 511) (dobBounds 512) &&
      checkAdjIdx 640 (dobBounds 639) (dobBounds 640)) = true) := ⟨rfl⟩

private lemma combine_scanTree (d : ℕ) (f : ℕ → ℕ × ℕ × ℕ)
    (ok1 : ℕ → ℕ × ℕ × ℕ → Bool) (ok2 : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Bool) (i : ℕ)
    (hL : (scanTree d f ok1 ok2 (2 * i)).1 = true)
    (hR : (scanTree d f ok1 ok2 (2 * i + 1)).1 = true)
    (hM : ok2 (2 ^ d * (2 * i + 1))
      (f (2 ^ d * (2 * i) + 2 ^ d - 1))
      (f (2 ^ d * (2 * i + 1))) = true) :
    (scanTree (d + 1) f ok1 ok2 i).1 = true := by
  let resL := scanTree d f ok1 ok2 (2 * i)
  let resR := scanTree d f ok1 ok2 (2 * i + 1)
  change (resL.1 && resR.1 && ok2 (2 ^ d * (2 * i + 1)) resL.2.2 resR.2.1) = true
  dsimp only [resL, resR]
  rw [(scanTree_endpoints d f ok1 ok2 (2 * i)).2,
    (scanTree_endpoints d f ok1 ok2 (2 * i + 1)).1]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hL, hR⟩, hM⟩

private lemma mid_seams_parts :
    checkAdjIdx 64 (dobBounds 63) (dobBounds 64) = true ∧
      checkAdjIdx 192 (dobBounds 191) (dobBounds 192) = true ∧
      checkAdjIdx 320 (dobBounds 319) (dobBounds 320) = true ∧
      checkAdjIdx 448 (dobBounds 447) (dobBounds 448) = true ∧
      checkAdjIdx 576 (dobBounds 575) (dobBounds 576) = true ∧
      checkAdjIdx 704 (dobBounds 703) (dobBounds 704) = true := by
  have h := mid_seams_cert.down
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma scan_c0 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 0).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 0
    c0_cert.down c1_cert.down mid_seams_parts.1
private lemma scan_c1 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 1).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 1
    c2_cert.down c3_cert.down mid_seams_parts.2.1
private lemma scan_c2 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 2).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 2
    c4_cert.down c5_cert.down mid_seams_parts.2.2.1
private lemma scan_c3 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 3).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 3
    c6_cert.down c7_cert.down mid_seams_parts.2.2.2.1
private lemma scan_c4 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 4).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 4
    c8_cert.down c9_cert.down mid_seams_parts.2.2.2.2.1
private lemma scan_c5 : (scanTree 7 dobBounds checkSingleIdx checkAdjIdx 5).1 = true :=
  combine_scanTree 6 dobBounds checkSingleIdx checkAdjIdx 5
    c10_cert.down c11_cert.down mid_seams_parts.2.2.2.2.2
private lemma scan_seams :
    (checkAdjIdx 128 (dobBounds 127) (dobBounds 128) &&
      checkAdjIdx 256 (dobBounds 255) (dobBounds 256) &&
      checkAdjIdx 384 (dobBounds 383) (dobBounds 384) &&
      checkAdjIdx 512 (dobBounds 511) (dobBounds 512) &&
      checkAdjIdx 640 (dobBounds 639) (dobBounds 640)) = true :=
  seams_cert.down

private lemma checkSingleIdx_true {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 741) :
    checkSingleIdxGen lambertWScale logNatScale asympESqBounds asympEStarSqBounds
      lambertWLo logNatLo n (dobBounds n) = true := by
  by_cases h0 : n < 128
  · simpa using (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 0 scan_c0).1 n h0
  · by_cases h1 : n < 256
    · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 1 scan_c1).1
        (n - 128) (by omega)
      rwa [show 2 ^ 7 * 1 + (n - 128) = n by omega] at h
    · by_cases h2 : n < 384
      · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 2 scan_c2).1
          (n - 256) (by omega)
        rwa [show 2 ^ 7 * 2 + (n - 256) = n by omega] at h
      · by_cases h3 : n < 512
        · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 3 scan_c3).1
            (n - 384) (by omega)
          rwa [show 2 ^ 7 * 3 + (n - 384) = n by omega] at h
        · by_cases h4 : n < 640
          · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 4 scan_c4).1
              (n - 512) (by omega)
            rwa [show 2 ^ 7 * 4 + (n - 512) = n by omega] at h
          · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 5 scan_c5).1
              (n - 640) (by omega)
            rwa [show 2 ^ 7 * 5 + (n - 640) = n by omega] at h

private lemma checkSingleParts_true {n bLo bHi bDen e2LoN e2LoD e2HiN e2HiD rL sw : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 741)
    (hdob : dobBounds n = (bLo, bHi, bDen))
    (hasym : asympESqBounds n = (e2LoN, e2LoD, e2HiN, e2HiD))
    (hrL : lambertWLo (n + 1) = rL)
    (hsw : lambertWScale = sw) :
    checkMasterAt sw n rL (bLo * bLo) (bHi * bHi) (bDen * bDen)
        e2LoN e2LoD e2HiN e2HiD = true ∧
      checkRelOneAt sw n rL (bLo * bLo) (bHi * bHi) (bDen * bDen)
        e2LoN e2LoD e2HiN e2HiD = true ∧
      checkUpperEAt n (bHi * bHi) (bDen * bDen) e2LoN e2LoD = true := by
  have hchk := checkSingleIdx_true hn1 hn2
  have hcond : (Nat.ble 1 n && Nat.ble n 741) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hn1, hn2⟩
  generalize hlsw : logNatScale = lsw at hchk
  generalize hfStar : asympEStarSqBounds = fStar at hchk
  generalize hfLLo : logNatLo = fLLo at hchk
  rw [hdob, hsw] at hchk
  generalize hfAsym : asympESqBounds = fAsym at hchk hasym
  generalize hfWLo : lambertWLo = fWLo at hchk hrL
  delta checkSingleIdxGen at hchk
  rw [hcond, Bool.cond_true, hasym, hrL] at hchk
  dsimp only [Prod.casesOn] at hchk
  simp only [forceNat_eq, Bool.and_eq_true] at hchk
  exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩

private lemma checkEStarPart_true
    {n bLo bHi bDen esLoN esLoD esHiN esHiD lLo lsw : ℕ}
    (hn1 : 2 ≤ n) (hn2 : n ≤ 310)
    (hdob : dobBounds n = (bLo, bHi, bDen))
    (hstar : asympEStarSqBounds n = (esLoN, esLoD, esHiN, esHiD))
    (hlLo : logNatLo n = lLo)
    (hlsw : logNatScale = lsw) :
    checkEStarAt lsw lLo esLoN esLoD esHiN esHiD n
      (bLo * bLo) (bHi * bHi) (bDen * bDen) = true := by
  have hchk := checkSingleIdx_true (n := n) (by omega) (by omega)
  have hcond : (Nat.ble 1 n && Nat.ble n 741) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
  have hcond46 : (Nat.ble 2 n && Nat.ble n 310) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hn1, hn2⟩
  rcases hasym : asympESqBounds n with ⟨e2LoN, e2LoD, e2HiN, e2HiD⟩
  generalize hrL : lambertWLo (n + 1) = rL
  generalize hsw : lambertWScale = sw at hchk
  rw [hdob, hlsw] at hchk
  generalize hfAsym : asympESqBounds = fAsym at hchk hasym
  generalize hfStar : asympEStarSqBounds = fStar at hchk hstar
  generalize hfWLo : lambertWLo = fWLo at hchk hrL
  generalize hfLLo : logNatLo = fLLo at hchk hlLo
  delta checkSingleIdxGen at hchk
  rw [hcond, Bool.cond_true, hasym, hrL] at hchk
  dsimp only [Prod.casesOn] at hchk
  simp only [forceNat_eq] at hchk
  rw [hcond46, Bool.cond_true, hstar, hlLo] at hchk
  dsimp only [Prod.casesOn] at hchk
  simp only [Bool.and_eq_true] at hchk
  exact hchk.2

private lemma checkAdjIdxAt_true {n pbLo pbHi pbDen bLo bHi bDen rL sw : ℕ}
    (hn1 : 2 ≤ n) (hn2 : n ≤ 742)
    (hpdob : dobBounds (n - 1) = (pbLo, pbHi, pbDen))
    (hdob : dobBounds n = (bLo, bHi, bDen))
    (hrL : lambertWLo n = rL)
    (hsw : lambertWScale = sw) :
    checkAdjIdxAt sw rL n pbLo pbHi pbDen bLo bHi bDen = true := by
  have hchk : checkAdjIdxGen lambertWScale lambertWLo n (dobBounds (n - 1)) (dobBounds n) =
      true := by
    have hseams := scan_seams
    simp only [Bool.and_eq_true] at hseams
    obtain ⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hseams
    by_cases h0 : n < 128
    · simpa using (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 0 scan_c0).2
        n (by omega) h0
    · by_cases he1 : n = 128
      · subst he1; exact hs1
      · by_cases h1 : n < 256
        · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 1 scan_c1).2
            (n - 128) (by omega) (by omega)
          rwa [show 2 ^ 7 * 1 + (n - 128) = n by omega] at h
        · by_cases he2 : n = 256
          · subst he2; exact hs2
          · by_cases h2 : n < 384
            · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 2 scan_c2).2
                (n - 256) (by omega) (by omega)
              rwa [show 2 ^ 7 * 2 + (n - 256) = n by omega] at h
            · by_cases he3 : n = 384
              · subst he3; exact hs3
              · by_cases h3 : n < 512
                · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 3 scan_c3).2
                    (n - 384) (by omega) (by omega)
                  rwa [show 2 ^ 7 * 3 + (n - 384) = n by omega] at h
                · by_cases he4 : n = 512
                  · subst he4; exact hs4
                  · by_cases h4 : n < 640
                    · have h := (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 4 scan_c4).2
                        (n - 512) (by omega) (by omega)
                      rwa [show 2 ^ 7 * 4 + (n - 512) = n by omega] at h
                    · by_cases he5 : n = 640
                      · subst he5; exact hs5
                      · have h :=
                          (scanTree_sound 7 dobBounds checkSingleIdx checkAdjIdx 5 scan_c5).2
                            (n - 640) (by omega) (by omega)
                        rwa [show 2 ^ 7 * 5 + (n - 640) = n by omega] at h
  have hcond : (Nat.ble 2 n && Nat.ble n 742) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hn1, hn2⟩
  rw [hpdob, hdob, hsw] at hchk
  generalize hfWLo : lambertWLo = fWLo at hchk hrL
  delta checkAdjIdxGen at hchk
  rw [hcond, Bool.cond_true, hrL] at hchk
  dsimp only [Prod.casesOn] at hchk
  simpa only [forceNat_eq] using hchk

/-! ### Algebraic reduction helpers -/

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma exp_neg_lambertW_nat_add_one (n : ℕ) :
    Real.exp (-Real.lambertW ((n : ℝ) + 1)) =
      Real.lambertW ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.exp_neg, exp_lambertW_eq_div hx, inv_div]

private lemma exp_neg_two_mul_lambertW_nat_add_one (n : ℕ) :
    Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) =
      (Real.lambertW ((n : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 := by
  have hlin : -2 * Real.lambertW ((n : ℝ) + 1) = (2 : ℕ) * (-Real.lambertW ((n : ℝ) + 1)) := by
    push_cast; ring
  rw [hlin, Real.exp_nat_mul, exp_neg_lambertW_nat_add_one]

private lemma bellSeqQ_eq_rat_lambertW (n : ℕ) :
    bellSeqQ n =
      (24 * ((n : ℝ) + 1) * (Real.lambertW ((n : ℝ) + 1) + 1) ^ 3 +
          3 * Real.lambertW ((n : ℝ) + 1) ^ 3 +
          20 * Real.lambertW ((n : ℝ) + 1) ^ 2 +
          18 * Real.lambertW ((n : ℝ) + 1) -
          (2 * Real.lambertW ((n : ℝ) + 1) ^ 4 + 2)) /
        (24 * ((n : ℝ) + 1) * (Real.lambertW ((n : ℝ) + 1) + 1) ^ 3) := by
  rw [bellSeqQ_def, bellAuxQ_def]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_pos : 0 < x := by positivity
  have hR_pos : 0 < R := Real.lambertW_pos hx_pos
  have hexp_neg : Real.exp (-R) = R / x := exp_neg_lambertW_nat_add_one n
  have h1R : 1 + 1 / R = (R + 1) / R := by field_simp [hR_pos.ne']
  rw [hexp_neg, h1R, div_pow]
  field_simp [hx_pos.ne', hR_pos.ne', (by positivity : R + 1 ≠ 0)]
  ring

private lemma seqQRatBounds_spec {sw n rL qLoN qLoD qHiN qHiD : ℕ} {qOk : Bool}
    (hSW_nat_pos : 0 < sw)
    (hrL_pos : 0 < rL)
    (hR_lo : (rL : ℝ) / (sw : ℝ) ≤ Real.lambertW ((n : ℝ) + 1))
    (hR_hi' : Real.lambertW ((n : ℝ) + 1) ≤ ((rL + 1 : ℕ) : ℝ) / (sw : ℝ))
    (hsq : seqQRatBounds sw n rL (rL + 1) = (qLoN, qLoD, qHiN, qHiD, qOk))
    (hok : qOk = true) :
    0 < qLoD ∧ 0 < qHiD ∧
      (qLoN : ℝ) / (qLoD : ℝ) ≤ bellSeqQ n ∧
      bellSeqQ n ≤ (qHiN : ℝ) / (qHiD : ℝ) := by
  set rH := rL + 1
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  delta seqQRatBounds at hsq
  rw [forceNat_eq] at hsq; set sw2 := sw * sw
  rw [forceNat_eq] at hsq; set sw3 := sw2 * sw
  rw [forceNat_eq] at hsq; set sw4 := sw2 * sw2
  rw [forceNat_eq] at hsq; set sL := rL + sw
  rw [forceNat_eq] at hsq; set sH := rH + sw
  rw [forceNat_eq] at hsq; set denHi := 24 * (n + 1) * sw * (sL * sL * sL)
  rw [forceNat_eq] at hsq; set denLo := 24 * (n + 1) * sw * (sH * sH * sH)
  rw [forceNat_eq] at hsq
  set posH := denLo + 3 * sw * (rH * rH * rH) + 20 * sw2 * (rH * rH) + 18 * sw3 * rH
  rw [forceNat_eq] at hsq; set negL := 2 * (rL * rL * rL * rL) + 2 * sw4
  rw [forceNat_eq] at hsq
  set posL := denHi + 3 * sw * (rL * rL * rL) + 20 * sw2 * (rL * rL) + 18 * sw3 * rL
  rw [forceNat_eq] at hsq; set negH := 2 * (rH * rH * rH * rH) + 2 * sw4
  simp only [Prod.mk.injEq] at hsq
  rcases hsq with ⟨rfl, rfl, rfl, rfl, hqOk_eq⟩
  rw [← hqOk_eq] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hnegH_lt, hnegL_lt⟩ := hok
  have hSW_pos : (0 : ℝ) < (sw : ℝ) := Nat.cast_pos.mpr hSW_nat_pos
  have hx_pos : 0 < x := by positivity
  have hR_pos : 0 < R := Real.lambertW_pos hx_pos
  have hsL_pos : 0 < sL := by simp only [sL]; omega
  have hsH_pos : 0 < sH := by simp only [sH]; omega
  have hdenLo_pos : 0 < denLo := by simp only [denLo]; positivity
  have hdenHi_pos : 0 < denHi := by simp only [denHi]; positivity
  set R_lo : ℝ := (rL : ℝ) / (sw : ℝ)
  set R_hi : ℝ := (rH : ℝ) / (sw : ℝ)
  have hR_lo_pos : 0 < R_lo := by positivity
  have hpos_mono_lo :
      24 * x * (R_lo + 1) ^ 3 + 3 * R_lo ^ 3 + 20 * R_lo ^ 2 + 18 * R_lo -
          (2 * R_hi ^ 4 + 2) ≤
        24 * x * (R + 1) ^ 3 + 3 * R ^ 3 + 20 * R ^ 2 + 18 * R - (2 * R ^ 4 + 2) := by
    have h1 : (R_lo + 1) ^ 3 ≤ (R + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h1x : 24 * x * (R_lo + 1) ^ 3 ≤ 24 * x * (R + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h2 : R_lo ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hR_lo_pos.le hR_lo 3
    have h3 : R_lo ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hR_lo_pos.le hR_lo 2
    have h4 : R ^ 4 ≤ R_hi ^ 4 := pow_le_pow_left₀ hR_pos.le hR_hi' 4
    linarith
  have hpos_mono_hi :
      24 * x * (R + 1) ^ 3 + 3 * R ^ 3 + 20 * R ^ 2 + 18 * R - (2 * R ^ 4 + 2) ≤
        24 * x * (R_hi + 1) ^ 3 + 3 * R_hi ^ 3 + 20 * R_hi ^ 2 + 18 * R_hi -
          (2 * R_lo ^ 4 + 2) := by
    have h1 : (R + 1) ^ 3 ≤ (R_hi + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h1x : 24 * x * (R + 1) ^ 3 ≤ 24 * x * (R_hi + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h2 : R ^ 3 ≤ R_hi ^ 3 := pow_le_pow_left₀ hR_pos.le hR_hi' 3
    have h3 : R ^ 2 ≤ R_hi ^ 2 := pow_le_pow_left₀ hR_pos.le hR_hi' 2
    have h4 : R_lo ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hR_lo_pos.le hR_lo 4
    linarith
  have hden_lo : 24 * x * (R_lo + 1) ^ 3 ≤ 24 * x * (R + 1) ^ 3 := by gcongr
  have hden_hi : 24 * x * (R + 1) ^ 3 ≤ 24 * x * (R_hi + 1) ^ 3 := by gcongr
  rw [bellSeqQ_eq_rat_lambertW]
  change _ ∧ _ ∧ _ ≤ (24 * x * (R + 1) ^ 3 + 3 * R ^ 3 + 20 * R ^ 2 + 18 * R - (2 * R ^ 4 + 2)) /
      (24 * x * (R + 1) ^ 3) ∧
    (24 * x * (R + 1) ^ 3 + 3 * R ^ 3 + 20 * R ^ 2 + 18 * R - (2 * R ^ 4 + 2)) /
      (24 * x * (R + 1) ^ 3) ≤ _
  refine ⟨hdenLo_pos, hdenHi_pos, ?_, ?_⟩
  · have hrew : ((posL - negH : ℕ) : ℝ) / (denLo : ℝ) =
        (24 * x * (R_lo + 1) ^ 3 + 3 * R_lo ^ 3 + 20 * R_lo ^ 2 + 18 * R_lo -
          (2 * R_hi ^ 4 + 2)) / (24 * x * (R_hi + 1) ^ 3) := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hnegH_lt)]
      simp only [posL, negH, denLo, denHi, sL, sH, sw4, sw3, sw2, x, R_lo, R_hi]
      push_cast
      field_simp [hSW_pos.ne', hx_pos.ne', (by positivity : (rH : ℝ) + (sw : ℝ) ≠ 0)]
    have hnum_nonneg : 0 ≤ 24 * x * (R + 1) ^ 3 + 3 * R ^ 3 + 20 * R ^ 2 + 18 * R -
        (2 * R ^ 4 + 2) := by
      have hq_nn : 0 ≤ ((posL - negH : ℕ) : ℝ) / (denLo : ℝ) := by positivity
      rw [hrew] at hq_nn
      have hmul := mul_nonneg hq_nn (show 0 ≤ 24 * x * (R_hi + 1) ^ 3 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    rw [hrew]
    exact div_le_div₀ hnum_nonneg hpos_mono_lo (by positivity) hden_hi
  · have hrew : ((posH - negL : ℕ) : ℝ) / (denHi : ℝ) =
        (24 * x * (R_hi + 1) ^ 3 + 3 * R_hi ^ 3 + 20 * R_hi ^ 2 + 18 * R_hi -
          (2 * R_lo ^ 4 + 2)) / (24 * x * (R_lo + 1) ^ 3) := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hnegL_lt)]
      simp only [posH, negL, denLo, denHi, sL, sH, sw4, sw3, sw2, x, R_lo, R_hi]
      push_cast
      field_simp [hSW_pos.ne', hx_pos.ne', (by positivity : (rL : ℝ) + (sw : ℝ) ≠ 0)]
    have hnum_hi_nonneg : 0 ≤ 24 * x * (R_hi + 1) ^ 3 + 3 * R_hi ^ 3 + 20 * R_hi ^ 2 +
        18 * R_hi - (2 * R_lo ^ 4 + 2) := by
      have hq_nn : 0 ≤ ((posH - negL : ℕ) : ℝ) / (denHi : ℝ) := by positivity
      rw [hrew] at hq_nn
      have hmul := mul_nonneg hq_nn (show 0 ≤ 24 * x * (R_lo + 1) ^ 3 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at hmul
    rw [hrew]
    exact div_le_div₀ hnum_hi_nonneg hpos_mono_hi (by positivity) hden_lo

/-! ### Exported finite-index Bell number bounds -/

/-- Certified second-order asymptotic bound $\left|\frac{B_n}{E_n} - q_n\right| \le 1.6 e^{-2 R}$
with $R = W_0(n + 1)$ for all $1 \le n \le 741$. -/
theorem abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 741) :
    |(Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n| ≤
      1.6 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) := by
  obtain ⟨hbDen_pos, hbLo_pos, hb_lo, hb_hi⟩ := dobBounds_spec hn1 (by omega)
  obtain ⟨heLoD_pos, heHiD_pos, heLoN_pos, he_lo, he_hi⟩ := asympESqBounds_spec hn1 hn2
  obtain ⟨hrL_pos, hR_lo, hR_hi⟩ := lambertW_nat_bounds (m := n + 1) (by omega) (by omega)
  have hR_hi' : Real.lambertW (((n + 1 : ℕ) : ℝ)) ≤
      ((lambertWLo (n + 1) + 1 : ℕ) : ℝ) / (lambertWScale : ℝ) := by
    simpa [lambertWHi_apply] using hR_hi
  rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
  rcases hasym : asympESqBounds n with ⟨e2LoN, e2LoD, e2HiN, e2HiD⟩
  generalize hrL_eq : lambertWLo (n + 1) = rL at hrL_pos hR_lo hR_hi'
  generalize hsw_eq : lambertWScale = sw at hR_lo hR_hi'
  have hchk := (checkSingleParts_true hn1 hn2 hdob hasym hrL_eq hsw_eq).1
  rcases hsq : seqQRatBounds sw n rL (rL + 1) with ⟨qLoN, qLoD, qHiN, qHiD, qOk⟩
  rw [checkMasterAt_def, hsq] at hchk
  dsimp only [Prod.casesOn] at hchk
  rw [forceNat_eq] at hchk; set outLoN := 8 * (rL * rL)
  rw [forceNat_eq] at hchk; set outLoD := 5 * ((n + 1) * (n + 1)) * (sw * sw)
  rw [forceNat_eq] at hchk; set cLoN := qHiN * outLoD - outLoN * qHiD
  rw [forceNat_eq] at hchk; set cLoD := qHiD * outLoD
  rw [forceNat_eq] at hchk; set cHiN := qLoN * outLoD + outLoN * qLoD
  rw [forceNat_eq] at hchk; set cHiD := qLoD * outLoD
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  have hqOk := hchk.1.1.1
  have hout_lt := hchk.1.1.2
  have hle_lo := hchk.1.2
  have hle_hi := hchk.2
  clear hchk
  rw [hdob] at hbDen_pos hbLo_pos hb_lo hb_hi
  rw [hasym] at heLoD_pos heHiD_pos heLoN_pos he_lo he_hi
  dsimp only at hbDen_pos hbLo_pos hb_lo hb_hi heLoD_pos heHiD_pos heLoN_pos he_lo he_hi
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_eq : ((n + 1 : ℕ) : ℝ) = x := by simp [x]
  rw [hx_eq] at hR_lo hR_hi'
  have hSW_nat_pos : 0 < sw := by rw [← hsw_eq, lambertWScale_def]; norm_num
  have hSW_pos : (0 : ℝ) < (sw : ℝ) := Nat.cast_pos.mpr hSW_nat_pos
  obtain ⟨hqLoD_pos, hqHiD_pos, hq_lo, hq_hi⟩ :=
    seqQRatBounds_spec hSW_nat_pos hrL_pos hR_lo hR_hi' hsq hqOk
  have hx_pos : 0 < x := by positivity
  set tE : ℝ := Real.exp 1 * bellAsympE n
  set tB : ℝ := Real.exp 1 * (Nat.bell n : ℝ)
  have htE_pos : 0 < tE := mul_pos (Real.exp_pos 1) (bellAsympE_pos n)
  have hdiv_eq : (Nat.bell n : ℝ) / bellAsympE n = tB / tE :=
    (mul_div_mul_left _ _ (Real.exp_ne_zero 1)).symm
  rw [hdiv_eq, exp_neg_two_mul_lambertW_nat_add_one, abs_sub_le_iff]
  have houtLoD_pos : 0 < outLoD := by simp only [outLoD]; positivity
  have hout_le : (outLoN : ℝ) / (outLoD : ℝ) ≤ 1.6 * (R / x) ^ 2 := by
    have h1 : ((rL : ℝ) / ((sw : ℝ) * x)) ^ 2 ≤ (R / x) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hR_lo hx_pos.le
    have hrew : (outLoN : ℝ) / (outLoD : ℝ) =
        1.6 * ((rL : ℝ) / ((sw : ℝ) * x)) ^ 2 := by
      simp only [outLoN, outLoD, x]
      push_cast
      field_simp [hSW_pos.ne', hx_pos.ne']
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  constructor
  · have hcHiD_pos : 0 < cHiD := by simp only [cHiD]; positivity
    have hcHi_le : (cHiN : ℝ) / (cHiD : ℝ) ≤ bellSeqQ n + 1.6 * (R / x) ^ 2 := by
      have hadd : (cHiN : ℝ) / (cHiD : ℝ) =
          (qLoN : ℝ) / (qLoD : ℝ) + (outLoN : ℝ) / (outLoD : ℝ) := by
        simp only [cHiN, cHiD]
        push_cast
        field_simp [(Nat.cast_pos.mpr hqLoD_pos).ne', (Nat.cast_pos.mpr houtLoD_pos).ne']
      linarith
    suffices h1 : tB ≤ ((cHiN : ℝ) / (cHiD : ℝ)) * tE by
      have h2 : tB / tE ≤ (cHiN : ℝ) / (cHiD : ℝ) := (div_le_iff₀ htE_pos).mpr h1
      linarith
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    calc
      tB ^ 2 ≤ ((bHi : ℝ) / (bDen : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hb_hi 2
      _ ≤ ((cHiN : ℝ) / (cHiD : ℝ)) ^ 2 * ((e2LoN : ℝ) / (e2LoD : ℝ)) := by
        rw [div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (((bHi * bHi) * (cHiD * cHiD) * e2LoD : ℕ) : ℝ) ≤
            (((cHiN * cHiN) * e2LoN * (bDen * bDen) : ℕ) : ℝ) := Nat.cast_le.mpr hle_hi
        push_cast at hcast
        linarith
      _ ≤ ((cHiN : ℝ) / (cHiD : ℝ)) ^ 2 * tE ^ 2 :=
        mul_le_mul_of_nonneg_left he_lo (by positivity)
      _ = (((cHiN : ℝ) / (cHiD : ℝ)) * tE) ^ 2 := (mul_pow _ _ 2).symm
  · have hcLoD_pos : 0 < cLoD := by simp only [cLoD]; positivity
    have hcLo_ge : bellSeqQ n - 1.6 * (R / x) ^ 2 ≤ (cLoN : ℝ) / (cLoD : ℝ) := by
      have hsub_le : outLoN * qHiD ≤ qHiN * outLoD := Nat.le_of_succ_le hout_lt
      have hsub : (cLoN : ℝ) / (cLoD : ℝ) =
          (qHiN : ℝ) / (qHiD : ℝ) - (outLoN : ℝ) / (outLoD : ℝ) := by
        simp only [cLoN, cLoD]
        rw [Nat.cast_sub hsub_le]
        push_cast
        field_simp [(Nat.cast_pos.mpr hqHiD_pos).ne', (Nat.cast_pos.mpr houtLoD_pos).ne']
      linarith
    suffices h1 : ((cLoN : ℝ) / (cLoD : ℝ)) * tE ≤ tB by
      have h2 : (cLoN : ℝ) / (cLoD : ℝ) ≤ tB / tE := (le_div_iff₀ htE_pos).mpr h1
      linarith
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    calc
      (((cLoN : ℝ) / (cLoD : ℝ)) * tE) ^ 2 = ((cLoN : ℝ) / (cLoD : ℝ)) ^ 2 * tE ^ 2 :=
        mul_pow _ _ 2
      _ ≤ ((cLoN : ℝ) / (cLoD : ℝ)) ^ 2 * ((e2HiN : ℝ) / (e2HiD : ℝ)) :=
        mul_le_mul_of_nonneg_left he_hi (by positivity)
      _ ≤ ((bLo : ℝ) / (bDen : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (((cLoN * cLoN) * e2HiN * (bDen * bDen) : ℕ) : ℝ) ≤
            (((bLo * bLo) * (cLoD * cLoD) * e2HiD : ℕ) : ℝ) := Nat.cast_le.mpr hle_lo
        push_cast at hcast
        linarith
      _ ≤ tB ^ 2 := pow_le_pow_left₀ (by positivity) hb_lo 2

/-- Certified first-order relative error bound
$\left|\frac{B_n}{E_n} - 1\right| \le \frac{e^{-W_0(n + 1)}}{11}$ for all $11 \le n \le 741$. -/
theorem abs_bell_div_bellAsympE_sub_one_le_finite {n : ℕ} (hn1 : 11 ≤ n) (hn2 : n ≤ 741) :
    |(Nat.bell n : ℝ) / bellAsympE n - 1| ≤
      Real.exp (-Real.lambertW ((n : ℝ) + 1)) / 11 := by
  have hcond11 : Nat.ble 11 n = true := Nat.ble_eq.mpr hn1
  obtain ⟨hbDen_pos, _, hb_lo, hb_hi⟩ := dobBounds_spec (n := n) (by omega) (by omega)
  obtain ⟨heLoD_pos, heHiD_pos, _, he_lo, he_hi⟩ := asympESqBounds_spec (by omega) hn2
  obtain ⟨hrL_pos, hR_lo, _⟩ := lambertW_nat_bounds (m := n + 1) (by omega) (by omega)
  rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
  rcases hasym : asympESqBounds n with ⟨e2LoN, e2LoD, e2HiN, e2HiD⟩
  generalize hrL_eq : lambertWLo (n + 1) = rL at hrL_pos hR_lo
  generalize hsw_eq : lambertWScale = sw at hR_lo
  have hchk := (checkSingleParts_true (by omega) hn2 hdob hasym hrL_eq hsw_eq).2.1
  rw [checkRelOneAt_def, hcond11, Bool.cond_true, forceNat_eq] at hchk
  set mDen := 11 * (n + 1) * sw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  have hrL_lt := hchk.1.1
  have hle_lo := hchk.1.2
  have hle_hi := hchk.2
  clear hchk
  rw [hdob] at hbDen_pos hb_lo hb_hi
  rw [hasym] at heLoD_pos heHiD_pos he_lo he_hi
  dsimp only at hbDen_pos hb_lo hb_hi heLoD_pos heHiD_pos he_lo he_hi
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_eq : ((n + 1 : ℕ) : ℝ) = x := by simp [x]
  rw [hx_eq] at hR_lo
  have hSW_nat_pos : 0 < sw := by rw [← hsw_eq, lambertWScale_def]; norm_num
  have hSW_pos : (0 : ℝ) < (sw : ℝ) := Nat.cast_pos.mpr hSW_nat_pos
  have hx_pos : 0 < x := by positivity
  set tE : ℝ := Real.exp 1 * bellAsympE n
  set tB : ℝ := Real.exp 1 * (Nat.bell n : ℝ)
  have htE_pos : 0 < tE := mul_pos (Real.exp_pos 1) (bellAsympE_pos n)
  have hdiv_eq : (Nat.bell n : ℝ) / bellAsympE n = tB / tE :=
    (mul_div_mul_left _ _ (Real.exp_ne_zero 1)).symm
  rw [hdiv_eq, exp_neg_lambertW_nat_add_one, abs_sub_le_iff]
  have hmDen_pos : 0 < mDen := by simp only [mDen]; positivity
  have herr_ge : (rL : ℝ) / (mDen : ℝ) ≤ (R / x) / 11 := by
    have hrew : (rL : ℝ) / (mDen : ℝ) = (((rL : ℝ) / (sw : ℝ)) / x) / 11 := by
      simp only [mDen, x]
      push_cast
      field_simp [hSW_pos.ne', hx_pos.ne']
    rw [hrew]
    gcongr
  constructor
  · have hadd : ((mDen + rL : ℕ) : ℝ) / (mDen : ℝ) ≤ 1 + (R / x) / 11 := by
      have h1 : ((mDen + rL : ℕ) : ℝ) / (mDen : ℝ) = 1 + (rL : ℝ) / (mDen : ℝ) := by
        push_cast
        field_simp [(Nat.cast_pos.mpr hmDen_pos).ne']
      linarith
    suffices h1 : tB ≤ (((mDen + rL : ℕ) : ℝ) / (mDen : ℝ)) * tE by
      have h2 : tB / tE ≤ ((mDen + rL : ℕ) : ℝ) / (mDen : ℝ) := (div_le_iff₀ htE_pos).mpr h1
      linarith
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    calc
      tB ^ 2 ≤ ((bHi : ℝ) / (bDen : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hb_hi 2
      _ ≤ (((mDen + rL : ℕ) : ℝ) / (mDen : ℝ)) ^ 2 * ((e2LoN : ℝ) / (e2LoD : ℝ)) := by
        rw [div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (((bHi * bHi) * (mDen * mDen) * e2LoD : ℕ) : ℝ) ≤
            ((((mDen + rL) * (mDen + rL)) * e2LoN * (bDen * bDen) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle_hi
        push_cast at hcast ⊢
        linarith
      _ ≤ (((mDen + rL : ℕ) : ℝ) / (mDen : ℝ)) ^ 2 * tE ^ 2 :=
        mul_le_mul_of_nonneg_left he_lo (by positivity)
      _ = ((((mDen + rL : ℕ) : ℝ) / (mDen : ℝ)) * tE) ^ 2 := (mul_pow _ _ 2).symm
  · have hsub_le : rL ≤ mDen := Nat.le_of_succ_le hrL_lt
    have hsub : ((mDen - rL : ℕ) : ℝ) / (mDen : ℝ) = 1 - (rL : ℝ) / (mDen : ℝ) := by
      rw [Nat.cast_sub hsub_le]
      field_simp [(Nat.cast_pos.mpr hmDen_pos).ne']
    suffices h1 : (((mDen - rL : ℕ) : ℝ) / (mDen : ℝ)) * tE ≤ tB by
      have h2 : ((mDen - rL : ℕ) : ℝ) / (mDen : ℝ) ≤ tB / tE := (le_div_iff₀ htE_pos).mpr h1
      linarith
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    calc
      ((((mDen - rL : ℕ) : ℝ) / (mDen : ℝ)) * tE) ^ 2 =
          (((mDen - rL : ℕ) : ℝ) / (mDen : ℝ)) ^ 2 * tE ^ 2 := mul_pow _ _ 2
      _ ≤ (((mDen - rL : ℕ) : ℝ) / (mDen : ℝ)) ^ 2 * ((e2HiN : ℝ) / (e2HiD : ℝ)) :=
        mul_le_mul_of_nonneg_left he_hi (by positivity)
      _ ≤ ((bLo : ℝ) / (bDen : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((((mDen - rL) * (mDen - rL)) * e2HiN * (bDen * bDen) : ℕ) : ℝ) ≤
            (((bLo * bLo) * (mDen * mDen) * e2HiD : ℕ) : ℝ) := Nat.cast_le.mpr hle_lo
        push_cast at hcast ⊢
        linarith
      _ ≤ tB ^ 2 := pow_le_pow_left₀ (by positivity) hb_lo 2

/-- Certified upper bound $B_n \le E_n$ for all $311 \le n \le 741$. -/
theorem bell_le_bellAsympE_finite {n : ℕ} (hn1 : 311 ≤ n) (hn2 : n ≤ 741) :
    (Nat.bell n : ℝ) ≤ bellAsympE n := by
  have hcond311 : Nat.ble 311 n = true := Nat.ble_eq.mpr hn1
  obtain ⟨hbDen_pos, _, _, hb_hi⟩ := dobBounds_spec (n := n) (by omega) (by omega)
  obtain ⟨heLoD_pos, _, _, he_lo, _⟩ := asympESqBounds_spec (by omega) hn2
  rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
  rcases hasym : asympESqBounds n with ⟨e2LoN, e2LoD, e2HiN, e2HiD⟩
  have hchk := (checkSingleParts_true (by omega) hn2 hdob hasym rfl rfl).2.2
  rw [checkUpperEAt_def, hcond311, Bool.cond_true, Nat.ble_eq] at hchk
  rw [hdob] at hbDen_pos hb_hi
  rw [hasym] at heLoD_pos he_lo
  dsimp only at hbDen_pos hb_hi heLoD_pos he_lo
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  suffices hmul : Real.exp 1 * (Nat.bell n : ℝ) ≤ Real.exp 1 * bellAsympE n from
    le_of_mul_le_mul_left hmul hexp_pos
  refine le_of_sq_le_sq_of_nonneg (mul_pos hexp_pos (bellAsympE_pos n)).le ?_
  calc
    (Real.exp 1 * (Nat.bell n : ℝ)) ^ 2 ≤ ((bHi : ℝ) / (bDen : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb_hi 2
    _ ≤ (e2LoN : ℝ) / (e2LoD : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : (((bHi * bHi) * e2LoD : ℕ) : ℝ) ≤ ((e2LoN * (bDen * bDen) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hchk
      push_cast at hcast
      linarith
    _ ≤ (Real.exp 1 * bellAsympE n) ^ 2 := he_lo

/-- Certified two-sided Stirling-reduced bounds
$\left(1 - \frac{1}{5} \frac{\ln n}{n}\right) E_n^* \le B_n \le E_n^*$ for all $2 \le n \le 310$. -/
theorem bell_bounds_bellAsympEStar_finite {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 310) :
    (1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympEStar n ≤ (Nat.bell n : ℝ) ∧
      (Nat.bell n : ℝ) ≤ bellAsympEStar n := by
  obtain ⟨hbDen_pos, _, hb_lo, hb_hi⟩ := dobBounds_spec (n := n) (by omega) (by omega)
  obtain ⟨hesLoD_pos, hesHiD_pos, _, hes_lo, hes_hi⟩ := asympEStarSqBounds_spec hn1 hn2
  obtain ⟨_, hlog_lo⟩ := log_nat_ge_cert hn1 hn2
  rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
  rcases hstar : asympEStarSqBounds n with ⟨esLoN, esLoD, esHiN, esHiD⟩
  generalize hlLo_eq : logNatLo n = lLo at hlog_lo
  generalize hlsw_eq : logNatScale = lsw at hlog_lo
  have hchk := checkEStarPart_true hn1 hn2 hdob hstar hlLo_eq hlsw_eq
  rw [checkEStarAt_def, forceNat_eq] at hchk; set fDen := 5 * n * lsw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  have hl_lt := hchk.1.1
  have hle_hi := hchk.1.2
  have hle_lo := hchk.2
  clear hchk
  rw [hdob] at hbDen_pos hb_lo hb_hi
  rw [hstar] at hesLoD_pos hesHiD_pos hes_lo hes_hi
  dsimp only at hbDen_pos hb_lo hb_hi hesLoD_pos hesHiD_pos hes_lo hes_hi
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set tES : ℝ := Real.exp 1 * bellAsympEStar n
  set tB : ℝ := Real.exp 1 * (Nat.bell n : ℝ)
  have htES_pos : 0 < tES := mul_pos hexp_pos (bellAsympEStar_pos n)
  have hSL_nat_pos : 0 < lsw := by rw [← hlsw_eq, logNatScale_def]; norm_num
  have hSL_pos : (0 : ℝ) < (lsw : ℝ) := Nat.cast_pos.mpr hSL_nat_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have hfDen_pos : 0 < fDen := by simp only [fDen]; positivity
    have hsub_le : lLo ≤ fDen := Nat.le_of_succ_le hl_lt
    have hfac_le : 1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ)) ≤
        ((fDen - lLo : ℕ) : ℝ) / (fDen : ℝ) := by
      have hrew : ((fDen - lLo : ℕ) : ℝ) / (fDen : ℝ) =
          1 - 1 / 5 * (((lLo : ℝ) / (lsw : ℝ)) / (n : ℝ)) := by
        rw [Nat.cast_sub hsub_le]
        simp only [fDen]
        push_cast
        field_simp [hn_pos.ne', hSL_pos.ne']
      rw [hrew]
      have hdiv : ((lLo : ℝ) / (lsw : ℝ)) / (n : ℝ) ≤
          Real.log (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog_lo hn_pos.le
      linarith
    suffices hmul : (1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) * tES ≤ tB by
      have h1 : Real.exp 1 * ((1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympEStar n) ≤
          Real.exp 1 * (Nat.bell n : ℝ) := by linarith
      exact le_of_mul_le_mul_left h1 hexp_pos
    refine (mul_le_mul_of_nonneg_right hfac_le htES_pos.le).trans ?_
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    calc
      ((((fDen - lLo : ℕ) : ℝ) / (fDen : ℝ)) * tES) ^ 2 =
          (((fDen - lLo : ℕ) : ℝ) / (fDen : ℝ)) ^ 2 * tES ^ 2 := mul_pow _ _ 2
      _ ≤ (((fDen - lLo : ℕ) : ℝ) / (fDen : ℝ)) ^ 2 * ((esHiN : ℝ) / (esHiD : ℝ)) :=
        mul_le_mul_of_nonneg_left hes_hi (by positivity)
      _ ≤ ((bLo : ℝ) / (bDen : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((((fDen - lLo) * (fDen - lLo)) * esHiN * (bDen * bDen) : ℕ) : ℝ) ≤
            (((bLo * bLo) * (fDen * fDen) * esHiD : ℕ) : ℝ) := Nat.cast_le.mpr hle_lo
        push_cast at hcast ⊢
        linarith
      _ ≤ tB ^ 2 := pow_le_pow_left₀ (by positivity) hb_lo 2
  · suffices hmul : tB ≤ tES from le_of_mul_le_mul_left hmul hexp_pos
    refine le_of_sq_le_sq_of_nonneg htES_pos.le ?_
    calc
      tB ^ 2 ≤ ((bHi : ℝ) / (bDen : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hb_hi 2
      _ ≤ (esLoN : ℝ) / (esLoD : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (((bHi * bHi) * esLoD : ℕ) : ℝ) ≤ ((esLoN * (bDen * bDen) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle_hi
        push_cast at hcast
        linarith
      _ ≤ tES ^ 2 := hes_lo

/-- Certified consecutive Bell ratio bound
$\left|\frac{B_n}{B_{n - 1}} - e^{W_0(n)}\right| \le \frac{8}{7} \frac{1}{W_0(n)}$ for all
$1 \le n \le 742$. -/
theorem abs_bell_div_pred_sub_exp_lambertW_le_finite {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 742) :
    |(Nat.bell n : ℝ) / (Nat.bell (n - 1) : ℝ) - Real.exp (Real.lambertW (n : ℝ))| ≤
      8 / 7 * (1 / Real.lambertW (n : ℝ)) := by
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    simp only [Nat.sub_self, Nat.bell_zero, Nat.cast_one, div_one]
    have hbell1 : Nat.bell 1 = 1 := by simp [bell_succ_eq_sum_range]
    rw [hbell1, Nat.cast_one, exp_lambertW_eq_div zero_lt_one]
    obtain ⟨hw_gt, hw_lt⟩ := omegaConst_bounds
    rw [omegaConst_def] at hw_gt hw_lt
    have hw_pos : 0 < Real.lambertW 1 := by linarith
    rw [abs_sub_le_iff]
    constructor
    · have hrew1 : (8 : ℝ) / 7 * (1 / Real.lambertW 1) + 1 / Real.lambertW 1 =
          (15 / 7) / Real.lambertW 1 := by ring
      rw [sub_le_iff_le_add, hrew1, le_div_iff₀ hw_pos]
      linarith
    · rw [sub_le_iff_le_add]
      have hrew : (8 : ℝ) / 7 * (1 / Real.lambertW 1) + 1 =
          (8 / 7 + Real.lambertW 1) / Real.lambertW 1 := by
        field_simp [hw_pos.ne']
      rw [hrew, div_le_div_iff_of_pos_right hw_pos]
      linarith
  · have hn2_ge : 2 ≤ n := by omega
    obtain ⟨hpbDen_pos, hpbLo_pos, hpb_lo, hpb_hi⟩ := dobBounds_spec (n := n - 1) (by omega)
      (by omega)
    obtain ⟨hbDen_pos, hbLo_pos, hb_lo, hb_hi⟩ := dobBounds_spec hn1 hn2
    obtain ⟨hrL_pos, hw_lo, hw_hi⟩ := lambertW_nat_bounds (m := n) (by omega) (by omega)
    have hw_hi' : Real.lambertW (n : ℝ) ≤
        ((lambertWLo n + 1 : ℕ) : ℝ) / (lambertWScale : ℝ) := by
      simpa [lambertWHi_apply] using hw_hi
    rcases hpdob : dobBounds (n - 1) with ⟨pbLo, pbHi, pbDen⟩
    rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
    generalize hrL_eq : lambertWLo n = rL at hrL_pos hw_lo hw_hi'
    generalize hsw_eq : lambertWScale = sw at hw_lo hw_hi'
    have hchk := checkAdjIdxAt_true hn2_ge hn2 hpdob hdob hrL_eq hsw_eq
    rw [checkAdjIdxAt_def] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
    have hle_lo := hchk.1
    have hle_hi := hchk.2
    clear hchk
    rw [hpdob] at hpbDen_pos hpbLo_pos hpb_lo hpb_hi
    rw [hdob] at hbDen_pos hbLo_pos hb_lo hb_hi
    dsimp only at hpbDen_pos hpbLo_pos hpb_lo hpb_hi hbDen_pos hbLo_pos hb_lo hb_hi
    set w : ℝ := Real.lambertW (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_pos : 0 < w := Real.lambertW_pos hn_pos
    have hSW_nat_pos : 0 < sw := by rw [← hsw_eq, lambertWScale_def]; norm_num
    have hSW_pos : (0 : ℝ) < (sw : ℝ) := Nat.cast_pos.mpr hSW_nat_pos
    set tB : ℝ := Real.exp 1 * (Nat.bell n : ℝ)
    set ptB : ℝ := Real.exp 1 * (Nat.bell (n - 1) : ℝ)
    have hptB_pos : 0 < ptB := lt_of_lt_of_le (by positivity) hpb_lo
    have hdiv_eq : (Nat.bell n : ℝ) / (Nat.bell (n - 1) : ℝ) = tB / ptB :=
      (mul_div_mul_left _ _ (Real.exp_ne_zero 1)).symm
    rw [hdiv_eq, exp_lambertW_eq_div hn_pos, abs_sub_le_iff]
    constructor
    · have hrhs : (8 : ℝ) / 7 * (1 / w) + (n : ℝ) / w = (7 * (n : ℝ) + 8) / (7 * w) := by
        field_simp [hw_pos.ne']
        ring
      rw [sub_le_iff_le_add, hrhs, div_le_div_iff₀ hptB_pos (by positivity)]
      calc
        tB * (7 * w) ≤ ((bHi : ℝ) / (bDen : ℝ)) *
            (7 * (((rL + 1 : ℕ) : ℝ) / (sw : ℝ))) :=
          mul_le_mul hb_hi (by linarith) (by positivity) (by positivity)
        _ = (7 * ((rL + 1 : ℕ) : ℝ) * (bHi : ℝ)) / ((bDen : ℝ) * (sw : ℝ)) := by ring
        _ ≤ ((7 * (n : ℝ) + 8) * (pbLo : ℝ)) / (pbDen : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcast : ((7 * (rL + 1) * bHi * pbDen : ℕ) : ℝ) ≤
              (((7 * n + 8) * pbLo * sw * bDen : ℕ) : ℝ) := Nat.cast_le.mpr hle_hi
          push_cast at hcast ⊢
          linarith
        _ = (7 * (n : ℝ) + 8) * ((pbLo : ℝ) / (pbDen : ℝ)) := by ring
        _ ≤ (7 * (n : ℝ) + 8) * ptB := mul_le_mul_of_nonneg_left hpb_lo (by positivity)
    · have hrhs : (n : ℝ) / w - (8 : ℝ) / 7 * (1 / w) = (7 * (n : ℝ) - 8) / (7 * w) := by
        field_simp [hw_pos.ne']
      have hlhs : (n : ℝ) / w - tB / ptB ≤ (8 : ℝ) / 7 * (1 / w) ↔
          (7 * (n : ℝ) - 8) / (7 * w) ≤ tB / ptB := by
        rw [← hrhs]
        constructor <;> intro h <;> linarith
      rw [hlhs, div_le_div_iff₀ (by positivity) hptB_pos]
      have hsub7 : ((7 * n - 8 : ℕ) : ℝ) = 7 * (n : ℝ) - 8 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      calc
        (7 * (n : ℝ) - 8) * ptB ≤ ((7 * n - 8 : ℕ) : ℝ) * ((pbHi : ℝ) / (pbDen : ℝ)) := by
          rw [hsub7]
          exact mul_le_mul_of_nonneg_left hpb_hi
            (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2_ge])
        _ = (((7 * n - 8 : ℕ) : ℝ) * (pbHi : ℝ)) / (pbDen : ℝ) := by ring
        _ ≤ (7 * (rL : ℝ) * (bLo : ℝ)) / ((sw : ℝ) * (bDen : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcast : ((((7 * n - 8) * pbHi * sw * bDen : ℕ) : ℝ)) ≤
              ((7 * rL * bLo * pbDen : ℕ) : ℝ) := Nat.cast_le.mpr hle_lo
          push_cast at hcast ⊢
          linarith
        _ = (7 * ((rL : ℝ) / (sw : ℝ))) * ((bLo : ℝ) / (bDen : ℝ)) := by ring
        _ ≤ (7 * w) * tB :=
          mul_le_mul (by linarith) hb_lo (by positivity) (by positivity)
        _ = tB * (7 * w) := mul_comm _ _

end Papers.arxiv_2408_14182
