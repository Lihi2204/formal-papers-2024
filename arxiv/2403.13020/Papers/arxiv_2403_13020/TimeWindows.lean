module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khan Reaz, Gerhard Wunder, "ASOP: A
   Sovereign and Secure Device Onboarding Protocol for Cloud-based IoT Services",
   arXiv:2403.13020, https://arxiv.org/abs/2403.13020. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Data.Nat.Basic

/-!
# Ephemeral Root Key Validity Windows and RFC 6238 TOTP Timeliness

Formalizes the two explicit timing constraints in Section 3.3 of `arXiv:2403.13020`
(`main.tex`, lines 149–153):

1. Ephemeral Root Key (ERK) pairs `(S^A_s, S^A_p)` and `(A^S_s, A^S_p)` carry a bounded validity
   window, after which the authenticator forces re-login and fresh key-pair generation
   (`main.tex:149`).
2. Transient tokens `T_n` are generated via RFC 6238 Time-based One-Time Password (TOTP) with a
   default 30-second expiration window (`main.tex:150, 153`).

## Main definitions

- `Papers.arxiv_2403_13020.ValidityWindow`: inclusive validity interval
  `[issuedAt, issuedAt + duration]` for ephemeral root key pairs.
- `Papers.arxiv_2403_13020.ValidityWindow.IsValidAt`: validity predicate at timestamp `t`.
- `Papers.arxiv_2403_13020.defaultTotpStep`: the RFC 6238 default time step `X = 30` seconds.
- `Papers.arxiv_2403_13020.totpCounter`: the RFC 6238 counter `⌊(t - T₀) / X⌋`.
- `Papers.arxiv_2403_13020.TotpValidAt`: RFC 6238 same-time-step token validity predicate.

## Main results

- `Papers.arxiv_2403_13020.ValidityWindow.not_isValidAt_of_gt`: expiration strictly beyond
  `issuedAt + duration`.
- `Papers.arxiv_2403_13020.totpValidAt_self`: every token is valid at its issuance time.
- `Papers.arxiv_2403_13020.totpValidAt_lt_add`: validity implies `verifyTime < issueTime + step`.
- `Papers.arxiv_2403_13020.not_totpValidAt_of_add_le`: advancing by at least `step` seconds
  (in particular 30 seconds for `defaultTotpStep`) expires the TOTP token.
-/

public section

namespace Papers.arxiv_2403_13020

/-- Inclusive validity interval `[issuedAt, issuedAt + duration]` for an Ephemeral Root Key pair
`(S^A_s, S^A_p)` / `(A^S_s, A^S_p)` (`main.tex:149`). -/
@[ext]
structure ValidityWindow where
  /-- Timestamp at which the ephemeral root key pair was issued. -/
  issuedAt : ℕ
  /-- Duration for which the ephemeral root key pair remains valid. -/
  duration : ℕ
  deriving DecidableEq, Repr

/-- Timestamp `t` lies inside the inclusive ERK validity window. -/
@[expose]
def ValidityWindow.IsValidAt (w : ValidityWindow) (t : ℕ) : Prop :=
  w.issuedAt ≤ t ∧ t ≤ w.issuedAt + w.duration

/-- Every validity window is valid at its issuance timestamp. -/
theorem ValidityWindow.isValidAt_issuedAt (w : ValidityWindow) : w.IsValidAt w.issuedAt := by
  exact ⟨le_rfl, Nat.le_add_right _ _⟩

/-- Every validity window is valid at its closing boundary `issuedAt + duration`. -/
theorem ValidityWindow.isValidAt_end (w : ValidityWindow) :
    w.IsValidAt (w.issuedAt + w.duration) := by
  exact ⟨Nat.le_add_right _ _, le_rfl⟩

/-- Any timestamp strictly past `issuedAt + duration` is expired. -/
theorem ValidityWindow.not_isValidAt_of_gt (w : ValidityWindow) {t : ℕ}
    (ht : w.issuedAt + w.duration < t) : ¬ w.IsValidAt t := by
  rintro ⟨_, h₂⟩
  omega

/-- Any timestamp strictly before `issuedAt` is not yet valid. -/
theorem ValidityWindow.not_isValidAt_of_lt (w : ValidityWindow) {t : ℕ}
    (ht : t < w.issuedAt) : ¬ w.IsValidAt t := by
  rintro ⟨h₁, _⟩
  omega

/-- Re-login creates a fresh validity window starting at `t` with duration `d`. -/
@[expose]
def ValidityWindow.renew (t d : ℕ) : ValidityWindow :=
  ⟨t, d⟩

/-- A freshly renewed ERK validity window is immediately valid at the renewal timestamp. -/
theorem ValidityWindow.isValidAt_renew (t d : ℕ) : (ValidityWindow.renew t d).IsValidAt t :=
  isValidAt_issuedAt _

/-- RFC 6238 default TOTP time-step size `X = 30` seconds (`main.tex:150`). -/
@[expose]
def defaultTotpStep : ℕ := 30

/-- RFC 6238 time-step counter `T = ⌊(t - T₀) / X⌋` (`main.tex:150`, citing RFC 6238). -/
@[expose]
def totpCounter (t0 step t : ℕ) : ℕ :=
  (t - t0) / step

/-- RFC 6238 TOTP validity predicate: `verifyTime` is at or after `issueTime` (itself at or after
epoch `t0`), `step > 0`, and both timestamps fall in the same time-step counter. -/
@[expose]
def TotpValidAt (t0 step issueTime verifyTime : ℕ) : Prop :=
  0 < step ∧ t0 ≤ issueTime ∧ issueTime ≤ verifyTime ∧
    totpCounter t0 step verifyTime = totpCounter t0 step issueTime

/-- A TOTP token is always valid at its issuance time whenever `0 < step` and `t0 ≤ issueTime`. -/
theorem totpValidAt_self {t0 step issueTime : ℕ} (hstep : 0 < step) (ht0 : t0 ≤ issueTime) :
    TotpValidAt t0 step issueTime issueTime :=
  ⟨hstep, ht0, le_rfl, rfl⟩

/-- If `TotpValidAt t0 step issueTime verifyTime` holds, then `verifyTime` is strictly less than
`issueTime + step` (so with `defaultTotpStep = 30`, elapsed time is strictly under 30 seconds). -/
theorem totpValidAt_lt_add {t0 step issueTime verifyTime : ℕ}
    (h : TotpValidAt t0 step issueTime verifyTime) :
    verifyTime < issueTime + step := by
  rcases h with ⟨hstep, ht0, _, hcnt⟩
  by_contra hge
  have hsub : issueTime - t0 + step ≤ verifyTime - t0 := by omega
  have hlt : (issueTime - t0) / step < (verifyTime - t0) / step := by
    calc
      (issueTime - t0) / step
          < (issueTime - t0) / step + 1 := Nat.lt_succ_self _
      _ = (issueTime - t0 + step) / step := by
            rw [Nat.add_div_right _ hstep]
      _ ≤ (verifyTime - t0) / step := Nat.div_le_div_right hsub
  exact (ne_of_gt hlt) hcnt

/-- Any timestamp at least `step` seconds after issuance expires the RFC 6238 TOTP token. -/
theorem not_totpValidAt_of_add_le {t0 step issueTime verifyTime : ℕ}
    (hge : issueTime + step ≤ verifyTime) :
    ¬ TotpValidAt t0 step issueTime verifyTime := by
  intro hv
  have hlt := totpValidAt_lt_add hv
  omega

/-- Under the RFC 6238 default 30-second window (`main.tex:150`), advancing by at least 30 seconds
invalidates the transient token `T_n`. -/
theorem not_totpValidAt_default_after_30s {t0 issueTime verifyTime : ℕ}
    (hge : issueTime + defaultTotpStep ≤ verifyTime) :
    ¬ TotpValidAt t0 defaultTotpStep issueTime verifyTime :=
  not_totpValidAt_of_add_le hge

/-- Premature timestamps (`verifyTime < issueTime`) are rejected by TOTP validation. -/
theorem not_totpValidAt_of_lt {t0 step issueTime verifyTime : ℕ}
    (hlt : verifyTime < issueTime) :
    ¬ TotpValidAt t0 step issueTime verifyTime := by
  intro hv
  rcases hv with ⟨_, _, hle, _⟩
  omega

/-- Within a single aligned 30-second bucket starting at `t0 + k * step`, any offset `δ < step`
remains valid. -/
theorem totpValidAt_of_aligned_offset {t0 step k δ : ℕ} (hstep : 0 < step) (hδ : δ < step) :
    TotpValidAt t0 step (t0 + k * step) (t0 + k * step + δ) := by
  refine ⟨hstep, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
  change (t0 + k * step + δ - t0) / step = (t0 + k * step - t0) / step
  have h1 : t0 + k * step + δ - t0 = δ + k * step := by omega
  have h2 : t0 + k * step - t0 = k * step := by omega
  rw [h1, h2, Nat.add_mul_div_right _ _ hstep, Nat.mul_div_left _ hstep,
    Nat.div_eq_of_lt hδ, Nat.zero_add]

end Papers.arxiv_2403_13020

end
