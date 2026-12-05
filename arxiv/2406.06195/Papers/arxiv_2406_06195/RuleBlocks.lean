module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06195.GridCA

/-!
# Perturbed Subblocks of 2D Moore Cellular Automata Rule Matrices

This module defines the canonical boundary indices in `Fin n` (`2 ≤ n`) and the corner-perturbed
`n × n` subblocks for the nine mixed boundary configurations `phiBC`, `psiBC`, `tauBC`, `sigmaBC`,
`lambdaBC`, `xiBC`, `phi90BC`, `phi180BC`, and `phi270BC`, together with their definitional API
and entrywise `@[simp]` evaluation lemmas under standard Lean axioms.

## Main declarations

* `firstIdx`, `secondIdx`, `penultIdx`, `lastIdx`: canonical `0`-indexed boundary indices in
  `Fin n` for `2 ≤ n`.
* `blockA1`–`blockD1`, `blockAnp`–`blockDnp`, `blockAna`–`blockDna`, `blockAra`–`blockEra`,
  `blockArp`–`blockErp`, `blockApa`–`blockEpa`, `blockA2`–`blockF2`, `blockA3`–`blockD3`,
  `blockA4`–`blockF4`: perturbed `n × n` subblocks of the nine transition rule matrices.
* `paperBlockFrp`, `paperBlockErp`, `paperLambdaRuleMatrix`, `paperSigmaRuleMatrix`: literal
  unrepaired block expressions from the source text retained for counterexample verification.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Canonical boundary indices in `Fin n` -/

/-- First index `0` in `Fin n` (`1` in 1-based matrix notation), given `2 ≤ n`. -/
def firstIdx (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
/-- Second index `1` in `Fin n` (`2` in 1-based matrix notation), given `2 ≤ n`. -/
def secondIdx (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩
/-- Penultimate index `n - 2` in `Fin n` (`n - 1` in 1-based matrix notation), given `2 ≤ n`. -/
def penultIdx (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 2, by omega⟩
/-- Last index `n - 1` in `Fin n` (`n` in 1-based matrix notation), given `2 ≤ n`. -/
def lastIdx (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

theorem firstIdx_def (n : ℕ) (hn : 2 ≤ n) : firstIdx n hn = ⟨0, by omega⟩ := by rfl
theorem secondIdx_def (n : ℕ) (hn : 2 ≤ n) : secondIdx n hn = ⟨1, by omega⟩ := by rfl
theorem penultIdx_def (n : ℕ) (hn : 2 ≤ n) : penultIdx n hn = ⟨n - 2, by omega⟩ := by rfl
theorem lastIdx_def (n : ℕ) (hn : 2 ≤ n) : lastIdx n hn = ⟨n - 1, by omega⟩ := by rfl

@[simp] theorem val_firstIdx (n : ℕ) (hn : 2 ≤ n) : (firstIdx n hn).1 = 0 := by rfl
@[simp] theorem val_secondIdx (n : ℕ) (hn : 2 ≤ n) : (secondIdx n hn).1 = 1 := by rfl
@[simp] theorem val_penultIdx (n : ℕ) (hn : 2 ≤ n) : (penultIdx n hn).1 = n - 2 := by rfl
@[simp] theorem val_lastIdx (n : ℕ) (hn : 2 ≤ n) : (lastIdx n hn).1 = n - 1 := by rfl

@[simp] theorem rev_firstIdx (n : ℕ) (hn : 2 ≤ n) : (firstIdx n hn).rev = lastIdx n hn := by
  ext; simp
@[simp] theorem rev_secondIdx (n : ℕ) (hn : 2 ≤ n) : (secondIdx n hn).rev = penultIdx n hn := by
  ext; simp
@[simp] theorem rev_penultIdx (n : ℕ) (hn : 2 ≤ n) : (penultIdx n hn).rev = secondIdx n hn := by
  ext; simp only [val_penultIdx, val_secondIdx, Fin.val_rev]; omega
@[simp] theorem rev_lastIdx (n : ℕ) (hn : 2 ≤ n) : (lastIdx n hn).rev = firstIdx n hn := by
  ext; simp only [val_lastIdx, val_firstIdx, Fin.val_rev]; omega

/-! ### Perturbed `n × n` subblocks for the nine mixed boundary conditions -/

section Subblocks

variable {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n)

/-- Diagonal block `A_1 = A + d ε_{n,n-1}` for `phiBC`. -/
def blockA1 : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.e • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Superdiagonal block `B_1 = B + e ε_{n,n-1}` for `phiBC`. -/
def blockB1 : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Subdiagonal block `C_1 = C + c ε_{n,n-1}` for `phiBC`. -/
def blockC1 : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.ne • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Bottom subdiagonal block `D_1 = B + C + (c + e) ε_{n,n-1} + g ε_{1,2}` for `phiBC`. -/
def blockD1 : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Diagonal block `A_{np} = A + d ε_{n,1}` for `psiBC`. -/
def blockAnp : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.e • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Superdiagonal block `B_{np} = B + e ε_{n,1}` for `psiBC`. -/
def blockBnp : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Subdiagonal block `C_{np} = C + c ε_{n,1}` for `psiBC`. -/
def blockCnp : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.ne • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Bottom-left corner block `D_{np} = B + e ε_{n,1} + g ε_{1,n}` for `psiBC`. -/
def blockDnp : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (lastIdx n hn)
/-- Diagonal block `A_{na} = A + d ε_{n,n}` for `tauBC`. -/
def blockAna : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.e • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Superdiagonal block `B_{na} = B + e ε_{n,n}` for `tauBC`. -/
def blockBna : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Subdiagonal block `C_{na} = C + c ε_{n,n}` for `tauBC`. -/
def blockCna : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.ne • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Bottom-right block `D_{na} = A + B + g ε_{1,1} + (d + e) ε_{n,n}` for `tauBC`. -/
def blockDna : Matrix (Fin n) (Fin n) R :=
  blockA w n + blockB w n + w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Diagonal block `A_{ra} = A + h ε_{1,2} + d ε_{n,n}` for `sigmaBC`. -/
def blockAra : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Superdiagonal block `B_{ra} = B + g ε_{1,2} + e ε_{n,n}` for `sigmaBC`. -/
def blockBra : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Subdiagonal block `C_{ra} = C + a ε_{1,2} + c ε_{n,n}` for `sigmaBC`. -/
def blockCra : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Bottom-right block `D_{ra} = A + B + g ε_{1,1} + h ε_{1,2} + (d + e) ε_{n,n}` for
`sigmaBC`. -/
def blockDra : Matrix (Fin n) (Fin n) R :=
  blockA w n + blockB w n + w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Top superdiagonal block `E_{ra}` for `sigmaBC`. -/
def blockEra : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Diagonal block `A_{rp} = A + h ε_{1,2} + d ε_{n,1}` for `lambdaBC`. -/
def blockArp : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Superdiagonal block `B_{rp} = B + g ε_{1,2} + e ε_{n,1}` for `lambdaBC`. -/
def blockBrp : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Subdiagonal block `C_{rp} = C + a ε_{1,2} + c ε_{n,1}` for `lambdaBC`. -/
def blockCrp : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Bottom-left corner block `D_{rp} = B + e ε_{n,1} + g ε_{1,n}` for `lambdaBC`. -/
def blockDrp : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (lastIdx n hn)
/-- Repaired top superdiagonal block `E_{rp}` for `lambdaBC`. -/
def blockErp : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Literal unrepaired block `F_{rp}` printed in the source display for `lambdaBC`. -/
def paperBlockFrp : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (secondIdx n hn)
/-- Literal unrepaired block `E_{rp}` printed in the source display for `lambdaBC`. -/
def paperBlockErp : Matrix (Fin n) (Fin n) R := blockEra w n hn
/-- Diagonal block `A_{pa} = A + h ε_{1,n} + d ε_{n,n}` for `xiBC`. -/
def blockApa : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Superdiagonal block `B_{pa} = B + g ε_{1,n} + e ε_{n,n}` for `xiBC`. -/
def blockBpa : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.sw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Subdiagonal block `C_{pa} = C + a ε_{1,n} + c ε_{n,n}` for `xiBC`. -/
def blockCpa : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Bottom-right block `D_{pa} = A + B + g ε_{1,1} + h ε_{1,n} + (d + e) ε_{n,n}` for `xiBC`. -/
def blockDpa : Matrix (Fin n) (Fin n) R :=
  blockA w n + blockB w n + w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    w.w • unitMat R (firstIdx n hn) (lastIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn)
/-- Top-right corner block `E_{pa} = C + a ε_{1,n} + c ε_{n,1}` for `xiBC`. -/
def blockEpa : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (firstIdx n hn)
/-- Diagonal block `A_2 = A + h ε_{1,2}` for `phi90BC`. -/
def blockA2 : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Superdiagonal block `B_2 = B + g ε_{1,2}` for `phi90BC`. -/
def blockB2 : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Subdiagonal block `C_2 = C + a ε_{1,2}` for `phi90BC`. -/
def blockC2 : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Bottom subdiagonal block `D_2 = B + C + (a + g) ε_{1,2}` for `phi90BC`. -/
def blockD2 : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Top superdiagonal block `F_2 = B + (a + g) ε_{1,2}` for `phi90BC`. -/
def blockF2 : Matrix (Fin n) (Fin n) R :=
  blockB w n + (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Diagonal block `A_3 = A + h ε_{1,2}` for `phi180BC`. -/
def blockA3 : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Superdiagonal block `B_3 = B + g ε_{1,2}` for `phi180BC`. -/
def blockB3 : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Subdiagonal block `C_3 = C + a ε_{1,2}` for `phi180BC`. -/
def blockC3 : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn)
/-- Top superdiagonal block `D_3 = B + C + (a + g) ε_{1,2} + c ε_{n,n-1}` for `phi180BC`. -/
def blockD3 : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Diagonal block `A_4 = A + d ε_{n,n-1}` for `phi270BC`. -/
def blockA4 : Matrix (Fin n) (Fin n) R :=
  blockA w n + w.e • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Superdiagonal block `B_4 = B + e ε_{n,n-1}` for `phi270BC`. -/
def blockB4 : Matrix (Fin n) (Fin n) R :=
  blockB w n + w.se • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Subdiagonal block `C_4 = C + c ε_{n,n-1}` for `phi270BC`. -/
def blockC4 : Matrix (Fin n) (Fin n) R :=
  blockC w n + w.ne • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Top superdiagonal block `D_4 = B + C + (c + e) ε_{n,n-1}` for `phi270BC`. -/
def blockD4 : Matrix (Fin n) (Fin n) R :=
  blockB w n + blockC w n + (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Bottom subdiagonal block `F_4 = C + (c + e) ε_{n,n-1}` for `phi270BC`. -/
def blockF4 : Matrix (Fin n) (Fin n) R :=
  blockC w n + (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn)
/-- Literal unrepaired `mn × mn` matrix displayed in the source text for `lambdaBC`. -/
def paperLambdaRuleMatrix (m : ℕ) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  blockTridiagCorner m n (paperBlockFrp w n hn) (paperBlockErp w n hn) (blockCrp w n hn)
    (blockArp w n hn) (blockBrp w n hn) (blockCrp w n hn) (blockArp w n hn) 0 (blockDrp w n hn)
/-- Literal unrepaired `mn × mn` matrix displayed in the source text for `sigmaBC`. -/
def paperSigmaRuleMatrix (m : ℕ) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  blockTridiagCorner m n (blockAra w n hn) (blockEra w n hn) (blockCra w n hn)
    (blockAra w n hn) (blockBra w n hn) (blockCra w n hn) (blockAra w n hn) 0 (blockDra w n hn)

theorem blockA1_def :
    blockA1 w n hn = blockA w n + w.e • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockB1_def :
    blockB1 w n hn = blockB w n + w.se • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockC1_def :
    blockC1 w n hn = blockC w n + w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockD1_def : blockD1 w n hn = blockB w n + blockC w n +
    (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockAnp_def :
    blockAnp w n hn = blockA w n + w.e • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockBnp_def :
    blockBnp w n hn = blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockCnp_def :
    blockCnp w n hn = blockC w n + w.ne • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockDnp_def : blockDnp w n hn =
    blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (lastIdx n hn) := by rfl
theorem blockAna_def :
    blockAna w n hn = blockA w n + w.e • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockBna_def :
    blockBna w n hn = blockB w n + w.se • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockCna_def :
    blockCna w n hn = blockC w n + w.ne • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockDna_def : blockDna w n hn = blockA w n + blockB w n +
    w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockAra_def : blockAra w n hn =
    blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockBra_def : blockBra w n hn =
    blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockCra_def : blockCra w n hn =
    blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockDra_def : blockDra w n hn = blockA w n + blockB w n +
    w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockEra_def : blockEra w n hn = blockB w n + blockC w n +
    (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockArp_def : blockArp w n hn =
    blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockBrp_def : blockBrp w n hn =
    blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockCrp_def : blockCrp w n hn =
    blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockDrp_def : blockDrp w n hn =
    blockB w n + w.se • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.sw • unitMat R (firstIdx n hn) (lastIdx n hn) := by rfl
theorem blockErp_def : blockErp w n hn = blockB w n + blockC w n +
    (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem paperBlockFrp_def : paperBlockFrp w n hn = blockA w n +
    w.w • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (firstIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (secondIdx n hn) := by rfl
theorem paperBlockErp_def : paperBlockErp w n hn = blockEra w n hn := by rfl
theorem blockApa_def : blockApa w n hn =
    blockA w n + w.w • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.e • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockBpa_def : blockBpa w n hn =
    blockB w n + w.sw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.se • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockCpa_def : blockCpa w n hn =
    blockC w n + w.nw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockDpa_def : blockDpa w n hn = blockA w n + blockB w n +
    w.sw • unitMat R (firstIdx n hn) (firstIdx n hn) +
    w.w • unitMat R (firstIdx n hn) (lastIdx n hn) +
    (w.e + w.se) • unitMat R (lastIdx n hn) (lastIdx n hn) := by rfl
theorem blockEpa_def : blockEpa w n hn =
    blockC w n + w.nw • unitMat R (firstIdx n hn) (lastIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (firstIdx n hn) := by rfl
theorem blockA2_def :
    blockA2 w n hn = blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockB2_def :
    blockB2 w n hn = blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockC2_def :
    blockC2 w n hn = blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockD2_def : blockD2 w n hn = blockB w n + blockC w n +
    (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockF2_def : blockF2 w n hn = blockB w n +
    (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockA3_def :
    blockA3 w n hn = blockA w n + w.w • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockB3_def :
    blockB3 w n hn = blockB w n + w.sw • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockC3_def :
    blockC3 w n hn = blockC w n + w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) := by rfl
theorem blockD3_def : blockD3 w n hn = blockB w n + blockC w n +
    (w.nw + w.sw) • unitMat R (firstIdx n hn) (secondIdx n hn) +
    w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockA4_def :
    blockA4 w n hn = blockA w n + w.e • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockB4_def :
    blockB4 w n hn = blockB w n + w.se • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockC4_def :
    blockC4 w n hn = blockC w n + w.ne • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockD4_def : blockD4 w n hn = blockB w n + blockC w n +
    (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem blockF4_def : blockF4 w n hn = blockC w n +
    (w.ne + w.se) • unitMat R (lastIdx n hn) (penultIdx n hn) := by rfl
theorem paperLambdaRuleMatrix_def (m : ℕ) : paperLambdaRuleMatrix w n hn m =
    blockTridiagCorner m n (paperBlockFrp w n hn) (paperBlockErp w n hn) (blockCrp w n hn)
      (blockArp w n hn) (blockBrp w n hn) (blockCrp w n hn) (blockArp w n hn) 0
      (blockDrp w n hn) := by rfl
theorem paperSigmaRuleMatrix_def (m : ℕ) : paperSigmaRuleMatrix w n hn m =
    blockTridiagCorner m n (blockAra w n hn) (blockEra w n hn) (blockCra w n hn)
      (blockAra w n hn) (blockBra w n hn) (blockCra w n hn) (blockAra w n hn) 0
      (blockDra w n hn) := by rfl

private theorem mul_unitMat_apply {m' : ℕ} (c : R) (r s i j : Fin m') :
    c * unitMat R r s i j = if i.1 = r.1 ∧ j.1 = s.1 then c else 0 := by
  rw [unitMat_apply, mul_ite, mul_one, mul_zero]
  by_cases h : r = i ∧ s = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i.1 = r.1 ∧ j.1 = s.1) :=
      fun ⟨h1, h2⟩ ↦ h ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
    simp [h, h']

@[simp] theorem blockA1_apply (i j : Fin n) : blockA1 w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.e else 0 := by
  rw [blockA1_def]; simp [mul_unitMat_apply]
@[simp] theorem blockB1_apply (i j : Fin n) : blockB1 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.se else 0 := by
  rw [blockB1_def]; simp [mul_unitMat_apply]
@[simp] theorem blockC1_apply (i j : Fin n) : blockC1 w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0 := by
  rw [blockC1_def]; simp [mul_unitMat_apply]
@[simp] theorem blockD1_apply (i j : Fin n) : blockD1 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne + w.se else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.sw else 0 := by rw [blockD1_def]; simp [mul_unitMat_apply]
@[simp] theorem blockAnp_apply (i j : Fin n) : blockAnp w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.e else 0 := by rw [blockAnp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockBnp_apply (i j : Fin n) : blockBnp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.se else 0 := by rw [blockBnp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockCnp_apply (i j : Fin n) : blockCnp w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.ne else 0 := by rw [blockCnp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockDnp_apply (i j : Fin n) : blockDnp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = n - 1 ∧ j.1 = 0 then w.se else 0) +
      if i.1 = 0 ∧ j.1 = n - 1 then w.sw else 0 := by rw [blockDnp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockAna_apply (i j : Fin n) : blockAna w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.e else 0 := by
  rw [blockAna_def]; simp [mul_unitMat_apply]
@[simp] theorem blockBna_apply (i j : Fin n) : blockBna w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.se else 0 := by
  rw [blockBna_def]; simp [mul_unitMat_apply]
@[simp] theorem blockCna_apply (i j : Fin n) : blockCna w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.ne else 0 := by
  rw [blockCna_def]; simp [mul_unitMat_apply]
@[simp] theorem blockDna_apply (i j : Fin n) : blockDna w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = 0 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.e + w.se else 0 := by
  rw [blockDna_def]; simp [mul_unitMat_apply]
@[simp] theorem blockAra_apply (i j : Fin n) : blockAra w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.w else 0) + if i.1 = n - 1 ∧ j.1 = n - 1 then w.e else 0 := by
  rw [blockAra_def]; simp [mul_unitMat_apply]
@[simp] theorem blockBra_apply (i j : Fin n) : blockBra w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.se else 0 := by
  rw [blockBra_def]; simp [mul_unitMat_apply]
@[simp] theorem blockCra_apply (i j : Fin n) : blockCra w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.ne else 0 := by
  rw [blockCra_def]; simp [mul_unitMat_apply]
@[simp] theorem blockDra_apply (i j : Fin n) : blockDra w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = 0 then w.sw else 0) + (if i.1 = 0 ∧ j.1 = 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.e + w.se else 0 := by
  rw [blockDra_def]; simp [mul_unitMat_apply]
@[simp] theorem blockEra_apply (i j : Fin n) : blockEra w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0) +
      (if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.se else 0 := by
  rw [blockEra_def]; simp [mul_unitMat_apply]
@[simp] theorem blockArp_apply (i j : Fin n) : blockArp w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.e else 0 := by rw [blockArp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockBrp_apply (i j : Fin n) : blockBrp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.se else 0 := by rw [blockBrp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockCrp_apply (i j : Fin n) : blockCrp w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.ne else 0 := by rw [blockCrp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockDrp_apply (i j : Fin n) : blockDrp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = n - 1 ∧ j.1 = 0 then w.se else 0) +
      if i.1 = 0 ∧ j.1 = n - 1 then w.sw else 0 := by rw [blockDrp_def]; simp [mul_unitMat_apply]
@[simp] theorem blockErp_apply (i j : Fin n) : blockErp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0) +
      (if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.se else 0 := by rw [blockErp_def]; simp [mul_unitMat_apply]
@[simp] theorem paperBlockFrp_apply (i j : Fin n) : paperBlockFrp w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.w else 0) + (if i.1 = n - 1 ∧ j.1 = 0 then w.e else 0) +
      if i.1 = n - 1 ∧ j.1 = 1 then w.se else 0 := by
  rw [paperBlockFrp_def]; simp [mul_unitMat_apply]
@[simp] theorem paperBlockErp_apply (i j : Fin n) : paperBlockErp w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0) +
      (if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.se else 0 := by rw [paperBlockErp_def, blockEra_apply]
@[simp] theorem blockApa_apply (i j : Fin n) : blockApa w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i.1 = 0 ∧ j.1 = n - 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.e else 0 := by
  rw [blockApa_def]; simp [mul_unitMat_apply]
@[simp] theorem blockBpa_apply (i j : Fin n) : blockBpa w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = n - 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.se else 0 := by
  rw [blockBpa_def]; simp [mul_unitMat_apply]
@[simp] theorem blockCpa_apply (i j : Fin n) : blockCpa w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = n - 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.ne else 0 := by
  rw [blockCpa_def]; simp [mul_unitMat_apply]
@[simp] theorem blockDpa_apply (i j : Fin n) : blockDpa w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i.1 = 0 ∧ j.1 = 0 then w.sw else 0) + (if i.1 = 0 ∧ j.1 = n - 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 1 then w.e + w.se else 0 := by
  rw [blockDpa_def]; simp [mul_unitMat_apply]
@[simp] theorem blockEpa_apply (i j : Fin n) : blockEpa w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = n - 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = 0 then w.ne else 0 := by rw [blockEpa_def]; simp [mul_unitMat_apply]
@[simp] theorem blockA2_apply (i j : Fin n) : blockA2 w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.w else 0 := by rw [blockA2_def]; simp [mul_unitMat_apply]
@[simp] theorem blockB2_apply (i j : Fin n) : blockB2 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.sw else 0 := by rw [blockB2_def]; simp [mul_unitMat_apply]
@[simp] theorem blockC2_apply (i j : Fin n) : blockC2 w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.nw else 0 := by rw [blockC2_def]; simp [mul_unitMat_apply]
@[simp] theorem blockD2_apply (i j : Fin n) : blockD2 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0 := by
  rw [blockD2_def]; simp [mul_unitMat_apply]
@[simp] theorem blockF2_apply (i j : Fin n) : blockF2 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0 := by
  rw [blockF2_def]; simp [mul_unitMat_apply]
@[simp] theorem blockA3_apply (i j : Fin n) : blockA3 w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.w else 0 := by rw [blockA3_def]; simp [mul_unitMat_apply]
@[simp] theorem blockB3_apply (i j : Fin n) : blockB3 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.sw else 0 := by rw [blockB3_def]; simp [mul_unitMat_apply]
@[simp] theorem blockC3_apply (i j : Fin n) : blockC3 w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = 0 ∧ j.1 = 1 then w.nw else 0 := by rw [blockC3_def]; simp [mul_unitMat_apply]
@[simp] theorem blockD3_apply (i j : Fin n) : blockD3 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      (if i.1 = 0 ∧ j.1 = 1 then w.nw + w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0 := by
  rw [blockD3_def]; simp [mul_unitMat_apply]
@[simp] theorem blockA4_apply (i j : Fin n) : blockA4 w n hn i j =
    (if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.e else 0 := by
  rw [blockA4_def]; simp [mul_unitMat_apply]
@[simp] theorem blockB4_apply (i j : Fin n) : blockB4 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.se else 0 := by
  rw [blockB4_def]; simp [mul_unitMat_apply]
@[simp] theorem blockC4_apply (i j : Fin n) : blockC4 w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne else 0 := by
  rw [blockC4_def]; simp [mul_unitMat_apply]
@[simp] theorem blockD4_apply (i j : Fin n) : blockD4 w n hn i j =
    (if i = j then w.s else if i.1 + 1 = j.1 then w.se else if i.1 = j.1 + 1 then w.sw else 0) +
      (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne + w.se else 0 := by
  rw [blockD4_def]; simp [mul_unitMat_apply]
@[simp] theorem blockF4_apply (i j : Fin n) : blockF4 w n hn i j =
    (if i = j then w.n else if i.1 + 1 = j.1 then w.ne else if i.1 = j.1 + 1 then w.nw else 0) +
      if i.1 = n - 1 ∧ j.1 = n - 2 then w.ne + w.se else 0 := by
  rw [blockF4_def]; simp [mul_unitMat_apply]

end Subblocks

end Papers.arxiv_2406_06195
