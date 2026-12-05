module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wu, Erwu Liu, Xinglin Gong, Rui Wang,
   "Blockchain Based Zero-Knowledge Proof of Location in IoT", arXiv:2406.18389,
   https://arxiv.org/abs/2406.18389, DOI: https://doi.org/10.1109/ICC40277.2020.9149366.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Papers.arxiv_2406_18389.QAP
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bilinear Pairing Verification, Pinocchio Completeness, Soundness, and Zero-Knowledge

Formalizes the bilinear-pairing QAP verification scheme from Sections II.B, III.B, and IV.A of
Wei Wu, Erwu Liu, Xinglin Gong, and Rui Wang, *Blockchain Based Zero-Knowledge Proof of Location
in IoT* (`arXiv:2406.18389`, `main.tex`, Eqs. (7)–(9), (16)–(27),
and the toxic-waste / security discussions at `main.tex:301, 386–399`).

## Main definitions

* `Papers.arxiv_2406_18389.BilinearGroup`: a nondegenerate bilinear pairing
  `e : G →ₗ[F] G →ₗ[F] GT` with distinguished generator `gen : G` (`e(gen, gen) ≠ 0`), written
  in additive group notation (`a • g` corresponds to `g^a`).
* `Papers.arxiv_2406_18389.BasicProof`, `basicProve`, `basicVerify`: Section II.B pairing
  verification equations (7), (8), and (9) (`main.tex:155–167`).
* `Papers.arxiv_2406_18389.ToxicWaste`, `ProvingKey`, `VerificationKey`, `setup`:
  Trusted Setup generating CRS from `⟨s, g, ρ_l, ρ_r, α_l, α_r, α_o, β, γ⟩` (`main.tex:286–299`).
* `Papers.arxiv_2406_18389.Proof`, `prove`, `verifyRestriction`, `verifyConsistency`,
  `verifyValidOps`, `verify`: zk-PoL Pinocchio prover (computed purely from `pk` and `v`) and
  verifier (`main.tex:311–363`).
* `Papers.arxiv_2406_18389.forgeWithToxicWaste`: forgery algorithm using toxic waste
  (`main.tex:301`).
* `Papers.arxiv_2406_18389.blindedProve`, `blindedProveDist`, `simulateProof`,
  `simulateProofDist`: randomized Pinocchio blinding repair restoring perfect zero-knowledge.

## Main results

* `Papers.arxiv_2406_18389.basicProtocol_complete`: completeness of Eqs. (7)–(9).
* `Papers.arxiv_2406_18389.zkPoL_pinocchio_complete`: completeness of Eqs. (25)–(27) for any
  honest prover using only the proving key `pk`.
* `Papers.arxiv_2406_18389.toxicWaste_forgery` and `toxicWaste_forges_unsatisfiable_witness`:
  an adversary holding the toxic waste with `t(s) ≠ 0` can forge an accepting proof for any public
  input, including unsatisfiable instances (`main.tex:301`).
* `Papers.arxiv_2406_18389.eq23_literal_typo_fails_restriction` and
  `eq23_literal_typo_counterexample`: placing `g_o^{R_p(s)}` in the `R_p` slot as printed in
  Eq. (23) (`main.tex:337`) violates Eq. (25) (`main.tex:352`).
* `Papers.arxiv_2406_18389.verify_iff_scalar_eqs`: exact scalar characterization of Eqs. (25)–(27)
  over any nondegenerate bilinear group.
* `Papers.arxiv_2406_18389.agm_consistency_soundness_bound` and `agm_validOps_soundness_bound`:
  multivariate and univariate Schwartz–Zippel soundness bounds for algebraic provers using linear
  combinations of the proving key.
* `Papers.arxiv_2406_18389.unblinded_prove_witness_distinguishable`: demonstrates that omitting
  blinding shifts in Eqs. (20)–(23) makes proofs deterministic and witness-distinguishable.
* `Papers.arxiv_2406_18389.blindedProve_complete` and `blindedProve_perfect_zk`: completeness and
  exact perfect zero-knowledge (`PMF` equality to a witness-free simulator) of the blinded repair.
-/

public section

namespace Papers.arxiv_2406_18389

open Polynomial
open scoped ENNReal

/-! ### Nondegenerate Bilinear Group -/

/-- A symmetric nondegenerate bilinear group `(G, GT, e, g)` over a field `F` (`main.tex:168`).
Group operations in `G` and `GT` are written additively (`a • g` corresponds to `g^a` and `x + y`
corresponds to `x · y` in multiplicative notation). -/
@[ext]
structure BilinearGroup (F G GT : Type*) [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] where
  /-- Bilinear pairing map `e : G × G → GT`. -/
  pairing : G →ₗ[F] G →ₗ[F] GT
  /-- Distinguished group generator `g ∈ G`. -/
  gen : G
  /-- Nondegeneracy: `e(g, g) ≠ 0`. -/
  nondegenerate : pairing gen gen ≠ 0

namespace BilinearGroup

variable {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
  [AddCommGroup GT] [Module F GT]

/-- Bilinearity on scalar multiples of the generator:
`e(a • g, b • g) = (a * b) • e(g, g)`. -/
theorem pairing_smul_smul (B : BilinearGroup F G GT) (a b : F) :
    B.pairing (a • B.gen) (b • B.gen) = (a * b) • B.pairing B.gen B.gen := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- Left-scalar bilinearity with the bare generator: `e(a • g, g) = a • e(g, g)`. -/
theorem pairing_smul_gen (B : BilinearGroup F G GT) (a : F) :
    B.pairing (a • B.gen) B.gen = a • B.pairing B.gen B.gen := by
  rw [map_smul, LinearMap.smul_apply]

/-- Injectivity of scalar multiplication on `e(g, g)` by nondegeneracy. -/
theorem smul_pairing_gen_inj (B : BilinearGroup F G GT) {a b : F}
    (h : a • B.pairing B.gen B.gen = b • B.pairing B.gen B.gen) : a = b := by
  have hsub : (a - b) • B.pairing B.gen B.gen = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right B.nondegenerate)

/-- Characterization of pairing equality on multiples of `gen`:
`e(a • g, b • g) = e(c • g, d • g) ↔ a * b = c * d`. -/
theorem pairing_smul_eq_iff (B : BilinearGroup F G GT) (a b c d : F) :
    B.pairing (a • B.gen) (b • B.gen) = B.pairing (c • B.gen) (d • B.gen) ↔
      a * b = c * d := by
  rw [pairing_smul_smul, pairing_smul_smul]
  exact ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩

end BilinearGroup

/-- Canonical nondegenerate bilinear group on any field `F` with `e(a, b) = a * b` and `gen = 1`. -/
def BilinearGroup.fieldBilinearGroup (F : Type*) [Field F] : BilinearGroup F F F where
  pairing := LinearMap.mul F F
  gen := 1
  nondegenerate := by simp

/-! ### Section II.B Basic Pairing Verification Protocol (Eqs. (7)–(9)) -/

/-- Proof elements for the introductory zk-SNARK pairing protocol in Section II.B
(`main.tex:155–167`). -/
@[ext]
structure BasicProof (G : Type*) where
  /-- Encrypted left polynomial evaluation `g^{L(s)}`. -/
  gL : G
  /-- Encrypted right polynomial evaluation `g^{R(s)}`. -/
  gR : G
  /-- Encrypted output polynomial evaluation `g^{O(s)}`. -/
  gO : G
  /-- Alpha-shifted left evaluation `g^{α_l L(s)}`. -/
  gAlphaL : G
  /-- Alpha-shifted right evaluation `g^{α_r R(s)}`. -/
  gAlphaR : G
  /-- Alpha-shifted output evaluation `g^{α_o O(s)}`. -/
  gAlphaO : G
  /-- Encrypted variable consistency evaluation `g^{Z(s)}`. -/
  gZ : G
  /-- Encrypted quotient evaluation `g^{h(s)}`. -/
  gH : G

/-- Honest proof construction for the Section II.B protocol (`main.tex:141–167`). -/
noncomputable def basicProve {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (s α_l α_r α_o β_l β_r β_o : F) (v : Fin (n + 1) → F) : BasicProof G where
  gL := (Q.leftAssignment v).eval s • B.gen
  gR := (Q.rightAssignment v).eval s • B.gen
  gO := (Q.outAssignment v).eval s • B.gen
  gAlphaL := (α_l * (Q.leftAssignment v).eval s) • B.gen
  gAlphaR := (α_r * (Q.rightAssignment v).eval s) • B.gen
  gAlphaO := (α_o * (Q.outAssignment v).eval s) • B.gen
  gZ := (Q.consistencyPoly β_l β_r β_o v).eval s • B.gen
  gH := (Q.quotientPoly v).eval s • B.gen

/-- Verification predicate for the Section II.B pairing equations (7), (8), and (9)
(`main.tex:155–167`). -/
def basicVerify {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (s α_l α_r α_o β_l β_r β_o : F) (π : BasicProof G) : Prop :=
  -- Eq. (7): e(g^{L(s)}, g^{R(s)}) = e(g^{t(s)}, g^{h(s)}) · e(g^{O(s)}, g)
  B.pairing π.gL π.gR =
      B.pairing (Q.targetPoly.eval s • B.gen) π.gH + B.pairing π.gO B.gen ∧
  -- Eq. (8): α-shift polynomial construction checks
  B.pairing π.gL (α_l • B.gen) = B.pairing π.gAlphaL B.gen ∧
  B.pairing π.gR (α_r • B.gen) = B.pairing π.gAlphaR B.gen ∧
  B.pairing π.gO (α_o • B.gen) = B.pairing π.gAlphaO B.gen ∧
  -- Eq. (9): β variable consistency check
  B.pairing π.gL (β_l • B.gen) + B.pairing π.gR (β_r • B.gen) + B.pairing π.gO (β_o • B.gen) =
    B.pairing π.gZ B.gen

/-- **Completeness of Section II.B Pairing Protocol (Eqs. (7)–(9), `main.tex:155–178`)**:
Every satisfying QAP assignment produces a `BasicProof` passing Eqs. (7), (8), and (9). -/
theorem basicProtocol_complete {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (s α_l α_r α_o β_l β_r β_o : F) {v : Fin (n + 1) → F} (hv : Q.Satisfies v) :
    basicVerify B Q s α_l α_r α_o β_l β_r β_o (basicProve B Q s α_l α_r α_o β_l β_r β_o v) := by
  have hmul : Q.targetPoly.eval s * (Q.quotientPoly v).eval s =
      (Q.leftAssignment v).eval s * (Q.rightAssignment v).eval s -
        (Q.outAssignment v).eval s := by
    have hpoly := congr_arg (Polynomial.eval s) (Q.targetPoly_mul_quotientPoly hv)
    rwa [eval_mul, Q.eval_residualPoly] at hpoly
  have hZ : (Q.consistencyPoly β_l β_r β_o v).eval s =
      β_l * (Q.leftAssignment v).eval s + β_r * (Q.rightAssignment v).eval s +
        β_o * (Q.outAssignment v).eval s := by
    rw [Q.consistencyPoly_eq_linear_comb]
    simp only [eval_add, eval_mul, eval_C]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (7)
    simp only [basicProve, B.pairing_smul_smul, B.pairing_smul_gen, ← add_smul]
    congr 1
    rw [hmul]
    ring
  · -- Eq. (8a)
    simp only [basicProve, B.pairing_smul_smul, B.pairing_smul_gen]
    congr 1; ring
  · -- Eq. (8b)
    simp only [basicProve, B.pairing_smul_smul, B.pairing_smul_gen]
    congr 1; ring
  · -- Eq. (8c)
    simp only [basicProve, B.pairing_smul_smul, B.pairing_smul_gen]
    congr 1; ring
  · -- Eq. (9)
    simp only [basicProve, B.pairing_smul_smul, B.pairing_smul_gen, ← add_smul, hZ]
    congr 1; ring

/-! ### Section III.B zk-PoL Pinocchio Protocol (Eqs. (16)–(27)) -/

/-- Toxic waste parameters `⟨s, ρ_l, ρ_r, α_l, α_r, α_o, β, γ⟩` sampled during Trusted Setup
(`main.tex:287, 301`). The generator `g` is carried by `BilinearGroup`. -/
@[ext]
structure ToxicWaste (F : Type*) where
  /-- Secret evaluation point `s`. -/
  s : F
  /-- Left-polynomial generator exponent `ρ_l` (`g_l = g^{ρ_l}`). -/
  ρ_l : F
  /-- Right-polynomial generator exponent `ρ_r` (`g_r = g^{ρ_r}`). -/
  ρ_r : F
  /-- Left α-shift `α_l`. -/
  α_l : F
  /-- Right α-shift `α_r`. -/
  α_r : F
  /-- Output α-shift `α_o`. -/
  α_o : F
  /-- Variable consistency parameter `β`. -/
  β : F
  /-- Gamma shift `γ`. -/
  γ : F

/-- Output generator exponent `ρ_o = ρ_l * ρ_r` (`g_o = g^{ρ_l · ρ_r}`, `main.tex:293`). -/
@[expose]
def ToxicWaste.ρ_o {F : Type*} [Mul F] (tw : ToxicWaste F) : F :=
  tw.ρ_l * tw.ρ_r

/-- Proving key generated during Trusted Setup (`main.tex:289–293`).
`gPowS` includes `g^{s^0} = g^1` (also published in `VerificationKey.gOne`) together with
`g^{s^1}, ..., g^{s^d}` so the prover evaluates `h(s) • g` purely from the CRS. -/
@[ext]
structure ProvingKey (G : Type*) (m n d : ℕ) where
  /-- Powers of `s` in the exponent: `g^{s^i}` for `i ∈ {0, ..., d}`. -/
  gPowS : Fin (d + 1) → G
  /-- Encrypted private left polynomials `g_l^{l_j(s)}` for `j ∈ {m+1, ..., n}`. -/
  gL : Fin (n - m) → G
  /-- Encrypted private right polynomials `g_r^{r_j(s)}` for `j ∈ {m+1, ..., n}`. -/
  gR : Fin (n - m) → G
  /-- Encrypted private output polynomials `g_o^{o_j(s)}` for `j ∈ {m+1, ..., n}`. -/
  gO : Fin (n - m) → G
  /-- Alpha-shifted private left polynomials `g_l^{α_l l_j(s)}`. -/
  gAlphaL : Fin (n - m) → G
  /-- Alpha-shifted private right polynomials `g_r^{α_r r_j(s)}`. -/
  gAlphaR : Fin (n - m) → G
  /-- Alpha-shifted private output polynomials `g_o^{α_o o_j(s)}`. -/
  gAlphaO : Fin (n - m) → G
  /-- Combined β-consistency terms `g_l^{β l_j(s)} + g_r^{β r_j(s)} + g_o^{β o_j(s)}`. -/
  gBeta : Fin (n - m) → G

/-- Verification key generated during Trusted Setup (`main.tex:295–299`). -/
@[ext]
structure VerificationKey (G : Type*) (m : ℕ) where
  /-- Base generator `g^1`. -/
  gOne : G
  /-- Target evaluation `g_o^{t(s)}`. -/
  gOTarget : G
  /-- Encrypted public left polynomials `g_l^{l_i(s)}` for `i ∈ {0, ..., m}`. -/
  gLPub : Fin (m + 1) → G
  /-- Encrypted public right polynomials `g_r^{r_i(s)}` for `i ∈ {0, ..., m}`. -/
  gRPub : Fin (m + 1) → G
  /-- Encrypted public output polynomials `g_o^{o_i(s)}` for `i ∈ {0, ..., m}`. -/
  gOPub : Fin (m + 1) → G
  /-- Verification shift `g^{α_l}`. -/
  gAlphaL : G
  /-- Verification shift `g^{α_r}`. -/
  gAlphaR : G
  /-- Verification shift `g^{α_o}`. -/
  gAlphaO : G
  /-- Verification shift `g^γ`. -/
  gGamma : G
  /-- Verification shift `g^{γ β}`. -/
  gGammaBeta : G

/-- Trusted Setup algorithm (`main.tex:286–299`): generates the proving key and verification key
from the QAP and toxic waste. -/
noncomputable def setup {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) : ProvingKey G m n d × VerificationKey G m :=
  let gLGen : G := tw.ρ_l • B.gen
  let gRGen : G := tw.ρ_r • B.gen
  let gOGen : G := tw.ρ_o • B.gen
  let pk : ProvingKey G m n d := {
    gPowS := fun i ↦ tw.s ^ i.1 • B.gen
    gL := fun j ↦ (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s • gLGen
    gR := fun j ↦ (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s • gRGen
    gO := fun j ↦ (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s • gOGen
    gAlphaL := fun j ↦ (tw.α_l * (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gLGen
    gAlphaR := fun j ↦ (tw.α_r * (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gRGen
    gAlphaO := fun j ↦ (tw.α_o * (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gOGen
    gBeta := fun j ↦
      (tw.β * (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gLGen +
      (tw.β * (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gRGen +
      (tw.β * (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s) • gOGen
  }
  let vk : VerificationKey G m := {
    gOne := B.gen
    gOTarget := Q.targetPoly.eval tw.s • gOGen
    gLPub := fun i ↦
      (Q.leftPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩).eval tw.s • gLGen
    gRPub := fun i ↦
      (Q.rightPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩).eval tw.s • gRGen
    gOPub := fun i ↦
      (Q.outPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩).eval tw.s • gOGen
    gAlphaL := tw.α_l • B.gen
    gAlphaR := tw.α_r • B.gen
    gAlphaO := tw.α_o • B.gen
    gGamma := tw.γ • B.gen
    gGammaBeta := (tw.γ * tw.β) • B.gen
  }
  (pk, vk)

/-- Proof object `pro_i` (`main.tex:336–338`, using the consistent `g_r^{R_p(s)}` slot matching
Eqs. (25)–(27) rather than the typographical `g_o^{R_p(s)}` in Eq. (23)). -/
@[ext]
structure Proof (G : Type*) where
  /-- `g_l^{L_p(s)}` (`main.tex:320`). -/
  piL : G
  /-- `g_l^{L_p'(s)} = g_l^{α_l L_p(s)}` (`main.tex:324`). -/
  piL' : G
  /-- `g_r^{R_p(s)}` (`main.tex:326, 352`). -/
  piR : G
  /-- `g_r^{R_p'(s)} = g_r^{α_r R_p(s)}` (`main.tex:326`). -/
  piR' : G
  /-- `g_o^{O_p(s)}` (`main.tex:326`). -/
  piO : G
  /-- `g_o^{O_p'(s)} = g_o^{α_o O_p(s)}` (`main.tex:326`). -/
  piO' : G
  /-- `g^{Z(s)} = g_l^{β L_p(s)} + g_r^{β R_p(s)} + g_o^{β O_p(s)}` (`main.tex:330`). -/
  piZ : G
  /-- `g^{h(s)}` (`main.tex:337`). -/
  piH : G

/-- Proof generation algorithm (`main.tex:311–338`), computed strictly from the public proving key
`pk` and variable assignment `v` without access to the toxic waste. -/
noncomputable def prove {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {m n d : ℕ}
    (Q : QAP F m n d) (hm : m ≤ n) (pk : ProvingKey G m n d) (v : Fin (n + 1) → F) :
    Proof G where
  piL := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gL j
  piL' := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gAlphaL j
  piR := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gR j
  piR' := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gAlphaR j
  piO := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gO j
  piO' := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gAlphaO j
  piZ := ∑ j : Fin (n - m), QAP.witnessSlice hm v j • pk.gBeta j
  piH := ∑ i : Fin (d + 1), (Q.quotientPoly v).coeff i.1 • pk.gPowS i

/-- Verifier check Eq. (25) (`\label{varible polynomials restriction check}`,
`main.tex:350–354`). -/
def verifyRestriction {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m : ℕ}
    (vk : VerificationKey G m) (π : Proof G) : Prop :=
  B.pairing π.piL vk.gAlphaL = B.pairing π.piL' vk.gOne ∧
  B.pairing π.piR vk.gAlphaR = B.pairing π.piR' vk.gOne ∧
  B.pairing π.piO vk.gAlphaO = B.pairing π.piO' vk.gOne

/-- Verifier check Eq. (26) (`\label{variable values consistency check}`, `main.tex:355–357`). -/
def verifyConsistency {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m : ℕ}
    (vk : VerificationKey G m) (π : Proof G) : Prop :=
  B.pairing (π.piL + π.piR + π.piO) vk.gGammaBeta = B.pairing π.piZ vk.gGamma

/-- Public input polynomial evaluation `g_l^{L_v(s)}` computed by the verifier (`main.tex:363`). -/
def verifierLeft {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {m : ℕ}
    (vk : VerificationKey G m) (pub : Fin (m + 1) → F) : G :=
  ∑ i : Fin (m + 1), pub i • vk.gLPub i

/-- Public input polynomial evaluation `g_r^{R_v(s)}` computed by the verifier (`main.tex:363`). -/
def verifierRight {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {m : ℕ}
    (vk : VerificationKey G m) (pub : Fin (m + 1) → F) : G :=
  ∑ i : Fin (m + 1), pub i • vk.gRPub i

/-- Public input polynomial evaluation `g_o^{O_v(s)}` computed by the verifier (`main.tex:363`). -/
def verifierOut {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G] {m : ℕ}
    (vk : VerificationKey G m) (pub : Fin (m + 1) → F) : G :=
  ∑ i : Fin (m + 1), pub i • vk.gOPub i

/-- Verifier check Eq. (27) (`\label{valid operations check}`, `main.tex:359–363`). -/
def verifyValidOps {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m : ℕ}
    (vk : VerificationKey G m) (pub : Fin (m + 1) → F) (π : Proof G) : Prop :=
  B.pairing (verifierLeft vk pub + π.piL) (verifierRight vk pub + π.piR) =
    B.pairing vk.gOTarget π.piH + B.pairing (verifierOut vk pub + π.piO) vk.gOne

/-- Full cryptographic proof verification predicate (`main.tex:348–363`): conjunction of
Eqs. (25), (26), and (27). -/
def verify {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m : ℕ}
    (vk : VerificationKey G m) (pub : Fin (m + 1) → F) (π : Proof G) : Prop :=
  verifyRestriction B vk π ∧ verifyConsistency B vk π ∧ verifyValidOps B vk pub π

private theorem sum_smul_smul {F G ι : Type*} [CommRing F] [AddCommGroup G] [Module F G]
    [Fintype ι] (a b : ι → F) (c : F) (g : G) :
    (∑ i : ι, a i • (b i • (c • g))) = (c * ∑ i : ι, a i * b i) • g := by
  simp only [smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem sum_coeff_smul_pow {F G : Type*} [CommRing F] [AddCommGroup G] [Module F G]
    {d : ℕ} (p : F[X]) (hdeg : p.natDegree ≤ d) (s : F) (g : G) :
    (∑ i : Fin (d + 1), p.coeff i.1 • (s ^ i.1 • g)) = p.eval s • g := by
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * s ^ i) (d + 1)]
  exact (p.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) s).symm

private theorem verifierLeft_setup {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) :
    verifierLeft (setup B Q hm tw).2 pub =
      (tw.ρ_l * (Q.leftVerifier hm pub).eval tw.s) • B.gen := by
  simp only [verifierLeft, setup, Q.eval_leftVerifier]
  exact sum_smul_smul pub _ tw.ρ_l B.gen

private theorem verifierRight_setup {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) :
    verifierRight (setup B Q hm tw).2 pub =
      (tw.ρ_r * (Q.rightVerifier hm pub).eval tw.s) • B.gen := by
  simp only [verifierRight, setup, Q.eval_rightVerifier]
  exact sum_smul_smul pub _ tw.ρ_r B.gen

private theorem verifierOut_setup {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) :
    verifierOut (setup B Q hm tw).2 pub =
      (tw.ρ_o * (Q.outVerifier hm pub).eval tw.s) • B.gen := by
  simp only [verifierOut, setup, Q.eval_outVerifier]
  exact sum_smul_smul pub _ tw.ρ_o B.gen

/-- Closed-form exponent evaluation of `prove` on the CRS generated by `setup`
(`main.tex:319–333`): confirms that computing purely from the proving key yields the exact
exponent evaluations in Eqs. (20)–(22). -/
theorem prove_setup_eq {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (v : Fin (n + 1) → F)
    (hdeg : (Q.quotientPoly v).natDegree ≤ d) :
    prove Q hm (setup B Q hm tw).1 v =
      { piL := (tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piL' := (tw.α_l * tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piR := (tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piR' := (tw.α_r * tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piO := (tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piO' := (tw.α_o * tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
        piZ := (tw.β * (tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s +
            tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s +
            tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s)) • B.gen
        piH := (Q.quotientPoly v).eval tw.s • B.gen } := by
  ext
  · simp only [prove, setup, Q.eval_leftProver]
    exact sum_smul_smul (QAP.witnessSlice hm v) _ tw.ρ_l B.gen
  · simp only [prove, setup, Q.eval_leftProver, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp only [prove, setup, Q.eval_rightProver]
    exact sum_smul_smul (QAP.witnessSlice hm v) _ tw.ρ_r B.gen
  · simp only [prove, setup, Q.eval_rightProver, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp only [prove, setup, Q.eval_outProver]
    exact sum_smul_smul (QAP.witnessSlice hm v) _ tw.ρ_o B.gen
  · simp only [prove, setup, Q.eval_outProver, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp only [prove, setup, Q.eval_leftProver, Q.eval_rightProver, Q.eval_outProver,
      smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ← add_smul,
      mul_add, Finset.mul_sum]
    congr 1
    have h1 : (∑ j : Fin (n - m), QAP.witnessSlice hm v j *
        (tw.β * (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s * tw.ρ_l)) =
        ∑ j : Fin (n - m), tw.β * (tw.ρ_l * (QAP.witnessSlice hm v j *
          (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j : Fin (n - m), QAP.witnessSlice hm v j *
        (tw.β * (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s * tw.ρ_r)) =
        ∑ j : Fin (n - m), tw.β * (tw.ρ_r * (QAP.witnessSlice hm v j *
          (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ j : Fin (n - m), QAP.witnessSlice hm v j *
        (tw.β * (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s * tw.ρ_o)) =
        ∑ j : Fin (n - m), tw.β * (tw.ρ_o * (QAP.witnessSlice hm v j *
          (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval tw.s)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3]
  · simp only [prove, setup]
    exact sum_coeff_smul_pow (Q.quotientPoly v) hdeg tw.s B.gen

/-- **Scalar Characterization of Verification (Eqs. (25)–(27), `main.tex:350–363`)**:
For any proof whose group elements are represented as scalar multiples of `B.gen`, verification
holds if and only if the five corresponding field identities hold over `F`. -/
theorem verify_iff_scalar_eqs {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F)
    (aL aL' aR aR' aO aO' aZ aH : F) :
    verify B (setup B Q hm tw).2 pub
        ⟨aL • B.gen, aL' • B.gen, aR • B.gen, aR' • B.gen,
         aO • B.gen, aO' • B.gen, aZ • B.gen, aH • B.gen⟩ ↔
      (aL * tw.α_l = aL' ∧ aR * tw.α_r = aR' ∧ aO * tw.α_o = aO') ∧
      (aL + aR + aO) * (tw.γ * tw.β) = aZ * tw.γ ∧
      (tw.ρ_l * (Q.leftVerifier hm pub).eval tw.s + aL) *
        (tw.ρ_r * (Q.rightVerifier hm pub).eval tw.s + aR) =
        Q.targetPoly.eval tw.s * tw.ρ_o * aH +
          (tw.ρ_o * (Q.outVerifier hm pub).eval tw.s + aO) := by
  rw [verify, verifyRestriction, verifyConsistency, verifyValidOps,
    verifierLeft_setup, verifierRight_setup, verifierOut_setup]
  simp only [setup, ← add_smul, smul_smul, B.pairing_smul_smul, B.pairing_smul_gen]
  have h1 : (aL * tw.α_l) • B.pairing B.gen B.gen = aL' • B.pairing B.gen B.gen ↔
      aL * tw.α_l = aL' := ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩
  have h2 : (aR * tw.α_r) • B.pairing B.gen B.gen = aR' • B.pairing B.gen B.gen ↔
      aR * tw.α_r = aR' := ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩
  have h3 : (aO * tw.α_o) • B.pairing B.gen B.gen = aO' • B.pairing B.gen B.gen ↔
      aO * tw.α_o = aO' := ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩
  have h4 : ((aL + aR + aO) * (tw.γ * tw.β)) • B.pairing B.gen B.gen =
      (aZ * tw.γ) • B.pairing B.gen B.gen ↔ (aL + aR + aO) * (tw.γ * tw.β) = aZ * tw.γ :=
    ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩
  have h5 : ((tw.ρ_l * (Q.leftVerifier hm pub).eval tw.s + aL) *
        (tw.ρ_r * (Q.rightVerifier hm pub).eval tw.s + aR)) • B.pairing B.gen B.gen =
      (Q.targetPoly.eval tw.s * tw.ρ_o * aH +
        (tw.ρ_o * (Q.outVerifier hm pub).eval tw.s + aO)) • B.pairing B.gen B.gen ↔
      (tw.ρ_l * (Q.leftVerifier hm pub).eval tw.s + aL) *
        (tw.ρ_r * (Q.rightVerifier hm pub).eval tw.s + aR) =
        Q.targetPoly.eval tw.s * tw.ρ_o * aH +
          (tw.ρ_o * (Q.outVerifier hm pub).eval tw.s + aO) :=
    ⟨B.smul_pairing_gen_inj, fun h ↦ by rw [h]⟩
  rw [h1, h2, h3, h4, h5]

/-- **Completeness of the zk-PoL Pinocchio Protocol (Eqs. (25)–(27), `main.tex:348–363`)**:
For any QAP witness `v` satisfying `Q.Satisfies v` whose quotient polynomial has degree `≤ d`,
the proof computed purely from the proving key `(setup B Q hm tw).1` passes all three pairing
checks (25), (26), and (27). -/
theorem zkPoL_pinocchio_complete {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) {v : Fin (n + 1) → F} (hv : Q.Satisfies v)
    (hdeg : (Q.quotientPoly v).natDegree ≤ d) :
    verify B (setup B Q hm tw).2 (QAP.publicSlice hm v)
      (prove Q hm (setup B Q hm tw).1 v) := by
  rw [prove_setup_eq B Q hm tw v hdeg, verify_iff_scalar_eqs]
  have hL : (Q.leftAssignment v).eval tw.s =
      (Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.leftAssignment_eq_add hm v, eval_add]
  have hR : (Q.rightAssignment v).eval tw.s =
      (Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.rightAssignment_eq_add hm v, eval_add]
  have hO : (Q.outAssignment v).eval tw.s =
      (Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.outAssignment_eq_add hm v, eval_add]
  have hmul : Q.targetPoly.eval tw.s * (Q.quotientPoly v).eval tw.s =
      (Q.leftAssignment v).eval tw.s * (Q.rightAssignment v).eval tw.s -
        (Q.outAssignment v).eval tw.s := by
    have hp := congr_arg (Polynomial.eval tw.s) (Q.targetPoly_mul_quotientPoly hv)
    rwa [eval_mul, Q.eval_residualPoly] at hp
  refine ⟨⟨by ring, by ring, by ring⟩, by ring, ?_⟩
  simp only [ToxicWaste.ρ_o]
  have hprod : (tw.ρ_l * (Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s) *
      (tw.ρ_r * (Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) =
      tw.ρ_l * tw.ρ_r * ((Q.leftAssignment v).eval tw.s * (Q.rightAssignment v).eval tw.s) := by
    rw [hL, hR]; ring
  rw [hprod]
  have hrhs : Q.targetPoly.eval tw.s * (tw.ρ_l * tw.ρ_r) * (Q.quotientPoly v).eval tw.s +
      (tw.ρ_l * tw.ρ_r * (Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        tw.ρ_l * tw.ρ_r * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s) =
      tw.ρ_l * tw.ρ_r * (Q.targetPoly.eval tw.s * (Q.quotientPoly v).eval tw.s +
        (Q.outAssignment v).eval tw.s) := by
    rw [hO]; ring
  rw [hrhs, hmul]
  ring

/-! ### Toxic Waste Forgery (`main.tex:301`) -/

/-- Forgery algorithm using toxic waste (`main.tex:301`): sets all private prover polynomials to
`0` and computes `h = (L_v(s) R_v(s) - O_v(s)) / t(s)` directly using the trapdoor `s`. -/
noncomputable def forgeWithToxicWaste {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) : Proof G where
  piL := (0 : F) • B.gen
  piL' := (0 : F) • B.gen
  piR := (0 : F) • B.gen
  piR' := (0 : F) • B.gen
  piO := (0 : F) • B.gen
  piO' := (0 : F) • B.gen
  piZ := (0 : F) • B.gen
  piH := (((Q.leftVerifier hm pub).eval tw.s * (Q.rightVerifier hm pub).eval tw.s -
      (Q.outVerifier hm pub).eval tw.s) / Q.targetPoly.eval tw.s) • B.gen

/-- **Toxic Waste Forgery Theorem (`main.tex:301`)**:
"Any adversary with these randoms has the ability to falsify a false proof to cheat the server."
Whenever `t(s) ≠ 0`, `forgeWithToxicWaste` produces a valid accepting proof for *any* public
input `pub`, regardless of whether any satisfying witness exists. -/
theorem toxicWaste_forgery {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (ht : Q.targetPoly.eval tw.s ≠ 0)
    (pub : Fin (m + 1) → F) :
    verify B (setup B Q hm tw).2 pub (forgeWithToxicWaste B Q hm tw pub) := by
  unfold forgeWithToxicWaste
  rw [verify_iff_scalar_eqs]
  refine ⟨⟨by ring, by ring, by ring⟩, by ring, ?_⟩
  simp only [ToxicWaste.ρ_o, add_zero]
  field_simp [ht]
  ring

/-! ### Source Discrepancy Witness for Eq. (23) (`main.tex:337` vs `main.tex:352`) -/

/-- Literal Eq. (23) proof (`main.tex:337`), placing `g_o^{R_p(s)}` in the `piR` slot instead of
`g_r^{R_p(s)}`. -/
noncomputable def literalEq23Proof {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (v : Fin (n + 1) → F) : Proof G where
  piL := (tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piL' := (tw.α_l * tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piR := (tw.ρ_o * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piR' := (tw.α_r * tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piO := (tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piO' := (tw.α_o * tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s) • B.gen
  piZ := (tw.β * (tw.ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s +
      tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s +
      tw.ρ_o * (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s)) • B.gen
  piH := (Q.quotientPoly v).eval tw.s • B.gen

/-- **Formalization Note Witness (Eq. (23) Typo, `main.tex:337` vs `main.tex:352`)**:
Putting `g_o^{R_p(s)}` (with base `g_o = g^{ρ_l ρ_r}`) in the `piR` slot as printed in Eq. (23)
causes Eq. (25)'s second check `e(piR, g^{α_r}) = e(piR', g)` to fail whenever `ρ_l ≠ 1`,
`ρ_r ≠ 0`, `α_r ≠ 0`, and `R_p(s) ≠ 0`. -/
theorem eq23_literal_typo_fails_restriction {F G GT : Type*} [Field F] [AddCommGroup G]
    [Module F G] [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ}
    (Q : QAP F m n d) (hm : m ≤ n) (tw : ToxicWaste F) (v : Fin (n + 1) → F)
    (hρl : tw.ρ_l ≠ 1) (hρr : tw.ρ_r ≠ 0) (hαr : tw.α_r ≠ 0)
    (hRp : (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s ≠ 0) :
    ¬ verifyRestriction B (setup B Q hm tw).2 (literalEq23Proof B Q hm tw v) := by
  intro h
  have h2 := h.2.1
  simp only [literalEq23Proof, setup, ToxicWaste.ρ_o, B.pairing_smul_smul, B.pairing_smul_gen] at h2
  have hsc := B.smul_pairing_gen_inj h2
  have hfac : (tw.ρ_l - 1) * (tw.ρ_r * tw.α_r *
      (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s) = 0 := by
    calc (tw.ρ_l - 1) * (tw.ρ_r * tw.α_r *
            (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s)
        = tw.ρ_l * tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s * tw.α_r -
            tw.α_r * tw.ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s := by ring
      _ = 0 := sub_eq_zero.mpr hsc
  rcases mul_eq_zero.mp hfac with h1 | hrest
  · exact hρl (sub_eq_zero.mp h1)
  · rcases mul_eq_zero.mp hrest with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact hρr h1'
      · exact hαr h2'
    · exact hRp h3

/-! ### Algebraic Group Model / Schwartz–Zippel Soundness (Section IV.A.2) -/

/-- Multivariate consistency polynomial in trapdoor variables `(ρ_l, ρ_r, β, γ)` (`Fin 4`)
for an algebraic prover whose `piL, piR, piO, piZ` use linear-combination evaluations
`L_c, R_c, O_c` and `L_z, R_z, O_z` at `s`.
Variable indices: `0 ↦ ρ_l`, `1 ↦ ρ_r`, `2 ↦ β`, `3 ↦ γ`. -/
noncomputable def consistencyTrapdoorPoly {F : Type*} [CommRing F]
    (δL δR δO : F) : MvPolynomial (Fin 4) F :=
  (MvPolynomial.C δL * MvPolynomial.X 0 + MvPolynomial.C δR * MvPolynomial.X 1 +
    MvPolynomial.C δO * (MvPolynomial.X 0 * MvPolynomial.X 1)) *
      (MvPolynomial.X 2 * MvPolynomial.X 3)

/-- Evaluation of `consistencyTrapdoorPoly` at `(ρ_l, ρ_r, β, γ)`. -/
theorem eval_consistencyTrapdoorPoly {F : Type*} [CommRing F] (δL δR δO : F)
    (ρ_l ρ_r β γ : F) :
    MvPolynomial.eval ![ρ_l, ρ_r, β, γ] (consistencyTrapdoorPoly δL δR δO) =
      (δL * ρ_l + δR * ρ_r + δO * (ρ_l * ρ_r)) * (β * γ) := by
  simp [consistencyTrapdoorPoly]

/-- Total degree bound: `consistencyTrapdoorPoly δL δR δO` has total degree at most `4`. -/
theorem totalDegree_consistencyTrapdoorPoly_le {F : Type*} [CommRing F] [Nontrivial F]
    (δL δR δO : F) :
    (consistencyTrapdoorPoly δL δR δO).totalDegree ≤ 4 := by
  unfold consistencyTrapdoorPoly
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hleft : (MvPolynomial.C δL * MvPolynomial.X (0 : Fin 4) +
      MvPolynomial.C δR * MvPolynomial.X 1 +
      MvPolynomial.C δO * (MvPolynomial.X 0 * MvPolynomial.X 1)).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; decide)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; decide)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
  have hright : (MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 : MvPolynomial (Fin 4) F).totalDegree
      ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
  omega

/-- Over a field, `consistencyTrapdoorPoly δL δR δO = 0` iff `δL = 0 ∧ δR = 0 ∧ δO = 0`. -/
theorem consistencyTrapdoorPoly_eq_zero_iff {F : Type*} [Field F] (δL δR δO : F) :
    consistencyTrapdoorPoly δL δR δO = 0 ↔ δL = 0 ∧ δR = 0 ∧ δO = 0 := by
  constructor
  · intro h
    have h1 := congr_arg (MvPolynomial.eval ![1, 0, 1, 1]) h
    have h2 := congr_arg (MvPolynomial.eval ![0, 1, 1, 1]) h
    have h3 := congr_arg (MvPolynomial.eval ![1, 1, 1, 1]) h
    simp only [eval_consistencyTrapdoorPoly, map_zero, mul_one, mul_zero, add_zero, zero_add]
      at h1 h2 h3
    rw [h1, h2, zero_add, zero_add] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [consistencyTrapdoorPoly]

/-- **Algebraic Group Model Variable-Consistency Soundness (Eq. (26), `main.tex:355–357`)**:
Suppose an algebraic prover forms `piL, piR, piO, piZ` from proving-key linear combinations
evaluating at `s` to `L_c, R_c, O_c` (for `piL, piR, piO`) and `L_z, R_z, O_z` (for `piZ`).
If the witness assignments are inconsistent (`L_c ≠ L_z ∨ R_c ≠ R_z ∨ O_c ≠ O_z`), then over a
finite field `F`, the trapdoor tuples `(ρ_l, ρ_r, β, γ) ∈ F^4` for which Eq. (26) passes satisfy
`#{passing} * |F| ≤ 4 * |F|^4` (soundness error at most `4 / |F|`), proved via multivariate
Schwartz–Zippel (`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`). -/
theorem agm_consistency_soundness_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (L_c R_c O_c L_z R_z O_z : F)
    (hinc : L_c ≠ L_z ∨ R_c ≠ R_z ∨ O_c ≠ O_z) :
    (Finset.univ.filter fun x : Fin 4 → F ↦
        (x 0 * L_c + x 1 * R_c + (x 0 * x 1) * O_c) * (x 3 * x 2) =
          (x 2 * (x 0 * L_z + x 1 * R_z + (x 0 * x 1) * O_z)) * x 3).card *
      Fintype.card F ≤ 4 * Fintype.card F ^ 4 := by
  have hne : consistencyTrapdoorPoly (L_c - L_z) (R_c - R_z) (O_c - O_z) ≠ 0 := by
    intro hzero
    obtain ⟨hL, hR, hO⟩ := (consistencyTrapdoorPoly_eq_zero_iff _ _ _).mp hzero
    rcases hinc with h | h | h
    · exact h (sub_eq_zero.mp hL)
    · exact h (sub_eq_zero.mp hR)
    · exact h (sub_eq_zero.mp hO)
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hne
    (totalDegree_consistencyTrapdoorPoly_le (L_c - L_z) (R_c - R_z) (O_c - O_z))
  convert hsz using 2
  refine congr_arg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
  have heval : MvPolynomial.eval x (consistencyTrapdoorPoly (L_c - L_z) (R_c - R_z) (O_c - O_z)) =
      (x 0 * L_c + x 1 * R_c + (x 0 * x 1) * O_c) * (x 3 * x 2) -
        (x 2 * (x 0 * L_z + x 1 * R_z + (x 0 * x 1) * O_z)) * x 3 := by
    simp only [consistencyTrapdoorPoly, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  rw [heval, sub_eq_zero]

/-- **Algebraic Group Model Valid-Operations Soundness (Eq. (27), `main.tex:359–363`)**:
For any extracted consistent assignment `v` with `v 0 = 1` and polynomial `h : F[X]`, if
`¬ Q.Satisfies v` (so `t ∤ L R - O`), then for any nonzero trapdoors `ρ_l ≠ 0` and `ρ_r ≠ 0`,
the probability over a uniformly random `s ∈ F` that Eq. (27) passes is at most
`max (deg (L R - O)) (deg (t h)) / |F|`. -/
theorem agm_validOps_soundness_bound {F G GT : Type*} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT)
    {m n d : ℕ} (Q : QAP F m n d) (hm : m ≤ n) (ρ_l ρ_r α_l α_r α_o β γ : F)
    (hρl : ρ_l ≠ 0) (hρr : ρ_r ≠ 0)
    (v : Fin (n + 1) → F) (hv0 : v 0 = 1) (hunsat : ¬ Q.Satisfies v) (h : F[X]) :
    (Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
        {s : F |
          let tw : ToxicWaste F := ⟨s, ρ_l, ρ_r, α_l, α_r, α_o, β, γ⟩
          verifyValidOps B (setup B Q hm tw).2 (QAP.publicSlice hm v)
            ⟨(ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (α_l * ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (α_r * ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (ρ_l * ρ_r * (Q.outProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (α_o * ρ_l * ρ_r * (Q.outProver hm (QAP.witnessSlice hm v)).eval s) • B.gen,
             (0 : F) • B.gen,
             h.eval s • B.gen⟩} ≤
      ((max (Q.residualPoly v).natDegree (Q.targetPoly * h).natDegree : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  have hne : Q.residualPoly v ≠ Q.targetPoly * h :=
    fun heq ↦ hunsat ((Q.satisfies_iff v).mpr ⟨hv0, ⟨h, heq⟩⟩)
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne
    (le_max_left _ _) (le_max_right _ _) fun s hs ↦ ?_
  rw [Set.mem_ofPred_eq] at hs
  dsimp only at hs
  rw [verifyValidOps, verifierLeft_setup, verifierRight_setup, verifierOut_setup] at hs
  simp only [setup, ToxicWaste.ρ_o, ← add_smul, smul_smul, B.pairing_smul_smul,
    B.pairing_smul_gen, ← add_smul] at hs
  have hsc := B.smul_pairing_gen_inj hs
  have hL : (Q.leftAssignment v).eval s =
      (Q.leftVerifier hm (QAP.publicSlice hm v)).eval s +
        (Q.leftProver hm (QAP.witnessSlice hm v)).eval s := by
    rw [Q.leftAssignment_eq_add hm v, eval_add]
  have hR : (Q.rightAssignment v).eval s =
      (Q.rightVerifier hm (QAP.publicSlice hm v)).eval s +
        (Q.rightProver hm (QAP.witnessSlice hm v)).eval s := by
    rw [Q.rightAssignment_eq_add hm v, eval_add]
  have hO : (Q.outAssignment v).eval s =
      (Q.outVerifier hm (QAP.publicSlice hm v)).eval s +
        (Q.outProver hm (QAP.witnessSlice hm v)).eval s := by
    rw [Q.outAssignment_eq_add hm v, eval_add]
  have hmul : (ρ_l * ρ_r) * (Q.residualPoly v).eval s =
      (ρ_l * ρ_r) * (Q.targetPoly * h).eval s := by
    rw [Q.eval_residualPoly, eval_mul, hL, hR, hO]
    calc (ρ_l * ρ_r) * (((Q.leftVerifier hm (QAP.publicSlice hm v)).eval s +
            (Q.leftProver hm (QAP.witnessSlice hm v)).eval s) *
          ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval s +
            (Q.rightProver hm (QAP.witnessSlice hm v)).eval s) -
          ((Q.outVerifier hm (QAP.publicSlice hm v)).eval s +
            (Q.outProver hm (QAP.witnessSlice hm v)).eval s))
        = (ρ_l * (Q.leftVerifier hm (QAP.publicSlice hm v)).eval s +
            ρ_l * (Q.leftProver hm (QAP.witnessSlice hm v)).eval s) *
          (ρ_r * (Q.rightVerifier hm (QAP.publicSlice hm v)).eval s +
            ρ_r * (Q.rightProver hm (QAP.witnessSlice hm v)).eval s) -
          (ρ_l * ρ_r * (Q.outVerifier hm (QAP.publicSlice hm v)).eval s +
            ρ_l * ρ_r * (Q.outProver hm (QAP.witnessSlice hm v)).eval s) := by ring
      _ = Q.targetPoly.eval s * (ρ_l * ρ_r) * h.eval s := by rw [hsc]; ring
      _ = (ρ_l * ρ_r) * (Q.targetPoly.eval s * h.eval s) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hρl hρr) hmul

/-! ### Blinded Pinocchio Repair and Exact Perfect Zero-Knowledge -/

/-- Randomized Pinocchio proof with random blinding shifts `(δ_l, δ_r, δ_o)` (Parno et al. 2013),
repairing the unblinded determinism of Eqs. (20)–(23) (`main.tex:319–338`) while keeping the
exact same verification equations (25)–(27). -/
noncomputable def blindedProve {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (v : Fin (n + 1) → F) (δ_l δ_r δ_o : F) : Proof G :=
  let lp := (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s + δ_l * Q.targetPoly.eval tw.s
  let rp := (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s + δ_r * Q.targetPoly.eval tw.s
  let op := (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s + δ_o * Q.targetPoly.eval tw.s
  let hval := (Q.quotientPoly v).eval tw.s +
    δ_l * (Q.rightAssignment v).eval tw.s + δ_r * (Q.leftAssignment v).eval tw.s +
    δ_l * δ_r * Q.targetPoly.eval tw.s - δ_o
  { piL := (tw.ρ_l * lp) • B.gen
    piL' := (tw.α_l * tw.ρ_l * lp) • B.gen
    piR := (tw.ρ_r * rp) • B.gen
    piR' := (tw.α_r * tw.ρ_r * rp) • B.gen
    piO := (tw.ρ_o * op) • B.gen
    piO' := (tw.α_o * tw.ρ_o * op) • B.gen
    piZ := (tw.β * (tw.ρ_l * lp + tw.ρ_r * rp + tw.ρ_o * op)) • B.gen
    piH := hval • B.gen }

/-- Witness-free zero-knowledge simulator using toxic waste `tw` and random field values
`(r_l, r_r, r_o)` (no access to the private witness `v_{m+1..n}`). -/
noncomputable def simulateProof {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) (r_l r_r r_o : F) : Proof G :=
  let hval := (((Q.leftVerifier hm pub).eval tw.s + r_l) *
      ((Q.rightVerifier hm pub).eval tw.s + r_r) -
      ((Q.outVerifier hm pub).eval tw.s + r_o)) / Q.targetPoly.eval tw.s
  { piL := (tw.ρ_l * r_l) • B.gen
    piL' := (tw.α_l * tw.ρ_l * r_l) • B.gen
    piR := (tw.ρ_r * r_r) • B.gen
    piR' := (tw.α_r * tw.ρ_r * r_r) • B.gen
    piO := (tw.ρ_o * r_o) • B.gen
    piO' := (tw.α_o * tw.ρ_o * r_o) • B.gen
    piZ := (tw.β * (tw.ρ_l * r_l + tw.ρ_r * r_r + tw.ρ_o * r_o)) • B.gen
    piH := hval • B.gen }

/-- **Completeness of Blinded Pinocchio Repair**: For any satisfying witness `v` and any
blinding shifts `(δ_l, δ_r, δ_o)`, `blindedProve` passes all three verification checks
(25), (26), and (27). -/
theorem blindedProve_complete {F G GT : Type*} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d)
    (hm : m ≤ n) (tw : ToxicWaste F) {v : Fin (n + 1) → F} (hv : Q.Satisfies v)
    (δ_l δ_r δ_o : F) :
    verify B (setup B Q hm tw).2 (QAP.publicSlice hm v)
      (blindedProve B Q hm tw v δ_l δ_r δ_o) := by
  unfold blindedProve
  rw [verify_iff_scalar_eqs]
  have hL : (Q.leftAssignment v).eval tw.s =
      (Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.leftAssignment_eq_add hm v, eval_add]
  have hR : (Q.rightAssignment v).eval tw.s =
      (Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.rightAssignment_eq_add hm v, eval_add]
  have hO : (Q.outAssignment v).eval tw.s =
      (Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s +
        (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s := by
    rw [Q.outAssignment_eq_add hm v, eval_add]
  have hmul : Q.targetPoly.eval tw.s * (Q.quotientPoly v).eval tw.s =
      (Q.leftAssignment v).eval tw.s * (Q.rightAssignment v).eval tw.s -
        (Q.outAssignment v).eval tw.s := by
    have hp := congr_arg (Polynomial.eval tw.s) (Q.targetPoly_mul_quotientPoly hv)
    rwa [eval_mul, Q.eval_residualPoly] at hp
  refine ⟨⟨by ring, by ring, by ring⟩, by ring, ?_⟩
  simp only [ToxicWaste.ρ_o]
  set Lv := (Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s
  set Rv := (Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s
  set Ov := (Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s
  set Lp := (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s
  set Rp := (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s
  set Op := (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s
  set ts := Q.targetPoly.eval tw.s
  set hs := (Q.quotientPoly v).eval tw.s
  have hmul' : ts * hs = (Lv + Lp) * (Rv + Rp) - (Ov + Op) := by
    rw [← hL, ← hR, ← hO]; exact hmul
  rw [hL, hR]
  calc (tw.ρ_l * Lv + tw.ρ_l * (Lp + δ_l * ts)) * (tw.ρ_r * Rv + tw.ρ_r * (Rp + δ_r * ts))
      = tw.ρ_l * tw.ρ_r * (((Lv + Lp) * (Rv + Rp) - (Ov + Op)) +
          ts * (δ_l * (Rv + Rp) + δ_r * (Lv + Lp) + δ_l * δ_r * ts - δ_o) +
          (Ov + Op + δ_o * ts)) := by ring
    _ = tw.ρ_l * tw.ρ_r * (ts * hs +
          ts * (δ_l * (Rv + Rp) + δ_r * (Lv + Lp) + δ_l * δ_r * ts - δ_o) +
          (Ov + Op + δ_o * ts)) := by rw [hmul']
    _ = ts * (tw.ρ_l * tw.ρ_r) * (hs + δ_l * (Rv + Rp) + δ_r * (Lv + Lp) + δ_l * δ_r * ts - δ_o) +
          (tw.ρ_l * tw.ρ_r * Ov + tw.ρ_l * tw.ρ_r * (Op + δ_o * ts)) := by ring

/-- Real proof distribution of the blinded Pinocchio prover over uniform `(δ_l, δ_r, δ_o) ∈ F³`. -/
noncomputable def blindedProveDist {F G GT : Type*} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT)
    {m n d : ℕ} (Q : QAP F m n d) (hm : m ≤ n) (tw : ToxicWaste F) (v : Fin (n + 1) → F) :
    PMF (Proof G) :=
  (Cslib.Probability.PMF.uniformOfFintype (F × F × F)).map fun δ ↦
    blindedProve B Q hm tw v δ.1 δ.2.1 δ.2.2

/-- Witness-free simulated proof distribution over uniform `(r_l, r_r, r_o) ∈ F³`. -/
noncomputable def simulateProofDist {F G GT : Type*} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT)
    {m n d : ℕ} (Q : QAP F m n d) (hm : m ≤ n) (tw : ToxicWaste F) (pub : Fin (m + 1) → F) :
    PMF (Proof G) :=
  (Cslib.Probability.PMF.uniformOfFintype (F × F × F)).map fun r ↦
    simulateProof B Q hm tw pub r.1 r.2.1 r.2.2

/-- **Exact Perfect Zero-Knowledge of the Blinded Pinocchio Repair**:
Over any finite field `F`, whenever `Q.Satisfies v` and `t(s) ≠ 0`, the real blinded proof
distribution `blindedProveDist` is *identically equal* as a `PMF` to the witness-free simulator
distribution `simulateProofDist`. -/
theorem blindedProve_perfect_zk {F G GT : Type*} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT] (B : BilinearGroup F G GT)
    {m n d : ℕ} (Q : QAP F m n d) (hm : m ≤ n) (tw : ToxicWaste F)
    (ht : Q.targetPoly.eval tw.s ≠ 0) {v : Fin (n + 1) → F} (hv : Q.Satisfies v) :
    blindedProveDist B Q hm tw v = simulateProofDist B Q hm tw (QAP.publicSlice hm v) := by
  set Lp := (Q.leftProver hm (QAP.witnessSlice hm v)).eval tw.s
  set Rp := (Q.rightProver hm (QAP.witnessSlice hm v)).eval tw.s
  set Op := (Q.outProver hm (QAP.witnessSlice hm v)).eval tw.s
  set ts := Q.targetPoly.eval tw.s
  let affineShift (a : F) : F ≃ F :=
    { toFun := fun δ ↦ a + δ * ts
      invFun := fun r ↦ (r - a) / ts
      left_inv := fun δ ↦ by field_simp [ht]; ring
      right_inv := fun r ↦ by field_simp [ht]; ring }
  let e : (F × F × F) ≃ (F × F × F) :=
    Equiv.prodCongr (affineShift Lp) (Equiv.prodCongr (affineShift Rp) (affineShift Op))
  have hpoint : ∀ δ : F × F × F,
      blindedProve B Q hm tw v δ.1 δ.2.1 δ.2.2 =
        simulateProof B Q hm tw (QAP.publicSlice hm v) (e δ).1 (e δ).2.1 (e δ).2.2 := by
    intro ⟨δ_l, δ_r, δ_o⟩
    have hL : (Q.leftAssignment v).eval tw.s =
        (Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp := by
      rw [Q.leftAssignment_eq_add hm v, eval_add]
    have hR : (Q.rightAssignment v).eval tw.s =
        (Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp := by
      rw [Q.rightAssignment_eq_add hm v, eval_add]
    have hO : (Q.outAssignment v).eval tw.s =
        (Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s + Op := by
      rw [Q.outAssignment_eq_add hm v, eval_add]
    have hmul : ts * (Q.quotientPoly v).eval tw.s =
        ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp) *
          ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp) -
        ((Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s + Op) := by
      have hp := congr_arg (Polynomial.eval tw.s) (Q.targetPoly_mul_quotientPoly hv)
      rw [eval_mul, Q.eval_residualPoly, hL, hR, hO] at hp
      exact hp
    ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [blindedProve, simulateProof, e, Equiv.prodCongr_apply, Prod.map_apply,
        affineShift, Equiv.coe_fn_mk]
      congr 1
      rw [hL, hR]
      apply (eq_div_iff ht).mpr
      calc ((Q.quotientPoly v).eval tw.s +
              δ_l * ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp) +
              δ_r * ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp) +
              δ_l * δ_r * ts - δ_o) * ts
          = ts * (Q.quotientPoly v).eval tw.s +
              (δ_l * ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp) +
               δ_r * ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp) +
               δ_l * δ_r * ts - δ_o) * ts := by ring
        _ = ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp) *
              ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp) -
            ((Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s + Op) +
              (δ_l * ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + Rp) +
               δ_r * ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + Lp) +
               δ_l * δ_r * ts - δ_o) * ts := by rw [hmul]
        _ = ((Q.leftVerifier hm (QAP.publicSlice hm v)).eval tw.s + (Lp + δ_l * ts)) *
              ((Q.rightVerifier hm (QAP.publicSlice hm v)).eval tw.s + (Rp + δ_r * ts)) -
            ((Q.outVerifier hm (QAP.publicSlice hm v)).eval tw.s + (Op + δ_o * ts)) := by ring
  unfold blindedProveDist simulateProofDist
  have hfun : (fun δ : F × F × F ↦ blindedProve B Q hm tw v δ.1 δ.2.1 δ.2.2) =
      (fun r : F × F × F ↦ simulateProof B Q hm tw (QAP.publicSlice hm v) r.1 r.2.1 r.2.2) ∘ e :=
    funext hpoint
  rw [hfun, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-! ### Non-degenerate Concrete Witnesses and Discrepancy Examples over `ZMod 7` -/

/-- Non-degenerate toxic waste tuple over `ZMod 7` with `s = 3` (off the gate set `{1, 2}`),
`ρ_l = 2 ≠ 1`, `ρ_r = 3`, `α_l = 4`, `α_r = 5`, `α_o = 6`, `β = 2`, `γ = 3`. -/
@[expose]
def sampleToxicWaste : ToxicWaste (ZMod 7) where
  s := 3
  ρ_l := 2
  ρ_r := 3
  α_l := 4
  α_r := 5
  α_o := 6
  β := 2
  γ := 3

/-- At `s = 3`, `sampleQAP.targetPoly.eval 3 = (3 - 1)(3 - 2) = 2 ≠ 0` in `ZMod 7`. -/
theorem sampleQAP_eval_targetPoly_ne_zero :
    sampleQAP.targetPoly.eval sampleToxicWaste.s ≠ 0 :=
  sampleQAP_eval_targetPoly_three_ne_zero

section ConcreteZMod7Witnesses

/-- Named local primality witness for `ZMod 7` field operations in concrete witnesses. -/
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete field bilinear group on `ZMod 7`. -/
@[expose]
def sampleBilinearGroup : BilinearGroup (ZMod 7) (ZMod 7) (ZMod 7) :=
  BilinearGroup.fieldBilinearGroup (ZMod 7)

/-- Concrete non-degenerate Pinocchio completeness witness over `ZMod 7`. -/
theorem samplePinocchio_complete :
    verify sampleBilinearGroup (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).2
      (QAP.publicSlice (by decide) sampleWitness)
      (prove sampleQAP (by decide)
        (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).1 sampleWitness) := by
  have hdeg : (sampleQAP.quotientPoly sampleWitness).natDegree ≤ 2 :=
    sampleQAP.natDegree_quotientPoly_le sampleQAP_degree_bounds.1
      sampleQAP_degree_bounds.2.1 sampleQAP_degree_bounds.2.2
  exact zkPoL_pinocchio_complete sampleBilinearGroup
    sampleQAP (by decide) sampleToxicWaste sampleQAP_satisfies hdeg

/-- Concrete counterexample to literal Eq. (23) (`main.tex:337`): placing `g_o^{R_p(s)}` in the
`piR` slot fails Eq. (25) on `sampleQAP`, `sampleWitness`, and `sampleToxicWaste`. -/
theorem eq23_literal_typo_counterexample :
    ¬ verifyRestriction sampleBilinearGroup
      (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).2
      (literalEq23Proof sampleBilinearGroup sampleQAP (by decide)
        sampleToxicWaste sampleWitness) :=
  eq23_literal_typo_fails_restriction sampleBilinearGroup
    sampleQAP (by decide) sampleToxicWaste sampleWitness
    (by decide) (by decide) (by decide) sampleQAP_eval_rightProver_witness_three_ne_zero

/-- **Formalization Note Witness (Unblinded Determinism, `main.tex:319–338` & IV.A.3)**:
`sampleWitness` and `sampleWitnessAlt` share the exact same public input `(1, 2)` and both
satisfy `sampleQAP`, yet the unblinded prover of Eqs. (20)–(23) outputs two *distinct* proofs.
Any verifier holding the public CRS can therefore deterministically test candidate witnesses
against the proof, breaking zero-knowledge unless Pinocchio blinding shifts (`blindedProve`) are
added. -/
theorem unblinded_prove_witness_distinguishable :
    QAP.publicSlice (m := 1) (by decide) sampleWitness =
      QAP.publicSlice (m := 1) (by decide) sampleWitnessAlt ∧
    prove sampleQAP (by decide)
        (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).1 sampleWitness ≠
      prove sampleQAP (by decide)
        (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).1 sampleWitnessAlt := by
  refine ⟨sampleWitness_publicSlice_eq_alt, ?_⟩
  intro heq
  have hL := congr_arg Proof.piL heq
  have hdeg1 : (sampleQAP.quotientPoly sampleWitness).natDegree ≤ 2 :=
    sampleQAP.natDegree_quotientPoly_le sampleQAP_degree_bounds.1
      sampleQAP_degree_bounds.2.1 sampleQAP_degree_bounds.2.2
  have hdeg2 : (sampleQAP.quotientPoly sampleWitnessAlt).natDegree ≤ 2 :=
    sampleQAP.natDegree_quotientPoly_le sampleQAP_degree_bounds.1
      sampleQAP_degree_bounds.2.1 sampleQAP_degree_bounds.2.2
  rw [prove_setup_eq sampleBilinearGroup sampleQAP (by decide)
    sampleToxicWaste sampleWitness hdeg1,
    prove_setup_eq sampleBilinearGroup sampleQAP (by decide)
    sampleToxicWaste sampleWitnessAlt hdeg2] at hL
  dsimp only at hL
  simp only [sampleBilinearGroup, BilinearGroup.fieldBilinearGroup, smul_eq_mul, mul_one] at hL
  have hcancel : (sampleQAP.leftProver (by decide)
        (QAP.witnessSlice (by decide) sampleWitness)).eval sampleToxicWaste.s =
      (sampleQAP.leftProver (by decide)
        (QAP.witnessSlice (by decide) sampleWitnessAlt)).eval sampleToxicWaste.s :=
    mul_left_cancel₀ (by decide : sampleToxicWaste.ρ_l ≠ 0) hL
  exact sampleQAP_eval_leftProver_witness_ne_alt hcancel

/-- A concrete unsatisfiable QAP instance over `ZMod 7` (`m = 1, n = 2, d = 2`):
gate 1 enforces `v₀ * v₀ = v₁` (i.e. `1 = v₁`), while public input sets `v₁ = 2`. -/
@[expose]
noncomputable def unsatQAP : QAP (ZMod 7) 1 2 2 where
  leftPoly
    | ⟨0, _⟩ => C 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  rightPoly
    | ⟨0, _⟩ => C 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  outPoly
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => C 1
    | ⟨2, _⟩ => 0
  gatePoints := standardGatePoints (ZMod 7) 2

/-- Public input `(v₀ = 1, v₁ = 2)` for `unsatQAP`. -/
@[expose]
def unsatPubInput : Fin 2 → ZMod 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- **Concrete Toxic-Waste Forgery on an Unsatisfiable Statement (`main.tex:301`)**:
No assignment extending `unsatPubInput` satisfies `unsatQAP`, yet an adversary holding
`sampleToxicWaste` produces a valid proof passing all three verification checks (25)–(27). -/
theorem toxicWaste_forges_unsatisfiable_witness :
    (¬ ∃ v : Fin 3 → ZMod 7, QAP.publicSlice (by decide) v = unsatPubInput ∧ unsatQAP.Satisfies v) ∧
    verify sampleBilinearGroup (setup sampleBilinearGroup unsatQAP (by decide) sampleToxicWaste).2
      unsatPubInput
      (forgeWithToxicWaste sampleBilinearGroup unsatQAP (by decide)
        sampleToxicWaste unsatPubInput) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hpub, hsat⟩
    have hinj : Function.Injective unsatQAP.gatePoints :=
      standardGatePoints_injective_of_lt_char (ZMod 7) (p := 7) (by decide)
    have hgate := ((unsatQAP.satisfiesGates_iff v).mp
      ((unsatQAP.satisfies_iff_satisfiesGates hinj v).mp hsat)).2 ⟨0, by decide⟩
    have hv0 : v 0 = 1 := congr_fun hpub 0
    have hv1 : v 1 = 2 := congr_fun hpub 1
    simp only [QAP.eval_leftAssignment, QAP.eval_rightAssignment, QAP.eval_outAssignment] at hgate
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at hgate
    simp only [unsatQAP, Fin.isValue, eval_C, eval_zero, mul_zero, add_zero, zero_add,
      mul_one] at hgate
    rw [hv0, hv1] at hgate
    exact absurd hgate (by decide)
  · have ht : unsatQAP.targetPoly.eval sampleToxicWaste.s ≠ 0 := by
      rw [QAP.eval_targetPoly, Fin.prod_univ_two]
      simp only [unsatQAP, sampleToxicWaste, standardGatePoints_apply, Fin.isValue]
      decide
    exact toxicWaste_forgery sampleBilinearGroup unsatQAP
      (by decide) sampleToxicWaste ht unsatPubInput

/-- Concrete non-degenerate witness of exact perfect zero-knowledge (`blindedProve_perfect_zk`)
over `ZMod 7`: the blinded proof distributions for the two distinct witnesses `sampleWitness`
and `sampleWitnessAlt` are identically equal (both equal the witness-free simulator). -/
theorem sampleBlinded_perfect_zk_indistinguishable :
    blindedProveDist sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste sampleWitness =
      blindedProveDist sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste
        sampleWitnessAlt := by
  rw [blindedProve_perfect_zk sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste
    sampleQAP_eval_targetPoly_ne_zero sampleQAP_satisfies,
    blindedProve_perfect_zk sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste
      sampleQAP_eval_targetPoly_ne_zero sampleQAP_satisfies_alt, sampleWitness_publicSlice_eq_alt]

end ConcreteZMod7Witnesses

end Papers.arxiv_2406_18389
