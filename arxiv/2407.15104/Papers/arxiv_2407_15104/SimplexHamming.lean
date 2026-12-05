module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunsheng Ding, Zhonghua Sun, Qianqian Yan,
   "The Support Designs of Several Families of Lifted Linear Codes", arXiv:2407.15104 (v3),
   https://arxiv.org/abs/2407.15104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AssmusMattson
public import PaperLib.InformationTheory.Coding.ReedMuller.Projective
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveAction
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveDimension
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveDistance
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveDual
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2407_15104.LiftedCode
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Projective Reed–Muller, Simplex, and Hamming Codes and Their Support $2$-Designs

This module formalizes Sections 3 and 4.1 of Cunsheng Ding, Zhonghua Sun, and Qianqian Yan,
*The Support Designs of Several Families of Lifted Linear Codes* (`arXiv:2407.15104v3`), strictly
under standard Lean axioms:

1. **Projective Reed–Muller codes and $2$-designs** (Section 3, `\label{thm-PRMcode7}`,
   `\label{thm-prm8}`, `\label{lem-berger}`, `\label{thm-designresult191}`, including lifted PRM
   support $2$-designs and the `PRM(2, 3, 1)(2 | 2^2)` benchmark).
2. **Trace coset construction** of Simplex and Hamming codes (`main.tex:669–692`).
3. **Matrix parity-check construction and `[n, n - m, 3]_q` uniqueness** (`main.tex:694–703`,
   Huffman–Pless Theorem 1.8.2).
4. **Relation to projective Reed–Muller codes** (`\label{thm-july191}`, `main.tex:706–709`), with
   the `(q, m) = (2, 3)` counterexample and sharp binary characterizations.
5. **Hamming weight distribution (`\label{lem-HCwt}`) and support $2$-designs
   (`\label{thm-designresult192}`, Assmus–Mattson corollaries)** (`main.tex:725–749`), including
   the `m = 2` ternary weight-`4` counterexample.

## Formalization Notes

* `\label{thm-july191}` (`main.tex:706–709`): `projectiveHammingCode` is monomially equivalent to
  `ProjectiveReedMuller.code F n (n * (q - 1) - 1)` (with `n = m - 1`) for `3 ≤ q` and `1 ≤ n`,
  but fails for `q = 2` and `m ≥ 3`: at `(q, m) = (2, 3)` (`n = 2`), no `h` yields a code
  monomially equivalent to `projectiveHammingCode` (`thm_july191_binary_counterexample`). The sharp
  binary relation is `Submodule.span F {1} ⊔ ProjectiveReedMuller.code F n (n - 1)`
  (`projectiveHammingCode_eq_sup_span_one_code_of_card_eq_two`).
* `main.tex:748`: $\mathbb{D}_4(\mathcal{H}_{(3,m)})$ is stated for `m ≥ 2`, but at `m = 2`
  `A_4(H_{(3,2)}) = 0` and the support family is empty
  (`ternaryProjectiveHammingCode_weightFour_m_two_counterexample`); it holds for `3 ≤ m`.
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function Matrix Submodule
open scoped BigOperators

private lemma card_projectivization (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    Fintype.card (Projectivization F (Fin m → F)) =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  cases m with
  | zero => simp
  | succ n => exact ProjectiveReedMuller.card_projectivization_fin_eq_div F n

/-! ### 1. Projective Reed–Muller codes and their support $2$-designs (Section 3) -/

section ProjectiveReedMullerSection

/-- Any two valid choices of nonzero line representatives `rep₁`, `rep₂` produce monomially
equivalent projective Reed–Muller codes `codeWith F n h rep₁` and `codeWith F n h rep₂`. -/
theorem codeWith_isMonomialEquivalent_codeWith (F : Type*) [Field F] (n h : ℕ)
    {rep₁ rep₂ : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep₁ : ∀ p : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep₁ p ≠ 0, Projectivization.mk F (rep₁ p) hr = p)
    (hrep₂ : ∀ p : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep₂ p ≠ 0, Projectivization.mk F (rep₂ p) hr = p) :
    TauCeti.IsMonomialEquivalent (ProjectiveReedMuller.codeWith F n h rep₁)
      (ProjectiveReedMuller.codeWith F n h rep₂) := by
  classical
  exact (ProjectiveReedMuller.codeWith_isMonomialEquivalent_code hrep₁).symm.trans
    (ProjectiveReedMuller.codeWith_isMonomialEquivalent_code hrep₂)

/-- **Parameters of projective Reed–Muller codes** (`\label{thm-PRMcode7}`):
for `1 ≤ n` (i.e. `m = n + 1 ≥ 2`) and `1 ≤ h ≤ n * (q - 1)`, `ProjectiveReedMuller.code F n h`
has length `(q^(n + 1) - 1) / (q - 1)`, minimum Hamming distance `(q - v) * q ^ (n - 1 - u)`
(`≥ 2`, where `h - 1 = u * (q - 1) + v`), and exact inclusion–exclusion dimension. -/
theorem prmCode_parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n h : ℕ}
    (hn : 1 ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n * (Fintype.card F - 1))
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    let q := Fintype.card F
    Fintype.card (Projectivization F (Fin (n + 1) → F)) = (q ^ (n + 1) - 1) / (q - 1) ∧
      (ProjectiveReedMuller.code F n h :
        Set (Projectivization F (Fin (n + 1) → F) → F)).hammingMinDist =
        (q - (h - 1) % (q - 1)) * q ^ (n - 1 - (h - 1) / (q - 1)) ∧
      2 ≤ (ProjectiveReedMuller.code F n h :
        Set (Projectivization F (Fin (n + 1) → F) → F)).hammingMinDist ∧
      (Module.finrank F (ProjectiveReedMuller.code F n h) : ℤ) =
        ∑ t ∈ (Finset.Icc 1 h).filter (fun t ↦ t ≡ h [MOD (q - 1)]),
          ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * q ≤ t then ((t - j * q + n).choose (t - j * q) : ℤ) else 0) := by
  dsimp only; set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdist := ProjectiveReedMuller.hammingMinDist_code F hn hh1 hh2
  have hv : (h - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
  have h2 : 2 ≤ (q - (h - 1) % (q - 1)) * q ^ (n - 1 - (h - 1) / (q - 1)) :=
    (by omega : 2 ≤ q - (h - 1) % (q - 1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  exact ⟨ProjectiveReedMuller.card_projectivization_fin_eq_div F n, hdist, hdist ▸ h2,
    ProjectiveReedMuller.intCast_finrank_code F n hh1⟩

/-- **Euclidean duality for projective Reed–Muller codes** (`\label{thm-prm8}`). -/
theorem euclideanDual_prmCode_thm (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n h : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (_hn : 1 ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n * (Fintype.card F - 1))
    (hndvd : ¬ (Fintype.card F - 1 ∣ h)) :
    Submodule.euclideanDual (ProjectiveReedMuller.code F n h) =
      ProjectiveReedMuller.code F n (n * (Fintype.card F - 1) - h) :=
  ProjectiveReedMuller.euclideanDual_code_of_not_dvd hh1 hh2 hndvd

/-- **Berger's lemma** (`\label{lem-berger}`): `pglPermSubgroup (n + 1) F` sits inside
`coordPermMonomialAut ≤ coordPermSemilinearAut` for `ProjectiveReedMuller.code F n h`. -/
theorem pglPermSubgroup_le_aut_prmCode (F : Type*) [Field F] [DecidableEq F] (n h : ℕ) :
    ProjectiveReedMuller.pglPermSubgroup (n + 1) F ≤
        (ProjectiveReedMuller.code F n h).coordPermMonomialAut ∧
      (ProjectiveReedMuller.code F n h).coordPermMonomialAut ≤
        (ProjectiveReedMuller.code F n h).coordPermSemilinearAut :=
  ⟨ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut F n h,
    Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _⟩

/-- **Berger's lemma for arbitrary line representatives** (`\label{lem-berger}`). -/
theorem pglPermSubgroup_le_aut_codeWith (F : Type*) [Field F] (n h : ℕ)
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ p : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p) :
    ProjectiveReedMuller.pglPermSubgroup (n + 1) F ≤
        (ProjectiveReedMuller.codeWith F n h rep).coordPermMonomialAut ∧
      (ProjectiveReedMuller.codeWith F n h rep).coordPermMonomialAut ≤
        (ProjectiveReedMuller.codeWith F n h rep).coordPermSemilinearAut :=
  ⟨ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut_codeWith hrep,
    Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _⟩

/-- **Support $2$-designs of projective Reed–Muller codes (unlifted specialization, `ℓ = 1`)**
(`\label{thm-designresult191}`): for `1 ≤ n` (`m = n + 1 ≥ 2`), `1 ≤ h ≤ n * (q - 1)`, and every
`1 ≤ i` with `0 < A_i(ProjectiveReedMuller.code F n h)`, the support blocks form a simple
`2-(N, i, λ_i)` design. See `liftedPrmCode_supportBlocks_isTDesign_two` for general lifts
`liftedCode K (ProjectiveReedMuller.code F n h)`. -/
theorem prmCode_supportBlocks_isTDesign_two (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n h i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hn : 1 ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n * (Fintype.card F - 1)) (hi : 1 ≤ i)
    (hAi : 0 < (ProjectiveReedMuller.code F n h :
      Set (Projectivization F (Fin (n + 1) → F) → F)).weightDistribution i) :
    ∃ l : ℕ, ((ProjectiveReedMuller.code F n h :
      Set (Projectivization F (Fin (n + 1) → F) → F)).supportBlocks i).IsTDesign
      2 ((Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1)) i l := by
  obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hAi.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  have hle : 2 ≤ i := (prmCode_parameters F hn hh1 hh2).2.2.1.trans
    (hwt ▸ Set.hammingMinDist_le_hammingNorm (ProjectiveReedMuller.code F n h).zero_mem hx hx0)
  obtain ⟨l, hl⟩ := ProjectiveReedMuller.supportBlocks_isTDesign_two F (by omega : 2 ≤ i) hAi.ne'
  exact ⟨l, by rwa [ProjectiveReedMuller.card_projectivization_fin_eq_div F n] at hl⟩

/-- **Support $2$-designs of lifted projective Reed–Muller codes for weights `2 ≤ i`**
(`\label{thm-designresult191}`): holds for all `n, h : ℕ` (including `h = 0` or
`h > n * (q - 1)`) whenever `2 ≤ i` and `0 < A_i(PRM(q, n + 1, h)(q | q^ℓ))`. -/
theorem liftedPrmCode_supportBlocks_isTDesign_two_of_two_le (F K : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Finite K] [DecidableEq K] [Algebra F K]
    {n h i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hi : 2 ≤ i)
    (hAi : 0 < (liftedCode K (ProjectiveReedMuller.code F n h) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).weightDistribution i) :
    ∃ l : ℕ, ((liftedCode K (ProjectiveReedMuller.code F n h) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).supportBlocks i).IsTDesign
      2 ((Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1)) i l := by
  obtain ⟨l, hl⟩ := liftedCode_supportBlocks_isTDesign_of_isTTransitive K
    (ProjectiveReedMuller.code F n h) (pglPermSubgroup_le_aut_prmCode F n h).1
    (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup (n + 1) F)
    hi hAi.ne'
  exact ⟨l, by rwa [ProjectiveReedMuller.card_projectivization_fin_eq_div F n] at hl⟩

/-- **Support $2$-designs of lifted projective Reed–Muller codes (`\label{thm-designresult191}`)**:
for `1 ≤ n` (`m = n + 1 ≥ 2`), `1 ≤ h ≤ n * (q - 1)`, any finite field extension `K / F`, and
every `1 ≤ i` with `0 < A_i(PRM(q, n + 1, h)(q | q^ℓ))`, the weight-`i` support blocks form a
simple `2-((q^(n + 1) - 1)/(q - 1), i, λ_i)` design. -/
theorem liftedPrmCode_supportBlocks_isTDesign_two (F K : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Finite K] [DecidableEq K] [Algebra F K]
    {n h i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hn : 1 ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n * (Fintype.card F - 1)) (hi : 1 ≤ i)
    (hAi : 0 < (liftedCode K (ProjectiveReedMuller.code F n h) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).weightDistribution i) :
    ∃ l : ℕ, ((liftedCode K (ProjectiveReedMuller.code F n h) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).supportBlocks i).IsTDesign
      2 ((Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1)) i l := by
  obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hAi.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  have hmin : 2 ≤ (liftedCode K (ProjectiveReedMuller.code F n h) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).hammingMinDist :=
    (hammingMinDist_liftedCode K (ProjectiveReedMuller.code F n h)).symm ▸
      (prmCode_parameters F hn hh1 hh2).2.2.1
  exact liftedPrmCode_supportBlocks_isTDesign_two_of_two_le F K
    (hmin.trans (hwt ▸ Set.hammingMinDist_le_hammingNorm
      (liftedCode K (ProjectiveReedMuller.code F n h)).zero_mem hx hx0)) hAi

/-- **Support $2$-designs of lifted projective Reed–Muller codes with arbitrary line
representatives** (`\label{thm-designresult191}`). -/
theorem liftedPrmCodeWith_supportBlocks_isTDesign_two (F K : Type*)
    [Field F] [Fintype F] [Field K] [Finite K] [DecidableEq K] [Algebra F K]
    {n h i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ p : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p)
    (hn : 1 ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n * (Fintype.card F - 1)) (hi : 1 ≤ i)
    (hAi : 0 < (liftedCode K (ProjectiveReedMuller.codeWith F n h rep) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).weightDistribution i) :
    ∃ l : ℕ, ((liftedCode K (ProjectiveReedMuller.codeWith F n h rep) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).supportBlocks i).IsTDesign
      2 ((Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1)) i l := by
  classical
  obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hAi.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hv : (h - 1) % (Fintype.card F - 1) < Fintype.card F - 1 := Nat.mod_lt _ (by omega)
  have hmin : 2 ≤ (liftedCode K (ProjectiveReedMuller.codeWith F n h rep) :
      Set (Projectivization F (Fin (n + 1) → F) → K)).hammingMinDist := by
    rw [hammingMinDist_liftedCode, ProjectiveReedMuller.hammingMinDist_codeWith F hrep hn hh1 hh2]
    exact (by omega : 2 ≤ Fintype.card F - (h - 1) % (Fintype.card F - 1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have hle : 2 ≤ i := hmin.trans (hwt ▸ Set.hammingMinDist_le_hammingNorm
    (liftedCode K (ProjectiveReedMuller.codeWith F n h rep)).zero_mem hx hx0)
  obtain ⟨l, hl⟩ := liftedCode_supportBlocks_isTDesign_of_isTTransitive K
    (ProjectiveReedMuller.codeWith F n h rep) (pglPermSubgroup_le_aut_codeWith F n h hrep).1
    (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup (n + 1) F)
    hle hAi.ne'
  exact ⟨l, by rwa [ProjectiveReedMuller.card_projectivization_fin_eq_div F n] at hl⟩

/-- Concrete non-vacuity benchmark for lifted projective Reed–Muller support $2$-designs
(`\label{thm-designresult191}`): on `PRM(2, 3, 1)(2 | 2^2)` (`F = ZMod 2`, `K = GaloisField 2 2`,
`n = 2`, `h = 1`), both weight `4` and weight `6` occur (`A_4 > 0`, `A_6 > 0`) and their support
blocks form simple `2-(7, 4, λ₄)` and `2-(7, 6, λ₆)` designs. -/
theorem liftedPrmCode_two_three_one_gf_four_benchmark :
    ∃ (instK : DecidableEq (GaloisField 2 2)) (_ : Fintype (GaloisField 2 2))
      (_ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2))),
      let L := liftedCode (GaloisField 2 2) (ProjectiveReedMuller.code (ZMod 2) 2 1);
      0 < @Set.weightDistribution (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) _ _ _
        (fun _ ↦ instK)
        (L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → GaloisField 2 2)) 4 ∧
      0 < @Set.weightDistribution (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) _ _ _
        (fun _ ↦ instK)
        (L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) → GaloisField 2 2)) 6 ∧
      (∃ l₄ : ℕ, ((L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) →
        GaloisField 2 2)).supportBlocks 4).IsTDesign 2 7 4 l₄) ∧
      (∃ l₆ : ℕ, ((L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) →
        GaloisField 2 2)).supportBlocks 6).IsTDesign 2 7 6 l₆) := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  let instFK : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let instPG : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨instK, instFK, instPG, ?_⟩
  let _ : DecidableEq (GaloisField 2 2) := instK
  let _ : Fintype (GaloisField 2 2) := instFK
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := instPG
  let C := ProjectiveReedMuller.code (ZMod 2) 2 1
  let L := liftedCode (GaloisField 2 2) C
  have hC : C = TauCeti.simplexCode (ZMod 2) (Fin 3 → ZMod 2) := by
    dsimp [C]
    rw [ProjectiveReedMuller.code_eq_codeWith_rep_of_card_eq_two (ZMod.card 2) 2 1,
      ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode]
  let c₀ := TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin 3 → ZMod 2) (LinearMap.proj 0)
  let c₁ := TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin 3 → ZMod 2) (LinearMap.proj 1)
  have hc₀ : c₀ ∈ C := by rw [hC, TauCeti.mem_simplexCode]; exact ⟨LinearMap.proj 0, rfl⟩
  have hc₁ : c₁ ∈ C := by rw [hC, TauCeti.mem_simplexCode]; exact ⟨LinearMap.proj 1, rfl⟩
  have hsub : Subsingleton (ZMod 2)ˣ :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_units, ZMod.card])
  let f : {v : Fin 3 → ZMod 2 // v ≠ 0} → Projectivization (ZMod 2) (Fin 3 → ZMod 2) :=
    fun v ↦ Projectivization.mk (ZMod 2) v.1 v.2
  have hf_bij : Function.Bijective f :=
    ⟨fun v₁ v₂ h ↦ by
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) v₁.1 v₂.1 v₁.2 v₂.2).mp h
        exact Subtype.ext (by simpa [Subsingleton.elim u 1] using hu.symm),
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩⟩
  let e : {v : Fin 3 → ZMod 2 // v ≠ 0} ≃ Projectivization (ZMod 2) (Fin 3 → ZMod 2) :=
    Equiv.ofBijective f hf_bij
  have he_rep : ∀ v, (e v).rep = v.1 := fun v ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) (e v).rep v.1
      (e v).rep_ne_zero v.2).mp (e v).mk_rep
    simpa [Subsingleton.elim u 1] using hu.symm
  have hc_eval : ∀ (i : Fin 3) v,
      TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin 3 → ZMod 2) (LinearMap.proj i) (e v) =
        v.1 i :=
    fun i v ↦ by rw [TauCeti.projectiveEvalLinearMap_apply, he_rep v]; rfl
  have hcard_bij : ∀ (s : Finset (Projectivization (ZMod 2) (Fin 3 → ZMod 2)))
      (p : {v : Fin 3 → ZMod 2 // v ≠ 0} → Prop) [DecidablePred p],
      (∀ v, e v ∈ s ↔ p v) → #s = #(Finset.univ.filter p) := fun s p _ hs ↦
    Finset.card_bij (fun P _ ↦ e.symm P)
      (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs (e.symm P)).mp (by simpa using hP)⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, (hs v).mpr (Finset.mem_filter.mp hv).2, e.symm_apply_apply v⟩)
  have hwt₀ : hammingNorm (embedWord (ZMod 2) (GaloisField 2 2) c₀) = 4 := by
    rw [hammingNorm_embedWord, ← Function.card_hammingSupport,
      hcard_bij (Function.hammingSupport c₀) (fun v ↦ v.1 0 ≠ 0)
        (fun v ↦ by simp [c₀, hc_eval])]
    decide
  have hA4 : 0 < (L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) →
      GaloisField 2 2)).weightDistribution 4 :=
    Nat.pos_of_ne_zero <| (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr
      ⟨embedWord (ZMod 2) (GaloisField 2 2) c₀, embedWord_mem_liftedCode _ hc₀, hwt₀⟩
  let b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 2)).reindex
      (finCongr (GaloisField.finrank 2 (by decide)))
  let w : Projectivization (ZMod 2) (Fin 3 → ZMod 2) → GaloisField 2 2 :=
    ∑ i : Fin 2, b i • embedWord (ZMod 2) (GaloisField 2 2) (![c₀, c₁] i)
  have hw_mem : w ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (b i) <|
    embedWord_mem_liftedCode _ (by fin_cases i <;> [exact hc₀; exact hc₁])
  have hwt_w : hammingNorm w = 6 := by
    let _ := Classical.decEq (Projectivization (ZMod 2) (Fin 3 → ZMod 2))
    rw [← Function.card_hammingSupport, hammingSupport_sum_basis_smul_embedWord b ![c₀, c₁],
      show (Finset.univ.biUnion fun i : Fin 2 ↦ Function.hammingSupport (![c₀, c₁] i)) =
          Function.hammingSupport c₀ ∪ Function.hammingSupport c₁ by
        ext P; simp [Fin.exists_fin_two],
      hcard_bij _ (fun v ↦ v.1 0 ≠ 0 ∨ v.1 1 ≠ 0)
        (fun v ↦ by simp [c₀, c₁, hc_eval])]
    decide
  have hA6 : 0 < (L : Set (Projectivization (ZMod 2) (Fin 3 → ZMod 2) →
      GaloisField 2 2)).weightDistribution 6 :=
    Nat.pos_of_ne_zero <| (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr
      ⟨w, hw_mem, hwt_w⟩
  exact ⟨hA4, hA6,
    (by simpa [ZMod.card] using liftedPrmCode_supportBlocks_isTDesign_two (ZMod 2) (GaloisField 2 2)
          (n := 2) (h := 1) (i := 4) (by decide) (by decide) (by rw [ZMod.card]; decide)
          (by decide) hA4),
    (by simpa [ZMod.card] using liftedPrmCode_supportBlocks_isTDesign_two (ZMod 2) (GaloisField 2 2)
          (n := 2) (h := 1) (i := 6) (by decide) (by decide) (by rw [ZMod.card]; decide)
          (by decide) hA6)⟩

end ProjectiveReedMullerSection

/-! ### 2. Trace coset construction of Simplex and Hamming codes (Section 4.1) -/

section TraceConstruction

/-- The multiplicative coset `Δ_i = α^i · Fˣ` inside `Kˣ`. -/
def traceCoset (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (α : Kˣ) (i : ℕ) : Set Kˣ :=
  {x : Kˣ | ∃ a : Fˣ, x = α ^ i * Units.map (algebraMap F K : F →* K) a}

/-- Definitional expansion of `traceCoset`. -/
theorem traceCoset_def (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (α : Kˣ) (i : ℕ) :
    traceCoset F α i =
      {x : Kˣ | ∃ a : Fˣ, x = α ^ i * Units.map (algebraMap F K : F →* K) a} := by rfl

/-- Membership characterization for `traceCoset`. -/
@[simp, grind =]
theorem mem_traceCoset {F K : Type*} [Field F] [Field K] [Algebra F K]
    {α : Kˣ} {i : ℕ} {x : Kˣ} :
    x ∈ traceCoset F α i ↔ ∃ a : Fˣ, x = α ^ i * Units.map (algebraMap F K : F →* K) a := by
  rfl

private lemma mul_sub_one_div_sub_one {q m : ℕ} : (q ^ m - 1) / (q - 1) * (q - 1) = q ^ m - 1 :=
  Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow q 1 m)

private lemma pow_sub_one_eq_one_iff_mem_range_algebraMap {F K : Type*}
    [Field F] [Fintype F] [Field K] [Finite K] [Algebra F K] (x : Kˣ) :
    x ^ (Fintype.card F - 1) = 1 ↔ x ∈ (Units.map (algebraMap F K : F →* K)).range := by
  classical
  let _ := Fintype.ofFinite K
  have hsub : ∀ a : Fˣ, (Units.map (algebraMap F K : F →* K) a : K) ^ (Fintype.card F - 1) = 1 :=
    fun a ↦ by rw [← Units.val_pow_eq_pow_val, ← map_pow, ← Fintype.card_units (α := F),
      pow_card_eq_one, map_one, Units.val_one]
  refine ⟨fun hx ↦ ?_, by rintro ⟨a, rfl⟩; ext; exact hsub a⟩
  let S : Finset K := Finset.univ.image fun a : Fˣ ↦ (algebraMap F K a : K)
  have hS_sub : S ⊆ (Polynomial.nthRoots (Fintype.card F - 1) (1 : K)).toFinset := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_nthRoots (Nat.sub_pos_of_lt Fintype.one_lt_card)).mpr (hsub a))
  have hS_card : S.card = Fintype.card F - 1 :=
    (Finset.card_image_of_injective Finset.univ fun _ _ h ↦
      Units.ext ((algebraMap F K).injective h)).trans (by simp [Fintype.card_units])
  have hroots_le := (Multiset.toFinset_card_le _).trans
    (by simpa using Polynomial.card_nthRoots (Fintype.card F - 1) (1 : K))
  rcases Finset.mem_image.mp (by rw [Finset.eq_of_subset_of_card_le hS_sub (by omega),
    Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.sub_pos_of_lt Fintype.one_lt_card),
    ← Units.val_pow_eq_pow_val, hx, Units.val_one] : (x : K) ∈ S) with ⟨a, _, ha⟩
  exact ⟨a, Units.ext ha⟩

private lemma orderOf_zpowers_eq_pow_sub_one {F K : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤) :
    orderOf α = Fintype.card F ^ Module.finrank F K - 1 := by
  classical
  let _ := Fintype.ofFinite K
  rw [orderOf_eq_card_of_zpowers_eq_top hα, Nat.card_eq_fintype_card, Fintype.card_units,
    Module.card_eq_pow_finrank (K := F)]

/-- Distinct cosets `traceCoset F α i` (`0 ≤ i < n`) are pairwise disjoint. -/
theorem pairwise_disjoint_traceCoset {F K : Type*} [Field F] [Fintype F] [Field K] [Finite K]
    [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤) :
    let q := Fintype.card F; let m := Module.finrank F K; let n := (q ^ m - 1) / (q - 1)
    Set.Pairwise (Finset.range n : Set ℕ) fun i j ↦
      Disjoint (traceCoset F α i) (traceCoset F α j) := by
  classical
  dsimp only; set q := Fintype.card F; set m := Module.finrank F K; set n := (q ^ m - 1) / (q - 1)
  have hq : 2 ≤ q := Fintype.one_lt_card
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]; rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have heq := congrArg (· ^ (q - 1)) (ha.symm.trans hb); dsimp only [q] at heq ⊢
  rw [mul_pow, mul_pow, (pow_sub_one_eq_one_iff_mem_range_algebraMap (F := F) _).mpr ⟨a, rfl⟩,
    (pow_sub_one_eq_one_iff_mem_range_algebraMap (F := F) _).mpr ⟨b, rfl⟩,
    mul_one, mul_one] at heq
  have hle : n ≤ j - i := Nat.le_of_dvd (by omega) <| Nat.dvd_of_mul_dvd_mul_right
    (Nat.sub_pos_of_lt hq) (by
      rw [mul_sub_one_div_sub_one, ← orderOf_zpowers_eq_pow_sub_one hα]
      exact orderOf_dvd_of_pow_eq_one <| mul_eq_left.mp <| by
        rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hlt.le, pow_mul, pow_mul]; exact heq.symm)
  omega

/-- The cosets `traceCoset F α i` (`0 ≤ i < n`) partition `Kˣ`. -/
theorem iUnion_traceCoset_eq_univ {F K : Type*} [Field F] [Fintype F] [Field K] [Finite K]
    [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤) :
    let q := Fintype.card F; let m := Module.finrank F K; let n := (q ^ m - 1) / (q - 1)
    (⋃ i ∈ Finset.range n, traceCoset F α i) = Set.univ := by
  classical
  dsimp only; set q := Fintype.card F; set m := Module.finrank F K; set n := (q ^ m - 1) / (q - 1)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn_pos : 0 < n := Nat.div_pos (Nat.sub_le_sub_right
    (Nat.le_self_pow (Nat.ne_of_gt (Module.finrank_pos (R := F))) q) 1) (by omega)
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, mem_traceCoset, Set.mem_univ, iff_true]
  obtain ⟨r, hr_eq⟩ := (Submonoid.mem_powers_iff x α).mp
    (mem_powers_iff_mem_zpowers.mpr (hα ▸ Subgroup.mem_top x))
  obtain ⟨a, ha⟩ := (pow_sub_one_eq_one_iff_mem_range_algebraMap (F := F) (K := K) _).mp (by
    rw [← pow_mul, show n * (r / n) * (q - 1) = n * (q - 1) * (r / n) by ring,
      mul_sub_one_div_sub_one, pow_mul, ← orderOf_zpowers_eq_pow_sub_one hα, pow_orderOf_eq_one,
      one_pow] : (α ^ (n * (r / n))) ^ (q - 1) = 1)
  refine ⟨r % n, Nat.mod_lt r hn_pos, a, ?_⟩; rw [← hr_eq]
  conv_lhs => rw [← Nat.div_add_mod r n, pow_add, mul_comm (α ^ (n * (r / n))), ← ha]

/-- Every `x : Kˣ` lies in a unique coset `traceCoset F α i` (`0 ≤ i < n`). -/
theorem existsUnique_traceCoset {F K : Type*} [Field F] [Fintype F] [Field K] [Finite K]
    [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤) (x : Kˣ) :
    let q := Fintype.card F; let m := Module.finrank F K; let n := (q ^ m - 1) / (q - 1)
    ∃! i : Fin n, x ∈ traceCoset F α i.1 := by
  dsimp only
  have hcov := (iUnion_traceCoset_eq_univ (F := F) hα).symm ▸ Set.mem_univ x
  simp only [Set.mem_iUnion, Finset.mem_range] at hcov; obtain ⟨i, hi, hxi⟩ := hcov
  refine ⟨⟨i, hi⟩, hxi, fun j hxj ↦ Fin.ext (by_contra fun hij ↦ Set.disjoint_left.mp
    (pairwise_disjoint_traceCoset hα (by simp) (by simp [hi]) hij) hxj hxi)⟩

/-- Any elements `a ∈ traceCoset F α i` and `b ∈ traceCoset F α j` (`i ≠ j`, `i, j < n`) are
`F`-linearly independent in `K`. -/
theorem linearIndependent_of_mem_traceCoset {F K : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤)
    {i j : ℕ} (hi : i < (Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1))
    (hj : j < (Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1))
    (hij : i ≠ j) {a b : Kˣ} (ha : a ∈ traceCoset F α i) (hb : b ∈ traceCoset F α j) :
    LinearIndependent F ![(a : K), (b : K)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • (a : K) + c 1 • (b : K) = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by_contra fun h0 ↦ by
    have hc1 : c 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero, smul_eq_zero] at hsum; exact h0 (hsum.resolve_right a.ne_zero)
    let u : Fˣ := Units.mk0 (-(c 0)⁻¹ * c 1) (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h0)) hc1)
    have h := congrArg ((c 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
    rw [smul_neg, inv_smul_smul₀ h0, smul_smul] at h; obtain ⟨w, hw⟩ := hb
    exact Set.disjoint_left.mp (pairwise_disjoint_traceCoset hα (by simp [hi]) (by simp [hj]) hij)
      ha ⟨w * u, by
        rw [show a = b * Units.map (algebraMap F K : F →* K) u from Units.ext <| by
            simpa [u, neg_smul, Algebra.smul_def, mul_comm] using (neg_eq_iff_eq_neg.mp h.symm),
          hw, map_mul, mul_assoc]⟩
  intro k; fin_cases k <;> [exact hc0;
    (rw [hc0, zero_smul, zero_add, smul_eq_zero] at hsum; exact hsum.resolve_right b.ne_zero)]

/-- Trace evaluation linear map `a ↦ (i ↦ Algebra.trace F K (a * b i))`. -/
noncomputable def traceSimplexEval (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) : K →ₗ[F] (Fin n → F) where
  toFun a i := Algebra.trace F K (a * (b i : K))
  map_add' _ _ := by ext i; simp [add_mul, map_add]
  map_smul' _ _ := by ext i; simp [map_smul]

/-- Definitional expansion of `traceSimplexEval`. -/
theorem traceSimplexEval_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) :
    traceSimplexEval F K b =
      { toFun := fun a i ↦ Algebra.trace F K (a * (b i : K))
        map_add' := fun _ _ ↦ by ext i; simp [add_mul, map_add]
        map_smul' := fun _ _ ↦ by ext i; simp [map_smul] } := by rfl

/-- Pointwise evaluation of `traceSimplexEval`. -/
@[simp, grind =]
theorem traceSimplexEval_apply (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) (a : K) (i : Fin n) :
    traceSimplexEval F K b a i = Algebra.trace F K (a * (b i : K)) := by rfl

/-- Trace construction of the Simplex code `S_{(q, m)}(b)`. -/
noncomputable def traceSimplexCode (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) : TauCeti.LinearCode F (Fin n) :=
  LinearMap.range (traceSimplexEval F K b)

/-- Definitional expansion of `traceSimplexCode`. -/
theorem traceSimplexCode_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) :
    traceSimplexCode F K b = LinearMap.range (traceSimplexEval F K b) := by rfl

/-- Membership characterization for `traceSimplexCode`. -/
@[simp, grind =]
theorem mem_traceSimplexCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {b : Fin n → Kˣ} {w : Fin n → F} :
    w ∈ traceSimplexCode F K b ↔ ∃ a : K, traceSimplexEval F K b a = w := LinearMap.mem_range

/-- Trace construction of the projective Hamming code `H_{(q, m)}(b) = S_{(q, m)}(b)^⊥`. -/
noncomputable def traceHammingCode (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) : TauCeti.LinearCode F (Fin n) :=
  Submodule.euclideanDual (traceSimplexCode F K b)

/-- Definitional expansion of `traceHammingCode`. -/
theorem traceHammingCode_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (b : Fin n → Kˣ) :
    traceHammingCode F K b = Submodule.euclideanDual (traceSimplexCode F K b) := by rfl

/-- Membership characterization for `traceHammingCode`. -/
@[simp, grind =]
theorem mem_traceHammingCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {b : Fin n → Kˣ} {x : Fin n → F} :
    x ∈ traceHammingCode F K b ↔ ∀ a : K, (traceSimplexEval F K b a) ⬝ᵥ x = 0 := by
  rw [traceHammingCode_def, Submodule.mem_euclideanDual]
  exact ⟨fun hx a ↦ hx _ (mem_traceSimplexCode.mpr ⟨a, rfl⟩),
    fun hx _ hy ↦ by obtain ⟨a, rfl⟩ := mem_traceSimplexCode.mp hy; exact hx a⟩

/-- Exact weight distribution of `TauCeti.simplexCode F V`. -/
theorem simplexCode_weightDistribution (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [Fintype (Projectivization F V)] (w : ℕ) :
    (TauCeti.simplexCode F V : Set (Projectivization F V → F)).weightDistribution w =
      if w = 0 then 1
      else if w = Fintype.card F ^ (Module.finrank F V - 1) then
        Fintype.card F ^ Module.finrank F V - 1
      else 0 := by
  have hwt := TauCeti.weightDistribution_eq_of_constant_weight
    (C := (TauCeti.simplexCode F V : Set (Projectivization F V → F)))
    (d := Fintype.card F ^ (Module.finrank F V - 1)) (Set.toFinite _)
    (TauCeti.simplexCode F V).zero_mem (fun _ hx hx0 ↦
      TauCeti.hammingNorm_eq_of_mem_simplexCode hx hx0) w
  rw [SetLike.coe_sort_coe, TauCeti.natCard_simplexCode] at hwt
  split_ifs with hw0 hwd <;> [exact hw0 ▸ Set.weightDistribution_zero
    (TauCeti.simplexCode F V).zero_mem; exact hwt.trans (by simp [hwd]);
    exact hwt.trans (by simp [hw0, hwd])]

/-- Exact bivariate weight enumerator of `TauCeti.simplexCode F V`. -/
theorem simplexCode_weightEnumerator (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [Fintype (Projectivization F V)] :
    (TauCeti.simplexCode F V : Set (Projectivization F V → F)).weightEnumerator =
      MvPolynomial.X 0 ^ Fintype.card (Projectivization F V) +
        MvPolynomial.C ((Fintype.card F ^ Module.finrank F V : ℤ) - 1) *
          MvPolynomial.X 0 ^ (Fintype.card (Projectivization F V) -
            Fintype.card F ^ (Module.finrank F V - 1)) *
          MvPolynomial.X 1 ^ (Fintype.card F ^ (Module.finrank F V - 1)) := by
  set n := Fintype.card (Projectivization F V); set d := Fintype.card F ^ (Module.finrank F V - 1)
  have hd_pos : 0 < d := pow_pos Fintype.card_pos _
  have hd_le : d ≤ n := (TauCeti.hammingMinDist_simplexCode (F := F) (V := V)).symm.trans_le
    Set.hammingMinDist_le_card
  rw [Set.weightEnumerator_def, ← Finset.sum_subset (s₁ := {0, d}) (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with rfl | rfl <;> omega) (fun w _ hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      dsimp only [d] at hw; rw [simplexCode_weightDistribution F]; simp [hw.1, hw.2]),
    Finset.sum_pair hd_pos.ne, Set.weightDistribution_zero (TauCeti.simplexCode F V).zero_mem,
    simplexCode_weightDistribution F d]
  simp [n, d, Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]

/-- Exact univariate weight polynomial of `TauCeti.simplexCode F V`. -/
theorem simplexCode_weightPolynomial (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [Fintype (Projectivization F V)] :
    (TauCeti.simplexCode F V : Set (Projectivization F V → F)).weightPolynomial =
      1 + Polynomial.C ((Fintype.card F ^ Module.finrank F V : ℤ) - 1) *
        Polynomial.X ^ (Fintype.card F ^ (Module.finrank F V - 1)) := by
  rw [← Set.aeval_weightEnumerator, simplexCode_weightEnumerator F]
  simp [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma card_projectivization_eq (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype (Projectivization F V)] :
    Fintype.card (Projectivization F V) =
      (Fintype.card F ^ Module.finrank F V - 1) / (Fintype.card F - 1) := by
  have : Finite V := Module.finite_of_finite F
  simpa [Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F)] using
    Projectivization.card'' F V

/-- Linearly equivalent vector spaces induce monomially equivalent projective Simplex codes. -/
theorem simplexCode_isMonomialEquivalent_of_linearEquiv {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (L : V ≃ₗ[F] W) :
    TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F V) (TauCeti.simplexCode F W) := by
  let e : Projectivization F V ≃ Projectivization F W :=
    { toFun := Projectivization.map L.toLinearMap L.injective
      invFun := Projectivization.map L.symm.toLinearMap L.symm.injective
      left_inv := fun p ↦ by induction p using Projectivization.ind with
        | h _ _ => simp [Projectivization.map_mk]
      right_inv := fun q ↦ by induction q using Projectivization.ind with
        | h _ _ => simp [Projectivization.map_mk] }
  let rep : Projectivization F W → W := fun q ↦ L (e.symm q).rep
  have hrep : ∀ q : Projectivization F W,
      ∃ hr : rep q ≠ 0, Projectivization.mk F (rep q) hr = q := fun q ↦
    ⟨L.map_ne_zero_iff.mpr (e.symm q).rep_ne_zero,
      (Projectivization.map_mk L.toLinearMap L.injective _ _).symm.trans <| by
        change e (Projectivization.mk F (e.symm q).rep (e.symm q).rep_ne_zero) = q
        rw [Projectivization.mk_rep, e.apply_symm_apply]⟩
  have hperm : TauCeti.IsPermutationEquivalent (TauCeti.simplexCode F V)
      (TauCeti.simplexCodeWith F W rep) := by
    rw [TauCeti.isPermutationEquivalent_iff]; refine ⟨e, ?_⟩; ext w
    rw [Submodule.mem_map_equiv, TauCeti.mem_simplexCode, TauCeti.mem_simplexCodeWith]
    refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.comp L.symm.toLinearMap, ?_⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp L.toLinearMap, ?_⟩⟩
    · ext q; simpa [rep] using congrFun hφ (e.symm q)
    · subst hψ; ext q; simp [rep]
  exact hperm.isMonomialEquivalent.trans
    (TauCeti.isMonomialEquivalent_simplexCodeWith F W hrep).symm

/-- Monomial equivalence between `traceSimplexCode F K b` and `TauCeti.simplexCode F K`. -/
theorem traceSimplexCode_isMonomialEquivalent_simplexCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤)
    (b : Fin ((Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb : ∀ i, b i ∈ traceCoset F α i.1) :
    TauCeti.IsMonomialEquivalent (traceSimplexCode F K b) (TauCeti.simplexCode F K) := by
  let _ := Fintype.ofFinite K; let _ : Fintype (Projectivization F K) := Fintype.ofFinite _
  let f : Fin ((Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1)) →
      Projectivization F K := fun i ↦ Projectivization.mk F (b i : K) (b i).ne_zero
  have hf_inj : Function.Injective f := fun i j hij ↦ by_contra fun hij_ne ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F (b i : K) (b j : K)
      (b i).ne_zero (b j).ne_zero).mp hij
    obtain ⟨a, ha⟩ := hb j
    exact Set.disjoint_left.mp (pairwise_disjoint_traceCoset hα (by simp) (by simp)
      (fun h ↦ hij_ne (Fin.ext h))) (hb i) ⟨a * u, by
        rw [show b i = b j * Units.map (algebraMap F K : F →* K) u from Units.ext <| by
            simpa [Units.smul_def, Algebra.smul_def, mul_comm] using hu.symm,
          ha, map_mul, mul_assoc]⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, card_projectivization_eq F K]⟩)
  choose u hu_eq using fun i ↦ show ∃ u : Fˣ, (u : F) • (b i : K) = (e i).rep by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F (e i).rep (b i : K)
      (e i).rep_ne_zero (b i).ne_zero).mp (e i).mk_rep
    exact ⟨u, by simpa [Units.smul_def] using hu⟩
  let toDual := (Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)
  rw [TauCeti.isMonomialEquivalent_iff]; refine ⟨u, e, ?_⟩; ext w
  rw [Submodule.mem_map_equiv, TauCeti.mem_simplexCode, mem_traceSimplexCode]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨toDual a, funext fun p ↦ ?_⟩,
      fun ⟨φ, hφ⟩ ↦ ⟨toDual.symm φ, funext fun i ↦ ?_⟩⟩
  · have hp := congrFun ha (e.symm p); rw [TauCeti.projectiveEvalLinearMap_apply]
    conv_lhs => rw [← e.apply_symm_apply p, ← hu_eq (e.symm p), map_smul, smul_eq_mul]
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, ← traceSimplexEval_apply, hp,
      TauCeti.monomialEquiv_symm_apply, e.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
  · simp only [← hφ, TauCeti.monomialEquiv_symm_apply]
    rw [TauCeti.projectiveEvalLinearMap_apply, ← hu_eq i, map_smul, smul_eq_mul,
      traceSimplexEval_apply, ← Algebra.traceForm_apply (R := F) (S := K),
      LinearMap.BilinForm.apply_toDual_symm_apply, ← mul_assoc, Units.inv_mul, one_mul]

/-- Monomial equivalence between `traceSimplexCode F K b` and
`TauCeti.simplexCode F (Fin m → F)`. -/
theorem traceSimplexCode_isMonomialEquivalent_simplexCode_fin (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤)
    {m : ℕ} (hm : Module.finrank F K = m)
    (b : Fin ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb : ∀ i, b i ∈ traceCoset F α i.1) :
    TauCeti.IsMonomialEquivalent (traceSimplexCode F K b)
      (TauCeti.simplexCode F (Fin m → F)) := by
  subst hm
  exact (traceSimplexCode_isMonomialEquivalent_simplexCode F K hα b hb).trans
    (simplexCode_isMonomialEquivalent_of_linearEquiv
      (LinearEquiv.ofFinrankEq K (Fin (Module.finrank F K) → F) (by simp)))

/-- Different choices of `α₁, α₂` and `b₁, b₂` yield monomially equivalent trace Simplex codes. -/
theorem traceSimplexCode_isMonomialEquivalent_across_choices (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α₁ α₂ : Kˣ}
    (hα₁ : Subgroup.zpowers α₁ = ⊤) (hα₂ : Subgroup.zpowers α₂ = ⊤)
    (b₁ b₂ : Fin ((Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb₁ : ∀ i, b₁ i ∈ traceCoset F α₁ i.1) (hb₂ : ∀ i, b₂ i ∈ traceCoset F α₂ i.1) :
    TauCeti.IsMonomialEquivalent (traceSimplexCode F K b₁) (traceSimplexCode F K b₂) :=
  (traceSimplexCode_isMonomialEquivalent_simplexCode F K hα₁ b₁ hb₁).trans
    (traceSimplexCode_isMonomialEquivalent_simplexCode F K hα₂ b₂ hb₂).symm

/-- **Parameters and weight enumerator of the trace Simplex code** (`main.tex:683–685`). -/
theorem traceSimplexCode_parameters (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤)
    {m : ℕ} (hm : Module.finrank F K = m)
    (b : Fin ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb : ∀ i, b i ∈ traceCoset F α i.1) :
    let q := Fintype.card F; let n := (q ^ m - 1) / (q - 1)
    let S := (traceSimplexCode F K b : Set (Fin n → F))
    Module.finrank F (traceSimplexCode F K b) = m ∧ S.hammingMinDist = q ^ (m - 1) ∧
      S.weightPolynomial = 1 + Polynomial.C ((q ^ m : ℤ) - 1) * Polynomial.X ^ (q ^ (m - 1)) ∧
      S.weightEnumerator = MvPolynomial.X 0 ^ n +
        MvPolynomial.C ((q ^ m : ℤ) - 1) * MvPolynomial.X 0 ^ (n - q ^ (m - 1)) *
          MvPolynomial.X 1 ^ (q ^ (m - 1)) := by
  subst hm; dsimp only; let _ : Fintype (Projectivization F K) := Fintype.ofFinite _
  have heq := traceSimplexCode_isMonomialEquivalent_simplexCode F K hα b hb
  exact ⟨by rw [heq.finrank_eq, TauCeti.finrank_simplexCode],
    by rw [heq.hammingMinDist_eq, TauCeti.hammingMinDist_simplexCode],
    by rw [← Set.aeval_weightEnumerator, heq.weightEnumerator_eq, Set.aeval_weightEnumerator,
      simplexCode_weightPolynomial],
    by rw [heq.weightEnumerator_eq, simplexCode_weightEnumerator, card_projectivization_eq F K]⟩

/-- Monomial equivalence between `traceHammingCode F K b` and
`TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem traceHammingCode_isMonomialEquivalent_projectiveHammingCode (F K : Type*)
    [Field F] [Fintype F] [Field K] [Finite K] [Algebra F K] {α : Kˣ}
    (hα : Subgroup.zpowers α = ⊤) {m : ℕ} (hm : Module.finrank F K = m)
    [Fintype (Projectivization F (Fin m → F))]
    (b : Fin ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb : ∀ i, b i ∈ traceCoset F α i.1) :
    TauCeti.IsMonomialEquivalent (traceHammingCode F K b)
      (TauCeti.projectiveHammingCode F (Fin m → F)) := by
  rw [traceHammingCode_def, ← TauCeti.euclideanDual_simplexCode]
  exact (traceSimplexCode_isMonomialEquivalent_simplexCode_fin F K hα hm b hb).euclideanDual

/-- Different choices of `α₁, α₂` and `b₁, b₂` yield monomially equivalent trace Hamming codes. -/
theorem traceHammingCode_isMonomialEquivalent_across_choices (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {α₁ α₂ : Kˣ}
    (hα₁ : Subgroup.zpowers α₁ = ⊤) (hα₂ : Subgroup.zpowers α₂ = ⊤)
    (b₁ b₂ : Fin ((Fintype.card F ^ Module.finrank F K - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb₁ : ∀ i, b₁ i ∈ traceCoset F α₁ i.1) (hb₂ : ∀ i, b₂ i ∈ traceCoset F α₂ i.1) :
    TauCeti.IsMonomialEquivalent (traceHammingCode F K b₁) (traceHammingCode F K b₂) :=
  (traceSimplexCode_isMonomialEquivalent_across_choices F K hα₁ hα₂ b₁ b₂ hb₁ hb₂).euclideanDual

/-- **Parameters of the trace Hamming code** (`main.tex:691–692`). -/
theorem traceHammingCode_parameters (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Finite K] [Algebra F K] {α : Kˣ} (hα : Subgroup.zpowers α = ⊤)
    {m : ℕ} (hm : Module.finrank F K = m) (hm2 : 2 ≤ m)
    (b : Fin ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) → Kˣ)
    (hb : ∀ i, b i ∈ traceCoset F α i.1) :
    let q := Fintype.card F; let n := (q ^ m - 1) / (q - 1)
    Module.finrank F (traceHammingCode F K b) = n - m ∧
      (traceHammingCode F K b : Set (Fin n → F)).hammingMinDist = 3 := by
  dsimp only; let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  have heq := traceHammingCode_isMonomialEquivalent_projectiveHammingCode F K hα hm b hb
  exact ⟨by rw [heq.finrank_eq, TauCeti.finrank_projectiveHammingCode,
    card_projectivization F m, Module.finrank_fin_fun],
    by rw [heq.hammingMinDist_eq, TauCeti.hammingMinDist_projectiveHammingCode (by simp [hm2])]⟩

end TraceConstruction

/-! ### 3. Parity-check matrix construction and `[n, n - m, 3]_q` uniqueness (Section 4.1) -/

section ParityCheckAndUniqueness

/-- A matrix `H : Matrix ρ ι F` is a projective parity-check matrix if every column is nonzero
and no two distinct columns are scalar multiples. -/
def IsProjectiveParityCheckMatrix {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) : Prop :=
  (∀ j : ι, H.col j ≠ 0) ∧ ∀ ⦃j₁ j₂ : ι⦄, j₁ ≠ j₂ → ∀ a : F, a • H.col j₁ ≠ H.col j₂

/-- Definitional expansion of `IsProjectiveParityCheckMatrix`. -/
theorem isProjectiveParityCheckMatrix_def {F ρ ι : Type*} [Field F] (H : Matrix ρ ι F) :
    IsProjectiveParityCheckMatrix H ↔
      (∀ j : ι, H.col j ≠ 0) ∧ ∀ ⦃j₁ j₂ : ι⦄, j₁ ≠ j₂ → ∀ a : F, a • H.col j₁ ≠ H.col j₂ := by
  exact Iff.rfl

/-- For `[Nontrivial ι]`, `IsProjectiveParityCheckMatrix H` is equivalent to pairwise `F`-linear
independence of distinct columns. -/
theorem isProjectiveParityCheckMatrix_iff_linearIndependent {F ρ ι : Type*} [Field F]
    [Nontrivial ι] (H : Matrix ρ ι F) :
    IsProjectiveParityCheckMatrix H ↔
      ∀ ⦃j₁ j₂ : ι⦄, j₁ ≠ j₂ → LinearIndependent F ![H.col j₁, H.col j₂] := by
  refine ⟨fun ⟨hcol, hpair⟩ j₁ j₂ hj ↦ Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_,
    fun hli ↦ ⟨fun j ↦ (exists_ne j).elim fun _ hj ↦ (hli hj).ne_zero 1,
      fun j₁ j₂ hj a ha ↦ by simpa using (Fintype.linearIndependent_iff.mp (hli hj) ![a, -1]
        (by simp [Fin.sum_univ_two, ha])) 1⟩⟩
  have hsum : c 0 • H.col j₁ + c 1 • H.col j₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by_contra fun h1 ↦ by
    have hmul := congrArg ((c 1)⁻¹ • ·) hsum
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero,
      add_eq_zero_iff_neg_eq, ← neg_smul] at hmul; exact hpair hj _ hmul
  intro k; fin_cases k
  · rw [hc1, zero_smul, add_zero, smul_eq_zero] at hsum; exact hsum.resolve_right (hcol j₁)
  · exact hc1

/-- Parity-check matrix `H_{(q, m)}` whose columns are given by `rep`. -/
def projectiveParityCheckMatrix (F : Type*) [Field F] (m : ℕ)
    (rep : Projectivization F (Fin m → F) → (Fin m → F)) :
    Matrix (Fin m) (Projectivization F (Fin m → F)) F := Matrix.of fun r p ↦ rep p r

/-- Definitional expansion of `projectiveParityCheckMatrix`. -/
theorem projectiveParityCheckMatrix_def (F : Type*) [Field F] (m : ℕ)
    (rep : Projectivization F (Fin m → F) → (Fin m → F)) :
    projectiveParityCheckMatrix F m rep = Matrix.of fun r p ↦ rep p r := by rfl

/-- Entrywise evaluation of `projectiveParityCheckMatrix`. -/
@[simp, grind =]
theorem projectiveParityCheckMatrix_apply (F : Type*) [Field F] (m : ℕ)
    (rep : Projectivization F (Fin m → F) → (Fin m → F))
    (r : Fin m) (p : Projectivization F (Fin m → F)) :
    projectiveParityCheckMatrix F m rep r p = rep p r := by rfl

/-- Column evaluation of `projectiveParityCheckMatrix`. -/
@[simp]
theorem projectiveParityCheckMatrix_col (F : Type*) [Field F] (m : ℕ)
    (rep : Projectivization F (Fin m → F) → (Fin m → F))
    (p : Projectivization F (Fin m → F)) :
    (projectiveParityCheckMatrix F m rep).col p = rep p := by rfl

/-- Any valid representative map `rep` makes `projectiveParityCheckMatrix F m rep` a projective
parity-check matrix. -/
theorem isProjectiveParityCheckMatrix_projectiveParityCheckMatrix (F : Type*) [Field F] (m : ℕ)
    {rep : Projectivization F (Fin m → F) → (Fin m → F)}
    (hrep : ∀ p : Projectivization F (Fin m → F),
      ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p) :
    IsProjectiveParityCheckMatrix (projectiveParityCheckMatrix F m rep) := by
  refine ⟨fun p ↦ (hrep p).1, fun p₁ p₂ hp a ha ↦ ?_⟩
  simp only [projectiveParityCheckMatrix_col] at ha
  have hmk := (Projectivization.mk_eq_mk_iff' F (rep p₂) (rep p₁) (hrep p₂).1 (hrep p₁).1).mpr
    ⟨a, ha⟩
  rw [(hrep p₁).2, (hrep p₂).2] at hmk; exact hp hmk.symm

/-- With `Projectivization.rep`,
`(projectiveParityCheckMatrix F m Projectivization.rep).checkedBy` equals
`TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem checkedBy_projectiveParityCheckMatrix_eq (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    (projectiveParityCheckMatrix F m Projectivization.rep).checkedBy =
      TauCeti.projectiveHammingCode F (Fin m → F) := by
  ext x; rw [Matrix.mem_checkedBy_iff, TauCeti.mem_projectiveHammingCode_iff]
  constructor <;> intro h <;> ext r <;> simpa [Matrix.mulVec, dotProduct, mul_comm,
    Finset.sum_apply, Pi.smul_apply] using congrFun h r

/-- Any projective parity-check matrix `H : Matrix (Fin m) ι F` with `|ι| = (q^m - 1)/(q - 1)`
checks a code monomially equivalent to `TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem checkedBy_isMonomialEquivalent_projectiveHammingCode_of_isProjective
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {m : ℕ}
    {H : Matrix (Fin m) ι F} (hH : IsProjectiveParityCheckMatrix H)
    (hlen : Fintype.card ι = (Fintype.card F ^ m - 1) / (Fintype.card F - 1))
    [Fintype (Projectivization F (Fin m → F))] :
    TauCeti.IsMonomialEquivalent H.checkedBy (TauCeti.projectiveHammingCode F (Fin m → F)) := by
  let f : ι → Projectivization F (Fin m → F) := fun j ↦ Projectivization.mk F (H.col j) (hH.1 j)
  have hf_inj : Function.Injective f := fun j₁ j₂ hij ↦ by_contra fun hne ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ (hH.1 j₁) (hH.1 j₂)).mp hij
    exact hH.2 (Ne.symm hne) u (by simpa [Units.smul_def] using hu)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hlen.trans (card_projectivization F m).symm⟩)
  choose u hu_eq using fun j ↦ show ∃ u : Fˣ, (u : F) • (e j).rep = H.col j by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ (hH.1 j) (e j).rep_ne_zero).mp
      (e j).mk_rep.symm
    exact ⟨u, by simpa [Units.smul_def] using hu⟩
  rw [TauCeti.isMonomialEquivalent_iff]; refine ⟨u, e, ?_⟩; ext y
  rw [Submodule.mem_map_equiv, TauCeti.mem_projectiveHammingCode_iff, Matrix.mem_checkedBy_iff]
  rw [show (∑ p : Projectivization F (Fin m → F), y p • p.rep) =
      H *ᵥ ((TauCeti.monomialEquiv u e).symm y) by
    rw [← e.sum_comp]; ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      TauCeti.monomialEquiv_symm_apply, Units.val_inv_eq_inv_val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : (u j : F) * (e j).rep r = H r j := by
      simpa [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using congrFun (hu_eq j) r
    rw [← hcol, mul_right_comm (u j : F), ← mul_assoc (u j : F), mul_inv_cancel₀ (u j).ne_zero,
      one_mul]]

/-- Parameters `[n, n - m, 3]` for `H.checkedBy` when `H` is a projective parity-check matrix
with `2 ≤ m` and `|ι| = (q^m - 1)/(q - 1)`. -/
theorem checkedBy_parameters_of_isProjectiveParityCheckMatrix
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {m : ℕ} (hm : 2 ≤ m)
    {H : Matrix (Fin m) ι F} (hH : IsProjectiveParityCheckMatrix H)
    (hlen : Fintype.card ι = (Fintype.card F ^ m - 1) / (Fintype.card F - 1)) :
    Module.finrank F H.checkedBy = Fintype.card ι - m ∧
      (H.checkedBy : Set (ι → F)).hammingMinDist = 3 := by
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  have heq := checkedBy_isMonomialEquivalent_projectiveHammingCode_of_isProjective hH hlen
  exact ⟨by rw [heq.finrank_eq, TauCeti.finrank_projectiveHammingCode,
      (card_projectivization F m).trans hlen.symm, Module.finrank_fin_fun],
    by rw [heq.hammingMinDist_eq, TauCeti.hammingMinDist_projectiveHammingCode (by simp [hm])]⟩

private lemma card_projectivization_eq_geom_sum (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    Fintype.card (Projectivization F (Fin m → F)) = ∑ i ∈ Finset.range m, Fintype.card F ^ i := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F (Fin m → F)
    (Module.finrank_fin_fun F), Nat.card_eq_fintype_card]

/-- **Uniqueness of the projective Hamming code** (`[HP03, Theorem 1.8.2]`, `main.tex:702`):
any `[n, n - m, ≥ 3]_q` linear code over finite `F` with `n = (q^m - 1) / (q - 1)` (`m ≥ 2`)
is monomially equivalent to `TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem isMonomialEquivalent_projectiveHammingCode_of_parameters
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {m : ℕ} (hm : 2 ≤ m)
    [Fintype (Projectivization F (Fin m → F))] (C : TauCeti.LinearCode F ι)
    (hlen : Fintype.card ι = (Fintype.card F ^ m - 1) / (Fintype.card F - 1))
    (hdim : Module.finrank F C = Fintype.card ι - m)
    (hdist : 3 ≤ (C : Set (ι → F)).hammingMinDist) :
    TauCeti.IsMonomialEquivalent C (TauCeti.projectiveHammingCode F (Fin m → F)) := by
  classical
  have hm_lt : m < Fintype.card ι := by
    rw [hlen, ← card_projectivization F m, card_projectivization_eq_geom_sum]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc m = ∑ _i ∈ Finset.range m, 1 := by simp
      _ < ∑ i ∈ Finset.range m, Fintype.card F ^ i := Finset.sum_lt_sum (fun i _ ↦
        Nat.one_le_pow i _ (by omega)) ⟨1, Finset.mem_range.mpr (by omega), by simp; omega⟩
  have hdual_dim : Module.finrank F (Submodule.euclideanDual C) = m := by
    have := Submodule.finrank_add_finrank_euclideanDual C; omega
  let b := (Module.finBasis F (Submodule.euclideanDual C)).reindex (finCongr hdual_dim)
  let H : Matrix (Fin m) ι F := Matrix.of fun r j ↦ (b r : ι → F) j
  have hchk : H.checkedBy = C := by
    rw [← Submodule.euclideanDual_euclideanDual C]; ext x
    rw [Matrix.mem_checkedBy_iff, Submodule.mem_euclideanDual]
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ funext fun r ↦ hx (b r : ι → F) (b r).2⟩
    rw [show y = ∑ r : Fin m, (b.repr ⟨y, hy⟩ r) • (b r : ι → F) by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm, sum_dotProduct]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, show (b r : ι → F) ⬝ᵥ x = (H *ᵥ x) r from rfl]
      simp [congrFun hx r]
  have hwt := (Set.le_hammingMinDist_iff_hammingNorm fun h0 ↦ by
    have hC : C = ⊥ := Submodule.toAddSubgroup_injective h0
    rw [hC, finrank_bot] at hdim; omega).mp hdist
  have hH : IsProjectiveParityCheckMatrix H := by
    refine ⟨fun j hcol ↦ ?_, fun j₁ j₂ hj a ha ↦ ?_⟩
    · have hmem : (Pi.single j (1 : F) : ι → F) ∈ C := by
        rw [← hchk, Matrix.mem_checkedBy_iff]; ext r
        simpa [Matrix.mulVec_single_one] using congrFun hcol r
      have hle := hwt (Pi.single j (1 : F)) hmem (by simp)
      have : hammingNorm (Pi.single j (1 : F) : ι → F) ≤ 1 :=
        (Function.card_hammingSupport _).symm.trans_le <| (Finset.card_le_card (t := {j})
          fun i hi ↦ by_contra fun hne ↦ Function.mem_hammingSupport.mp hi
            (Pi.single_eq_of_ne (by simpa using hne) 1)).trans (by simp)
      omega
    · let x : ι → F := a • (Pi.single j₁ (1 : F) : ι → F) - Pi.single j₂ (1 : F)
      have hmem : x ∈ C := by
        rw [← hchk, Matrix.mem_checkedBy_iff]; ext r
        simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        simpa [Matrix.col_apply] using sub_eq_zero.mpr (congrFun ha r)
      have hle := hwt x hmem fun h0 ↦ by simpa [x, hj.symm] using congrFun h0 j₂
      have : hammingNorm x ≤ 2 := (Function.card_hammingSupport _).symm.trans_le <|
        (Finset.card_le_card (t := {j₁, j₂}) fun i hi ↦ by
          by_contra hnin; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
          exact Function.mem_hammingSupport.mp hi (by simp [x, hnin.1, hnin.2])).trans
          Finset.card_le_two
      omega
  rw [← hchk]; exact checkedBy_isMonomialEquivalent_projectiveHammingCode_of_isProjective hH hlen

end ParityCheckAndUniqueness

/-! ### 4. Relation to projective Reed–Muller codes (`\label{thm-july191}`) -/

section PRMRelation

/-- Every Simplex code is monomially equivalent to the canonical first-order projective
Reed–Muller code `ProjectiveReedMuller.code F n 1` (literally equal to
`ProjectiveReedMuller.codeWith F n 1 Projectivization.rep`). -/
theorem simplexCode_isMonomialEquivalent_prmCode_one (F : Type*) [Field F] [DecidableEq F]
    (n : ℕ) :
    TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F (Fin (n + 1) → F))
      (ProjectiveReedMuller.code F n 1) :=
  (ProjectiveReedMuller.code_one_isMonomialEquivalent_simplexCode F n).symm

/-- Unconditional dual characterization: `projectiveHammingCode F (Fin (n + 1) → F)` equals
`(ProjectiveReedMuller.codeWith F n 1 Projectivization.rep).euclideanDual` for all fields `F`. -/
theorem projectiveHammingCode_eq_euclideanDual_codeWith_one (F : Type*) [Field F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    TauCeti.projectiveHammingCode F (Fin (n + 1) → F) =
      Submodule.euclideanDual (ProjectiveReedMuller.codeWith F n 1 Projectivization.rep) := by
  rw [ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode, TauCeti.euclideanDual_simplexCode]

/-- When `3 ≤ |F|` and `1 ≤ n` (`m = n + 1 ≥ 2`), `projectiveHammingCode F (Fin (n + 1) → F)`
equals `ProjectiveReedMuller.codeWith F n (n * (|F| - 1) - 1) Projectivization.rep`. -/
theorem projectiveHammingCode_eq_codeWith_prmCode (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hq : 3 ≤ Fintype.card F) (hn : 1 ≤ n)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    TauCeti.projectiveHammingCode F (Fin (n + 1) → F) =
      ProjectiveReedMuller.codeWith F n (n * (Fintype.card F - 1) - 1) Projectivization.rep := by
  rw [projectiveHammingCode_eq_euclideanDual_codeWith_one]
  exact ProjectiveReedMuller.euclideanDual_codeWith_of_not_dvd F (by decide)
    (Nat.mul_pos hn (by omega))
    (fun hdvd ↦ by have := Nat.le_of_dvd (by decide) hdvd; omega)
    fun P ↦ ⟨P.rep_ne_zero, P.mk_rep⟩

/-- **`\label{thm-july191}` (repaired for `3 ≤ |F|`)**: for `3 ≤ |F|` and `1 ≤ n`
(`m = n + 1 ≥ 2`), `projectiveHammingCode F (Fin (n + 1) → F)` is monomially equivalent to
canonical `ProjectiveReedMuller.code F n (n * (|F| - 1) - 1)`. -/
theorem projectiveHammingCode_isMonomialEquivalent_prmCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hq : 3 ≤ Fintype.card F) (hn : 1 ≤ n)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    TauCeti.IsMonomialEquivalent (TauCeti.projectiveHammingCode F (Fin (n + 1) → F))
      (ProjectiveReedMuller.code F n (n * (Fintype.card F - 1) - 1)) := by
  rw [← TauCeti.euclideanDual_simplexCode]
  have heq :=
    (ProjectiveReedMuller.code_one_isMonomialEquivalent_simplexCode F n).symm.euclideanDual
  rwa [ProjectiveReedMuller.euclideanDual_code_of_not_dvd (by decide)
    (Nat.mul_pos hn (by omega))
    (fun hdvd ↦ by have := Nat.le_of_dvd (by decide) hdvd; omega)] at heq

/-- **Counterexample to `\label{thm-july191}` in the binary case (`(q, m) = (2, 3)`, `n = 2`)**:
`projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)` (`[7, 4, 3]_2`) is not monomially equivalent to
`ProjectiveReedMuller.code (ZMod 2) 2 (2 * (|ZMod 2| - 1) - 1)` (`[7, 3, 4]_2`), nor to
`ProjectiveReedMuller.code (ZMod 2) 2 h` for any `h : ℕ`. -/
theorem thm_july191_binary_counterexample :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)),
      ¬ TauCeti.IsMonomialEquivalent (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2))
        (ProjectiveReedMuller.code (ZMod 2) 2
          (2 * (Fintype.card (ZMod 2) - 1) - 1)) ∧
      ¬ ∃ h : ℕ, TauCeti.IsMonomialEquivalent
        (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2))
        (ProjectiveReedMuller.code (ZMod 2) 2 h) := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  have hdimH :
      Module.finrank (ZMod 2) (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)) = 4 := by
    rw [TauCeti.finrank_projectiveHammingCode, card_projectivization, ZMod.card,
      Module.finrank_fin_fun]
    decide
  have hno : ∀ h : ℕ, Module.finrank (ZMod 2) (ProjectiveReedMuller.code (ZMod 2) 2 h) ≠ 4 :=
    fun h ↦ by
      rcases Nat.lt_trichotomy h 1 with h0 | rfl | h2
      · obtain rfl : h = 0 := by omega
        rw [ProjectiveReedMuller.finrank_code_zero]
        decide
      · rw [ProjectiveReedMuller.finrank_code (ZMod 2) 2 (by decide), ZMod.card]
        decide
      · rw [ProjectiveReedMuller.finrank_code_eq_card_reducedHomExponents (ZMod 2) 2 (by omega),
          ZMod.card]
        have hfr := ProjectiveReedMuller.finrank_code_eq_card_reducedHomExponents
          (ZMod 2) 2 (k := 2) (by decide)
        rw [ZMod.card, ProjectiveReedMuller.finrank_code (ZMod 2) 2 (by decide), ZMod.card] at hfr
        have h6 : 6 ≤ #(ProjectiveReedMuller.reducedHomExponents 2 2 h) :=
          (by rw [← hfr]; decide : 6 ≤ #(ProjectiveReedMuller.reducedHomExponents 2 2 2)).trans
            (Finset.card_le_card fun e he ↦ by
              rw [ProjectiveReedMuller.mem_reducedHomExponents_iff] at he ⊢
              exact ⟨he.1, he.2.1, he.2.2.1.trans (by omega), by
                rw [show 2 - 1 = 1 by rfl, Nat.mod_one, Nat.mod_one]⟩)
        omega
  exact ⟨inferInstance, fun heq ↦ hno _ (heq.finrank_eq.symm.trans hdimH),
    fun ⟨h, heq⟩ ↦ hno h (heq.finrank_eq.symm.trans hdimH)⟩

/-- **Sharp binary relation to projective Reed–Muller codes**: when `|F| = 2` and `1 ≤ n`
(`m = n + 1 ≥ 2`), `projectiveHammingCode F (Fin (n + 1) → F)` equals
`Submodule.span F {1} ⊔ ProjectiveReedMuller.code F n (n - 1)`. -/
theorem projectiveHammingCode_eq_sup_span_one_code_of_card_eq_two (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] {n : ℕ} (hq : Fintype.card F = 2) (hn : 1 ≤ n)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    TauCeti.projectiveHammingCode F (Fin (n + 1) → F) =
      Submodule.span F {(1 : Projectivization F (Fin (n + 1) → F) → F)} ⊔
        ProjectiveReedMuller.code F n (n - 1) := by
  rw [← TauCeti.euclideanDual_simplexCode, ← ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode,
    ← ProjectiveReedMuller.code_eq_codeWith_rep_of_card_eq_two hq n 1,
    ProjectiveReedMuller.euclideanDual_code_of_dvd (by decide) (by simp [hq, hn]) (by simp [hq]),
    hq]
  simp

end PRMRelation

/-! ### 5. Weight distribution of projective Hamming codes (`\label{lem-HCwt}`) -/

section HammingWeightDistribution

private lemma coeff_one_add_C_mul_X_pow (r : ℤ) (n k : ℕ) :
    ((1 + Polynomial.C r * Polynomial.X) ^ n).coeff k = r ^ k * (n.choose k : ℤ) := by
  rw [add_comm 1, add_pow]; simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
    ← Polynomial.lcoeff_apply, map_sum]; simp_rw [Polynomial.lcoeff_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_assoc, mul_comm (Polynomial.X ^ j), ← mul_assoc, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow], Finset.sum_ite_eq]
  split_ifs with hk <;>
    [rfl; rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]]

private lemma card_proj_split_sub {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ (m - 1) - 1) / (q - 1) + q ^ (m - 1) = (q ^ m - 1) / (q - 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq)
  rw [Nat.add_mul, mul_sub_one_div_sub_one, mul_sub_one_div_sub_one]
  have hpow_m : q ^ (m - 1) * q = q ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ (m - 1) from Nat.one_le_pow _ _ (by omega),
    show 1 ≤ q ^ m from Nat.one_le_pow _ _ (by omega)]
  linear_combination (by exact_mod_cast hpow_m : (q ^ (m - 1) : ℤ) * q = q ^ m)

/-- **Weight distribution of `TauCeti.projectiveHammingCode`** (`\label{lem-HCwt}`,
`main.tex:725–733`): exact binomial formula for `q^m * A_k(H_{(q, m)})` for all `k : ℕ`. -/
theorem weightDistribution_projectiveHammingCode_mul (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) [Fintype (Projectivization F (Fin m → F))] (k : ℕ) :
    let q := Fintype.card F
    let a := (q ^ (m - 1) - 1) / (q - 1)
    let b := q ^ (m - 1)
    (q ^ m : ℤ) * ((TauCeti.projectiveHammingCode F (Fin m → F) :
        Set (Projectivization F (Fin m → F) → F)).weightDistribution k : ℤ) =
      ∑ p ∈ ((Finset.Iic a ×ˢ Finset.Iic b).filter fun p ↦ p.1 + p.2 = k),
        (a.choose p.1 : ℤ) * (b.choose p.2 : ℤ) *
          (((q : ℤ) - 1) ^ k + (-1 : ℤ) ^ p.2 * ((q : ℤ) - 1) ^ p.1 * ((q : ℤ) ^ m - 1)) := by
  dsimp only; set q := Fintype.card F; set a := (q ^ (m - 1) - 1) / (q - 1)
  set b := q ^ (m - 1); set n := Fintype.card (Projectivization F (Fin m → F))
  have hab : a + b = n := (card_proj_split_sub Fintype.one_lt_card hm).trans
    (card_projectivization F m).symm
  have hev := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)])
    (Submodule.natCard_mul_weightEnumerator_euclideanDual (TauCeti.simplexCode F (Fin m → F)))
  have hvars : (fun i ↦ MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)]
      (![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) =
      ![1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X, 1 - Polynomial.X] := by
    ext i; fin_cases i <;> simp [q]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [TauCeti.euclideanDual_simplexCode, TauCeti.natCard_simplexCode, Module.finrank_fin_fun,
    map_mul, map_natCast, Set.aeval_weightEnumerator, MvPolynomial.comp_aeval_apply, hvars,
    simplexCode_weightEnumerator F, Module.finrank_fin_fun, Nat.sub_eq_of_eq_add hab.symm] at hev
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, MvPolynomial.aeval_C, Polynomial.algebraMap_eq] at hev
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff k) hev
  rw [Polynomial.coeff_natCast_mul, Set.coeff_weightPolynomial, Nat.cast_pow] at hcoeff
  rw [hcoeff]; change (((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ n +
    Polynomial.C ((q : ℤ) ^ m - 1) * (1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ a *
      (1 - Polynomial.X) ^ b).coeff k) = _
  rw [← hab, pow_add, Polynomial.coeff_add, Polynomial.coeff_mul, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul,
    show (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X by
      simp [sub_eq_add_neg]]
  simp only [coeff_one_add_C_mul_X_pow]; rw [Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_subset (Finset.filter_subset
      (fun p ↦ p ∈ Finset.Iic a ×ˢ Finset.Iic b) (Finset.antidiagonal k))]
  · rw [show (Finset.antidiagonal k).filter (fun p ↦ p ∈ Finset.Iic a ×ˢ Finset.Iic b) =
        (Finset.Iic a ×ˢ Finset.Iic b).filter fun p ↦ p.1 + p.2 = k by
        ext p; simp [Finset.mem_antidiagonal, and_comm]]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2, pow_add]; ring
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, not_and, not_le] at hnot
    by_cases hpa : p.1 ≤ a
    · simp [Nat.choose_eq_zero_of_lt (hnot hp hpa)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : a < p.1)]

/-- Weight distribution formula (`\label{lem-HCwt}`) for any code monomially equivalent to
`TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem weightDistribution_projectiveHammingCode_mul_of_isMonomialEquivalent {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    [Fintype (Projectivization F (Fin m → F))] {C : TauCeti.LinearCode F ι}
    (hC : TauCeti.IsMonomialEquivalent C (TauCeti.projectiveHammingCode F (Fin m → F))) (k : ℕ) :
    let q := Fintype.card F; let a := (q ^ (m - 1) - 1) / (q - 1); let b := q ^ (m - 1)
    (q ^ m : ℤ) * ((C : Set (ι → F)).weightDistribution k : ℤ) =
      ∑ p ∈ ((Finset.Iic a ×ˢ Finset.Iic b).filter fun p ↦ p.1 + p.2 = k),
        (a.choose p.1 : ℤ) * (b.choose p.2 : ℤ) *
          (((q : ℤ) - 1) ^ k + (-1 : ℤ) ^ p.2 * ((q : ℤ) - 1) ^ p.1 * ((q : ℤ) ^ m - 1)) := by
  rw [hC.weightDistribution_eq k]; exact weightDistribution_projectiveHammingCode_mul F hm k

end HammingWeightDistribution

/-! ### 6. Support $2$-designs of Hamming and Simplex codes (`\label{thm-designresult192}`) -/

section DesignResults

/-- `pglPermSubgroup m F` sits inside the coordinate-permutation monomial automorphism group of
`TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem pglPermSubgroup_le_aut_projectiveHammingCode (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    ProjectiveReedMuller.pglPermSubgroup m F ≤
      (TauCeti.projectiveHammingCode F (Fin m → F)).coordPermMonomialAut := by
  cases m with
  | zero =>
    intro e _
    have he1 : e = 1 := by
      ext P
      exact (P.rep_ne_zero (Subsingleton.elim P.rep 0)).elim
    rw [he1]
    exact Subgroup.one_mem _
  | succ n =>
    rw [← TauCeti.euclideanDual_simplexCode, Submodule.coordPermMonomialAut_euclideanDual,
      ← ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode]
    exact ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut_codeWith fun P ↦
      ⟨P.rep_ne_zero, P.mk_rep⟩

/-- **Support $2$-designs of projective Hamming codes** (`\label{thm-designresult192}`, part 1):
for `2 ≤ m` and every `1 ≤ i` with `0 < A_i(H_{(q, m)})`, the support blocks form a simple
`2-(n, i, λ_i)` design (valid for all `q ≥ 2`, including binary). -/
theorem projectiveHammingCode_supportBlocks_isTDesign_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {m i : ℕ} (hm : 2 ≤ m) [Fintype (Projectivization F (Fin m → F))]
    (hi : 1 ≤ i)
    (hAi : 0 < (TauCeti.projectiveHammingCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).weightDistribution i) :
    ∃ l : ℕ, ((TauCeti.projectiveHammingCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).supportBlocks i).IsTDesign
      2 ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) i l := by
  obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hAi.ne'
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  have hle : 3 ≤ i := (TauCeti.hammingMinDist_projectiveHammingCode (F := F) (V := Fin m → F)
    (by simp [hm])) ▸ (hwt ▸ Set.hammingMinDist_le_hammingNorm
      (TauCeti.projectiveHammingCode F (Fin m → F)).zero_mem hx hx0)
  obtain ⟨l, hl⟩ := Submodule.supportBlocks_isTDesign_of_isMultiplyPretransitive
    (TauCeti.projectiveHammingCode F (Fin m → F))
    ((pglPermSubgroup_le_aut_projectiveHammingCode F m).trans
      (Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _))
    (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup m F)
    (by omega : 2 ≤ i) hAi.ne'
  exact ⟨l, by rwa [card_projectivization F m] at hl⟩

/-- **Support $2$-design of the Simplex code** (`\label{thm-designresult192}`, part 2):
for `2 ≤ m`, `(TauCeti.simplexCode F (Fin m → F)).supportBlocks (q^(m-1))` is a simple
`2-(n, q^(m-1), (q - 1) * q^(m - 2))` design. -/
theorem simplexCode_supportBlocks_isTDesign_two (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 2 ≤ m) [Fintype (Projectivization F (Fin m → F))] :
    let q := Fintype.card F
    ((TauCeti.simplexCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).supportBlocks (q ^ (m - 1))).IsTDesign
      2 ((q ^ m - 1) / (q - 1)) (q ^ (m - 1)) ((q - 1) * q ^ (m - 2)) := by
  classical
  dsimp only; set q := Fintype.card F; set n := (q ^ m - 1) / (q - 1); set k := q ^ (m - 1)
  have hq : 2 ≤ q := Fintype.one_lt_card; have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hk_pow0 : Fintype.card F ^ (m - 1) ≠ 0 := (pow_pos Fintype.card_pos _).ne'
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hAi : (TauCeti.simplexCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).weightDistribution k ≠ 0 := by
    rw [simplexCode_weightDistribution F k, Module.finrank_fin_fun]; dsimp only [k, q]
    simp only [hk_pow0, ↓reduceIte]
    exact (Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega))).ne'
  have haut : ProjectiveReedMuller.pglPermSubgroup m F ≤
      (TauCeti.simplexCode F (Fin m → F)).coordPermSemilinearAut := by
    refine le_trans ?_ (Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _)
    rw [← Submodule.coordPermMonomialAut_euclideanDual, TauCeti.euclideanDual_simplexCode]
    exact pglPermSubgroup_le_aut_projectiveHammingCode F m
  have hk_ge2 : 2 ≤ k := hq.trans (Nat.le_self_pow (by omega) q)
  obtain ⟨l, hl⟩ :=
    (TauCeti.simplexCode F (Fin m → F)).supportBlocks_isTDesign_of_isMultiplyPretransitive
      haut (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup m F) hk_ge2 hAi
  rw [card_projectivization F m] at hl
  have hB_card : #((TauCeti.simplexCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).supportBlocks k) = n := by
    have hB_mul := Submodule.card_supportBlocks_mul_pred_card_eq_weightDistribution
      (TauCeti.simplexCode F (Fin m → F)) hk_pos fun _ hc₁ _ hc₂ hsupp hcard ↦
        Submodule.exists_smul_eq_of_hammingSupport_eq_of_lt_hammingMinDist _ hk_pos (by
          rw [TauCeti.hammingMinDist_simplexCode, Module.finrank_fin_fun]
          exact Nat.sub_lt hk_pos (Nat.div_pos (by omega) (by omega))) hc₁ hc₂ hsupp hcard
    rw [simplexCode_weightDistribution F k, Module.finrank_fin_fun] at hB_mul
    dsimp only [k, q] at hB_mul; simp only [hk_pow0, ↓reduceIte] at hB_mul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq)
      (by rw [hB_mul, mul_sub_one_div_sub_one])
  have hn_pos : 0 < n := Nat.div_pos
    (Nat.sub_le_sub_right (Nat.le_self_pow (by omega) q) 1) (by omega)
  have h2 := congrArg (· * 2) (by simpa [hB_card] using hl.card_mul_choose_eq)
  rw [Nat.choose_two_right, Nat.choose_two_right, mul_assoc,
    Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd, mul_assoc,
    Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd] at h2
  have h3 : k * (k - 1) = l * (n - 1) :=
    Nat.eq_of_mul_eq_mul_left hn_pos (by simpa [mul_left_comm, mul_assoc] using h2)
  have h1 : n * (q - 1) = q ^ m - 1 := mul_sub_one_div_sub_one
  have h2' : q * k = q ^ m := by dsimp [k]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : q * q ^ (m - 2) = k := by
    dsimp [k]; rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℤ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hk_ge2).ne'
  have hl_eq : l = (q - 1) * q ^ (m - 2) := by
    zify [show 1 ≤ q by omega, hk_pos, hn_pos, Nat.one_le_pow m q (by omega)] at h1 h2' h3 hpow2 ⊢
    have hnm1 : ((n : ℤ) - 1) * (q - 1) = q * (k - 1) := by linear_combination h1 - h2'
    exact mul_right_cancel₀ (mul_ne_zero hq0 hk0) <| by
      calc (l : ℤ) * (q * (k - 1)) = (l : ℤ) * ((n - 1) * (q - 1)) := by rw [hnm1]
        _ = (k * (k - 1)) * (q - 1) := by rw [← mul_assoc, ← h3]
        _ = (q - 1) * q ^ (m - 2) * (q * (k - 1)) := by rw [← hpow2]; ring
  rwa [hl_eq] at hl

private lemma assmusMattson_simplex_filter_le_one (F : Type*) [Field F] [Finite F]
    [DecidableEq F] {m : ℕ} (hm : 2 ≤ m) [Fintype (Projectivization F (Fin m → F))] :
    #((Finset.Icc 1 (Fintype.card (Projectivization F (Fin m → F)) - 2)).filter fun j ↦
      (Submodule.euclideanDual (TauCeti.projectiveHammingCode F (Fin m → F)) :
        Set (Projectivization F (Fin m → F) → F)).weightDistribution j ≠ 0) ≤
      (TauCeti.projectiveHammingCode F (Fin m → F) :
        Set (Projectivization F (Fin m → F) → F)).hammingMinDist - 2 := by
  let _ := Fintype.ofFinite F
  rw [TauCeti.hammingMinDist_projectiveHammingCode (by simp [hm]),
    TauCeti.euclideanDual_projectiveHammingCode]
  refine (Finset.card_le_card (t := {Fintype.card F ^ (m - 1)}) fun j hj ↦ ?_).trans (by simp)
  rw [Finset.mem_filter, Finset.mem_Icc] at hj; have hne := hj.2
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [simplexCode_weightDistribution F j, Module.finrank_fin_fun,
    ite_eq_right_iff.mpr (by omega)] at hne
  split_ifs at hne with hjm <;> [exact Finset.mem_singleton.mpr hjm; exact (hne rfl).elim]

/-- **Weight-$3$ Assmus–Mattson $2$-design of the projective Hamming code** (`main.tex:747`):
for `2 ≤ m` and every finite field `F` (`|F| = q ≥ 2`), `(projectiveHammingCode).supportBlocks 3`
is a simple `2-(n, 3, q - 1)` design (a Steiner triple system when `q = 2`). -/
theorem projectiveHammingCode_weightThree_isTDesign_two (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 2 ≤ m) [Fintype (Projectivization F (Fin m → F))] :
    let q := Fintype.card F
    ((TauCeti.projectiveHammingCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).supportBlocks 3).IsTDesign
      2 ((q ^ m - 1) / (q - 1)) 3 (q - 1) := by
  classical
  dsimp only; set q := Fintype.card F; set H := TauCeti.projectiveHammingCode F (Fin m → F)
  set B := (H : Set (Projectivization F (Fin m → F) → F)).supportBlocks 3
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm_fin : 2 ≤ Module.finrank F (Fin m → F) := by simp [hm]
  have hmin : (H : Set (Projectivization F (Fin m → F) → F)).hammingMinDist = 3 :=
    TauCeti.hammingMinDist_projectiveHammingCode hm_fin
  have hn3 : 3 ≤ Fintype.card (Projectivization F (Fin m → F)) := by
    rw [card_projectivization_eq_geom_sum F m]
    have := Finset.sum_le_sum_of_subset (f := fun i ↦ Fintype.card F ^ i) (Finset.range_mono hm)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one] at this; omega
  obtain ⟨l, hl⟩ := Submodule.assmus_mattson_primal H (by decide : 1 ≤ 2) (by rw [hmin]; decide)
    (assmusMattson_simplex_filter_le_one F hm) (by rw [hmin])
    ((H.isGreatest_assmusMattsonBound (by rw [hmin]; decide)).2 ⟨hn3, by
      have : 1 ≤ (3 + Fintype.card F - 2) / (Fintype.card F - 1) :=
        Nat.div_pos (by omega) (by omega)
      rw [hmin]; omega⟩) <| by
      obtain ⟨x, hx, _, hnorm⟩ := Set.exists_hammingNorm_eq_hammingMinDist fun hbot ↦
        TauCeti.projectiveHammingCode_ne_bot (F := F) (V := Fin m → F) hm_fin
          (Submodule.toAddSubgroup_injective hbot)
      exact (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, hnorm.trans hmin⟩
  have hpair_eq : ∀ p₁ p₂ : Projectivization F (Fin m → F), p₁ ≠ p₂ →
      #(B.filter ({p₁, p₂} ⊆ ·)) = q - 1 := fun p₁ p₂ hp ↦ by
    have hpt_coeff : ∀ a₁ a₂ b₁ b₂ : F,
        a₁ • p₁.rep + a₂ • p₂.rep = b₁ • p₁.rep + b₂ • p₂.rep → a₁ = b₁ ∧ a₂ = b₂ :=
      fun a₁ a₂ b₁ b₂ heq ↦ by
        have h0 := Fintype.linearIndependent_iff.mp
          (Projectivization.linearIndependent_pair_iff_ne.mpr hp) ![a₁ - b₁, a₂ - b₂] <| by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
          rw [← add_sub_add_comm, heq, sub_self]
        exact ⟨sub_eq_zero.mp (h0 0), sub_eq_zero.mp (h0 1)⟩
    have hv_ne : ∀ a : Fˣ, p₁.rep + (a : F) • p₂.rep ≠ 0 := fun a h0 ↦
      one_ne_zero (hpt_coeff 1 (a : F) 0 0 (by simpa using h0)).1
    let pt : Fˣ → Projectivization F (Fin m → F) :=
      fun a ↦ Projectivization.mk F (p₁.rep + (a : F) • p₂.rep) (hv_ne a)
    have hpt_ne : ∀ a : Fˣ, pt a ≠ p₁ ∧ pt a ≠ p₂ := fun a ↦
      ⟨fun heq ↦ let ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ p₁.rep
          (hv_ne a) p₁.rep_ne_zero).mp (heq.trans p₁.mk_rep.symm)
        a.ne_zero (hpt_coeff 1 a c 0 (by simpa [Units.smul_def] using hc.symm)).2,
       fun heq ↦ let ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ p₂.rep
          (hv_ne a) p₂.rep_ne_zero).mp (heq.trans p₂.mk_rep.symm)
        one_ne_zero (hpt_coeff 1 a 0 c (by simpa [Units.smul_def] using hc.symm)).1⟩
    have hpt_inj : Function.Injective pt := fun a₁ a₂ heq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ (hv_ne a₁) (hv_ne a₂)).mp heq
      have ⟨hc1, hca⟩ := hpt_coeff c ((c : F) * a₂) 1 a₁
        (by simpa [Units.smul_def, smul_add, smul_smul] using hc)
      rw [hc1, one_mul] at hca; exact Units.ext hca.symm
    rw [← Fintype.card_units (α := F), ← Finset.card_univ]; refine Eq.symm ?_
    refine Finset.card_bij (fun a _ ↦ ({p₁, p₂, pt a} : Finset _)) ?_ ?_ ?_
    · intro a _; rw [Finset.mem_filter, Set.mem_supportBlocks]
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F _ (hv_ne a)
      let c : Projectivization F (Fin m → F) → F := fun p ↦
        if p = p₁ then 1 else if p = p₂ then (a : F) else if p = pt a then -(u⁻¹ : F) else 0
      have hc_mem : c ∈ H := by
        rw [TauCeti.mem_projectiveHammingCode_iff,
          ← Finset.sum_subset (Finset.subset_univ ({p₁, p₂, pt a} : Finset _))]
        · rw [Finset.sum_insert (by simp [hp, (hpt_ne a).1.symm]),
            Finset.sum_pair (hpt_ne a).2.symm]
          simp only [c, ↓reduceIte, hp.symm, (hpt_ne a).1, (hpt_ne a).2, one_smul]
          rw [← hu, Units.smul_def, neg_smul, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
          abel
        · intro p _ hnin; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
          simp [c, hnin.1, hnin.2.1, hnin.2.2]
      have hc_supp : Function.hammingSupport c = {p₁, p₂, pt a} := by
        ext p; simp only [Function.mem_hammingSupport, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hpc ↦ by_contra fun hnin ↦ ?_, ?_⟩
        · simp only [not_or] at hnin; simp [c, hnin.1, hnin.2.1, hnin.2.2] at hpc
        · rintro (rfl | rfl | rfl) <;> simp [c, hp.symm, (hpt_ne a).1, (hpt_ne a).2]
      refine ⟨⟨?_, c, hc_mem, hc_supp⟩, fun p hp_mem ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem ⊢; tauto⟩
      rw [Finset.card_insert_of_notMem (by simp [hp, (hpt_ne a).1.symm]),
        Finset.card_pair (hpt_ne a).2.symm]
    · intro a₁ _ a₂ _ heq
      have hmem : pt a₁ ∈ ({p₁, p₂, pt a₂} : Finset _) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h12 <;>
        [exact ((hpt_ne a₁).1 h1).elim; exact ((hpt_ne a₁).2 h2).elim; exact hpt_inj h12]
    · intro S hS; rw [Finset.mem_filter, Set.mem_supportBlocks] at hS
      obtain ⟨⟨hS3, c, hc_mem, rfl⟩, hsub⟩ := hS
      have hp1 : p₁ ∈ Function.hammingSupport c := hsub (by simp)
      have hp2 : p₂ ∈ Function.hammingSupport c := hsub (by simp)
      obtain ⟨p₃, hp3⟩ := Finset.card_eq_one.mp <| by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.symm, hp2⟩),
          Finset.card_erase_of_mem hp1, hS3]
      have hp3_mem : p₃ ∈ ((Function.hammingSupport c).erase p₁).erase p₂ := by rw [hp3]; simp
      have hsupp : Function.hammingSupport c = {p₁, p₂, p₃} := by
        rw [← Finset.insert_erase hp1,
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hp.symm, hp2⟩), hp3]
      have htot := (TauCeti.mem_projectiveHammingCode_iff F (Fin m → F)).mp hc_mem
      rw [← Finset.sum_subset (Finset.subset_univ (Function.hammingSupport c)) (fun p _ hnin ↦ by
            simp only [Function.mem_hammingSupport, not_not] at hnin; simp [hnin]), hsupp,
        Finset.sum_insert (by
          simp [hp, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3_mem)).1.symm]),
        Finset.sum_pair (Finset.mem_erase.mp hp3_mem).1.symm, ← add_assoc] at htot
      have hc1 : c p₁ ≠ 0 := Function.mem_hammingSupport.mp hp1
      let a : Fˣ := Units.mk0 ((c p₁)⁻¹ * c p₂)
        (mul_ne_zero (inv_ne_zero hc1) (Function.mem_hammingSupport.mp hp2))
      refine ⟨a, Finset.mem_univ a, ?_⟩
      have hmk := (Projectivization.mk_eq_mk_iff' F (p₁.rep + (a : F) • p₂.rep) p₃.rep
        (hv_ne a) p₃.rep_ne_zero).mpr ⟨-(c p₁)⁻¹ * c p₃, by
          have h1 := congrArg ((c p₁)⁻¹ • ·) htot
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero] at h1
          rw [neg_mul, neg_smul, eq_neg_of_add_eq_zero_right h1, neg_neg]; rfl⟩
      rw [p₃.mk_rep] at hmk; rw [show pt a = p₃ from hmk, hsupp]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := Finset.univ)
    (by simpa using (by omega : 2 ≤ Fintype.card (Projectivization F (Fin m → F))))
  obtain ⟨p₁, p₂, hp, -⟩ := Finset.card_eq_two.mp hT
  rwa [(hl.2.2.2 {p₁, p₂} (Finset.card_pair hp)).symm.trans (hpair_eq p₁ p₂ hp),
    card_projectivization F m] at hl

/-- **Weight-$4$ ternary Assmus–Mattson $2$-design** (`main.tex:748`, `3 ≤ m`):
for `3 ≤ m`, `(TauCeti.projectiveHammingCode (ZMod 3) (Fin m → ZMod 3)).supportBlocks 4` is a
simple `2-((3^m - 1)/2, 4, λ_m)` design. -/
theorem ternaryProjectiveHammingCode_weightFour_isTDesign_two {m : ℕ} (hm : 3 ≤ m)
    [Fintype (Projectivization (ZMod 3) (Fin m → ZMod 3))] :
    ∃ l : ℕ, ((TauCeti.projectiveHammingCode (ZMod 3) (Fin m → ZMod 3) :
      Set (Projectivization (ZMod 3) (Fin m → ZMod 3) → ZMod 3)).supportBlocks 4).IsTDesign
      2 ((3 ^ m - 1) / 2) 4 l := by
  classical
  set H := TauCeti.projectiveHammingCode (ZMod 3) (Fin m → ZMod 3)
  have hmin := TauCeti.hammingMinDist_projectiveHammingCode (F := ZMod 3) (V := Fin m → ZMod 3)
    (by rw [Module.finrank_fin_fun]; omega)
  let e : Fin 3 → Fin m → ZMod 3 := fun i ↦ Pi.single ⟨i.1, by omega⟩ 1
  let e₃ : Fin m → ZMod 3 := e 0 + e 1 + e 2
  have he : ∀ i : Fin 3, e i ≠ 0 := fun i ↦ by simp [e]
  have he₃ : e₃ ≠ 0 := fun h0 ↦ by simpa [e₃, e, Fin.ext_iff] using congrFun h0 ⟨0, by omega⟩
  let p : Fin 3 → Projectivization (ZMod 3) (Fin m → ZMod 3) :=
    fun i ↦ Projectivization.mk (ZMod 3) (e i) (he i)
  let p₃ := Projectivization.mk (ZMod 3) e₃ he₃
  have hp_ne : ∀ {i j : Fin 3}, i ≠ j → p i ≠ p j := fun {i j} hij heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ (he i) (he j)).mp heq
    simpa [e, Fin.ext_iff, Fin.val_injective.ne hij.symm] using congrFun hc ⟨i.1, by omega⟩
  have hp3_ne : ∀ i : Fin 3, p i ≠ p₃ := fun i heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ (he i) he₃).mp heq
    obtain ⟨j, hj⟩ := exists_ne i; have hval := congrFun hc ⟨j.1, by omega⟩
    fin_cases i <;> fin_cases j <;> simp_all [e₃, e, Fin.ext_iff, Units.smul_def]
  choose u hu using fun i : Fin 3 ↦ Projectivization.exists_smul_eq_mk_rep (ZMod 3) (e i) (he i)
  obtain ⟨u₃, hu₃⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) e₃ he₃
  let z : Projectivization (ZMod 3) (Fin m → ZMod 3) → ZMod 3 := fun q ↦
    if q = p 0 then ((u 0)⁻¹ : ZMod 3) else if q = p 1 then ((u 1)⁻¹ : ZMod 3)
    else if q = p 2 then ((u 2)⁻¹ : ZMod 3) else if q = p₃ then -(u₃⁻¹ : ZMod 3) else 0
  have ⟨hp01, hp02, hp12⟩ : p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 :=
    ⟨hp_ne (by decide), hp_ne (by decide), hp_ne (by decide)⟩
  have hz_mem : z ∈ H := by
    rw [TauCeti.mem_projectiveHammingCode_iff,
      ← Finset.sum_subset (Finset.subset_univ ({p 0, p 1, p 2, p₃} : Finset _))]
    · rw [Finset.sum_insert (by simp [hp01, hp02, hp3_ne 0]),
        Finset.sum_insert (by simp [hp12, hp3_ne 1]), Finset.sum_pair (hp3_ne 2)]
      dsimp only [z]; simp only [↓reduceIte, hp01.symm, hp02.symm, hp12.symm, (hp3_ne 0).symm,
        (hp3_ne 1).symm, (hp3_ne 2).symm]
      rw [← hu 0, ← hu 1, ← hu 2, ← hu₃]
      simp only [Units.smul_def, neg_smul, smul_smul, neg_mul, inv_mul_cancel₀ (u 0).ne_zero,
        inv_mul_cancel₀ (u 1).ne_zero, inv_mul_cancel₀ (u 2).ne_zero, inv_mul_cancel₀ u₃.ne_zero,
        one_smul]; simp only [e₃]; abel
    · intro q _ hnin; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
      dsimp only [z]; simp only [hnin.1, hnin.2.1, hnin.2.2.1, hnin.2.2.2, ↓reduceIte, zero_smul]
  have hz_supp : Function.hammingSupport z = {p 0, p 1, p 2, p₃} := by
    ext q; simp only [Function.mem_hammingSupport, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq ↦ by_contra fun hnin ↦ ?_, ?_⟩
    · simp only [not_or] at hnin; dsimp only [z] at hq
      simp only [hnin.1, hnin.2.1, hnin.2.2.1, hnin.2.2.2, ↓reduceIte, ne_eq, not_true_eq_false]
        at hq
    · rintro (rfl | rfl | rfl | rfl) <;> dsimp only [z] <;>
        simp only [↓reduceIte, hp01.symm, hp02.symm, hp12.symm, (hp3_ne 0).symm, (hp3_ne 1).symm,
          (hp3_ne 2).symm, ne_eq, neg_eq_zero, inv_eq_zero, Units.ne_zero, not_false_eq_true]
  obtain ⟨l, hl⟩ := Submodule.assmus_mattson_primal H (by decide : 1 ≤ 2) (by rw [hmin]; decide)
    (assmusMattson_simplex_filter_le_one (ZMod 3) (by omega)) (by rw [hmin]; decide)
    (show 4 ≤ H.assmusMattsonBound from (H.isGreatest_assmusMattsonBound (by rw [hmin]; decide)).2
      ⟨by have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
          rw [card_projectivization, ZMod.card]; omega,
       by rw [hmin, ZMod.card]; decide⟩) <|
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨z, hz_mem, by
      rw [← Function.card_hammingSupport, hz_supp,
        Finset.card_insert_of_notMem (by simp [hp01, hp02, hp3_ne 0]),
        Finset.card_insert_of_notMem (by simp [hp12, hp3_ne 1]), Finset.card_pair (hp3_ne 2)]⟩
  exact ⟨l, by rwa [card_projectivization, ZMod.card] at hl⟩

/-- **Counterexample to `main.tex:748` at `m = 2`**: the `[4, 2, 3]_3` code
`projectiveHammingCode (ZMod 3) (Fin 2 → ZMod 3)` has `A_4 = 0`, so its weight-`4` support family
is empty and cannot form a `2-((3^2 - 1)/2, 4, λ)` design. -/
theorem ternaryProjectiveHammingCode_weightFour_m_two_counterexample :
    ∃ _ : Fintype (Projectivization (ZMod 3) (Fin 2 → ZMod 3)),
      (TauCeti.projectiveHammingCode (ZMod 3) (Fin 2 → ZMod 3) :
        Set (Projectivization (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 4 = 0 ∧
      ¬ ∃ l : ℕ, ((TauCeti.projectiveHammingCode (ZMod 3) (Fin 2 → ZMod 3) :
        Set (Projectivization (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3)).supportBlocks 4).IsTDesign
        2 ((3 ^ 2 - 1) / 2) 4 l := by
  let _ : Fintype (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) := Fintype.ofFinite _
  set A4 := (TauCeti.projectiveHammingCode (ZMod 3) (Fin 2 → ZMod 3) :
    Set (Projectivization (ZMod 3) (Fin 2 → ZMod 3) → ZMod 3)).weightDistribution 4
  have hwt := weightDistribution_projectiveHammingCode_mul (ZMod 3) (by decide : 1 ≤ 2) 4
  dsimp only at hwt; simp only [ZMod.card] at hwt
  have hA4 : A4 = 0 := by have : ((3 : ℤ) ^ 2) * (A4 : ℤ) = 0 := hwt.trans (by decide); omega
  refine ⟨inferInstance, hA4, fun ⟨l, hl⟩ ↦ Finset.not_isTDesign_empty
    (by rw [card_projectivization, ZMod.card]; decide)
    ((Finset.not_nonempty_iff_eq_empty.mp
      (mt Set.supportBlocks_nonempty_iff.mp (not_not.mpr hA4))) ▸ hl)⟩

end DesignResults

end Papers.arxiv_2407_15104

end
