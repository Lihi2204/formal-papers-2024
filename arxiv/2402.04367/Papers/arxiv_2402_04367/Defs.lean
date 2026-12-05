module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Merkle Trees in Blockchain: A
   Study of Collision Probability and Security Implications", arXiv:2402.04367,
   https://arxiv.org/abs/2402.04367, DOI: https://doi.org/10.1016/j.iot.2024.101193. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Computational.MerkleTree
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Merkle Tree Collision Probability (`arXiv:2402.04367`)

This module defines the Merkle path root computation and collision probability expressions studied
in Kuznetsov, Rusnak, Yezhov, Kuznetsova, Kanonik, and Domin, *Merkle Trees in Blockchain: A Study
of Collision Probability and Security Implications* (`arXiv:2402.04367`, Sections 3.2 and 4.1).

## Main definitions

- `Papers.arxiv_2402_04367.merklePathRoot`: Recursive root evaluation along a sibling path under
  a single hash function `H` and pairing map `cat` (Section 3.2, line 78; Section 4.1, line 122).
- `Papers.arxiv_2402_04367.merklePathRootLevel`: Recursive root evaluation under level-separated
  hash functions `(H₀, Hstep)`, capturing domain separation between levels.
- `Papers.arxiv_2402_04367.merkleCollisionProb`: General closed-form root collision probability
  `q + (1 - q) * (1 - (1 - q) ^ k)` parameterized by single-step collision probability `q`.
- `Papers.arxiv_2402_04367.merkleCollisionApprox`: General exponential approximation
  `q + exp (-q) * (1 - exp (-k * q))`.
- `Papers.arxiv_2402_04367.merkleCollisionProbStandard`: Formula (1) for `m`-bit hashes and path
  length `k` (Section 4.1, line 189).
- `Papers.arxiv_2402_04367.merkleCollisionApproxStandard`: Formula (2) exponential approximation
  (Section 4.1, line 226).
- `Papers.arxiv_2402_04367.birthdayNoCollisionProb`,
  `Papers.arxiv_2402_04367.birthdayCollisionProb`,
  `Papers.arxiv_2402_04367.birthdayCollisionApproxExact`,
  `Papers.arxiv_2402_04367.birthdayCollisionApprox`: Birthday paradox formulas (3) and (4)
  (Section 4.1, lines 272–307).
- `Papers.arxiv_2402_04367.merkleCollisionProbBirthday`,
  `Papers.arxiv_2402_04367.merkleCollisionApproxBirthday`: Formula (5) under the effective
  hash-length halving substitution `2⁻ᵐ ↦ 2⁻ᵐ/²` (Section 4.1, lines 346–347).

## Main results

- `Papers.arxiv_2402_04367.merklePathRoot_eq_cslib_merkleRootOfPath_zero`: Exact agreement
  between `merklePathRoot` and `Cslib.Crypto.merkleRootOfPath` at leaf position `0`.
- `Papers.arxiv_2402_04367.exists_first_collision_of_merklePathRoot_eq` and
  `Papers.arxiv_2402_04367.cslib_merkle_collision_extraction`: Deterministic extraction of a hash
  collision at some level `0 ≤ t ≤ k` from a root collision along a shared Merkle path
  (formalizing the level-by-level case split of Section 4.1, lines 135–162, and recalling
  `Cslib.Crypto.isCollision_extractMerkleCollision`).
- `Papers.arxiv_2402_04367.merkleCollisionProb_eq_one_sub_pow`,
  `Papers.arxiv_2402_04367.merkleCollisionProb_eq_sum`,
  `Papers.arxiv_2402_04367.merkleCollisionApprox_eq_sub`: Core algebraic characterizations of
  Formulas (1), (2), and (5).
-/

public section

namespace Papers.arxiv_2402_04367

open Cslib

/-! ### Merkle Path Root Evaluation -/

/-- Recursive Merkle tree root evaluation along a sibling path `path` under a hash function `H`
and node pairing function `cat` (Section 3.2, line 78; Section 4.1, line 122):
`r(d) = H(H(...H(H(H(d) ‖ h₁) ‖ ...) ‖ h_{k-1}) ‖ h_k)`. -/
def merklePathRoot {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (path : List β) : β :=
  path.foldl (fun acc sib ↦ H (cat acc sib)) (H d)

/-- Evaluating `merklePathRoot` on an empty path returns the leaf hash `H d` (Section 4.1,
lines 258–263). -/
@[simp]
theorem merklePathRoot_nil {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) :
    merklePathRoot H cat d [] = H d := by
  rfl

/-- Appending one sibling hash `sib` to the end of `path` applies `fun acc ↦ H (cat acc sib)` to
the previous root. -/
@[simp]
theorem merklePathRoot_append_singleton {α β : Type*} (H : α → β) (cat : β → β → α) (d : α)
    (path : List β) (sib : β) :
    merklePathRoot H cat d (path ++ [sib]) = H (cat (merklePathRoot H cat d path) sib) := by
  simp only [merklePathRoot, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Length-1 Merkle path root `r(d) = H(H(d) ‖ h₁)` (Section 4.1, line 132). -/
theorem merklePathRoot_singleton {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (h₁ : β) :
    merklePathRoot H cat d [h₁] = H (cat (H d) h₁) := by
  rfl

/-- Length-2 Merkle path root `r(d) = H(H(H(d) ‖ h₁) ‖ h₂)` (Section 4.1, lines 151–155). -/
theorem merklePathRoot_pair {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (h₁ h₂ : β) :
    merklePathRoot H cat d [h₁, h₂] = H (cat (H (cat (H d) h₁)) h₂) := by
  rfl

/-- The `t`-th intermediate hash value along a Merkle path (with level `0` being the leaf hash
`H d` and level `path.length` being `merklePathRoot H cat d path`). -/
def merklePathNode {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (path : List β)
    (t : ℕ) : β :=
  merklePathRoot H cat d (path.take t)

/-- At level `0`, `merklePathNode` is the leaf hash `H d`. -/
@[simp]
theorem merklePathNode_zero {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (path : List β) :
    merklePathNode H cat d path 0 = H d := by
  rfl

/-- At `t = path.length`, `merklePathNode` equals the Merkle root `merklePathRoot H cat d path`. -/
@[simp]
theorem merklePathNode_length {α β : Type*} (H : α → β) (cat : β → β → α) (d : α)
    (path : List β) :
    merklePathNode H cat d path path.length = merklePathRoot H cat d path := by
  simp only [merklePathNode, List.take_length]

/-- Recurrence relating level `t + 1` to level `t` along `path` for `t < path.length`. -/
theorem merklePathNode_succ {α β : Type*} (H : α → β) (cat : β → β → α) (d : α) (path : List β)
    {t : ℕ} (ht : t < path.length) :
    merklePathNode H cat d path (t + 1) = H (cat (merklePathNode H cat d path t) path[t]) := by
  simp only [merklePathNode, List.take_succ_eq_append_getElem ht, merklePathRoot_append_singleton]

/-- Level-separated Merkle path root evaluation with leaf hash `H₀ : D → β` and level compression
functions `Hstep : Fin k → β × β → β` for a sibling path `path : Fin k → β`. -/
def merklePathRootLevel {D β : Type*} :
    {k : ℕ} → (D → β) → (Fin k → β × β → β) → D → (Fin k → β) → β
  | 0, H₀, _, d, _ => H₀ d
  | _ + 1, H₀, Hstep, d, path =>
      Hstep (Fin.last _)
        (merklePathRootLevel H₀ (fun i ↦ Hstep i.castSucc) d (fun i ↦ path i.castSucc),
          path (Fin.last _))

/-- Level-separated root evaluation at path length `0` is simply `H₀ d`. -/
@[simp]
theorem merklePathRootLevel_zero {D β : Type*} (H₀ : D → β) (Hstep : Fin 0 → β × β → β) (d : D)
    (path : Fin 0 → β) :
    merklePathRootLevel H₀ Hstep d path = H₀ d := by
  rfl

/-- Step recurrence for `merklePathRootLevel` at path length `k + 1`. -/
theorem merklePathRootLevel_succ {D β : Type*} {k : ℕ} (H₀ : D → β)
    (Hstep : Fin (k + 1) → β × β → β) (d : D) (path : Fin (k + 1) → β) :
    merklePathRootLevel H₀ Hstep d path =
      Hstep (Fin.last k)
        (merklePathRootLevel H₀ (fun i ↦ Hstep i.castSucc) d (fun i ↦ path i.castSucc),
          path (Fin.last k)) := by
  rfl

/-- When all level functions come from a single hash function `H` and pairing map `cat`,
`merklePathRootLevel` coincides with `merklePathRoot` on `List.ofFn path`. -/
theorem merklePathRootLevel_eq_merklePathRoot {α β : Type*} (H : α → β) (cat : β → β → α)
    (d : α) :
    ∀ {k : ℕ} (path : Fin k → β),
      merklePathRootLevel H (fun _ p ↦ H (cat p.1 p.2)) d path =
        merklePathRoot H cat d (List.ofFn path)
  | 0, path => by
      simp only [merklePathRootLevel_zero, List.ofFn_zero, merklePathRoot_nil]
  | k + 1, path => by
      rw [merklePathRootLevel_succ,
        merklePathRootLevel_eq_merklePathRoot H cat d (fun i ↦ path i.castSucc),
        List.ofFn_succ_last, merklePathRoot_append_singleton]

/-! ### Bridge to `Cslib.Crypto.merkleRootOfPath` and Deterministic Collision Extraction -/

/-- The `headD` of `Cslib.Crypto.merkleInputs` at leaf position `0` matches `merklePathRoot`
using the canonical pair encoding `encPair encBits encBits`. -/
theorem merklePathRoot_eq_cslib_merkleRootOfPath_zero (H : List Bool → List Bool → List Bool)
    (key leaf : List Bool) (path : List (List Bool)) :
    merklePathRoot (H key)
      (fun a b ↦ Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits (a, b)) leaf path =
      Cslib.Crypto.merkleRootOfPath H key leaf 0 path := by
  induction path using List.reverseRecOn with
  | nil =>
      simp only [merklePathRoot_nil, Cslib.Crypto.merkleRootOfPath, Cslib.Crypto.merkleInputs,
        List.foldl_nil, List.headD_cons]
  | append_singleton path sib ih =>
      rw [merklePathRoot_append_singleton, ih]
      simp only [Cslib.Crypto.merkleRootOfPath, Cslib.Crypto.merkleInputs, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hpos : (path.foldl (Cslib.Crypto.merkleInputsStep H key) ([leaf], 0)).2 = 0 := by
        rw [Cslib.Crypto.snd_foldl_merkleInputsStep, Nat.zero_div]
      simp only [Cslib.Crypto.merkleInputsStep, hpos, Nat.zero_mod, ↓reduceIte, List.headD_cons]

/-- Deterministic collision extraction along a shared Merkle path (Section 4.1, lines 135–162):
if two inputs `d₁, d₂` yield the same root along `path`, then either their leaf hashes coincide
(`H d₁ = H d₂`), or there is a unique first level `t < path.length` where the intermediate hashes
differ (`x_t ≠ y_t`) yet collide at level `t + 1`. -/
theorem exists_first_collision_of_merklePathRoot_eq {α β : Type*} (H : α → β) (cat : β → β → α)
    {d₁ d₂ : α} {path : List β}
    (hroot : merklePathRoot H cat d₁ path = merklePathRoot H cat d₂ path) :
    H d₁ = H d₂ ∨
      ∃ t < path.length,
        merklePathNode H cat d₁ path t ≠ merklePathNode H cat d₂ path t ∧
          merklePathNode H cat d₁ path (t + 1) = merklePathNode H cat d₂ path (t + 1) := by
  induction path using List.reverseRecOn with
  | nil =>
      exact Or.inl hroot
  | append_singleton path sib ih =>
      by_cases hprev : merklePathRoot H cat d₁ path = merklePathRoot H cat d₂ path
      · rcases ih hprev with hleaf | ⟨t, ht, hne, heq⟩
        · exact Or.inl hleaf
        · refine Or.inr ⟨t, by simp [Nat.lt_succ_of_lt ht], ?_, ?_⟩
          · simpa only [merklePathNode, List.take_append_of_le_length ht.le] using hne
          · simpa only [merklePathNode, List.take_append_of_le_length (Nat.succ_le_of_lt ht)]
              using heq
      · refine Or.inr ⟨path.length, by simp, ?_, ?_⟩
        · simpa only [merklePathNode, List.take_left] using hprev
        · have hlen : path.length + 1 = (path ++ [sib]).length := by simp
          simpa only [merklePathNode, hlen, List.take_length] using hroot

/-- Recall of `Cslib.Crypto.isCollision_extractMerkleCollision`: two distinct leaves producing the
same `Cslib.Crypto.merkleRootOfPath` along paths of equal length deterministically yield a
collision of `H key`. -/
theorem cslib_merkle_collision_extraction (H : List Bool → List Bool → List Bool)
    (key : List Bool) {leaf₁ leaf₂ : List Bool} {i : ℕ} {path₁ path₂ : List (List Bool)}
    (n : ℕ) (hlen : path₁.length = path₂.length) (hne : leaf₁ ≠ leaf₂)
    (hroot : Cslib.Crypto.merkleRootOfPath H key leaf₁ i path₁ =
      Cslib.Crypto.merkleRootOfPath H key leaf₂ i path₂) :
    Cslib.Crypto.isCollision H (fun _ _ ↦ true) n key
      (Cslib.Crypto.extractMerkleCollision H key leaf₁ leaf₂ i path₁ path₂).1
      (Cslib.Crypto.extractMerkleCollision H key leaf₁ leaf₂ i path₁ path₂).2 = true :=
  Cslib.Crypto.isCollision_extractMerkleCollision n hlen hne hroot

/-! ### Collision Probability Formulas (1)–(5) -/

/-- General closed-form Merkle root collision probability with single-step collision probability
`q` and Merkle path length `k`: `q + (1 - q) * (1 - (1 - q) ^ k)`.
Specializes to Formula (1) at `q = 2⁻ᵐ` and Formula (5) at `q = 2⁻ᵐ/²`. -/
def merkleCollisionProb (q : ℝ) (k : ℕ) : ℝ :=
  q + (1 - q) * (1 - (1 - q) ^ k)

/-- General exponential/Taylor approximation to the Merkle root collision probability:
`q + exp (-q) * (1 - exp (-k * q))`.
Specializes to Formula (2) at `q = 2⁻ᵐ` and the approximation in Formula (5) at `q = 2⁻ᵐ/²`. -/
noncomputable def merkleCollisionApprox (q : ℝ) (k : ℕ) : ℝ :=
  q + Real.exp (-q) * (1 - Real.exp (-(k : ℝ) * q))

/-- Formula (1) of `arXiv:2402.04367` (Section 4.1, line 189): theoretical probability of a Merkle
root collision for `m`-bit ideal hash codes and Merkle path length `k`. -/
noncomputable def merkleCollisionProbStandard (m k : ℕ) : ℝ :=
  merkleCollisionProb ((2 : ℝ)⁻¹ ^ m) k

/-- Formula (2) of `arXiv:2402.04367` (Section 4.1, line 226): exponential approximation to Formula
(1) obtained via `1 - 2⁻ᵐ ≈ exp (-2⁻ᵐ)`. -/
noncomputable def merkleCollisionApproxStandard (m k : ℕ) : ℝ :=
  merkleCollisionApprox ((2 : ℝ)⁻¹ ^ m) k

/-- Formula (3) of `arXiv:2402.04367` (Section 4.1, line 272): exact probability that `s`
independent uniform `m`-bit hash codes are pairwise distinct, `∏_{i=0}^{s-1} (1 - i / 2ᵐ)`. -/
noncomputable def birthdayNoCollisionProb (m s : ℕ) : ℝ :=
  ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 : ℝ) ^ m)

/-- Exact birthday collision probability for `s` independent uniform `m`-bit hash codes
(Section 4.1, line 278): `1 - ∏_{i=0}^{s-1} (1 - i / 2ᵐ)`. -/
noncomputable def birthdayCollisionProb (m s : ℕ) : ℝ :=
  1 - birthdayNoCollisionProb m s

/-- Exact-exponent birthday collision approximation `1 - exp (-s (s - 1) / (2 · 2ᵐ))`
(Section 4.1, lines 302 and 316, with the double-minus sign typo in line 302 corrected). -/
noncomputable def birthdayCollisionApproxExact (m s : ℕ) : ℝ :=
  1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m)))

/-- Formula (4) of `arXiv:2402.04367` (Section 4.1, line 307): large-`s` birthday collision
approximation `1 - exp (-s² / (2 · 2ᵐ))`. -/
noncomputable def birthdayCollisionApprox (m s : ℕ) : ℝ :=
  1 - Real.exp (-((s : ℝ) ^ 2 / (2 * (2 : ℝ) ^ m)))

/-- Formula (5) LHS of `arXiv:2402.04367` (Section 4.1, line 346): Merkle root collision
probability under the effective hash-length halving substitution `2⁻ᵐ ↦ 2⁻ᵐ/²`. -/
noncomputable def merkleCollisionProbBirthday (m k : ℕ) : ℝ :=
  merkleCollisionProb ((2 : ℝ) ^ (-(m : ℝ) / 2)) k

/-- Formula (5) RHS of `arXiv:2402.04367` (Section 4.1, line 347): exponential approximation under
the effective hash-length halving substitution `2⁻ᵐ ↦ 2⁻ᵐ/²`. -/
noncomputable def merkleCollisionApproxBirthday (m k : ℕ) : ℝ :=
  merkleCollisionApprox ((2 : ℝ) ^ (-(m : ℝ) / 2)) k

/-! ### Core Algebraic API for Formulas (1)–(5) -/

/-- Closed form `merkleCollisionProb q k = 1 - (1 - q) ^ (k + 1)`. -/
theorem merkleCollisionProb_eq_one_sub_pow (q : ℝ) (k : ℕ) :
    merkleCollisionProb q k = 1 - (1 - q) ^ (k + 1) := by
  unfold merkleCollisionProb
  ring

/-- At `k = 0`, `merkleCollisionProb q 0 = q`. -/
@[simp]
theorem merkleCollisionProb_zero (q : ℝ) : merkleCollisionProb q 0 = q := by
  simp only [merkleCollisionProb_eq_one_sub_pow, zero_add, pow_one, sub_sub_cancel]

/-- Recurrence `merkleCollisionProb q (k + 1) = merkleCollisionProb q k + (1 - q) ^ (k + 1) * q`. -/
theorem merkleCollisionProb_succ (q : ℝ) (k : ℕ) :
    merkleCollisionProb q (k + 1) = merkleCollisionProb q k + (1 - q) ^ (k + 1) * q := by
  simp only [merkleCollisionProb_eq_one_sub_pow]
  ring

/-- Geometric progression identity (Section 4.1, line 183):
`∑_{i=1}^k (1 - q)^i = (q⁻¹ - 1) * (1 - (1 - q)^k)` for `q ≠ 0`. -/
theorem geom_sum_one_sub_Icc {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (1 - q) ^ i = (q⁻¹ - 1) * (1 - (1 - q) ^ k) := by
  have h1 : ∑ i ∈ Finset.Icc 1 k, (1 - q) ^ i =
      (1 - q) * ∑ i ∈ Finset.range k, (1 - q) ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
          Finset.sum_range_succ, mul_add, ← ih, pow_succ']
  have hne : 1 - q ≠ 1 := fun h ↦ hq (by linarith)
  rw [h1, geom_sum_eq hne]
  have hsub : 1 - q - 1 = -q := by ring
  rw [hsub]
  field_simp [hq]
  ring

/-- Series representation of `merkleCollisionProb` (Section 4.1, line 171):
`merkleCollisionProb q k = q + q * ∑_{i=1}^k (1 - q)^i`. -/
theorem merkleCollisionProb_eq_sum (q : ℝ) (k : ℕ) :
    merkleCollisionProb q k = q + q * ∑ i ∈ Finset.Icc 1 k, (1 - q) ^ i := by
  by_cases hq : q = 0
  · subst hq
    simp only [merkleCollisionProb_eq_one_sub_pow, sub_zero, one_pow, sub_self, zero_mul, add_zero]
  · rw [geom_sum_one_sub_Icc hq k, merkleCollisionProb]
    field_simp [hq]

/-- Zero-indexed series representation `merkleCollisionProb q k = q * ∑_{i=0}^k (1 - q)^i`. -/
theorem merkleCollisionProb_eq_sum_range (q : ℝ) (k : ℕ) :
    merkleCollisionProb q k = q * ∑ i ∈ Finset.range (k + 1), (1 - q) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [merkleCollisionProb_succ, ih, Finset.sum_range_succ (n := k + 1), mul_add,
        mul_comm q ((1 - q) ^ (k + 1))]

/-- Equivalent expanded form of `merkleCollisionApprox` (Section 4.1, lines 226 and 347):
`q + exp (-q) * (1 - exp (-k * q)) = q + exp (-q) - exp (-(k + 1) * q)`. -/
theorem merkleCollisionApprox_eq_sub (q : ℝ) (k : ℕ) :
    merkleCollisionApprox q k = q + Real.exp (-q) - Real.exp (-((k + 1 : ℕ) : ℝ) * q) := by
  unfold merkleCollisionApprox
  have hexp : Real.exp (-q) * Real.exp (-(k : ℝ) * q) = Real.exp (-((k + 1 : ℕ) : ℝ) * q) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  linarith [mul_sub (Real.exp (-q)) 1 (Real.exp (-(k : ℝ) * q)), mul_one (Real.exp (-q))]

/-- At `k = 0`, `merkleCollisionApprox q 0 = q`. -/
@[simp]
theorem merkleCollisionApprox_zero (q : ℝ) : merkleCollisionApprox q 0 = q := by
  simp only [merkleCollisionApprox, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, sub_self,
    mul_zero, add_zero]

/-- Relation between `merkleCollisionProbStandard` and `merkleCollisionProb`. -/
theorem merkleCollisionProbStandard_eq_merkleCollisionProb (m k : ℕ) :
    merkleCollisionProbStandard m k = merkleCollisionProb ((2 : ℝ)⁻¹ ^ m) k := by
  rfl

/-- Explicit Formula (1) identity for `merkleCollisionProbStandard` (Section 4.1, line 189). -/
theorem merkleCollisionProbStandard_eq (m k : ℕ) :
    merkleCollisionProbStandard m k =
      (2 : ℝ)⁻¹ ^ m + (1 - (2 : ℝ)⁻¹ ^ m) * (1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ k) := by
  rfl

/-- Closed form of Formula (1): `1 - (1 - 2⁻ᵐ)^(k + 1)`. -/
theorem merkleCollisionProbStandard_eq_one_sub_pow (m k : ℕ) :
    merkleCollisionProbStandard m k = 1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ (k + 1) :=
  merkleCollisionProb_eq_one_sub_pow ((2 : ℝ)⁻¹ ^ m) k

/-- Relation between `merkleCollisionApproxStandard` and `merkleCollisionApprox`. -/
theorem merkleCollisionApproxStandard_eq_merkleCollisionApprox (m k : ℕ) :
    merkleCollisionApproxStandard m k = merkleCollisionApprox ((2 : ℝ)⁻¹ ^ m) k := by
  rfl

/-- Explicit Formula (2) identity for `merkleCollisionApproxStandard` (Section 4.1, line 226). -/
theorem merkleCollisionApproxStandard_eq (m k : ℕ) :
    merkleCollisionApproxStandard m k =
      (2 : ℝ)⁻¹ ^ m +
        Real.exp (-((2 : ℝ)⁻¹ ^ m)) * (1 - Real.exp (-(k : ℝ) * (2 : ℝ)⁻¹ ^ m)) := by
  rfl

/-- Relation between `merkleCollisionProbBirthday` and `merkleCollisionProb`. -/
theorem merkleCollisionProbBirthday_eq_merkleCollisionProb (m k : ℕ) :
    merkleCollisionProbBirthday m k = merkleCollisionProb ((2 : ℝ) ^ (-(m : ℝ) / 2)) k := by
  rfl

/-- Explicit Formula (5) LHS identity for `merkleCollisionProbBirthday`
(Section 4.1, line 346). -/
theorem merkleCollisionProbBirthday_eq (m k : ℕ) :
    merkleCollisionProbBirthday m k =
      (2 : ℝ) ^ (-(m : ℝ) / 2) +
        (1 - (2 : ℝ) ^ (-(m : ℝ) / 2)) * (1 - (1 - (2 : ℝ) ^ (-(m : ℝ) / 2)) ^ k) := by
  rfl

/-- Closed form of Formula (5) LHS: `1 - (1 - 2⁻ᵐ/²)^(k + 1)`. -/
theorem merkleCollisionProbBirthday_eq_one_sub_pow (m k : ℕ) :
    merkleCollisionProbBirthday m k = 1 - (1 - (2 : ℝ) ^ (-(m : ℝ) / 2)) ^ (k + 1) :=
  merkleCollisionProb_eq_one_sub_pow ((2 : ℝ) ^ (-(m : ℝ) / 2)) k

/-- Relation between `merkleCollisionApproxBirthday` and `merkleCollisionApprox`. -/
theorem merkleCollisionApproxBirthday_eq_merkleCollisionApprox (m k : ℕ) :
    merkleCollisionApproxBirthday m k = merkleCollisionApprox ((2 : ℝ) ^ (-(m : ℝ) / 2)) k := by
  rfl

/-- Explicit Formula (5) RHS identity for `merkleCollisionApproxBirthday`
(Section 4.1, line 347). -/
theorem merkleCollisionApproxBirthday_eq (m k : ℕ) :
    merkleCollisionApproxBirthday m k =
      (2 : ℝ) ^ (-(m : ℝ) / 2) +
        Real.exp (-((2 : ℝ) ^ (-(m : ℝ) / 2))) *
          (1 - Real.exp (-(k : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2))) := by
  rfl

/-- Product expression for `birthdayNoCollisionProb` (Formula (3), Section 4.1, line 272). -/
theorem birthdayNoCollisionProb_eq_prod (m s : ℕ) :
    birthdayNoCollisionProb m s = ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 : ℝ) ^ m) := by
  rfl

/-- Expression for `birthdayCollisionProb` as `1 - birthdayNoCollisionProb m s` (line 278). -/
theorem birthdayCollisionProb_eq_one_sub (m s : ℕ) :
    birthdayCollisionProb m s = 1 - birthdayNoCollisionProb m s := by
  rfl

/-- Expression for `birthdayCollisionApproxExact` (lines 302 and 316). -/
theorem birthdayCollisionApproxExact_eq (m s : ℕ) :
    birthdayCollisionApproxExact m s =
      1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 : ℝ) ^ m))) := by
  rfl

/-- Expression for `birthdayCollisionApprox` (Formula (4), line 307). -/
theorem birthdayCollisionApprox_eq (m s : ℕ) :
    birthdayCollisionApprox m s = 1 - Real.exp (-((s : ℝ) ^ 2 / (2 * (2 : ℝ) ^ m))) := by
  rfl

/-- At `s = 0`, `birthdayNoCollisionProb m 0 = 1`. -/
@[simp]
theorem birthdayNoCollisionProb_zero (m : ℕ) : birthdayNoCollisionProb m 0 = 1 := by
  simp only [birthdayNoCollisionProb, Finset.range_zero, Finset.prod_empty]

/-- At `s = 1`, `birthdayNoCollisionProb m 1 = 1`. -/
@[simp]
theorem birthdayNoCollisionProb_one (m : ℕ) : birthdayNoCollisionProb m 1 = 1 := by
  simp only [birthdayNoCollisionProb, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
    zero_div, sub_zero]

/-- At `s = 0`, `birthdayCollisionProb m 0 = 0`. -/
@[simp]
theorem birthdayCollisionProb_zero (m : ℕ) : birthdayCollisionProb m 0 = 0 := by
  simp only [birthdayCollisionProb, birthdayNoCollisionProb_zero, sub_self]

/-- At `s = 1`, `birthdayCollisionProb m 1 = 0`. -/
@[simp]
theorem birthdayCollisionProb_one (m : ℕ) : birthdayCollisionProb m 1 = 0 := by
  simp only [birthdayCollisionProb, birthdayNoCollisionProb_one, sub_self]

/-- Complement identity `birthdayCollisionProb m s + birthdayNoCollisionProb m s = 1`. -/
theorem birthdayCollisionProb_add_noCollision (m s : ℕ) :
    birthdayCollisionProb m s + birthdayNoCollisionProb m s = 1 := by
  unfold birthdayCollisionProb
  ring

end Papers.arxiv_2402_04367
