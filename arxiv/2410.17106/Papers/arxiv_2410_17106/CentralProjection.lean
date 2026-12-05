module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huang Neng, "Feature Homomorphism -- A
   Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions",
   arXiv:2410.17106, https://arxiv.org/abs/2410.17106. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17106.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Central Projection Feature Homomorphic Algorithm Group

This module formalizes Section 4 (Equations (8)–(19) and Sections 4.4–4.5) of Huang Neng,
*Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only
Conditions* (`arXiv:2410.17106`).

## Main definitions

* `Papers.arxiv_2410_17106.CentralProjKey`: encryption key `(x₀, y₀, a, b, c)` specifying the
  projection center `O(x₀, y₀)` and target line `a x + b y + c = 0` (Section 4.2, Equation (12)).
* `Papers.arxiv_2410_17106.centralProjEnc`: central projection encryption `E(k_E, x)`
  (Equations (9)–(11)).
* `Papers.arxiv_2410_17106.centralProjDec`: central projection decryption `D(k_D, (x', y'))`
  (Equations (13)–(14)).
* `Papers.arxiv_2410_17106.centralProjScheme`: instantiation of `FeatureHomomorphicGroup` for
  message lists with 4-element squared cross-ratio FHA (Sections 4.2–4.3).
* `Papers.arxiv_2410_17106.eq17CrossRatioSq`: fraction-cleared rational form of Equation (17)
  squared.

## Main results

* `Papers.arxiv_2410_17106.centralProjDec_centralProjEnc`: unconditional reversibility
  `D(k_D, E(k_E, x)) = x` for all `x` (Equation (2)), including the parallel fallback Equation (11).
* `Papers.arxiv_2410_17106.centralProj_signedCrossRatio_fst_eq` and
  `centralProj_signedCrossRatio_snd_eq`: projective cross-ratio invariance (Equation (8)), via
  `TauCeti.crossRatio_comp_eq_of_sub_eq_div`.
* `Papers.arxiv_2410_17106.centralProj_pointCrossRatioSq_eq`: squared Euclidean cross-ratio
  invariance (Equations (15)–(16) squared) over any field `K` with `a² + b² ≠ 0`, and
  `centralProj_pointCrossRatioReal_eq` over `ℝ` (`pointCrossRatioReal = |plainCrossRatio|`).
* `Papers.arxiv_2410_17106.centralProjScheme_isReversible` and
  `centralProjScheme_isFeatureHomomorphic`: full Section 4 scheme soundness.
* `Papers.arxiv_2410_17106.line_recovery_from_two_ciphertexts`,
  `center_recovery_from_two_pairs`, `one_plaintext_ciphertext_pair_not_unique`, and
  `collision_from_affine_transform`: formalized Section 4.5 security analysis.
* `Papers.arxiv_2410_17106.sec4_4_helloWorld_verification`: exact verification of the
  `"#Hello world!"` example with key `(5, 6, 2, -3, 4)` (Section 4.4).
* `Papers.arxiv_2410_17106.centralProj_parallel_fallback_breaks_crossRatio` and
  `eq15_ne_eq16_negative_crossRatio`: compiling witnesses for formalization notes.
-/

public section

namespace Papers.arxiv_2410_17106

/-! ### Section 4.2: Central Projection Keys, Encryption, and Decryption -/

/-- Encryption key `k_E = (x₀, y₀, a, b, c)` for central projection from `O(x₀, y₀)` onto the
line `ℓ : a x + b y + c = 0` (Section 4.2, p. 228). -/
@[ext]
structure CentralProjKey (K : Type*) where
  /-- x-coordinate of the projection center `O`. -/
  x₀ : K
  /-- y-coordinate of the projection center `O`. -/
  y₀ : K
  /-- Coefficient `a` of the target line `a x + b y + c = 0`. -/
  a : K
  /-- Coefficient `b` of the target line `a x + b y + c = 0`. -/
  b : K
  /-- Constant term `c` of the target line `a x + b y + c = 0`. -/
  c : K

namespace CentralProjKey

/-- Line-evaluation determinant `a x₀ + b y₀ + c`, nonzero iff `O(x₀, y₀)` does not lie on `ℓ`. -/
def delta {K : Type*} [Ring K] (k : CentralProjKey K) : K :=
  k.a * k.x₀ + k.b * k.y₀ + k.c

/-- Defining formula for `delta`. -/
theorem delta_eq {K : Type*} [Ring K] (k : CentralProjKey K) :
    k.delta = k.a * k.x₀ + k.b * k.y₀ + k.c := by
  rfl

/-- Projection denominator `a x₀ - a x + b y₀` appearing in Equation (9). -/
def denom {K : Type*} [Ring K] (k : CentralProjKey K) (x : K) : K :=
  k.a * k.x₀ - k.a * x + k.b * k.y₀

/-- Defining formula for `denom`. -/
theorem denom_eq {K : Type*} [Ring K] (k : CentralProjKey K) (x : K) :
    k.denom x = k.a * k.x₀ - k.a * x + k.b * k.y₀ := by
  rfl

/-- **Key validity conditions** (Section 4.2, Equation (12) and p. 200):
1. `O` does not lie on `ℓ` (`a x₀ + b y₀ + c ≠ 0`),
2. `O` does not lie on the x-axis (`y₀ ≠ 0`),
3. `ℓ` is a well-defined line (`a ≠ 0 ∨ b ≠ 0`), and
4. `ℓ` is not the x-axis `y = 0` (`a ≠ 0 ∨ c ≠ 0`). -/
def IsValidKey {K : Type*} [Ring K] (k : CentralProjKey K) : Prop :=
  k.delta ≠ 0 ∧ k.y₀ ≠ 0 ∧ (k.a ≠ 0 ∨ k.b ≠ 0) ∧ (k.a ≠ 0 ∨ k.c ≠ 0)

/-- Characterization of `CentralProjKey.IsValidKey`. -/
theorem isValidKey_iff {K : Type*} [Ring K] (k : CentralProjKey K) :
    k.IsValidKey ↔ k.delta ≠ 0 ∧ k.y₀ ≠ 0 ∧ (k.a ≠ 0 ∨ k.b ≠ 0) ∧ (k.a ≠ 0 ∨ k.c ≠ 0) := by
  rfl

/-- Non-parallelism condition for projecting `(x, 0)` through `O(x₀, y₀)` onto `ℓ`: the ray
through `(x, 0)` and `O` is not parallel to `ℓ` (denominator of Equation (9) is nonzero). -/
def IsNonParallel {K : Type*} [Ring K] (k : CentralProjKey K) (x : K) : Prop :=
  k.denom x ≠ 0

/-- Characterization of `CentralProjKey.IsNonParallel`. -/
theorem isNonParallel_iff {K : Type*} [Ring K] (k : CentralProjKey K) (x : K) :
    k.IsNonParallel x ↔ k.denom x ≠ 0 := by
  rfl

/-- Exact geometric parallel-ray condition for Equation (9)'s denominator:
`k.denom x = 0 ↔ (k.x₀ - x) / k.y₀ = -k.b / k.a` (equivalently `(x - k.x₀) / k.y₀ = k.b / k.a`).
Note that the paper's Equation (11) (line 218) writes `(x - x₀) / y₀ = -b / a`, which has the
opposite sign (see `eq11_slope_sign_discrepancy`). -/
theorem denom_eq_zero_iff_slope {K : Type*} [Field K] (k : CentralProjKey K) (x : K)
    (ha : k.a ≠ 0) (hy : k.y₀ ≠ 0) :
    k.denom x = 0 ↔ (k.x₀ - x) / k.y₀ = -k.b / k.a := by
  simp only [denom_eq]
  rw [div_eq_div_iff hy ha]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- In any linearly ordered field (such as `ℚ` or `ℝ`), a valid key automatically satisfies
`a² + b² ≠ 0`. -/
theorem sq_add_sq_ne_zero_of_isValidKey {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {k : CentralProjKey K} (hk : k.IsValidKey) :
    k.a ^ 2 + k.b ^ 2 ≠ 0 := by
  rcases hk.2.2.1 with ha | hb
  · exact ne_of_gt (by positivity)
  · exact ne_of_gt (by positivity)

end CentralProjKey

section FieldScheme

variable {K : Type*} [Field K]

/-- **Central Projection Encryption Algorithm** `E(k_E, x)` (Section 4.2, Equations (9)–(11)):
maps a plaintext coordinate `x` on the x-axis to its central projection `(x', y')` onto `ℓ` when
non-parallel (Equation (9), specializing to Equation (10) at `x = x₀`), and falls back to `(x, 0)`
in the parallel case `denom x = 0` (Equation (11)). -/
def centralProjEnc [DecidableEq K] (k : CentralProjKey K) (x : K) : K × K :=
  if k.denom x = 0 then
    (x, 0)
  else
    ((-k.c * k.x₀ + k.c * x + k.b * x * k.y₀) / k.denom x,
      (-k.a * x * k.y₀ - k.c * k.y₀) / k.denom x)

/-- Formula for `centralProjEnc` in the non-parallel case (Equation (9)). -/
theorem centralProjEnc_of_nonParallel [DecidableEq K] {k : CentralProjKey K} {x : K}
    (hx : k.IsNonParallel x) :
    centralProjEnc k x =
      ((-k.c * k.x₀ + k.c * x + k.b * x * k.y₀) / k.denom x,
        (-k.a * x * k.y₀ - k.c * k.y₀) / k.denom x) := by
  simp only [centralProjEnc, ite_eq_right_iff]
  intro h
  exact absurd h hx

/-- Formula for `centralProjEnc` in the parallel fallback case (Equation (11)). -/
theorem centralProjEnc_of_parallel [DecidableEq K] {k : CentralProjKey K} {x : K}
    (hx : k.denom x = 0) :
    centralProjEnc k x = (x, 0) := by
  simp only [centralProjEnc, hx, ↓reduceIte]

/-- **Equation (10) vertical-ray specialization**: when `x = x₀`, `b ≠ 0`, and `y₀ ≠ 0`,
Equation (9) simplifies identically to `(x₀, -(a x₀ + c) / b)`. -/
theorem centralProjEnc_eq_vertical [DecidableEq K] {k : CentralProjKey K}
    (hb : k.b ≠ 0) (hy : k.y₀ ≠ 0) :
    centralProjEnc k k.x₀ = (k.x₀, -(k.a * k.x₀ + k.c) / k.b) := by
  have hden : k.denom k.x₀ = k.b * k.y₀ := by simp [CentralProjKey.denom_eq]
  have hne : k.IsNonParallel k.x₀ := by
    rw [CentralProjKey.IsNonParallel, hden]
    exact mul_ne_zero hb hy
  rw [centralProjEnc_of_nonParallel hne, hden]
  ext <;> field_simp <;> ring

/-- In the non-parallel case, the projected point `(x', y')` lies on the target line
`a x' + b y' + c = 0`. -/
theorem centralProjEnc_mem_line [DecidableEq K] {k : CentralProjKey K} {x : K}
    (hx : k.IsNonParallel x) :
    k.a * (centralProjEnc k x).1 + k.b * (centralProjEnc k x).2 + k.c = 0 := by
  simp only [centralProjEnc_of_nonParallel hx]
  have hden : k.denom x ≠ 0 := hx
  field_simp
  simp only [CentralProjKey.denom_eq]
  ring

/-- In the non-parallel case, `(x, 0)`, `O(x₀, y₀)`, and `centralProjEnc k x` are collinear. -/
theorem centralProjEnc_collinear [DecidableEq K] {k : CentralProjKey K} {x : K}
    (hx : k.IsNonParallel x) :
    ((centralProjEnc k x).1 - k.x₀) * (0 - k.y₀) =
      (x - k.x₀) * ((centralProjEnc k x).2 - k.y₀) := by
  simp only [centralProjEnc_of_nonParallel hx]
  have hden : k.denom x ≠ 0 := hx
  field_simp
  simp only [CentralProjKey.denom_eq]
  ring

/-- In the non-parallel case for a valid key, `y₀ - y' = y₀ * delta / denom x ≠ 0`. -/
theorem y₀_sub_centralProjEnc_snd [DecidableEq K] {k : CentralProjKey K} {x : K}
    (hx : k.IsNonParallel x) :
    k.y₀ - (centralProjEnc k x).2 = k.y₀ * k.delta / k.denom x := by
  simp only [centralProjEnc_of_nonParallel hx]
  have hden : k.denom x ≠ 0 := hx
  field_simp
  simp only [CentralProjKey.denom_eq, CentralProjKey.delta_eq]
  ring

/-- In the non-parallel case for a valid key, the ciphertext y-coordinate never equals `y₀`
(confirming Section 4.2, p. 254). -/
theorem centralProjEnc_snd_ne_y₀ [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey)
    {x : K} (hx : k.IsNonParallel x) :
    (centralProjEnc k x).2 ≠ k.y₀ := by
  intro heq
  have hsub : k.y₀ - (centralProjEnc k x).2 = 0 := sub_eq_zero.mpr heq.symm
  rw [y₀_sub_centralProjEnc_snd hx] at hsub
  have hne : k.y₀ * k.delta / k.denom x ≠ 0 :=
    div_ne_zero (mul_ne_zero hk.2.1 hk.1) hx
  exact hne hsub

/-- **Central Projection Decryption Algorithm** `D((x₀, y₀), (x', y'))` (Section 4.2, Equations
(13)–(14)): uses Equation (14) when `x' = x₀ ∨ y' = 0` and Equation (13) otherwise. -/
def centralProjDec [DecidableEq K] (x₀ y₀ : K) (p : K × K) : K :=
  if p.1 = x₀ ∨ p.2 = 0 then p.1
  else (p.1 * y₀ - x₀ * p.2) / (y₀ - p.2)

/-- Equation (14) branch of `centralProjDec`: when `p.1 = x₀ ∨ p.2 = 0`, returns `p.1`. -/
theorem centralProjDec_of_eq_or_zero [DecidableEq K] {x₀ y₀ : K} {p : K × K}
    (h : p.1 = x₀ ∨ p.2 = 0) :
    centralProjDec x₀ y₀ p = p.1 := by
  simp only [centralProjDec, h, ↓reduceIte]

/-- Equation (13) branch of `centralProjDec`: when `¬(p.1 = x₀ ∨ p.2 = 0)`, returns
`(p.1 * y₀ - x₀ * p.2) / (y₀ - p.2)`. -/
theorem centralProjDec_of_ne [DecidableEq K] {x₀ y₀ : K} {p : K × K}
    (h : ¬(p.1 = x₀ ∨ p.2 = 0)) :
    centralProjDec x₀ y₀ p = (p.1 * y₀ - x₀ * p.2) / (y₀ - p.2) := by
  simp only [centralProjDec, h, ↓reduceIte]

/-- Equation (13) agrees with `centralProjDec` whenever `p.2 ≠ y₀` and `y₀ ≠ 0`. -/
theorem centralProjDec_eq_div [DecidableEq K] {x₀ y₀ : K} (hy₀ : y₀ ≠ 0) {p : K × K}
    (hp : p.2 ≠ y₀) :
    centralProjDec x₀ y₀ p = (p.1 * y₀ - x₀ * p.2) / (y₀ - p.2) := by
  unfold centralProjDec
  have hne : y₀ - p.2 ≠ 0 := sub_ne_zero.mpr hp.symm
  split_ifs with h
  · rcases h with h1 | h2
    · rw [h1]
      field_simp
    · rw [h2]
      field_simp
      ring
  · rfl

/-- **Reversibility of Central Projection Encryption** (Section 4.2, Equation (2)):
for every valid key `k` and **every** plaintext `x : K` (covering Equations (9), (10), and the
parallel fallback Equation (11)), `D((x₀, y₀), E(k, x)) = x`. -/
theorem centralProjDec_centralProjEnc [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey)
    (x : K) :
    centralProjDec k.x₀ k.y₀ (centralProjEnc k x) = x := by
  by_cases hpar : k.denom x = 0
  · rw [centralProjEnc_of_parallel hpar]
    simp [centralProjDec]
  · have hx : k.IsNonParallel x := hpar
    have hy_ne : (centralProjEnc k x).2 ≠ k.y₀ := centralProjEnc_snd_ne_y₀ hk hx
    rw [centralProjDec_eq_div hk.2.1 hy_ne]
    have hy_sub : k.y₀ - (centralProjEnc k x).2 ≠ 0 := sub_ne_zero.mpr hy_ne.symm
    rw [div_eq_iff hy_sub]
    have hcol := centralProjEnc_collinear hx
    linear_combination -hcol

/-- Central projection encryption is injective for every valid key. -/
theorem centralProjEnc_injective [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey) :
    Function.Injective (centralProjEnc k) := by
  intro x y hxy
  have := congrArg (centralProjDec k.x₀ k.y₀) hxy
  rwa [centralProjDec_centralProjEnc hk, centralProjDec_centralProjEnc hk] at this

/-! ### Factorized Difference Formulas and Cross-Ratio Invariance (Equations (8), (15)–(17)) -/

/-- Factorized x-coordinate difference of two non-parallel central projections. -/
theorem centralProjEnc_sub_fst [DecidableEq K] {k : CentralProjKey K} {x y : K}
    (hx : k.IsNonParallel x) (hy : k.IsNonParallel y) :
    (centralProjEnc k x).1 - (centralProjEnc k y).1 =
      (k.b * k.y₀ * k.delta) * (x - y) / (k.denom x * k.denom y) := by
  simp only [centralProjEnc_of_nonParallel hx, centralProjEnc_of_nonParallel hy]
  have hdx : k.denom x ≠ 0 := hx
  have hdy : k.denom y ≠ 0 := hy
  field_simp
  simp only [CentralProjKey.denom_eq, CentralProjKey.delta_eq]
  ring

/-- Factorized y-coordinate difference of two non-parallel central projections. -/
theorem centralProjEnc_sub_snd [DecidableEq K] {k : CentralProjKey K} {x y : K}
    (hx : k.IsNonParallel x) (hy : k.IsNonParallel y) :
    (centralProjEnc k x).2 - (centralProjEnc k y).2 =
      (-k.a * k.y₀ * k.delta) * (x - y) / (k.denom x * k.denom y) := by
  simp only [centralProjEnc_of_nonParallel hx, centralProjEnc_of_nonParallel hy]
  have hdx : k.denom x ≠ 0 := hx
  have hdy : k.denom y ≠ 0 := hy
  field_simp
  simp only [CentralProjKey.denom_eq, CentralProjKey.delta_eq]
  ring

/-- **Equation (8) signed cross-ratio invariance (x-coordinate)** via
`TauCeti.crossRatio_comp_eq_of_sub_eq_div` (when the line `ℓ` is non-vertical, `b ≠ 0`). -/
theorem centralProj_signedCrossRatio_fst_eq [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) (hb : k.b ≠ 0) {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    plainCrossRatio (centralProjEnc k x₁).1 (centralProjEnc k x₂).1
      (centralProjEnc k x₃).1 (centralProjEnc k x₄).1 =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  simp only [plainCrossRatio_eq]
  exact TauCeti.crossRatio_comp_eq_of_sub_eq_div
    (φ := fun x ↦ (centralProjEnc k x).1) (d := k.denom)
    (κ := k.b * k.y₀ * k.delta) (S := { x | k.IsNonParallel x })
    (mul_ne_zero (mul_ne_zero hb hk.2.1) hk.1)
    (fun _ ht ↦ ht)
    (fun s hs t ht ↦ centralProjEnc_sub_fst hs ht)
    h₃ h₄ h₁ h₂

/-- **Equation (8) signed cross-ratio invariance (y-coordinate)** via
`TauCeti.crossRatio_comp_eq_of_sub_eq_div` (when the line `ℓ` is non-horizontal, `a ≠ 0`). -/
theorem centralProj_signedCrossRatio_snd_eq [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) (ha : k.a ≠ 0) {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    plainCrossRatio (centralProjEnc k x₁).2 (centralProjEnc k x₂).2
      (centralProjEnc k x₃).2 (centralProjEnc k x₄).2 =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  simp only [plainCrossRatio_eq]
  exact TauCeti.crossRatio_comp_eq_of_sub_eq_div
    (φ := fun x ↦ (centralProjEnc k x).2) (d := k.denom)
    (κ := -k.a * k.y₀ * k.delta) (S := { x | k.IsNonParallel x })
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hk.2.1) hk.1)
    (fun _ ht ↦ ht)
    (fun s hs t ht ↦ centralProjEnc_sub_snd hs ht)
    h₃ h₄ h₁ h₂

/-- Factorized squared Euclidean distance between two non-parallel central projections. -/
theorem sqDist2D_centralProjEnc [DecidableEq K] {k : CentralProjKey K} {x y : K}
    (hx : k.IsNonParallel x) (hy : k.IsNonParallel y) :
    sqDist2D (centralProjEnc k x) (centralProjEnc k y) =
      ((k.a ^ 2 + k.b ^ 2) * k.y₀ ^ 2 * k.delta ^ 2) * (x - y) ^ 2 /
        (k.denom x ^ 2 * k.denom y ^ 2) := by
  rw [sqDist2D_eq, centralProjEnc_sub_fst hx hy, centralProjEnc_sub_snd hx hy]
  have hdx : k.denom x ≠ 0 := hx
  have hdy : k.denom y ≠ 0 := hy
  field_simp
  ring

/-- **Feature Homomorphism of Central Projection (Equations (15)–(16) squared)**:
over any field `K`, for any valid key `k` with `a² + b² ≠ 0` and any four non-parallel plaintexts
`x₁, x₂, x₃, x₄`, the squared 2D Euclidean cross-ratio of the ciphertexts equals the squared
plaintext cross-ratio. -/
theorem centralProj_pointCrossRatioSq_eq [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) (hiso : k.a ^ 2 + k.b ^ 2 ≠ 0) {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioSq (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄) =
      plainCrossRatioSq x₁ x₂ x₃ x₄ := by
  rw [pointCrossRatioSq_eq, plainCrossRatioSq_eq_div,
    sqDist2D_centralProjEnc h₃ h₁, sqDist2D_centralProjEnc h₄ h₂,
    sqDist2D_centralProjEnc h₃ h₂, sqDist2D_centralProjEnc h₄ h₁]
  set C : K := (k.a ^ 2 + k.b ^ 2) * k.y₀ ^ 2 * k.delta ^ 2
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero hiso (pow_ne_zero 2 hk.2.1)) (pow_ne_zero 2 hk.1)
  have hD : k.denom x₁ ^ 2 * k.denom x₂ ^ 2 * k.denom x₃ ^ 2 * k.denom x₄ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂))
      (pow_ne_zero 2 h₃)) (pow_ne_zero 2 h₄)
  have hF : C ^ 2 / (k.denom x₁ ^ 2 * k.denom x₂ ^ 2 * k.denom x₃ ^ 2 * k.denom x₄ ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hC) hD
  have hnum :
      (C * (x₃ - x₁) ^ 2 / (k.denom x₃ ^ 2 * k.denom x₁ ^ 2)) *
        (C * (x₄ - x₂) ^ 2 / (k.denom x₄ ^ 2 * k.denom x₂ ^ 2)) =
      (C ^ 2 / (k.denom x₁ ^ 2 * k.denom x₂ ^ 2 * k.denom x₃ ^ 2 * k.denom x₄ ^ 2)) *
        ((x₃ - x₁) ^ 2 * (x₄ - x₂) ^ 2) := by
    field_simp
  have hden :
      (C * (x₃ - x₂) ^ 2 / (k.denom x₃ ^ 2 * k.denom x₂ ^ 2)) *
        (C * (x₄ - x₁) ^ 2 / (k.denom x₄ ^ 2 * k.denom x₁ ^ 2)) =
      (C ^ 2 / (k.denom x₁ ^ 2 * k.denom x₂ ^ 2 * k.denom x₃ ^ 2 * k.denom x₄ ^ 2)) *
        ((x₃ - x₂) ^ 2 * (x₄ - x₁) ^ 2) := by
    field_simp
  rw [hnum, hden, mul_div_mul_left _ _ hF]

/-- Over any linearly ordered field (e.g. `ℚ` or `ℝ`), `a² + b² ≠ 0` is automatic from
`k.IsValidKey`. -/
theorem centralProj_pointCrossRatioSq_eq_ordered [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey) {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioSq (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄) =
      plainCrossRatioSq x₁ x₂ x₃ x₄ :=
  centralProj_pointCrossRatioSq_eq hk
    (CentralProjKey.sq_add_sq_ne_zero_of_isValidKey hk) h₁ h₂ h₃ h₄

/-- **Real Euclidean cross-ratio identity (Equation (16) over `ℝ`)**:
the unsigned Euclidean cross-ratio `pointCrossRatioReal` equals `|plainCrossRatio|`. -/
theorem centralProj_pointCrossRatioReal_eq {k : CentralProjKey ℝ} (hk : k.IsValidKey)
    {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioReal (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄) =
      |plainCrossRatio x₁ x₂ x₃ x₄| := by
  have hsq : (pointCrossRatioReal (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄)) ^ 2 =
      |plainCrossRatio x₁ x₂ x₃ x₄| ^ 2 := by
    rw [pointCrossRatioReal_sq, centralProj_pointCrossRatioSq_eq_ordered hk h₁ h₂ h₃ h₄,
      plainCrossRatioSq_eq_sq, sq_abs]
  have hnn1 : 0 ≤ pointCrossRatioReal (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄) :=
    pointCrossRatioReal_nonneg _ _ _ _
  have hnn2 : 0 ≤ |plainCrossRatio x₁ x₂ x₃ x₄| := abs_nonneg _
  nlinarith

/-! ### Equation (17): Fraction-Cleared Rational Form -/

/-- Squared numerator/denominator expression of **Equation (17)** for four ciphertext points given
in serialized numerator–denominator form `(nx, dx, ny, dy)` (Section 4.2, p. 226; Section 4.3,
Equation (17)). -/
def eq17PairTerm (p q : K × K × K × K) : K :=
  (p.1 * q.2.1 - q.1 * p.2.1) ^ 2 * q.2.2.2 ^ 2 * p.2.2.2 ^ 2 +
    (p.2.2.1 * q.2.2.2 - q.2.2.1 * p.2.2.2) ^ 2 * q.2.1 ^ 2 * p.2.1 ^ 2

/-- Squared **Equation (17)** ciphertext cross-ratio in serialized fraction representation. -/
def eq17CrossRatioSq (q₁ q₂ q₃ q₄ : K × K × K × K) : K :=
  (eq17PairTerm q₃ q₁ * eq17PairTerm q₄ q₂) /
    (eq17PairTerm q₃ q₂ * eq17PairTerm q₄ q₁)

/-- **Equation (17) equivalence**: for four ciphertext points represented as reduced fractions
`(nxᵢ / dxᵢ, nyᵢ / dyᵢ)` with nonzero denominators, `eq17CrossRatioSq` equals
`pointCrossRatioSq`. -/
theorem eq17CrossRatioSq_eq_pointCrossRatioSq
    {q₁ q₂ q₃ q₄ : K × K × K × K}
    (hx₁ : q₁.2.1 ≠ 0) (hy₁ : q₁.2.2.2 ≠ 0)
    (hx₂ : q₂.2.1 ≠ 0) (hy₂ : q₂.2.2.2 ≠ 0)
    (hx₃ : q₃.2.1 ≠ 0) (hy₃ : q₃.2.2.2 ≠ 0)
    (hx₄ : q₄.2.1 ≠ 0) (hy₄ : q₄.2.2.2 ≠ 0) :
    eq17CrossRatioSq q₁ q₂ q₃ q₄ =
      pointCrossRatioSq (q₁.1 / q₁.2.1, q₁.2.2.1 / q₁.2.2.2)
        (q₂.1 / q₂.2.1, q₂.2.2.1 / q₂.2.2.2)
        (q₃.1 / q₃.2.1, q₃.2.2.1 / q₃.2.2.2)
        (q₄.1 / q₄.2.1, q₄.2.2.1 / q₄.2.2.2) := by
  have hpair : ∀ p q : K × K × K × K, p.2.1 ≠ 0 → p.2.2.2 ≠ 0 → q.2.1 ≠ 0 → q.2.2.2 ≠ 0 →
      sqDist2D (p.1 / p.2.1, p.2.2.1 / p.2.2.2) (q.1 / q.2.1, q.2.2.1 / q.2.2.2) =
        eq17PairTerm p q / (p.2.1 ^ 2 * q.2.1 ^ 2 * p.2.2.2 ^ 2 * q.2.2.2 ^ 2) := by
    intro p q hpx hpy hqx hqy
    simp only [sqDist2D_eq, eq17PairTerm]
    field_simp
  rw [pointCrossRatioSq_eq, eq17CrossRatioSq,
    hpair q₃ q₁ hx₃ hy₃ hx₁ hy₁, hpair q₄ q₂ hx₄ hy₄ hx₂ hy₂,
    hpair q₃ q₂ hx₃ hy₃ hx₂ hy₂, hpair q₄ q₁ hx₄ hy₄ hx₁ hy₁]
  set D : K :=
    q₁.2.1 ^ 2 * q₂.2.1 ^ 2 * q₃.2.1 ^ 2 * q₄.2.1 ^ 2 *
      q₁.2.2.2 ^ 2 * q₂.2.2.2 ^ 2 * q₃.2.2.2 ^ 2 * q₄.2.2.2 ^ 2
  have hD : D ≠ 0 := by
    dsimp [D]
    repeat apply mul_ne_zero
    all_goals exact pow_ne_zero 2 (by assumption)
  have hnum :
      eq17PairTerm q₃ q₁ / (q₃.2.1 ^ 2 * q₁.2.1 ^ 2 * q₃.2.2.2 ^ 2 * q₁.2.2.2 ^ 2) *
        (eq17PairTerm q₄ q₂ / (q₄.2.1 ^ 2 * q₂.2.1 ^ 2 * q₄.2.2.2 ^ 2 * q₂.2.2.2 ^ 2)) =
      (eq17PairTerm q₃ q₁ * eq17PairTerm q₄ q₂) / D := by
    dsimp [D]
    field_simp
  have hden :
      eq17PairTerm q₃ q₂ / (q₃.2.1 ^ 2 * q₂.2.1 ^ 2 * q₃.2.2.2 ^ 2 * q₂.2.2.2 ^ 2) *
        (eq17PairTerm q₄ q₁ / (q₄.2.1 ^ 2 * q₁.2.1 ^ 2 * q₄.2.2.2 ^ 2 * q₁.2.2.2 ^ 2)) =
      (eq17PairTerm q₃ q₂ * eq17PairTerm q₄ q₁) / D := by
    dsimp [D]
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hD]

/-! ### Full Message-List Feature Homomorphic Algorithm Group (Sections 4.2–4.3) -/

/-- The **Section 4 Central Projection Feature Homomorphic Algorithm Group** over a field `K`:
encrypts a list of plaintexts point-by-point via `centralProjEnc`, decrypts point-by-point via
`centralProjDec`, and computes the block-of-4 squared cross-ratio list (`blockMap4`). -/
def centralProjScheme [DecidableEq K] :
    FeatureHomomorphicGroup (List K) (List (K × K)) (CentralProjKey K) (K × K) (List K) where
  enc k xs := xs.map (centralProjEnc k)
  dec kD cs := cs.map (centralProjDec kD.1 kD.2)
  fhaPlain xs := blockMap4 plainCrossRatioSq xs
  fhaCipher cs := blockMap4 pointCrossRatioSq cs

/-- Key-pair validity relation for `centralProjScheme`: `k` is a valid key with `a² + b² ≠ 0`
and `kD = (k.x₀, k.y₀)`. -/
def CentralProjValidKeyPair (k : CentralProjKey K) (kD : K × K) : Prop :=
  k.IsValidKey ∧ k.a ^ 2 + k.b ^ 2 ≠ 0 ∧ kD = (k.x₀, k.y₀)

/-- Message validity predicate for `centralProjScheme`: every plaintext element is non-parallel. -/
def CentralProjValidMsg (k : CentralProjKey K) (xs : List K) : Prop :=
  ∀ x ∈ xs, k.IsNonParallel x

/-- **Reversibility of `centralProjScheme`** (Section 4.2, Equation (2)): holds for all message
lists (even without non-parallelism). -/
theorem centralProjScheme_isReversible [DecidableEq K] :
    (centralProjScheme (K := K)).IsReversible CentralProjValidKeyPair (fun _ _ ↦ True) := by
  rw [FeatureHomomorphicGroup.isReversible_iff]
  intro k kD xs ⟨hk, _, hkD⟩ _
  subst hkD
  simp only [centralProjScheme, List.map_map]
  have hfun : centralProjDec k.x₀ k.y₀ ∘ centralProjEnc k = id := by
    funext x
    exact centralProjDec_centralProjEnc hk x
  rw [hfun, List.map_id]

/-- **Feature Homomorphism of `centralProjScheme`** (Section 4.3, Equations (3), (15)–(16)):
for every valid key pair and non-parallel message list, the ciphertext block squared cross-ratios
equal the plaintext block squared cross-ratios. -/
theorem centralProjScheme_isFeatureHomomorphic [DecidableEq K] :
    (centralProjScheme (K := K)).IsFeatureHomomorphic
      CentralProjValidKeyPair CentralProjValidMsg := by
  rw [FeatureHomomorphicGroup.isFeatureHomomorphic_iff]
  intro k kD xs ⟨hk, hiso, _⟩ hxs
  exact blockMap4_map_eq (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
    centralProj_pointCrossRatioSq_eq hk hiso h₁ h₂ h₃ h₄) xs hxs

/-! ### Section 4.5: Formalized Security Analysis -/

/-- **Section 4.5.1 Known Ciphertext Attack (Line Recovery)**:
from any two distinct non-parallel ciphertext points `P₁ = E(k, x₁)` and `P₂ = E(k, x₂)`
(`x₁ ≠ x₂`), the cross-product coefficients `(P₁.2 - P₂.2, P₂.1 - P₁.1, P₁.1 P₂.2 - P₂.1 P₁.2)`
equal a nonzero scalar multiple `λ • (a, b, c)` of the secret target line `ℓ`. -/
theorem line_recovery_from_two_ciphertexts [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) {x₁ x₂ : K} (hne : x₁ ≠ x₂)
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂) :
    let P₁ := centralProjEnc k x₁
    let P₂ := centralProjEnc k x₂
    ∃ lam : K, lam ≠ 0 ∧
      P₁.2 - P₂.2 = lam * k.a ∧
      P₂.1 - P₁.1 = lam * k.b ∧
      P₁.1 * P₂.2 - P₂.1 * P₁.2 = lam * k.c := by
  intro P₁ P₂
  refine ⟨-(k.y₀ * k.delta * (x₁ - x₂)) / (k.denom x₁ * k.denom x₂), ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk.2.1 hk.1)
      (sub_ne_zero.mpr hne))) (mul_ne_zero h₁ h₂)
  · have hs := centralProjEnc_sub_snd h₁ h₂
    dsimp only [P₁, P₂]
    rw [hs]
    ring
  · have hf := centralProjEnc_sub_fst h₁ h₂
    dsimp only [P₁, P₂]
    have hneg : (centralProjEnc k x₂).1 - (centralProjEnc k x₁).1 =
        -((centralProjEnc k x₁).1 - (centralProjEnc k x₂).1) := by ring
    rw [hneg, hf]
    ring
  · have hmem₁ : k.a * P₁.1 + k.b * P₁.2 + k.c = 0 := centralProjEnc_mem_line h₁
    have hmem₂ : k.a * P₂.1 + k.b * P₂.2 + k.c = 0 := centralProjEnc_mem_line h₂
    have ha' : P₁.2 - P₂.2 = (-(k.y₀ * k.delta * (x₁ - x₂)) / (k.denom x₁ * k.denom x₂)) * k.a := by
      have hs := centralProjEnc_sub_snd h₁ h₂
      dsimp only [P₁, P₂]; rw [hs]; ring
    have hb' : P₂.1 - P₁.1 = (-(k.y₀ * k.delta * (x₁ - x₂)) / (k.denom x₁ * k.denom x₂)) * k.b := by
      have hf := centralProjEnc_sub_fst h₁ h₂
      dsimp only [P₁, P₂]
      have hneg : (centralProjEnc k x₂).1 - (centralProjEnc k x₁).1 =
          -((centralProjEnc k x₁).1 - (centralProjEnc k x₂).1) := by ring
      rw [hneg, hf]; ring
    set lam := -(k.y₀ * k.delta * (x₁ - x₂)) / (k.denom x₁ * k.denom x₂)
    have h1 : lam * k.c = -(lam * k.a) * P₁.1 - (lam * k.b) * P₁.2 := by
      linear_combination lam * hmem₁
    rw [h1, ← ha', ← hb']
    ring

/-- **Section 4.5.1 & 4.5.2 Center Recovery from Two Plaintext–Ciphertext Pairs**:
each plaintext–ciphertext pair `(xᵢ, Pᵢ)` gives one linear equation
`Pᵢ.2 * X₀ + (xᵢ - Pᵢ.1) * Y₀ = xᵢ * Pᵢ.2` in the secret center `(X₀, Y₀)`. Given two distinct
non-parallel pairs whose ciphertexts do not lie on the x-axis (`P₁.2 ≠ 0`, `P₂.2 ≠ 0`), this
`2 × 2` linear system has nonzero determinant and uniquely determines `(X₀, Y₀) = (k.x₀, k.y₀)`. -/
theorem center_recovery_from_two_pairs [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) {x₁ x₂ : K} (hne : x₁ ≠ x₂)
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (hy₁ : (centralProjEnc k x₁).2 ≠ 0) (hy₂ : (centralProjEnc k x₂).2 ≠ 0) :
    let P₁ := centralProjEnc k x₁
    let P₂ := centralProjEnc k x₂
    (P₁.2 * k.x₀ + (x₁ - P₁.1) * k.y₀ = x₁ * P₁.2 ∧
      P₂.2 * k.x₀ + (x₂ - P₂.1) * k.y₀ = x₂ * P₂.2) ∧
    (P₁.2 * (x₂ - P₂.1) - P₂.2 * (x₁ - P₁.1) ≠ 0) ∧
    (∀ X₀ Y₀ : K,
      P₁.2 * X₀ + (x₁ - P₁.1) * Y₀ = x₁ * P₁.2 →
      P₂.2 * X₀ + (x₂ - P₂.1) * Y₀ = x₂ * P₂.2 →
      X₀ = k.x₀ ∧ Y₀ = k.y₀) := by
  intro P₁ P₂
  have heq₁ : P₁.2 * k.x₀ + (x₁ - P₁.1) * k.y₀ = x₁ * P₁.2 := by
    have hcol := centralProjEnc_collinear h₁
    dsimp only [P₁]
    linear_combination hcol
  have heq₂ : P₂.2 * k.x₀ + (x₂ - P₂.1) * k.y₀ = x₂ * P₂.2 := by
    have hcol := centralProjEnc_collinear h₂
    dsimp only [P₂]
    linear_combination hcol
  have hdet_eq : P₁.2 * (x₂ - P₂.1) - P₂.2 * (x₁ - P₁.1) =
      P₁.2 * P₂.2 * (x₂ - x₁) / k.y₀ := by
    have hy₀ : k.y₀ ≠ 0 := hk.2.1
    field_simp
    linear_combination P₁.2 * heq₂ - P₂.2 * heq₁
  have hdet : P₁.2 * (x₂ - P₂.1) - P₂.2 * (x₁ - P₁.1) ≠ 0 := by
    rw [hdet_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hy₁ hy₂) (sub_ne_zero.mpr hne.symm)) hk.2.1
  refine ⟨⟨heq₁, heq₂⟩, hdet, ?_⟩
  intro X₀ Y₀ hX₁ hX₂
  have hdiff₁ : P₁.2 * (X₀ - k.x₀) + (x₁ - P₁.1) * (Y₀ - k.y₀) = 0 := by
    linear_combination hX₁ - heq₁
  have hdiff₂ : P₂.2 * (X₀ - k.x₀) + (x₂ - P₂.1) * (Y₀ - k.y₀) = 0 := by
    linear_combination hX₂ - heq₂
  have hmulX : (P₁.2 * (x₂ - P₂.1) - P₂.2 * (x₁ - P₁.1)) * (X₀ - k.x₀) = 0 := by
    linear_combination (x₂ - P₂.1) * hdiff₁ - (x₁ - P₁.1) * hdiff₂
  have hmulY : (P₁.2 * (x₂ - P₂.1) - P₂.2 * (x₁ - P₁.1)) * (Y₀ - k.y₀) = 0 := by
    linear_combination P₁.2 * hdiff₂ - P₂.2 * hdiff₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hmulY).resolve_left hdet)⟩

/-- **Section 4.5.3 & 5.3.6 Collision Attack**:
applying any non-trivial affine transformation `x ↦ α x + β` (`α ≠ 0`) to a four-point block
yields identical plaintext and ciphertext squared cross-ratios (and hence identical HFVs under any
hash function `H`). -/
theorem collision_from_affine_transform [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) (hiso : k.a ^ 2 + k.b ^ 2 ≠ 0) {α β : K} (hα : α ≠ 0)
    {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄)
    (h₁' : k.IsNonParallel (α * x₁ + β)) (h₂' : k.IsNonParallel (α * x₂ + β))
    (h₃' : k.IsNonParallel (α * x₃ + β)) (h₄' : k.IsNonParallel (α * x₄ + β)) :
    pointCrossRatioSq (centralProjEnc k (α * x₁ + β)) (centralProjEnc k (α * x₂ + β))
      (centralProjEnc k (α * x₃ + β)) (centralProjEnc k (α * x₄ + β)) =
      pointCrossRatioSq (centralProjEnc k x₁) (centralProjEnc k x₂)
        (centralProjEnc k x₃) (centralProjEnc k x₄) := by
  rw [centralProj_pointCrossRatioSq_eq hk hiso h₁' h₂' h₃' h₄',
    centralProj_pointCrossRatioSq_eq hk hiso h₁ h₂ h₃ h₄,
    plainCrossRatioSq_eq_sq, plainCrossRatioSq_eq_sq,
    plainCrossRatio_affine_invariant hα]

end FieldScheme

/-! ### Section 4.4 Concrete Verification (`"#Hello world!"`, Key `(5, 6, 2, -3, 4)`) -/

/-- Section 4.4 rational key `(x₀, y₀, a, b, c) = (5, 6, 2, -3, 4)` (p. 298). -/
def sec4Key : CentralProjKey ℚ :=
  ⟨5, 6, 2, -3, 4⟩

/-- ASCII values of `"#Hello world!"` (Section 4.4, p. 304). -/
def helloWorldPlain : List ℚ :=
  [35, 72, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 33]

/-- Non-vacuity witness: `sec4Key` satisfies `CentralProjValidKeyPair` and every character of
`"#Hello world!"` satisfies `CentralProjValidMsg`. -/
theorem sec4_nonvacuity :
    CentralProjValidKeyPair sec4Key (5, 6) ∧ CentralProjValidMsg sec4Key helloWorldPlain := by
  refine ⟨⟨⟨by norm_num [sec4Key, CentralProjKey.delta_eq], by norm_num [sec4Key],
      Or.inl (by norm_num [sec4Key]), Or.inl (by norm_num [sec4Key])⟩,
      by norm_num [sec4Key], rfl⟩, ?_⟩
  intro x hx
  simp only [helloWorldPlain, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [CentralProjKey.IsNonParallel, CentralProjKey.denom_eq, sec4Key]

/-- **Section 4.4 Concrete Verification**:
encrypting `"#Hello world!"` under key `(5, 6, 2, -3, 4)` produces the exact 13 rational
ciphertext points of pp. 300–302, decrypts back to `"#Hello world!"`, and yields matching squared
cross-ratios `[5645376/4481689, 369664/755161, 49/121, 1]` for both plaintext and ciphertext. -/
theorem sec4_4_helloWorld_verification :
    centralProjScheme.enc sec4Key helloWorldPlain =
      [(85 / 13, 74 / 13), (257 / 38, 111 / 19), (239 / 35, 206 / 35),
        (383 / 56, 165 / 28), (383 / 56, 165 / 28), (787 / 115, 678 / 115),
        (13 / 2, 17 / 3), (281 / 41, 242 / 41), (787 / 115, 678 / 115),
        (404 / 59, 348 / 59), (383 / 56, 165 / 28), (355 / 52, 153 / 26),
        (241 / 37, 210 / 37)] ∧
    centralProjScheme.dec (5, 6) (centralProjScheme.enc sec4Key helloWorldPlain) =
      helloWorldPlain ∧
    centralProjScheme.fhaPlain helloWorldPlain =
      [5645376 / 4481689, 369664 / 755161, 49 / 121, 1] ∧
    centralProjScheme.fhaCipher (centralProjScheme.enc sec4Key helloWorldPlain) =
      [5645376 / 4481689, 369664 / 755161, 49 / 121, 1] := by
  have hnv := sec4_nonvacuity
  have hdec : centralProjScheme.dec (5, 6) (centralProjScheme.enc sec4Key helloWorldPlain) =
      helloWorldPlain :=
    centralProjScheme_isReversible.dec_enc hnv.1 trivial
  have hfh : centralProjScheme.fhaCipher (centralProjScheme.enc sec4Key helloWorldPlain) =
      centralProjScheme.fhaPlain helloWorldPlain :=
    centralProjScheme_isFeatureHomomorphic.fhaCipher_enc hnv.1 hnv.2
  have hplain : centralProjScheme.fhaPlain helloWorldPlain =
      [5645376 / 4481689, 369664 / 755161, 49 / 121, 1] := by
    simp only [centralProjScheme, helloWorldPlain, blockMap4_cons_four, blockMap4_singleton,
      plainCrossRatioSq_eq_sq, plainCrossRatio_eq]
    norm_num
  refine ⟨?_, hdec, hplain, hfh.trans hplain⟩
  simp only [centralProjScheme, helloWorldPlain, List.map_cons, List.map_nil,
    centralProjEnc, CentralProjKey.denom_eq, sec4Key]
  norm_num

/-! ### Formalization Notes: Concrete Witnesses for Section 4 Edge Cases -/

/-- **Formalization Note (Equation (11) parallel-ray sign)**:
the paper's Equation (11) (line 218) states the parallel condition as `(x - x₀) / y₀ = -b / a`,
which has the opposite sign of Equation (9)'s vanishing denominator `a x₀ - a x + b y₀ = 0`
(`(x₀ - x) / y₀ = -b / a`). On key `(5, 6, 2, -3, 4)`, `x = 14` satisfies the literal
`(x - x₀) / y₀ = -b / a` yet has nonzero denominator `-36`, while `x = -4` is the actual parallel
singularity with `denom (-4) = 0`. -/
theorem eq11_slope_sign_discrepancy :
    ((14 - sec4Key.x₀) / sec4Key.y₀ = -sec4Key.b / sec4Key.a) ∧
    sec4Key.denom 14 = -36 ∧
    sec4Key.denom (-4) = 0 := by
  norm_num [sec4Key, CentralProjKey.denom_eq]

/-- **Formalization Note (Equation (11) parallel fallback breaks Equation (16) cross-ratio)**:
on the paper's own Section 4.4 key `(5, 6, 2, -3, 4)`, plaintext `x₁ = -4` triggers the parallel
fallback `denom (-4) = 0` (Equation (11)), which still decrypts correctly, but destroys the
squared Euclidean cross-ratio invariance (`2899 / 901 ≠ 25 / 9`). Hence the non-parallelism
hypothesis `IsNonParallel` is strictly necessary for Equation (16). -/
theorem centralProj_parallel_fallback_breaks_crossRatio :
    sec4Key.IsValidKey ∧
    sec4Key.denom (-4) = 0 ∧
    centralProjDec sec4Key.x₀ sec4Key.y₀ (centralProjEnc sec4Key (-4)) = -4 ∧
    pointCrossRatioSq (centralProjEnc sec4Key (-4)) (centralProjEnc sec4Key 0)
      (centralProjEnc sec4Key 1) (centralProjEnc sec4Key 2) ≠
      plainCrossRatioSq (-4) 0 1 2 := by
  have hk : sec4Key.IsValidKey := sec4_nonvacuity.1.1
  refine ⟨hk, by norm_num [sec4Key, CentralProjKey.denom_eq],
    centralProjDec_centralProjEnc hk (-4), ?_⟩
  simp only [pointCrossRatioSq_eq, sqDist2D_eq, plainCrossRatioSq_eq_sq, plainCrossRatio_eq,
    centralProjEnc, CentralProjKey.denom_eq, sec4Key]
  norm_num

/-- **Formalization Note (signed Equation (15) vs unsigned Equation (16) prior to squaring)**:
for `(x₁, x₂, x₃, x₄) = (0, 2, 1, 3)`, `plainCrossRatio 0 2 1 3 = -1 / 3 < 0`, whereas
`pointCrossRatioReal` is nonnegative (`1 / 3`), so Equation (16) equals `|Equation (15)|` and
their squares agree (`1 / 9`). -/
theorem eq15_ne_eq16_negative_crossRatio :
    let k : CentralProjKey ℝ := ⟨5, 6, 2, -3, 4⟩
    plainCrossRatio (0 : ℝ) 2 1 3 = -1 / 3 ∧
    pointCrossRatioReal (centralProjEnc k 0) (centralProjEnc k 2)
      (centralProjEnc k 1) (centralProjEnc k 3) = 1 / 3 ∧
    pointCrossRatioReal (centralProjEnc k 0) (centralProjEnc k 2)
      (centralProjEnc k 1) (centralProjEnc k 3) ≠ plainCrossRatio (0 : ℝ) 2 1 3 := by
  intro k
  have hk : k.IsValidKey := by
    refine ⟨by norm_num [k, CentralProjKey.delta_eq], by norm_num [k],
      Or.inl (by norm_num [k]), Or.inl (by norm_num [k])⟩
  have hnp : ∀ x : ℝ, x = 0 ∨ x = 2 ∨ x = 1 ∨ x = 3 → k.IsNonParallel x := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      norm_num [CentralProjKey.IsNonParallel, CentralProjKey.denom_eq, k]
  have hcr : plainCrossRatio (0 : ℝ) 2 1 3 = -1 / 3 := by
    rw [plainCrossRatio_eq]; norm_num
  have hreal : pointCrossRatioReal (centralProjEnc k 0) (centralProjEnc k 2)
      (centralProjEnc k 1) (centralProjEnc k 3) = 1 / 3 := by
    rw [centralProj_pointCrossRatioReal_eq hk (hnp 0 (Or.inl rfl))
      (hnp 2 (Or.inr (Or.inl rfl))) (hnp 1 (Or.inr (Or.inr (Or.inl rfl))))
      (hnp 3 (Or.inr (Or.inr (Or.inr rfl)))), hcr]
    norm_num
  refine ⟨hcr, hreal, ?_⟩
  rw [hreal, hcr]
  norm_num

/-- **Formalization Note (Section 4.5.2, p. 336)**:
a single plaintext–ciphertext pair does **not** uniquely determine the decryption key `(x₀, y₀)`:
the two distinct valid keys `(5, 6, 2, -3, 4)` and `(20, 3, 2, -3, 4)` encrypt plaintext `35` to
the identical ciphertext `(85/13, 74/13)`. Two distinct pairs are required (as proved in
`center_recovery_from_two_pairs`). -/
theorem one_plaintext_ciphertext_pair_not_unique :
    let k₁ : CentralProjKey ℚ := ⟨5, 6, 2, -3, 4⟩
    let k₂ : CentralProjKey ℚ := ⟨20, 3, 2, -3, 4⟩
    k₁.IsValidKey ∧ k₂.IsValidKey ∧
      (k₁.x₀, k₁.y₀) ≠ (k₂.x₀, k₂.y₀) ∧
      centralProjEnc k₁ 35 = centralProjEnc k₂ 35 := by
  intro k₁ k₂
  refine ⟨sec4_nonvacuity.1.1,
    ⟨by norm_num [k₂, CentralProjKey.delta_eq], by norm_num [k₂],
      Or.inl (by norm_num [k₂]), Or.inl (by norm_num [k₂])⟩,
    by norm_num [k₁, k₂], ?_⟩
  simp only [centralProjEnc, CentralProjKey.denom_eq, k₁, k₂]
  norm_num

end Papers.arxiv_2410_17106
