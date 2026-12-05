module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.AiryWKB
public import Papers.arxiv_2404_08415.DyckRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Airy-Ansatz Sequences and Symbolic Cancellation Algebra

Definitions of the explicit lower and upper Airy-ansatz sequences $\tilde{X}_{i, j}$ and
$\hat{X}_{i, j}$ from Section 3.3 of Manosij Ghosh Dastidar and Michael Wallner,
*Asymptotics of relaxed $k$-ary trees* (`arXiv:2404.08415v1`), together with the verified sparse
multivariate polynomial algebra proving cancellation through order $i^{-1}$, exact extraction of
the leading $j^3 i^{-7/3} \mathrm{Ai}'$ and $j^5 i^{-10/3} \mathrm{Ai}'$ terms, and
kernel-verified exponent domination checks.

## Main declarations

- `polyP`, `tildeX`, `hatX`, `tildeX_eq_polyP`, `hatX_eq_polyP`, `tildeX_neg_one`, `hatX_neg_one`:
  polynomial prefactor and explicit ansatz sequences.
- `Mono5`, `Poly5`, `evalMono5`, `evalPoly5`, `pureDiffAiPoly`, `pureDiffAipPoly`,
  `pureDiffAipRemPoly`, `tildePrefRemPoly`: sparse 5-variable polynomial representation of the
  cleared Taylor-5 recurrence residual and prefactor remainder.
- `pureDiffAiPoly_valid`, `pureDiffAipPoly_bounded_valid`, `pureDiffAipRemPoly_valid`,
  `tildePrefRemPoly_valid`: kernel-verified valuation and large-$z_0$ exponent domination checks.
- `eval_pureDiff`, `eval_pureDiffAip_split`, `eval_tildePrefRemPoly`: exact semantic
  identifications of the residual and remainder polynomials.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### 1. Polynomial Prefactor and Explicit Sequences `tildeX` and `hatX` -/

/-- Scale-normalized polynomial prefactor $P(k, \eta, j, t)$ with $t = i^{-1/3}$ matching
`main.tex` lines 696--703 and 721--729. -/
noncomputable def polyP (k : ℕ) (η j t : ℝ) : ℝ :=
  1 - airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 * j * t ^ 2
    - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * j ^ 2 * t ^ 3
    + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * j * t ^ 3
    + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * j ^ 2 * t ^ 4
    + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * j ^ 3 * t ^ 5
    + η * j ^ 4 * t ^ 6

/-- Definitional unfolding of `polyP`. -/
theorem polyP_def (k : ℕ) (η j t : ℝ) :
    polyP k η j t =
      1 - airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 * j * t ^ 2
        - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * j ^ 2 * t ^ 3
        + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * j * t ^ 3
        + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 * j ^ 2 * t ^ 4
        + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 * j ^ 3 * t ^ 5
        + η * j ^ 4 * t ^ 6 := by rfl

/-- Explicit lower-bound sequence $\tilde{X}_{i, j}$ (`main.tex` lines 696--704), defined literally
in fractional powers of $i$ and $k - 1$. Notice that at $j = -1$, the Airy argument evaluates to
$a_1$, so $\tilde{X}_{i, -1} = 0$. -/
noncomputable def tildeX (k : ℕ) (i j : ℤ) : ℝ :=
  (1
    - ((2 : ℝ) ^ (2 / 3 : ℝ) * airyLargestRoot * ((k : ℝ) - 2)) /
        (6 * ((k : ℝ) - 1) ^ (2 / 3 : ℝ)) * ((j : ℝ) / (i : ℝ) ^ (2 / 3 : ℝ))
    - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) ^ 2 / (i : ℝ))
    + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) / (i : ℝ))
    + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 *
        ((j : ℝ) ^ 2 / (i : ℝ) ^ (4 / 3 : ℝ))
    + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 *
        ((j : ℝ) ^ 3 / (i : ℝ) ^ (5 / 3 : ℝ))) *
    Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) / (i : ℝ) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `tildeX`. -/
theorem tildeX_def (k : ℕ) (i j : ℤ) :
    tildeX k i j =
      (1
        - ((2 : ℝ) ^ (2 / 3 : ℝ) * airyLargestRoot * ((k : ℝ) - 2)) /
            (6 * ((k : ℝ) - 1) ^ (2 / 3 : ℝ)) * ((j : ℝ) / (i : ℝ) ^ (2 / 3 : ℝ))
        - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) ^ 2 / (i : ℝ))
        + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) / (i : ℝ))
        + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 *
            ((j : ℝ) ^ 2 / (i : ℝ) ^ (4 / 3 : ℝ))
        + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 *
            ((j : ℝ) ^ 3 / (i : ℝ) ^ (5 / 3 : ℝ))) *
        Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) / (i : ℝ) ^ (1 / 3 : ℝ)) := by
  rfl

/-- Explicit upper-bound sequence $\hat{X}_{i, j}$ (`main.tex` lines 721--730) with parameter
$\eta$ and the intended $j^4 / i^2$ monomial (line 728's copy-paste $m^4 / n^2$ repaired). -/
noncomputable def hatX (k : ℕ) (η : ℝ) (i j : ℤ) : ℝ :=
  (1
    - ((2 : ℝ) ^ (2 / 3 : ℝ) * airyLargestRoot * ((k : ℝ) - 2)) /
        (6 * ((k : ℝ) - 1) ^ (2 / 3 : ℝ)) * ((j : ℝ) / (i : ℝ) ^ (2 / 3 : ℝ))
    - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) ^ 2 / (i : ℝ))
    + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) / (i : ℝ))
    + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 *
        ((j : ℝ) ^ 2 / (i : ℝ) ^ (4 / 3 : ℝ))
    + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 *
        ((j : ℝ) ^ 3 / (i : ℝ) ^ (5 / 3 : ℝ))
    + η * ((j : ℝ) ^ 4 / (i : ℝ) ^ 2)) *
    Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) / (i : ℝ) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `hatX`. -/
theorem hatX_def (k : ℕ) (η : ℝ) (i j : ℤ) :
    hatX k η i j =
      (1
        - ((2 : ℝ) ^ (2 / 3 : ℝ) * airyLargestRoot * ((k : ℝ) - 2)) /
            (6 * ((k : ℝ) - 1) ^ (2 / 3 : ℝ)) * ((j : ℝ) / (i : ℝ) ^ (2 / 3 : ℝ))
        - ((k : ℝ) + 2) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) ^ 2 / (i : ℝ))
        + (7 * (k : ℝ) - 11) / (6 * ((k : ℝ) - 1)) * ((j : ℝ) / (i : ℝ))
        + airyLargestRoot ^ 2 * ((k : ℝ) - 2) ^ 2 * airyScaleB k ^ 4 / 72 *
            ((j : ℝ) ^ 2 / (i : ℝ) ^ (4 / 3 : ℝ))
        + airyLargestRoot * ((k : ℝ) ^ 2 - 4) ^ 2 * airyScaleB k ^ 5 / 72 *
            ((j : ℝ) ^ 3 / (i : ℝ) ^ (5 / 3 : ℝ))
        + η * ((j : ℝ) ^ 4 / (i : ℝ) ^ 2)) *
        Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) / (i : ℝ) ^ (1 / 3 : ℝ)) := by
  rfl

@[simp] theorem tildeX_neg_one (k : ℕ) (i : ℤ) : tildeX k i (-1) = 0 := by
  simp [tildeX, airyAi_airyLargestRoot]

@[simp] theorem hatX_neg_one (k : ℕ) (η : ℝ) (i : ℤ) : hatX k η i (-1) = 0 := by
  simp [hatX, airyAi_airyLargestRoot]

private theorem two_rpow_two_thirds_div_sub_one {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) ^ (2 / 3 : ℝ) / ((k : ℝ) - 1) ^ (2 / 3 : ℝ) = airyScaleB k ^ 2 := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [airyScaleB_def, Real.div_rpow (by positivity) hk1.le, div_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast (((k : ℝ) - 1) ^ _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hk1.le]
  norm_num

/-- Rewrites `hatX k η i j` in terms of `polyP` and $t = i^{-1/3}$ for $k \ge 2$ and $i > 0$. -/
theorem hatX_eq_polyP {k : ℕ} (hk : 2 ≤ k) (η : ℝ) {i : ℤ} (hi : 0 < i) (j : ℤ) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    hatX k η i j =
      polyP k η (j : ℝ) t * Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * t) := by
  intro t
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have ht2 : t ^ 2 = ((i : ℝ) ^ (2 * (3 : ℝ)⁻¹))⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (2 : ℕ) = -(2 * (3 : ℝ)⁻¹) by norm_num, Real.rpow_neg hi_pos.le]
  have ht3 : t ^ 3 = (i : ℝ)⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have ht4 : t ^ 4 = ((i : ℝ) ^ (4 * (3 : ℝ)⁻¹))⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (4 : ℕ) = -(4 * (3 : ℝ)⁻¹) by norm_num, Real.rpow_neg hi_pos.le]
  have ht5 : t ^ 5 = ((i : ℝ) ^ (5 * (3 : ℝ)⁻¹))⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (5 : ℕ) = -(5 * (3 : ℝ)⁻¹) by norm_num, Real.rpow_neg hi_pos.le]
  have ht6 : t ^ 6 = ((i : ℝ) ^ 2)⁻¹ := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hi_pos.le,
      show (-1 / 3 : ℝ) * (6 : ℕ) = -(2 : ℕ) by norm_num, Real.rpow_neg hi_pos.le,
      Real.rpow_natCast]
  have h13 : t = ((i : ℝ) ^ (1 * (3 : ℝ)⁻¹))⁻¹ := by
    dsimp [t]; rw [show (-1 / 3 : ℝ) = -(1 * (3 : ℝ)⁻¹) by norm_num, Real.rpow_neg hi_pos.le]
  have hB2 := two_rpow_two_thirds_div_sub_one hk
  have hB2' : (2 : ℝ) ^ (2 * (3 : ℝ)⁻¹) * airyLargestRoot * ((k : ℝ) - 2) *
      (6 * ((k : ℝ) - 1) ^ (2 * (3 : ℝ)⁻¹))⁻¹ =
      airyLargestRoot * ((k : ℝ) - 2) * airyScaleB k ^ 2 / 6 := by
    have hB2'' : (2 : ℝ) ^ (2 * (3 : ℝ)⁻¹) / ((k : ℝ) - 1) ^ (2 * (3 : ℝ)⁻¹) =
        airyScaleB k ^ 2 := by simpa only [div_eq_mul_inv] using hB2
    rw [mul_inv, ← hB2'']; ring
  rw [hatX, polyP_def]
  simp only [div_eq_mul_inv, ← ht2, ← ht3, ← ht4, ← ht5, ← ht6, ← h13]
  rw [hB2']
  ring

/-- Rewrites `tildeX k i j` as `hatX k 0 i j`. -/
theorem tildeX_eq_hatX_zero (k : ℕ) (i j : ℤ) : tildeX k i j = hatX k 0 i j := by
  simp [tildeX, hatX]

/-- Rewrites `tildeX k i j` in terms of `polyP` and $t = i^{-1/3}$ for $k \ge 2$ and $i > 0$. -/
theorem tildeX_eq_polyP {k : ℕ} (hk : 2 ≤ k) {i : ℤ} (hi : 0 < i) (j : ℤ) :
    let t : ℝ := (i : ℝ) ^ (-1 / 3 : ℝ)
    tildeX k i j =
      polyP k 0 (j : ℝ) t * Real.airyAi (airyLargestRoot + airyScaleB k * ((j : ℝ) + 1) * t) := by
  rw [tildeX_eq_hatX_zero, hatX_eq_polyP hk 0 hi j]

/-! ### 2. Sparse Multivariate Polynomial Algebra (`Poly5`) -/

/-- Monomial `(eB, ea1, eη, ej, et)` representing $B^{eB} a_1^{ea1} \eta^{e\eta} j^{ej} t^{et}$. -/
abbrev Mono5 := ℤ × ℕ × ℕ × ℕ × ℕ

/-- Sparse multivariate polynomial over `ℚ` in `(B, a₁, η, j, t)`. -/
abbrev Poly5 := List (Mono5 × ℚ)

section ExposePoly5

attribute [local simp] List.all_eq_true

/-- Outer exponent triple `(eη, ej, et)` for grouping `Poly5` terms. -/
abbrev Key3 := ℕ × ℕ × ℕ

/-- Inner exponent pair `(eB, ea1)` within a `(eη, ej, et)` bucket. -/
abbrev SubMono := ℤ × ℕ

/-- Sparse inner polynomial over `(eB, ea1)` with integer coefficients. -/
abbrev SubPoly := List (SubMono × ℤ)

/-- Two-level bucketed representation keeping list lengths `≤ 110` for kernel reduction. -/
abbrev PolyBuckets := List (Key3 × SubPoly)

/-- Fast structural `Int` strict comparison for `SubMono` keys. -/
@[expose] def intLt : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.blt a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.blt b a

/-- Lexicographical strict comparison on `Key3`. -/
@[expose] def key3Lt (a b : Key3) : Bool :=
  if a.1 != b.1 then Nat.blt a.1 b.1
  else if a.2.1 != b.2.1 then Nat.blt a.2.1 b.2.1
  else Nat.blt a.2.2 b.2.2

/-- Lexicographical strict comparison on `SubMono`. -/
@[expose] def subLt (a b : SubMono) : Bool :=
  if a.1 != b.1 then intLt a.1 b.1 else Nat.blt a.2 b.2

/-- Structurally recursive merge helper on `SubPoly`. -/
@[expose] def mergeSubAux (m₁ : SubMono) (c₁ : ℤ) (xs : SubPoly) (rest : SubPoly → SubPoly) :
    SubPoly → SubPoly
  | [] => (m₁, c₁) :: xs
  | (m₂, c₂) :: ys =>
      if m₁.1 == m₂.1 && m₁.2 == m₂.2 then
        let c := c₁ + c₂
        if c == 0 then rest ys else (m₁, c) :: rest ys
      else if subLt m₁ m₂ then (m₁, c₁) :: rest ((m₂, c₂) :: ys)
      else (m₂, c₂) :: mergeSubAux m₁ c₁ xs rest ys

/-- Merge two sorted `SubPoly` lists. -/
@[expose] def mergeSub : SubPoly → SubPoly → SubPoly
  | [], ys => ys
  | (m₁, c₁) :: xs, ys => mergeSubAux m₁ c₁ xs (mergeSub xs) ys

/-- Structurally recursive merge helper on `PolyBuckets`. -/
@[expose] def mergeBucketsAux (k₁ : Key3) (s₁ : SubPoly) (xs : PolyBuckets)
    (rest : PolyBuckets → PolyBuckets) : PolyBuckets → PolyBuckets
  | [] => (k₁, s₁) :: xs
  | (k₂, s₂) :: ys =>
      if k₁.1 == k₂.1 && k₁.2.1 == k₂.2.1 && k₁.2.2 == k₂.2.2 then
        let s := mergeSub s₁ s₂
        match s with
        | [] => rest ys
        | _ :: _ => (k₁, s) :: rest ys
      else if key3Lt k₁ k₂ then (k₁, s₁) :: rest ((k₂, s₂) :: ys)
      else (k₂, s₂) :: mergeBucketsAux k₁ s₁ xs rest ys

/-- Merge two sorted `PolyBuckets` maps. -/
@[expose] def mergeB : PolyBuckets → PolyBuckets → PolyBuckets
  | [], ys => ys
  | (k₁, s₁) :: xs, ys => mergeBucketsAux k₁ s₁ xs (mergeB xs) ys

/-- Scale a `SubPoly` by a single `(m, q)` term. -/
@[expose] def scaleSub (m : SubMono) (q : ℤ) (xs : SubPoly) : SubPoly :=
  if q == 0 then [] else xs.map fun (m', c') ↦ ((m.1 + m'.1, m.2 + m'.2), q * c')

/-- Multiply two `SubPoly` polynomials. -/
@[expose] def mulSub : SubPoly → SubPoly → SubPoly
  | [], _ => []
  | (m, c) :: xs, ys => mergeSub (scaleSub m c ys) (mulSub xs ys)

/-- Multiply a single `(k₁, s₁)` bucket across a `PolyBuckets`. -/
@[expose] def scaleBucket (k₁ : Key3) (s₁ : SubPoly) (ys : PolyBuckets) : PolyBuckets :=
  ys.filterMap fun (k₂, s₂) ↦
    let s := mulSub s₁ s₂
    if s.isEmpty then none
    else some ((k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2), s)

/-- Multiply two `PolyBuckets` polynomials. -/
@[expose] def mulB : PolyBuckets → PolyBuckets → PolyBuckets
  | [], _ => []
  | (k₁, s₁) :: xs, ys => mergeB (scaleBucket k₁ s₁ ys) (mulB xs ys)

/-- Negate a `PolyBuckets` polynomial. -/
@[expose] def negB (xs : PolyBuckets) : PolyBuckets :=
  xs.map fun (k, s) ↦ (k, s.map fun (m, c) ↦ (m, -c))

/-- Subtract two `PolyBuckets` polynomials. -/
@[expose] def subB (xs ys : PolyBuckets) : PolyBuckets := mergeB xs (negB ys)

/-- Constant `PolyBuckets` constructor. -/
@[expose] def constB (n : ℤ) : PolyBuckets := if n == 0 then [] else [((0, 0, 0), [((0, 0), n)])]

/-- `PolyBuckets` constructor for $B^e$. -/
@[expose] def varBB (e : ℤ) : PolyBuckets := [((0, 0, 0), [((e, 0), 1)])]

/-- `PolyBuckets` constructor for $a_1$. -/
@[expose] def varA1B : PolyBuckets := [((0, 0, 0), [((0, 1), 1)])]

/-- `PolyBuckets` constructor for $\eta$. -/
@[expose] def varEtaB : PolyBuckets := [((1, 0, 0), [((0, 0), 1)])]

/-- `PolyBuckets` constructor for $j$. -/
@[expose] def varJB : PolyBuckets := [((0, 1, 0), [((0, 0), 1)])]

/-- `PolyBuckets` constructor for $t^e$. -/
@[expose] def varTB (e : ℕ) : PolyBuckets := [((0, 0, e), [((0, 0), 1)])]

/-- Flatten a `PolyBuckets` scaled by `denom⁻¹` into canonical `Poly5`. -/
@[expose] def bucketsToPoly5 (denom : ℚ) (xs : PolyBuckets) : Poly5 :=
  xs.flatMap fun (k, s) ↦ s.map fun (m, c) ↦ ((m.1, m.2, k.1, k.2.1, k.2.2), (c : ℚ) / denom)

end ExposePoly5

/-- Evaluation of a monomial `Mono5` at `(B, a₁, η, j, t : ℝ)`. -/
noncomputable def evalMono5 (B a₁ η j t : ℝ) (m : Mono5) : ℝ :=
  B ^ m.1 * a₁ ^ m.2.1 * η ^ m.2.2.1 * j ^ m.2.2.2.1 * t ^ m.2.2.2.2

/-- Definitional unfolding of `evalMono5`. -/
theorem evalMono5_def (B a₁ η j t : ℝ) (m : Mono5) :
    evalMono5 B a₁ η j t m =
      B ^ m.1 * a₁ ^ m.2.1 * η ^ m.2.2.1 * j ^ m.2.2.2.1 * t ^ m.2.2.2.2 := by rfl

/-- Evaluation of a sparse polynomial `Poly5` at `(B, a₁, η, j, t : ℝ)`. -/
noncomputable def evalPoly5 (B a₁ η j t : ℝ) : Poly5 → ℝ
  | [] => 0
  | (m, q) :: rest => (q : ℝ) * evalMono5 B a₁ η j t m + evalPoly5 B a₁ η j t rest

/-- Evaluation of the empty `Poly5`. -/
@[simp] theorem evalPoly5_nil (B a₁ η j t : ℝ) : evalPoly5 B a₁ η j t [] = 0 := by rfl

/-- Evaluation of a `cons` cell of `Poly5`. -/
@[simp] theorem evalPoly5_cons (B a₁ η j t : ℝ) (m : Mono5) (q : ℚ) (p : Poly5) :
    evalPoly5 B a₁ η j t ((m, q) :: p) =
      (q : ℝ) * evalMono5 B a₁ η j t m + evalPoly5 B a₁ η j t p := by rfl

private theorem evalPoly5_append (B a₁ η j t : ℝ) (xs ys : Poly5) :
    evalPoly5 B a₁ η j t (xs ++ ys) =
      evalPoly5 B a₁ η j t xs + evalPoly5 B a₁ η j t ys := by
  induction xs with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨m, q⟩
    simp only [List.cons_append, evalPoly5_cons, ih]; ring

private noncomputable def evalSub (B a₁ : ℝ) : SubPoly → ℝ
  | [] => 0
  | (m, c) :: rest => (c : ℝ) * (B ^ m.1 * a₁ ^ m.2) + evalSub B a₁ rest

private noncomputable def evalBuckets (B a₁ η j t : ℝ) : PolyBuckets → ℝ
  | [] => 0
  | (k, s) :: rest =>
      evalSub B a₁ s * (η ^ k.1 * j ^ k.2.1 * t ^ k.2.2) + evalBuckets B a₁ η j t rest

private theorem evalPoly5_bucketsToPoly5 {denom : ℚ} (B a₁ η j t : ℝ)
    (xs : PolyBuckets) :
    evalPoly5 B a₁ η j t (bucketsToPoly5 denom xs) = evalBuckets B a₁ η j t xs / (denom : ℝ) := by
  induction xs with
  | nil => simp [bucketsToPoly5, evalBuckets]
  | cons hd₀ rest ih =>
    rcases hd₀ with ⟨k, s⟩
    rw [bucketsToPoly5, List.flatMap_cons, evalPoly5_append, ← bucketsToPoly5, ih, evalBuckets,
      add_div]
    congr 1
    induction s with
    | nil => simp [evalSub]
    | cons hdm srest ihs =>
      rcases hdm with ⟨m, c⟩
      simp only [List.map_cons, evalPoly5_cons, evalSub, ihs, evalMono5_def]
      push_cast; ring

private theorem evalSub_mergeSub (B a₁ : ℝ) (xs ys : SubPoly) :
    evalSub B a₁ (mergeSub xs ys) = evalSub B a₁ xs + evalSub B a₁ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeSub, evalSub]
  | cons hd₁ xs ihx =>
    rcases hd₁ with ⟨m₁, c₁⟩
    rw [mergeSub]
    induction ys with
    | nil => simp [mergeSubAux, evalSub]
    | cons hd₂ ys ihy =>
      rcases hd₂ with ⟨m₂, c₂⟩
      dsimp only [mergeSubAux]
      by_cases hm : (m₁.1 == m₂.1 && m₁.2 == m₂.2) = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        have hm_eq : m₁ = m₂ := Prod.ext hm.1 hm.2
        subst hm_eq
        by_cases hc : (c₁ + c₂ == 0) = true
        · simp only [hc, ↓reduceIte, ihx, evalSub]
          have hc0 : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hc)
          calc evalSub B a₁ xs + evalSub B a₁ ys
              = ((c₁ : ℝ) + (c₂ : ℝ)) * (B ^ m₁.1 * a₁ ^ m₁.2) +
                  (evalSub B a₁ xs + evalSub B a₁ ys) := by rw [hc0]; ring
            _ = _ := by ring
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalSub, ihx]
          push_cast; ring
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : subLt m₁ m₂ = true
        · simp only [hlt, ↓reduceIte, evalSub, ihx]; ring
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalSub, ihy]; ring

private theorem evalBuckets_mergeB (B a₁ η j t : ℝ) (xs ys : PolyBuckets) :
    evalBuckets B a₁ η j t (mergeB xs ys) =
      evalBuckets B a₁ η j t xs + evalBuckets B a₁ η j t ys := by
  induction xs generalizing ys with
  | nil => simp [mergeB, evalBuckets]
  | cons hd₁ xs ihx =>
    rcases hd₁ with ⟨k₁, s₁⟩
    rw [mergeB]
    induction ys with
    | nil => simp [mergeBucketsAux, evalBuckets]
    | cons hd₂ ys ihy =>
      rcases hd₂ with ⟨k₂, s₂⟩
      dsimp only [mergeBucketsAux]
      by_cases hk : (k₁.1 == k₂.1 && k₁.2.1 == k₂.2.1 && k₁.2.2 == k₂.2.2) = true
      · simp only [hk, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        have hk_eq : k₁ = k₂ := Prod.ext hk.1.1 (Prod.ext hk.1.2 hk.2)
        subst hk_eq
        cases hs : mergeSub s₁ s₂ with
        | nil =>
          simp only [ihx, evalBuckets]
          have hsum0 : evalSub B a₁ s₁ + evalSub B a₁ s₂ = 0 := by
            rw [← evalSub_mergeSub, hs]; rfl
          calc evalBuckets B a₁ η j t xs + evalBuckets B a₁ η j t ys
              = (evalSub B a₁ s₁ + evalSub B a₁ s₂) * (η ^ k₁.1 * j ^ k₁.2.1 * t ^ k₁.2.2) +
                  (evalBuckets B a₁ η j t xs + evalBuckets B a₁ η j t ys) := by
                rw [hsum0]; ring
            _ = _ := by ring
        | cons hd tl =>
          simp only [evalBuckets, ihx]
          have hs' : evalSub B a₁ (hd :: tl) = evalSub B a₁ s₁ + evalSub B a₁ s₂ := by
            rw [← hs, evalSub_mergeSub]
          rw [hs']; ring
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : key3Lt k₁ k₂ = true
        · simp only [hlt, ↓reduceIte, evalBuckets, ihx]; ring
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalBuckets, ihy]; ring

private theorem evalSub_scaleSub {B : ℝ} (hB : B ≠ 0) (a₁ : ℝ) (m : SubMono) (q : ℤ)
    (xs : SubPoly) :
    evalSub B a₁ (scaleSub m q xs) = (q : ℝ) * (B ^ m.1 * a₁ ^ m.2) * evalSub B a₁ xs := by
  rw [scaleSub]
  by_cases hq : (q == 0) = true
  · simp only [hq, ↓reduceIte, evalSub]
    have hq0 : (q : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hq)
    simp [hq0]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    induction xs with
    | nil => simp [evalSub]
    | cons hd rest ih =>
      rcases hd with ⟨m', c'⟩
      simp only [List.map_cons, evalSub, ih, zpow_add₀ hB, pow_add]
      push_cast; ring

private theorem evalSub_mulSub {B : ℝ} (hB : B ≠ 0) (a₁ : ℝ) (xs ys : SubPoly) :
    evalSub B a₁ (mulSub xs ys) = evalSub B a₁ xs * evalSub B a₁ ys := by
  induction xs with
  | nil => simp [mulSub, evalSub]
  | cons hd rest ih =>
    rcases hd with ⟨m, q⟩
    rw [mulSub, evalSub_mergeSub, evalSub_scaleSub hB, ih, evalSub]; ring

private theorem evalBuckets_scaleBucket {B : ℝ} (hB : B ≠ 0) (a₁ η j t : ℝ) (k₁ : Key3)
    (s₁ : SubPoly) (ys : PolyBuckets) :
    evalBuckets B a₁ η j t (scaleBucket k₁ s₁ ys) =
      evalSub B a₁ s₁ * (η ^ k₁.1 * j ^ k₁.2.1 * t ^ k₁.2.2) * evalBuckets B a₁ η j t ys := by
  rw [scaleBucket]
  induction ys with
  | nil => simp [evalBuckets]
  | cons hd rest ih =>
    rcases hd with ⟨k₂, s₂⟩
    rw [List.filterMap_cons]
    dsimp only
    by_cases he : (mulSub s₁ s₂).isEmpty = true
    · simp only [he, ↓reduceIte, ih, evalBuckets]
      have hnil : mulSub s₁ s₂ = [] := List.isEmpty_iff.mp he
      have hm0 : evalSub B a₁ s₁ * evalSub B a₁ s₂ = 0 := by
        rw [← evalSub_mulSub hB, hnil]; rfl
      calc evalSub B a₁ s₁ * (η ^ k₁.1 * j ^ k₁.2.1 * t ^ k₁.2.2) *
              evalBuckets B a₁ η j t rest
          = evalSub B a₁ s₁ * evalSub B a₁ s₂ * (η ^ k₁.1 * j ^ k₁.2.1 * t ^ k₁.2.2) *
              (η ^ k₂.1 * j ^ k₂.2.1 * t ^ k₂.2.2) +
            evalSub B a₁ s₁ * (η ^ k₁.1 * j ^ k₁.2.1 * t ^ k₁.2.2) *
              evalBuckets B a₁ η j t rest := by rw [hm0]; ring
        _ = _ := by ring
    · simp only [he, Bool.false_eq_true, ↓reduceIte, evalBuckets, ih, evalSub_mulSub hB, pow_add]
      ring

private theorem evalBuckets_mulB {B : ℝ} (hB : B ≠ 0) (a₁ η j t : ℝ) (xs ys : PolyBuckets) :
    evalBuckets B a₁ η j t (mulB xs ys) =
      evalBuckets B a₁ η j t xs * evalBuckets B a₁ η j t ys := by
  induction xs with
  | nil => simp [mulB, evalBuckets]
  | cons hd rest ih =>
    rcases hd with ⟨k, s⟩
    rw [mulB, evalBuckets_mergeB, evalBuckets_scaleBucket hB, ih, evalBuckets]; ring

private theorem evalBuckets_negB (B a₁ η j t : ℝ) (xs : PolyBuckets) :
    evalBuckets B a₁ η j t (negB xs) = -evalBuckets B a₁ η j t xs := by
  rw [negB]
  induction xs with
  | nil => simp [evalBuckets]
  | cons hd rest ih =>
    rcases hd with ⟨k, s⟩
    simp only [List.map_cons, evalBuckets, ih]
    have hs : evalSub B a₁ (s.map fun (m, c) ↦ (m, -c)) = -evalSub B a₁ s := by
      induction s with
      | nil => simp [evalSub]
      | cons hds rests ihs =>
        rcases hds with ⟨m, c⟩
        simp only [List.map_cons, evalSub, ihs]; push_cast; ring
    rw [hs]; ring

private theorem evalBuckets_subB (B a₁ η j t : ℝ) (xs ys : PolyBuckets) :
    evalBuckets B a₁ η j t (subB xs ys) =
      evalBuckets B a₁ η j t xs - evalBuckets B a₁ η j t ys := by
  rw [subB, evalBuckets_mergeB, evalBuckets_negB]; ring

private theorem evalBuckets_constB (B a₁ η j t : ℝ) (n : ℤ) :
    evalBuckets B a₁ η j t (constB n) = (n : ℝ) := by
  rw [constB]
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte, evalBuckets]
    exact_mod_cast (beq_iff_eq.mp hn).symm
  · simp [hn, evalBuckets, evalSub]

private theorem evalBuckets_varBB (B a₁ η j t : ℝ) (e : ℤ) :
    evalBuckets B a₁ η j t (varBB e) = B ^ e := by
  simp [varBB, evalBuckets, evalSub]

private theorem evalBuckets_varA1B (B a₁ η j t : ℝ) :
    evalBuckets B a₁ η j t varA1B = a₁ := by
  simp [varA1B, evalBuckets, evalSub]

private theorem evalBuckets_varEtaB (B a₁ η j t : ℝ) :
    evalBuckets B a₁ η j t varEtaB = η := by
  simp [varEtaB, evalBuckets, evalSub]

private theorem evalBuckets_varJB (B a₁ η j t : ℝ) :
    evalBuckets B a₁ η j t varJB = j := by
  simp [varJB, evalBuckets, evalSub]

private theorem evalBuckets_varTB (B a₁ η j t : ℝ) (e : ℕ) :
    evalBuckets B a₁ η j t (varTB e) = t ^ e := by
  simp [varTB, evalBuckets, evalSub]

private theorem evalBuckets_filter_eta_zero (B a₁ j t : ℝ) (xs : PolyBuckets) :
    evalBuckets B a₁ 0 j t (xs.filter (fun kv ↦ kv.1.1 == 0)) = evalBuckets B a₁ 0 j t xs := by
  induction xs with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨k, s⟩
    rw [List.filter_cons]
    by_cases hk : (k.1 == 0) = true
    · simp only [hk, ↓reduceIte, evalBuckets, ih]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, ih, evalBuckets]
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (beq_iff_eq.mpr h)
      simp [zero_pow hk0]

private theorem bucketsToPoly5_all (denom : ℚ) (okKey : Key3 → Bool) (okM : Mono5 → Bool)
    (hcompat : ∀ (k : Key3) (m : SubMono),
      okKey k = true → okM (m.1, m.2, k.1, k.2.1, k.2.2) = true)
    {b : PolyBuckets} (hb : b.all (fun kv ↦ okKey kv.1) = true) :
    (bucketsToPoly5 denom b).all (fun mc ↦ okM mc.1) = true := by
  rw [List.all_eq_true] at hb ⊢
  intro mc hmc
  rw [bucketsToPoly5, List.mem_flatMap] at hmc
  rcases hmc with ⟨⟨k, s⟩, hks, hm⟩
  rw [List.mem_map] at hm
  rcases hm with ⟨⟨m, c⟩, _, rfl⟩
  exact hcompat k m (hb (k, s) hks)

/-! ### 3. Symbolic Residual Polynomials and Kernel-Verified Domination Checks -/

section ExposeResidualPoly5

/-- Bucketed representation of $k - 1 = 2 B^{-3}$. -/
@[expose] def km1B : PolyBuckets := mulB (constB 2) (varBB (-3))

/-- Bucketed representation of $k = 1 + (k - 1)$. -/
@[expose] def kB : PolyBuckets := mergeB (constB 1) km1B

/-- Bucketed representation of $k - 2$. -/
@[expose] def km2B : PolyBuckets := subB kB (constB 2)

/-- Bucketed representation of $k + 2$. -/
@[expose] def kp2B : PolyBuckets := mergeB kB (constB 2)

/-- Bucketed representation of $7k - 11$. -/
@[expose] def k7m11B : PolyBuckets := subB (mulB (constB 7) kB) (constB 11)

/-- Bucketed representation of $(k^2 - 4)^2$. -/
@[expose] def ksqM4SqB : PolyBuckets :=
  let ksq := subB (mulB kB kB) (constB 4)
  mulB ksq ksq

/-- Bucketed representation of $72 \cdot \mathrm{polyP}(k, \eta, p, t)$. -/
@[expose] def polyPB (p : PolyBuckets) : PolyBuckets :=
  mergeB (constB 72)
    (mergeB (mulB (constB (-12)) (mulB varA1B (mulB km2B (mulB (varBB 2) (mulB p (varTB 2))))))
      (mergeB (mulB (constB (-6)) (mulB kp2B (mulB (varBB 3) (mulB (mulB p p) (varTB 3)))))
        (mergeB (mulB (constB 6) (mulB k7m11B (mulB (varBB 3) (mulB p (varTB 3)))))
          (mergeB
            (mulB (mulB varA1B varA1B)
              (mulB (mulB km2B km2B) (mulB (varBB 4) (mulB (mulB p p) (varTB 4)))))
            (mergeB
              (mulB varA1B
                (mulB ksqM4SqB (mulB (varBB 5) (mulB (mulB p (mulB p p)) (varTB 5)))))
              (mulB (constB 72)
                (mulB varEtaB (mulB (mulB (mulB p p) (mulB p p)) (varTB 6)))))))))

/-- Bucketed representation of $z_0 = a_1 + B(j + 1)t$. -/
@[expose] def z0B : PolyBuckets :=
  mergeB varA1B (mulB (varBB 1) (mulB (mergeB varJB (constB 1)) (varTB 1)))

/-- Bucketed representation of $\delta_0^- = -B t$. -/
@[expose] def d0mB : PolyBuckets := mulB (constB (-1)) (mulB (varBB 1) (varTB 1))

/-- Bucketed representation of $\delta_0^+ = (k - 1) B t$. -/
@[expose] def d0pB : PolyBuckets := mulB km1B (mulB (varBB 1) (varTB 1))

/-- Bucketed representation of $120 \delta_{\mathrm{lin}}^-$. -/
@[expose] def dlinmB : PolyBuckets :=
  mergeB (mulB (constB 120) d0mB) (mulB (constB 40) (mulB (varBB 1) (mulB varJB (varTB 4))))

/-- Bucketed representation of $120 \delta_{\mathrm{lin}}^+$. -/
@[expose] def dlinpB : PolyBuckets :=
  mergeB (mulB (constB 120) d0pB)
    (mulB (constB 40) (mulB (varBB 1) (mulB (mergeB varJB kB) (varTB 4))))

/-- Bucketed representation of $120 \cdot \mathrm{airyTaylorCos5}(z_0, \delta_0)$. -/
@[expose] def cos5B (d₀p : PolyBuckets) : PolyBuckets :=
  let d2 := mulB d₀p d₀p
  let d3 := mulB d₀p d2
  let d4 := mulB d2 d2
  let d5 := mulB d₀p d4
  let z2 := mulB z0B z0B
  mergeB (constB 120)
    (mergeB (mulB (constB 60) (mulB z0B d2))
      (mergeB (mulB (constB 20) d3)
        (mergeB (mulB (constB 5) (mulB z2 d4))
          (mulB (constB 4) (mulB z0B d5)))))

/-- Bucketed representation of
$120 (\mathrm{airyTaylorSin5}(z_0, \delta_0) + \delta_{\mathrm{lin}} - \delta_0)$. -/
@[expose] def sin5B (d₀p dlinp : PolyBuckets) : PolyBuckets :=
  let d2 := mulB d₀p d₀p
  let d3 := mulB d₀p d2
  let d4 := mulB d2 d2
  let d5 := mulB d₀p d4
  let z2 := mulB z0B z0B
  mergeB dlinp
    (mergeB (mulB (constB 20) (mulB z0B d3))
      (mergeB (mulB (constB 10) d4)
        (mulB z2 d5)))

/-- Bucketed representation of $(k - 1) + j t^3$. -/
@[expose] def denomB : PolyBuckets := mergeB km1B (mulB varJB (varTB 3))

/-- Bucketed representation of $(k - 1)^2 (1 + (k - j) t^3)$. -/
@[expose] def uNumB : PolyBuckets :=
  mulB (mulB km1B km1B) (mergeB (constB 1) (mulB (subB kB varJB) (varTB 3)))

/-- Bucketed representation of $120 s_0$. -/
@[expose] def s0B : PolyBuckets :=
  mulB (constB 20)
    (mulB kB
      (mergeB (constB 6)
        (mergeB (mulB (constB 6) (mulB (mulB varA1B (varBB (-1))) (varTB 2)))
          (mulB (subB (mulB (constB 7) kB) (constB 6)) (varTB 3)))))

/-- Bucketed representation of $j - 1$. -/
@[expose] def jm1B : PolyBuckets := subB varJB (constB 1)

/-- Bucketed representation of $j + k - 1$. -/
@[expose] def jpkm1B : PolyBuckets := mergeB varJB km1B

/-- Bucketed $8640 \cdot \mathrm{pureDiffAi}$. -/
@[expose] def pureDiffAiB : PolyBuckets :=
  subB (mulB denomB (mulB (polyPB varJB) s0B))
    (mergeB
      (mulB uNumB (mulB (polyPB jm1B) (cos5B d0mB)))
      (mulB denomB (mulB (polyPB jpkm1B) (cos5B d0pB))))

/-- Cleared $\mathrm{Ai}(z_0)$ coefficient of the Taylor-5 recurrence residual (`Poly5`). -/
def pureDiffAiPoly : Poly5 := bucketsToPoly5 8640 pureDiffAiB

/-- Bucketed $8640 \cdot \mathrm{pureDiffAip}$. -/
@[expose] def pureDiffAipB : PolyBuckets :=
  negB
    (mergeB
      (mulB uNumB (mulB (polyPB jm1B) (sin5B d0mB dlinmB)))
      (mulB denomB (mulB (polyPB jpkm1B) (sin5B d0pB dlinpB))))

/-- Cleared $-\mathrm{Ai}'(z_0)$ coefficient of the Taylor-5 recurrence residual (`Poly5`). -/
def pureDiffAipPoly : Poly5 := bucketsToPoly5 8640 pureDiffAipB

/-- Bucketed $8640 \cdot c_{3, 7}$. -/
@[expose] def c37B : PolyBuckets :=
  mulB (constB 480)
    (mulB (varBB 1)
      (mulB kB (subB (mulB kp2B kp2B) (mulB (constB 72) (mulB (mulB km1B km1B) varEtaB)))))

/-- Bucketed $8640 \cdot c_{5, 10}$. -/
@[expose] def c510B : PolyBuckets :=
  mulB (constB (-2880)) (mulB (varBB 1) (mulB kB (mulB km1B (mulB kp2B varEtaB))))

/-- Bucketed $8640 \cdot \mathrm{pureDiffAipRem}$. -/
@[expose] def pureDiffAipRemB : PolyBuckets :=
  subB pureDiffAipB
    (mergeB
      (mulB c37B (mulB (mulB varJB (mulB varJB varJB)) (varTB 7)))
      (mulB c510B (mulB (mulB varJB (mulB varJB (mulB varJB (mulB varJB varJB)))) (varTB 10))))

/-- Remainder of `pureDiffAipPoly` after subtracting $c_{3, 7} j^3 t^7 + c_{5, 10} j^5 t^{10}$. -/
def pureDiffAipRemPoly : Poly5 := bucketsToPoly5 8640 pureDiffAipRemB

/-- Bucketed $72 \cdot (((k - 1) + j t^3) \mathrm{polyP}(k, 0, j, t) - (k - 1))$ ($\eta$-free). -/
@[expose] def tildePrefRemB : PolyBuckets :=
  (subB (mulB denomB (polyPB varJB)) (mulB (constB 72) km1B)).filter (fun kv ↦ kv.1.1 == 0)

/-- Remainder of the cleared prefactor `((k - 1) + j t^3) polyP k 0 j t - (k - 1)`. -/
def tildePrefRemPoly : Poly5 := bucketsToPoly5 72 tildePrefRemB

/-- Half-integer exponent domination check for the `tilde` large-$z_0$ regime. -/
@[expose] def okHalfTilde (ea eb : ℕ) : Bool :=
  if ea ≤ 7 then decide (51 ≤ 7 * eb - 8 * ea) else decide (2 * ea + 1 ≤ eb)

/-- Half-integer exponent domination check for the `hat` large-$z_0$ regime. -/
@[expose] def okHalfHat (ea eb : ℕ) : Bool :=
  if ea ≤ 7 then decide (51 ≤ 7 * eb - 8 * ea)
  else if ea < 11 then decide (10 + 3 * ea ≤ 2 * eb)
  else decide (21 < eb ∧ 3 * ea ≤ eb + 12)

/-- `tilde` large-$z_0$ check on an $\eta$-free monomial (with optional $\sqrt{j t}$ shift). -/
@[expose] def okTildeMono (isAip : Bool) (m : Mono5) : Bool :=
  decide (m.2.2.1 = 0) &&
    okHalfTilde (2 * m.2.2.2.1 + if isAip then 1 else 0) (2 * m.2.2.2.2 + if isAip then 1 else 0)

/-- `tilde` prefactor-remainder domination check. -/
@[expose] def okTildePrefRemMono (m : Mono5) : Bool :=
  decide (m.2.2.1 = 0) && okHalfTilde (2 * m.2.2.2.1) (2 * m.2.2.2.2 + 7)

/-- `hat` large-$z_0$ check on a monomial (with optional $\sqrt{j t}$ shift). -/
@[expose] def okHatMono (isAip : Bool) (m : Mono5) : Bool :=
  decide (m.2.2.1 ≤ 1) &&
    okHalfHat (2 * m.2.2.2.1 + if isAip then 1 else 0) (2 * m.2.2.2.2 + if isAip then 1 else 0)

/-- Bounded-$z_0$ check on `Ai` residual monomials: $e_j + 4 \le e_t$. -/
@[expose] def okBoundedAi (m : Mono5) : Bool :=
  decide (m.2.2.2.1 + 4 ≤ m.2.2.2.2)

/-- Bounded-$z_0$ check on `Ai'` residual monomials. -/
@[expose] def okBoundedAip (m : Mono5) : Bool :=
  decide ((m.2.2.2.1 = 0 → 5 ≤ m.2.2.2.2) ∧ m.2.2.2.1 + 4 ≤ m.2.2.2.2 ∧ 5 ≤ m.2.2.2.2)

/-- `Key3`-level `tilde` domination predicate. -/
@[expose] def okTildeKey (isAip : Bool) (k : Key3) : Bool :=
  decide (k.1 = 0) &&
    okHalfTilde (2 * k.2.1 + if isAip then 1 else 0) (2 * k.2.2 + if isAip then 1 else 0)

/-- `Key3`-level `tildePrefRem` domination predicate. -/
@[expose] def okTildePrefRemKey (k : Key3) : Bool :=
  decide (k.1 = 0) && okHalfTilde (2 * k.2.1) (2 * k.2.2 + 7)

/-- `Key3`-level `hat` domination predicate. -/
@[expose] def okHatKey (isAip : Bool) (k : Key3) : Bool :=
  decide (k.1 ≤ 1) &&
    okHalfHat (2 * k.2.1 + if isAip then 1 else 0) (2 * k.2.2 + if isAip then 1 else 0)

/-- `Key3`-level bounded-`Ai` predicate. -/
@[expose] def okBoundedAiKey (k : Key3) : Bool :=
  decide (k.2.1 + 4 ≤ k.2.2)

/-- `Key3`-level bounded-`Ai'` predicate. -/
@[expose] def okBoundedAipKey (k : Key3) : Bool :=
  decide ((k.2.1 = 0 → 5 ≤ k.2.2) ∧ k.2.1 + 4 ≤ k.2.2 ∧ 5 ≤ k.2.2)

end ExposeResidualPoly5

theorem okHalfTilde_eq_true_iff (ea eb : ℕ) :
    okHalfTilde ea eb = true ↔
      if ea ≤ 7 then 51 ≤ 7 * eb - 8 * ea else 2 * ea + 1 ≤ eb := by
  unfold okHalfTilde
  split_ifs <;> simp

theorem okHalfHat_eq_true_iff (ea eb : ℕ) :
    okHalfHat ea eb = true ↔
      if ea ≤ 7 then 51 ≤ 7 * eb - 8 * ea
      else if ea < 11 then 10 + 3 * ea ≤ 2 * eb
      else 21 < eb ∧ 3 * ea ≤ eb + 12 := by
  unfold okHalfHat
  split_ifs <;> simp

theorem okTildeMono_eq_true_iff (isAip : Bool) (m : Mono5) :
    okTildeMono isAip m = true ↔
      m.2.2.1 = 0 ∧
        okHalfTilde (2 * m.2.2.2.1 + if isAip then 1 else 0)
          (2 * m.2.2.2.2 + if isAip then 1 else 0) = true := by
  simp [okTildeMono]

theorem okTildePrefRemMono_eq_true_iff (m : Mono5) :
    okTildePrefRemMono m = true ↔
      m.2.2.1 = 0 ∧ okHalfTilde (2 * m.2.2.2.1) (2 * m.2.2.2.2 + 7) = true := by
  simp [okTildePrefRemMono]

theorem okHatMono_eq_true_iff (isAip : Bool) (m : Mono5) :
    okHatMono isAip m = true ↔
      m.2.2.1 ≤ 1 ∧
        okHalfHat (2 * m.2.2.2.1 + if isAip then 1 else 0)
          (2 * m.2.2.2.2 + if isAip then 1 else 0) = true := by
  simp [okHatMono]

theorem okBoundedAi_eq_true_iff (m : Mono5) :
    okBoundedAi m = true ↔ m.2.2.2.1 + 4 ≤ m.2.2.2.2 := by
  simp [okBoundedAi]

theorem okBoundedAip_eq_true_iff (m : Mono5) :
    okBoundedAip m = true ↔
      (m.2.2.2.1 = 0 → 5 ≤ m.2.2.2.2) ∧ m.2.2.2.1 + 4 ≤ m.2.2.2.2 ∧ 5 ≤ m.2.2.2.2 := by
  simp [okBoundedAip]
  tauto

private theorem pureDiffAiB_valid :
    pureDiffAiB.all (fun kv ↦ okBoundedAiKey kv.1) = true ∧
    pureDiffAiB.all (fun kv ↦ if kv.1.1 == 0 then okTildeKey false kv.1 else true) = true ∧
    pureDiffAiB.all (fun kv ↦ okHatKey false kv.1) = true := by
  decide

/-- Kernel-verified domination checks for `pureDiffAiPoly` in both bounded and large-$z_0$
regimes. -/
theorem pureDiffAiPoly_valid :
    pureDiffAiPoly.all (fun mc ↦ okBoundedAi mc.1) = true ∧
    pureDiffAiPoly.all (fun mc ↦ if mc.1.2.2.1 == 0 then okTildeMono false mc.1 else true) = true ∧
    pureDiffAiPoly.all (fun mc ↦ okHatMono false mc.1) = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact bucketsToPoly5_all 8640 okBoundedAiKey okBoundedAi (fun _ _ h ↦ h) pureDiffAiB_valid.1
  · exact bucketsToPoly5_all 8640
      (fun k ↦ if k.1 == 0 then okTildeKey false k else true)
      (fun m ↦ if m.2.2.1 == 0 then okTildeMono false m else true)
      (fun _ _ h ↦ h) pureDiffAiB_valid.2.1
  · exact bucketsToPoly5_all 8640 (okHatKey false) (okHatMono false)
      (fun _ _ h ↦ h) pureDiffAiB_valid.2.2

private theorem pureDiffAipB_bounded_valid :
    pureDiffAipB.all (fun kv ↦ okBoundedAipKey kv.1) = true := by
  decide

/-- Kernel-verified bounded-$z_0$ domination check for `pureDiffAipPoly`. -/
theorem pureDiffAipPoly_bounded_valid :
    pureDiffAipPoly.all (fun mc ↦ okBoundedAip mc.1) = true :=
  bucketsToPoly5_all 8640 okBoundedAipKey okBoundedAip (fun _ _ h ↦ h) pureDiffAipB_bounded_valid

private theorem pureDiffAipRemB_valid :
    pureDiffAipRemB.all
      (fun kv ↦ if kv.1.1 == 0 then okTildeKey true kv.1 else true) = true ∧
    pureDiffAipRemB.all (fun kv ↦ okHatKey true kv.1) = true := by
  decide

/-- Kernel-verified large-$z_0$ domination checks for `pureDiffAipRemPoly`. -/
theorem pureDiffAipRemPoly_valid :
    pureDiffAipRemPoly.all
      (fun mc ↦ if mc.1.2.2.1 == 0 then okTildeMono true mc.1 else true) = true ∧
    pureDiffAipRemPoly.all (fun mc ↦ okHatMono true mc.1) = true := by
  refine ⟨?_, ?_⟩
  · exact bucketsToPoly5_all 8640
      (fun k ↦ if k.1 == 0 then okTildeKey true k else true)
      (fun m ↦ if m.2.2.1 == 0 then okTildeMono true m else true)
      (fun _ _ h ↦ h) pureDiffAipRemB_valid.1
  · exact bucketsToPoly5_all 8640 (okHatKey true) (okHatMono true)
      (fun _ _ h ↦ h) pureDiffAipRemB_valid.2

private theorem tildePrefRemB_valid :
    tildePrefRemB.all (fun kv ↦ okTildePrefRemKey kv.1) = true := by
  decide

/-- Kernel-verified large-$z_0$ domination check for `tildePrefRemPoly`. -/
theorem tildePrefRemPoly_valid :
    tildePrefRemPoly.all (fun mc ↦ okTildePrefRemMono mc.1) = true :=
  bucketsToPoly5_all 72 okTildePrefRemKey okTildePrefRemMono (fun _ _ h ↦ h) tildePrefRemB_valid

/-! ### 4. Semantic Identifications for `evalPoly5` -/

private theorem eval_km1B {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t km1B = (k : ℝ) - 1 := by
  have hB := airyScaleB_pos hk
  have hpow := airyScaleB_pow_three_mul hk
  rw [km1B, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_varBB]
  rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
  field_simp [hB.ne']
  push_cast
  linarith

private theorem eval_kB {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t kB = (k : ℝ) := by
  rw [kB, evalBuckets_mergeB, evalBuckets_constB, eval_km1B hk]; push_cast; ring

private theorem eval_polyPB {k : ℕ} (hk : 2 ≤ k) (η j t x : ℝ) (p : PolyBuckets)
    (hp : evalBuckets (airyScaleB k) airyLargestRoot η j t p = x) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t (polyPB p) = 72 * polyP k η x t := by
  have hB := airyScaleB_pos hk
  have hB2 := airyScaleB_pow_three_mul hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [polyPB]
  simp only [evalBuckets_mergeB, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_varBB,
    evalBuckets_varA1B, evalBuckets_varEtaB, evalBuckets_varTB, hp]
  have hk0 := eval_kB hk η j t
  have hkm2 : evalBuckets (airyScaleB k) airyLargestRoot η j t km2B = (k : ℝ) - 2 := by
    rw [km2B, evalBuckets_subB, hk0, evalBuckets_constB]; push_cast; ring
  have hkp2 : evalBuckets (airyScaleB k) airyLargestRoot η j t kp2B = (k : ℝ) + 2 := by
    rw [kp2B, evalBuckets_mergeB, hk0, evalBuckets_constB]; push_cast; ring
  have hk7 : evalBuckets (airyScaleB k) airyLargestRoot η j t k7m11B = 7 * (k : ℝ) - 11 := by
    rw [k7m11B, evalBuckets_subB, evalBuckets_mulB hB.ne', evalBuckets_constB, hk0,
      evalBuckets_constB]; push_cast; ring
  have hksq : evalBuckets (airyScaleB k) airyLargestRoot η j t ksqM4SqB =
      ((k : ℝ) ^ 2 - 4) ^ 2 := by
    rw [ksqM4SqB, evalBuckets_mulB hB.ne', evalBuckets_subB, evalBuckets_mulB hB.ne', hk0,
      evalBuckets_constB]; push_cast; ring
  rw [hkm2, hkp2, hk7, hksq, polyP_def]
  have hB3_eq : airyScaleB k ^ 3 = 2 / ((k : ℝ) - 1) := by
    field_simp [hk1]; exact hB2
  have hB_m2 : airyScaleB k ^ (2 : ℤ) = airyScaleB k ^ 2 := by norm_num
  have hB_m3 : airyScaleB k ^ (3 : ℤ) = 2 / ((k : ℝ) - 1) := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; exact hB3_eq
  have hB_m4 : airyScaleB k ^ (4 : ℤ) = airyScaleB k ^ 4 := by norm_num
  have hB_m5 : airyScaleB k ^ (5 : ℤ) = airyScaleB k ^ 5 := by norm_num
  rw [hB_m2, hB_m3, hB_m4, hB_m5]
  push_cast
  field_simp [hk1]
  ring

private theorem eval_z0B {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t z0B =
      airyLargestRoot + airyScaleB k * (j + 1) * t := by
  have hB := airyScaleB_pos hk
  rw [z0B, evalBuckets_mergeB, evalBuckets_varA1B, evalBuckets_mulB hB.ne', evalBuckets_varBB,
    evalBuckets_mulB hB.ne', evalBuckets_mergeB, evalBuckets_varJB, evalBuckets_constB,
    evalBuckets_varTB]
  push_cast; simp only [zpow_one, pow_one]; ring

private theorem eval_d0mB {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t d0mB = -airyScaleB k * t := by
  have hB := airyScaleB_pos hk
  rw [d0mB, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne',
    evalBuckets_varBB, evalBuckets_varTB]
  push_cast; simp only [zpow_one, pow_one]; ring

private theorem eval_d0pB {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t d0pB = ((k : ℝ) - 1) * airyScaleB k * t := by
  have hB := airyScaleB_pos hk
  rw [d0pB, evalBuckets_mulB hB.ne', eval_km1B hk, evalBuckets_mulB hB.ne',
    evalBuckets_varBB, evalBuckets_varTB]
  simp only [zpow_one, pow_one]; ring

private theorem eval_dlinmB {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t dlinmB =
      120 * (-airyScaleB k * t + airyScaleB k * j * t ^ 4 / 3) := by
  have hB := airyScaleB_pos hk
  rw [dlinmB, evalBuckets_mergeB, evalBuckets_mulB hB.ne', evalBuckets_constB, eval_d0mB hk,
    evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne', evalBuckets_varBB,
    evalBuckets_mulB hB.ne', evalBuckets_varJB, evalBuckets_varTB]
  push_cast; simp only [zpow_one]; ring

private theorem eval_dlinpB {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    evalBuckets (airyScaleB k) airyLargestRoot η j t dlinpB =
      120 * (((k : ℝ) - 1) * airyScaleB k * t + airyScaleB k * (j + (k : ℝ)) * t ^ 4 / 3) := by
  have hB := airyScaleB_pos hk
  rw [dlinpB, evalBuckets_mergeB, evalBuckets_mulB hB.ne', evalBuckets_constB, eval_d0pB hk,
    evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne', evalBuckets_varBB,
    evalBuckets_mulB hB.ne', evalBuckets_mergeB, evalBuckets_varJB, eval_kB hk, evalBuckets_varTB]
  push_cast; simp only [zpow_one]; ring

private theorem eval_cos5B {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) (d₀p : PolyBuckets) :
    let d₀ := evalBuckets (airyScaleB k) airyLargestRoot η j t d₀p
    let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
    evalBuckets (airyScaleB k) airyLargestRoot η j t (cos5B d₀p) =
      120 * airyTaylorCos5 z₀ d₀ := by
  have hB := airyScaleB_pos hk
  rw [cos5B]
  simp only [evalBuckets_mergeB, evalBuckets_mulB hB.ne', evalBuckets_constB, eval_z0B hk,
    airyTaylorCos5_def]
  push_cast; ring

private theorem eval_sin5B {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) (d₀p dlinp : PolyBuckets) :
    let d₀ := evalBuckets (airyScaleB k) airyLargestRoot η j t d₀p
    let dlin120 := evalBuckets (airyScaleB k) airyLargestRoot η j t dlinp
    let z₀ := airyLargestRoot + airyScaleB k * (j + 1) * t
    evalBuckets (airyScaleB k) airyLargestRoot η j t (sin5B d₀p dlinp) =
      120 * airyTaylorSin5 z₀ d₀ + (dlin120 - 120 * d₀) := by
  have hB := airyScaleB_pos hk
  rw [sin5B]
  simp only [evalBuckets_mergeB, evalBuckets_mulB hB.ne', evalBuckets_constB, eval_z0B hk,
    airyTaylorSin5_def]
  push_cast; ring

/-- Evaluates `pureDiffAiPoly` and `pureDiffAipPoly` to the exact cleared Taylor-5 residual. -/
theorem eval_pureDiff {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    let B := airyScaleB k
    let a₁ := airyLargestRoot
    let z₀ := a₁ + B * (j + 1) * t
    let denom := ((k : ℝ) - 1) + j * t ^ 3
    let uNum := ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - j) * t ^ 3)
    let s₀ := (k : ℝ) * (1 + a₁ / B * t ^ 2 + (7 * (k : ℝ) - 6) / 6 * t ^ 3)
    let d₀m := -B * t
    let d₀p := ((k : ℝ) - 1) * B * t
    let dlinm := d₀m + B * j * t ^ 4 / 3
    let dlinp := d₀p + B * (j + (k : ℝ)) * t ^ 4 / 3
    evalPoly5 B a₁ η j t pureDiffAiPoly =
      denom * polyP k η j t * s₀ -
        (uNum * polyP k η (j - 1) t * airyTaylorCos5 z₀ d₀m +
          denom * polyP k η (j + (k : ℝ) - 1) t * airyTaylorCos5 z₀ d₀p) ∧
    evalPoly5 B a₁ η j t pureDiffAipPoly =
      -(uNum * polyP k η (j - 1) t * (airyTaylorSin5 z₀ d₀m + (dlinm - d₀m)) +
          denom * polyP k η (j + (k : ℝ) - 1) t *
            (airyTaylorSin5 z₀ d₀p + (dlinp - d₀p))) := by
  intro B a₁ z₀ denom uNum s₀ d₀m d₀p dlinm dlinp
  dsimp only [B, a₁, z₀, denom, uNum, s₀, d₀m, d₀p, dlinm, dlinp]
  have hB := airyScaleB_pos hk
  have hdenom : evalBuckets (airyScaleB k) airyLargestRoot η j t denomB =
      ((k : ℝ) - 1) + j * t ^ 3 := by
    rw [denomB, evalBuckets_mergeB, eval_km1B hk, evalBuckets_mulB hB.ne', evalBuckets_varJB,
      evalBuckets_varTB]
  have huNum : evalBuckets (airyScaleB k) airyLargestRoot η j t uNumB =
      ((k : ℝ) - 1) ^ 2 * (1 + ((k : ℝ) - j) * t ^ 3) := by
    rw [uNumB, evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', eval_km1B hk,
      evalBuckets_mergeB, evalBuckets_constB, evalBuckets_mulB hB.ne', evalBuckets_subB,
      eval_kB hk, evalBuckets_varJB, evalBuckets_varTB]
    push_cast; ring
  have hs0 : evalBuckets (airyScaleB k) airyLargestRoot η j t s0B =
      120 * ((k : ℝ) *
        (1 + airyLargestRoot / airyScaleB k * t ^ 2 + (7 * (k : ℝ) - 6) / 6 * t ^ 3)) := by
    rw [s0B, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne', eval_kB hk,
      evalBuckets_mergeB, evalBuckets_constB, evalBuckets_mergeB, evalBuckets_mulB hB.ne',
      evalBuckets_constB, evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', evalBuckets_varA1B,
      evalBuckets_varBB, evalBuckets_varTB, evalBuckets_mulB hB.ne', evalBuckets_subB,
      evalBuckets_mulB hB.ne', evalBuckets_constB, eval_kB hk, evalBuckets_constB,
      evalBuckets_varTB, zpow_neg_one]
    push_cast; ring
  have hPm : evalBuckets (airyScaleB k) airyLargestRoot η j t (polyPB jm1B) =
      72 * polyP k η (j - 1) t :=
    eval_polyPB hk η j t (j - 1) jm1B
      (by rw [jm1B, evalBuckets_subB, evalBuckets_varJB, evalBuckets_constB]; push_cast; ring)
  have hPp : evalBuckets (airyScaleB k) airyLargestRoot η j t (polyPB jpkm1B) =
      72 * polyP k η (j + (k : ℝ) - 1) t :=
    eval_polyPB hk η j t (j + (k : ℝ) - 1) jpkm1B
      (by rw [jpkm1B, evalBuckets_mergeB, evalBuckets_varJB, eval_km1B hk]; ring)
  have hP0 : evalBuckets (airyScaleB k) airyLargestRoot η j t (polyPB varJB) =
      72 * polyP k η j t :=
    eval_polyPB hk η j t j varJB (evalBuckets_varJB _ _ _ _ _)
  rw [pureDiffAiPoly, pureDiffAipPoly,
    evalPoly5_bucketsToPoly5, evalPoly5_bucketsToPoly5]
  refine ⟨?_, ?_⟩
  · rw [pureDiffAiB, evalBuckets_subB, evalBuckets_mergeB, evalBuckets_mulB hB.ne',
      evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne',
      evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', hdenom, hP0, hs0, huNum, hPm, hPp,
      eval_cos5B hk, eval_cos5B hk, eval_d0mB hk, eval_d0pB hk]
    push_cast; ring
  · rw [pureDiffAipB, evalBuckets_negB, evalBuckets_mergeB, evalBuckets_mulB hB.ne',
      evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne',
      huNum, hdenom, hPm, hPp, eval_sin5B hk, eval_sin5B hk,
      eval_d0mB hk, eval_d0pB hk, eval_dlinmB hk, eval_dlinpB hk]
    push_cast; ring

/-- Exact evaluation of `pureDiffAipPoly` separating the `c₃,₇` and `c₅,₁₀` terms. -/
theorem eval_pureDiffAip_split {k : ℕ} (hk : 2 ≤ k) (η j t : ℝ) :
    let B := airyScaleB k
    let c37 := 4 * B * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
      (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)
    let c510 := -(B * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η
    evalPoly5 B airyLargestRoot η j t pureDiffAipPoly =
      c37 * j ^ 3 * t ^ 7 + c510 * j ^ 5 * t ^ 10 +
        evalPoly5 B airyLargestRoot η j t pureDiffAipRemPoly := by
  intro B c37 c510
  dsimp only [B, c37, c510]
  have hB := airyScaleB_pos hk
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hc37 : evalBuckets (airyScaleB k) airyLargestRoot η j t c37B =
      8640 * (4 * airyScaleB k * (k : ℝ) * ((k : ℝ) - 1) ^ 2 *
        (((k : ℝ) + 2) ^ 2 / (72 * ((k : ℝ) - 1) ^ 2) - η)) := by
    rw [c37B, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne',
      evalBuckets_varBB, evalBuckets_mulB hB.ne', eval_kB hk, evalBuckets_subB,
      evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', evalBuckets_constB,
      evalBuckets_mulB hB.ne', evalBuckets_mulB hB.ne', eval_km1B hk, evalBuckets_varEtaB]
    have hkp2 : evalBuckets (airyScaleB k) airyLargestRoot η j t kp2B = (k : ℝ) + 2 := by
      rw [kp2B, evalBuckets_mergeB, eval_kB hk, evalBuckets_constB]; push_cast; ring
    rw [hkp2]
    push_cast; simp only [zpow_one]; field_simp [hk1]; ring
  have hc510 : evalBuckets (airyScaleB k) airyLargestRoot η j t c510B =
      8640 * (-(airyScaleB k * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 2) / 3) * η) := by
    rw [c510B, evalBuckets_mulB hB.ne', evalBuckets_constB, evalBuckets_mulB hB.ne',
      evalBuckets_varBB, evalBuckets_mulB hB.ne', eval_kB hk, evalBuckets_mulB hB.ne',
      eval_km1B hk, evalBuckets_mulB hB.ne', evalBuckets_varEtaB]
    have hkp2 : evalBuckets (airyScaleB k) airyLargestRoot η j t kp2B = (k : ℝ) + 2 := by
      rw [kp2B, evalBuckets_mergeB, eval_kB hk, evalBuckets_constB]; push_cast; ring
    rw [hkp2]
    push_cast; simp only [zpow_one]; ring
  rw [pureDiffAipPoly, pureDiffAipRemPoly,
    evalPoly5_bucketsToPoly5, evalPoly5_bucketsToPoly5, pureDiffAipRemB]
  simp only [evalBuckets_subB, evalBuckets_mergeB, evalBuckets_mulB hB.ne',
    evalBuckets_varJB, evalBuckets_varTB, hc37, hc510]
  push_cast; ring

/-- Evaluates `tildePrefRemPoly` to `(((k - 1) + j * t³) * polyP k 0 j t - (k - 1))`. -/
theorem eval_tildePrefRemPoly {k : ℕ} (hk : 2 ≤ k) (j t : ℝ) :
    evalPoly5 (airyScaleB k) airyLargestRoot 0 j t tildePrefRemPoly =
      (((k : ℝ) - 1) + j * t ^ 3) * polyP k 0 j t - ((k : ℝ) - 1) := by
  have hB := airyScaleB_pos hk
  rw [tildePrefRemPoly, evalPoly5_bucketsToPoly5, tildePrefRemB,
    evalBuckets_filter_eta_zero, evalBuckets_subB, evalBuckets_mulB hB.ne', denomB,
    evalBuckets_mergeB, eval_km1B hk, evalBuckets_mulB hB.ne', evalBuckets_varJB,
    evalBuckets_varTB, eval_polyPB hk 0 j t j varJB (evalBuckets_varJB _ _ _ _ _),
    evalBuckets_mulB hB.ne', evalBuckets_constB, eval_km1B hk]
  push_cast; ring

end Papers.arxiv_2404_08415
