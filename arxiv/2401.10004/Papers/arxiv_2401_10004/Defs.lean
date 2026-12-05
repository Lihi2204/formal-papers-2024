module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.CategoryTheory.Groupoid.Cardinality
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Definitions for Continuous Analogues of the Pochhammer Symbol

This module introduces the mathematical definitions studied in Rafael Díaz,
*Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`):

1. **Pochhammer symbols and simplex integrals (Sections 1–2)**:
   * `pochhammerSymbol` (`r(x, y, n) = ∏_{l=0}^{n-1} (x + l y)`), `yGamma` (`Γ_y`), and
     `pochhammerCont` (`r(x, y, z) = Γ_y(x + y z) / Γ_y(x)`).
   * `stirlingFirstUnsigned`, `stirlingFirstSigned`, `stirlingSecond`, `stirlingSubsetSum`, and
     `strictSimplexSum`.
   * `orderedSimplex` (`Δ^k_x`) and `simplexMoment` (`a_{x, k}`).
2. **First continuous analogue and finite groupoids (Section 3)**:
   * `rTildeCoeff` (`\widetilde{r}_{n, k}`), `rTilde` (`\widetilde{r}(x, y, n)`),
     `sTildeFirst` (`\widetilde{s}_{n, k}`), and `sTildeSecond` (`\widetilde{S}_{n, k}`).
   * `truncExp` (`e_n(x)`), `twoCoshTrunc` (`2 \cosh_{2n}(x)`), `powerSum` (`S_k(n)`), and
     `powerIntegral` (`S(x, y)`).
   * `SignedPermGroup` (`\mathbb{Z}_2^{n-k} \rtimes S_{n-k}`), `OrderedSetPartition`, `G_nk`,
     `X_nk`, `Ge_nk`, and `Go_nk`.
   * `rTildeCont` (`\widetilde{r}(x, y, z)` on `ℝ_{>0} × ℝ_{≥0} × ℝ_{>0}`).
3. **Second continuous analogue and reciprocal Gamma coefficients (Section 4)**:
   * `incompleteNu` (`E(x, z)`), `nu` (`ν(x)`), `upperNu` (`ν(x, z)`), `muThreeVar`
     (`μ(x, β, α)`), and `rho` (`ρ(x, y, z)`).
   * `zetaHat` (`\widehat{ζ}(k)`), `recipGammaCoeff` (`c_n`), `recipGammaCoeffX` (`c_n(x)`), and
     `gammaMinVal` (`m = \inf_{t ≥ 0} Γ(t + 1)`).

## Main declarations

* `Papers.«arxiv-2401.10004».pochhammerSymbol`, `Papers.«arxiv-2401.10004».yGamma`,
  `Papers.«arxiv-2401.10004».pochhammerCont`.
* `Papers.«arxiv-2401.10004».orderedSimplex`, `Papers.«arxiv-2401.10004».simplexMoment`.
* `Papers.«arxiv-2401.10004».rTildeCoeff`, `Papers.«arxiv-2401.10004».rTilde`,
  `Papers.«arxiv-2401.10004».sTildeFirst`, `Papers.«arxiv-2401.10004».sTildeSecond`.
* `Papers.«arxiv-2401.10004».SignedPermGroup`, `Papers.«arxiv-2401.10004».OrderedSetPartition`,
  `Papers.«arxiv-2401.10004».G_nk`, `Papers.«arxiv-2401.10004».X_nk`,
  `Papers.«arxiv-2401.10004».Ge_nk`, `Papers.«arxiv-2401.10004».Go_nk`.
* `Papers.«arxiv-2401.10004».rTildeCont`, `Papers.«arxiv-2401.10004».incompleteNu`,
  `Papers.«arxiv-2401.10004».nu`, `Papers.«arxiv-2401.10004».upperNu`,
  `Papers.«arxiv-2401.10004».muThreeVar`, `Papers.«arxiv-2401.10004».rho`.
* `Papers.«arxiv-2401.10004».zetaHat`, `Papers.«arxiv-2401.10004».recipGammaCoeff`,
  `Papers.«arxiv-2401.10004».recipGammaCoeffX`, `Papers.«arxiv-2401.10004».gammaMinVal`.

## Source correspondence

* Definitions from `main.tex` (`arXiv:2401.10004v2`), Sections 1–4; formalization notes for
  Theorem 12, Example 13(a), Proposition 18(j), and Theorem 19(e)–(f) are collected in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open MeasureTheory Set Finset

/-! ### Section 1 & 2: Pochhammer Symbols, Stirling Sums, and Simplices -/

/-- The three-parameter Pochhammer symbol `r(x, y, n) = ∏ l ∈ Finset.range n, (x + l * y)`
over a commutative semiring `R`. -/
def pochhammerSymbol {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) : R :=
  ∏ l ∈ Finset.range n, (x + (l : R) * y)

/-- Unfolding lemma for `pochhammerSymbol`. -/
theorem pochhammerSymbol_def {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    pochhammerSymbol x y n = ∏ l ∈ Finset.range n, (x + (l : R) * y) :=
  rfl

/-- At `n = 0`, `pochhammerSymbol x y 0 = 1`. -/
@[simp, grind =]
theorem pochhammerSymbol_zero {R : Type*} [CommSemiring R] (x y : R) :
    pochhammerSymbol x y 0 = 1 := by
  simp [pochhammerSymbol_def]

/-- Right step recurrence `r(x, y, n + 1) = r(x, y, n) * (x + n * y)`. -/
@[simp, grind =]
theorem pochhammerSymbol_succ_right {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    pochhammerSymbol x y (n + 1) = pochhammerSymbol x y n * (x + (n : R) * y) := by
  simp [pochhammerSymbol_def, Finset.prod_range_succ]

/-- At `n = 1`, `pochhammerSymbol x y 1 = x`. -/
theorem pochhammerSymbol_one {R : Type*} [CommSemiring R] (x y : R) :
    pochhammerSymbol x y 1 = x := by
  simp

/-- The `y`-Gamma function `Γ_y(x) = ∫ t in Set.Ioi 0, t ^ (x - 1) * exp (-(t ^ y / y))`. -/
noncomputable def yGamma (y x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-(t ^ y / y))

/-- Unfolding lemma for `yGamma`. -/
theorem yGamma_def (y x : ℝ) :
    yGamma y x = ∫ t in Set.Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-(t ^ y / y)) :=
  rfl

/-- Continuous extension `r(x, y, z) = Γ_y(x + y * z) / Γ_y(x)` of the Pochhammer symbol
for `0 < x`, `0 < y`, and `0 ≤ z`. -/
noncomputable def pochhammerCont (x y z : ℝ) : ℝ :=
  yGamma y (x + y * z) / yGamma y x

/-- Unfolding lemma for `pochhammerCont`. -/
theorem pochhammerCont_def (x y z : ℝ) :
    pochhammerCont x y z = yGamma y (x + y * z) / yGamma y x :=
  rfl

/-- Unsigned Stirling numbers of the first kind `r_{n, k} = Nat.stirlingFirst n k`. -/
def stirlingFirstUnsigned (n k : ℕ) : ℕ :=
  Nat.stirlingFirst n k

/-- Unfolding lemma for `stirlingFirstUnsigned`. -/
theorem stirlingFirstUnsigned_def (n k : ℕ) :
    stirlingFirstUnsigned n k = Nat.stirlingFirst n k :=
  rfl

/-- Signed Stirling numbers of the first kind `s_{n, k} = (-1)^{n - k} r_{n, k}`. -/
def stirlingFirstSigned (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

/-- Unfolding lemma for `stirlingFirstSigned`. -/
theorem stirlingFirstSigned_def (n k : ℕ) :
    stirlingFirstSigned n k = (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ) :=
  rfl

/-- Stirling numbers of the second kind `S_{n, k} = Nat.stirlingSecond n k`. -/
def stirlingSecond (n k : ℕ) : ℕ :=
  Nat.stirlingSecond n k

/-- Unfolding lemma for `stirlingSecond`. -/
theorem stirlingSecond_def (n k : ℕ) :
    stirlingSecond n k = Nat.stirlingSecond n k :=
  rfl

/-- Subset-product representation `∑_{A ∈ P_k[0, n-1]} ∏_{i ∈ [0, n-1] \ A} i` of `r_{n, k}`. -/
def stirlingSubsetSum (n k : ℕ) : ℕ :=
  ∑ A ∈ (Finset.range n).powersetCard k, ∏ i ∈ Finset.range n \ A, i

/-- Unfolding lemma for `stirlingSubsetSum`. -/
theorem stirlingSubsetSum_def (n k : ℕ) :
    stirlingSubsetSum n k =
      ∑ A ∈ (Finset.range n).powersetCard k, ∏ i ∈ Finset.range n \ A, i :=
  rfl

/-- Strict integer simplex sum `∑_{(s_1, ..., s_{n-k}) ∈ ℤ^{n-k} ∩ Δ^{n-k,*}_{n-1}} s_1 ⋯ s_{n-k}`,
represented via `(n - k)`-element subsets of `{0, ..., n - 1}`. -/
def strictSimplexSum (n k : ℕ) : ℕ :=
  ∑ S ∈ (Finset.range n).powersetCard (n - k), ∏ i ∈ S, i

/-- Unfolding lemma for `strictSimplexSum`. -/
theorem strictSimplexSum_def (n k : ℕ) :
    strictSimplexSum n k = ∑ S ∈ (Finset.range n).powersetCard (n - k), ∏ i ∈ S, i :=
  rfl

/-- The `k`-dimensional ordered simplex
`Δ^k_x = {(s_1, ..., s_k) ∈ ℝ^k | 0 ≤ s_1 ≤ ⋯ ≤ s_k ≤ x}`. -/
def orderedSimplex (k : ℕ) (x : ℝ) : Set (Fin k → ℝ) :=
  {s | (∀ i, 0 ≤ s i ∧ s i ≤ x) ∧ Monotone s}

/-- Unfolding lemma for `orderedSimplex`. -/
theorem orderedSimplex_def (k : ℕ) (x : ℝ) :
    orderedSimplex k x = {s | (∀ i, 0 ≤ s i ∧ s i ≤ x) ∧ Monotone s} :=
  rfl

/-- Weighted simplex integral `a_{x, k} = ∫ s in orderedSimplex k x, ∏ i, s i`
(with `a_{x, 0} = 1`). -/
noncomputable def simplexMoment (x : ℝ) (k : ℕ) : ℝ :=
  ∫ s in orderedSimplex k x, ∏ i : Fin k, s i

/-- Unfolding lemma for `simplexMoment`. -/
theorem simplexMoment_def (x : ℝ) (k : ℕ) :
    simplexMoment x k = ∫ s in orderedSimplex k x, ∏ i : Fin k, s i :=
  rfl

/-! ### Section 3: First Continuous Analogue and Finite Groupoids -/

/-- Continuous Stirling-type coefficients `\widetilde{r}_{n, k}`:
`1` at `(0, 0)`, `(n - 1)^{2(n - k)} / (2^{n - k} (n - k)!)` for `0 < k ≤ n`, and `0` otherwise.
-/
def rTildeCoeff (n k : ℕ) : ℚ :=
  if n = 0 ∧ k = 0 then 1
  else if 0 < k ∧ k ≤ n then
    ((n - 1 : ℚ) ^ (2 * (n - k))) / (2 ^ (n - k) * ((n - k).factorial : ℚ))
  else 0

/-- Unfolding lemma for `rTildeCoeff`. -/
theorem rTildeCoeff_def (n k : ℕ) :
    rTildeCoeff n k =
      if n = 0 ∧ k = 0 then 1
      else if 0 < k ∧ k ≤ n then
        ((n - 1 : ℚ) ^ (2 * (n - k))) / (2 ^ (n - k) * ((n - k).factorial : ℚ))
      else 0 :=
  rfl

/-- Evaluation of `rTildeCoeff` at `(0, 0)`. -/
theorem rTildeCoeff_zero_zero : rTildeCoeff 0 0 = 1 := by
  simp [rTildeCoeff_def]

/-- Vanishing of `rTildeCoeff n 0` for `0 < n`. -/
@[simp, grind =]
theorem rTildeCoeff_succ_zero (n : ℕ) : rTildeCoeff (n + 1) 0 = 0 := by
  simp [rTildeCoeff_def]

/-- Vanishing of `rTildeCoeff n k` when `n < k`. -/
theorem rTildeCoeff_eq_zero_of_lt {n k : ℕ} (h : n < k) : rTildeCoeff n k = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [rTildeCoeff_def, Nat.not_le_of_gt h, hk0]

/-- Diagonal value `rTildeCoeff n n = 1`. -/
@[simp, grind =]
theorem rTildeCoeff_self (n : ℕ) : rTildeCoeff n n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact rTildeCoeff_zero_zero
  · simp [rTildeCoeff_def, hn.ne', hn]

/-- The first continuous analogue `\widetilde{r}(x, y, n)` over any commutative `ℚ`-algebra `R`.
-/
def rTilde {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (rTildeCoeff n k) * x ^ k * y ^ (n - k)

/-- Unfolding lemma for `rTilde`. -/
theorem rTilde_def {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) (n : ℕ) :
    rTilde x y n =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (rTildeCoeff n k) * x ^ k * y ^ (n - k) :=
  rfl

/-- Signed continuous Stirling coefficients of the first kind
`\widetilde{s}_{n, k} = (-1)^{n - k} \widetilde{r}_{n, k}`. -/
def sTildeFirst (n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n - k) * rTildeCoeff n k

/-- Unfolding lemma for `sTildeFirst`. -/
theorem sTildeFirst_def (n k : ℕ) :
    sTildeFirst n k = (-1 : ℚ) ^ (n - k) * rTildeCoeff n k :=
  rfl

/-- Diagonal value `sTildeFirst n n = 1`. -/
@[simp, grind =]
theorem sTildeFirst_self (n : ℕ) : sTildeFirst n n = 1 := by
  simp [sTildeFirst_def]

/-- Vanishing of `sTildeFirst n k` when `n < k`. -/
theorem sTildeFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) : sTildeFirst n k = 0 := by
  simp [sTildeFirst_def, rTildeCoeff_eq_zero_of_lt h]

/-- Continuous Stirling coefficients of the second kind `\widetilde{S}_{n, k}`, defined by
lower-triangular inversion of `(\widetilde{s}_{n, k})`. -/
def sTildeSecond : ℕ → ℕ → ℚ
  | n, k =>
    if k < n then
      -(∑ l ∈ (Finset.Ico k n).attach, sTildeFirst n l.1 * sTildeSecond l.1 k)
    else if n = k then 1 else 0
termination_by n k => n - k
decreasing_by
  have hl : l.1 < n := (Finset.mem_Ico.mp l.2).2
  omega

/-- Diagonal value `sTildeSecond n n = 1`. -/
@[simp, grind =]
theorem sTildeSecond_self (n : ℕ) : sTildeSecond n n = 1 := by
  rw [sTildeSecond]
  simp

/-- Vanishing of `sTildeSecond n k` when `n < k`. -/
theorem sTildeSecond_eq_zero_of_lt {n k : ℕ} (h : n < k) : sTildeSecond n k = 0 := by
  rw [sTildeSecond]
  simp [Nat.not_lt_of_gt h, h.ne]

/-- Recurrence for `sTildeSecond n k` when `k < n`. -/
theorem sTildeSecond_of_lt {n k : ℕ} (h : k < n) :
    sTildeSecond n k = -(∑ l ∈ Finset.Ico k n, sTildeFirst n l * sTildeSecond l k) := by
  rw [sTildeSecond]
  simp only [h, ↓reduceIte, neg_inj]
  exact Finset.sum_attach (Finset.Ico k n) (fun l ↦ sTildeFirst n l * sTildeSecond l k)

/-- Truncated exponential polynomial `e_n(x) = ∑_{k=0}^n x^k / k!`. -/
noncomputable def truncExp {R : Type*} [DivisionRing R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : R)

/-- Unfolding lemma for `truncExp`. -/
theorem truncExp_def {R : Type*} [DivisionRing R] (n : ℕ) (x : R) :
    truncExp n x = ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : R) :=
  rfl

/-- Truncated hyperbolic cosine polynomial `2 \cosh_{2n}(x) = ∑_{k=0}^n x^{2k} / (2k)!`. -/
noncomputable def twoCoshTrunc (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Unfolding lemma for `twoCoshTrunc`. -/
theorem twoCoshTrunc_def (n : ℕ) (x : ℝ) :
    twoCoshTrunc n x = ∑ k ∈ Finset.range (n + 1), x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
  rfl

/-- Finite power sum `S_k(n) = ∑_{l=1}^n l^k`. -/
def powerSum (k n : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 n, l ^ k

/-- Unfolding lemma for `powerSum`. -/
theorem powerSum_def (k n : ℕ) :
    powerSum k n = ∑ l ∈ Finset.Icc 1 n, l ^ k :=
  rfl

/-- Continuous power integral `S(x, y) = ∫ t in (0 : ℝ)..x, t ^ y`. -/
noncomputable def powerIntegral (x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ y

/-- Unfolding lemma for `powerIntegral`. -/
theorem powerIntegral_def (x y : ℝ) :
    powerIntegral x y = ∫ t in (0 : ℝ)..x, t ^ y :=
  rfl

/-! #### Finite Groupoids `G_{n,k}`, `G^e_{n,k}`, and `G^o_{n,k}` -/

/-- Permutation action of `Equiv.Perm (Fin m)` on `Multiplicative (Fin m → ZMod 2)` via
`(σ • a)_i = a_{σ⁻¹(i)}`. -/
def signedPermActHom (m : ℕ) :
    Equiv.Perm (Fin m) →* MulAut (Multiplicative (Fin m → ZMod 2)) where
  toFun σ :=
    { toFun := fun a ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd a (σ⁻¹ i)
      invFun := fun a ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd a (σ i)
      left_inv := fun a ↦ by ext i; simp
      right_inv := fun a ↦ by ext i; simp
      map_mul' := fun a b ↦ by ext i; simp }
  map_one' := by ext a i; simp
  map_mul' σ τ := by
    ext a i
    simp [mul_inv_rev]

/-- The hyperoctahedral group `\mathbb{Z}_2^m \rtimes S_m`. -/
abbrev SignedPermGroup (m : ℕ) : Type :=
  Multiplicative (Fin m → ZMod 2) ⋊[signedPermActHom m] Equiv.Perm (Fin m)

/-- Canonical action of `SignedPermGroup m` on `ZMod 2 × Fin m` (representing `-[m] ⊔ [m]`)
via `(a, σ) • (s, i) = (s + a_{σ(i)}, σ(i))`. -/
instance instMulActionSignedPermSignedIndex (m : ℕ) :
    MulAction (SignedPermGroup m) (ZMod 2 × Fin m) where
  smul g p := (p.1 + Multiplicative.toAdd g.left (g.right p.2), g.right p.2)
  one_smul p := by
    ext
    · change p.1 + 0 = p.1; simp
    · rfl
  mul_smul g h p := by
    ext
    · have hinv : g.right⁻¹ (g.right (h.right p.2)) = h.right p.2 := by
        change (g.right⁻¹ * g.right) (h.right p.2) = h.right p.2
        simp
      change p.1 + (Multiplicative.toAdd g.left (g.right (h.right p.2)) +
          Multiplicative.toAdd h.left (g.right⁻¹ (g.right (h.right p.2)))) =
        p.1 + Multiplicative.toAdd h.left (h.right p.2) +
          Multiplicative.toAdd g.left (g.right (h.right p.2))
      rw [hinv]
      ring
    · rfl

/-- Function-space action of `SignedPermGroup (n - k)` on `ZMod 2 × Fin (n - k) → Fin (n - 1)`
by precomposition with the inverse group element `(g • f)(q) = f(g⁻¹ • q)`. -/
instance instMulActionSignedPermMap (n k : ℕ) :
    MulAction (SignedPermGroup (n - k)) (ZMod 2 × Fin (n - k) → Fin (n - 1)) where
  smul g f q := f (g⁻¹ • q)
  one_smul f := by
    funext q
    change f ((1 : SignedPermGroup (n - k))⁻¹ • q) = f q
    rw [inv_one, one_smul]
  mul_smul g h f := by
    funext q
    change f ((g * h)⁻¹ • q) = f (h⁻¹ • (g⁻¹ • q))
    rw [mul_inv_rev, mul_smul]

/-- The action groupoid `G_{n, k}` on maps `-[n - k] \sqcup [n - k] → [n - 1]`. -/
abbrev G_nk (n k : ℕ) : Type :=
  CategoryTheory.ActionCategory (SignedPermGroup (n - k)) (ZMod 2 × Fin (n - k) → Fin (n - 1))

/-- An ordered set partition `(A_1, ..., A_l)` of `Fin m` into `l ≥ 1` nonempty pairwise disjoint
blocks covering `Fin m`. -/
@[ext]
structure OrderedSetPartition (m : ℕ) where
  /-- Number of blocks `l`. -/
  length : ℕ
  /-- Positivity `1 ≤ l`. -/
  length_pos : 1 ≤ length
  /-- Ordered family of blocks `A_1, ..., A_l`. -/
  blocks : Fin length → Finset (Fin m)
  /-- Nonemptiness of each block `A_i`. -/
  nonempty_blocks : ∀ i, (blocks i).Nonempty
  /-- Pairwise disjointness of distinct blocks. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j)
  /-- Union of all blocks equals `Finset.univ`. -/
  biUnion_eq : Finset.univ.biUnion blocks = Finset.univ

/-- In any ordered set partition of `Fin m`, the number of blocks `length` is at most `m`. -/
theorem OrderedSetPartition.length_le {m : ℕ} (P : OrderedSetPartition m) : P.length ≤ m := by
  have hsum : ∑ i : Fin P.length, (P.blocks i).card = m := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ P.pairwiseDisjoint hij), P.biUnion_eq,
      Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ _i : Fin P.length, 1 ≤ ∑ i : Fin P.length, (P.blocks i).card :=
    Finset.sum_le_sum fun i _ ↦ (P.nonempty_blocks i).card_pos
  simpa [hsum] using h1

noncomputable instance instFintypeOrderedSetPartition (m : ℕ) : Fintype (OrderedSetPartition m) :=
  Fintype.ofInjective
    (fun P : OrderedSetPartition m ↦
      (⟨⟨P.length, Nat.lt_succ_of_le P.length_le⟩, P.blocks⟩ :
        Σ l : Fin (m + 1), Fin l → Finset (Fin m)))
    fun P Q h ↦ by
      have hlen : P.length = Q.length := congr_arg (fun z ↦ z.1.val) h
      refine OrderedSetPartition.ext hlen ?_
      exact (Sigma.mk.inj_iff.mp h).2

/-- Action of `SignedPermGroup m` on `OrderedSetPartition m` permuting blocks by `σ`. -/
instance instMulActionSignedPermPartition (m : ℕ) :
    MulAction (SignedPermGroup m) (OrderedSetPartition m) where
  smul g P :=
    { length := P.length
      length_pos := P.length_pos
      blocks := fun i ↦ (P.blocks i).map g.right.toEmbedding
      nonempty_blocks := fun i ↦ (P.nonempty_blocks i).map
      pairwiseDisjoint := fun i j hij ↦
        (Finset.disjoint_map g.right.toEmbedding).mpr (P.pairwiseDisjoint hij)
      biUnion_eq := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, iff_true]
        have hx : g.right⁻¹ x ∈ Finset.univ.biUnion P.blocks := by
          rw [P.biUnion_eq]; exact Finset.mem_univ _
        rw [Finset.mem_biUnion] at hx
        rcases hx with ⟨i, _, hi⟩
        exact ⟨i, g.right⁻¹ x, hi, Equiv.apply_symm_apply _ _⟩ }
  one_smul P := by
    refine OrderedSetPartition.ext rfl (heq_of_eq (funext fun i ↦ Finset.ext fun x ↦ ?_))
    change x ∈ (P.blocks i).map (1 : Equiv.Perm (Fin m)).toEmbedding ↔ x ∈ P.blocks i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]
  mul_smul g h P := by
    refine OrderedSetPartition.ext rfl (heq_of_eq (funext fun i ↦ Finset.ext fun x ↦ ?_))
    change x ∈ (P.blocks i).map (g * h).right.toEmbedding ↔
      x ∈ ((P.blocks i).map h.right.toEmbedding).map g.right.toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h.right y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

/-- Extension `\widehat{σ} ∈ S_{n-1}` of `σ ∈ S_{n-k}` fixing `{n - k, ..., n - 2}` for `1 ≤ k`. -/
def extendPerm {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin (n - k))) :
    Equiv.Perm (Fin (n - 1)) where
  toFun x :=
    if hx : x.val < n - k then
      ⟨(σ ⟨x.val, hx⟩).val, lt_of_lt_of_le (σ ⟨x.val, hx⟩).isLt (by omega)⟩
    else x
  invFun x :=
    if hx : x.val < n - k then
      ⟨(σ⁻¹ ⟨x.val, hx⟩).val, lt_of_lt_of_le (σ⁻¹ ⟨x.val, hx⟩).isLt (by omega)⟩
    else x
  left_inv x := by
    by_cases hx : x.val < n - k
    · simp [hx]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.val < n - k
    · simp [hx]
    · simp [hx]

/-- Auxiliary predicate asserting that `f : ZMod 2 × Fin (n - k) → Fin (n - 1)` respects the
triangular filtration of an ordered set partition `P` of `Fin (n - k)`. -/
def IsPartitionAdapted {n k : ℕ} (P : OrderedSetPartition (n - k))
    (f : ZMod 2 × Fin (n - k) → Fin (n - 1)) : Prop :=
  ∀ (i : Fin P.length) (s : Fin (n - k)), s ∈ P.blocks i → ∀ (b : ZMod 2),
    (∃ (j : Fin P.length), j ≤ i ∧ ∃ (t : Fin (n - k)),
      t ∈ P.blocks j ∧ (f (b, s)).val = t.val) ∨
      n - k ≤ (f (b, s)).val

instance instDecidableIsPartitionAdapted {n k : ℕ} (P : OrderedSetPartition (n - k))
    (f : ZMod 2 × Fin (n - k) → Fin (n - 1)) :
    Decidable (IsPartitionAdapted P f) :=
  inferInstanceAs (Decidable (∀ (i : Fin P.length) (s : Fin (n - k)), s ∈ P.blocks i →
    ∀ (b : ZMod 2), (∃ (j : Fin P.length), j ≤ i ∧ ∃ (t : Fin (n - k)),
      t ∈ P.blocks j ∧ (f (b, s)).val = t.val) ∨ n - k ≤ (f (b, s)).val))

/-- Objects of the parity-filtered action groupoids `X^e_{n, k}` (`p = 0`) and `X^o_{n, k}`
(`p = 1`). -/
@[ext]
structure X_nk (n k : ℕ) (p : ZMod 2) where
  /-- Ordered partition `(A_1, ..., A_l)` of `[n - k]`. -/
  part : OrderedSetPartition (n - k)
  /-- Parity condition `l ≡ p (mod 2)`. -/
  parity_eq : (part.length : ZMod 2) = p
  /-- Map `f : -[n - k] ⊔ [n - k] → [n - 1]`. -/
  map : ZMod 2 × Fin (n - k) → Fin (n - 1)
  /-- Filtration condition `f(±s) ∈ ∐_{j ≤ i} A_j ⊔ [n - k + 1, n - 1]` for `s ∈ A_i`. -/
  adapted : IsPartitionAdapted part map

noncomputable instance instFintypeX_nk (n k : ℕ) (p : ZMod 2) : Fintype (X_nk n k p) :=
  Fintype.ofInjective
    (fun x : X_nk n k p ↦
      (⟨(x.part, x.map), ⟨x.parity_eq, x.adapted⟩⟩ :
        {q : OrderedSetPartition (n - k) × (ZMod 2 × Fin (n - k) → Fin (n - 1)) //
          (q.1.length : ZMod 2) = p ∧ IsPartitionAdapted q.1 q.2}))
    (fun x y h ↦ by
      cases x; cases y
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl)

private lemma zmodTwo_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc a + b + b = a + (2 : ZMod 2) * b := by ring
    _ = a := by rw [h2, zero_mul, add_zero]

/-- Action of `SignedPermGroup (n - k)` on `X_nk n k p` for `1 ≤ k ≤ n`. -/
def smulX_nk {n k : ℕ} (hk : 1 ≤ k) {p : ZMod 2}
    (g : SignedPermGroup (n - k)) (x : X_nk n k p) : X_nk n k p where
  part := g • x.part
  parity_eq := x.parity_eq
  map q := extendPerm hk g.right (x.map (g⁻¹ • q))
  adapted i s hs b := by
    change s ∈ (x.part.blocks i).map g.right.toEmbedding at hs
    rw [Finset.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩
    have hginv : g⁻¹ • (b, g.right s₀) =
        (b + Multiplicative.toAdd g.left (g.right s₀), s₀) := by
      have hg : g • (g⁻¹ • (b, g.right s₀)) = (b, g.right s₀) := smul_inv_smul g _
      have h2 : (g⁻¹ • (b, g.right s₀)).2 = s₀ := by
        have h2' : g.right (g⁻¹ • (b, g.right s₀)).2 = g.right s₀ := congr_arg Prod.snd hg
        exact g.right.injective h2'
      have h1 : (g⁻¹ • (b, g.right s₀)).1 +
          Multiplicative.toAdd g.left (g.right (g⁻¹ • (b, g.right s₀)).2) = b :=
        congr_arg Prod.fst hg
      rw [h2] at h1
      ext : 1
      · calc (g⁻¹ • (b, g.right s₀)).1
            = (g⁻¹ • (b, g.right s₀)).1 +
                Multiplicative.toAdd g.left (g.right s₀) +
                Multiplicative.toAdd g.left (g.right s₀) :=
              (zmodTwo_add_cancel_right _ _).symm
          _ = b + Multiplicative.toAdd g.left (g.right s₀) := by rw [h1]
      · exact h2
    change (∃ j ≤ i, ∃ t ∈ (g • x.part).blocks j,
        (extendPerm hk g.right (x.map (g⁻¹ • (b, g.right s₀)))).val = t.val) ∨
      n - k ≤ (extendPerm hk g.right (x.map (g⁻¹ • (b, g.right s₀)))).val
    rw [hginv]
    rcases x.adapted i s₀ hs₀ (b + Multiplicative.toAdd g.left (g.right s₀)) with
      ⟨j, hj, t, ht, hval⟩ | hge
    · left
      have hlt : (x.map (b + Multiplicative.toAdd g.left (g.right s₀), s₀)).val < n - k := by
        rw [hval]; exact t.isLt
      refine ⟨j, hj, g.right t, Finset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      simp only [extendPerm, Equiv.coe_fn_mk, dite_eq_left hlt]
      congr 2
      exact Fin.ext hval
    · right
      have hnlt : ¬ (x.map (b + Multiplicative.toAdd g.left (g.right s₀), s₀)).val < n - k :=
        Nat.not_lt_of_ge hge
      simp only [extendPerm, Equiv.coe_fn_mk, dite_eq_right hnlt]
      exact hge

instance instMulActionX_nk {n k : ℕ} [NeZero k] (p : ZMod 2) :
    MulAction (SignedPermGroup (n - k)) (X_nk n k p) where
  smul := smulX_nk (Nat.pos_of_ne_zero (NeZero.ne k))
  one_smul x := by
    refine X_nk.ext (one_smul _ x.part) (funext fun q ↦ ?_)
    change extendPerm (Nat.pos_of_ne_zero (NeZero.ne k)) (1 : Equiv.Perm (Fin (n - k)))
      (x.map ((1 : SignedPermGroup (n - k))⁻¹ • q)) = x.map q
    rw [inv_one, one_smul]
    by_cases hq : (x.map q).val < n - k
    · simp [extendPerm]
    · simp [extendPerm]
  mul_smul g h x := by
    refine X_nk.ext (mul_smul g h x.part) (funext fun q ↦ ?_)
    change extendPerm (Nat.pos_of_ne_zero (NeZero.ne k)) (g * h).right (x.map ((g * h)⁻¹ • q)) =
      extendPerm (Nat.pos_of_ne_zero (NeZero.ne k)) g.right
        (extendPerm (Nat.pos_of_ne_zero (NeZero.ne k)) h.right (x.map (h⁻¹ • (g⁻¹ • q))))
    rw [mul_inv_rev, mul_smul]
    set y := x.map (h⁻¹ • (g⁻¹ • q))
    by_cases hy : y.val < n - k
    · simp [extendPerm, hy, Equiv.Perm.coe_mul]
    · simp [extendPerm, hy]

/-- The even-length partition action groupoid `G^e_{n, k}`. -/
abbrev Ge_nk (n k : ℕ) [NeZero k] : Type :=
  CategoryTheory.ActionCategory (SignedPermGroup (n - k)) (X_nk n k 0)

/-- The odd-length partition action groupoid `G^o_{n, k}`. -/
abbrev Go_nk (n k : ℕ) [NeZero k] : Type :=
  CategoryTheory.ActionCategory (SignedPermGroup (n - k)) (X_nk n k 1)

/-! ### Continuous Extension of the First Analogue -/

/-- Continuous extension `\widetilde{r}(x, y, z) = x^z e^{y(z-1)^2/(2x)} Q(z, y(z-1)^2/(2x))`
for `0 < x`, `0 ≤ y`, and `0 < z`. -/
noncomputable def rTildeCont (x y z : ℝ) : ℝ :=
  x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) *
    Real.regularizedUpperGamma z (y * (z - 1) ^ 2 / (2 * x))

/-- Unfolding lemma for `rTildeCont`. -/
theorem rTildeCont_def (x y z : ℝ) :
    rTildeCont x y z =
      x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) *
        Real.regularizedUpperGamma z (y * (z - 1) ^ 2 / (2 * x)) :=
  rfl

/-! ### Section 4: Second Continuous Analogue and Reciprocal Gamma Coefficients -/

/-- The incomplete `\nu`-function `E(x, z) = ∫ t in (0 : ℝ)..z, x ^ t / Real.Gamma (t + 1)`. -/
noncomputable def incompleteNu (x z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, x ^ t / Real.Gamma (t + 1)

/-- Unfolding lemma for `incompleteNu`. -/
theorem incompleteNu_def (x z : ℝ) :
    incompleteNu x z = ∫ t in (0 : ℝ)..z, x ^ t / Real.Gamma (t + 1) :=
  rfl

/-- The `\nu`-function `ν(x) = ∫ t in Set.Ioi 0, x ^ t / Real.Gamma (t + 1)`. -/
noncomputable def nu (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), x ^ t / Real.Gamma (t + 1)

/-- Unfolding lemma for `nu`. -/
theorem nu_def (x : ℝ) :
    nu x = ∫ t in Set.Ioi (0 : ℝ), x ^ t / Real.Gamma (t + 1) :=
  rfl

/-- The upper incomplete `\nu`-function
`ν(x, z) = ∫ t in Set.Ioi z, x ^ t / Real.Gamma (t + 1)`. -/
noncomputable def upperNu (x z : ℝ) : ℝ :=
  ∫ t in Set.Ioi z, x ^ t / Real.Gamma (t + 1)

/-- Unfolding lemma for `upperNu`. -/
theorem upperNu_def (x z : ℝ) :
    upperNu x z = ∫ t in Set.Ioi z, x ^ t / Real.Gamma (t + 1) :=
  rfl

/-- The three-variable `\mu`-function
`μ(x, β, α) = ∫ t in Set.Ioi 0, x ^ (α + t) * t ^ β / (Γ(α + t + 1) Γ(β + 1))`. -/
noncomputable def muThreeVar (x beta alpha : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    x ^ (alpha + t) * t ^ beta / (Real.Gamma (alpha + t + 1) * Real.Gamma (beta + 1))

/-- Unfolding lemma for `muThreeVar`. -/
theorem muThreeVar_def (x beta alpha : ℝ) :
    muThreeVar x beta alpha =
      ∫ t in Set.Ioi (0 : ℝ),
        x ^ (alpha + t) * t ^ beta / (Real.Gamma (alpha + t + 1) * Real.Gamma (beta + 1)) :=
  rfl

/-- The second continuous analogue
`ρ(x, y, z) = ∫ s in (1 : ℝ)..z, ((z - 1)^{2(z-s)} / (2^{z-s} Γ(z-s+1))) x^s y^{z-s}`. -/
noncomputable def rho (x y z : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..z,
    ((z - 1) ^ (2 * (z - s)) / (2 ^ (z - s) * Real.Gamma (z - s + 1))) * x ^ s * y ^ (z - s)

/-- Unfolding lemma for `rho`. -/
theorem rho_def (x y z : ℝ) :
    rho x y z =
      ∫ s in (1 : ℝ)..z,
        ((z - 1) ^ (2 * (z - s)) / (2 ^ (z - s) * Real.Gamma (z - s + 1))) *
          x ^ s * y ^ (z - s) :=
  rfl

/-- Regularized integer zeta values `\widehat{ζ}(1) = γ` and
`\widehat{ζ}(k) = ζ(k) = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ k` for `k ≥ 2`. -/
noncomputable def zetaHat (k : ℕ) : ℝ :=
  if k = 1 then Real.eulerMascheroniConstant else ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ k)

/-- Unfolding lemma for `zetaHat`. -/
theorem zetaHat_def (k : ℕ) :
    zetaHat k =
      if k = 1 then Real.eulerMascheroniConstant else ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ k) :=
  rfl

/-- Value of `zetaHat` at `1`. -/
@[simp, grind =]
theorem zetaHat_one : zetaHat 1 = Real.eulerMascheroniConstant := by
  simp [zetaHat_def]

/-- Value of `zetaHat` for `k ≠ 1`. -/
theorem zetaHat_of_ne_one {k : ℕ} (hk : k ≠ 1) :
    zetaHat k = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ k) := by
  simp [zetaHat_def, hk]

/-- Maclaurin coefficients `c_n` of `t ↦ (Real.Gamma (t + 1))⁻¹`. -/
noncomputable def recipGammaCoeff (n : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ (Real.Gamma (t + 1))⁻¹) 0 / (n.factorial : ℝ)

/-- Unfolding lemma for `recipGammaCoeff`. -/
theorem recipGammaCoeff_def (n : ℕ) :
    recipGammaCoeff n =
      iteratedDeriv n (fun t : ℝ ↦ (Real.Gamma (t + 1))⁻¹) 0 / (n.factorial : ℝ) :=
  rfl

/-- Shifted Maclaurin coefficients `c_n(x) = ∑_{k=0}^n c_{n-k} (Real.log x)^k / k!`. -/
noncomputable def recipGammaCoeffX (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), recipGammaCoeff (n - k) * (Real.log x) ^ k / (k.factorial : ℝ)

/-- Unfolding lemma for `recipGammaCoeffX`. -/
theorem recipGammaCoeffX_def (n : ℕ) (x : ℝ) :
    recipGammaCoeffX n x =
      ∑ k ∈ Finset.range (n + 1), recipGammaCoeff (n - k) * (Real.log x) ^ k / (k.factorial : ℝ) :=
  rfl

/-- Minimum value `m = \inf_{t ≥ 0} Γ(t + 1)` on `[0, ∞)`. -/
noncomputable def gammaMinVal : ℝ :=
  sInf ((fun t : ℝ ↦ Real.Gamma (t + 1)) '' Set.Ici (0 : ℝ))

/-- Unfolding lemma for `gammaMinVal`. -/
theorem gammaMinVal_def :
    gammaMinVal = sInf ((fun t : ℝ ↦ Real.Gamma (t + 1)) '' Set.Ici (0 : ℝ)) :=
  rfl

end Papers.arxiv_2401_10004

end
