module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.ArithComplexity
public import Papers.arxiv_2406_18955.CoprimeReduction
public import Papers.arxiv_2406_18955.SlackEvaluation

import Mathlib.Data.Int.GCD

/-!
# The O(log b) Three-Variable Denumerant Algorithm, Theorem 4.1, and Example 4.2

This module formalizes Section 4 of *A Fast Algorithm for Denumerants with Three Variables*
(`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin: Algorithm 1 (`algorithm1`), its correctness
proof (`algorithm1_eq_denumerant`), and the worked example `d(25; 3, 7, 11) = 3` (Example 4.2).

## Main declarations

- `Papers.arxiv_2406_18955.adjustNonzeroBezout`: constructs nonzero Bézout multipliers
  `u, v ≠ 0` with `u * a + v * b = 1` from any Bézout pair.
- `Papers.arxiv_2406_18955.branchArgs`, `Papers.arxiv_2406_18955.branchTerms`: reduces a
  single branch `T(a)` or `T(b)` via key transformation and sign-normalization to `euclidTerms`.
- `Papers.arxiv_2406_18955.algoTermsFrom`, `Papers.arxiv_2406_18955.algoRatFrom`,
  `Papers.arxiv_2406_18955.algorithm1`: full three-variable denumerant algorithm (Algorithm 1).
- `Papers.arxiv_2406_18955.algorithm1_eq_denumerant`: exact correctness theorem equating
  `algorithm1 a b c n` to `Nat.denumerant ![a, b, c] n`.
- `Papers.arxiv_2406_18955.example_4_2_todd_eval`,
  `Papers.arxiv_2406_18955.example_4_2_denumerant`: Example 4.2 (`d(25; 3, 7, 11) = 3`) via
  both `μ = ![0, 1, 1]` and `algorithm1`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 4: `adjustNonzeroBezout`, `branchArgs`, `branchTerms`,
    `algoTermsFrom`, `algoRatFrom`, `algorithm1`.
  - Section 4 (Theorem 4.1 correctness): `algoRatFrom_eq_denumerant`, `algorithm1_eq_denumerant`.
  - Section 4 (Example 4.2): `ex42Terms`, `example_4_2_todd_eval`, `example_4_2_denumerant`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace Papers.arxiv_2406_18955

section AlgorithmDef

/-- Adjusts an integer Bézout pair `(u₀, v₀)` satisfying `u₀ * a + v₀ * b = 1` (`0 < a`, `0 < b`)
to a pair `(u, v)` with both `u ≠ 0` and `v ≠ 0`. -/
def adjustNonzeroBezout (a b : ℕ) (u₀ v₀ : ℤ) : ℤ × ℤ :=
  if u₀ ≠ 0 ∧ v₀ ≠ 0 then (u₀, v₀)
  else if u₀ + (b : ℤ) ≠ 0 ∧ v₀ - (a : ℤ) ≠ 0 then (u₀ + (b : ℤ), v₀ - (a : ℤ))
  else (u₀ + 2 * (b : ℤ), v₀ - 2 * (a : ℤ))

/-- Definitional expansion of `adjustNonzeroBezout`. -/
theorem adjustNonzeroBezout_def (a b : ℕ) (u₀ v₀ : ℤ) :
    adjustNonzeroBezout a b u₀ v₀ =
      if u₀ ≠ 0 ∧ v₀ ≠ 0 then (u₀, v₀)
      else if u₀ + (b : ℤ) ≠ 0 ∧ v₀ - (a : ℤ) ≠ 0 then (u₀ + (b : ℤ), v₀ - (a : ℤ))
      else (u₀ + 2 * (b : ℤ), v₀ - 2 * (a : ℤ)) := by
  dsimp only [adjustNonzeroBezout]

theorem adjustNonzeroBezout_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u₀ v₀ : ℤ}
    (hbez : u₀ * (a : ℤ) + v₀ * (b : ℤ) = 1) :
    let uv := adjustNonzeroBezout a b u₀ v₀
    uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 * (a : ℤ) + uv.2 * (b : ℤ) = 1 := by
  dsimp only [adjustNonzeroBezout]
  split_ifs with h0 h1
  · exact ⟨h0.1, h0.2, hbez⟩
  · exact ⟨h1.1, h1.2, by linear_combination hbez⟩
  · refine ⟨?_, ?_, by linear_combination hbez⟩
    · intro h2u
      have h0u : u₀ ≠ 0 := by omega
      have h1u : u₀ + (b : ℤ) ≠ 0 := by omega
      have h0v : v₀ = 0 := by tauto
      have h1v : v₀ - (a : ℤ) = 0 := by tauto
      omega
    · intro h2v
      have h0v : v₀ ≠ 0 := by omega
      have h1v : v₀ - (a : ℤ) ≠ 0 := by omega
      have h0u : u₀ = 0 := by tauto
      have h1u : u₀ + (b : ℤ) = 0 := by tauto
      omega

/-- Computes the normalized `F_term` parameters `(α, γ, β, m₁, m₂, c_exp, r₁, r₂)` for a single
branch (`T(a)` or `T(b)`) after applying the key transformation with nonzero multiplier `v` and
flipping the third factor when `v < 0`. -/
def branchArgs (c n₁ : ℕ) (α₀ β₀ δ₀ : Fin 3 → ℚ) (u v : ℤ) :
    (Fin 3 → ℚ) × (Fin 3 → ℚ) × (Fin 3 → ℚ) × (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℕ × ℤ × ℤ :=
  let s : ℕ := n₁ / c + 1
  let r₁ : ℤ := -(n₁ : ℤ)
  let r₂ : ℤ := (s * c : ℤ) - (n₁ : ℤ)
  let m₁ : Fin 3 → ℚ := 0
  let m₂ : Fin 3 → ℚ := (s : ℚ) • δ₀
  let α : Fin 3 → ℚ := (v : ℚ)⁻¹ • α₀
  let γ : Fin 3 → ℚ := ((u : ℚ) / (v : ℚ)) • α₀ + β₀
  let ck : ℕ := c * v.natAbs
  if 0 ≤ v then
    (α, γ, δ₀, m₁, m₂, ck, r₁ * v, r₂ * v)
  else
    (α, γ, -δ₀, m₂ - δ₀, m₁ - δ₀, ck, r₂ * v + (ck : ℤ), r₁ * v + (ck : ℤ))

/-- Definitional expansion of `branchArgs`. -/
theorem branchArgs_def (c n₁ : ℕ) (α₀ β₀ δ₀ : Fin 3 → ℚ) (u v : ℤ) :
    branchArgs c n₁ α₀ β₀ δ₀ u v =
      let s : ℕ := n₁ / c + 1
      let r₁ : ℤ := -(n₁ : ℤ)
      let r₂ : ℤ := (s * c : ℤ) - (n₁ : ℤ)
      let m₁ : Fin 3 → ℚ := 0
      let m₂ : Fin 3 → ℚ := (s : ℚ) • δ₀
      let α : Fin 3 → ℚ := (v : ℚ)⁻¹ • α₀
      let γ : Fin 3 → ℚ := ((u : ℚ) / (v : ℚ)) • α₀ + β₀
      let ck : ℕ := c * v.natAbs
      if 0 ≤ v then
        (α, γ, δ₀, m₁, m₂, ck, r₁ * v, r₂ * v)
      else
        (α, γ, -δ₀, m₂ - δ₀, m₁ - δ₀, ck, r₂ * v + (ck : ℤ), r₁ * v + (ck : ℤ)) := by
  dsimp only [branchArgs]

/-- Expands one branch (`T(a)` or `T(b)`) into a list of `SimpleRatTerm`s via `euclidTerms`. -/
def branchTerms (a₁ c n₁ : ℕ) (α₀ β₀ δ₀ : Fin 3 → ℚ) (u v : ℤ) : List SimpleRatTerm :=
  let args := branchArgs c n₁ α₀ β₀ δ₀ u v
  euclidTerms a₁ args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2.1
    args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2

/-- Definitional expansion of `branchTerms`. -/
theorem branchTerms_def (a₁ c n₁ : ℕ) (α₀ β₀ δ₀ : Fin 3 → ℚ) (u v : ℤ) :
    branchTerms a₁ c n₁ α₀ β₀ δ₀ u v =
      let args := branchArgs c n₁ α₀ β₀ δ₀ u v
      euclidTerms a₁ args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2.1
        args.2.2.2.2.2.1 args.2.2.2.2.2.2.1 args.2.2.2.2.2.2.2 := by
  dsimp only [branchTerms]

/-- Combined list of `SimpleRatTerm`s (`R₁ ++ R₂`) from both branches `T(a)`
and `T(b)` given reduced parameters `(a', b', c, n₁)` and Bézout multipliers `(u, v)`. -/
def algoTermsFrom (a' b' c n₁ : ℕ) (u v : ℤ) : List SimpleRatTerm :=
  branchTerms a' c n₁ (basisVec 0) (basisVec 1) (basisVec 2) u v ++
    branchTerms b' c n₁ (basisVec 1) (basisVec 0) (basisVec 2) v u

/-- Definitional expansion of `algoTermsFrom`. -/
theorem algoTermsFrom_def (a' b' c n₁ : ℕ) (u v : ℤ) :
    algoTermsFrom a' b' c n₁ u v =
      branchTerms a' c n₁ (basisVec 0) (basisVec 1) (basisVec 2) u v ++
        branchTerms b' c n₁ (basisVec 1) (basisVec 0) (basisVec 2) v u := by
  dsimp only [algoTermsFrom]

/-- Rational-valued Todd sum (`\label{AZ3}` + `\label{CT5times}`) using the deterministic
Cauchy-bound vector `goodExpVec (neededVecs ts)`. -/
def algoRatFrom (a' b' c n₁ : ℕ) (u v : ℤ) : ℚ :=
  let ts := algoTermsFrom a' b' c n₁ u v
  let μ := goodExpVec (neededVecs ts)
  (ts.map (evalSimpleTodd ℚ μ)).sum

/-- Definitional expansion of `algoRatFrom`. -/
theorem algoRatFrom_def (a' b' c n₁ : ℕ) (u v : ℤ) :
    algoRatFrom a' b' c n₁ u v =
      let ts := algoTermsFrom a' b' c n₁ u v
      let μ := goodExpVec (neededVecs ts)
      (ts.map (evalSimpleTodd ℚ μ)).sum := by
  dsimp only [algoRatFrom]

/-- Algorithm 1: computes `d(n; a, b, c)` by reducing by
`g₃ = gcd(a, b)` via `\label{PrimeToAB}`, splitting into `T(a) + T(b)`, expanding via Euclid
recursion, choosing deterministic `μ = goodExpVec`, and summing Todd evaluations. -/
def algorithm1 (a b c n : ℕ) : ℕ :=
  let g₃ := Nat.gcd a b
  let a' := a / g₃
  let b' := b / g₃
  let c₃ : ℕ := ((Nat.gcdA c g₃) % (g₃ : ℤ)).toNat
  let i : ℕ := (((n : ℤ) * (c₃ : ℤ)) % (g₃ : ℤ)).toNat
  let n' : ℤ := ((n : ℤ) - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)
  if n' < 0 then 0
  else
    let uv := adjustNonzeroBezout a' b' (Nat.gcdA a' b') (Nat.gcdB a' b')
    ⌊algoRatFrom a' b' c n'.toNat uv.1 uv.2⌋.toNat

end AlgorithmDef

section CorrectnessProofs

private lemma symMonHom_ne_one_of_ne_zero (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    zPow symMonHom v ≠ 1 := by
  rw [zPow_symMonHom, ← symMon_zero, ne_eq, symMon_eq_iff]
  exact hv

private lemma linearIndependent_basisVec : LinearIndependent ℚ basisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply, Pi.zero_apply] at h
  simpa [Finset.sum_ite_eq'] using h

private lemma linearIndependent_swap_basisVec :
    LinearIndependent ℚ ![basisVec 1, basisVec 0, basisVec 2] := by
  have h := linearIndependent_basisVec
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have hg' : ∑ i : Fin 3, (![g 1, g 0, g 2] i) • basisVec i = 0 := by
    rw [Fin.sum_univ_three] at hg ⊢
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg ⊢
    linear_combination hg
  have h0 := h ![g 1, g 0, g 2] hg'
  intro i; fin_cases i
  · exact h0 1
  · exact h0 0
  · exact h0 2

private lemma branchArgs_linearIndependent {α₀ β₀ δ₀ : Fin 3 → ℚ}
    (hlin : LinearIndependent ℚ ![α₀, β₀, δ₀]) (u : ℤ) {v : ℤ} (hv : v ≠ 0) (c n₁ : ℕ) :
    let args := branchArgs c n₁ α₀ β₀ δ₀ u v
    LinearIndependent ℚ ![args.1, args.2.1, args.2.2.1] := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  dsimp only [branchArgs]
  split_ifs with hsign
  · intro g hg
    have hcomb : (g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ))) • α₀ + g 1 • β₀ + g 2 • δ₀ = 0 := by
      calc
        (g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ))) • α₀ + g 1 • β₀ + g 2 • δ₀
            = g 0 • ((v : ℚ)⁻¹ • α₀) + g 1 • (((u : ℚ) / (v : ℚ)) • α₀ + β₀) + g 2 • δ₀ := by
              ext i; simp; ring
        _ = ∑ i : Fin 3, g i • ![(v : ℚ)⁻¹ • α₀, ((u : ℚ) / (v : ℚ)) • α₀ + β₀, δ₀] i := by
              simp [Fin.sum_univ_three]
        _ = 0 := hg
    have hg' := hlin ![g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ)), g 1, g 2]
      (by simpa [Fin.sum_univ_three] using hcomb)
    have h1 : g 1 = 0 := by simpa using hg' 1
    have h2 : g 2 = 0 := by simpa using hg' 2
    have h0' : g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ)) = 0 := by simpa using hg' 0
    rw [h1, zero_mul, add_zero] at h0'
    have h0 : g 0 = 0 := (mul_eq_zero.mp h0').resolve_right (inv_ne_zero hvq)
    intro i; fin_cases i <;> assumption
  · intro g hg
    have hcomb :
        (g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ))) • α₀ + g 1 • β₀ + (-g 2) • δ₀ = 0 := by
      calc
        (g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ))) • α₀ + g 1 • β₀ + (-g 2) • δ₀
            = g 0 • ((v : ℚ)⁻¹ • α₀) + g 1 • (((u : ℚ) / (v : ℚ)) • α₀ + β₀) + g 2 • (-δ₀) := by
              ext i; simp; ring
        _ = ∑ i : Fin 3, g i • ![(v : ℚ)⁻¹ • α₀, ((u : ℚ) / (v : ℚ)) • α₀ + β₀, -δ₀] i := by
              simp [Fin.sum_univ_three]
        _ = 0 := hg
    have hg' := hlin ![g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ)), g 1, -g 2]
      (by simpa [Fin.sum_univ_three] using hcomb)
    have h1 : g 1 = 0 := by simpa using hg' 1
    have h2 : g 2 = 0 := by
      have ht : -g 2 = 0 := by simpa using hg' 2
      linarith
    have h0' : g 0 * (v : ℚ)⁻¹ + g 1 * ((u : ℚ) / (v : ℚ)) = 0 := by simpa using hg' 0
    rw [h1, zero_mul, add_zero] at h0'
    have h0 : g 0 = 0 := (mul_eq_zero.mp h0').resolve_right (inv_ne_zero hvq)
    intro i; fin_cases i <;> assumption

private lemma branchTerms_sound {a₁ a₂ c n₁ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    {α₀ β₀ δ₀ : Fin 3 → ℚ} (hlin : LinearIndependent ℚ ![α₀, β₀, δ₀])
    {u v : ℤ} (hv : v ≠ 0) (hbez : u * (a₁ : ℤ) + v * (a₂ : ℤ) = 1) :
    let s : ℕ := n₁ / c + 1
    let N : SymField⟮X⟯ := (RatFunc.X : SymField⟮X⟯) ^ (-(n₁ : ℤ)) -
      (RatFunc.X : SymField⟮X⟯) ^ ((s * c : ℤ) - n₁) * RatFunc.C (zPow symMonHom δ₀ ^ s)
    RatFunc.underlinedConstTerm a₁ (zPow symMonHom α₀)
        (N / ((1 - RatFunc.C (zPow symMonHom β₀) * RatFunc.X ^ a₂) *
          (1 - RatFunc.C (zPow symMonHom δ₀) * RatFunc.X ^ c))) =
      ((branchTerms a₁ c n₁ α₀ β₀ δ₀ u v).map (evalSimpleTerm symMonHom)).sum := by
  intro s N
  have hχ := symMonHom_ne_one_of_ne_zero
  have hm2_eq : zPow symMonHom ((s : ℚ) • δ₀) = zPow symMonHom δ₀ ^ s := by
    rw [natCast_smul_fin3, zPow_nsmul]
  have hN_eq : N =
      ((RatFunc.X : SymField⟮X⟯) ^ (-(n₁ : ℤ)) * RatFunc.C (zPow symMonHom (0 : Fin 3 → ℚ)) -
        (RatFunc.X : SymField⟮X⟯) ^ ((s * c : ℤ) - n₁) *
          RatFunc.C (zPow symMonHom ((s : ℚ) • δ₀))) := by
    dsimp only [N]
    rw [zPow_zero, map_one, mul_one, hm2_eq]
  have hcop_b : zPow symMonHom α₀ ^ a₂ ≠ zPow symMonHom β₀ ^ a₁ := by
    intro h
    apply hχ ((a₂ : ℚ) • α₀ - (a₁ : ℚ) • β₀) (by
      simpa [sub_eq_add_neg, neg_smul] using
        linearIndependent_fin3_ne_comb hlin (a₂ : ℚ) (-(a₁ : ℚ)) 0 (Or.inl (by simp [ha₂.ne'])))
    rw [zPow_sub, natCast_smul_fin3, natCast_smul_fin3, zPow_nsmul, zPow_nsmul,
      div_eq_one_iff_eq (pow_ne_zero _ (zPow_ne_zero _ _))]
    exact h
  have hcop_c : zPow symMonHom α₀ ^ c ≠ zPow symMonHom δ₀ ^ a₁ := by
    intro h
    apply hχ ((c : ℚ) • α₀ - (a₁ : ℚ) • δ₀) (by
      simpa [sub_eq_add_neg, neg_smul] using
        linearIndependent_fin3_ne_comb hlin (c : ℚ) 0 (-(a₁ : ℚ)) (Or.inl (by simp [hc.ne'])))
    rw [zPow_sub, natCast_smul_fin3, natCast_smul_fin3, zPow_nsmul, zPow_nsmul,
      div_eq_one_iff_eq (pow_ne_zero _ (zPow_ne_zero _ _))]
    exact h
  have hcop_new_b : zPow symMonHom ((v : ℚ)⁻¹ • α₀) ≠
      zPow symMonHom (((u : ℚ) / (v : ℚ)) • α₀ + β₀) ^ a₁ := by
    have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
    intro h
    apply hχ (((v : ℚ)⁻¹ • α₀) - (a₁ : ℚ) • (((u : ℚ) / (v : ℚ)) • α₀ + β₀)) (by
      have hcomb : ((v : ℚ)⁻¹ - (a₁ : ℚ) * ((u : ℚ) / (v : ℚ))) • α₀ +
          (-(a₁ : ℚ)) • β₀ + (0 : ℚ) • δ₀ =
          ((v : ℚ)⁻¹ • α₀) - (a₁ : ℚ) • (((u : ℚ) / (v : ℚ)) • α₀ + β₀) := by
        ext i; simp; ring
      rw [← hcomb]
      exact linearIndependent_fin3_ne_comb hlin _ _ 0
        (Or.inr (Or.inl (by simp [ha₁.ne']))))
    rw [zPow_sub, natCast_smul_fin3, zPow_nsmul,
      div_eq_one_iff_eq (pow_ne_zero _ (zPow_ne_zero _ _))]
    exact h
  rw [hN_eq, underlinedConstTerm_reduce_to_one symMonHom ha₁ ha₂ hc hv hbez α₀ β₀ δ₀
    0 ((s : ℚ) • δ₀) (-(n₁ : ℤ)) ((s * c : ℤ) - n₁) hcop_b hcop_c hcop_new_b]
  have hlin_new := branchArgs_linearIndependent hlin u hv c n₁
  dsimp only [branchTerms, branchArgs] at hlin_new ⊢
  let α := (v : ℚ)⁻¹ • α₀
  let γ := ((u : ℚ) / (v : ℚ)) • α₀ + β₀
  let r₁ := -(n₁ : ℤ)
  let r₂ := (s * c : ℤ) - n₁
  let m₁ : Fin 3 → ℚ := 0
  let m₂ : Fin 3 → ℚ := (s : ℚ) • δ₀
  let ck : ℕ := c * v.natAbs
  by_cases hv_pos : 0 ≤ v
  · have hvn : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv_pos
    have hcv : (c : ℤ) * v = (ck : ℤ) := by
      simp only [ck, Nat.cast_mul, hvn]
    simp only [hv_pos, ↓reduceIte]
    have hF_eq : RatFunc.underlinedConstTerm a₁ (zPow symMonHom α)
          (((RatFunc.X : SymField⟮X⟯) ^ (r₁ * v) * RatFunc.C (zPow symMonHom m₁) -
              (RatFunc.X : SymField⟮X⟯) ^ (r₂ * v) * RatFunc.C (zPow symMonHom m₂)) /
            ((1 - RatFunc.C (zPow symMonHom γ) * RatFunc.X) *
              (1 - RatFunc.C (zPow symMonHom δ₀) * RatFunc.X ^ ((c : ℤ) * v)))) =
        F_term symMonHom a₁ α γ δ₀ m₁ m₂ ck (r₁ * v) (r₂ * v) := by
      rw [F_term_def, hcv, zpow_natCast]
    rw [hF_eq]
    rw [F_term_eq_sum_euclidTerms symMonHom hχ]
    simpa [hv_pos] using hlin_new
  · push Not at hv_pos
    have hvn : (v.natAbs : ℤ) = -v := by omega
    have hcv : (c : ℤ) * v = -(ck : ℤ) := by
      simp only [ck, Nat.cast_mul, hvn]
      ring
    have hck_pos : 0 < ck := Nat.mul_pos hc (Int.natAbs_pos.mpr hv)
    simp only [not_le.mpr hv_pos, ↓reduceIte]
    have hX_ne : (RatFunc.X : SymField⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
    have hXck_ne : (RatFunc.X : SymField⟮X⟯) ^ ck ≠ 0 := pow_ne_zero _ hX_ne
    have hdz_ne : zPow symMonHom δ₀ ≠ 0 := zPow_ne_zero symMonHom δ₀
    have hden1_ne : (1 - RatFunc.C (zPow symMonHom δ₀) *
        (RatFunc.X : SymField⟮X⟯) ^ (-(ck : ℤ))) ≠ 0 := by
      intro h0
      have hmul := congrArg (· * (RatFunc.X : SymField⟮X⟯) ^ ck) h0
      rw [zero_mul, sub_mul, one_mul, mul_assoc, ← zpow_natCast (RatFunc.X : SymField⟮X⟯) ck,
        ← zpow_add₀ hX_ne, neg_add_cancel, zpow_zero, mul_one] at hmul
      have hpoly : algebraMap SymField[X] SymField⟮X⟯
          (Polynomial.X ^ ck - Polynomial.C (zPow symMonHom δ₀)) = 0 := by
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmul
      have hp0 : (Polynomial.X ^ ck - Polynomial.C (zPow symMonHom δ₀) : SymField[X]) = 0 :=
        (FaithfulSMul.algebraMap_injective SymField[X] SymField⟮X⟯)
          (hpoly.trans (map_zero _).symm)
      have hc0 := congrArg (fun p : SymField[X] ↦ p.coeff 0) hp0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hck_pos.ne'.symm, ↓reduceIte,
        Polynomial.coeff_C_zero, zero_sub, Polynomial.coeff_zero, neg_eq_zero] at hc0
      exact hdz_ne hc0
    have hden2_ne : (1 - RatFunc.C (zPow symMonHom (-δ₀)) *
        (RatFunc.X : SymField⟮X⟯) ^ ck) ≠ 0 := by
      have h := RatFunc.algebraMap_ne_zero
        (one_sub_C_mul_X_pow_ne_zero (zPow symMonHom (-δ₀)) (fun h ↦ absurd h hck_pos.ne'))
      simpa only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] using h
    have hfrac_eq :
        (((RatFunc.X : SymField⟮X⟯) ^ (r₁ * v) * RatFunc.C (zPow symMonHom m₁) -
            (RatFunc.X : SymField⟮X⟯) ^ (r₂ * v) * RatFunc.C (zPow symMonHom m₂)) /
          ((1 - RatFunc.C (zPow symMonHom γ) * RatFunc.X) *
            (1 - RatFunc.C (zPow symMonHom δ₀) * RatFunc.X ^ ((c : ℤ) * v)))) =
        (((RatFunc.X : SymField⟮X⟯) ^ (r₂ * v + (ck : ℤ)) *
              RatFunc.C (zPow symMonHom (m₂ - δ₀)) -
            (RatFunc.X : SymField⟮X⟯) ^ (r₁ * v + (ck : ℤ)) *
              RatFunc.C (zPow symMonHom (m₁ - δ₀))) /
          ((1 - RatFunc.C (zPow symMonHom γ) * RatFunc.X) *
            (1 - RatFunc.C (zPow symMonHom (-δ₀)) * RatFunc.X ^ ck))) := by
      rw [hcv, zpow_neg, zpow_natCast, zpow_add₀ hX_ne, zpow_add₀ hX_ne, zpow_natCast,
        zPow_sub, zPow_sub, zPow_neg, map_div₀, map_div₀, map_inv₀]
      have hXck_rf : (RatFunc.X : SymField⟮X⟯) ^ ck ≠ 0 := hXck_ne
      have hCdz_ne : (RatFunc.C (zPow symMonHom δ₀) : SymField⟮X⟯) ≠ 0 := by
        simpa [RatFunc.algebraMap_C] using hdz_ne
      rw [zpow_neg, zpow_natCast] at hden1_ne
      have h1g : (1 - RatFunc.C (zPow symMonHom γ) * (RatFunc.X : SymField⟮X⟯)) ≠ 0 := by
        have h := RatFunc.algebraMap_ne_zero
          (by simpa only [pow_one] using
            one_sub_C_mul_X_pow_ne_zero (zPow symMonHom γ) (n := 1) (by omega))
        simpa only [map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
      have h2' : (1 - RatFunc.C (zPow symMonHom δ₀)⁻¹ * (RatFunc.X : SymField⟮X⟯) ^ ck) ≠ 0 := by
        simpa [zPow_neg] using hden2_ne
      field_simp [h1g, hden1_ne, h2', hXck_rf, hCdz_ne]
      rw [show (RatFunc.C (zPow symMonHom δ₀) - (RatFunc.X : SymField⟮X⟯) ^ ck) =
          -((RatFunc.X : SymField⟮X⟯) ^ ck - RatFunc.C (zPow symMonHom δ₀)) by ring,
        div_neg, ← neg_div, neg_sub]
    rw [hfrac_eq, ← F_term_def, F_term_eq_sum_euclidTerms symMonHom hχ]
    simpa [not_le.mpr hv_pos] using hlin_new

private lemma branchTerms_length_le {a₁ : ℕ} (ha₁ : 0 < a₁) (c n₁ : ℕ) (α₀ β₀ δ₀ : Fin 3 → ℚ)
    (u v : ℤ) :
    (branchTerms a₁ c n₁ α₀ β₀ δ₀ u v).length ≤ Nat.log 2 a₁ + 1 := by
  dsimp only [branchTerms]
  have h := euclidTerms_length_le a₁ (branchArgs c n₁ α₀ β₀ δ₀ u v).1
    (branchArgs c n₁ α₀ β₀ δ₀ u v).2.1 (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.1
    (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.2.1 (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.2.2.1
    (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.2.2.2.1
    (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.2.2.2.2.1
    (branchArgs c n₁ α₀ β₀ δ₀ u v).2.2.2.2.2.2.2
  rwa [ite_eq_right ha₁.ne'] at h

private lemma branchTerms_neededVecs_ne_zero {a₁ c n₁ : ℕ} {α₀ β₀ δ₀ : Fin 3 → ℚ}
    (hlin : LinearIndependent ℚ ![α₀, β₀, δ₀]) {u v : ℤ} (hv : v ≠ 0) :
    ∀ w ∈ neededVecs (branchTerms a₁ c n₁ α₀ β₀ δ₀ u v), w ≠ 0 := by
  dsimp only [branchTerms]
  exact neededVecs_ne_zero _ _ _ _ _ _ _ _ _ (branchArgs_linearIndependent hlin u hv c n₁)

theorem algoTermsFrom_length_le {a' b' : ℕ} (ha' : 0 < a') (hb' : 0 < b') (hab' : a' ≤ b')
    (c n₁ : ℕ) (u v : ℤ) :
    (algoTermsFrom a' b' c n₁ u v).length ≤ 2 * (Nat.log 2 b' + 1) := by
  dsimp only [algoTermsFrom]
  rw [List.length_append]
  have h1 := branchTerms_length_le ha' c n₁ (basisVec 0) (basisVec 1) (basisVec 2) u v
  have h2 := branchTerms_length_le hb' c n₁ (basisVec 1) (basisVec 0) (basisVec 2) v u
  have hlog : Nat.log 2 a' ≤ Nat.log 2 b' := Nat.log_mono_right hab'
  omega

/-- Correctness of `algoRatFrom` for any reduced weights `(a', b', c)` (`0 < a', b', c`) and
any nonzero Bézout multipliers `u * a' + v * b' = 1`: `(Nat.denumerant ![a', b', c] n₁ : ℚ)`
equals `algoRatFrom a' b' c n₁ u v`. -/
theorem algoRatFrom_eq_denumerant {a' b' c : ℕ} (ha' : 0 < a') (hb' : 0 < b') (hc : 0 < c)
    (n₁ : ℕ) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hbez : u * (a' : ℤ) + v * (b' : ℤ) = 1) :
    (Nat.denumerant ![a', b', c] n₁ : ℚ) = algoRatFrom a' b' c n₁ u v := by
  have ha3 : ∀ i : Fin 3, 0 < ![a', b', c] i := fun i ↦ by fin_cases i <;> assumption
  have hcop : Set.Pairwise (Set.univ : Set (Fin 3))
      (fun i j ↦ IsCoprime
        (1 - Polynomial.C (zPow symMonHom (basisVec i)) * Polynomial.X ^ (![a', b', c] i))
        (1 - Polynomial.C (zPow symMonHom (basisVec j)) * Polynomial.X ^ (![a', b', c] j))) := by
    intro i _ j _ hij
    simp only [zPow_symMonHom]
    refine isCoprime_one_sub_symMon ?_
    intro h
    have hli := Fintype.linearIndependent_iff.mp linearIndependent_basisVec
    let g : Fin 3 → ℚ := fun k ↦
      (if k = i then (![a', b', c] j : ℚ) else 0) - (if k = j then (![a', b', c] i : ℚ) else 0)
    have hsum : ∑ k : Fin 3, g k • basisVec k = 0 := by
      simp only [g, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sub_eq_zero]
      exact h
    have hg0 := hli g hsum i
    have haij : (0 : ℚ) < (![a', b', c] j : ℚ) := Nat.cast_pos.mpr (ha3 j)
    simp only [g, ↓reduceIte, hij, sub_zero, Nat.cast_eq_zero] at hg0
    exact (ha3 j).ne' hg0
  have hsplit := reduce_two_term_split symMonHom ha' hb' hc hcop n₁
  dsimp only at hsplit
  have hlin012 : LinearIndependent ℚ ![basisVec 0, basisVec 1, basisVec 2] := by
    convert linearIndependent_basisVec using 1
    ext i; fin_cases i <;> rfl
  have hlin102 : LinearIndependent ℚ ![basisVec 1, basisVec 0, basisVec 2] :=
    linearIndependent_swap_basisVec
  have hTa := branchTerms_sound ha' hb' hc hlin012 hv hbez (n₁ := n₁)
  have hTb := branchTerms_sound hb' ha' hc hlin102 hu
    (by linear_combination hbez : v * (b' : ℤ) + u * (a' : ℤ) = 1) (n₁ := n₁)
  have hSym : algebraMap SymAlg SymField
        (∑ x ∈ (Nat.finite_coinRepSet ha3 (n₁ : ℤ)).toFinset,
          ∏ i : Fin 3, (AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i) =
      ((algoTermsFrom a' b' c n₁ u v).map (evalSimpleTerm symMonHom)).sum := by
    have hprod_alg :
        algebraMap SymAlg SymField
          (∑ x ∈ (Nat.finite_coinRepSet ha3 (n₁ : ℤ)).toFinset,
            ∏ i : Fin 3, (AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i) =
        ∑ x ∈ (Nat.finite_coinRepSet ha3 (n₁ : ℤ)).toFinset,
          ∏ i : Fin 3, (zPow symMonHom (basisVec i)) ^ x i := by
      simp only [map_sum, map_prod, map_pow, zPow_symMonHom, ← symMon_def]
    rw [hprod_alg, hsplit, hTa, hTb, algoTermsFrom, List.map_append, List.sum_append]
  let ts := algoTermsFrom a' b' c n₁ u v
  have hne_vec : ∀ w ∈ neededVecs ts, w ≠ 0 := by
    intro w hw
    rw [mem_neededVecs_iff] at hw
    rcases hw with ⟨t, ht, hω | hθ⟩
    · dsimp only [ts, algoTermsFrom] at ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact branchTerms_neededVecs_ne_zero hlin012 hv w
          ((mem_neededVecs_iff _ w).mpr ⟨t, ht1, Or.inl hω⟩)
      · exact branchTerms_neededVecs_ne_zero hlin102 hu w
          ((mem_neededVecs_iff _ w).mpr ⟨t, ht2, Or.inl hω⟩)
    · dsimp only [ts, algoTermsFrom] at ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact branchTerms_neededVecs_ne_zero hlin012 hv w
          ((mem_neededVecs_iff _ w).mpr ⟨t, ht1, Or.inr hθ⟩)
      · exact branchTerms_neededVecs_ne_zero hlin102 hu w
          ((mem_neededVecs_iff _ w).mpr ⟨t, ht2, Or.inr hθ⟩)
  let μ := goodExpVec (neededVecs ts)
  have hμ : ∀ w ∈ neededVecs ts, dotWith ℚ μ w ≠ 0 :=
    dotWith_goodExpVec_ne_zero (neededVecs ts) hne_vec
  have hct := constTerm_evalExp_eq_sum_todd μ _ ts hne_vec hμ hSym
  rw [constTerm_evalExpSeriesHom_weighted] at hct
  have hcard : (Nat.denumerant ![a', b', c] (n₁ : ℤ) : ℚ) =
      ((Nat.finite_coinRepSet ha3 (n₁ : ℤ)).toFinset.card : ℚ) := by
    rw [Nat.denumerant_def, Set.ncard_eq_toFinset_card _ (Nat.finite_coinRepSet ha3 (n₁ : ℤ))]
  rw [hcard, hct]
  rfl

/-- Reduction step from `Nat.denumerant ![a, b, c] n` to `Nat.denumerant ![a / g₃, b / g₃, c] n'`
(or `0` when `n' < 0`) for any modular inverse `(c₃ * c) % g₃ = 1 % g₃`. -/
theorem coprime_reduce_step_denumerant {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop_abc : Nat.gcd a (Nat.gcd b c) = 1) (n : ℕ) {c₃ : ℕ}
    (hc₃ : (c₃ * c) % (Nat.gcd a b) = 1 % (Nat.gcd a b)) :
    let g₃ := Nat.gcd a b
    let i : ℕ := (((n : ℤ) * (c₃ : ℤ)) % (g₃ : ℤ)).toNat
    let n' : ℤ := ((n : ℤ) - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)
    Nat.denumerant ![a, b, c] n =
      if n' < 0 then 0 else Nat.denumerant ![a / g₃, b / g₃, c] n'.toNat := by
  intro g₃ i n'
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hg₃_int : (0 : ℤ) < (g₃ : ℤ) := Int.natCast_pos.mpr hg₃
  have hi_eq : (i : ℤ) = ((n : ℤ) * (c₃ : ℤ)) % (g₃ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hg₃_int.ne')
  have hi_lt : i < g₃ := by
    have hlt := Int.emod_lt_of_pos ((n : ℤ) * (c₃ : ℤ)) hg₃_int
    omega
  have hi_mod : (i : ℤ) ≡ (n : ℤ) * (c₃ : ℤ) [ZMOD g₃] := by
    rw [hi_eq]
    exact Int.mod_modEq _ _
  have hc₃_zmod : (c₃ : ℤ) * (c : ℤ) ≡ 1 [ZMOD g₃] := by
    simpa using Int.natCast_modEq_iff.mpr hc₃
  have hred := denumerant_reduce_gcd_ab ha hb hc hcop_abc n (c₃ : ℤ) hc₃_zmod hi_lt hi_mod
  change Nat.denumerant ![a, b, c] n = Nat.denumerant ![a / g₃, b / g₃, c] n' at hred
  rw [hred]
  split_ifs with hn'
  · exact Nat.denumerant_of_neg _ hn'
  · push Not at hn'
    rw [Int.toNat_of_nonneg hn']

/-- Exact mathematical correctness of `algorithm1`: for any positive integers `0 < a < b < c`
with `gcd(a, b, c) = 1` and any `n : ℕ`, `algorithm1 a b c n = Nat.denumerant ![a, b, c] n`. -/
theorem algorithm1_eq_denumerant {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop_abc : Nat.gcd a (Nat.gcd b c) = 1) (n : ℕ) :
    algorithm1 a b c n = Nat.denumerant ![a, b, c] n := by
  let g₃ := Nat.gcd a b
  let a' := a / g₃
  let b' := b / g₃
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hg₃_int : (0 : ℤ) < (g₃ : ℤ) := Int.natCast_pos.mpr hg₃
  have hga : g₃ ∣ a := Nat.gcd_dvd_left a b
  have hgb : g₃ ∣ b := Nat.gcd_dvd_right a b
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hga) hg₃
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hgb) hg₃
  have hcop_ab' : Nat.Coprime a' b' := by
    dsimp [a', b', g₃]
    rw [Nat.Coprime, Nat.gcd_div hga hgb, Nat.div_self hg₃]
  have hcop_cg3 : Nat.Coprime c g₃ := by
    dsimp [g₃]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_assoc]
    exact hcop_abc
  let c₃ : ℕ := ((Nat.gcdA c g₃) % (g₃ : ℤ)).toNat
  have hc₃_eq : (c₃ : ℤ) = (Nat.gcdA c g₃) % (g₃ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hg₃_int.ne')
  have hc₃ : (c₃ * c) % g₃ = 1 % g₃ := by
    have hgab := Nat.gcd_eq_gcd_ab c g₃
    rw [hcop_cg3, Nat.cast_one] at hgab
    have hmod1 : (c₃ : ℤ) ≡ Nat.gcdA c g₃ [ZMOD g₃] := by
      rw [hc₃_eq]
      exact Int.mod_modEq _ _
    have hmod2 : (c₃ : ℤ) * (c : ℤ) ≡ 1 [ZMOD g₃] := by
      have hm := hmod1.mul_right (c : ℤ)
      refine hm.trans (Int.modEq_iff_dvd.mpr ?_)
      refine ⟨Nat.gcdB c g₃, ?_⟩
      linarith
    exact Int.natCast_modEq_iff.mp hmod2
  have hred := coprime_reduce_step_denumerant ha hb hc hcop_abc n hc₃
  dsimp only at hred
  dsimp only [algorithm1]
  rw [hred]
  split_ifs with hn'
  · rfl
  · push Not at hn'
    have hbez0 : Nat.gcdA a' b' * (a' : ℤ) + Nat.gcdB a' b' * (b' : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab a' b'
      rw [hcop_ab', Nat.cast_one] at h
      linear_combination -h
    obtain ⟨hu, hv, hbez⟩ := adjustNonzeroBezout_spec ha' hb' hbez0
    have hrat := algoRatFrom_eq_denumerant ha' hb' hc
      (((n : ℤ) - (((((n : ℤ) * (c₃ : ℤ)) % (g₃ : ℤ)).toNat : ℕ) : ℤ) * (c : ℤ)) /
        (g₃ : ℤ)).toNat hu hv hbez
    rw [← hrat, Int.floor_natCast, Int.toNat_natCast]

end CorrectnessProofs

section Example42

/-- Explicit four simple rational terms obtained in Example 4.2 (`main.tex` lines 555–556 and
573–574) for `d(25; 3, 7, 11)`. -/
def ex42Terms : List SimpleRatTerm :=
  [ ⟨![19, -3, -1], ![8, -3, 2], ![7, -3, 0], ![6, -1, -1]⟩,
    ⟨![1, 0, 2], ![-10, 0, 5], ![-11, 0, 3], ![-6, 1, 1]⟩,
    ⟨![-2, 6, -1], ![-6, 3, 2], ![-7, 3, 0], ![-1, 2, -1]⟩,
    ⟨![0, 2, 1], ![0, -9, 8], ![1, -2, 1], ![0, -11, 7]⟩ ]

/-- Definitional expansion of `ex42Terms`. -/
theorem ex42Terms_def :
    ex42Terms =
      [ ⟨![19, -3, -1], ![8, -3, 2], ![7, -3, 0], ![6, -1, -1]⟩,
        ⟨![1, 0, 2], ![-10, 0, 5], ![-11, 0, 3], ![-6, 1, 1]⟩,
        ⟨![-2, 6, -1], ![-6, 3, 2], ![-7, 3, 0], ![-1, 2, -1]⟩,
        ⟨![0, 2, 1], ![0, -9, 8], ![1, -2, 1], ![0, -11, 7]⟩ ] := by
  dsimp only [ex42Terms]

/-- Symbolic evaluation of `ex42Terms` at `μ = ![0, 1, 1]` yields `0 - 1/2 + 0 + 7/2 = 3`
(`main.tex` lines 577–585). -/
theorem example_4_2_todd_eval :
    (∀ v ∈ neededVecs ex42Terms, dotWith ℚ ![0, 1, 1] v ≠ 0) ∧
      (ex42Terms.map (evalSimpleTodd ℚ ![0, 1, 1])).sum = 3 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [mem_neededVecs_iff] at hv
    rcases hv with ⟨t, ht, rfl | rfl⟩ <;>
    · dsimp only [ex42Terms] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        · rw [dotWith_apply, Fin.sum_univ_three]
          norm_num
  · dsimp only [ex42Terms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp_rw [evalSimpleTodd_def, dotWith_apply, Fin.sum_univ_three]
    norm_num

/-- Example 4.2 (`main.tex` lines 529–588): `Nat.denumerant ![3, 7, 11] 25 = 3` and
`algorithm1 3 7 11 25 = 3`. -/
theorem example_4_2_denumerant :
    algorithm1 3 7 11 25 = 3 ∧ Nat.denumerant ![3, 7, 11] 25 = 3 := by
  have hset : Nat.coinRepSet ![3, 7, 11] 25 = {![1, 0, 2], ![6, 1, 0], ![0, 2, 1]} := by
    ext x
    rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hx_le : x 2 ≤ 2 := by omega
      interval_cases h2 : x 2
      · have h1 : x 1 = 1 := by omega
        have h0 : x 0 = 6 := by omega
        right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · have h1 : x 1 = 2 := by omega
        have h0 : x 0 = 0 := by omega
        right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
      · have h1 : x 1 = 0 := by omega
        have h0 : x 0 = 1 := by omega
        left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hne1 : (![1, 0, 2] : Fin 3 → ℕ) ∉ ({![6, 1, 0], ![0, 2, 1]} : Set (Fin 3 → ℕ)) := by
    rintro (h | h)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
  have hne2 : (![6, 1, 0] : Fin 3 → ℕ) ∉ ({![0, 2, 1]} : Set (Fin 3 → ℕ)) := by
    intro h
    exact absurd (congrFun h 0) (by decide)
  have hden : Nat.denumerant ![3, 7, 11] 25 = 3 := by
    rw [Nat.denumerant_def, hset, Set.ncard_insert_of_notMem hne1 (Set.toFinite _),
      Set.ncard_insert_of_notMem hne2 (Set.finite_singleton _), Set.ncard_singleton]
  have halgo : algorithm1 3 7 11 25 = 3 := by
    have heq := algorithm1_eq_denumerant (by decide : 0 < 3) (by decide : 0 < 7)
      (by decide : 0 < 11) (by decide : Nat.gcd 3 (Nat.gcd 7 11) = 1) 25
    simpa [hden] using heq
  exact ⟨halgo, hden⟩

end Example42

end Papers.arxiv_2406_18955
