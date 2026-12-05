module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18648.InnerProductBound
import Papers.arxiv_2402_18648.DualPolynomial
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjointness communication complexity: uniform counterexample and Razborov's `Ω(√n)` bound

This module formalizes the disjointness communication complexity results referenced in Section 5.2
of `arXiv:2402.18648` ("Linear gate bounds against natural functions for position-verification"
by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May), unconditionally under standard Lean
axioms:

1. Under the uniform distribution on `{0,1}^n × {0,1}^n`, `Disj_n(x, y) = false` on a
   `1 - (3/4)^n` fraction of inputs, so for any fixed `ε > 0` (or `δ > 0`) and sufficiently large
   `n`, the 0-bit constant protocol achieves `C*_ε(Disj_n) = 0` and `SMP*_{(ε, δ)}(Disj_n) = 0`.
2. In the worst-case model (`δ = 0`, matching Razborov 2003), we prove unconditionally under
   standard Lean axioms that for every fixed `ε ∈ [0, 1/2)`,
   `C*_{ε, worst}(Disj_n) = Ω(√n)` via an explicit quadratic-node Lagrange dual polynomial for
   `OR_m`, Sherstov's pattern-matrix spectral bound, and our factorization-norm bound
   `twoWay_testMatrix_bound`.

## Main definitions

* `Papers.arxiv_2402_18648.disjFunc`: disjointness on `BitString n` (via
  `Cslib.Communication.disjointness`).

## Main results

* `Papers.arxiv_2402_18648.card_disjFunc_eq_true`: exactly `3^n` input pairs are disjoint.
* `Papers.arxiv_2402_18648.twoWay_disj_uniform_eq_zero`: `C*_ε(Disj_n) = 0` when `(3/4)^n ≤ ε`.
* `Papers.arxiv_2402_18648.smpStar_disj_uniform_eq_zero`: `SMP*_{(ε, δ)}(Disj_n) = 0` when
  `(3/4)^n ≤ δ`.
* `Papers.arxiv_2402_18648.razborov_disj_worst_lower_bound`: for every `ε ∈ [0, 1/2)`,
  there exist `C > 0` and `N₀` such that `C * √n ≤ C*_{ε, worst}(Disj_n)` for all `n ≥ N₀`.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder

/-- Disjointness function `Disj : {0,1}^n × {0,1}^n → {0,1}` (Section 5.2, L1158),
reusing `Cslib.Communication.disjointness`. -/
@[expose] def disjFunc {n : ℕ} (x y : BitString n) : Bool :=
  Cslib.Communication.disjointness x y

/-! ### Exact counting and uniform-distribution counterexample -/

/-- Exactly `3^n` pairs `(x, y) ∈ {0,1}^n × {0,1}^n` satisfy `disjFunc x y = true`. -/
theorem card_disjFunc_eq_true (n : ℕ) :
    (Finset.univ.filter fun p : BitString n × BitString n => disjFunc p.1 p.2 = true).card =
      3 ^ n := by
  let S3 : Finset (Bool × Bool) := {(false, false), (false, true), (true, false)}
  have hS3_card : S3.card = 3 := by decide
  let e : (BitString n × BitString n) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hbij : Finset.univ.filter (fun p : BitString n × BitString n => disjFunc p.1 p.2 = true) =
      (Fintype.piFinset fun _ : Fin n => S3).map e.symm.toEmbedding := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fintype.mem_piFinset, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨fun i => (x i, y i), fun i => ?_, rfl⟩
      simp only [disjFunc, Cslib.Communication.disjointness, decide_eq_true_eq] at h
      have hi := h i
      cases hx : x i <;> cases hy : y i <;> simp_all [S3]
    · rintro ⟨f, hf, hfeq⟩
      have hx : x = fun i => (f i).1 := congrArg Prod.fst hfeq.symm
      have hy : y = fun i => (f i).2 := congrArg Prod.snd hfeq.symm
      rw [hx, hy]
      simp only [disjFunc, Cslib.Communication.disjointness, decide_eq_true_eq]
      intro i
      have hi := hf i
      rcases Finset.mem_insert.mp hi with h1 | hrest
      · simp [h1]
      · rcases Finset.mem_insert.mp hrest with h2 | h3
        · simp [h2]
        · simp [Finset.mem_singleton.mp h3]
  rw [hbij, Finset.card_map, Fintype.card_piFinset]
  simp [hS3_card]

/-- Exactly `4^n - 3^n` pairs `(x, y) ∈ {0,1}^n × {0,1}^n` satisfy `disjFunc x y = false`. -/
theorem card_disjFunc_eq_false (n : ℕ) :
    (Finset.univ.filter fun p : BitString n × BitString n => disjFunc p.1 p.2 = false).card =
      2 ^ (2 * n) - 3 ^ n := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString n × BitString n)))
    (fun p => disjFunc p.1 p.2 = true)
  have hcard : (Finset.univ : Finset (BitString n × BitString n)).card = 2 ^ (2 * n) := by
    simp [Fintype.card_prod, two_mul, pow_add]
  have hfalse : Finset.univ.filter (fun p : BitString n × BitString n => ¬disjFunc p.1 p.2 = true) =
      Finset.univ.filter (fun p : BitString n × BitString n => disjFunc p.1 p.2 = false) := by
    ext p; simp
  rw [hcard, card_disjFunc_eq_true, hfalse] at hsum
  omega

/-- Zero-bit protocol that always outputs `false`. -/
private noncomputable def constFalseSMP (n : ℕ) : EntangledSMPProtocol n where
  dA := 1
  dB := 1
  state := 1
  isDensity := ⟨Matrix.PosSemidef.one, by simp⟩
  msgA := 1
  msgB := 1
  msgA_pos := Nat.one_pos
  msgB_pos := Nat.one_pos
  alicePOVM := fun _ => POVM.const 0
  bobPOVM := fun _ => POVM.const 0
  referee := fun _ _ => PMF.pure false

private theorem constFalseSMP_cost (n : ℕ) : (constFalseSMP n).cost = 0 := by
  rw [EntangledSMPProtocol.cost_eq]
  simp [constFalseSMP]

private theorem constFalseSMP_outputProb_false (n : ℕ) (x y : BitString n) :
    (constFalseSMP n).outputProb x y false = 1 := by
  rw [EntangledSMPProtocol.outputProb_eq]
  simp_rw [EntangledSMPProtocol.jointProb_eq]
  change ∑ mA : Fin 1, ∑ mB : Fin 1,
    (Matrix.kroneckerMap (· * ·) ((POVM.const 0).effect mA) ((POVM.const 0).effect mB) *
      (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).trace.re *
      (PMF.pure false false).toReal = 1
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp [POVM.const, Matrix.trace]

/-- **Uniform-distribution counterexample for `SMP*`**: for any `ε ≥ 0` and `δ ≥ (3/4)^n`,
`SMP*_{(ε, δ)}(Disj_n) = 0`. -/
theorem smpStar_disj_uniform_eq_zero (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : (3 / 4 : ℝ) ^ n ≤ δ) :
    smpStarComplexity (disjFunc (n := n)) ε δ = 0 := by
  apply le_antisymm
  · refine (smpStarComplexity_le_of_isCorrect (P := constFalseSMP n) ?_).trans
      (constFalseSMP_cost n).le
    refine ⟨Finset.univ.filter fun p : BitString n × BitString n => disjFunc p.1 p.2 = false,
      ?_, ?_⟩
    · rw [card_disjFunc_eq_false]
      have h34 : 3 ^ n ≤ 2 ^ (2 * n) := by
        calc
          3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
          _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      rw [Nat.cast_sub h34]
      push_cast
      have hpow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      have h34r : (3 : ℝ) ^ n / (4 : ℝ) ^ n ≤ δ := by rwa [← div_pow]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ h4pos] at h34r
      rw [hpow]
      linarith
    · intro p hp
      have hfp : disjFunc p.1 p.2 = false := (Finset.mem_filter.mp hp).2
      rw [hfp, constFalseSMP_outputProb_false]
      linarith
  · exact smpStarComplexity_nonneg _ _ _

/-- **Uniform-distribution counterexample for `C*_ε(Disj_n)`**: under the uniform input
distribution (Section 2.2, L491, L530), whenever `(3/4)^n ≤ ε`, `C*_ε(Disj_n) = 0`. -/
theorem twoWay_disj_uniform_eq_zero (n : ℕ) {ε : ℝ} (hε : (3 / 4 : ℝ) ^ n ≤ ε) :
    twoWayStarComplexity (disjFunc (n := n)) ε = 0 := by
  have hε0 : 0 ≤ ε := (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n).trans hε
  apply le_antisymm
  · calc
      twoWayStarComplexity (disjFunc (n := n)) ε
          = twoWayStarComplexity (disjFunc (n := n)) (ε + (1 - ε) * 0) := by ring_nf
      _ ≤ oneWayStarComplexity (disjFunc (n := n)) 0 ε :=
            twoWayStarComplexity_le_oneWayStarComplexity disjFunc le_rfl (by norm_num) hε0
      _ ≤ smpStarComplexity (disjFunc (n := n)) 0 ε :=
            oneWayStarComplexity_le_smpStarComplexity disjFunc le_rfl hε0
      _ = 0 := smpStar_disj_uniform_eq_zero n le_rfl hε
  · exact twoWayStarComplexity_nonneg _ _

/-! ### Sherstov pattern-matrix spectral bound and Razborov `Ω(√n)` theorem -/

section SherstovPatternMatrix

/-- Pattern-matrix evaluation `pattern x (v, w) j = x j (v j) ^^ w j` with block size `4`. -/
private def pattern4 {m : ℕ} (x : Fin m → Fin 4 → Bool)
    (y : (Fin m → Fin 4) × (Fin m → Bool)) : BitString m :=
  fun j => x j (y.1 j) ^^ y.2 j

/-- **Sherstov's pattern-matrix spectral bound** (for block size `4`):
if `∑ |ψ| = 1` and `fourierCoeff ψ S = 0` for all `|S| < d`, then the pattern matrix
`Ψ x y = ψ (pattern4 x y)` has squared spectral norm at most
`|X| · 2^m · 4^(-d)`. -/
private theorem patternMatrix_spectral_bound {m d : ℕ} (ψ : BitString m → ℝ)
    (hL1 : ∑ z : BitString m, |ψ z| = 1)
    (hdeg : ∀ S : Finset (Fin m), S.card < d → fourierCoeff ψ S = 0)
    (u : ((Fin m → Fin 4) × (Fin m → Bool)) → ℂ) :
    ∑ x : Fin m → Fin 4 → Bool,
      ‖∑ y : (Fin m → Fin 4) × (Fin m → Bool), (ψ (pattern4 x y) : ℂ) * u y‖ ^ 2 ≤
        ((Fintype.card (Fin m → Fin 4 → Bool) : ℝ) * (2 : ℝ) ^ m * ((4 : ℝ) ^ d)⁻¹) *
          ∑ y : (Fin m → Fin 4) × (Fin m → Bool), ‖u y‖ ^ 2 := by
  -- For any `x`, expand `ψ (pattern4 x y) = ∑ S, fourierCoeff ψ S * chi S (pattern4 x y)`.
  have hfourier (z : BitString m) : ψ z = ∑ S : Finset (Fin m), fourierCoeff ψ S * chi ℝ S z := by
    have h := sum_fourierCoeff_mul_chi ψ z
    exact h.symm
  -- Rewrite `chi S (pattern4 x (v, w)) = chi (graph S v) x * chi S w`, where
  -- `graph S v : Finset (Fin m × Fin 4) := S.image (fun j => (j, v j))`.
  let graph (S : Finset (Fin m)) (v : Fin m → Fin 4) : Finset (Fin m × Fin 4) :=
    S.image fun j => (j, v j)
  let uncurryX : (Fin m → Fin 4 → Bool) ≃ (Fin m × Fin 4 → Bool) :=
    (Equiv.curry (Fin m) (Fin 4) Bool).symm
  have hchi_pat (S : Finset (Fin m)) (x : Fin m → Fin 4 → Bool)
      (v : Fin m → Fin 4) (w : Fin m → Bool) :
      chi ℝ S (pattern4 x (v, w)) = chi ℝ (graph S v) (uncurryX x) * chi ℝ S w := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    have himg : ∏ p ∈ graph S v, signVal (uncurryX x p) = ∏ j ∈ S, signVal (x j (v j)) := by
      rw [Finset.prod_image (fun a _ b _ h => congrArg Prod.fst h)]
      rfl
    rw [himg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => signVal_xor (x j (v j)) (w j)
  -- Define `g S v = ∑ w, (chi ℝ S w : ℂ) * u (v, w)`.
  let g (S : Finset (Fin m)) (v : Fin m → Fin 4) : ℂ :=
    ∑ w : Fin m → Bool, (chi ℝ S w : ℂ) * u (v, w)
  -- For every `T : Finset (Fin m × Fin 4)`, define its coefficient `c T`.
  let c (T : Finset (Fin m × Fin 4)) : ℂ :=
    ∑ S : Finset (Fin m), (fourierCoeff ψ S : ℂ) *
      ∑ v : Fin m → Fin 4, if graph S v = T then g S v else 0
  have hinner_eq (x : Fin m → Fin 4 → Bool) :
      ∑ y : (Fin m → Fin 4) × (Fin m → Bool), (ψ (pattern4 x y) : ℂ) * u y =
        ∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T (uncurryX x) : ℂ) := by
    calc
      ∑ y : (Fin m → Fin 4) × (Fin m → Bool), (ψ (pattern4 x y) : ℂ) * u y
          = ∑ v : Fin m → Fin 4, ∑ w : Fin m → Bool,
              (∑ S : Finset (Fin m), (fourierCoeff ψ S : ℂ) *
                ((chi ℝ (graph S v) (uncurryX x) : ℂ) * (chi ℝ S w : ℂ))) * u (v, w) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
            congr 1
            rw [hfourier (pattern4 x (v, w))]
            push_cast
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hchi_pat S x v w]; push_cast; rfl
      _ = ∑ S : Finset (Fin m), (fourierCoeff ψ S : ℂ) *
            ∑ v : Fin m → Fin 4, (chi ℝ (graph S v) (uncurryX x) : ℂ) * g S v := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            have h1 : ∑ w : Fin m → Bool, ∑ v : Fin m → Fin 4, ∑ S : Finset (Fin m),
                (fourierCoeff ψ S : ℂ) * ((chi ℝ (graph S v) (uncurryX x) : ℂ) * (chi ℝ S w : ℂ)) *
                  u (v, w) =
                ∑ S : Finset (Fin m), ∑ v : Fin m → Fin 4, ∑ w : Fin m → Bool,
                  (fourierCoeff ψ S : ℂ) * ((chi ℝ (graph S v) (uncurryX x) : ℂ) *
                    ((chi ℝ S w : ℂ) * u (v, w))) := by
              rw [Finset.sum_comm]
              trans ∑ v : Fin m → Fin 4, ∑ S : Finset (Fin m), ∑ w : Fin m → Bool,
                  (fourierCoeff ψ S : ℂ) * ((chi ℝ (graph S v) (uncurryX x) : ℂ) *
                    ((chi ℝ S w : ℂ) * u (v, w)))
              · refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun w _ => by ring
              · exact Finset.sum_comm
            rw [h1]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T (uncurryX x) : ℂ) := by
            symm
            simp only [c, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            have h2 : ∑ T : Finset (Fin m × Fin 4), ∑ v : Fin m → Fin 4,
                (fourierCoeff ψ S : ℂ) * (if graph S v = T then g S v else 0) *
                  (chi ℝ T (uncurryX x) : ℂ) =
                ∑ v : Fin m → Fin 4, (fourierCoeff ψ S : ℂ) *
                  ((chi ℝ (graph S v) (uncurryX x) : ℂ) * g S v) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single (graph S v)]
              · simp; ring
              · intro T _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            exact h2
  -- Parseval on `Fin m × Fin 4 → Bool`:
  -- `∑ x, ‖∑ T, c T * chi T (uncurryX x)‖² = |X| * ∑ T, ‖c T‖²`.
  have hparsevalX :
      ∑ x : Fin m → Fin 4 → Bool,
        ‖∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T (uncurryX x) : ℂ)‖ ^ 2 =
      (Fintype.card (Fin m → Fin 4 → Bool) : ℝ) * ∑ T : Finset (Fin m × Fin 4), ‖c T‖ ^ 2 := by
    have hcardX : (Fintype.card (Fin m → Fin 4 → Bool) : ℝ) =
        2 ^ Fintype.card (Fin m × Fin 4) := by
      have h1 : Fintype.card (Fin m → Fin 4 → Bool) = Fintype.card (Fin m × Fin 4 → Bool) :=
        Fintype.card_congr uncurryX
      rw [h1, Fintype.card_fun, Fintype.card_bool]
      push_cast; rfl
    have hsum_eq : ∑ x : Fin m → Fin 4 → Bool,
        ‖∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T (uncurryX x) : ℂ)‖ ^ 2 =
        ∑ z : Fin m × Fin 4 → Bool,
          ‖∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T z : ℂ)‖ ^ 2 :=
      uncurryX.sum_comp (fun z => ‖∑ T, c T * (chi ℝ T z : ℂ)‖ ^ 2)
    rw [hsum_eq, hcardX]
    -- Expand `‖∑ T, c T * chi T z‖² = Re (∑ T₁, ∑ T₂, star (c T₁) * c T₂ * chi T₁ z * chi T₂ z)`.
    have hnorm_sq (z : Fin m × Fin 4 → Bool) :
        ‖∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T z : ℂ)‖ ^ 2 =
        (∑ T₁ : Finset (Fin m × Fin 4), ∑ T₂ : Finset (Fin m × Fin 4),
          star (c T₁) * c T₂ * ((chi ℝ T₁ z * chi ℝ T₂ z : ℝ) : ℂ)).re := by
      have h1 : ((‖∑ T : Finset (Fin m × Fin 4), c T * (chi ℝ T z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          star (∑ T, c T * (chi ℝ T z : ℂ)) * (∑ T, c T * (chi ℝ T z : ℂ)) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h2
      rw [h2]
      congr 1
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hnorm_sq, ← Complex.re_sum]
    rw [Finset.sum_comm]
    have hinner_orth : ∑ T₁ : Finset (Fin m × Fin 4), ∑ z : Fin m × Fin 4 → Bool,
        ∑ T₂ : Finset (Fin m × Fin 4),
          star (c T₁) * c T₂ * ((chi ℝ T₁ z * chi ℝ T₂ z : ℝ) : ℂ) =
        ∑ T₁ : Finset (Fin m × Fin 4),
          ((2 ^ Fintype.card (Fin m × Fin 4) : ℝ) : ℂ) * ((‖c T₁‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single T₁]
      · simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum]
        have hself : ∑ z : Fin m × Fin 4 → Bool, chi ℝ T₁ z * chi ℝ T₁ z =
            2 ^ Fintype.card (Fin m × Fin 4) := by
          simp_rw [chi_mul_self]
          simp
        rw [hself, mul_comm, Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      · intro T₂ _ hne
        simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum]
        have horth : ∑ z : Fin m × Fin 4 → Bool, chi ℝ T₁ z * chi ℝ T₂ z = 0 := by
          simp_rw [chi_mul_chi]
          rw [sum_chi]
          have hsd : symmDiff T₁ T₂ ≠ ∅ := by
            intro h
            exact hne (symmDiff_eq_bot.mp h).symm
          simp [hsd]
        rw [horth, Complex.ofReal_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ T₁) h
    rw [hinner_orth, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
  -- Notice `graph S v = T` determines `S = T.image Prod.fst` uniquely!
  have hgraph_fst (S : Finset (Fin m)) (v : Fin m → Fin 4) :
      (graph S v).image Prod.fst = S := by
    ext j
    simp [graph]
  have hc_single (T : Finset (Fin m × Fin 4)) :
      c T = (fourierCoeff ψ (T.image Prod.fst) : ℂ) *
        ∑ v : Fin m → Fin 4,
          if graph (T.image Prod.fst) v = T then g (T.image Prod.fst) v else 0 := by
    unfold c
    rw [Finset.sum_eq_single (T.image Prod.fst)]
    · intro S _ hne
      have h0 : ∑ v : Fin m → Fin 4, (if graph S v = T then g S v else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have hneq : graph S v ≠ T := fun h => hne (by rw [← hgraph_fst S v, h])
        simp [hneq]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Count how many `v` satisfy `graph S v = T` (at most `4 ^ (m - |S|)`).
  have hcount_v (S : Finset (Fin m)) (T : Finset (Fin m × Fin 4)) :
      (Finset.univ.filter fun v : Fin m → Fin 4 => graph S v = T).card ≤ 4 ^ (m - S.card) := by
    by_cases hex : ∃ v₀ : Fin m → Fin 4, graph S v₀ = T
    · obtain ⟨v₀, hv₀⟩ := hex
      -- Every `v` with `graph S v = T` agrees with `v₀` on `S`, hence is determined by `v` on `Sᶜ`.
      let proj : (Fin m → Fin 4) → (↥(Sᶜ : Finset (Fin m)) → Fin 4) := fun v j => v j.1
      have hinj : Set.InjOn proj (Finset.univ.filter fun v : Fin m → Fin 4 => graph S v = T) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 : graph S v₁ = graph S v₂ :=
          (Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm
        funext j
        by_cases hj : j ∈ S
        · have hm : (j, v₁ j) ∈ graph S v₂ := h1 ▸ Finset.mem_image_of_mem _ hj
          rcases Finset.mem_image.mp hm with ⟨j', _, hj'⟩
          have hj_eq : j' = j := congrArg Prod.fst hj'
          have hv_eq : v₂ j' = v₁ j := congrArg Prod.snd hj'
          rw [← hv_eq, hj_eq]
        · exact congrFun heq ⟨j, Finset.mem_compl.mpr hj⟩
      have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        Finset.card_compl, Fintype.card_fin] at hcard
      exact hcard
    · push Not at hex
      have hempty : Finset.univ.filter (fun v : Fin m → Fin 4 => graph S v = T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; exact fun v _ => hex v
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  -- Bound `‖c T‖²` via Cauchy–Schwarz and `|fourierCoeff ψ S| ≤ 2^(-m)` for `|S| ≥ d`.
  have hfc_bound (S : Finset (Fin m)) :
      fourierCoeff ψ S ^ 2 * (4 : ℝ) ^ (m - S.card) ≤ ((4 : ℝ) ^ d)⁻¹ := by
    by_cases hlt : S.card < d
    · rw [hdeg S hlt]; norm_num
    · push Not at hlt
      have hfc_le : |fourierCoeff ψ S| ≤ ((2 : ℝ) ^ m)⁻¹ := by
        rw [fourierCoeff_eq_sum, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card (Fin m)),
          Fintype.card_fin, div_eq_mul_inv]
        calc
          |∑ z : BitString m, ψ z * chi ℝ S z| * ((2 : ℝ) ^ m)⁻¹
              ≤ (∑ z : BitString m, |ψ z * chi ℝ S z|) * ((2 : ℝ) ^ m)⁻¹ :=
                mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = (∑ z : BitString m, |ψ z|) * ((2 : ℝ) ^ m)⁻¹ := by
                congr 1
                refine Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_chi, mul_one]
          _ = ((2 : ℝ) ^ m)⁻¹ := by rw [hL1, one_mul]
      have hsq : fourierCoeff ψ S ^ 2 ≤ ((4 : ℝ) ^ m)⁻¹ := by
        calc
          fourierCoeff ψ S ^ 2 = |fourierCoeff ψ S| ^ 2 := (sq_abs _).symm
          _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfc_le 2
          _ = ((4 : ℝ) ^ m)⁻¹ := by
                rw [inv_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have hpow_le : (4 : ℝ) ^ (m - S.card) * ((4 : ℝ) ^ m)⁻¹ ≤ ((4 : ℝ) ^ d)⁻¹ := by
        have hSm : S.card ≤ m := by
          simpa using Finset.card_le_univ S
        have h4m : (4 : ℝ) ^ m = (4 : ℝ) ^ (m - S.card) * (4 : ℝ) ^ S.card := by
          rw [← pow_add, Nat.sub_add_cancel hSm]
        rw [h4m, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
      calc
        fourierCoeff ψ S ^ 2 * (4 : ℝ) ^ (m - S.card)
            ≤ ((4 : ℝ) ^ m)⁻¹ * (4 : ℝ) ^ (m - S.card) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (4 : ℝ) ^ (m - S.card) * ((4 : ℝ) ^ m)⁻¹ := mul_comm _ _
        _ ≤ ((4 : ℝ) ^ d)⁻¹ := hpow_le
  have hcT_sq_le (T : Finset (Fin m × Fin 4)) :
      ‖c T‖ ^ 2 ≤ ((4 : ℝ) ^ d)⁻¹ *
        ∑ v : Fin m → Fin 4,
          if graph (T.image Prod.fst) v = T then ‖g (T.image Prod.fst) v‖ ^ 2 else 0 := by
    let S := T.image Prod.fst
    rw [hc_single T, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    let filt := Finset.univ.filter fun v : Fin m → Fin 4 => graph S v = T
    have hsum_filt : ∑ v : Fin m → Fin 4, (if graph S v = T then g S v else 0) =
        ∑ v ∈ filt, g S v := (Finset.sum_filter _ _).symm
    have hsum_sq_filt : ∑ v : Fin m → Fin 4, (if graph S v = T then ‖g S v‖ ^ 2 else 0) =
        ∑ v ∈ filt, ‖g S v‖ ^ 2 := (Finset.sum_filter _ _).symm
    rw [hsum_filt, hsum_sq_filt]
    have hcs : ‖∑ v ∈ filt, g S v‖ ^ 2 ≤ (filt.card : ℝ) * ∑ v ∈ filt, ‖g S v‖ ^ 2 := by
      have h1 : ‖∑ v ∈ filt, g S v‖ ≤ ∑ v ∈ filt, 1 * ‖g S v‖ := by
        simpa only [one_mul] using norm_sum_le filt (g S)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq filt (fun _ => (1 : ℝ)) (fun v => ‖g S v‖)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hsq1 : ‖∑ v ∈ filt, g S v‖ ^ 2 ≤ (∑ v ∈ filt, 1 * ‖g S v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact hsq1.trans h2
    have hcard_le : (filt.card : ℝ) ≤ (4 : ℝ) ^ (m - S.card) := by
      exact_mod_cast hcount_v S T
    have hsum_nn : 0 ≤ ∑ v ∈ filt, ‖g S v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      fourierCoeff ψ S ^ 2 * ‖∑ v ∈ filt, g S v‖ ^ 2
          ≤ fourierCoeff ψ S ^ 2 * ((filt.card : ℝ) * ∑ v ∈ filt, ‖g S v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ fourierCoeff ψ S ^ 2 * ((4 : ℝ) ^ (m - S.card) * ∑ v ∈ filt, ‖g S v‖ ^ 2) := by
            gcongr
      _ = (fourierCoeff ψ S ^ 2 * (4 : ℝ) ^ (m - S.card)) * ∑ v ∈ filt, ‖g S v‖ ^ 2 := by ring
      _ ≤ ((4 : ℝ) ^ d)⁻¹ * ∑ v ∈ filt, ‖g S v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hfc_bound S) hsum_nn
  -- Sum `‖c T‖²` over all `T`, collapsing to `∑ S, ∑ v, ‖g S v‖²`, then Parseval over `w`!
  have hsum_cT : ∑ T : Finset (Fin m × Fin 4), ‖c T‖ ^ 2 ≤
      ((4 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m * ∑ y : (Fin m → Fin 4) × (Fin m → Bool), ‖u y‖ ^ 2) := by
    calc
      ∑ T : Finset (Fin m × Fin 4), ‖c T‖ ^ 2
          ≤ ∑ T : Finset (Fin m × Fin 4), ((4 : ℝ) ^ d)⁻¹ *
              ∑ v : Fin m → Fin 4,
                if graph (T.image Prod.fst) v = T then ‖g (T.image Prod.fst) v‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun T _ => hcT_sq_le T
      _ = ((4 : ℝ) ^ d)⁻¹ * ∑ T : Finset (Fin m × Fin 4), ∑ v : Fin m → Fin 4,
            if graph (T.image Prod.fst) v = T then ‖g (T.image Prod.fst) v‖ ^ 2 else 0 := by
            rw [Finset.mul_sum]
      _ ≤ ((4 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin m), ∑ v : Fin m → Fin 4, ‖g S v‖ ^ 2 := by
            gcongr
            have hrew : ∑ S : Finset (Fin m), ∑ v : Fin m → Fin 4, ‖g S v‖ ^ 2 =
                ∑ T : Finset (Fin m × Fin 4), ∑ S : Finset (Fin m), ∑ v : Fin m → Fin 4,
                  if graph S v = T then ‖g S v‖ ^ 2 else 0 := by
              symm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single (graph S v)]
              · simp
              · intro T _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hrew]
            refine Finset.sum_le_sum fun T _ => ?_
            have hle_single :
                ∑ v : Fin m → Fin 4,
                  (if graph (T.image Prod.fst) v = T then ‖g (T.image Prod.fst) v‖ ^ 2 else 0) ≤
                ∑ S : Finset (Fin m), ∑ v : Fin m → Fin 4,
                  (if graph S v = T then ‖g S v‖ ^ 2 else 0) :=
              Finset.single_le_sum
                (f := fun S : Finset (Fin m) =>
                  ∑ v : Fin m → Fin 4, if graph S v = T then ‖g S v‖ ^ 2 else 0)
                (fun S _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity)
                (Finset.mem_univ (T.image Prod.fst))
            exact hle_single
      _ = ((4 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m *
            ∑ y : (Fin m → Fin 4) × (Fin m → Bool), ‖u y‖ ^ 2) := by
            congr 1
            rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            -- Parseval over `w : Fin m → Bool`:
            -- `∑ S, ‖∑ w, chi S w * u (v, w)‖² = 2^m * ∑ w, ‖u (v, w)‖²`.
            have hnorm_g (S : Finset (Fin m)) :
                ‖g S v‖ ^ 2 = (∑ w₁ : Fin m → Bool, ∑ w₂ : Fin m → Bool,
                  star (u (v, w₁)) * u (v, w₂) * ((chi ℝ S w₁ * chi ℝ S w₂ : ℝ) : ℂ)).re := by
              have h1 : ((‖g S v‖ ^ 2 : ℝ) : ℂ) = star (g S v) * g S v := by
                rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
              have h2 := congrArg Complex.re h1
              rw [Complex.ofReal_re] at h2
              rw [h2]
              congr 1
              unfold g
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w₂ _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
              ring
            simp_rw [hnorm_g, ← Complex.re_sum]
            rw [Finset.sum_comm]
            have hinner_w : ∑ w₁ : Fin m → Bool, ∑ S : Finset (Fin m), ∑ w₂ : Fin m → Bool,
                star (u (v, w₁)) * u (v, w₂) * ((chi ℝ S w₁ * chi ℝ S w₂ : ℝ) : ℂ) =
                ∑ w₁ : Fin m → Bool, (((2 : ℝ) ^ m : ℝ) : ℂ) * ((‖u (v, w₁)‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun w₁ _ => ?_
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single w₁]
              · simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum]
                have hsw := sum_chi_mul_chi w₁ w₁
                simp only [ite_true, Fintype.card_fin] at hsw
                rw [hsw, mul_comm, Complex.star_def, Complex.conj_mul']
                push_cast; rfl
              · intro w₂ _ hne
                simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum]
                have hsw := sum_chi_mul_chi w₁ w₂
                simp only [Ne.symm hne, ite_false] at hsw
                rw [hsw, Complex.ofReal_zero, mul_zero]
              · intro h; exact absurd (Finset.mem_univ w₁) h
            rw [hinner_w, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by
              rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hinner_eq]
  rw [hparsevalX]
  calc
    (Fintype.card (Fin m → Fin 4 → Bool) : ℝ) * ∑ T : Finset (Fin m × Fin 4), ‖c T‖ ^ 2
        ≤ (Fintype.card (Fin m → Fin 4 → Bool) : ℝ) *
            (((4 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m *
              ∑ y : (Fin m → Fin 4) × (Fin m → Bool), ‖u y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_cT (Nat.cast_nonneg _)
    _ = ((Fintype.card (Fin m → Fin 4 → Bool) : ℝ) * (2 : ℝ) ^ m * ((4 : ℝ) ^ d)⁻¹) *
          ∑ y : (Fin m → Fin 4) × (Fin m → Bool), ‖u y‖ ^ 2 := by ring

/-- Dual-rail encoding of `x : Fin m → Fin 4 → Bool` into `BitString n` (for `8 * m ≤ n`). -/
private def dualRailX {m n : ℕ} (x : Fin m → Fin 4 → Bool) : BitString n :=
  fun i =>
    if h : i.1 < 8 * m then
      let j : Fin m := ⟨i.1 / 8, by omega⟩
      let t : Fin 4 := ⟨(i.1 % 8) / 2, by omega⟩
      if i.1 % 2 = 0 then !(x j t) else x j t
    else false

/-- Dual-rail encoding of `(v, w) : (Fin m → Fin 4) × (Fin m → Bool)` into `BitString n`. -/
private def dualRailY {m n : ℕ} (y : (Fin m → Fin 4) × (Fin m → Bool)) : BitString n :=
  fun i =>
    if h : i.1 < 8 * m then
      let j : Fin m := ⟨i.1 / 8, by omega⟩
      let t : Fin 4 := ⟨(i.1 % 8) / 2, by omega⟩
      if t = y.1 j then
        if i.1 % 2 = 0 then y.2 j else !(y.2 j)
      else false
    else false

/-- `disjFunc (dualRailX x) (dualRailY y) = true` iff `pattern4 x y = 0`. -/
private theorem disjFunc_dualRail {m n : ℕ} (hmn : 8 * m ≤ n)
    (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y) = decide (pattern4 x y = 0) := by
  simp only [disjFunc, Cslib.Communication.disjointness]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    ext j
    have h0 := h ⟨8 * j.1 + 2 * (y.1 j).1, by omega⟩
    have h1 := h ⟨8 * j.1 + 2 * (y.1 j).1 + 1, by omega⟩
    have hdiv0 : (8 * j.1 + 2 * (y.1 j).1) / 8 = j.1 := by omega
    have hmod0 : (8 * j.1 + 2 * (y.1 j).1) % 8 / 2 = (y.1 j).1 := by omega
    have hpar0 : (8 * j.1 + 2 * (y.1 j).1) % 2 = 0 := by omega
    have hdiv1 : (8 * j.1 + 2 * (y.1 j).1 + 1) / 8 = j.1 := by omega
    have hmod1 : (8 * j.1 + 2 * (y.1 j).1 + 1) % 8 / 2 = (y.1 j).1 := by omega
    have hpar1 : (8 * j.1 + 2 * (y.1 j).1 + 1) % 2 = 1 := by omega
    have hlt0 : 8 * j.1 + 2 * (y.1 j).1 < 8 * m := by omega
    have hlt1 : 8 * j.1 + 2 * (y.1 j).1 + 1 < 8 * m := by omega
    simp only [dualRailX, dualRailY, hlt0, hlt1, ↓reduceDIte, hdiv0, hmod0, hpar0, hdiv1, hmod1,
      hpar1, Fin.eta, ite_true] at h0 h1
    change (x j (y.1 j) ^^ y.2 j) = false
    cases hx : x j (y.1 j) <;> cases hw : y.2 j <;> simp_all
  · intro h i
    by_cases hi : i.1 < 8 * m
    · simp only [dualRailX, dualRailY, hi, ↓reduceDIte]
      let j : Fin m := ⟨i.1 / 8, by omega⟩
      let t : Fin 4 := ⟨(i.1 % 8) / 2, by omega⟩
      have hj : (x j (y.1 j) ^^ y.2 j) = false := congrFun h j
      by_cases ht : t = y.1 j
      · have ht' : (⟨(i.1 % 8) / 2, by omega⟩ : Fin 4) = y.1 ⟨i.1 / 8, by omega⟩ := ht
        simp only [ht', ite_true]
        split_ifs <;> (cases hx : x j (y.1 j) <;> cases hw : y.2 j <;> simp_all [j])
      · have ht' : (⟨(i.1 % 8) / 2, by omega⟩ : Fin 4) ≠ y.1 ⟨i.1 / 8, by omega⟩ := ht
        simp [ht']
    · simp [dualRailX, dualRailY, hi]

/-- Explicit worst-case lower bound on `C*_{ε, worst}(Disj_n)` parameterized by `(c, d, m)`. -/
private theorem twoWay_disj_worst_explicit {n m c d : ℕ}
    (hc : 0 < c) (hd : 1 ≤ d) (hmn : 8 * m ≤ n) (hm : 1 + c * (d - 1) ^ 2 ≤ m)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hgap : 2 * ε < 2 / (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)))) :
    2 * (d : ℝ) +
      2 * Real.logb 2 (2 / (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ))) - 2 * ε) ≤
      twoWayStarWorstComplexity (disjFunc (n := n)) ε := by
  let γ := 2 / (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)))
  have hγ_sub : 0 < γ - 2 * ε := by linarith
  obtain ⟨hL1, hdeg, hcorr⟩ := dualOrFunc_properties hc hd hm
  let ψ := dualOrFunc c d m
  let X := Fin m → Fin 4 → Bool
  let Y := (Fin m → Fin 4) × (Fin m → Bool)
  let Ψ : Matrix X Y ℝ := fun x y => ψ (pattern4 x y)
  have hcardX : (Fintype.card X : ℝ) = (2 : ℝ) ^ (4 * m) := by
    simp [X, Fintype.card_bool, pow_mul]; norm_num
  have hcardY : (Fintype.card Y : ℝ) = (4 : ℝ) ^ m * (2 : ℝ) ^ m := by
    simp [Y, Fintype.card_prod, Fintype.card_bool]
  -- Each `z : BitString m` appears `(Fintype.card X * 4 ^ m)` times as `pattern4 x y`.
  have hfiber (g : BitString m → ℝ) :
      ∑ x : X, ∑ y : Y, g (pattern4 x y) =
        (Fintype.card X : ℝ) * (4 : ℝ) ^ m * ∑ z : BitString m, g z := by
    have hinner (x : X) (v : Fin m → Fin 4) :
        ∑ w : Fin m → Bool, g (pattern4 x (v, w)) = ∑ z : BitString m, g z := by
      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun w j => x j (v j) ^^ w j
          invFun := fun z j => x j (v j) ^^ z j
          left_inv := fun w => by funext j; dsimp only; cases x j (v j) <;> cases w j <;> rfl
          right_inv := fun z => by funext j; dsimp only; cases x j (v j) <;> cases z j <;> rfl }
      exact e.sum_comp g
    calc
      ∑ x : X, ∑ y : Y, g (pattern4 x y)
          = ∑ x : X, ∑ v : Fin m → Fin 4, ∑ w : Fin m → Bool, g (pattern4 x (v, w)) := by
            refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
      _ = ∑ _x : X, ∑ _v : Fin m → Fin 4, ∑ z : BitString m, g z := by
            simp_rw [hinner]
      _ = (Fintype.card X : ℝ) * (4 : ℝ) ^ m * ∑ z : BitString m, g z := by
            simp [Finset.sum_const, mul_assoc]
  refine le_twoWayStarWorstComplexity_of_forall ?_ fun P hP => ?_
  · exact ⟨(trivialSMPProtocol (disjFunc (n := n))).toOneWay.toTwoWay,
      fun x y => by
        rw [EntangledOneWayProtocol.toTwoWay_outputProb, EntangledSMPProtocol.toOneWay_outputProb]
        obtain ⟨S, hSc, hSp⟩ := trivialSMPProtocol_isCorrect (disjFunc (n := n)) hε0 le_rfl
        have hSuniv : S = Finset.univ := by
          have hcu : (Finset.univ : Finset (BitString n × BitString n)).card = 2 ^ (2 * n) := by
            simp [Fintype.card_prod, two_mul, pow_add]
          have hle : (2 ^ (2 * n) : ℕ) ≤ S.card := by
            have h1 : ((2 ^ (2 * n) : ℕ) : ℝ) ≤ (S.card : ℝ) := by simpa using hSc
            exact_mod_cast h1
          exact Finset.eq_univ_of_card S (le_antisymm (hcu ▸ Finset.card_le_univ S) hle |>.trans
            hcu.symm)
        exact hSp (x, y) (hSuniv ▸ Finset.mem_univ _)⟩
  · -- Apply `twoWay_testMatrix_bound` to `Ψ` with `B = √(|X| * 2^m * 4^(-d))`.
    let B := Real.sqrt ((Fintype.card X : ℝ) * (2 : ℝ) ^ m * ((4 : ℝ) ^ d)⁻¹)
    have hSpec (u : Y → ℂ) :
        ∑ x : X, ‖∑ y : Y, (Ψ x y : ℂ) * u y‖ ^ 2 ≤ B ^ 2 * ∑ y : Y, ‖u y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact patternMatrix_spectral_bound ψ hL1 hdeg u
    have hbound := twoWay_testMatrix_bound P (dualRailX (n := n)) (dualRailY (n := n))
      Ψ (Real.sqrt_nonneg _) hSpec
    -- Lower bound `|∑ x, ∑ y, Ψ x y * evalBias| ≥ |X| * 4^m * (γ - 2 ε)`.
    -- Note `disjFunc (dualRailX x) (dualRailY y) = !(decide (pattern4 x y ≠ 0))`.
    have hneg_corr :
        (Fintype.card X : ℝ) * (4 : ℝ) ^ m * (γ - 2 * ε) ≤
          -(∑ x : X, ∑ y : Y, Ψ x y *
            P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y)) := by
      have hpoint (x : X) (y : Y) :
          Ψ x y * signVal (decide (pattern4 x y ≠ 0)) - 2 * ε * |Ψ x y| ≤
            -(Ψ x y * P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y)) := by
        have hdisj := disjFunc_dualRail hmn x y
        have hbias := P.tree.signVal_mul_evalBias P.isDensity (dualRailX (n := n) x)
          (dualRailY (n := n) y) (disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y))
        have hge : 1 - 2 * ε ≤ signVal (disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y)) *
            P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y) := by
          have hp := hP (dualRailX (n := n) x) (dualRailY (n := n) y)
          rw [EntangledTwoWayProtocol.outputProb_eq] at hp
          linarith
        have hle1 : signVal (disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y)) *
            P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y) ≤ 1 := by
          have hp0 := P.tree.evalProb_nonneg P.isDensity.posSemidef (dualRailX (n := n) x)
            (dualRailY (n := n) y) false
          have hp1 := P.tree.evalProb_nonneg P.isDensity.posSemidef (dualRailX (n := n) x)
            (dualRailY (n := n) y) true
          have hsum := P.tree.evalProb_add P.state (dualRailX (n := n) x) (dualRailY (n := n) y)
          rw [P.isDensity.trace_eq_one, Complex.one_re] at hsum
          cases hfv : disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y)
          · rw [hfv] at hbias; linarith
          · rw [hfv] at hbias; linarith
        have hsign_flip : signVal (decide (pattern4 x y ≠ 0)) =
            -signVal (disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y)) := by
          rw [hdisj]
          by_cases h0 : pattern4 x y = 0 <;> simp [h0, signVal]
        set s := signVal (disjFunc (dualRailX (n := n) x) (dualRailY (n := n) y))
        set E := P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y)
        have hs2 : s * s = 1 := signVal_mul_self _
        have hdiff : |E - s| ≤ 2 * ε := by
          have h1 : s * (E - s) = s * E - 1 := by
            calc
              s * (E - s) = s * E - s * s := by ring
              _ = s * E - 1 := by rw [hs2]
          have h2 : |E - s| = |s * (E - s)| := by
            rw [abs_mul, abs_signVal, one_mul]
          rw [h2, h1, abs_of_nonpos (by linarith)]
          linarith
        have hmul_abs : |Ψ x y * (E - s)| ≤ 2 * ε * |Ψ x y| := by
          rw [abs_mul, mul_comm |Ψ x y|]
          exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        have hle_diff := (abs_le.mp hmul_abs).2
        rw [hsign_flip]
        linarith
      have hsum_le : ∑ x : X, ∑ y : Y,
          (Ψ x y * signVal (decide (pattern4 x y ≠ 0)) - 2 * ε * |Ψ x y|) ≤
          -(∑ x : X, ∑ y : Y, Ψ x y *
            P.tree.evalBias P.state (dualRailX (n := n) x) (dualRailY (n := n) y)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun y _ => hpoint x y
      have hlhs_eval : ∑ x : X, ∑ y : Y,
          (Ψ x y * signVal (decide (pattern4 x y ≠ 0)) - 2 * ε * |Ψ x y|) =
          (Fintype.card X : ℝ) * (4 : ℝ) ^ m *
            ((∑ z : BitString m, ψ z * signVal (decide (z ≠ 0))) - 2 * ε) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hfiber (fun z => ψ z * signVal (decide (z ≠ 0))), hfiber (fun z => |ψ z|), hL1, mul_one]
        ring
      rw [hlhs_eval] at hsum_le
      have hge1 : (Fintype.card X : ℝ) * (4 : ℝ) ^ m * (γ - 2 * ε) ≤
          (Fintype.card X : ℝ) * (4 : ℝ) ^ m *
            ((∑ z : BitString m, ψ z * signVal (decide (z ≠ 0))) - 2 * ε) := by
        gcongr
      exact hge1.trans hsum_le
    -- Combine `hneg_corr` and `hbound`.
    have hcomb : (Fintype.card X : ℝ) * (4 : ℝ) ^ m * (γ - 2 * ε) ≤
        Real.sqrt P.tree.treeFactor * B * Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y) :=
      hneg_corr.trans ((neg_le_abs _).trans hbound)
    have hB_mul : B * Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y) =
        (Fintype.card X : ℝ) * (4 : ℝ) ^ m * ((2 : ℝ) ^ d)⁻¹ := by
      dsimp only [B]
      rw [← Real.sqrt_mul (by positivity), hcardY]
      have h4d : ((4 : ℝ) ^ d)⁻¹ = (((2 : ℝ) ^ d)⁻¹) ^ 2 := by
        rw [inv_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
      have h2m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      have harg : (Fintype.card X : ℝ) * (2 : ℝ) ^ m * ((4 : ℝ) ^ d)⁻¹ *
          ((Fintype.card X : ℝ) * ((4 : ℝ) ^ m * (2 : ℝ) ^ m)) =
          ((Fintype.card X : ℝ) * (4 : ℝ) ^ m * ((2 : ℝ) ^ d)⁻¹) ^ 2 := by
        rw [h4d]
        calc
          (Fintype.card X : ℝ) * (2 : ℝ) ^ m * (((2 : ℝ) ^ d)⁻¹) ^ 2 *
              ((Fintype.card X : ℝ) * ((4 : ℝ) ^ m * (2 : ℝ) ^ m))
              = (Fintype.card X : ℝ) ^ 2 * ((4 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) *
                  (((2 : ℝ) ^ d)⁻¹) ^ 2 := by ring
          _ = (Fintype.card X : ℝ) ^ 2 * ((4 : ℝ) ^ m * (4 : ℝ) ^ m) * (((2 : ℝ) ^ d)⁻¹) ^ 2 := by
                rw [h2m]
          _ = ((Fintype.card X : ℝ) * (4 : ℝ) ^ m * ((2 : ℝ) ^ d)⁻¹) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [mul_assoc (Real.sqrt _), hB_mul] at hcomb
    have hX4_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (4 : ℝ) ^ m := by
      rw [hcardX]; positivity
    have hcancel : γ - 2 * ε ≤ Real.sqrt P.tree.treeFactor * ((2 : ℝ) ^ d)⁻¹ := by
      nlinarith
    have hmul2d : (γ - 2 * ε) * (2 : ℝ) ^ d ≤ Real.sqrt P.tree.treeFactor := by
      have h1 := mul_le_mul_of_nonneg_right hcancel (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
      rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
    have hsq : (γ - 2 * ε) ^ 2 * (2 : ℝ) ^ (2 * d) ≤ P.tree.treeFactor := by
      have h1 := mul_self_le_mul_self (by positivity) hmul2d
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h1
      have hlhs : ((γ - 2 * ε) * (2 : ℝ) ^ d) * ((γ - 2 * ε) * (2 : ℝ) ^ d) =
          (γ - 2 * ε) ^ 2 * (2 : ℝ) ^ (2 * d) := by
        rw [two_mul d, pow_add]; ring
      rwa [hlhs] at h1
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hsq
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlog
    rw [EntangledTwoWayProtocol.cost_eq]
    push_cast at hlog ⊢
    linarith

/-- **Razborov (2003) worst-case disjointness lower bound** (Section 5.2, L1158):
for every `ε ∈ [0, 1/2)`, there exist constants `C > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
`C * √n ≤ C*_{ε, worst}(Disj_n)`. Proved unconditionally under standard Lean axioms. -/
theorem razborov_disj_worst_lower_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀,
      C * Real.sqrt n ≤ twoWayStarWorstComplexity (disjFunc (n := n)) ε := by
  -- Choose `c ≥ 1` large enough that `γ = 2 / (1 + exp(2/c)(1 + 4/c)) > 2 ε`.
  have h12ε : 0 < 1 - 2 * ε := by linarith
  -- As `c → ∞`, `exp(2/c) * (1 + 4/c) → 1`, so pick `c` concretely!
  -- Using `exp(x) ≤ 1 + 2 x` for `x ∈ [0, 1]`, for `c ≥ 2`:
  -- `exp(2/c)(1 + 4/c) ≤ (1 + 4/c)(1 + 4/c) = 1 + 8/c + 16/c² ≤ 1 + 16/c`.
  -- So `2 / (1 + (1 + 16/c)) = 1 / (1 + 8/c) > 2 ε ↔ 1 > 2 ε + 16 ε / c ↔ 16 ε / c < 1 - 2 ε`.
  let c : ℕ := max 2 (Nat.ceil (16 / (1 - 2 * ε)) + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by omega
  have hc_gt : 16 / (1 - 2 * ε) < (c : ℝ) := by
    have h1 : (Nat.ceil (16 / (1 - 2 * ε)) : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (16 / (1 - 2 * ε)) + 1)
    linarith [Nat.le_ceil (16 / (1 - 2 * ε))]
  have hexp_le : Real.exp (2 / (c : ℝ)) ≤ 1 + 4 / (c : ℝ) := by
    -- For `0 ≤ x ≤ 1`, `exp x ≤ 1 + 2 x` (from `1 - x ≤ exp (-x)`? Wait: `(1 - x) exp x ≤ 1`?
    -- Actually for `0 ≤ x ≤ 1/2`: `exp x ≤ 1 / (1 - x) ≤ 1 + 2 x`!
    -- Even better: require `4 ≤ c` so `x = 2/c ≤ 1/2`! Let's check: with `c ≥ 4`?
    -- Actually for `x = 2/c ≤ 1`: `exp(2/c) = (exp(1/c))^2 ≤ (1 / (1 - 1/c))^2`!
    -- Check for `c ≥ 2`: `x = 1/c ≤ 1/2`, `1 - x ≥ 1/2`, `exp(x) ≤ (1 - x)⁻¹`, so
    -- `exp(2/c) = (exp(1/c))^2 ≤ (1 - 1/c)⁻²`. Wait: at `c = 2`, `exp(1) ≈ 2.718 ≤ 3 = 1 + 4/2`,
    -- and `(1 - 1/2)⁻² = 4`. Better: just take `c ≥ 4`!
    -- Wait: let's check `16 / (1 - 2ε) ≥ 16` ALWAYS since `1 - 2ε ≤ 1`!
    have h12ε_le1 : 1 - 2 * ε ≤ 1 := by linarith
    have hc16 : (16 : ℝ) < (c : ℝ) := by
      have : (16 : ℝ) ≤ 16 / (1 - 2 * ε) := by
        rw [le_div_iff₀ h12ε]; linarith
      linarith
    have hx_le : 2 / (c : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1mx_pos : 0 < 1 - 2 / (c : ℝ) := by linarith
    have hexp_inv : Real.exp (2 / (c : ℝ)) ≤ (1 - 2 / (c : ℝ))⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) h1mx_pos, ← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(2 / (c : ℝ)))]
    refine hexp_inv.trans ?_
    rw [inv_le_comm₀ h1mx_pos (by positivity)]
    have hmul : (1 + 4 / (c : ℝ)) * (1 - 2 / (c : ℝ)) = 1 + 2 / (c : ℝ) - 8 / (c : ℝ) ^ 2 := by
      field_simp [(by positivity : (c : ℝ) ≠ 0)]; ring
    have hge1 : 1 ≤ (1 + 4 / (c : ℝ)) * (1 - 2 / (c : ℝ)) := by
      rw [hmul]
      have h8 : 8 / (c : ℝ) ^ 2 ≤ 2 / (c : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    rwa [inv_le_iff_one_le_mul₀' (by positivity)]
  have h12ε_le1 : 1 - 2 * ε ≤ 1 := by linarith
  have hc16 : (16 : ℝ) < (c : ℝ) := by
    have : (16 : ℝ) ≤ 16 / (1 - 2 * ε) := by rw [le_div_iff₀ h12ε]; linarith
    linarith
  have hprod_le : Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)) ≤ 1 + 16 / (c : ℝ) := by
    have h1 : Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)) ≤
        (1 + 4 / (c : ℝ)) * (1 + 4 / (c : ℝ)) :=
      mul_le_mul_of_nonneg_right hexp_le (by positivity)
    refine h1.trans ?_
    have hexp : (1 + 4 / (c : ℝ)) * (1 + 4 / (c : ℝ)) = 1 + 8 / (c : ℝ) + 16 / (c : ℝ) ^ 2 := by
      field_simp [(by positivity : (c : ℝ) ≠ 0)]; ring
    rw [hexp]
    have h16c : 16 / (c : ℝ) ^ 2 ≤ 8 / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h88 : 8 / (c : ℝ) + 8 / (c : ℝ) = 16 / (c : ℝ) := by ring
    linarith
  let γ := 2 / (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)))
  have hgap : 2 * ε < γ := by
    have hden_pos : 0 < 1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)) := by positivity
    have hγ_ge : 2 / (2 + 16 / (c : ℝ)) ≤ γ := by
      dsimp only [γ]
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
    have hlt : 2 * ε < 2 / (2 + 16 / (c : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h16ε : 16 * (2 * ε) / (c : ℝ) < 2 * (1 - 2 * ε) := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_left hc_gt h12ε
        rw [mul_div_cancel₀ _ h12ε.ne'] at hmul
        nlinarith
      have heq : 2 * ε * (2 + 16 / (c : ℝ)) = 4 * ε + 16 * (2 * ε) / (c : ℝ) := by ring
      rw [heq]; linarith
    exact lt_of_lt_of_le hlt hγ_ge
  let K : ℝ := -2 * Real.logb 2 (γ - 2 * ε)
  let C : ℝ := 1 / Real.sqrt (32 * (c : ℝ))
  have hC_pos : 0 < C := by positivity
  -- Pick `N₀` large enough that `2 d - K ≥ C √n` whenever `n ≥ N₀`.
  let N₀ : ℕ := max (64 * c) (Nat.ceil ((max K 0 + 4) ^ 2 * (32 * (c : ℝ))) + 1)
  refine ⟨C, N₀, hC_pos, fun n hn => ?_⟩
  let m : ℕ := n / 8
  have hm_ge : 8 * c ≤ m := by
    have hn1 : 64 * c ≤ n := (le_max_left _ _).trans hn
    omega
  have hm_ge2 : 2 ≤ m := by omega
  let d : ℕ := Nat.sqrt ((m - 1) / c) + 1
  have hd1 : 1 ≤ d := Nat.succ_pos _
  have hmn : 8 * m ≤ n := Nat.mul_div_le n 8
  have hm_cond : 1 + c * (d - 1) ^ 2 ≤ m := by
    have hd_sub : d - 1 = Nat.sqrt ((m - 1) / c) := Nat.add_sub_cancel _ 1
    rw [hd_sub]
    have hsq : Nat.sqrt ((m - 1) / c) ^ 2 ≤ (m - 1) / c := by
      simpa [sq] using Nat.sqrt_le ((m - 1) / c)
    have hmul : c * Nat.sqrt ((m - 1) / c) ^ 2 ≤ m - 1 :=
      (Nat.mul_le_mul_left c hsq).trans (Nat.mul_div_le (m - 1) c)
    omega
  have hmain := twoWay_disj_worst_explicit hc_pos hd1 hmn hm_cond hε0 hgap
  -- Lower bound `d` in terms of `√n`: `(d : ℝ) ≥ √((m - 1) / c)` and `m - 1 ≥ n / 16`.
  have hd_ge : Real.sqrt ((n : ℝ) / (16 * (c : ℝ))) ≤ (d : ℝ) := by
    have hn_ge : 64 * c ≤ n := (le_max_left _ _).trans hn
    have hnat_gt : (m - 1) / c < d ^ 2 := by
      have h := Nat.lt_succ_sqrt ((m - 1) / c)
      simpa [d, sq] using h
    have hn_le : n ≤ 16 * c * d ^ 2 := by
      have h1 : (m - 1) < c * d ^ 2 := by
        have hdiv : (c * d ^ 2) / c = d ^ 2 := Nat.mul_div_right _ hc_pos
        by_contra hge
        push Not at hge
        have hle : d ^ 2 ≤ (m - 1) / c := by
          rw [← hdiv]
          exact Nat.div_le_div_right hge
        omega
      have h2 : n ≤ 16 * (m - 1) := by omega
      have h3 : 16 * (m - 1) ≤ 16 * (c * d ^ 2) := Nat.mul_le_mul_left 16 h1.le
      linarith
    have hreal : (n : ℝ) / (16 * (c : ℝ)) ≤ (d : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (n : ℝ) ≤ (16 * (c : ℝ)) * (d : ℝ) ^ 2 := by exact_mod_cast hn_le
      linarith
    calc
      Real.sqrt ((n : ℝ) / (16 * (c : ℝ))) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hreal
      _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
  -- Show `C √n ≤ 2 d - K`.
  -- Notice `2 * √(n / (16 c)) = √(n / (4 c)) = √(8) * C * √n ≥ 2 * C * √n`!
  have h2d_ge : 2 * C * Real.sqrt n ≤ 2 * (d : ℝ) := by
    have h1 : C * Real.sqrt n ≤ (d : ℝ) := by
      refine le_trans ?_ hd_ge
      dsimp only [C]
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    linarith
  have hC_ge_K : K ≤ C * Real.sqrt n := by
    have hn2 : (Nat.ceil ((max K 0 + 4) ^ 2 * (32 * (c : ℝ))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hn
    have hsq_le : (max K 0 + 4) ^ 2 * (32 * (c : ℝ)) ≤ (n : ℝ) := by
      linarith [Nat.le_ceil ((max K 0 + 4) ^ 2 * (32 * (c : ℝ)))]
    have hdiv_le : (max K 0 + 4) ^ 2 ≤ (n : ℝ) / (32 * (c : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; exact hsq_le
    have hsqrt_le : max K 0 + 4 ≤ C * Real.sqrt n := by
      have h1 := Real.sqrt_le_sqrt hdiv_le
      rw [Real.sqrt_sq (by positivity [le_max_right K 0])] at h1
      dsimp only [C]
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), inv_mul_eq_div]
      exact h1
    linarith [le_max_left K 0]
  have hgoal : C * Real.sqrt n ≤ 2 * (d : ℝ) + 2 * Real.logb 2 (γ - 2 * ε) := by
    dsimp only [K] at hC_ge_K
    linarith
  exact hgoal.trans hmain

end SherstovPatternMatrix

end Papers.arxiv_2402_18648
