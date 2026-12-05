module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.DownClosedGrid
public import Papers.arxiv_2405_10277.InputReduction
public import Papers.arxiv_2405_10277.SourceCounting
public import Papers.arxiv_2405_10277.AffineComposition
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Low-Degree Dispersers

Formalizes Section 6 of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`):

* `uniform_eval_restrict_of_hilbertFunc_eq_card`: when `h_S(d, 𝔽_2) = |S|`, restricting a
  uniformly random polynomial in `F2Poly n d` to `S` yields the uniform distribution on `S → 𝔽_2`.
* `prob_eval_eq_fun_le` (Theorem 6.1, `thm:pr-nonconst`): for nonempty `S ⊆ 𝔽_2^n` and
  `f : S → 𝔽_2`, `Pr[p|_S = f] ≤ 2^{-h_S(d, 𝔽_2)} ≤ 2^{-\binom{\lfloor \log_2 |S| \rfloor}{\le d}}`.
* `prob_isDisperser_ge` (Corollary 6.2, `cor:disp` / `thm:cor-disp-small`): a random degree-`d`
  polynomial disperses a family `𝒳` of min-entropy-`≥ k` sources with probability at least
  `1 - |𝒳| · 2^{1 - \binom{k}{\le d}}`.
* `exists_disperser_localSources` and `exists_disperser_decisionForestSources` (Corollary 6.3,
  `cor:localdisperser`): low-degree dispersers for `ℓ`-local and depth-`ℓ` decision forest sources.
* `exists_disperser_degreeSources` and `exists_disperser_degreeSources_sqrt` (Theorem 6.5,
  `thm:dispPolys`): low-degree dispersers for degree-`ℓ` polynomial sources.
* `exists_disperser_acPlusCircuitSources` (Theorem 6.6, `thm:dispCkts`): low-degree dispersers for
  `n^ℓ`-size `AC[⊕]` circuit sources.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

/-! ### Elementary Binomial & Support-Size Helpers -/

section Helpers

/-- Monotonicity of `chooseLe k d` in `k`. -/
theorem chooseLe_mono_left {k₁ k₂ d : ℕ} (h : k₁ ≤ k₂) : chooseLe k₁ d ≤ chooseLe k₂ d := by
  rw [chooseLe_eq_sum, chooseLe_eq_sum]
  exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j h

/-- Elementary factorial-ratio bound `k^d ≤ C(k, d) * d^d` for `d ≤ k`. -/
theorem pow_le_choose_mul_pow {k d : ℕ} (hdk : d ≤ k) :
    k ^ d ≤ Nat.choose k d * d ^ d := by
  have hterm : ∀ j ∈ Finset.range d, k * (d - j) ≤ (k - j) * d := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    have h1 : k * d - k * j ≤ k * d - d * j :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right j hdk) (k * d)
    simpa [Nat.mul_sub, Nat.sub_mul, mul_comm d j] using h1
  have hprod : ∏ j ∈ Finset.range d, (k * (d - j)) ≤ ∏ j ∈ Finset.range d, ((k - j) * d) :=
    Finset.prod_le_prod hterm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hprod
  have hdesc : ∀ m : ℕ, ∏ j ∈ Finset.range d, (m - j) = m.descFactorial d := by
    intro m
    clear hprod hterm hdk k
    induction d with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  rw [hdesc d, hdesc k, Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hfac : 0 < d.factorial := Nat.factorial_pos d
  have hprod' : k ^ d * d.factorial ≤ (Nat.choose k d * d ^ d) * d.factorial := by
    calc k ^ d * d.factorial
        ≤ d.factorial * Nat.choose k d * d ^ d := hprod
      _ = (Nat.choose k d * d ^ d) * d.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hprod' hfac

/-- Real form of `pow_le_choose_mul_pow`: `(k / d)^d ≤ C(k, d)` for `1 ≤ d ≤ k`. -/
theorem div_pow_le_choose {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    ((k : ℝ) / d) ^ d ≤ (Nat.choose k d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ d := by positivity
  rw [div_pow, div_le_iff₀ hd_pos]
  exact_mod_cast pow_le_choose_mul_pow hdk

/-- For `d ≥ 1`, `C(k, d) + 1 ≤ chooseLe k d`. -/
theorem choose_add_one_le_chooseLe {k d : ℕ} (hd : 1 ≤ d) :
    Nat.choose k d + 1 ≤ chooseLe k d := by
  rw [chooseLe_eq_sum]
  have hsub : ({0, d} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ d := by omega
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => Nat.choose k i)
  rw [Finset.sum_pair hne, Nat.choose_zero_right, add_comm] at hle
  exact hle

/-- For `d ≥ 2` and `k ≥ 2`, `C(k, d) + 2 ≤ chooseLe k d`. -/
theorem choose_add_two_le_chooseLe {k d : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.choose k d + 2 ≤ chooseLe k d := by
  rw [chooseLe_eq_sum]
  have hsub : ({0, 1, d} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => Nat.choose k i)
  have h01 : (0 : ℕ) ∉ ({1, d} : Finset ℕ) := by simp; omega
  have h1d : (1 : ℕ) ≠ d := by omega
  rw [Finset.sum_insert h01, Finset.sum_pair h1d, Nat.choose_zero_right,
    Nat.choose_one_right] at hle
  omega

/-- Elementary upper bound `chooseLe m ℓ ≤ m ^ ℓ + 1` for `m ≥ 2` and `ℓ ≥ 1`. -/
theorem chooseLe_le_pow_add_one {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) :
    chooseLe m ℓ ≤ m ^ ℓ + 1 := by
  have hsum : ∀ t : ℕ, 1 ≤ t → ∑ i ∈ Finset.Icc 1 t, Nat.choose m i ≤ m ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
        have hih := ih htpos
        have hchoose : 2 * Nat.choose m (t + 1) ≤ m ^ (t + 1) := by
          have hdesc := Nat.descFactorial_eq_factorial_mul_choose m (t + 1)
          have hfac : 2 ≤ (t + 1).factorial := by
            calc 2 = Nat.factorial 2 := by decide
              _ ≤ (t + 1).factorial := Nat.factorial_le (by omega)
          have hdesc_le : m.descFactorial (t + 1) ≤ m ^ (t + 1) :=
            Nat.descFactorial_le_pow m (t + 1)
          calc 2 * Nat.choose m (t + 1)
              ≤ (t + 1).factorial * Nat.choose m (t + 1) := Nat.mul_le_mul_right _ hfac
            _ = m.descFactorial (t + 1) := hdesc.symm
            _ ≤ m ^ (t + 1) := hdesc_le
        have hpow : 2 * m ^ t ≤ m ^ (t + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hm
        omega
  have hsplit : chooseLe m ℓ = 1 + ∑ i ∈ Finset.Icc 1 ℓ, Nat.choose m i := by
    rw [chooseLe_eq_sum, Finset.range_eq_Ico]
    have h1 : Finset.Ico 0 (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.choose_zero_right]
  rw [hsplit]
  have := hsum ℓ hℓ
  omega

/-- Every distribution `X` over `𝔽_2^n` with `H_∞(X) ≥ k` has support of size at least `2^k`. -/
theorem card_support_ge_two_pow_of_le_minEntropy {n k : ℕ} {X : PMF (Fin n → ZMod 2)}
    (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    2 ^ k ≤ X.support.ncard := by
  classical
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => x ∈ X.support
  have hnc : X.support.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext x; simp [S]
  rw [hnc]
  have hpoint : ∀ x : Fin n → ZMod 2, (X x).toReal ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    (Cslib.Probability.PMF.le_minEntropy_iff X).mp hH
  have hsum1 : ∑ x ∈ S, (X x).toReal = 1 := by
    have htot : ∑ x : Fin n → ZMod 2, (X x).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have hx0 : X x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (PMF.mem_support_iff X x).mpr hne⟩)
    simp [hx0]
  have hle : (1 : ℝ) ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
    calc (1 : ℝ) = ∑ x ∈ S, (X x).toReal := hsum1.symm
      _ ≤ ∑ _x ∈ S, (2 : ℝ) ^ (-(k : ℝ)) := Finset.sum_le_sum fun x _ => hpoint x
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (2 : ℝ) ^ k ≤ (S.card : ℝ) := by
    have hinv : (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ k = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ k = 1 * (2 : ℝ) ^ k := (one_mul _).symm
      _ ≤ ((S.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hle hpow_pos.le
      _ = (S.card : ℝ) := by rw [mul_assoc, hinv, mul_one]
  exact_mod_cast hmul

/-- Dispersing is monotone in the support of the source. -/
theorem isDisperserFor_of_support_subset {n : ℕ} {disp : (Fin n → ZMod 2) → ZMod 2}
    {X Y : PMF (Fin n → ZMod 2)} (hsub : X.support ⊆ Y.support)
    (hX : IsDisperserFor disp X) : IsDisperserFor disp Y := by
  rw [isDisperserFor_iff] at hX ⊢
  rw [PMF.support_map] at hX ⊢
  exact Set.univ_subset_iff.mp (hX ▸ Set.image_mono hsub)

end Helpers

/-! ### Restriction of Random Low-Degree Polynomials (`thm:pr-nonconst`) -/

section PolyRestriction

/-- Linear evaluation map `F2Poly n d →ₗ[ZMod 2] (S → ZMod 2)`. -/
private def f2PolyEvalLinearMap {n : ℕ} (S : Set (Fin n → ZMod 2)) (d : ℕ) :
    F2Poly n d →ₗ[ZMod 2] (S → ZMod 2) where
  toFun p x := MvPolynomial.eval x.1 p.1
  map_add' p q := funext fun x => by simp
  map_smul' c p := funext fun x => by simp

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · exact (by decide : (0 : ZMod 2) = 1 + 1)
  · rfl
  · exact absurd rfl h

private theorem card_eq_two_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  rw [Fintype.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

private theorem range_f2PolyEvalLinearMap {n : ℕ} (S : Set (Fin n → ZMod 2)) (d : ℕ) :
    LinearMap.range (f2PolyEvalLinearMap S d) = evalRestrict S d := by
  ext g
  simp only [LinearMap.mem_range, mem_evalRestrict]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, eval_fqPoly_totalDegree_le p, funext fun x => ?_⟩
    rw [restrictEvalLinearMap_apply]; rfl
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp⟩ := exists_f2Poly_eval_eq q hq
    refine ⟨p, funext fun x => ?_⟩
    rw [restrictEvalLinearMap_apply]
    exact hp x.1

private theorem card_f2Poly_eq_two_pow_hilbertFunc_mul_ker {n d : ℕ}
    (S : Finset (Fin n → ZMod 2)) :
    Fintype.card (F2Poly n d) =
      2 ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d *
        Nat.card (LinearMap.ker (f2PolyEvalLinearMap (S : Set (Fin n → ZMod 2)) d)) := by
  classical
  let ev := f2PolyEvalLinearMap (S : Set (Fin n → ZMod 2)) d
  have hprod := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ev)
  simp only [Nat.card_eq_fintype_card] at hprod
  have hquot : Fintype.card (F2Poly n d ⧸ LinearMap.ker ev) =
      Fintype.card (evalRestrict (S : Set (Fin n → ZMod 2)) d) := by
    rw [Fintype.card_congr (LinearMap.quotKerEquivRange ev).toEquiv,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, range_f2PolyEvalLinearMap]
  have hrange : Fintype.card (evalRestrict (S : Set (Fin n → ZMod 2)) d) =
      2 ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d := by
    rw [card_eq_two_pow_finrank, hilbertFunc_eq_finrank]
  rw [Nat.card_eq_fintype_card, hprod, hquot, hrange, mul_comm]

/-- When a subset `S ⊆ 𝔽_2^n` has full Hilbert dimension `h_S(d, 𝔽_2) = |S|`, the restriction of a
uniformly random polynomial in `F2Poly n d` to `S` is uniformly distributed on `S → 𝔽_2`. -/
theorem uniform_eval_restrict_of_hilbertFunc_eq_card {n d : ℕ}
    (S : Finset (Fin n → ZMod 2))
    (hfull : hilbertFunc (S : Set (Fin n → ZMod 2)) d = S.card) :
    (Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).map
        (fun p (x : S) => MvPolynomial.eval x.1 p.1) =
      Cslib.Probability.PMF.uniformOfFintype (S → ZMod 2) := by
  classical
  let ev := f2PolyEvalLinearMap (S : Set (Fin n → ZMod 2)) d
  have hsurj : Function.Surjective ev := by
    have hcard_range : Fintype.card (LinearMap.range ev) = Fintype.card (S → ZMod 2) := by
      have h1 : Fintype.card (LinearMap.range ev) =
          Fintype.card (evalRestrict (S : Set (Fin n → ZMod 2)) d) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, range_f2PolyEvalLinearMap]
      rw [h1, card_eq_two_pow_finrank, ← hilbertFunc_eq_finrank, hfull, Fintype.card_fun,
        Fintype.card_coe, ZMod.card]
    have htop : LinearMap.range ev = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [card_eq_two_pow_finrank, card_eq_two_pow_finrank] at hcard_range
        exact Nat.pow_right_injective (by decide : 1 < 2) hcard_range)
    exact LinearMap.range_eq_top.mp htop
  ext f
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, eq_comm (a := f)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨p₀, hp₀⟩ := hsurj f
  have hfiber : (Finset.univ.filter fun p : F2Poly n d =>
        (fun x : S => MvPolynomial.eval x.1 p.1) = f).card =
      Fintype.card (LinearMap.ker ev) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun p => ⟨p.1 - p₀, by
          rw [LinearMap.mem_ker, map_sub, hp₀]
          have : ev p.1 = f := (Finset.mem_filter.mp p.2).2
          rw [this, sub_self]⟩
        invFun := fun k => ⟨k.1 + p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : ev (k.1 + p₀) = f := by
            rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hp₀]
          exact this⟩⟩
        left_inv := fun p => Subtype.ext (by simp)
        right_inv := fun k => Subtype.ext (by simp) }
  have htot := card_f2Poly_eq_two_pow_hilbertFunc_mul_ker (d := d) S
  rw [Nat.card_eq_fintype_card] at htot
  have hker_pos : 0 < Fintype.card (LinearMap.ker ev) := Fintype.card_pos
  have hcard_fun : Fintype.card (S → ZMod 2) = 2 ^ S.card := by
    simp [ZMod.card]
  rw [hfiber, htot, hfull, ← hcard_fun, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((Fintype.card (S → ZMod 2) : ENNReal)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hker_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul]

/-- **Theorem 6.1 (`thm:pr-nonconst`)**: for `n, d ≥ 1`, any nonempty `S ⊆ 𝔽_2^n`, and any
`f : S → 𝔽_2`, a uniformly random polynomial `p ∈ F2Poly n d` agrees with `f` on `S` with
probability at most `2^{-h_S(d, 𝔽_2)} ≤ 2^{-\binom{\lfloor \log_2 |S| \rfloor}{\le d}}`. -/
theorem prob_eval_eq_fun_le {n d : ℕ} (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty)
    (f : S → ZMod 2) :
    ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
        {p : F2Poly n d | ∀ x : S, MvPolynomial.eval x.1 p.1 = f x}).toReal ≤
      (2 : ℝ) ^ (-(hilbertFunc (S : Set (Fin n → ZMod 2)) d : ℤ)) ∧
    (2 : ℝ) ^ (-(hilbertFunc (S : Set (Fin n → ZMod 2)) d : ℤ)) ≤
      (2 : ℝ) ^ (-(chooseLe (Nat.log 2 S.card) d : ℤ)) := by
  classical
  let ev := f2PolyEvalLinearMap (S : Set (Fin n → ZMod 2)) d
  constructor
  · rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    let fib : Finset (F2Poly n d) :=
      Finset.univ.filter fun p => ∀ x : S, MvPolynomial.eval x.1 p.1 = f x
    have hfib_le : fib.card ≤ Fintype.card (LinearMap.ker ev) := by
      rcases fib.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · simp [hemp]
      · have hp₀' : ev p₀ = f := funext (Finset.mem_filter.mp hp₀).2
        refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (LinearMap.ker ev)))
          (fun p => if hp : p ∈ fib then
            ⟨p - p₀, by
              rw [LinearMap.mem_ker, map_sub, hp₀']
              have : ev p = f := funext (Finset.mem_filter.mp hp).2
              rw [this, sub_self]⟩
          else 0) ?_ ?_).trans_eq Finset.card_univ
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          have hp₁' : p₁ ∈ fib := Finset.mem_coe.mp hp₁
          have hp₂' : p₂ ∈ fib := Finset.mem_coe.mp hp₂
          simp only [hp₁', hp₂', ↓reduceDIte] at h
          have hsub : p₁ - p₀ = p₂ - p₀ := congrArg Subtype.val h
          exact sub_left_injective hsub
    have htot := card_f2Poly_eq_two_pow_hilbertFunc_mul_ker (d := d) S
    rw [Nat.card_eq_fintype_card] at htot
    have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker ev) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d := by positivity
    have hfilt_eq : (Finset.univ.filter fun p : F2Poly n d =>
        p ∈ {p : F2Poly n d | ∀ x : S, MvPolynomial.eval x.1 p.1 = f x}) = fib := rfl
    rw [hfilt_eq, htot]
    push_cast
    calc (fib.card : ℝ) /
          ((2 : ℝ) ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d *
            (Fintype.card (LinearMap.ker ev) : ℝ))
        ≤ (Fintype.card (LinearMap.ker ev) : ℝ) /
          ((2 : ℝ) ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d *
            (Fintype.card (LinearMap.ker ev) : ℝ)) := by
          gcongr
      _ = ((2 : ℝ) ^ hilbertFunc (S : Set (Fin n → ZMod 2)) d)⁻¹ := by
          field_simp [hker_pos.ne', hpow_pos.ne']
      _ = (2 : ℝ) ^ (-(hilbertFunc (S : Set (Fin n → ZMod 2)) d : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
  · refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hle := hilbertFunc_f2_ge_chooseLe (d := d) hS
    omega

end PolyRestriction

/-! ### Corollary 6.2 (`cor:disp`) and Corollary 6.3 (`cor:localdisperser`) -/

section SmallFamilies

/-- **Corollary 6.2 (`cor:disp` / `thm:cor-disp-small`)**: for `n, d, k ≥ 1` and a finite family
`𝒳` of distributions of min-entropy at least `k` over `𝔽_2^n`, a uniformly random polynomial
`p ∈ F2Poly n d` is a disperser for `𝒳` with probability at least
`1 - |𝒳| · 2^{1 - \binom{k}{\le d}}`. -/
theorem prob_isDisperser_ge {n d k : ℕ}
    (𝒳 : Finset (PMF (Fin n → ZMod 2)))
    (h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    1 - (𝒳.card : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
        {p : F2Poly n d |
          IsDisperser (fun x => MvPolynomial.eval x p.1) (𝒳 : Set _) k}).toReal := by
  classical
  let μ := Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)
  let Good : Set (F2Poly n d) :=
    {p | IsDisperser (fun x => MvPolynomial.eval x p.1) (𝒳 : Set _) k}
  let Bad : Finset (F2Poly n d) := Finset.univ.filter fun p => p ∉ Good
  let BadX (X : PMF (Fin n → ZMod 2)) : Finset (F2Poly n d) :=
    Finset.univ.filter fun p => ¬ IsDisperserFor (fun x => MvPolynomial.eval x p.1) X
  have hbad_sub : Bad ⊆ 𝒳.biUnion BadX := by
    intro p hp
    have hnot := (Finset.mem_filter.mp hp).2
    simp only [Good, Set.mem_ofPred_eq, isDisperser_iff, Finset.mem_coe] at hnot
    push Not at hnot
    obtain ⟨X, hXmem, _, hXbad⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨X, hXmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXbad⟩⟩
  have hbadX_prob : ∀ X ∈ 𝒳,
      (BadX X |>.card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := by
    intro X hX
    let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => x ∈ X.support
    have hS_card : 2 ^ k ≤ S.card := by
      have hnc : X.support.ncard = S.card := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1; ext x; simp [S]
      exact hnc ▸ card_support_ge_two_pow_of_le_minEntropy (h𝒳 X hX)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) hS_card)
    have hk_log : k ≤ Nat.log 2 S.card :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hS_ne.card_pos.ne').mpr hS_card
    have hchoose_le : chooseLe k d ≤ chooseLe (Nat.log 2 S.card) d := chooseLe_mono_left hk_log
    let E (b : ZMod 2) : Finset (F2Poly n d) :=
      Finset.univ.filter fun p => ∀ x : S, MvPolynomial.eval x.1 p.1 = b
    have hsub_pair : BadX X ⊆ E 0 ∪ E 1 := by
      intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      rw [isDisperserFor_iff, PMF.support_map] at hnot
      have hex : ∃ b : ZMod 2, b ∉ (fun x => MvPolynomial.eval x p.1) '' X.support := by
        by_contra hall
        push Not at hall
        apply hnot
        ext b
        exact ⟨fun _ => Set.mem_univ b, fun _ => hall b⟩
      obtain ⟨b, hb⟩ := hex
      have hother : ∀ x : S, MvPolynomial.eval x.1 p.1 = b + 1 := by
        intro x
        have hxS : x.1 ∈ X.support := (Finset.mem_filter.mp x.2).2
        have hne : MvPolynomial.eval x.1 p.1 ≠ b := fun heq => hb ⟨x.1, hxS, heq⟩
        exact zmod2_eq_add_one_of_ne hne
      fin_cases b
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother⟩)
    have hEb (b : ZMod 2) :
        ((E b).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) ≤ (2 : ℝ) ^ (-(chooseLe k d : ℤ)) := by
      have hprob := prob_eval_eq_fun_le (d := d) S hS_ne (fun _ => b)
      have htrans := hprob.1.trans hprob.2
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at htrans
      have hfilt : (Finset.univ.filter fun p : F2Poly n d =>
          p ∈ {p : F2Poly n d | ∀ x : S, MvPolynomial.eval x.1 p.1 = b}) = E b := rfl
      rw [hfilt] at htrans
      exact htrans.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    have hcard_pos : (0 : ℝ) < (Fintype.card (F2Poly n d) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le : (BadX X).card ≤ (E 0).card + (E 1).card :=
      (Finset.card_le_card hsub_pair).trans (Finset.card_union_le _ _)
    calc ((BadX X).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ)
        ≤ (((E 0).card : ℝ) + ((E 1).card : ℝ)) / (Fintype.card (F2Poly n d) : ℝ) := by
          gcongr
          exact_mod_cast hcard_le
      _ = ((E 0).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) +
          ((E 1).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) := add_div _ _ _
      _ ≤ (2 : ℝ) ^ (-(chooseLe k d : ℤ)) + (2 : ℝ) ^ (-(chooseLe k d : ℤ)) :=
          add_le_add (hEb 0) (hEb 1)
      _ = (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := by
          rw [← two_mul, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg,
            div_eq_mul_inv]
  have hbad_prob : (Bad.card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) ≤
      (𝒳.card : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (F2Poly n d) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le : (Bad.card : ℝ) ≤ ∑ X ∈ 𝒳, ((BadX X).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    calc (Bad.card : ℝ) / (Fintype.card (F2Poly n d) : ℝ)
        ≤ (∑ X ∈ 𝒳, ((BadX X).card : ℝ)) / (Fintype.card (F2Poly n d) : ℝ) := by gcongr
      _ = ∑ X ∈ 𝒳, ((BadX X).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _X ∈ 𝒳, (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := Finset.sum_le_sum hbadX_prob
      _ = (𝒳.card : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := by simp
  have hgood_eq : (μ.toOuterMeasure Good).toReal =
      1 - (Bad.card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcompl : (Finset.univ.filter fun p : F2Poly n d => p ∈ Good).card + Bad.card =
        Fintype.card (F2Poly n d) := by
      simpa [Bad] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun p : F2Poly n d => p ∈ Good)
    have hcard_pos : (0 : ℝ) < (Fintype.card (F2Poly n d) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hcast : ((Finset.univ.filter fun p : F2Poly n d => p ∈ Good).card : ℝ) +
        (Bad.card : ℝ) = (Fintype.card (F2Poly n d) : ℝ) := by exact_mod_cast hcompl
    rw [eq_sub_iff_add_eq, ← add_div, hcast, div_self hcard_pos.ne']
  rw [hgood_eq]
  linarith

/-- Existential form of Corollary 6.2: if a finite family `𝒳` has `|𝒳| < 2^{\binom{k}{\le d} - 1}`,
then there exists `p ∈ F2Poly n d` dispersing all sources in `𝒳` of min-entropy at least `k`. -/
theorem exists_disperser_of_ncard_lt {n d k : ℕ} {𝒳 : Set (PMF (Fin n → ZMod 2))}
    (hfin : 𝒳.Finite)
    (hcard : (𝒳.ncard : ℝ) < (2 : ℝ) ^ ((chooseLe k d : ℤ) - 1)) :
    ∃ p : F2Poly n d, IsDisperser (fun x => MvPolynomial.eval x p.1) 𝒳 k := by
  classical
  let 𝒳k : Finset (PMF (Fin n → ZMod 2)) :=
    hfin.toFinset.filter fun X => (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X
  have h𝒳k_ent : ∀ X ∈ 𝒳k, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X :=
    fun X hX => (Finset.mem_filter.mp hX).2
  have hprob := prob_isDisperser_ge (d := d) 𝒳k h𝒳k_ent
  have h𝒳k_le : (𝒳k.card : ℝ) ≤ (𝒳.ncard : ℝ) := by
    have h1 : 𝒳k.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
    have h2 : hfin.toFinset.card = 𝒳.ncard := by
      rw [Set.ncard_eq_toFinset_card 𝒳 hfin]
    exact_mod_cast h2 ▸ h1
  have hlt1 : (𝒳k.card : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) < 1 := by
    have hinv : (2 : ℝ) ^ ((chooseLe k d : ℤ) - 1) *
        (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : ((chooseLe k d : ℤ) - 1) + (1 - (chooseLe k d : ℤ)) = 0 := by omega
      rw [this, zpow_zero]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) := by positivity
    calc (𝒳k.card : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ))
        ≤ (𝒳.ncard : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) :=
          mul_le_mul_of_nonneg_right h𝒳k_le hpos.le
      _ < (2 : ℝ) ^ ((chooseLe k d : ℤ) - 1) * (2 : ℝ) ^ ((1 : ℤ) - (chooseLe k d : ℤ)) :=
          mul_lt_mul_of_pos_right hcard hpos
      _ = 1 := hinv
  have hpos : 0 < ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
      {p : F2Poly n d | IsDisperser (fun x => MvPolynomial.eval x p.1) (𝒳k : Set _) k}).toReal :=
    lt_of_lt_of_le (by linarith) hprob
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hpos
  have hcard_pos : 0 < (Finset.univ.filter fun p : F2Poly n d =>
      p ∈ {p : F2Poly n d | IsDisperser (fun x => MvPolynomial.eval x p.1)
        (𝒳k : Set _) k}).card := by
    by_contra h0
    have hzero : (Finset.univ.filter fun p : F2Poly n d =>
        p ∈ {p : F2Poly n d | IsDisperser (fun x => MvPolynomial.eval x p.1) (𝒳k : Set _) k}).card =
        0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  refine ⟨p, ?_⟩
  have hp' : IsDisperser (fun x => MvPolynomial.eval x p.1) (𝒳k : Set _) k :=
    (Finset.mem_filter.mp hp).2
  rw [isDisperser_iff] at hp' ⊢
  intro X hX hH
  exact hp' X (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hX, hH⟩)) hH

/-- **Corollary 6.3(a) (`cor:localdisperser`)**: for integers `1 ≤ ℓ ≤ d ≤ n` and
`k > d (2^ℓ n + 2 ℓ n log₂ n)^{1/d}`, there exists a degree-`d` polynomial `p ∈ F2Poly n d` that is
a disperser for all `ℓ`-local sources on `𝔽_2^n` of min-entropy at least `k`. -/
theorem exists_disperser_localSources {n d ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) (hdn : d ≤ n)
    (hk : (d : ℝ) * ((2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n) ^ ((1 : ℝ) / d) < k) :
    ∃ p : F2Poly n d, IsDisperser (fun x => MvPolynomial.eval x p.1)
      {X : PMF (Fin n → ZMod 2) | IsLocalSource n ℓ X} k := by
  have hd : 1 ≤ d := hℓ.trans hℓd
  have hn : 1 ≤ n := hd.trans hdn
  obtain ⟨hfin, hcard⟩ := card_localSources_le (d := ℓ) hn
  set B : ℝ := (2 ^ ℓ * n : ℝ) + 2 * ℓ * n * Real.logb 2 n
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hB_ge1 : 1 ≤ B := by
    have h1 : (2 : ℝ) ≤ (2 ^ ℓ * n : ℝ) := by
      have : 2 ≤ 2 ^ ℓ * n := by
        calc 2 = 2 ^ 1 * 1 := by norm_num
          _ ≤ 2 ^ ℓ * n := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hℓ) hn
      exact_mod_cast this
    have h2 : 0 ≤ 2 * (ℓ : ℝ) * (n : ℝ) * Real.logb 2 n := by positivity
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_rpow_ge1 : 1 ≤ B ^ ((1 : ℝ) / d) := Real.one_le_rpow hB_ge1 (by positivity)
  have hdk : d ≤ k := by
    have : (d : ℝ) < k := lt_of_le_of_lt (by nlinarith) hk
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hB_lt : B < ((k : ℝ) / d) ^ d := by
    have hdiv : B ^ ((1 : ℝ) / d) < (k : ℝ) / d := (lt_div_iff₀ hd_pos).mpr (by linarith)
    have hpow := pow_lt_pow_left₀ hdiv (by positivity) (by omega : d ≠ 0)
    have hcancel : (B ^ ((1 : ℝ) / d)) ^ d = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : (1 : ℝ) / d * d = 1 := one_div_mul_cancel hd_pos.ne'
      rw [this, Real.rpow_one]
    rwa [hcancel] at hpow
  have hexp_lt : B < ((chooseLe k d : ℤ) - 1 : ℝ) := by
    have h1 := div_pow_le_choose hd hdk
    have h2 : (Nat.choose k d : ℝ) + 1 ≤ (chooseLe k d : ℝ) := by
      exact_mod_cast choose_add_one_le_chooseLe (k := k) hd
    have h3 : (chooseLe k d : ℝ) - 1 = ((chooseLe k d : ℤ) - 1 : ℝ) := by push_cast; ring
    linarith
  refine exists_disperser_of_ncard_lt hfin ?_
  calc (({X : PMF (Fin n → ZMod 2) | IsLocalSource n ℓ X}).ncard : ℝ)
      ≤ (2 : ℝ) ^ B := hcard
    _ < (2 : ℝ) ^ (((chooseLe k d : ℤ) - 1 : ℤ) : ℝ) := by
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
        simpa using hexp_lt
    _ = (2 : ℝ) ^ ((chooseLe k d : ℤ) - 1) := Real.rpow_intCast 2 _

/-- **Corollary 6.3(b) (`cor:localdisperser`)**: for integers `1 ≤ ℓ ≤ d ≤ n` and
`k > d ((ℓ + log₂ n) 2^{ℓ+1} n)^{1/d}`, there exists a degree-`d` polynomial `p ∈ F2Poly n d` that
is a disperser for all depth-`ℓ` decision forest sources on `𝔽_2^n` of min-entropy at least `k`. -/
theorem exists_disperser_decisionForestSources {n d ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d)
    (hdn : d ≤ n)
    (hk : (d : ℝ) * (((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n) ^ ((1 : ℝ) / d) < k) :
    ∃ p : F2Poly n d, IsDisperser (fun x => MvPolynomial.eval x p.1)
      {X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n ℓ X} k := by
  have hd : 1 ≤ d := hℓ.trans hℓd
  have hn : 1 ≤ n := hd.trans hdn
  obtain ⟨hfin, hcard⟩ := card_decisionForestSources_le (d := ℓ) hn hℓ
  set B : ℝ := ((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) * n
  have hlog_nn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) + Real.logb 2 n := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h12 : 1 ≤ ((ℓ : ℝ) + Real.logb 2 n) * (2 : ℝ) ^ (ℓ + 1) := by nlinarith
    nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hB_rpow_ge1 : 1 ≤ B ^ ((1 : ℝ) / d) := Real.one_le_rpow hB_ge1 (by positivity)
  have hdk : d ≤ k := by
    have : (d : ℝ) < k := lt_of_le_of_lt (by nlinarith) hk
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hB_lt : B < ((k : ℝ) / d) ^ d := by
    have hdiv : B ^ ((1 : ℝ) / d) < (k : ℝ) / d := (lt_div_iff₀ hd_pos).mpr (by linarith)
    have hpow := pow_lt_pow_left₀ hdiv (by positivity) (by omega : d ≠ 0)
    have hcancel : (B ^ ((1 : ℝ) / d)) ^ d = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : (1 : ℝ) / d * d = 1 := one_div_mul_cancel hd_pos.ne'
      rw [this, Real.rpow_one]
    rwa [hcancel] at hpow
  have hexp_lt : B < ((chooseLe k d : ℤ) - 1 : ℝ) := by
    have h1 := div_pow_le_choose hd hdk
    have h2 : (Nat.choose k d : ℝ) + 1 ≤ (chooseLe k d : ℝ) := by
      exact_mod_cast choose_add_one_le_chooseLe (k := k) hd
    have h3 : (chooseLe k d : ℝ) - 1 = ((chooseLe k d : ℤ) - 1 : ℝ) := by push_cast; ring
    linarith
  refine exists_disperser_of_ncard_lt hfin ?_
  calc (({X : PMF (Fin n → ZMod 2) | IsDecisionForestSource n ℓ X}).ncard : ℝ)
      ≤ (2 : ℝ) ^ B := hcard
    _ < (2 : ℝ) ^ (((chooseLe k d : ℤ) - 1 : ℤ) : ℝ) := by
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
        simpa using hexp_lt
    _ = (2 : ℝ) ^ ((chooseLe k d : ℤ) - 1) := Real.rpow_intCast 2 _

end SmallFamilies

/-! ### Theorems 6.5 (`thm:dispPolys`) and 6.6 (`thm:dispCkts`) -/

section PolynomialAndCircuitDispersers

/-- **Theorem 6.5 (`thm:dispPolys`)**: for integers `1 ≤ ℓ < d ≤ n` and
`k ≥ (12^ℓ d^d n)^{1/(d - ℓ)} + 1`, there exists `p ∈ F2Poly n d` dispersing all degree-`ℓ`
polynomial sources on `𝔽_2^n` of min-entropy at least `k`. -/
theorem exists_disperser_degreeSources {n d ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓd : ℓ < d) (hdn : d ≤ n)
    (hk : ((12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n) ^ ((1 : ℝ) / ((d - ℓ : ℕ) : ℝ)) + 1 ≤ k) :
    ∃ p : F2Poly n d, IsDisperser (fun x => MvPolynomial.eval x p.1)
      {X : PMF (Fin n → ZMod 2) | IsDegreeSource n ℓ X} k := by
  have hd2 : 2 ≤ d := by omega
  have hdl_pos : 0 < d - ℓ := by omega
  have hdl_rpos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr hdl_pos
  have h12_ge1 : (1 : ℝ) ≤ (12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n := by
    have h1 : (1 : ℝ) ≤ (12 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ ℓ * (d : ℝ) ^ d := by nlinarith
    nlinarith
  have hk_ge2 : 2 ≤ k := by
    have h1 : (1 : ℝ) ≤ ((12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n) ^ ((1 : ℝ) / ((d - ℓ : ℕ) : ℝ)) :=
      Real.one_le_rpow h12_ge1 (by positivity)
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkm1_pow : (12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n ≤ ((k - 1 : ℕ) : ℝ) ^ (d - ℓ) := by
    have hkm1_r : ((12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n) ^ ((1 : ℝ) / ((d - ℓ : ℕ) : ℝ)) ≤
        ((k - 1 : ℕ) : ℝ) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hkm1_r (d - ℓ)
    have hcancel : (((12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n) ^ ((1 : ℝ) / ((d - ℓ : ℕ) : ℝ))) ^ (d - ℓ) =
        (12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (1 : ℝ) / ((d - ℓ : ℕ) : ℝ) * ((d - ℓ : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel hdl_rpos.ne'
      rw [this, Real.rpow_one]
    rwa [hcancel] at hpow
  -- Check `d ≤ k - 1` and `12 ≤ k - 1`.
  have hd_le_km1 : d ≤ k - 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : ((k - 1 : ℕ) : ℝ) ^ (d - ℓ) < (d : ℝ) ^ (d - ℓ) :=
      pow_lt_pow_left₀ (by exact_mod_cast hlt) (Nat.cast_nonneg _) hdl_pos.ne'
    have h2 : (d : ℝ) ^ (d - ℓ) ≤ (d : ℝ) ^ d :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (Nat.sub_le d ℓ)
    have h3 : (12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n ≥ (d : ℝ) ^ d := by
      have h12' : (1 : ℝ) ≤ (12 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hd' : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
      have h12n : (1 : ℝ) ≤ (12 : ℝ) ^ ℓ * n := by nlinarith
      nlinarith
    linarith
  have h12_le_km1 : 12 ≤ k - 1 := by
    by_cases hd12 : 12 ≤ d
    · omega
    · by_contra hlt
      push Not at hlt
      have hkm1_le : ((k - 1 : ℕ) : ℝ) ^ (d - ℓ) ≤ (11 : ℝ) ^ (d - ℓ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k - 1 ≤ 11)) _
      have h11_le : (11 : ℝ) ^ (d - ℓ) ≤ (11 : ℝ) ^ (d - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 11) (by omega)
      have hlhs : (12 : ℝ) * (d : ℝ) ^ (d + 1) ≤ (12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n := by
        have h12' : (12 : ℝ) ≤ (12 : ℝ) ^ ℓ := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) hℓ
        have hn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
        have hdd : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
        have h12n : (12 : ℝ) * d ≤ (12 : ℝ) ^ ℓ * n := by nlinarith
        rw [pow_succ]
        nlinarith
      have hcmp : (11 : ℝ) ^ (d - 1) < (12 : ℝ) * (d : ℝ) ^ (d + 1) := by
        interval_cases d <;> norm_num
      linarith
  -- Step 1: Count degree-`ℓ` sources with `r = 11 * k` inputs and find a disperser for them.
  set r := 11 * k
  let 𝒳r : Set (PMF (Fin n → ZMod 2)) :=
    (fun f => (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map f) ''
      {f : (Fin r → ZMod 2) → (Fin n → ZMod 2) | IsDegreeMap ℓ f}
  have h𝒳r_fin : 𝒳r.Finite :=
    (Set.toFinite _).image _
  have h𝒳r_card : 𝒳r.ncard ≤ 2 ^ (n * chooseLe r ℓ) :=
    (Set.ncard_image_le (Set.toFinite _)).trans (card_degreeMaps_le r n ℓ)
  have hchain : (n * chooseLe r ℓ : ℝ) < ((chooseLe (k - 1) d : ℤ) - 1 : ℝ) := by
    have hch_r : (chooseLe r ℓ : ℝ) ≤ (r : ℝ) ^ ℓ + 1 := by
      exact_mod_cast chooseLe_le_pow_add_one (by omega : 2 ≤ r) hℓ
    have h12km1 : (r : ℝ) + 1 ≤ 12 * ((k - 1 : ℕ) : ℝ) := by
      have : r + 1 ≤ 12 * (k - 1) := by omega
      exact_mod_cast this
    have hrpow : (r : ℝ) ^ ℓ + 1 ≤ (12 * ((k - 1 : ℕ) : ℝ)) ^ ℓ := by
      have h1 : (r : ℝ) ^ ℓ + 1 ≤ ((r : ℝ) + 1) ^ ℓ := by
        have hnat : r ^ ℓ + 1 ≤ (r + 1) ^ ℓ := by
          have hpow := add_pow r 1 ℓ
          simp only [Nat.cast_id] at hpow
          have h0 : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
          have hl : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (by omega)
          have hsub : ({0, ℓ} : Finset ℕ) ⊆ Finset.range (ℓ + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset hsub
            (f := fun m => r ^ m * 1 ^ (ℓ - m) * Nat.choose ℓ m)
          rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ ℓ), ← hpow] at hle
          simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self] at hle
          omega
        exact_mod_cast hnat
      exact h1.trans (pow_le_pow_left₀ (by positivity) h12km1 ℓ)
    have hchoose_lb : ((k - 1 : ℕ) : ℝ) ^ d / (d : ℝ) ^ d ≤ (Nat.choose (k - 1) d : ℝ) := by
      simpa [div_pow] using div_pow_le_choose (by omega : 1 ≤ d) hd_le_km1
    have hchooseLe_lb : (Nat.choose (k - 1) d : ℝ) + 2 ≤ (chooseLe (k - 1) d : ℝ) := by
      exact_mod_cast choose_add_two_le_chooseLe hd2 (by omega : 2 ≤ k - 1)
    have hdd_pos : (0 : ℝ) < (d : ℝ) ^ d := by positivity
    have hmain : (n : ℝ) * (12 * ((k - 1 : ℕ) : ℝ)) ^ ℓ ≤
        ((k - 1 : ℕ) : ℝ) ^ d / (d : ℝ) ^ d := by
      rw [le_div_iff₀ hdd_pos, mul_pow]
      have hsplit : ((k - 1 : ℕ) : ℝ) ^ d =
          ((k - 1 : ℕ) : ℝ) ^ ℓ * ((k - 1 : ℕ) : ℝ) ^ (d - ℓ) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : ℓ ≤ d)]
      rw [hsplit]
      have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ ℓ := by positivity
      calc (n : ℝ) * ((12 : ℝ) ^ ℓ * ((k - 1 : ℕ) : ℝ) ^ ℓ) * (d : ℝ) ^ d
          = ((k - 1 : ℕ) : ℝ) ^ ℓ * ((12 : ℝ) ^ ℓ * (d : ℝ) ^ d * n) := by ring
        _ ≤ ((k - 1 : ℕ) : ℝ) ^ ℓ * ((k - 1 : ℕ) : ℝ) ^ (d - ℓ) :=
            mul_le_mul_of_nonneg_left hkm1_pow hnn
    have hcast : ((chooseLe (k - 1) d : ℤ) - 1 : ℝ) = (chooseLe (k - 1) d : ℝ) - 1 := by
      push_cast; ring
    rw [hcast]
    have hmul_le : (n : ℝ) * (chooseLe r ℓ : ℝ) ≤ (n : ℝ) * (12 * ((k - 1 : ℕ) : ℝ)) ^ ℓ :=
      mul_le_mul_of_nonneg_left (hch_r.trans hrpow) (Nat.cast_nonneg n)
    linarith
  have hcard_lt : (𝒳r.ncard : ℝ) < (2 : ℝ) ^ ((chooseLe (k - 1) d : ℤ) - 1) := by
    calc (𝒳r.ncard : ℝ) ≤ ((2 ^ (n * chooseLe r ℓ) : ℕ) : ℝ) := by exact_mod_cast h𝒳r_card
      _ = (2 : ℝ) ^ ((n * chooseLe r ℓ : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ < (2 : ℝ) ^ (((chooseLe (k - 1) d : ℤ) - 1 : ℤ) : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
          simpa using hchain
      _ = (2 : ℝ) ^ ((chooseLe (k - 1) d : ℤ) - 1) := Real.rpow_intCast 2 _
  obtain ⟨p, hp⟩ := exists_disperser_of_ncard_lt (d := d) (k := k - 1) h𝒳r_fin hcard_lt
  refine ⟨p, ?_⟩
  rw [isDisperser_iff] at hp ⊢
  intro X hX hH
  obtain ⟨m, f, hf, rfl⟩ := isDegreeSource_iff.mp hX
  obtain ⟨L, hL_ent⟩ := inputReduction_dispersers (by omega : 1 ≤ k) f hH
  let Y := (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)
  have hY_mem : Y ∈ 𝒳r := ⟨f ∘ applyAff L, isDegreeMap_comp_affine hf L, rfl⟩
  have hY_ent : ((k - 1 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy Y := by
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hY_disp : IsDisperserFor (fun x => MvPolynomial.eval x p.1) Y := hp Y hY_mem hY_ent
  refine isDisperserFor_of_support_subset ?_ hY_disp
  rw [PMF.support_map, PMF.support_map]
  rintro y ⟨u, _, rfl⟩
  exact ⟨applyAff L u, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

/-- **Theorem 6.5 (corollary, `thm:dispPolys`)**: for every `ℓ ≥ 1`, there is an explicit constant
`C > 0` such that for all `n ≥ ℓ + 2` and `k ≥ C √n`, there exists a degree-`(ℓ + 2)` disperser for
degree-`ℓ` polynomial sources on `𝔽_2^n` of min-entropy at least `k`. -/
theorem exists_disperser_degreeSources_sqrt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), ℓ + 2 ≤ n → C * Real.sqrt n ≤ k →
      ∃ p : F2Poly n (ℓ + 2), IsDisperser (fun x => MvPolynomial.eval x p.1)
        {X : PMF (Fin n → ZMod 2) | IsDegreeSource n ℓ X} k := by
  let C : ℝ := ((12 : ℝ) ^ ℓ * ((ℓ + 2 : ℕ) : ℝ) ^ (ℓ + 2)) ^ ((1 : ℝ) / 2) + 1
  refine ⟨C, by positivity, fun n k hn hk => ?_⟩
  refine exists_disperser_degreeSources hℓ (by omega : ℓ < ℓ + 2) hn ?_
  have hsub : (ℓ + 2 - ℓ : ℕ) = 2 := by omega
  rw [hsub]
  have h1 : (((12 : ℝ) ^ ℓ * ((ℓ + 2 : ℕ) : ℝ) ^ (ℓ + 2) * n) ^ ((1 : ℝ) / (2 : ℕ))) =
      ((12 : ℝ) ^ ℓ * ((ℓ + 2 : ℕ) : ℝ) ^ (ℓ + 2)) ^ ((1 : ℝ) / 2) * Real.sqrt n := by
    rw [Nat.cast_ofNat, Real.mul_rpow (by positivity) (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  rw [h1]
  dsimp only [C] at hk
  nlinarith

/-- **Theorem 6.6 (`thm:dispCkts`)**: for integers `ℓ ≥ 1`, `n ≥ d ≥ 2ℓ + 2`, and
`k ≥ (30^2 d^d n^{2ℓ})^{1/(d - 2)} + 1`, there exists `p ∈ F2Poly n d` dispersing all
`n^ℓ`-size `AC[⊕]` circuit sources on `𝔽_2^n` of min-entropy at least `k`. -/
theorem exists_disperser_acPlusCircuitSources {n d ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓd : 2 * ℓ + 2 ≤ d) (hdn : d ≤ n)
    (hk : ((30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ)) ^
        ((1 : ℝ) / ((d - 2 : ℕ) : ℝ)) + 1 ≤ k) :
    ∃ p : F2Poly n d, IsDisperser (fun x => MvPolynomial.eval x p.1)
      {X : PMF (Fin n → ZMod 2) | IsACPlusCircuitSource n (n ^ ℓ) X} k := by
  have hd4 : 4 ≤ d := by omega
  have hn4 : 4 ≤ n := by omega
  have hd2_pos : 0 < d - 2 := by omega
  have hd2_rpos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hd2_pos
  have hbase_ge1 : (1 : ℝ) ≤ (30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ) := by
    have h1 : (1 : ℝ) ≤ (30 : ℝ) ^ 2 := by norm_num
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    nlinarith
  have hk_ge2 : 2 ≤ k := by
    have h1 : (1 : ℝ) ≤
        ((30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ)) ^ ((1 : ℝ) / ((d - 2 : ℕ) : ℝ)) :=
      Real.one_le_rpow hbase_ge1 (by positivity)
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkm1_pow : (30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ) ≤
      ((k - 1 : ℕ) : ℝ) ^ (d - 2) := by
    have hkm1_r : ((30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ)) ^
        ((1 : ℝ) / ((d - 2 : ℕ) : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hkm1_r (d - 2)
    have hcancel : (((30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ)) ^
        ((1 : ℝ) / ((d - 2 : ℕ) : ℝ))) ^ (d - 2) =
        (30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel hd2_rpos.ne'
      rw [this, Real.rpow_one]
    rwa [hcancel] at hpow
  -- Show `d ≤ k - 1` and `10 ≤ k - 1` (hence `k ≥ 11` and `30(k - 1) ≥ 27k`).
  have hd_le_km1 : d ≤ k - 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : ((k - 1 : ℕ) : ℝ) ^ (d - 2) < (d : ℝ) ^ (d - 2) :=
      pow_lt_pow_left₀ (by exact_mod_cast hlt) (Nat.cast_nonneg _) hd2_pos.ne'
    have h2 : (d : ℝ) ^ (d - 2) ≤ (d : ℝ) ^ d :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (Nat.sub_le d 2)
    have h3 : (d : ℝ) ^ d ≤ (30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ) := by
      have h30 : (1 : ℝ) ≤ (30 : ℝ) ^ 2 := by norm_num
      have hn' : (1 : ℝ) ≤ (n : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      have hd' : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
      nlinarith
    linarith
  have h10_le_km1 : 10 ≤ k - 1 := by
    by_cases hd10 : 10 ≤ d
    · omega
    · by_contra hlt
      push Not at hlt
      have hkm1_le : ((k - 1 : ℕ) : ℝ) ^ (d - 2) ≤ (9 : ℝ) ^ (d - 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k - 1 ≤ 9)) _
      have hlhs : (900 : ℝ) * (d : ℝ) ^ (d + 2) ≤
          (30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ) := by
        have hn' : (d : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * ℓ) := by
          calc (d : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdn) 2
            _ ≤ (n : ℝ) ^ (2 * ℓ) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        have hdd : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
        rw [pow_add]
        nlinarith [show (30 : ℝ) ^ 2 = 900 by norm_num]
      have hcmp : (9 : ℝ) ^ (d - 2) < (900 : ℝ) * (d : ℝ) ^ (d + 2) := by
        interval_cases d <;> norm_num
      linarith
  -- Step 1: Compress size-`n^ℓ` circuits via `r = 11 * k` affine maps into size `s'`.
  set r := 11 * k
  set s' := 2 + (r + 1) * n ^ ℓ + n
  let 𝒳r : Set (PMF (Fin n → ZMod 2)) :=
    (fun f => (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map f) ''
      {f : (Fin r → ZMod 2) → (Fin n → ZMod 2) | IsACPlusCircuitMap s' f}
  have h𝒳r_fin : 𝒳r.Finite := (Set.toFinite _).image _
  have h𝒳r_card : 𝒳r.ncard ≤ 2 ^ (4 * s' * (s' + r)) :=
    (Set.ncard_image_le (Set.toFinite _)).trans
      (card_acPlusCircuitMaps_le (by omega : 1 ≤ r) (by omega : n ≤ s'))
  -- Step 2: Check `4 * s' * (s' + r) ≤ (27 * k)^2 * n^(2 * ℓ)` cleanly in `ℕ`.
  have h4s_le : 4 * s' * (s' + r) ≤ (27 * k) ^ 2 * n ^ (2 * ℓ) := by
    have hn_le_pow : n ≤ n ^ ℓ := Nat.le_self_pow (by omega : ℓ ≠ 0) n
    have h4_le_pow : 4 ≤ n ^ ℓ := hn4.trans hn_le_pow
    -- `2 * s' ≤ (22 * k + 5) * n ^ ℓ` and `4 * (s' + r) ≤ (55 * k + 10) * n ^ ℓ`.
    have h2s : 2 * s' ≤ (22 * k + 5) * n ^ ℓ := by
      dsimp only [s', r]
      nlinarith
    have h4sr : 4 * (s' + r) ≤ (55 * k + 10) * n ^ ℓ := by
      dsimp only [s', r]
      nlinarith
    have hmul : 8 * (4 * s' * (s' + r)) ≤ 8 * ((27 * k) ^ 2 * n ^ (2 * ℓ)) := by
      have hpow2 : n ^ (2 * ℓ) = n ^ ℓ * n ^ ℓ := by rw [two_mul, pow_add]
      rw [hpow2]
      have h1 : 4 * (2 * s') * (4 * (s' + r)) ≤
          4 * ((22 * k + 5) * n ^ ℓ) * ((55 * k + 10) * n ^ ℓ) := by
        have h1a := Nat.mul_le_mul_left 4 h2s
        exact Nat.mul_le_mul h1a h4sr
      have h2 : 4 * (22 * k + 5) * (55 * k + 10) ≤ 8 * (27 * k) ^ 2 := by
        nlinarith [show 11 ≤ k by omega]
      calc 8 * (4 * s' * (s' + r))
          = 4 * (2 * s') * (4 * (s' + r)) := by ring
        _ ≤ 4 * ((22 * k + 5) * n ^ ℓ) * ((55 * k + 10) * n ^ ℓ) := h1
        _ = (4 * (22 * k + 5) * (55 * k + 10)) * (n ^ ℓ * n ^ ℓ) := by ring
        _ ≤ (8 * (27 * k) ^ 2) * (n ^ ℓ * n ^ ℓ) := Nat.mul_le_mul_right _ h2
        _ = 8 * ((27 * k) ^ 2 * (n ^ ℓ * n ^ ℓ)) := by ring
    omega
  -- Step 3: Check `(27 * k)^2 * n^(2ℓ) < chooseLe (k - 1) d - 1`.
  have hchain : ((4 * s' * (s' + r) : ℕ) : ℝ) < ((chooseLe (k - 1) d : ℤ) - 1 : ℝ) := by
    have h27 : ((4 * s' * (s' + r) : ℕ) : ℝ) ≤ (27 * (k : ℝ)) ^ 2 * (n : ℝ) ^ (2 * ℓ) := by
      exact_mod_cast h4s_le
    have h30 : (27 * (k : ℝ)) ^ 2 ≤ (30 * ((k - 1 : ℕ) : ℝ)) ^ 2 := by
      have : 27 * k ≤ 30 * (k - 1) := by omega
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2
    have hchoose_lb : ((k - 1 : ℕ) : ℝ) ^ d / (d : ℝ) ^ d ≤ (Nat.choose (k - 1) d : ℝ) := by
      simpa [div_pow] using div_pow_le_choose (by omega : 1 ≤ d) hd_le_km1
    have hchooseLe_lb : (Nat.choose (k - 1) d : ℝ) + 2 ≤ (chooseLe (k - 1) d : ℝ) := by
      exact_mod_cast choose_add_two_le_chooseLe (by omega : 2 ≤ d) (by omega : 2 ≤ k - 1)
    have hdd_pos : (0 : ℝ) < (d : ℝ) ^ d := by positivity
    have hmain : (30 * ((k - 1 : ℕ) : ℝ)) ^ 2 * (n : ℝ) ^ (2 * ℓ) ≤
        ((k - 1 : ℕ) : ℝ) ^ d / (d : ℝ) ^ d := by
      rw [le_div_iff₀ hdd_pos, mul_pow]
      have hsplit : ((k - 1 : ℕ) : ℝ) ^ d =
          ((k - 1 : ℕ) : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (d - 2) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ d)]
      rw [hsplit]
      have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by positivity
      calc ((30 : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ (2 * ℓ) * (d : ℝ) ^ d
          = ((k - 1 : ℕ) : ℝ) ^ 2 * ((30 : ℝ) ^ 2 * (d : ℝ) ^ d * (n : ℝ) ^ (2 * ℓ)) := by ring
        _ ≤ ((k - 1 : ℕ) : ℝ) ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left hkm1_pow hnn
    have hcast : ((chooseLe (k - 1) d : ℤ) - 1 : ℝ) = (chooseLe (k - 1) d : ℝ) - 1 := by
      push_cast; ring
    rw [hcast]
    have hn2l_nn : (0 : ℝ) ≤ (n : ℝ) ^ (2 * ℓ) := by positivity
    have hmid : (27 * (k : ℝ)) ^ 2 * (n : ℝ) ^ (2 * ℓ) ≤
        (30 * ((k - 1 : ℕ) : ℝ)) ^ 2 * (n : ℝ) ^ (2 * ℓ) :=
      mul_le_mul_of_nonneg_right h30 hn2l_nn
    linarith
  have hcard_lt : (𝒳r.ncard : ℝ) < (2 : ℝ) ^ ((chooseLe (k - 1) d : ℤ) - 1) := by
    calc (𝒳r.ncard : ℝ) ≤ ((2 ^ (4 * s' * (s' + r)) : ℕ) : ℝ) := by exact_mod_cast h𝒳r_card
      _ = (2 : ℝ) ^ ((4 * s' * (s' + r) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ < (2 : ℝ) ^ (((chooseLe (k - 1) d : ℤ) - 1 : ℤ) : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
          simpa using hchain
      _ = (2 : ℝ) ^ ((chooseLe (k - 1) d : ℤ) - 1) := Real.rpow_intCast 2 _
  obtain ⟨p, hp⟩ := exists_disperser_of_ncard_lt (d := d) (k := k - 1) h𝒳r_fin hcard_lt
  refine ⟨p, ?_⟩
  rw [isDisperser_iff] at hp ⊢
  intro X hX hH
  obtain ⟨m, f, hf, rfl⟩ := isACPlusCircuitSource_iff.mp hX
  obtain ⟨L, hL_ent⟩ := inputReduction_dispersers (by omega : 1 ≤ k) f hH
  let Y := (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)
  have hY_mem : Y ∈ 𝒳r := ⟨f ∘ applyAff L, isACPlusCircuitMap_comp_affine hf L, rfl⟩
  have hY_ent : ((k - 1 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy Y := by
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hY_disp : IsDisperserFor (fun x => MvPolynomial.eval x p.1) Y := hp Y hY_mem hY_ent
  refine isDisperserFor_of_support_subset ?_ hY_disp
  rw [PMF.support_map, PMF.support_map]
  rintro y ⟨u, _, rfl⟩
  exact ⟨applyAff L u, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

end PolynomialAndCircuitDispersers

end Papers.arxiv_2405_10277
