module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2411_03974.Defs
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03974.RandomMatrixRank

/-!
# `\mathbb{F}_2` Uniformization and Single-Block Conjunction MGF Bounds (`arXiv:2411.03974`)

This module provides the exact linear-algebraic uniformization engine and single-block odd-parity
bin-count MGF bounds needed to prove Theorems 1–4 and Theorem 6 of `arXiv:2411.03974` for the actual
dependent random `m`-conjunction circuit activation matrices:

* `uniform_mulVec_of_rank_eq` and `uniform_mul_of_rank_eq`: whenever `X : Matrix (Fin t) (Fin M)
  (ZMod 2)` has full row rank `t`, `T ↦ y₀ + X * T` pushes the uniform distribution on `T` to the
  exact uniform distribution on outputs.
* `closeTo_bind_uniform_of_good_event`: converts a failure-event probability bound into a
  `Cslib.Probability.CloseTo` total-variation distance bound.
* `oddBinCount` and `oddBinMGF`: exact single-block MGF bounds across all Hamming weights `w`:
  universal zero-avoidance (`Pr[N = 0] ≤ 1 / 2^m`), small-weight collision bound
  (`2 ≤ w ≤ 2^m / 100`), moderate-weight McDiarmid bound (`w ≤ 2^m`), and large-weight McDiarmid
  bound (`w ≥ 2^m`) via `Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub`.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Exact `\mathbb{F}_2` Linear-Algebraic Uniformization & Statistical Distance Coupling -/

/-- If `X : Matrix (Fin t) (Fin M) (ZMod 2)` has full row rank `t`, then adding `X.mulVec T` for
uniformly random `T : Fin M → ZMod 2` produces the exact uniform distribution on
`Fin t → ZMod 2`. -/
theorem uniform_mulVec_of_rank_eq {t M : ℕ} {X : Matrix (Fin t) (Fin M) (ZMod 2)}
    (hrank : X.rank = t) (y₀ : Fin t → ZMod 2) :
    (PMF.uniformOfFintype (Fin M → ZMod 2)).map (fun T => y₀ + X.mulVec T) =
      PMF.uniformOfFintype (Fin t → ZMod 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2) := Matrix.mulVecLin X
  have hrange : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      change X.rank = Module.finrank (ZMod 2) (Fin t → ZMod 2)
      rw [hrank, Module.finrank_fin_fun])
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
  have hfiber_card : ∀ z : Fin t → ZMod 2,
      (Finset.univ.filter fun T : Fin M → ZMod 2 => y₀ + X.mulVec T = z).card =
        Fintype.card (LinearMap.ker f) := by
    intro z
    rcases hsurj (z - y₀) with ⟨T₀, hT₀⟩
    have hT₀' : y₀ + X.mulVec T₀ = z := by
      have : f T₀ = z - y₀ := hT₀
      change X.mulVec T₀ = z - y₀ at this
      rw [this]; abel
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨T, hT⟩ =>
          ⟨T - T₀, by
            rw [LinearMap.mem_ker, map_sub]
            have hTz : y₀ + X.mulVec T = z := (Finset.mem_filter.mp hT).2
            have hfT : f T = z - y₀ := by
              change X.mulVec T = z - y₀; exact eq_sub_of_add_eq' hTz
            rw [hfT, hT₀, sub_self]⟩
        invFun := fun ⟨k, hk⟩ =>
          ⟨T₀ + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hfk : f k = 0 := LinearMap.mem_ker.mp hk
            have hadd : X.mulVec (T₀ + k) = X.mulVec T₀ + X.mulVec k := Matrix.mulVec_add X T₀ k
            change X.mulVec k = 0 at hfk
            rw [hadd, hfk, add_zero, hT₀']⟩⟩
        left_inv := fun ⟨T, _⟩ => Subtype.ext (by abel_nf)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (by abel_nf) }
  have hcard_tot : Fintype.card (Fin M → ZMod 2) =
      Fintype.card (Fin t → ZMod 2) * Fintype.card (LinearMap.ker f) := by
    have hpart : (Finset.univ : Finset (Fin M → ZMod 2)).card =
        ∑ z : Fin t → ZMod 2,
          (Finset.univ.filter fun T : Fin M → ZMod 2 => y₀ + X.mulVec T = z).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext T; simp
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    simpa [hfiber_card, Finset.sum_const, smul_eq_mul] using hpart
  ext z
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hsum_eq : (∑ T : Fin M → ZMod 2,
      if z = y₀ + X.mulVec T then PMF.uniformOfFintype (Fin M → ZMod 2) T else 0) =
      ((Finset.univ.filter fun T : Fin M → ZMod 2 => y₀ + X.mulVec T = z).card : ℝ≥0∞) *
        (Fintype.card (Fin M → ZMod 2) : ℝ≥0∞)⁻¹ := by
    have hrew : ∀ T : Fin M → ZMod 2,
        (if z = y₀ + X.mulVec T then PMF.uniformOfFintype (Fin M → ZMod 2) T else 0) =
          if y₀ + X.mulVec T = z then (Fintype.card (Fin M → ZMod 2) : ℝ≥0∞)⁻¹ else 0 := by
      intro T
      by_cases h : y₀ + X.mulVec T = z
      · simp [h, PMF.uniformOfFintype_apply]
      · have h' : z ≠ y₀ + X.mulVec T := Ne.symm h
        simp [h, h']
    simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_congr rfl fun T _ => by
    by_cases h : z = y₀ + X.mulVec T <;> simp [h]).trans (hsum_eq.trans ?_)
  rw [hfiber_card z, hcard_tot, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  have hker_ne0 : (Fintype.card (LinearMap.ker f) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hker_top : (Fintype.card (LinearMap.ker f) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm ((Fintype.card (Fin t → ZMod 2) : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel hker_ne0 hker_top, one_mul]

/-- Matrix version of `uniform_mulVec_of_rank_eq`: for `d` target columns simultaneously, if
`X : Matrix (Fin t) (Fin M) (ZMod 2)` has rank `t`, then `T ↦ Y₀ + X * T` pushes the uniform
distribution on `Matrix (Fin M) (Fin d) (ZMod 2)` to the exact uniform distribution on
`Matrix (Fin t) (Fin d) (ZMod 2)`. -/
theorem uniform_mul_of_rank_eq {t M d : ℕ} {X : Matrix (Fin t) (Fin M) (ZMod 2)}
    (hrank : X.rank = t) (Y₀ : Matrix (Fin t) (Fin d) (ZMod 2)) :
    (PMF.uniformOfFintype (Matrix (Fin M) (Fin d) (ZMod 2))).map (fun T => Y₀ + X * T) =
      PMF.uniformOfFintype (Matrix (Fin t) (Fin d) (ZMod 2)) := by
  let eIn : Matrix (Fin M) (Fin d) (ZMod 2) ≃ (Fin d → Fin M → ZMod 2) :=
    { toFun := fun T j i => T i j
      invFun := fun cols => Matrix.of fun i j => cols j i
      left_inv := fun _ => by ext i j; rfl
      right_inv := fun _ => by funext j i; rfl }
  let eOut : Matrix (Fin t) (Fin d) (ZMod 2) ≃ (Fin d → Fin t → ZMod 2) :=
    { toFun := fun Y j i => Y i j
      invFun := fun cols => Matrix.of fun i j => cols j i
      left_inv := fun _ => by ext i j; rfl
      right_inv := fun _ => by funext j i; rfl }
  let fCols : (Fin d → Fin M → ZMod 2) → (Fin d → Fin t → ZMod 2) :=
    fun cols j => (fun i => Y₀ i j) + X.mulVec (cols j)
  have hcomm : (fun T : Matrix (Fin M) (Fin d) (ZMod 2) => Y₀ + X * T) =
      (eOut.symm : (Fin d → Fin t → ZMod 2) → Matrix (Fin t) (Fin d) (ZMod 2)) ∘
        (fCols ∘ (eIn : Matrix (Fin M) (Fin d) (ZMod 2) → Fin d → Fin M → ZMod 2)) := by
    funext T; ext i j
    simp [fCols, eIn, eOut, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcomm, ← PMF.map_comp, ← PMF.map_comp]
  have h1 : (PMF.uniformOfFintype (Matrix (Fin M) (Fin d) (ZMod 2))).map eIn =
      PMF.uniformOfFintype (Fin d → Fin M → ZMod 2) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eIn
  rw [h1, ← Cslib.Probability.PMF.pi_uniformOfFintype]
  have hfCols : (Cslib.Probability.PMF.pi
        (fun _ : Fin d => PMF.uniformOfFintype (Fin M → ZMod 2))).map fCols =
      Cslib.Probability.PMF.pi (fun j : Fin d =>
        (PMF.uniformOfFintype (Fin M → ZMod 2)).map
          (fun col => (fun i => Y₀ i j) + X.mulVec col)) :=
    (Cslib.Probability.PMF.pi_map (fun _ : Fin d => PMF.uniformOfFintype (Fin M → ZMod 2))
      (fun j col => (fun i => Y₀ i j) + X.mulVec col)).symm
  rw [hfCols]
  have hcol : (fun j : Fin d =>
      (PMF.uniformOfFintype (Fin M → ZMod 2)).map (fun col => (fun i => Y₀ i j) + X.mulVec col)) =
      fun _ => PMF.uniformOfFintype (Fin t → ZMod 2) :=
    funext fun j => uniform_mulVec_of_rank_eq hrank (fun i => Y₀ i j)
  rw [hcol, Cslib.Probability.PMF.pi_uniformOfFintype]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv eOut.symm

/-- **Good-event statistical-distance coupling**: if `F a = ν` whenever `G a` holds, then
`μ.bind F` is `CloseTo ν` within the failure probability `μ.toOuterMeasure {a | ¬G a}`. -/
theorem closeTo_bind_uniform_of_good_event {α β : Type*} [Finite α] (μ : PMF α) (G : α → Prop)
    (F : α → PMF β) (ν : PMF β) (hG : ∀ a, G a → F a = ν) :
    Cslib.Probability.CloseTo (μ.bind F) ν (μ.toOuterMeasure {a | ¬G a}) := by
  have := Fintype.ofFinite α
  classical
  refine Cslib.Probability.CloseTo.of_one_sub_mul_le fun b => ?_
  have hcompl : 1 - μ.toOuterMeasure {a | ¬G a} = μ.toOuterMeasure {a | G a} := by
    have hadd : μ.toOuterMeasure {a | G a} + μ.toOuterMeasure {a | ¬G a} = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
        ← Finset.sum_add_distrib]
      have hpoint : ∀ a : α,
          ({a | G a}.indicator μ a) + ({a | ¬G a}.indicator μ a) = μ a := fun a => by
        by_cases ha : G a <;> simp [Set.indicator, ha]
      simp_rw [hpoint, ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]
    have hnetop : μ.toOuterMeasure {a | ¬G a} ≠ ⊤ := by
      have hle : μ.toOuterMeasure {a | ¬G a} ≤ 1 := by
        calc
          μ.toOuterMeasure {a | ¬G a} ≤ μ.toOuterMeasure Set.univ :=
            μ.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    exact (ENNReal.sub_eq_of_eq_add hnetop hadd.symm)
  rw [hcompl, PMF.bind_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : G a
  · simp [Set.indicator, ha, hG a ha]
  · simp [Set.indicator, ha]

/-- Non-injectivity probability of `t` i.i.d. uniform draws from a finite type `α` is at most
`t^2 / |α|`, and conditioning any event `E` on injectivity multiplies its probability by at most
`2` whenever `2 * t^2 ≤ |α|`. -/
theorem prob_injective_le_two_mul_iid {α : Type*} [Fintype α] [Nonempty α]
    {t : ℕ} (ht : 2 * t ^ 2 ≤ Fintype.card α) (E : (Fin t → α) → Prop) [DecidablePred E] :
    ((Finset.univ.filter fun x : Fin t ↪ α => E x).card : ℝ) / (Fintype.card (Fin t ↪ α) : ℝ) ≤
      2 * (((Finset.univ.filter fun x : Fin t → α => E x).card : ℝ) /
        (Fintype.card (Fin t → α) : ℝ)) := by
  classical
  let N := Fintype.card α
  have hNpos : 0 < N := Fintype.card_pos
  have htN : t ≤ N := by nlinarith
  have hcard_emb : Fintype.card (Fin t ↪ α) = Nat.descFactorial N t := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have hcard_fun : Fintype.card (Fin t → α) = N ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hfilt_le : (Finset.univ.filter fun x : Fin t ↪ α => E x).card ≤
      (Finset.univ.filter fun x : Fin t → α => E x).card := by
    refine Finset.card_le_card_of_injOn (fun x : Fin t ↪ α => (x : Fin t → α)) ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      exact DFunLike.coe_injective hEq
  have hratio_ge : (1 / 2 : ℝ) ≤ (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t := by
    have hprod : (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t =
        ∏ r ∈ Finset.range t, (1 - (r : ℝ) / (N : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : (N : ℝ) ^ t = ∏ _r ∈ Finset.range t, (N : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans htN
      rw [Nat.cast_sub hrN]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      field_simp [hNne]
    rw [hprod]
    have h1sub : ∀ m ≤ t, 1 - ∏ r ∈ Finset.range m, (1 - (r : ℝ) / (N : ℝ)) ≤
        ∑ r ∈ Finset.range m, (r : ℝ) / (N : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hih := ih (Nat.le_of_succ_le hm)
        have hle1 : ∏ r ∈ Finset.range m, (1 - (r : ℝ) / (N : ℝ)) ≤ 1 :=
          Finset.prod_le_one₀
            (fun r hr => by
              have hle : (r : ℝ) / (N : ℝ) ≤ 1 :=
                (div_le_one (by exact_mod_cast hNpos)).mpr
                  (by exact_mod_cast (Finset.mem_range.mp hr).le.trans (by omega : m ≤ N))
              linarith)
            (fun r _ => by linarith [show (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) by positivity])
        have hm0 : 0 ≤ (m : ℝ) / (N : ℝ) := by positivity
        nlinarith
    have hsum_le : ∑ r ∈ Finset.range t, (r : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [← Finset.sum_div, div_le_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < (N : ℝ))]
      have hs : ∑ r ∈ Finset.range t, (r : ℝ) ≤ (t : ℝ) ^ 2 := by
        calc
          ∑ r ∈ Finset.range t, (r : ℝ) ≤ ∑ _r ∈ Finset.range t, (t : ℝ) :=
            Finset.sum_le_sum fun r hr => by exact_mod_cast (Finset.mem_range.mp hr).le
          _ = (t : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
      have h2t : 2 * (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast ht
      linarith
    linarith [h1sub t le_rfl]
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N t : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr htN
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ t := by positivity
  rw [hcard_emb, hcard_fun, Nat.cast_pow]
  have hnum_le : ((Finset.univ.filter fun x : Fin t ↪ α => E x).card : ℝ) ≤
      ((Finset.univ.filter fun x : Fin t → α => E x).card : ℝ) := by exact_mod_cast hfilt_le
  have hden_ge : (N : ℝ) ^ t ≤ 2 * (Nat.descFactorial N t : ℝ) := by
    rw [le_div_iff₀ hpow_pos] at hratio_ge
    linarith
  calc
    ((Finset.univ.filter fun x : Fin t ↪ α => E x).card : ℝ) / (Nat.descFactorial N t : ℝ)
      ≤ ((Finset.univ.filter fun x : Fin t → α => E x).card : ℝ) / (Nat.descFactorial N t : ℝ) :=
        div_le_div_of_nonneg_right hnum_le hdesc_pos.le
    _ ≤ 2 * (((Finset.univ.filter fun x : Fin t → α => E x).card : ℝ) / (N : ℝ) ^ t) := by
        rw [mul_div_assoc', div_le_div_iff₀ hdesc_pos hpow_pos]
        have hcard_nn : (0 : ℝ) ≤ ((Finset.univ.filter fun x : Fin t → α => E x).card : ℝ) :=
          Nat.cast_nonneg _
        nlinarith

/-! ### Odd-Parity Bin Counts and Single-Block MGF -/

/-- Number of bins `a : Fin m → Bool` whose parity (shifted by `p₀ a`) after throwing `w` balls
`y : Fin w → Fin m → Bool` is `1 ∈ ZMod 2`. -/
def shiftedOddBinCount {m w : ℕ} (p₀ : (Fin m → Bool) → ZMod 2)
    (y : Fin w → Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun a : Fin m → Bool =>
    p₀ a + (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) ≠ 0).card

/-- Unshifted odd-parity bin count `N(y)` for `w` balls thrown into `2^m` bins. -/
def oddBinCount {m w : ℕ} (y : Fin w → Fin m → Bool) : ℕ :=
  shiftedOddBinCount 0 y

theorem oddBinCount_eq {m w : ℕ} (y : Fin w → Fin m → Bool) :
    oddBinCount y =
      (Finset.univ.filter fun a : Fin m → Bool =>
        (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) ≠ 0).card := by
  unfold oddBinCount shiftedOddBinCount
  congr 1; ext a; simp

theorem oddBinCount_le {m w : ℕ} (y : Fin w → Fin m → Bool) :
    oddBinCount y ≤ 2 ^ m := by
  rw [oddBinCount_eq]
  calc
    (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin m → Bool)).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ m := by simp [Fintype.card_bool, Fintype.card_fin]

/-- Single-block MGF `M_1(m, w, λ) = \mathbb{E}_y[\exp(-λ N(y) / 2^m)]` for `w` i.i.d. uniform
balls in `{0, 1}^m`. -/
noncomputable def oddBinMGF (m w : ℕ) (lam : ℝ) : ℝ :=
  ∑ y : Fin w → Fin m → Bool,
    (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
      Real.exp (-lam * (oddBinCount y : ℝ) / (2 : ℝ) ^ m)

theorem oddBinMGF_eq (m w : ℕ) (lam : ℝ) :
    oddBinMGF m w lam =
      ∑ y : Fin w → Fin m → Bool,
        (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
          Real.exp (-lam * (oddBinCount y : ℝ) / (2 : ℝ) ^ m) := by
  rfl

theorem oddBinMGF_nonneg (m w : ℕ) (lam : ℝ) : 0 ≤ oddBinMGF m w lam :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

theorem oddBinMGF_anti {m w : ℕ} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    oddBinMGF m w lam₂ ≤ oddBinMGF m w lam₁ := by
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Real.exp_le_exp.mpr ?_
  have hden : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  nlinarith [Nat.cast_nonneg (α := ℝ) (oddBinCount y)]

theorem oddBinMGF_one (m : ℕ) (lam : ℝ) :
    oddBinMGF m 1 lam = Real.exp (-lam / (2 : ℝ) ^ m) := by
  have h1 : ∀ y : Fin 1 → Fin m → Bool, oddBinCount y = 1 := by
    intro y
    unfold oddBinCount shiftedOddBinCount
    have hfilt : (Finset.univ.filter fun a : Fin m → Bool =>
        (0 : (Fin m → Bool) → ZMod 2) a +
          (∑ i : Fin 1, if y i = a then (1 : ZMod 2) else 0) ≠ 0) = {y 0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one, Pi.zero_apply,
        zero_add, Finset.mem_singleton]
      by_cases h : y 0 = a
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hfilt, Finset.card_singleton]
  simp only [oddBinMGF, h1, Nat.cast_one, mul_one, ← Finset.sum_mul]
  have hsum1 : ∑ y : Fin 1 → Fin m → Bool,
      (PMF.uniformOfFintype (Fin 1 → Fin m → Bool) y).toReal = 1 := by
    have hne : ∀ y ∈ (Finset.univ : Finset (Fin 1 → Fin m → Bool)),
        PMF.uniformOfFintype (Fin 1 → Fin m → Bool) y ≠ ⊤ := fun y _ => PMF.apply_ne_top _ y
    rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  rw [hsum1, one_mul]

/-! ### Bound 1: Universal Zero-Avoidance (`Pr[N(y) = 0] ≤ 1 / 2^m`) -/

private theorem sum_zmod2_oddBinCount {m w : ℕ} (y : Fin w → Fin m → Bool) :
    (∑ a : Fin m → Bool, ∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) = (w : ZMod 2) := by
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin w, (∑ a : Fin m → Bool, if y i = a then (1 : ZMod 2) else 0) = 1 := by
    intro i
    rw [Finset.sum_ite_eq Finset.univ (y i)]
    simp
  simp [hinner]

/-- For every `w ≥ 1`, the probability that `w` i.i.d. uniform balls in `{0, 1}^m` produce zero
odd-parity bins is at most `1 / 2^m`. -/
theorem oddBin_prob_zero_le {m w : ℕ} (hw : 1 ≤ w) :
    (∑ y : Fin w → Fin m → Bool,
      if oddBinCount y = 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) ≤
      1 / (2 : ℝ) ^ m := by
  classical
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rcases Nat.even_or_odd w with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- Even `w ≥ 2`: peel off the last ball `y (Fin.last w')` (`w' = w - 1` is odd).
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    have hw'_odd : Odd w' := by
      refine ⟨r - 1, ?_⟩; omega
    let splitEquiv : (Fin (w' + 1) → Fin m → Bool) ≃
        (Fin w' → Fin m → Bool) × (Fin m → Bool) :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last w'))
        invFun := fun p => Fin.snoc (α := fun _ => Fin m → Bool) p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ _
        right_inv := fun ⟨z, b⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    -- For every prefix `z : Fin w' → Fin m → Bool`, at most ONE last ball `b` can make `N = 0`.
    have hat_most_one : ∀ z : Fin w' → Fin m → Bool,
        (Finset.univ.filter fun b : Fin m → Bool =>
          oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b) = 0).card ≤ 1 := by
      intro z
      refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
      have h1 : oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b₁) = 0 :=
        (Finset.mem_filter.mp hb₁).2
      have h2 : oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b₂) = 0 :=
        (Finset.mem_filter.mp hb₂).2
      have hall : ∀ (b : Fin m → Bool),
          oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b) = 0 →
          ∀ a : Fin m → Bool,
            (∑ i : Fin w', if z i = a then (1 : ZMod 2) else 0) +
              (if b = a then (1 : ZMod 2) else 0) = 0 := by
        intro b hb a
        unfold oddBinCount shiftedOddBinCount at hb
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
        have ha := hb (Finset.mem_univ a)
        push Not at ha
        rw [Pi.zero_apply, zero_add, Fin.sum_univ_castSucc] at ha
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using ha
      by_contra hne
      have heq1 := hall b₁ h1 b₁
      have heq2 := hall b₂ h2 b₁
      simp only [↓reduceIte, Ne.symm hne, add_zero] at heq1 heq2
      rw [heq2, zero_add] at heq1
      exact one_ne_zero heq1
    have hcard_zero : (Finset.univ.filter fun y : Fin (w' + 1) → Fin m → Bool =>
        oddBinCount y = 0).card ≤ (2 ^ m) ^ w' := by
      have hbij : (Finset.univ.filter fun y : Fin (w' + 1) → Fin m → Bool =>
          oddBinCount y = 0).card =
          ∑ z : Fin w' → Fin m → Bool,
            (Finset.univ.filter fun b : Fin m → Bool =>
              oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b) = 0).card := by
        rw [Finset.card_filter, ← Fintype.sum_equiv splitEquiv.symm
          (fun p : (Fin w' → Fin m → Bool) × (Fin m → Bool) =>
            if oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) p.1 p.2) = 0 then 1 else 0)
          (fun y => if oddBinCount y = 0 then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
      rw [hbij]
      calc
        ∑ z : Fin w' → Fin m → Bool,
            (Finset.univ.filter fun b : Fin m → Bool =>
              oddBinCount (Fin.snoc (α := fun _ => Fin m → Bool) z b) = 0).card
          ≤ ∑ _z : Fin w' → Fin m → Bool, 1 := Finset.sum_le_sum fun z _ => hat_most_one z
        _ = (2 ^ m) ^ w' := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardB, Fintype.card_fin,
              smul_eq_mul, mul_one]
    have hsum_eq : (∑ y : Fin (w' + 1) → Fin m → Bool,
        if oddBinCount y = 0 then
          (PMF.uniformOfFintype (Fin (w' + 1) → Fin m → Bool) y).toReal
        else 0) =
        ((Finset.univ.filter fun y : Fin (w' + 1) → Fin m → Bool =>
          oddBinCount y = 0).card : ℝ) / ((2 : ℝ) ^ m) ^ (w' + 1) := by
      have hval : ∀ y : Fin (w' + 1) → Fin m → Bool,
          (PMF.uniformOfFintype (Fin (w' + 1) → Fin m → Bool) y).toReal =
            (((2 : ℝ) ^ m) ^ (w' + 1))⁻¹ := fun y => by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Fintype.card_fun, hcardB, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hval, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcard_r : ((Finset.univ.filter fun y : Fin (w' + 1) → Fin m → Bool =>
        oddBinCount y = 0).card : ℝ) ≤ ((2 : ℝ) ^ m) ^ w' := by exact_mod_cast hcard_zero
    rw [pow_succ]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith [pow_nonneg h2pos.le w']
  · -- Odd `w`: `oddBinCount y` is NEVER `0`.
    have hnever : ∀ y : Fin w → Fin m → Bool, oddBinCount y ≠ 0 := by
      intro y h0
      unfold oddBinCount shiftedOddBinCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hall0 : ∀ a : Fin m → Bool,
          (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) = 0 := fun a => by
        have ha := h0 (Finset.mem_univ a)
        push Not at ha
        simpa using ha
      have hsum0 : (w : ZMod 2) = 0 := by
        rw [← sum_zmod2_oddBinCount y]
        exact Finset.sum_eq_zero fun a _ => hall0 a
      rw [hr] at hsum0
      push_cast at hsum0
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, zero_add] at hsum0
      exact one_ne_zero hsum0
    have hzero : (∑ y : Fin w → Fin m → Bool,
        if oddBinCount y = 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) =
        0 := Finset.sum_eq_zero fun y _ => by simp [hnever y]
    rw [hzero]
    positivity

private theorem sum_uniform_bitMat_toReal_eq_one (m w : ℕ) :
    ∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal = 1 := by
  have hne : ∀ y ∈ (Finset.univ : Finset (Fin w → Fin m → Bool)),
      PMF.uniformOfFintype (Fin w → Fin m → Bool) y ≠ ⊤ := fun y _ => PMF.apply_ne_top _ y
  rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
    PMF.tsum_coe, ENNReal.toReal_one]

/-- Universal single-block MGF bound (valid for all `w ≥ 1`, `λ ≥ 0`):
`M_1(m, w, λ) ≤ 2^{-m} + (1 - 2^{-m}) exp(-λ / 2^m)`. -/
theorem oddBinMGF_le_one_div_add {m w : ℕ} (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤
      1 / (2 : ℝ) ^ m + (1 - 1 / (2 : ℝ) ^ m) * Real.exp (-lam / (2 : ℝ) ^ m) := by
  let q := ∑ y : Fin w → Fin m → Bool,
    if oddBinCount y = 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0
  have hsum1 := sum_uniform_bitMat_toReal_eq_one m w
  have hpoint : ∀ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        Real.exp (-lam * (oddBinCount y : ℝ) / (2 : ℝ) ^ m) ≤
        (if oddBinCount y = 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) +
        (if oddBinCount y ≠ 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) *
          Real.exp (-lam / (2 : ℝ) ^ m) := by
    intro y
    by_cases h0 : oddBinCount y = 0
    · simp [h0]
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      have hge1 : (1 : ℝ) ≤ (oddBinCount y : ℝ) := by exact_mod_cast (by omega : 1 ≤ oddBinCount y)
      have hden : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff_of_pos_right hden]
      nlinarith
  have hcompl : (∑ y : Fin w → Fin m → Bool,
      if oddBinCount y ≠ 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) =
      1 - q := by
    have hadd : q + (∑ y : Fin w → Fin m → Bool,
        if oddBinCount y ≠ 0 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) =
        1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_congr rfl fun y _ => by by_cases h : oddBinCount y = 0 <;> simp [h]
    linarith
  have hle_q : oddBinMGF m w lam ≤ q + (1 - q) * Real.exp (-lam / (2 : ℝ) ^ m) := by
    calc
      oddBinMGF m w lam
        ≤ ∑ y : Fin w → Fin m → Bool,
            ((if oddBinCount y = 0 then
                (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) +
             (if oddBinCount y ≠ 0 then
                (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) *
               Real.exp (-lam / (2 : ℝ) ^ m)) := Finset.sum_le_sum fun y _ => hpoint y
      _ = q + (1 - q) * Real.exp (-lam / (2 : ℝ) ^ m) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcompl]
  have hq : q ≤ 1 / (2 : ℝ) ^ m := oddBin_prob_zero_le hw
  have hexp_le1 : Real.exp (-lam / (2 : ℝ) ^ m) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  nlinarith

/-! ### Bound 2: Small-Weight Collision MGF Bound (`2 ≤ w ≤ 2^m / 100`) -/

/-- Number of balls colliding with an earlier ball: `C(y) = #{i | ∃ j < i, y j = y i}`. -/
private def collisionCount {m w : ℕ} (y : Fin w → Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin w => ∃ j : Fin w, j < i ∧ y j = y i).card

/-- Deterministic collision lower bound: `w ≤ oddBinCount y + 2 * collisionCount y`. -/
private theorem oddBinCount_add_two_collisions_ge {m w : ℕ} (y : Fin w → Fin m → Bool) :
    w ≤ oddBinCount y + 2 * collisionCount y := by
  classical
  let U : Finset (Fin m → Bool) := Finset.univ.image y
  -- Each distinct bin `a ∈ U` has a unique minimum index `i`, which is non-colliding.
  have hU_card : U.card + collisionCount y = w := by
    let nonColl : Finset (Fin w) := Finset.univ.filter fun i : Fin w =>
      ¬∃ j : Fin w, j < i ∧ y j = y i
    have hnc : nonColl.card + collisionCount y = w := by
      have hdisj : Disjoint nonColl (Finset.univ.filter fun i : Fin w =>
          ∃ j : Fin w, j < i ∧ y j = y i) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : nonColl ∪ (Finset.univ.filter fun i : Fin w =>
          ∃ j : Fin w, j < i ∧ y j = y i) = Finset.univ := by
        ext i; simp only [nonColl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em' _
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have hbij : nonColl.card = U.card := by
      refine Finset.card_bij (fun i _ => y i) ?_ ?_ ?_
      · intro i _; exact Finset.mem_image_of_mem y (Finset.mem_univ i)
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact absurd ⟨i₁, hlt, hEq⟩ h2
        · rfl
        · exact absurd ⟨i₂, hgt, hEq.symm⟩ h1
      · intro a ha
        have hne : (Finset.univ.filter fun i : Fin w => y i = a).Nonempty := by
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let i0 := (Finset.univ.filter fun i : Fin w => y i = a).min' hne
        have hi0_mem := Finset.min'_mem _ hne
        have hyi0 : y i0 = a := (Finset.mem_filter.mp hi0_mem).2
        refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hyi0⟩
        rintro ⟨j, hjlt, hjEq⟩
        have hj_mem : j ∈ Finset.univ.filter fun i : Fin w => y i = a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjEq.trans hyi0⟩
        exact not_lt_of_ge (Finset.min'_le _ j hj_mem) hjlt
    omega
  -- Every bin in `U` has multiplicity `≥ 1`, and even-multiplicity bins have multiplicity `≥ 2`.
  let oddBins : Finset (Fin m → Bool) := Finset.univ.filter fun a : Fin m → Bool =>
    (0 : ZMod 2) + (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) ≠ 0
  have hodd_sub : oddBins ⊆ U := by
    intro a ha
    have hne := (Finset.mem_filter.mp ha).2
    rw [zero_add] at hne
    by_contra hnot
    have hall0 : ∀ i : Fin w, (if y i = a then (1 : ZMod 2) else 0) = 0 := fun i => by
      have hne_a : y i ≠ a := fun h => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      simp [hne_a]
    exact hne (Finset.sum_eq_zero fun i _ => hall0 i)
  have hsum_mult : ∑ a ∈ U, (Finset.univ.filter fun i : Fin w => y i = a).card = w := by
    rw [← Finset.card_biUnion]
    · have hEq : U.biUnion (fun a => Finset.univ.filter fun i : Fin w => y i = a) =
          Finset.univ := by
        ext i; simp [U]
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hlower : ∑ a ∈ U, (if a ∈ oddBins then 1 else 2) ≤
      ∑ a ∈ U, (Finset.univ.filter fun i : Fin w => y i = a).card := by
    refine Finset.sum_le_sum fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨i₀, _, rfl⟩
    have hpos : 1 ≤ (Finset.univ.filter fun i : Fin w => y i = y i₀).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    by_cases ho : y i₀ ∈ oddBins
    · simp [ho, hpos]
    · simp only [ho, ↓reduceIte]
      have hz : (∑ i : Fin w, if y i = y i₀ then (1 : ZMod 2) else 0) = 0 := by
        by_contra hne
        exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hne⟩)
      have hcard_zmod : ((Finset.univ.filter fun i : Fin w => y i = y i₀).card : ZMod 2) = 0 := by
        simpa [Finset.sum_boole] using hz
      have hdvd : 2 ∣ (Finset.univ.filter fun i : Fin w => y i = y i₀).card :=
        (ZMod.natCast_eq_zero_iff _ 2).mp hcard_zmod
      rcases hdvd with ⟨k, hk⟩
      omega
  have hsum_if : ∑ a ∈ U, (if a ∈ oddBins then 1 else 2) = 2 * U.card - oddBins.card := by
    have hrew : ∀ a ∈ U, (if a ∈ oddBins then 1 else 2) + (if a ∈ oddBins then 1 else 0) = 2 :=
      fun a _ => by split_ifs <;> rfl
    have hadd : (∑ a ∈ U, (if a ∈ oddBins then 1 else 2)) +
        (∑ a ∈ U, (if a ∈ oddBins then 1 else 0)) = 2 * U.card := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ a ∈ U, ((if a ∈ oddBins then 1 else 2) + (if a ∈ oddBins then 1 else 0))
          = ∑ _a ∈ U, 2 := Finset.sum_congr rfl hrew
        _ = 2 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hinter : ∑ a ∈ U, (if a ∈ oddBins then 1 else 0) = oddBins.card := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hodd_sub]
    have hle : oddBins.card ≤ U.card := Finset.card_le_card hodd_sub
    omega
  have hle_odd : oddBins.card ≤ U.card := Finset.card_le_card hodd_sub
  change w ≤ oddBins.card + 2 * collisionCount y
  omega

/-- Sequential MGF upper bound on the collision count `C(y)`:
`\mathbb{E}[\exp(u C(y))] \le (1 + (w / 2^m) (e^u - 1))^w` for all `u ≥ 0`. -/
private theorem collisionCount_mgf_le {m w : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        Real.exp (u * (collisionCount y : ℝ))) ≤
      (1 + ((w : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) ^ w := by
  classical
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have heu : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  -- Generalize the bound parameter `W ≥ w` so the induction preserves the base.
  suffices hgen : ∀ (k W : ℕ), k ≤ W →
      (∑ y : Fin k → Fin m → Bool,
        (PMF.uniformOfFintype (Fin k → Fin m → Bool) y).toReal *
          Real.exp (u * (collisionCount y : ℝ))) ≤
        (1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) ^ k from hgen w w le_rfl
  intro k W hkW
  induction k with
  | zero =>
    have hc0 : ∀ y : Fin 0 → Fin m → Bool, collisionCount y = 0 := fun y => by
      simp [collisionCount]
    simp only [hc0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, pow_zero]
    have hne : ∀ y ∈ (Finset.univ : Finset (Fin 0 → Fin m → Bool)),
        PMF.uniformOfFintype (Fin 0 → Fin m → Bool) y ≠ ⊤ := fun y _ => PMF.apply_ne_top _ y
    rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  | succ k ih =>
    let splitEquiv : (Fin (k + 1) → Fin m → Bool) ≃
        (Fin k → Fin m → Bool) × (Fin m → Bool) :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => Fin m → Bool) p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last _ _
          · exact Fin.snoc_castSucc _ _ _
        right_inv := fun ⟨z, b⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    have hcoll_snoc : ∀ (z : Fin k → Fin m → Bool) (b : Fin m → Bool),
        collisionCount (Fin.snoc (α := fun _ => Fin m → Bool) z b) =
          collisionCount z + if b ∈ Finset.univ.image z then 1 else 0 := by
      intro z b
      unfold collisionCount
      let s := Finset.univ.filter fun i : Fin (k + 1) =>
        ∃ j : Fin (k + 1), j < i ∧
          Fin.snoc (α := fun _ => Fin m → Bool) z b j =
            Fin.snoc (α := fun _ => Fin m → Bool) z b i
      have hlast_iff : Fin.last k ∈ s ↔ b ∈ Finset.univ.image z := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨j, hjlt, hjEq⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j hjlt hjEq
          · intro h; exact absurd h (lt_irrefl _)
          · intro _ hEq
            rw [Fin.snoc_castSucc, Fin.snoc_last] at hEq
            exact ⟨j', hEq⟩
        · rintro ⟨j', hj'⟩
          refine ⟨j'.castSucc, Fin.castSucc_lt_last j', ?_⟩
          rw [Fin.snoc_castSucc, Fin.snoc_last, hj']
      have herase : (s.erase (Fin.last k)).card =
          (Finset.univ.filter fun i : Fin k => ∃ j : Fin k, j < i ∧ z j = z i).card := by
        refine Finset.card_bij (fun i hi => Fin.castPred i (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
        · intro i hi
          have hne : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
          have his : i ∈ s := (Finset.mem_erase.mp hi).2
          rcases (Finset.mem_filter.mp his).2 with ⟨j, hjlt, hjEq⟩
          have hjne : j ≠ Fin.last k := fun h => by
            subst h; exact not_lt_of_ge (Fin.le_last i) hjlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castPred j hjne, ?_, ?_⟩
          · exact Fin.castPred_lt_castPred_iff.mpr hjlt
          · have hi_eq : (Fin.castPred i hne).castSucc = i := Fin.castSucc_castPred i hne
            have hj_eq : (Fin.castPred j hjne).castSucc = j := Fin.castSucc_castPred j hjne
            rw [← hj_eq, ← hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc] at hjEq
            exact hjEq
        · intro i₁ hi₁ i₂ hi₂ hEq
          have h1 := (Finset.mem_erase.mp hi₁).1
          have h2 := (Finset.mem_erase.mp hi₂).1
          rw [← Fin.castSucc_castPred i₁ h1, ← Fin.castSucc_castPred i₂ h2, hEq]
        · intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨j, hjlt, hjEq⟩
          refine ⟨i.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.castSucc,
              Fin.castSucc_lt_castSucc_iff.mpr hjlt, by
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hjEq⟩⟩,
            Fin.castPred_castSucc⟩
      by_cases hb : b ∈ Finset.univ.image z
      · have hm : Fin.last k ∈ s := hlast_iff.mpr hb
        simp only [hb, ↓reduceIte]
        have := Finset.card_erase_add_one hm
        change s.card = _
        omega
      · have hm : Fin.last k ∉ s := mt hlast_iff.mp hb
        simp only [hb, ↓reduceIte, add_zero]
        rw [Finset.erase_eq_of_notMem hm] at herase
        exact herase
    have hsplit : (∑ y : Fin (k + 1) → Fin m → Bool,
        (PMF.uniformOfFintype (Fin (k + 1) → Fin m → Bool) y).toReal *
          Real.exp (u * (collisionCount y : ℝ))) =
        ∑ z : Fin k → Fin m → Bool,
          (PMF.uniformOfFintype (Fin k → Fin m → Bool) z).toReal *
            Real.exp (u * (collisionCount z : ℝ)) *
            (∑ b : Fin m → Bool,
              ((2 : ℝ) ^ m)⁻¹ *
                Real.exp (u * (if b ∈ Finset.univ.image z then (1 : ℝ) else 0))) := by
      rw [← Fintype.sum_equiv splitEquiv.symm
        (fun p : (Fin k → Fin m → Bool) × (Fin m → Bool) =>
          (PMF.uniformOfFintype (Fin (k + 1) → Fin m → Bool)
            (Fin.snoc (α := fun _ => Fin m → Bool) p.1 p.2)).toReal *
            Real.exp (u * (collisionCount (Fin.snoc (α := fun _ => Fin m → Bool) p.1 p.2) : ℝ)))
        _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpmf : (PMF.uniformOfFintype (Fin (k + 1) → Fin m → Bool)
            (Fin.snoc (α := fun _ => Fin m → Bool) z b)).toReal =
          (PMF.uniformOfFintype (Fin k → Fin m → Bool) z).toReal * ((2 : ℝ) ^ m)⁻¹ := by
        rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun,
          hcardB, Fintype.card_fun, hcardB, Fintype.card_fin, Fintype.card_fin, pow_succ,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv]
      rw [hpmf, hcoll_snoc z b, Nat.cast_add, mul_add, Real.exp_add]
      by_cases hb : b ∈ Finset.univ.image z <;> simp [hb] <;> ring
    have hinner : ∀ z : Fin k → Fin m → Bool,
        (∑ b : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * Real.exp (u * (if b ∈ Finset.univ.image z then (1 : ℝ) else 0))) ≤
          1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1) := by
      intro z
      let U : Finset (Fin m → Bool) := Finset.univ.image z
      have hUle : (U.card : ℝ) ≤ (W : ℝ) := by
        have h1 : U.card ≤ k := (Finset.card_image_le).trans (by simp)
        exact_mod_cast h1.trans (Nat.le_of_succ_le hkW)
      have hrew : ∀ b : Fin m → Bool,
          Real.exp (u * (if b ∈ U then (1 : ℝ) else 0)) =
            1 + (if b ∈ U then Real.exp u - 1 else 0) := fun b => by
        by_cases hb : b ∈ U <;> simp [hb]
      rw [← Finset.mul_sum]
      change ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, Real.exp (u * if b ∈ U then (1 : ℝ) else 0) ≤ _
      simp only [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardB,
        nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Nat.cast_pow, Nat.cast_ofNat,
        mul_add, inv_mul_cancel₀ (by positivity : ((2 : ℝ) ^ m) ≠ 0)]
      have hdiv : ((2 : ℝ) ^ m)⁻¹ * ((U.card : ℝ) * (Real.exp u - 1)) =
          ((U.card : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1) := by ring
      rw [hdiv]
      have hle_div : (U.card : ℝ) / (2 : ℝ) ^ m ≤ (W : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hUle (by positivity)
      nlinarith
    rw [hsplit, pow_succ]
    calc
      ∑ z : Fin k → Fin m → Bool,
          (PMF.uniformOfFintype (Fin k → Fin m → Bool) z).toReal *
            Real.exp (u * (collisionCount z : ℝ)) *
            (∑ b : Fin m → Bool,
              ((2 : ℝ) ^ m)⁻¹ * Real.exp (u * (if b ∈ Finset.univ.image z then (1 : ℝ) else 0)))
        ≤ ∑ z : Fin k → Fin m → Bool,
            (PMF.uniformOfFintype (Fin k → Fin m → Bool) z).toReal *
              Real.exp (u * (collisionCount z : ℝ)) *
              (1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hinner z)
            (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      _ = (∑ z : Fin k → Fin m → Bool,
            (PMF.uniformOfFintype (Fin k → Fin m → Bool) z).toReal *
              Real.exp (u * (collisionCount z : ℝ))) *
            (1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) := by rw [← Finset.sum_mul]
      _ ≤ (1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) ^ k *
            (1 + ((W : ℝ) / (2 : ℝ) ^ m) * (Real.exp u - 1)) :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hkW)) (by positivity)

/-- **Small-weight single-block MGF bound** (`2 ≤ w ≤ 2^m / 100`):
For `0 ≤ θ ≤ (1 / 2) * log(2^m / (4 w))`,
`M_1(m, w, θ * 2^m) ≤ exp(-(3 / 4) * θ * w)`. -/
theorem oddBinMGF_le_exp_small_w {m w : ℕ} (hw2 : 2 ≤ w) (hwB : 100 * w ≤ 2 ^ m)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθmax : θ ≤ (1 / 2 : ℝ) * Real.log ((2 : ℝ) ^ m / (4 * (w : ℝ)))) :
    oddBinMGF m w (θ * (2 : ℝ) ^ m) ≤ Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ)) := by
  let B : ℝ := (2 : ℝ) ^ m
  have hBpos : 0 < B := by positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hB_ge : 100 * (w : ℝ) ≤ B := by
    change 100 * (w : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast hwB
  have hdet : ∀ y : Fin w → Fin m → Bool,
      Real.exp (-(θ * B) * (oddBinCount y : ℝ) / B) ≤
        Real.exp (-θ * (w : ℝ)) * Real.exp ((2 * θ) * (collisionCount y : ℝ)) := by
    intro y
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcancel : -(θ * B) * (oddBinCount y : ℝ) / B = -θ * (oddBinCount y : ℝ) := by
      field_simp [hBpos.ne']
    rw [hcancel]
    have hge : (w : ℝ) ≤ (oddBinCount y : ℝ) + 2 * (collisionCount y : ℝ) := by
      exact_mod_cast oddBinCount_add_two_collisions_ge y
    nlinarith
  have hmgf_step : oddBinMGF m w (θ * B) ≤
      Real.exp (-θ * (w : ℝ)) * (1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1)) ^ w := by
    calc
      oddBinMGF m w (θ * B)
        ≤ ∑ y : Fin w → Fin m → Bool,
            (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
              (Real.exp (-θ * (w : ℝ)) * Real.exp ((2 * θ) * (collisionCount y : ℝ))) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdet y) ENNReal.toReal_nonneg
      _ = Real.exp (-θ * (w : ℝ)) *
            ∑ y : Fin w → Fin m → Bool,
              (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
                Real.exp ((2 * θ) * (collisionCount y : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp (-θ * (w : ℝ)) * (1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1)) ^ w :=
          mul_le_mul_of_nonneg_left (collisionCount_mgf_le (by linarith)) (Real.exp_pos _).le
  -- Bound `(w / B) * (exp(2θ) - 1) ≤ θ / 4` using convexity of `exp` on `[0, 2 θ_max]`.
  let M : ℝ := Real.log (B / (4 * (w : ℝ)))
  have h25 : (25 : ℝ) ≤ B / (4 * (w : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hM_ge : (3 : ℝ) ≤ M := by
    have he3 : Real.exp 3 ≤ 25 := by
      have h1 := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have he1 : Real.exp 1 ≤ 275 / 100 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
        norm_num at h1; linarith
      have hpow : (Real.exp 1) ^ 3 ≤ (275 / 100 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢; linarith
    calc
      (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ ≤ Real.log (B / (4 * (w : ℝ))) := Real.log_le_log (Real.exp_pos 3) (he3.trans h25)
  have h2θ_le_M : 2 * θ ≤ M := by linarith
  have hconv_exp : Real.exp (2 * θ) - 1 ≤ (2 * θ / M) * (Real.exp M - 1) := by
    have hMpos : 0 < M := by linarith
    have ht0 : 0 ≤ 2 * θ / M := div_nonneg (by linarith) hMpos.le
    have ht1 : 2 * θ / M ≤ 1 := (div_le_one hMpos).mpr h2θ_le_M
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M)
      (by linarith : 0 ≤ 1 - 2 * θ / M) ht0 (by ring)
    have harg : (1 - 2 * θ / M) • (0 : ℝ) + (2 * θ / M) • M = 2 * θ := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ _ hMpos.ne'
    rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hcvx
    linarith
  have hexpM : Real.exp M = B / (4 * (w : ℝ)) := Real.exp_log (by positivity)
  have hfrac_le : ((w : ℝ) / B) * (Real.exp (2 * θ) - 1) ≤ θ / 4 := by
    have hstep1 : ((w : ℝ) / B) * (Real.exp (2 * θ) - 1) ≤
        ((w : ℝ) / B) * ((2 * θ / M) * (B / (4 * (w : ℝ)) - 1)) := by
      rw [← hexpM]
      exact mul_le_mul_of_nonneg_left hconv_exp (by positivity)
    have hstep2 : ((w : ℝ) / B) * ((2 * θ / M) * (B / (4 * (w : ℝ)) - 1)) ≤
        ((w : ℝ) / B) * ((2 * θ / M) * (B / (4 * (w : ℝ)))) := by
      have hnn : 0 ≤ ((w : ℝ) / B) * (2 * θ / M) := by
        have hMpos : 0 < M := by linarith
        positivity
      nlinarith
    have hcancel : ((w : ℝ) / B) * ((2 * θ / M) * (B / (4 * (w : ℝ)))) = θ / (2 * M) := by
      field_simp [hBpos.ne', hw_pos.ne']
      ring
    have h2M : θ / (2 * M) ≤ θ / 4 := by
      have hMpos : 0 < M := by linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpow_le : (1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1)) ^ w ≤
      Real.exp ((1 / 4 : ℝ) * θ * (w : ℝ)) := by
    have h1 : 1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1) ≤ Real.exp (θ / 4) := by
      have h2 := Real.add_one_le_exp (θ / 4)
      linarith
    have hnn : 0 ≤ 1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1) := by
      have : 0 ≤ Real.exp (2 * θ) - 1 := by linarith [Real.add_one_le_exp (2 * θ)]
      positivity
    calc
      (1 + ((w : ℝ) / B) * (Real.exp (2 * θ) - 1)) ^ w
        ≤ (Real.exp (θ / 4)) ^ w := pow_le_pow_left₀ hnn h1 w
      _ = Real.exp ((1 / 4 : ℝ) * θ * (w : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    oddBinMGF m w (θ * B)
      ≤ Real.exp (-θ * (w : ℝ)) * Real.exp ((1 / 4 : ℝ) * θ * (w : ℝ)) :=
        hmgf_step.trans (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    _ = Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-! ### Bound 3: Moderate- and Large-Weight McDiarmid Bounds -/

private theorem shiftedOddBinCount_hasBoundedDifferences {m w : ℕ}
    (p₀ : (Fin m → Bool) → ZMod 2) :
    Cslib.Probability.HasBoundedDifferences
      (fun y : Fin w → Fin m → Bool => (shiftedOddBinCount p₀ y : ℝ)) (fun _ => 2) := by
  classical
  intro y i b
  let S₁ := Finset.univ.filter fun a : Fin m → Bool =>
    p₀ a + (∑ j : Fin w, if Function.update y i b j = a then (1 : ZMod 2) else 0) ≠ 0
  let S₂ := Finset.univ.filter fun a : Fin m → Bool =>
    p₀ a + (∑ j : Fin w, if y j = a then (1 : ZMod 2) else 0) ≠ 0
  have hagree : ∀ a : Fin m → Bool, a ≠ y i → a ≠ b → (a ∈ S₁ ↔ a ∈ S₂) := by
    intro a hay hab
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : (∑ j : Fin w, if Function.update y i b j = a then (1 : ZMod 2) else 0) =
        ∑ j : Fin w, if y j = a then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [Function.update_self, Ne.symm hab, Ne.symm hay]
      · simp [Function.update_of_ne hji]
    rw [hsum]
  have hsub1 : S₁ ⊆ S₂ ∪ {y i, b} := by
    intro a ha
    by_cases h1 : a = y i
    · simp [h1]
    · by_cases h2 : a = b
      · simp [h2]
      · exact Finset.mem_union_left _ ((hagree a h1 h2).mp ha)
  have hsub2 : S₂ ⊆ S₁ ∪ {y i, b} := by
    intro a ha
    by_cases h1 : a = y i
    · simp [h1]
    · by_cases h2 : a = b
      · simp [h2]
      · exact Finset.mem_union_left _ ((hagree a h1 h2).mpr ha)
  have hpair : ({y i, b} : Finset (Fin m → Bool)).card ≤ 2 := Finset.card_le_two
  have hc1 : S₁.card ≤ S₂.card + 2 :=
    (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans (by omega))
  have hc2 : S₂.card ≤ S₁.card + 2 :=
    (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
  change |((S₁.card : ℝ) - (S₂.card : ℝ))| ≤ 2
  rw [abs_le]
  have hc1r : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + 2 := by exact_mod_cast hc1
  have hc2r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + 2 := by exact_mod_cast hc2
  constructor <;> linarith

private theorem shifted_bin_odd_prob {m w : ℕ} (p₀ : ZMod 2) (a : Fin m → Bool) :
    (∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        if p₀ + (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℝ) else 0) =
      (1 - (if p₀ = 0 then (1 : ℝ) else -1) * (1 - 2 / (2 : ℝ) ^ m) ^ w) / 2 := by
  let χ : ZMod 2 → ℝ := fun z => if z = 0 then 1 else -1
  have hχ_add : ∀ x z : ZMod 2, χ (x + z) = χ x * χ z := by
    intro x z
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one z with rfl | rfl
    · simp [χ]
    · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero; simp [χ, h10]
    · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero; simp [χ, h10]
    · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      simp [χ, h10, h11]
  have hχ_sum : ∀ (s : Finset (Fin w)) (f : Fin w → ZMod 2),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [χ]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hχ_add, ih]
  have hind : ∀ z : ZMod 2, (if z ≠ 0 then (1 : ℝ) else 0) = (1 - χ z) / 2 := by
    intro z
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · simp [χ]
    · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero; simp [χ, h10]
  have hsum1 := sum_uniform_bitMat_toReal_eq_one m w
  have hcardB : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hchar_exp : ∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        ∏ i : Fin w, χ (if y i = a then (1 : ZMod 2) else 0) =
      (1 - 2 / (2 : ℝ) ^ m) ^ w := by
    have hfac : ∀ y : Fin w → Fin m → Bool,
        (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
          ∏ i : Fin w, χ (if y i = a then (1 : ZMod 2) else 0) =
          ∏ i : Fin w, (((2 : ℝ) ^ m)⁻¹ * χ (if y i = a then (1 : ZMod 2) else 0)) := by
      intro y
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
        hcardB, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (_ : Fin w) (b : Fin m → Bool) =>
      ((2 : ℝ) ^ m)⁻¹ * χ (if b = a then (1 : ZMod 2) else 0))]
    have hcoord : (∑ b : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ * χ (if b = a then (1 : ZMod 2) else 0)) =
        1 - 2 / (2 : ℝ) ^ m := by
      rw [← Finset.mul_sum]
      have hrew : ∀ b : Fin m → Bool,
          χ (if b = a then (1 : ZMod 2) else 0) = 1 - if b = a then (2 : ℝ) else 0 := by
        intro b
        by_cases hba : b = a
        · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero; simp [hba, χ, h10]; norm_num
        · simp [hba, χ]
      simp only [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardB,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_pow,
        Nat.cast_ofNat]
      have hBpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      field_simp [hBpos.ne']
    simp [hcoord]
  simp_rw [hind, hχ_add, hχ_sum, mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    mul_one, hsum1, ← mul_assoc, mul_comm _ (χ p₀), mul_assoc, ← Finset.mul_sum, hchar_exp]
  rfl

private theorem shiftedOddBinCount_mean_ge {m w : ℕ} (hm : 1 ≤ m) (hwB : w ≤ 2 ^ m)
    (p₀ : (Fin m → Bool) → ZMod 2) :
    (2 / 5 : ℝ) * (w : ℝ) ≤
      ∑ y : Fin w → Fin m → Bool,
        (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
          (shiftedOddBinCount p₀ y : ℝ) := by
  let B : ℝ := (2 : ℝ) ^ m
  have hB_ge2 : (2 : ℝ) ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    change (2 : ℝ) ≤ (2 : ℝ) ^ m
    exact_mod_cast this
  have hBpos : 0 < B := by linarith
  have hwB_r : (w : ℝ) ≤ B := by
    change (w : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast hwB
  have hbase_nn : 0 ≤ 1 - 2 / B := by
    have : 2 / B ≤ 1 := (div_le_one hBpos).mpr hB_ge2
    linarith
  have hpow_le : (1 - 2 / B) ^ w ≤ Real.exp (-2 * (w : ℝ) / B) := by
    have h1 : 1 - 2 / B ≤ Real.exp (-(2 / B)) := by
      have := Real.add_one_le_exp (-(2 / B)); linarith
    calc
      (1 - 2 / B) ^ w ≤ (Real.exp (-(2 / B))) ^ w := pow_le_pow_left₀ hbase_nn h1 w
      _ = Real.exp (-2 * (w : ℝ) / B) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_conc : (4 / 5 : ℝ) * ((w : ℝ) / B) ≤ 1 - Real.exp (-2 * (w : ℝ) / B) := by
    have he2 : Real.exp (-2) ≤ 1 / 5 := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
      norm_num at h2
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    have ht0 : 0 ≤ (w : ℝ) / B := by positivity
    have ht1 : (w : ℝ) / B ≤ 1 := (div_le_one hBpos).mpr hwB_r
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
      (by linarith : 0 ≤ 1 - (w : ℝ) / B) ht0 (by ring)
    have harg : (1 - (w : ℝ) / B) • (0 : ℝ) + ((w : ℝ) / B) • (-2 : ℝ) = -2 * (w : ℝ) / B := by
      simp only [smul_eq_mul, mul_zero, zero_add]; ring
    rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hcvx
    nlinarith
  have hlin : (∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal * (shiftedOddBinCount p₀ y : ℝ)) =
      ∑ a : Fin m → Bool,
        (1 - (if p₀ a = 0 then (1 : ℝ) else -1) * (1 - 2 / B) ^ w) / 2 := by
    have hcard_eq : ∀ y : Fin w → Fin m → Bool,
        (shiftedOddBinCount p₀ y : ℝ) =
          ∑ a : Fin m → Bool,
            if p₀ a + (∑ i : Fin w, if y i = a then (1 : ZMod 2) else 0) ≠ 0 then
              (1 : ℝ) else 0 := by
      intro y
      unfold shiftedOddBinCount
      rw [Finset.sum_boole]
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => shifted_bin_odd_prob (p₀ a) a
  rw [hlin]
  have hterm : ∀ a : Fin m → Bool,
      (2 / 5 : ℝ) * ((w : ℝ) / B) ≤
        (1 - (if p₀ a = 0 then (1 : ℝ) else -1) * (1 - 2 / B) ^ w) / 2 := by
    intro a
    by_cases h0 : p₀ a = 0
    · simp only [h0, ↓reduceIte, one_mul]; linarith
    · simp only [h0, ↓reduceIte]
      have hpow_nn : 0 ≤ (1 - 2 / B) ^ w := pow_nonneg hbase_nn w
      have hwdiv : (w : ℝ) / B ≤ 1 := (div_le_one hBpos).mpr hwB_r
      linarith
  calc
    (2 / 5 : ℝ) * (w : ℝ) = ∑ _a : Fin m → Bool, (2 / 5 : ℝ) * ((w : ℝ) / B) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      change (2 / 5 : ℝ) * (w : ℝ) = B * ((2 / 5 : ℝ) * ((w : ℝ) / B))
      field_simp [hBpos.ne']
    _ ≤ ∑ a : Fin m → Bool, (1 - (if p₀ a = 0 then (1 : ℝ) else -1) * (1 - 2 / B) ^ w) / 2 :=
      Finset.sum_le_sum fun a _ => hterm a

private theorem mix_exp_le_exp_min {a v : ℝ} (ha : 2 ≤ a) (hv : 0 ≤ v) :
    Real.exp (-a) + (1 - Real.exp (-a)) * Real.exp (-v) ≤ Real.exp (-min (a / 2) (v / 8)) := by
  have he2 : Real.exp (-2) ≤ 1 / 6 := by
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hea : Real.exp (-a) ≤ 1 / 6 := (Real.exp_le_exp.mpr (by linarith)).trans he2
  by_cases hv2 : v ≤ 2
  · have ht0 : 0 ≤ v / 2 := by linarith
    have ht1 : v / 2 ≤ 1 := by linarith
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
      (by linarith : 0 ≤ 1 - v / 2) ht0 (by ring)
    have harg : (1 - v / 2) • (0 : ℝ) + (v / 2) • (-2 : ℝ) = -v := by
      simp only [smul_eq_mul, mul_zero, zero_add]; ring
    rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hcvx
    have h1sub : (5 / 12 : ℝ) * v ≤ 1 - Real.exp (-v) := by nlinarith
    have hmix : Real.exp (-a) + (1 - Real.exp (-a)) * Real.exp (-v) ≤ 1 - v / 8 := by nlinarith
    have hexp := Real.add_one_le_exp (-v / 8)
    calc
      Real.exp (-a) + (1 - Real.exp (-a)) * Real.exp (-v) ≤ 1 - v / 8 := hmix
      _ ≤ Real.exp (-v / 8) := by linarith
      _ ≤ Real.exp (-min (a / 2) (v / 8)) := Real.exp_le_exp.mpr (by
        have := min_le_right (a / 2) (v / 8); linarith)
  · push Not at hv2
    let z := min a v
    have hz2 : 2 ≤ z := le_min ha hv2.le
    have h2le : (2 : ℝ) ≤ Real.exp (z / 2) := by
      have := Real.add_one_le_exp (z / 2); linarith
    have hsum : Real.exp (-a) + (1 - Real.exp (-a)) * Real.exp (-v) ≤ 2 * Real.exp (-z) := by
      have h1 : Real.exp (-a) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (neg_le_neg (min_le_left a v))
      have h2 : Real.exp (-v) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (neg_le_neg (min_le_right a v))
      have hpos1 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
      have hpos2 : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
      nlinarith
    calc
      Real.exp (-a) + (1 - Real.exp (-a)) * Real.exp (-v) ≤ 2 * Real.exp (-z) := hsum
      _ ≤ Real.exp (z / 2) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
      _ = Real.exp (-z / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-min (a / 2) (v / 8)) := Real.exp_le_exp.mpr (by
          have hza : z ≤ a := min_le_left a v
          have hzv : z ≤ v := min_le_right a v
          by_cases h : a / 2 ≤ v / 8
          · rw [min_eq_left h]
            have : a ≤ v := by linarith
            have : z = a := min_eq_left this
            linarith
          · rw [min_eq_right (le_of_not_ge h)]
            have h1 : v / 8 ≤ min (a / 2) (v / 2) := le_min (by linarith) (by linarith)
            have h2 : min (a / 2) (v / 2) ≤ z / 2 := by
              change min (a / 2) (v / 2) ≤ min a v / 2
              by_cases hav : a ≤ v
              · rw [min_eq_left hav, min_eq_left (by linarith)]
              · rw [min_eq_right (le_of_not_ge hav), min_eq_right (by linarith)]
            linarith)

private theorem shiftedOddBinMGF_le_mcdiarmid {m w : ℕ} (hm : 1 ≤ m) (hw1 : 1 ≤ w)
    (hwB : w ≤ 2 ^ m) (p₀ : (Fin m → Bool) → ZMod 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        Real.exp (-lam * (shiftedOddBinCount p₀ y : ℝ) / (2 : ℝ) ^ m)) ≤
      Real.exp (-(w : ℝ) / 50) +
        (1 - Real.exp (-(w : ℝ) / 50)) * Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := by
  classical
  let f : (Fin w → Fin m → Bool) → ℝ := fun y => (shiftedOddBinCount p₀ y : ℝ)
  let p_unif : Fin w → PMF (Fin m → Bool) := fun _ => PMF.uniformOfFintype (Fin m → Bool)
  have hpi : Cslib.Probability.PMF.pi p_unif = PMF.uniformOfFintype (Fin w → Fin m → Bool) :=
    Cslib.Probability.PMF.pi_uniformOfFintype
  have hbd := shiftedOddBinCount_hasBoundedDifferences (m := m) (w := w) p₀
  have hmean := shiftedOddBinCount_mean_ge hm hwB p₀
  have htail := hbd.pi_le_mean_sub p_unif (ε := (w : ℝ) / 5) (by positivity)
  rw [hpi] at htail
  have hsum_c : ∑ _i : Fin w, (2 : ℝ) ^ 2 = 4 * (w : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_c] at htail
  have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hexp_simp : -2 * ((w : ℝ) / 5) ^ 2 / (4 * (w : ℝ)) = -(w : ℝ) / 50 := by
    field_simp [hwpos.ne']; ring
  rw [hexp_simp] at htail
  have hsub : {y : Fin w → Fin m → Bool | f y ≤ (w : ℝ) / 5} ⊆
      {y | f y ≤ (∑ z, (PMF.uniformOfFintype (Fin w → Fin m → Bool) z).toReal * f z) -
        (w : ℝ) / 5} := by
    intro y hy
    change f y ≤ (w : ℝ) / 5 at hy
    change f y ≤ _
    linarith
  have hprob_le : (∑ y : Fin w → Fin m → Bool,
      if f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) ≤
      Real.exp (-(w : ℝ) / 50) := by
    have h1 : (∑ y : Fin w → Fin m → Bool,
        if f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) =
        ((PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure
          {y | f y ≤ (w : ℝ) / 5}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ => by
        by_cases h : y ∈ {y | f y ≤ (w : ℝ) / 5}
        · simp [Set.indicator, h]
        · simp [Set.indicator, h])]
      refine Finset.sum_congr rfl fun y _ => by
        by_cases h : f y ≤ (w : ℝ) / 5 <;> simp [Set.indicator, h]
    rw [h1]
    have hmono : (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure
          {y | f y ≤ (w : ℝ) / 5} ≤
        (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure
          {y | f y ≤ (∑ z, (PMF.uniformOfFintype (Fin w → Fin m → Bool) z).toReal * f z) -
            (w : ℝ) / 5} :=
      (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure.mono hsub
    have hnetop : (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure
          {y | f y ≤ (∑ z, (PMF.uniformOfFintype (Fin w → Fin m → Bool) z).toReal * f z) -
            (w : ℝ) / 5} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc
        _ ≤ (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure Set.univ :=
          (PMF.uniformOfFintype (Fin w → Fin m → Bool)).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    exact (ENNReal.toReal_mono hnetop hmono).trans htail
  have hsum1 := sum_uniform_bitMat_toReal_eq_one m w
  let q := ∑ y : Fin w → Fin m → Bool,
    if f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0
  have hcompl : (∑ y : Fin w → Fin m → Bool,
      if ¬f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) =
      1 - q := by
    have hadd : q + (∑ y : Fin w → Fin m → Bool,
        if ¬f y ≤ (w : ℝ) / 5 then
          (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_congr rfl fun y _ => by by_cases h : f y ≤ (w : ℝ) / 5 <;> simp [h]
    linarith
  have hpoint : ∀ y : Fin w → Fin m → Bool,
      (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
        Real.exp (-lam * f y / (2 : ℝ) ^ m) ≤
        (if f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) +
        (if ¬f y ≤ (w : ℝ) / 5 then (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) *
          Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := by
    intro y
    by_cases hy : f y ≤ (w : ℝ) / 5
    · simp only [hy, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
      have hexp1 : Real.exp (-lam * f y / (2 : ℝ) ^ m) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hfnn : 0 ≤ f y := Nat.cast_nonneg _
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      have hnn1 : 0 ≤ (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal :=
        ENNReal.toReal_nonneg
      nlinarith
    · simp only [hy, not_false_eq_true, ↓reduceIte, zero_add]
      push Not at hy
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      have hden : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [show -lam * (w : ℝ) / (5 * (2 : ℝ) ^ m) = (-lam * ((w : ℝ) / 5)) / (2 : ℝ) ^ m by ring,
        div_le_div_iff_of_pos_right hden]
      nlinarith
  have hexp_le1 : Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  calc
    ∑ y : Fin w → Fin m → Bool,
        (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal *
          Real.exp (-lam * f y / (2 : ℝ) ^ m)
      ≤ ∑ y : Fin w → Fin m → Bool,
          ((if f y ≤ (w : ℝ) / 5 then
              (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) +
           (if ¬f y ≤ (w : ℝ) / 5 then
              (PMF.uniformOfFintype (Fin w → Fin m → Bool) y).toReal else 0) *
             Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m))) :=
        Finset.sum_le_sum fun y _ => hpoint y
    _ = q + (1 - q) * Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcompl]
    _ ≤ Real.exp (-(w : ℝ) / 50) +
        (1 - Real.exp (-(w : ℝ) / 50)) * Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := by
        have hq : q ≤ Real.exp (-(w : ℝ) / 50) := hprob_le
        nlinarith

/-- **Moderate-weight single-block MGF bound** (`1 ≤ w ≤ 2^m`, `1 ≤ m`, `λ ≥ 0`):
`M_1(m, w, λ) ≤ exp(-w / 50) + exp(-λ w / (5 * 2^m))`. -/
theorem oddBinMGF_le_large_w {m w : ℕ} (hm : 1 ≤ m) (hw1 : 1 ≤ w) (hwB : w ≤ 2 ^ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤
      Real.exp (-(w : ℝ) / 50) + Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := by
  have h : oddBinMGF m w lam ≤
      Real.exp (-(w : ℝ) / 50) +
        (1 - Real.exp (-(w : ℝ) / 50)) * Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) :=
    shiftedOddBinMGF_le_mcdiarmid hm hw1 hwB 0 hlam
  have h1 : 0 ≤ Real.exp (-(w : ℝ) / 50) := (Real.exp_pos _).le
  have h2 : 0 ≤ Real.exp (-lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) := (Real.exp_pos _).le
  nlinarith

/-- **Factor-of-2-free moderate-weight exponential MGF bound** (`100 ≤ w ≤ 2^m`, `1 ≤ m`, `λ ≥ 0`):
`M_1(m, w, λ) ≤ exp(-min(w / 100, λ w / (40 * 2^m)))`. -/
theorem oddBinMGF_le_exp_large_w {m w : ℕ} (hm : 1 ≤ m) (hw100 : 100 ≤ w) (hwB : w ≤ 2 ^ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤
      Real.exp (-min ((w : ℝ) / 100) (lam * (w : ℝ) / (40 * (2 : ℝ) ^ m))) := by
  have h := shiftedOddBinMGF_le_mcdiarmid hm (by omega : 1 ≤ w) hwB 0 hlam
  have ha : (2 : ℝ) ≤ (w : ℝ) / 50 := by
    have : (100 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw100
    linarith
  have hv : 0 ≤ lam * (w : ℝ) / (5 * (2 : ℝ) ^ m) := by positivity
  have hmix := mix_exp_le_exp_min ha hv
  have hrew1 : -((w : ℝ) / 50) = -(w : ℝ) / 50 := by ring
  have hrew2 : -(lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) = -lam * (w : ℝ) / (5 * (2 : ℝ) ^ m) := by ring
  have hrew3 : ((w : ℝ) / 50) / 2 = (w : ℝ) / 100 := by ring
  have hrew4 : (lam * (w : ℝ) / (5 * (2 : ℝ) ^ m)) / 8 =
      lam * (w : ℝ) / (40 * (2 : ℝ) ^ m) := by ring
  rw [hrew1, hrew2, hrew3, hrew4] at hmix
  exact h.trans hmix

private theorem oddBinMGF_le_mix_very_large_w {m w : ℕ} (hm : 1 ≤ m) (hBw : 2 ^ m ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤
      Real.exp (-((2 : ℝ) ^ m) / 50) +
        (1 - Real.exp (-((2 : ℝ) ^ m) / 50)) * Real.exp (-lam / 5) := by
  let B : ℕ := 2 ^ m
  let r : ℕ := w - B
  have hwr : r + B = w := Nat.sub_add_cancel hBw
  have hB1 : 1 ≤ B := Nat.two_pow_pos m
  let eIdx : Fin r ⊕ Fin B ≃ Fin w := finSumFinEquiv.trans (finCongr hwr)
  let splitEquiv : (Fin w → Fin m → Bool) ≃ (Fin r → Fin m → Bool) × (Fin B → Fin m → Bool) :=
    { toFun := fun y => (fun i => y (eIdx (Sum.inl i)), fun j => y (eIdx (Sum.inr j)))
      invFun := fun p k => Sum.elim p.1 p.2 (eIdx.symm k)
      left_inv := fun y => by
        funext k
        cases h : eIdx.symm k with
        | inl i =>
          have hk : eIdx (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
          simp [h, hk]
        | inr j =>
          have hk : eIdx (Sum.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
          simp [h, hk]
      right_inv := fun ⟨y₁, y₂⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp) }
  have hcount : ∀ (y₁ : Fin r → Fin m → Bool) (y₂ : Fin B → Fin m → Bool),
      oddBinCount (splitEquiv.symm (y₁, y₂)) =
        shiftedOddBinCount (fun a => ∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0) y₂ := by
    intro y₁ y₂
    unfold oddBinCount shiftedOddBinCount
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, zero_add]
    have hsum : (∑ k : Fin w, if splitEquiv.symm (y₁, y₂) k = a then (1 : ZMod 2) else 0) =
        (∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0) +
        (∑ j : Fin B, if y₂ j = a then (1 : ZMod 2) else 0) := by
      rw [← Fintype.sum_equiv eIdx _ _ (fun _ => rfl), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [splitEquiv]
      · refine Finset.sum_congr rfl fun j _ => by simp [splitEquiv]
    rw [hsum]
  have hcardB : Fintype.card (Fin m → Bool) = B := by
    simp [B, Fintype.card_bool, Fintype.card_fin]
  have hsplit : oddBinMGF m w lam =
      ∑ y₁ : Fin r → Fin m → Bool,
        (PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁).toReal *
          ∑ y₂ : Fin B → Fin m → Bool,
            (PMF.uniformOfFintype (Fin B → Fin m → Bool) y₂).toReal *
              Real.exp (-lam *
                (shiftedOddBinCount (fun a => ∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0)
                  y₂ : ℝ) / (2 : ℝ) ^ m) := by
    unfold oddBinMGF
    rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [hcount y₁ y₂]
    have hpmf : (PMF.uniformOfFintype (Fin w → Fin m → Bool) (splitEquiv.symm (y₁, y₂))).toReal =
        (PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁).toReal *
          (PMF.uniformOfFintype (Fin B → Fin m → Bool) y₂).toReal := by
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, hcardB, Fintype.card_fin, ← hwr, pow_add, Nat.cast_mul,
        ENNReal.toReal_mul, mul_inv]
    rw [hpmf, mul_assoc]
  rw [hsplit]
  have hsum1 : ∑ y₁ : Fin r → Fin m → Bool,
      (PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁).toReal = 1 := by
    have hne : ∀ y₁ ∈ (Finset.univ : Finset (Fin r → Fin m → Bool)),
        PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁ ≠ ⊤ := fun y₁ _ => PMF.apply_ne_top _ y₁
    rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  have hinner : ∀ y₁ : Fin r → Fin m → Bool,
      (∑ y₂ : Fin B → Fin m → Bool,
        (PMF.uniformOfFintype (Fin B → Fin m → Bool) y₂).toReal *
          Real.exp (-lam *
            (shiftedOddBinCount (fun a => ∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0)
              y₂ : ℝ) / (2 : ℝ) ^ m)) ≤
        Real.exp (-((2 : ℝ) ^ m) / 50) +
          (1 - Real.exp (-((2 : ℝ) ^ m) / 50)) * Real.exp (-lam / 5) := by
    intro y₁
    have h := shiftedOddBinMGF_le_mcdiarmid (m := m) (w := B) hm hB1 le_rfl
      (fun a => ∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0) hlam
    have hBcast : (B : ℝ) = (2 : ℝ) ^ m := by simp [B]
    rw [hBcast] at h
    have hcancel : -lam * (2 : ℝ) ^ m / (5 * (2 : ℝ) ^ m) = -lam / 5 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      field_simp [hpos.ne']
    rwa [hcancel] at h
  calc
    ∑ y₁ : Fin r → Fin m → Bool,
        (PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁).toReal *
          ∑ y₂ : Fin B → Fin m → Bool,
            (PMF.uniformOfFintype (Fin B → Fin m → Bool) y₂).toReal *
              Real.exp (-lam *
                (shiftedOddBinCount (fun a => ∑ i : Fin r, if y₁ i = a then (1 : ZMod 2) else 0)
                  y₂ : ℝ) / (2 : ℝ) ^ m)
      ≤ ∑ y₁ : Fin r → Fin m → Bool,
          (PMF.uniformOfFintype (Fin r → Fin m → Bool) y₁).toReal *
            (Real.exp (-((2 : ℝ) ^ m) / 50) +
              (1 - Real.exp (-((2 : ℝ) ^ m) / 50)) * Real.exp (-lam / 5)) :=
        Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_left (hinner y₁) ENNReal.toReal_nonneg
    _ = Real.exp (-((2 : ℝ) ^ m) / 50) +
          (1 - Real.exp (-((2 : ℝ) ^ m) / 50)) * Real.exp (-lam / 5) := by
        rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Very-large-weight single-block MGF bound** (`2^m ≤ w`, `1 ≤ m`, `λ ≥ 0`):
Conditioning on the first `w - 2^m` balls and applying McDiarmid's inequality to the last `2^m`
balls yields `M_1(m, w, λ) ≤ exp(-2^m / 50) + exp(-λ / 5)`. -/
theorem oddBinMGF_le_very_large_w {m w : ℕ} (hm : 1 ≤ m) (hBw : 2 ^ m ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤
      Real.exp (-((2 : ℝ) ^ m) / 50) + Real.exp (-lam / 5) := by
  have h := oddBinMGF_le_mix_very_large_w hm hBw hlam
  have h1 : 0 ≤ Real.exp (-((2 : ℝ) ^ m) / 50) := (Real.exp_pos _).le
  have h2 : 0 ≤ Real.exp (-lam / 5) := (Real.exp_pos _).le
  nlinarith

/-- **Factor-of-2-free very-large-weight exponential MGF bound** (`7 ≤ m`, `2^m ≤ w`, `λ ≥ 0`):
`M_1(m, w, λ) ≤ exp(-min(2^m / 100, λ / 40))`. -/
theorem oddBinMGF_le_exp_very_large_w {m w : ℕ} (hm7 : 7 ≤ m) (hBw : 2 ^ m ≤ w)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    oddBinMGF m w lam ≤ Real.exp (-min (((2 : ℝ) ^ m) / 100) (lam / 40)) := by
  have h := oddBinMGF_le_mix_very_large_w (by omega : 1 ≤ m) hBw hlam
  have ha : (2 : ℝ) ≤ ((2 : ℝ) ^ m) / 50 := by
    have hpow : (128 : ℕ) ≤ 2 ^ m := by
      calc (128 : ℕ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm7
    have hpowr : (128 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
    linarith
  have hv : 0 ≤ lam / 5 := by positivity
  have hmix := mix_exp_le_exp_min ha hv
  have hrew1 : -(((2 : ℝ) ^ m) / 50) = -((2 : ℝ) ^ m) / 50 := by ring
  have hrew2 : -(lam / 5) = -lam / 5 := by ring
  have hrew3 : (((2 : ℝ) ^ m) / 50) / 2 = ((2 : ℝ) ^ m) / 100 := by ring
  have hrew4 : (lam / 5) / 8 = lam / 40 := by ring
  rw [hrew1, hrew2, hrew3, hrew4] at hmix
  exact h.trans hmix

end Papers.arxiv_2411_03974

end
