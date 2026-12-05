module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.PaturiDual

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pattern Matrix Embedding and Approximate-Rank Pattern-Matrix Bound (Lemma 29)

This module proves the pattern-matrix Fourier bilinear bound and **Lemma 29**
(`lemma29_log_approxRank_esetInc_special`):
`Real.sqrt (k * (l₀ + 1 / 2)) / 40000 ≤
  Real.logb 2 (approxRankFun (esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)))`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Finset Real

/-! ### Part 1: Pattern Matrix Embedding and Fourier Bilinear Bound -/

/-- Equivalence between `Bool × Bool` and `Fin 4`. -/
@[expose] def boolPairEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun i := (decide (2 ≤ i.val), decide (i.val % 2 = 1))
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Equivalence decomposing `4 * k` coordinates into `(Fin k × Bool × Bool)`. -/
@[expose] def patIdxEquiv (k : ℕ) : (Fin k × Bool × Bool) ≃ Fin (4 * k) :=
  (Equiv.prodComm (Fin k) (Bool × Bool)).trans
    ((Equiv.prodCongr boolPairEquivFin4 (Equiv.refl (Fin k))).trans
      (finProdFinEquiv (m := 4) (n := k)))

/-- Alice's pattern-matrix embedding `α(X) ∈ {0, 1}^{4k}` of `X : (Fin k × Bool) → Bool`. -/
@[expose] def patAlpha (k : ℕ) (X : (Fin k × Bool) → Bool) : BitString (4 * k) :=
  fun idx ↦ let p := (patIdxEquiv k).symm idx; decide (p.2.2 = X (p.1, p.2.1))

/-- Bob's pattern-matrix embedding `β(V, w) ∈ {0, 1}^{4k}` of `V : Fin k → Bool` and
`w : BitString k`. -/
@[expose] def patBeta (k : ℕ) (V : Fin k → Bool) (w : BitString k) : BitString (4 * k) :=
  fun idx ↦ let p := (patIdxEquiv k).symm idx; decide (p.2.1 = V p.1 ∧ p.2.2 = !(w p.1))

/-- Projection `X|_V ∈ {0, 1}^k` selecting coordinate `(i, V i)` for each `i`. -/
@[expose] def patProj (k : ℕ) (X : (Fin k × Bool) → Bool) (V : Fin k → Bool) : BitString k :=
  fun i ↦ X (i, V i)

/-- Recombine `z` on the `V`-selected coordinates and `Y` on the complementary coordinates. -/
@[expose] def patCombine (k : ℕ) (V : Fin k → Bool) (z Y : BitString k) : (Fin k × Bool) → Bool :=
  fun p ↦ if p.2 = V p.1 then z p.1 else Y p.1

/-- Projecting `patCombine k V z Y` along `V` recovers `z`. -/
theorem patProj_patCombine (k : ℕ) (V : Fin k → Bool) (z Y : BitString k) :
    patProj k (patCombine k V z Y) V = z := by
  funext i; simp [patProj, patCombine]

/-- Reindexing sums over `(Y, z)` via `X = patCombine k V (z + w) Y`. -/
theorem sum_patCombine_eq {k : ℕ} (V w : Fin k → Bool)
    (f : ((Fin k × Bool) → Bool) → ℝ) :
    ∑ Y : BitString k, ∑ z : BitString k, f (patCombine k V (z + w) Y) =
      ∑ X : (Fin k × Bool) → Bool, f X := by
  let e : (BitString k × BitString k) ≃ ((Fin k × Bool) → Bool) :=
    { toFun := fun p ↦ patCombine k V (p.2 + w) p.1
      invFun := fun X ↦ (fun i ↦ X (i, !(V i)), patProj k X V + w)
      left_inv := fun ⟨Y, z⟩ ↦ by
        ext i <;> simp only [patCombine, patProj, Pi.add_apply, Bool.add_eq_xor]
        · cases V i <;> rfl
        · cases V i <;> cases z i <;> cases w i <;> rfl
      right_inv := fun X ↦ by
        funext p
        rcases p with ⟨i, b⟩
        simp only [patCombine, patProj, Pi.add_apply, Bool.add_eq_xor]
        by_cases h : b = V i
        · subst h
          simp only [↓reduceIte]
          cases X (i, V i) <;> cases w i <;> rfl
        · have hb : b = !(V i) := by
            cases hb' : b <;> cases hv' : V i <;> simp_all
          subst hb
          cases V i <;> rfl }
  have h1 : ∑ Y : BitString k, ∑ z : BitString k, f (patCombine k V (z + w) Y) =
      ∑ p : BitString k × BitString k, f (e p) :=
    (Fintype.sum_prod_type fun p : BitString k × BitString k ↦ f (e p)).symm
  rw [h1]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Every pattern-matrix row `patAlpha k X` has Hamming weight `2 * k`. -/
theorem weight_patAlpha (k : ℕ) (X : (Fin k × Bool) → Bool) :
    weight (patAlpha k X) = 2 * k := by
  classical
  change #(univ.filter fun idx : Fin (4 * k) ↦ patAlpha k X idx = true) = 2 * k
  trans #(univ : Finset (Fin k × Bool))
  · refine card_bij (fun idx _ ↦
        (((patIdxEquiv k).symm idx).1, ((patIdxEquiv k).symm idx).2.1)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro idx₁ hi₁ idx₂ hi₂ heq
      simp only [mem_filter, mem_univ, true_and, patAlpha, decide_eq_true_eq] at hi₁ hi₂
      apply (patIdxEquiv k).symm.injective
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h1 (Prod.ext h2 (by rw [hi₁, hi₂, h1, h2]))
    · intro ⟨i, b⟩ _
      refine ⟨patIdxEquiv k (i, b, X (i, b)), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [patAlpha]
      · simp
  · simp [Fintype.card_prod, mul_comm]

/-- Every pattern-matrix column `patBeta k V w` has Hamming weight `k`. -/
theorem weight_patBeta (k : ℕ) (V : Fin k → Bool) (w : BitString k) :
    weight (patBeta k V w) = k := by
  classical
  change #(univ.filter fun idx : Fin (4 * k) ↦ patBeta k V w idx = true) = k
  trans #(univ : Finset (Fin k))
  · refine card_bij (fun idx _ ↦ ((patIdxEquiv k).symm idx).1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro idx₁ hi₁ idx₂ hi₂ heq
      simp only [mem_filter, mem_univ, true_and, patBeta, decide_eq_true_eq] at hi₁ hi₂
      apply (patIdxEquiv k).symm.injective
      exact Prod.ext heq (Prod.ext (by rw [hi₁.1, hi₂.1, heq]) (by rw [hi₁.2, hi₂.2, heq]))
    · intro i _
      refine ⟨patIdxEquiv k (i, V i, !(w i)), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp [patBeta]
      · simp
  · simp

/-- The intersection weight `|patAlpha k X ∧ patBeta k V w|` equals `|patProj k X V + w|`. -/
theorem weight_bitAnd_pat (k : ℕ) (X : (Fin k × Bool) → Bool)
    (V : Fin k → Bool) (w : BitString k) :
    weight (bitAnd (patAlpha k X) (patBeta k V w)) = weight (patProj k X V + w) := by
  classical
  change #(univ.filter fun idx : Fin (4 * k) ↦
      bitAnd (patAlpha k X) (patBeta k V w) idx = true) =
    #(univ.filter fun i : Fin k ↦ (patProj k X V + w) i = true)
  refine card_bij (fun idx _ ↦ ((patIdxEquiv k).symm idx).1) ?_ ?_ ?_
  · intro idx hi
    simp only [mem_filter, mem_univ, true_and, bitAnd_apply, patAlpha, patBeta, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    rcases hi with ⟨hc, hb, hnw⟩
    simp only [patProj, Pi.add_apply, Bool.add_eq_xor]
    rw [← hb, ← hc, hnw]
    cases w ((patIdxEquiv k).symm idx).1 <;> rfl
  · intro idx₁ hi₁ idx₂ hi₂ heq
    simp only [mem_filter, mem_univ, true_and, bitAnd_apply, patAlpha, patBeta, Bool.and_eq_true,
      decide_eq_true_eq] at hi₁ hi₂
    apply (patIdxEquiv k).symm.injective
    exact Prod.ext heq (Prod.ext (by rw [hi₁.2.1, hi₂.2.1, heq]) (by rw [hi₁.2.2, hi₂.2.2, heq]))
  · intro i hi
    have hmi : (patProj k X V + w) i = true := (mem_filter.mp hi).2
    simp only [patProj, Pi.add_apply, Bool.add_eq_xor] at hmi
    refine ⟨patIdxEquiv k (i, V i, !(w i)), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [bitAnd_apply, patAlpha, patBeta, Bool.and_eq_true, Equiv.symm_apply_apply,
        decide_eq_true_eq, and_self, and_true]
      cases hxv : X (i, V i) <;> cases hw : w i <;> simp_all
    · simp

private def liftSet (k : ℕ) (S : Finset (Fin k)) (V : Fin k → Bool) : Finset (Fin k × Bool) :=
  S.image fun i ↦ (i, V i)

private theorem chi_patProj_eq_chi_liftSet (k : ℕ) (S : Finset (Fin k))
    (X : (Fin k × Bool) → Bool) (V : Fin k → Bool) :
    chi ℝ S (patProj k X V) = chi ℝ (liftSet k S V) X := by
  have hinj : Function.Injective (fun i : Fin k ↦ (i, V i)) := fun i₁ i₂ h ↦ congrArg Prod.fst h
  simp only [chi, liftSet, prod_image hinj.injOn, patProj]

private theorem sum_liftSet_sq_le {k d₀ : ℕ} (f : Finset (Fin k × Bool) → ℝ)
    (hf : ∀ T, 0 ≤ f T) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset.filter (fun S ↦ d₀ < #S),
      ∑ V : Fin k → Bool, f (liftSet k S V) ≤
      (2 : ℝ) ^ (k - d₀) * ∑ T : Finset (Fin k × Bool), f T := by
  classical
  let sPairs := (univ.powerset.filter (fun S : Finset (Fin k) ↦ d₀ < #S)) ×ˢ
    (univ : Finset (Fin k → Bool))
  have h1 : ∑ S ∈ univ.powerset.filter (fun S : Finset (Fin k) ↦ d₀ < #S),
        ∑ V : Fin k → Bool, f (liftSet k S V) =
      ∑ p ∈ sPairs, f (liftSet k p.1 p.2) := by
    rw [Finset.sum_product]
  rw [h1]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := sPairs) (t := univ)
    (g := fun p ↦ liftSet k p.1 p.2) (fun _ _ ↦ mem_univ _) (fun p ↦ f (liftSet k p.1 p.2))
  have hfib' : ∑ p ∈ sPairs, f (liftSet k p.1 p.2) =
      ∑ T : Finset (Fin k × Bool), ∑ _p ∈ sPairs.filter (fun p ↦ liftSet k p.1 p.2 = T), f T := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hfib']
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf T)
  by_cases hne : (sPairs.filter fun p ↦ liftSet k p.1 p.2 = T).Nonempty
  · obtain ⟨⟨S₁, V₁⟩, hp₁⟩ := hne
    have hmem₁ := Finset.mem_filter.mp hp₁
    have hS₁_deg : d₀ < #S₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hmem₁.1).1).2
    have hT₁ : liftSet k S₁ V₁ = T := hmem₁.2
    let φ : Finset (Fin k) × (Fin k → Bool) → ((Finset.univ \ S₁ : Finset (Fin k)) → Bool) :=
      fun p i ↦ p.2 i.1
    have hinj : Set.InjOn φ ↑(sPairs.filter fun p ↦ liftSet k p.1 p.2 = T) := by
      intro ⟨Sₐ, Vₐ⟩ hpa ⟨Sᵦ, Vᵦ⟩ hpb hfeq
      have hma := Finset.mem_filter.mp hpa
      have hmb := Finset.mem_filter.mp hpb
      have hTa : liftSet k Sₐ Vₐ = T := hma.2
      have hTb : liftSet k Sᵦ Vᵦ = T := hmb.2
      have hSa : Sₐ = S₁ := by
        have himg (S : Finset (Fin k)) (V : Fin k → Bool) :
            (liftSet k S V).image Prod.fst = S := by
          ext i; simp [liftSet]
        rw [← himg Sₐ Vₐ, hTa, ← hT₁, himg]
      have hSb : Sᵦ = S₁ := by
        have himg (S : Finset (Fin k)) (V : Fin k → Bool) :
            (liftSet k S V).image Prod.fst = S := by
          ext i; simp [liftSet]
        rw [← himg Sᵦ Vᵦ, hTb, ← hT₁, himg]
      have hV : Vₐ = Vᵦ := by
        funext i
        by_cases hi : i ∈ S₁
        · have ha : (i, Vₐ i) ∈ T := by rw [← hTa]; exact mem_image_of_mem _ (hSa ▸ hi)
          have hb : (i, Vᵦ i) ∈ T := by rw [← hTb]; exact mem_image_of_mem _ (hSb ▸ hi)
          rw [← hT₁, liftSet, mem_image] at ha hb
          obtain ⟨jₐ, _, hja⟩ := ha
          obtain ⟨jᵦ, _, hjb⟩ := hb
          have hj₁ : jₐ = i := congrArg Prod.fst hja
          have hj₂ : jᵦ = i := congrArg Prod.fst hjb
          have hja' : (i, V₁ i) = (i, Vₐ i) := by rw [hj₁] at hja; exact hja
          have hjb' : (i, V₁ i) = (i, Vᵦ i) := by rw [hj₂] at hjb; exact hjb
          have h1 : V₁ i = Vₐ i := congrArg Prod.snd hja'
          have h2 : V₁ i = Vᵦ i := congrArg Prod.snd hjb'
          exact h1.symm.trans h2
        · exact congrFun hfeq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact Prod.ext (hSa.trans hSb.symm) hV
    have hcard : #(sPairs.filter fun p ↦ liftSet k p.1 p.2 = T) ≤
        Fintype.card ((Finset.univ \ S₁ : Finset (Fin k)) → Bool) := by
      have := Finset.card_le_card_of_injOn φ
        (fun p _ ↦ Finset.mem_univ (φ p)) hinj
      simpa using this
    have hcard_eq : Fintype.card ((Finset.univ \ S₁ : Finset (Fin k)) → Bool) = 2 ^ (k - #S₁) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ, Fintype.card_fin]
    have hle_pow : (2 : ℝ) ^ (k - #S₁) ≤ (2 : ℝ) ^ (k - d₀) := by
      have : k - #S₁ ≤ k - d₀ := Nat.sub_le_sub_left hS₁_deg.le k
      exact pow_le_pow_right₀ (by norm_num) this
    exact (Nat.cast_le (α := ℝ).mpr (hcard.trans_eq hcard_eq)).trans (by exact_mod_cast hle_pow)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Fourier–analytic bilinear pattern-matrix bound: if `‖ψ‖₁ = 1` and `ψ` is orthogonal to
`lowDegree ℝ (Fin k) d₀`, then the bilinear form of `(X, (V, w)) ↦ ψ (patProj k X V + w)` is
bounded by `(2^k / √(2^d₀)) * ‖u‖₂ * ‖v‖₂`. -/
theorem bilinear_pattern_bound {k d₀ : ℕ} (hd : d₀ ≤ k) {ψ : BitString k → ℝ}
    (hψ_l1 : ∑ z : BitString k, |ψ z| = 1)
    (hψ_orth : ∀ g ∈ lowDegree ℝ (Fin k) d₀, ∑ z : BitString k, ψ z * g z = 0)
    (u : ((Fin k × Bool) → Bool) → ℝ) (v : (Fin k → Bool) → BitString k → ℝ) :
    |∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
        ψ (patProj k X V + w) * u X * v V w| ≤
      (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀) *
        Real.sqrt (∑ X, u X ^ 2) * Real.sqrt (∑ V, ∑ w, v V w ^ 2) := by
  classical
  have hcoeff_zero : ∀ S : Finset (Fin k), #S ≤ d₀ → fourierCoeff ψ S = 0 := by
    intro S hS
    rw [fourierCoeff_eq_sum]
    have hmem : chi ℝ S ∈ lowDegree ℝ (Fin k) d₀ :=
      lowDegree_mono hS (chi_mem_lowDegree S)
    rw [hψ_orth _ hmem, zero_div]
  have hcoeff_abs : ∀ S : Finset (Fin k), |fourierCoeff ψ S| ≤ 1 / (2 : ℝ) ^ k := by
    intro S
    rw [fourierCoeff_eq_sum, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin k))]
    simp only [Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |∑ x : BitString k, ψ x * chi ℝ S x|
        ≤ ∑ x : BitString k, |ψ x * chi ℝ S x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : BitString k, |ψ x| := by simp [abs_mul, abs_chi]
      _ = 1 := hψ_l1
  let a : Finset (Fin k × Bool) → ℝ := fun T ↦ ∑ X : (Fin k × Bool) → Bool, u X * chi ℝ T X
  let b : Finset (Fin k) → (Fin k → Bool) → ℝ := fun S V ↦ ∑ w : BitString k, v V w * chi ℝ S w
  let sHigh : Finset (Finset (Fin k)) := univ.filter fun S ↦ d₀ < #S
  have hexpand :
      ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * u X * v V w =
        ∑ S ∈ sHigh, ∑ V : Fin k → Bool, fourierCoeff ψ S * a (liftSet k S V) * b S V := by
    have hstep1 : ∀ X V w, ψ (patProj k X V + w) * u X * v V w =
        ∑ S ∈ sHigh, fourierCoeff ψ S * (u X * chi ℝ (liftSet k S V) X) * (v V w * chi ℝ S w) := by
      intro X V w
      rw [← sum_fourierCoeff_mul_chi ψ (patProj k X V + w)]
      have hsplit : (∑ S : Finset (Fin k), fourierCoeff ψ S * chi ℝ S (patProj k X V + w)) =
          ∑ S ∈ sHigh, fourierCoeff ψ S * chi ℝ S (patProj k X V + w) := by
        rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin k)))
          (fun S ↦ d₀ < #S)]
        have hz : ∑ S ∈ univ.filter (fun S : Finset (Fin k) ↦ ¬ d₀ < #S),
            fourierCoeff ψ S * chi ℝ S (patProj k X V + w) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hle : #S ≤ d₀ := by
            have := (Finset.mem_filter.mp hS).2; omega
          rw [hcoeff_zero S hle, zero_mul]
        rw [hz, add_zero]
      rw [hsplit, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [chi_add, chi_patProj_eq_chi_liftSet]
      ring
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hcomm2 : ∑ V : Fin k → Bool, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k,
          ∑ S ∈ sHigh, fourierCoeff ψ S * (u X * chi ℝ (liftSet k S V) X) * (v V w * chi ℝ S w) =
        ∑ S ∈ sHigh, ∑ V : Fin k → Bool, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k,
          fourierCoeff ψ S * (u X * chi ℝ (liftSet k S V) X) * (v V w * chi ℝ S w) := by
      trans ∑ V : Fin k → Bool, ∑ S ∈ sHigh, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k,
          fourierCoeff ψ S * (u X * chi ℝ (liftSet k S V) X) * (v V w * chi ℝ S w)
      · refine Finset.sum_congr rfl fun V _ ↦ ?_
        trans ∑ X : (Fin k × Bool) → Bool, ∑ S ∈ sHigh, ∑ w : BitString k,
            fourierCoeff ψ S * (u X * chi ℝ (liftSet k S V) X) * (v V w * chi ℝ S w)
        · exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
    dsimp only [a, b]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hexpand]
  have habs_le : |∑ S ∈ sHigh, ∑ V : Fin k → Bool, fourierCoeff ψ S * a (liftSet k S V) * b S V| ≤
      (1 / (2 : ℝ) ^ k) * ∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)),
        |a (liftSet k p.1 p.2)| * |b p.1 p.2| := by
    rw [← Finset.sum_product']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨S, V⟩ _ ↦ ?_
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoeff_abs S) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (sHigh ×ˢ (univ : Finset (Fin k → Bool)))
    (fun p ↦ |a (liftSet k p.1 p.2)|) (fun p ↦ |b p.1 p.2|)
  have hcs_sqrt : ∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)),
        |a (liftSet k p.1 p.2)| * |b p.1 p.2| ≤
      Real.sqrt (∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)), a (liftSet k p.1 p.2) ^ 2) *
        Real.sqrt (∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)), b p.1 p.2 ^ 2) := by
    have hsq := Real.sqrt_le_sqrt hcs
    simp only [sq_abs] at hsq
    rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hsq
  have ha_parseval : ∑ T : Finset (Fin k × Bool), a T ^ 2 =
      (2 : ℝ) ^ (2 * k) * ∑ X : (Fin k × Bool) → Bool, u X ^ 2 := by
    have hcard : (#(univ : Finset ((Fin k × Bool) → Bool)) : ℝ) = (2 : ℝ) ^ (2 * k) := by
      simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hpars := expect_sq_eq_sum_fourierCoeff_sq u
    simp only [expect_eq_sum_div_card] at hpars
    rw [hcard] at hpars
    have ha_eq : ∀ T, a T = (2 : ℝ) ^ (2 * k) * fourierCoeff u T := by
      intro T
      rw [fourierCoeff_eq_sum, show Fintype.card (Fin k × Bool) = 2 * k by simp [mul_comm]]
      dsimp only [a]; field_simp
    simp_rw [ha_eq, mul_pow, ← Finset.mul_sum, ← hpars]
    field_simp
  have ha_bound :
      ∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)), a (liftSet k p.1 p.2) ^ 2 ≤
        (2 : ℝ) ^ (k - d₀) * ((2 : ℝ) ^ (2 * k) * ∑ X, u X ^ 2) := by
    rw [Finset.sum_product]
    have hsub : sHigh ⊆ univ.powerset.filter (fun S ↦ d₀ < #S) := fun S hS ↦ by
      simp only [sHigh, mem_filter, mem_univ, powerset_univ, true_and] at hS ⊢
      exact hS
    have hle1 : ∑ S ∈ sHigh, ∑ V, a (liftSet k S V) ^ 2 ≤
        ∑ S ∈ univ.powerset.filter (fun S ↦ d₀ < #S), ∑ V, a (liftSet k S V) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hle1.trans ((sum_liftSet_sq_le (fun T ↦ a T ^ 2) (fun _ ↦ sq_nonneg _)).trans_eq
      (congrArg _ ha_parseval))
  have hb_parseval :
      ∑ p ∈ sHigh ×ˢ (univ : Finset (Fin k → Bool)), b p.1 p.2 ^ 2 ≤
        (2 : ℝ) ^ k * ∑ V : Fin k → Bool, ∑ w : BitString k, v V w ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    have hsub : sHigh ⊆ univ := subset_univ _
    calc ∑ V : Fin k → Bool, ∑ S ∈ sHigh, b S V ^ 2
        ≤ ∑ V : Fin k → Bool, ∑ S : Finset (Fin k), b S V ^ 2 :=
          Finset.sum_le_sum fun V _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ sq_nonneg _
      _ = ∑ V : Fin k → Bool, (2 : ℝ) ^ k * ∑ w : BitString k, v V w ^ 2 := by
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          have hcard : (#(univ : Finset (BitString k)) : ℝ) = (2 : ℝ) ^ k := by
            simp [Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
          have hpars := expect_sq_eq_sum_fourierCoeff_sq (v V)
          simp only [expect_eq_sum_div_card] at hpars
          rw [hcard] at hpars
          have hb_eq : ∀ S, b S V = (2 : ℝ) ^ k * fourierCoeff (v V) S := by
            intro S; rw [fourierCoeff_eq_sum]; simp only [Fintype.card_fin]
            dsimp only [b]; field_simp
          simp_rw [hb_eq, mul_pow, ← Finset.mul_sum, ← hpars]
          field_simp
      _ = (2 : ℝ) ^ k * ∑ V, ∑ w, v V w ^ 2 := (Finset.mul_sum _ _ _).symm
  have hprod_sqrt :
      (1 / (2 : ℝ) ^ k) *
          (Real.sqrt ((2 : ℝ) ^ (k - d₀) * ((2 : ℝ) ^ (2 * k) * ∑ X, u X ^ 2)) *
            Real.sqrt ((2 : ℝ) ^ k * ∑ V, ∑ w, v V w ^ 2)) =
        (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀) *
          Real.sqrt (∑ X, u X ^ 2) * Real.sqrt (∑ V, ∑ w, v V w ^ 2) := by
    have hu_nn : 0 ≤ ∑ X : (Fin k × Bool) → Bool, u X ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hv_nn : 0 ≤ ∑ V : Fin k → Bool, ∑ w : BitString k, v V w ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity),
      show ((2 : ℝ) ^ (2 * k)) = ((2 : ℝ) ^ k) ^ 2 from by rw [← pow_mul, mul_comm 2 k],
      Real.sqrt_sq (by positivity)]
    have hpow : Real.sqrt ((2 : ℝ) ^ (k - d₀)) * Real.sqrt ((2 : ℝ) ^ k) =
        (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀) := by
      rw [← Real.sqrt_mul (by positivity), ← pow_add,
        show k - d₀ + k = 2 * k - d₀ from by omega]
      rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
        ← pow_add, show 2 * k - d₀ + d₀ = 2 * k from by omega,
        show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 from by rw [← pow_mul, mul_comm 2 k],
        Real.sqrt_sq (by positivity)]
    calc (1 / (2 : ℝ) ^ k) *
          (Real.sqrt ((2 : ℝ) ^ (k - d₀)) * ((2 : ℝ) ^ k * Real.sqrt (∑ X, u X ^ 2)) *
            (Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ V, ∑ w, v V w ^ 2)))
        = (Real.sqrt ((2 : ℝ) ^ (k - d₀)) * Real.sqrt ((2 : ℝ) ^ k)) *
            Real.sqrt (∑ X, u X ^ 2) * Real.sqrt (∑ V, ∑ w, v V w ^ 2) := by
          field_simp
      _ = (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀) *
            Real.sqrt (∑ X, u X ^ 2) * Real.sqrt (∑ V, ∑ w, v V w ^ 2) := by rw [hpow]
  calc |∑ S ∈ sHigh, ∑ V, fourierCoeff ψ S * a (liftSet k S V) * b S V|
      ≤ (1 / (2 : ℝ) ^ k) * ∑ p ∈ sHigh ×ˢ univ, |a (liftSet k p.1 p.2)| * |b p.1 p.2| := habs_le
    _ ≤ (1 / (2 : ℝ) ^ k) *
          (Real.sqrt (∑ p ∈ sHigh ×ˢ univ, a (liftSet k p.1 p.2) ^ 2) *
            Real.sqrt (∑ p ∈ sHigh ×ˢ univ, b p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ k) *
          (Real.sqrt ((2 : ℝ) ^ (k - d₀) * ((2 : ℝ) ^ (2 * k) * ∑ X, u X ^ 2)) *
            Real.sqrt ((2 : ℝ) ^ k * ∑ V, ∑ w, v V w ^ 2)) := by
        gcongr
    _ = (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀) *
          Real.sqrt (∑ X, u X ^ 2) * Real.sqrt (∑ V, ∑ w, v V w ^ 2) := hprod_sqrt

/-! ### Part 3: Lemma 29 (`approxRankFun` Lower Bound on Pattern Instance) -/

/-- Indicator bitstring of length `n` with `true` at coordinates whose index lies in `S`. -/
@[expose] def maskOfFinset (n : ℕ) (S : Finset ℕ) : BitString n :=
  fun i ↦ decide (i.val ∈ S)

/-- Hamming weight of `maskOfFinset n S` when all elements of `S` are `< n`. -/
theorem weight_maskOfFinset {n : ℕ} {S : Finset ℕ} (hS : ∀ a ∈ S, a < n) :
    weight (maskOfFinset n S) = #S := by
  classical
  change #(univ.filter fun i : Fin n ↦ decide (i.val ∈ S) = true) = #S
  refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi
    exact hi
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro a ha
    exact ⟨⟨a, hS a ha⟩, mem_filter.mpr ⟨mem_univ _, decide_eq_true_eq.mpr ha⟩, rfl⟩

/-- Bitwise AND of two `maskOfFinset` bitstrings is the mask of their intersection. -/
theorem bitAnd_maskOfFinset (n : ℕ) (S T : Finset ℕ) :
    bitAnd (maskOfFinset n S) (maskOfFinset n T) = maskOfFinset n (S ∩ T) := by
  ext i
  simp [bitAnd_apply, maskOfFinset, mem_inter]

/-- Explicit `2 × 2` submatrix witness for `esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)`
whenever `2 * l₀ + 1 ≤ k`. -/
theorem exists_esetInc_special_submatrix {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) :
    ∃ x₁ x₂ y₁ y₂ : BitString (4 * k),
      let F := esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)
      F x₁ y₁ = some false ∧ F x₁ y₂ = some false ∧
        F x₂ y₁ = some false ∧ F x₂ y₂ = some true := by
  classical
  let A₀ := Finset.Ico 0 l₀
  let B₁ := Finset.Ico (l₀ + 3) (2 * k + 1)
  let C := Finset.Ico (2 * k + 1) (3 * k - l₀)
  let Sx1 := A₀ ∪ ({l₀, l₀ + 1} : Finset ℕ) ∪ B₁
  let Sx2 := A₀ ∪ ({l₀, l₀ + 2} : Finset ℕ) ∪ B₁
  let Sy1 := A₀ ∪ ({l₀} : Finset ℕ) ∪ C
  let Sy2 := A₀ ∪ ({l₀ + 1} : Finset ℕ) ∪ C
  have hSx1_lt : ∀ a ∈ Sx1, a < 4 * k := by
    intro a ha
    simp only [Sx1, A₀, B₁, mem_union, mem_Ico, mem_insert, mem_singleton] at ha
    omega
  have hSx2_lt : ∀ a ∈ Sx2, a < 4 * k := by
    intro a ha
    simp only [Sx2, A₀, B₁, mem_union, mem_Ico, mem_insert, mem_singleton] at ha
    omega
  have hSy1_lt : ∀ a ∈ Sy1, a < 4 * k := by
    intro a ha
    simp only [Sy1, A₀, C, mem_union, mem_Ico, mem_singleton] at ha
    omega
  have hSy2_lt : ∀ a ∈ Sy2, a < 4 * k := by
    intro a ha
    simp only [Sy2, A₀, C, mem_union, mem_Ico, mem_singleton] at ha
    omega
  have hw_x1 : #Sx1 = 2 * k := by
    have hd1 : Disjoint A₀ ({l₀, l₀ + 1} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_insert,
        mem_singleton] at ha ⊢; omega
    have hd2 : Disjoint (A₀ ∪ ({l₀, l₀ + 1} : Finset ℕ)) B₁ := by
      rw [disjoint_left]; intro a ha
      simp only [A₀, B₁, mem_union, mem_Ico, mem_insert, mem_singleton] at ha ⊢; omega
    have h2 : #({l₀, l₀ + 1} : Finset ℕ) = 2 := Finset.card_pair (by omega)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, h2]
    simp only [A₀, B₁, Nat.card_Ico, tsub_zero]
    omega
  have hw_x2 : #Sx2 = 2 * k := by
    have hd1 : Disjoint A₀ ({l₀, l₀ + 2} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_insert,
        mem_singleton] at ha ⊢; omega
    have hd2 : Disjoint (A₀ ∪ ({l₀, l₀ + 2} : Finset ℕ)) B₁ := by
      rw [disjoint_left]; intro a ha
      simp only [A₀, B₁, mem_union, mem_Ico, mem_insert, mem_singleton] at ha ⊢; omega
    have h2 : #({l₀, l₀ + 2} : Finset ℕ) = 2 := Finset.card_pair (by omega)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, h2]
    simp only [A₀, B₁, Nat.card_Ico, tsub_zero]
    omega
  have hw_y1 : #Sy1 = k := by
    have hd1 : Disjoint A₀ ({l₀} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_singleton] at ha ⊢; omega
    have hd2 : Disjoint (A₀ ∪ ({l₀} : Finset ℕ)) C := by
      rw [disjoint_left]; intro a ha
      simp only [A₀, C, mem_union, mem_Ico, mem_singleton] at ha ⊢; omega
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
    simp only [A₀, C, Nat.card_Ico, tsub_zero]
    omega
  have hw_y2 : #Sy2 = k := by
    have hd1 : Disjoint A₀ ({l₀ + 1} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_singleton] at ha ⊢; omega
    have hd2 : Disjoint (A₀ ∪ ({l₀ + 1} : Finset ℕ)) C := by
      rw [disjoint_left]; intro a ha
      simp only [A₀, C, mem_union, mem_Ico, mem_singleton] at ha ⊢; omega
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
    simp only [A₀, C, Nat.card_Ico, tsub_zero]
    omega
  have hint11 : #(Sx1 ∩ Sy1) = l₀ + 1 := by
    have heq : Sx1 ∩ Sy1 = A₀ ∪ {l₀} := by
      ext a; simp only [Sx1, Sy1, A₀, B₁, C, mem_inter, mem_union, mem_Ico, mem_insert,
        mem_singleton]
      omega
    have hd : Disjoint A₀ ({l₀} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_singleton] at ha ⊢; omega
    rw [heq, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    simp [A₀]
  have hint12 : #(Sx1 ∩ Sy2) = l₀ + 1 := by
    have heq : Sx1 ∩ Sy2 = A₀ ∪ {l₀ + 1} := by
      ext a; simp only [Sx1, Sy2, A₀, B₁, C, mem_inter, mem_union, mem_Ico, mem_insert,
        mem_singleton]
      omega
    have hd : Disjoint A₀ ({l₀ + 1} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_singleton] at ha ⊢; omega
    rw [heq, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    simp [A₀]
  have hint21 : #(Sx2 ∩ Sy1) = l₀ + 1 := by
    have heq : Sx2 ∩ Sy1 = A₀ ∪ {l₀} := by
      ext a; simp only [Sx2, Sy1, A₀, B₁, C, mem_inter, mem_union, mem_Ico, mem_insert,
        mem_singleton]
      omega
    have hd : Disjoint A₀ ({l₀} : Finset ℕ) := by
      rw [disjoint_left]; intro a ha; simp only [A₀, mem_Ico, mem_singleton] at ha ⊢; omega
    rw [heq, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    simp [A₀]
  have hint22 : #(Sx2 ∩ Sy2) = l₀ := by
    have heq : Sx2 ∩ Sy2 = A₀ := by
      ext a; simp only [Sx2, Sy2, A₀, B₁, C, mem_inter, mem_union, mem_Ico, mem_insert,
        mem_singleton]
      omega
    rw [heq]
    simp [A₀]
  let x₁ := maskOfFinset (4 * k) Sx1
  let x₂ := maskOfFinset (4 * k) Sx2
  let y₁ := maskOfFinset (4 * k) Sy1
  let y₂ := maskOfFinset (4 * k) Sy2
  have h_eq_add : ((l₀ + 1 : ℕ) : ℝ) = (l₀ : ℝ) + 1 / 2 + 1 / 2 := by push_cast; ring
  have h_ne_sub : (l₀ : ℝ) + 1 / 2 + 1 / 2 ≠ (l₀ : ℝ) + 1 / 2 - 1 / 2 := by linarith
  have h_eq_sub : (l₀ : ℝ) = (l₀ : ℝ) + 1 / 2 - 1 / 2 := by ring
  refine ⟨x₁, x₂, y₁, y₂, ?_, ?_, ?_, ?_⟩
  · have hx := weight_maskOfFinset hSx1_lt
    have hy := weight_maskOfFinset hSy1_lt
    have hxy := (congrArg weight (bitAnd_maskOfFinset (4 * k) Sx1 Sy1)).trans
      (weight_maskOfFinset fun a ha ↦ hSx1_lt a (mem_inter.mp ha).1)
    change esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2) x₁ y₁ = some false
    rw [esetInc_apply]
    simp only [x₁, y₁, hx, hy, hw_x1, hw_y1, hxy, hint11, and_self, ↓reduceIte, h_eq_add,
      h_ne_sub]
  · have hx := weight_maskOfFinset hSx1_lt
    have hy := weight_maskOfFinset hSy2_lt
    have hxy := (congrArg weight (bitAnd_maskOfFinset (4 * k) Sx1 Sy2)).trans
      (weight_maskOfFinset fun a ha ↦ hSx1_lt a (mem_inter.mp ha).1)
    change esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2) x₁ y₂ = some false
    rw [esetInc_apply]
    simp only [x₁, y₂, hx, hy, hw_x1, hw_y2, hxy, hint12, and_self, ↓reduceIte, h_eq_add,
      h_ne_sub]
  · have hx := weight_maskOfFinset hSx2_lt
    have hy := weight_maskOfFinset hSy1_lt
    have hxy := (congrArg weight (bitAnd_maskOfFinset (4 * k) Sx2 Sy1)).trans
      (weight_maskOfFinset fun a ha ↦ hSx2_lt a (mem_inter.mp ha).1)
    change esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2) x₂ y₁ = some false
    rw [esetInc_apply]
    simp only [x₂, y₁, hx, hy, hw_x2, hw_y1, hxy, hint21, and_self, ↓reduceIte, h_eq_add,
      h_ne_sub]
  · have hx := weight_maskOfFinset hSx2_lt
    have hy := weight_maskOfFinset hSy2_lt
    have hxy := (congrArg weight (bitAnd_maskOfFinset (4 * k) Sx2 Sy2)).trans
      (weight_maskOfFinset fun a ha ↦ hSx2_lt a (mem_inter.mp ha).1)
    change esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2) x₂ y₂ = some true
    rw [esetInc_apply]
    simp only [x₂, y₂, hx, hy, hw_x2, hw_y2, hxy, hint22, and_self, ↓reduceIte, ← h_eq_sub]

/-- Every approximating matrix for `esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)` has rank at
least `2` whenever `2 * l₀ + 1 ≤ k`. -/
theorem two_le_approxRank_esetInc_special {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) :
    2 ≤ approxRankFun (esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)) := by
  rw [approxRankFun_def, le_approxRank_iff (by norm_num)]
  intro A hA
  by_contra hlt
  have hr1 : A.rank ≤ 1 := by omega
  obtain ⟨x₁, x₂, y₁, y₂, h11, h12, h21, h22⟩ := exists_esetInc_special_submatrix hl
  let B : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix ![x₁, x₂] ![y₁, y₂]
  have hBr : B.rank ≤ 1 := (Matrix.rank_submatrix_le A ![x₁, x₂] ![y₁, y₂]).trans hr1
  have hdet0 : B.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    simp only [Fintype.card_fin] at hfull
    omega
  have h11' : (1 / 3 : ℝ) ≤ B 0 0 := by
    have := abs_sub_le_iff.mp (hA.1 x₁ y₁ false h11)
    simp only [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₁ y₁
    linarith
  have h12' : (1 / 3 : ℝ) ≤ B 0 1 := by
    have := abs_sub_le_iff.mp (hA.1 x₁ y₂ false h12)
    simp only [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₁ y₂
    linarith
  have h21' : (1 / 3 : ℝ) ≤ B 1 0 := by
    have := abs_sub_le_iff.mp (hA.1 x₂ y₁ false h21)
    simp only [optSignVal_some_false] at this
    change (1 / 3 : ℝ) ≤ A x₂ y₁
    linarith
  have h22' : B 1 1 ≤ -(1 / 3 : ℝ) := by
    have := abs_sub_le_iff.mp (hA.1 x₂ y₂ true h22)
    simp only [optSignVal_some_true] at this
    change A x₂ y₂ ≤ -(1 / 3 : ℝ)
    linarith
  have hBdet : B.det = B 0 0 * B 1 1 - B 0 1 * B 1 0 := Matrix.det_fin_two B
  have hprod1 : B 0 0 * B 1 1 ≤ -(1 / 9 : ℝ) := by nlinarith
  have hprod2 : (1 / 9 : ℝ) ≤ B 0 1 * B 1 0 := by nlinarith
  linarith

private noncomputable def toLpLin {α : Type*} :
    (α → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 29**: for `2 * l₀ + 1 ≤ k`, the binary logarithm of `approxRankFun` on
`esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)` is at least `√(k * (l₀ + 1 / 2)) / 40000`. -/
theorem lemma29_log_approxRank_esetInc_special {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) :
    Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) / 40000 ≤
      Real.logb 2 (approxRankFun (esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2))) := by
  let F := esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)
  let r : ℕ := approxRankFun F
  have hr2 : 2 ≤ r := two_le_approxRank_esetInc_special hl
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr2)
  let R : ℝ := Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))
  have hR_ge_half : Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) ≤ R :=
    Real.sqrt_le_sqrt (by gcongr; norm_num)
  by_cases hsmall : R / 40000 ≤ 1
  · calc Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) / 40000
        ≤ R / 40000 := by gcongr
      _ ≤ 1 := hsmall
      _ ≤ Real.logb 2 (r : ℝ) := hlog_ge1
  · push Not at hsmall
    have hR_big : (40000 : ℝ) < R := by linarith
    let d₀ : ℕ := Nat.floor (R / 2001)
    have hd₀_lt : (d₀ : ℝ) < R / 2000 := by
      have h1 : (d₀ : ℝ) ≤ R / 2001 := Nat.floor_le (by positivity)
      linarith
    have hR_le_k : R ≤ (k : ℝ) := by
      have hkl : (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      have hsq : (k : ℝ) * ((l₀ : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc R = Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := rfl
        _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
    have hd₀_le_k : d₀ ≤ k := by
      have : (d₀ : ℝ) ≤ (k : ℝ) := hd₀_lt.le.trans (by linarith)
      exact_mod_cast this
    obtain ⟨A, hA, hAr⟩ := exists_approxMatrix_rank_eq (ε := (2 : ℝ) / 3) (by norm_num) F
    change A.rank = r at hAr
    let α : ((Fin k × Bool) → Bool) → BitString (4 * k) := patAlpha k
    let β : (Fin k → Bool) × BitString k → BitString (4 * k) := fun p ↦ patBeta k p.1 p.2
    let A' : Matrix ((Fin k × Bool) → Bool) ((Fin k → Bool) × BitString k) ℝ := A.submatrix α β
    have hA'_rank : A'.rank ≤ r := (Matrix.rank_submatrix_le A α β).trans_eq hAr
    have hA'_abs : ∀ X V w, |A' X (V, w)| ≤ 1 := fun X V w ↦ hA.2 (α X) (β (V, w))
    have h_eq_add : ((l₀ + 1 : ℕ) : ℝ) = (l₀ : ℝ) + 1 / 2 + 1 / 2 := by push_cast; ring
    have h_ne_sub : (l₀ : ℝ) + 1 / 2 + 1 / 2 ≠ (l₀ : ℝ) + 1 / 2 - 1 / 2 := by linarith
    have h_eq_sub : (l₀ : ℝ) = (l₀ : ℝ) + 1 / 2 - 1 / 2 := by ring
    have hA'_l0 : ∀ X V w, weight (patProj k X V + w) = l₀ → A' X (V, w) ≤ -(1 / 3 : ℝ) := by
      intro X V w hw
      have hF : F (α X) (β (V, w)) = some true := by
        dsimp only [F]
        rw [esetInc_apply]
        simp only [α, β, weight_patAlpha, weight_patBeta, weight_bitAnd_pat, hw, and_self,
          ↓reduceIte, ← h_eq_sub]
      have hdiff := abs_sub_le_iff.mp (hA.1 (α X) (β (V, w)) true hF)
      simp only [optSignVal_some_true] at hdiff
      change A (α X) (β (V, w)) ≤ -(1 / 3 : ℝ)
      linarith
    have hA'_l1 : ∀ X V w, weight (patProj k X V + w) = l₀ + 1 →
        (1 / 3 : ℝ) ≤ A' X (V, w) := by
      intro X V w hw
      have hF : F (α X) (β (V, w)) = some false := by
        dsimp only [F]
        rw [esetInc_apply]
        simp only [α, β, weight_patAlpha, weight_patBeta, weight_bitAnd_pat, hw, and_self,
          ↓reduceIte, h_eq_add, h_ne_sub]
      have hdiff := abs_sub_le_iff.mp (hA.1 (α X) (β (V, w)) false hF)
      simp only [optSignVal_some_false] at hdiff
      change (1 / 3 : ℝ) ≤ A (α X) (β (V, w))
      linarith
    obtain ⟨ψ, hψ_l1, hψ_orth, hψ_dual⟩ := exists_paturi_dual_witness hl hd₀_lt
    let hFun (Y : BitString k) (z : BitString k) : ℝ :=
      (1 / (2 : ℝ) ^ (2 * k)) *
        ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)
    have hcard_prod : (∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ)) = (2 : ℝ) ^ (2 * k) := by
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      rw [← pow_add, show k + k = 2 * k by omega]
    have hh_abs : ∀ Y z, |hFun Y z| ≤ 1 := by
      intro Y z
      dsimp only [hFun]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (2 : ℝ) ^ (2 * k)) *
            |∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)|
          ≤ (1 / (2 : ℝ) ^ (2 * k)) *
              ∑ V : Fin k → Bool, ∑ w : BitString k, |A' (patCombine k V (z + w) Y) (V, w)| := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 / (2 : ℝ) ^ (2 * k)) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ) := by
            gcongr with V _ w _
            exact hA'_abs _ _ _
        _ = 1 := by rw [hcard_prod, one_div_mul_cancel (by positivity)]
    have hh_l0 : ∀ Y z, weight z = l₀ → hFun Y z ≤ -(1 / 3 : ℝ) := by
      intro Y z hz
      dsimp only [hFun]
      have hterm : ∀ V w, A' (patCombine k V (z + w) Y) (V, w) ≤ -(1 / 3 : ℝ) := by
        intro V w
        refine hA'_l0 _ _ _ ?_
        have hproj : patProj k (patCombine k V (z + w) Y) V + w = z := by
          rw [patProj_patCombine]
          ext i; simp only [Pi.add_apply, Bool.add_eq_xor]
          cases z i <;> cases w i <;> rfl
        rw [hproj, hz]
      calc (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)
          ≤ (1 / (2 : ℝ) ^ (2 * k)) *
              ∑ _V : Fin k → Bool, ∑ _w : BitString k, -(1 / 3 : ℝ) := by
            gcongr with V _ w _
            exact hterm V w
        _ = -(1 / 3 : ℝ) := by
            have : (∑ _V : Fin k → Bool, ∑ _w : BitString k, -(1 / 3 : ℝ)) =
                -(1 / 3 : ℝ) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
            rw [this, hcard_prod]
            field_simp
    have hh_l1 : ∀ Y z, weight z = l₀ + 1 → (1 / 3 : ℝ) ≤ hFun Y z := by
      intro Y z hz
      dsimp only [hFun]
      have hterm : ∀ V w, (1 / 3 : ℝ) ≤ A' (patCombine k V (z + w) Y) (V, w) := by
        intro V w
        refine hA'_l1 _ _ _ ?_
        have hproj : patProj k (patCombine k V (z + w) Y) V + w = z := by
          rw [patProj_patCombine]
          ext i; simp only [Pi.add_apply, Bool.add_eq_xor]
          cases z i <;> cases w i <;> rfl
        rw [hproj, hz]
      calc (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)
          ≥ (1 / (2 : ℝ) ^ (2 * k)) *
              ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 / 3 : ℝ) := by
            gcongr with V _ w _
            exact hterm V w
        _ = (1 / 3 : ℝ) := by
            have : (∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 / 3 : ℝ)) =
                (1 / 3 : ℝ) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
            rw [this, hcard_prod]
            field_simp
    have havg_lb : (1 / 7 : ℝ) <
        (1 / (2 : ℝ) ^ (3 * k)) *
          ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
            ψ (patProj k X V + w) * A' X (V, w) := by
      have hY_lt : ∀ Y : BitString k, (1 / 7 : ℝ) < ∑ z : BitString k, ψ z * hFun Y z :=
        fun Y ↦ hψ_dual (hFun Y) (hh_abs Y) (hh_l0 Y) (hh_l1 Y)
      have hsum_Y : (2 : ℝ) ^ k * (1 / 7 : ℝ) <
          ∑ Y : BitString k, ∑ z : BitString k, ψ z * hFun Y z := by
        have hcardY : (∑ _Y : BitString k, (1 / 7 : ℝ)) = (2 : ℝ) ^ k * (1 / 7 : ℝ) := by
          simp
        rw [← hcardY]
        exact Finset.sum_lt_sum (fun Y _ ↦ (hY_lt Y).le) ⟨fun _ ↦ false, mem_univ _, hY_lt _⟩
      have hid : ∑ Y : BitString k, ∑ z : BitString k, ψ z * hFun Y z =
          (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k X V + w) * A' X (V, w) := by
        have h1 : ∀ Y z : BitString k, ψ z * hFun Y z =
            (1 / (2 : ℝ) ^ (2 * k)) * ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) := by
          intro Y z
          dsimp only [hFun]
          rw [← mul_assoc, mul_comm (ψ z) (1 / (2 : ℝ) ^ (2 * k)), mul_assoc, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun V _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hproj : patProj k (patCombine k V (z + w) Y) V + w = z := by
            rw [patProj_patCombine]
            ext i; simp only [Pi.add_apply, Bool.add_eq_xor]
            cases z i <;> cases w i <;> rfl
          rw [hproj]
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∑ z : BitString k, ∑ Y : BitString k,
              ∑ V : Fin k → Bool, ∑ w : BitString k,
                ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                  A' (patCombine k V (z + w) Y) (V, w) =
            ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ Y : BitString k, ∑ z : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) := by
          rw [Finset.sum_comm]
          trans ∑ Y : BitString k, ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ z : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w)
          · refine Finset.sum_congr rfl fun Y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ ↦ ?_
            rw [Finset.sum_comm]
        rw [h2]
        have h3 : ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ Y : BitString k, ∑ z : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) =
            ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k X V + w) * A' X (V, w) := by
          trans ∑ V : Fin k → Bool, ∑ w : BitString k,
              ∑ X : (Fin k × Bool) → Bool, ψ (patProj k X V + w) * A' X (V, w)
          · refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            exact sum_patCombine_eq V w (fun X ↦ ψ (patProj k X V + w) * A' X (V, w))
          · trans ∑ V : Fin k → Bool, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k,
                ψ (patProj k X V + w) * A' X (V, w)
            · exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
        rw [h3]
      rw [hid] at hsum_Y
      have hdiv := div_lt_div_of_pos_right hsum_Y (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      have hpow : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k := by
        rw [← pow_add, show 2 * k + k = 3 * k by omega]
      calc (1 / 7 : ℝ) = ((2 : ℝ) ^ k * (1 / 7 : ℝ)) / (2 : ℝ) ^ k := by field_simp
        _ < ((1 / (2 : ℝ) ^ (2 * k)) * _) / (2 : ℝ) ^ k := hdiv
        _ = (1 / (2 : ℝ) ^ (3 * k)) * _ := by rw [hpow]; ring
    let W : Submodule ℝ (EuclideanSpace ℝ ((Fin k × Bool) → Bool)) :=
      Submodule.map toLpLin.toLinearMap (LinearMap.range A'.mulVecLin)
    have hcol_mem : ∀ p : (Fin k → Bool) × BitString k, toLpLin (A'.col p) ∈ W := by
      intro p
      refine ⟨A'.col p, ⟨Pi.single p 1, ?_⟩, rfl⟩
      ext X
      simp [Matrix.mulVec_single, Matrix.col_apply]
    have hW_dim : Module.finrank ℝ W ≤ r := by
      have heq : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.range A'.mulVecLin) :=
        LinearEquiv.finrank_map_eq toLpLin (LinearMap.range A'.mulVecLin)
      rw [heq]
      exact hA'_rank
    let b := stdOrthonormalBasis ℝ W
    let m : ℕ := Module.finrank ℝ W
    let u : Fin m → ((Fin k × Bool) → Bool) → ℝ := fun s X ↦ ((b s : EuclideanSpace ℝ _) : _).ofLp X
    let v : Fin m → (Fin k → Bool) → BitString k → ℝ :=
      fun s V w ↦ @inner ℝ _ _ (b s) ⟨toLpLin (A'.col (V, w)), hcol_mem (V, w)⟩
    have hA'_fac : ∀ X V w, A' X (V, w) = ∑ s : Fin m, u s X * v s V w := by
      intro X V w
      have hrepr := b.sum_repr' ⟨toLpLin (A'.col (V, w)), hcol_mem (V, w)⟩
      have hval := congrArg (fun z : W ↦ (toLpLin.symm (z : EuclideanSpace ℝ _)) X) hrepr
      have hlhs : A' X (V, w) = (toLpLin.symm (toLpLin (A'.col (V, w)))) X := by
        simp [Matrix.col_apply]
      rw [hlhs, ← hval]
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change v s V w * (toLpLin.symm (b s : EuclideanSpace ℝ _)) X = u s X * v s V w
      rw [mul_comm]; rfl
    have hu_norm : ∀ s : Fin m, ∑ X : (Fin k × Bool) → Bool, u s X ^ 2 = 1 := by
      intro s
      have hn1 : ‖(b s : W)‖ = 1 := b.orthonormal.1 s
      have hsq : ‖(b s : EuclideanSpace ℝ ((Fin k × Bool) → Bool))‖ ^ 2 = 1 := by
        change ‖(b s : W)‖ ^ 2 = 1
        rw [hn1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [u, Real.norm_eq_abs, sq_abs] using hsq
    have hv_parseval : ∀ V : Fin k → Bool, ∀ w : BitString k,
        ∑ s : Fin m, v s V w ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
      intro V w
      have hp : ∑ s : Fin m, v s V w ^ 2 =
          ‖(⟨toLpLin (A'.col (V, w)), hcol_mem (V, w)⟩ : W)‖ ^ 2 := by
        have := b.sum_sq_norm_inner_right ⟨toLpLin (A'.col (V, w)), hcol_mem (V, w)⟩
        simpa only [v, Real.norm_eq_abs, sq_abs] using this
      rw [hp]
      change ‖toLpLin (A'.col (V, w))‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k)
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ X : (Fin k × Bool) → Bool, ‖(toLpLin (A'.col (V, w))).ofLp X‖ ^ 2
          ≤ ∑ _X : (Fin k × Bool) → Bool, (1 : ℝ) := by
            gcongr with X
            have hval : (toLpLin (A'.col (V, w))).ofLp X = A' X (V, w) := rfl
            rw [hval, Real.norm_eq_abs, sq_abs]
            nlinarith [abs_le.mp (hA'_abs X V w)]
        _ = (2 : ℝ) ^ (2 * k) := by simp [mul_comm]
    have hv_total : ∑ s : Fin m, ∑ V : Fin k → Bool, ∑ w : BitString k, v s V w ^ 2 ≤
        (2 : ℝ) ^ (4 * k) := by
      calc ∑ s : Fin m, ∑ V : Fin k → Bool, ∑ w : BitString k, v s V w ^ 2
          = ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ s : Fin m, v s V w ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
        _ ≤ ∑ _V : Fin k → Bool, ∑ _w : BitString k, (2 : ℝ) ^ (2 * k) := by
            gcongr with V _ w _
            exact hv_parseval V w
        _ = (2 : ℝ) ^ (4 * k) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul]
            push_cast
            rw [← pow_add, ← pow_add, show k + (k + 2 * k) = 4 * k by omega]
    have hcs_m : ∑ s : Fin m, Real.sqrt (∑ V, ∑ w, v s V w ^ 2) ≤
        Real.sqrt (r : ℝ) * (2 : ℝ) ^ (2 * k) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun s ↦ Real.sqrt (∑ V, ∑ w, v s V w ^ 2))
      have hsq := Real.sqrt_le_sqrt hcs
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsq
      have hsq2 : ∀ s : Fin m, (Real.sqrt (∑ V : Fin k →
        Bool, ∑ w : BitString k, v s V w ^ 2)) ^ 2 =
          ∑ V, ∑ w, v s V w ^ 2 := fun s ↦ Real.sq_sqrt (by positivity)
      simp_rw [hsq2] at hsq
      rw [Real.sqrt_mul (Nat.cast_nonneg m),
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)] at hsq
      calc ∑ s : Fin m, Real.sqrt (∑ V, ∑ w, v s V w ^ 2)
          ≤ Real.sqrt (m : ℝ) *
              Real.sqrt (∑ s : Fin m, ∑ V, ∑ w, v s V w ^ 2) := hsq
        _ ≤ Real.sqrt (r : ℝ) * Real.sqrt ((2 : ℝ) ^ (4 * k)) := by
            gcongr
        _ = Real.sqrt (r : ℝ) * (2 : ℝ) ^ (2 * k) := by
            rw [show (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    have hbilin_total :
        |∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
            ψ (patProj k X V + w) * A' X (V, w)| ≤
          ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) * (Real.sqrt (r : ℝ) * (2 : ℝ) ^ (2 * k)) := by
      have hswap : ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
            ψ (patProj k X V + w) * A' X (V, w) =
          ∑ s : Fin m, ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
            ψ (patProj k X V + w) * u s X * v s V w := by
        simp_rw [hA'_fac, Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ V : Fin k → Bool, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k, ∑ s : Fin m,
            ψ (patProj k X V + w) * u s X * v s V w
        · refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun X _ ↦
            Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        · rw [Finset.sum_comm]
          trans ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ s : Fin m, ∑ w : BitString k,
              ψ (patProj k X V + w) * u s X * v s V w
          · exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
          · trans ∑ X : (Fin k × Bool) → Bool, ∑ s : Fin m, ∑ V : Fin k → Bool, ∑ w : BitString k,
                ψ (patProj k X V + w) * u s X * v s V w
            · exact Finset.sum_congr rfl fun X _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
      rw [hswap]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : Fin m, |∑ X, ∑ V, ∑ w, ψ (patProj k X V + w) * u s X * v s V w|
          ≤ ∑ s : Fin m, ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) * 1 *
              Real.sqrt (∑ V, ∑ w, v s V w ^ 2) := by
            gcongr with s
            have hb := bilinear_pattern_bound hd₀_le_k hψ_l1 hψ_orth (u s) (v s)
            rwa [hu_norm s, Real.sqrt_one] at hb
        _ = ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) *
              ∑ s : Fin m, Real.sqrt (∑ V, ∑ w, v s V w ^ 2) := by
            simp_rw [mul_one, ← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) * (Real.sqrt (r : ℝ) * (2 : ℝ) ^ (2 * k)) := by
            gcongr
    have hcontra : (1 / 7 : ℝ) < Real.sqrt (r : ℝ) / Real.sqrt ((2 : ℝ) ^ d₀) := by
      have h1 : (1 / (2 : ℝ) ^ (3 * k)) *
            ∑ X, ∑ V, ∑ w, ψ (patProj k X V + w) * A' X (V, w) ≤
          (1 / (2 : ℝ) ^ (3 * k)) *
            (((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) *
              (Real.sqrt (r : ℝ) * (2 : ℝ) ^ (2 * k))) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbilin_total) (by positivity)
      have hpow : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add, show k + 2 * k = 3 * k by omega]
      calc (1 / 7 : ℝ) < _ := havg_lb
        _ ≤ _ := h1
        _ = Real.sqrt (r : ℝ) / Real.sqrt ((2 : ℝ) ^ d₀) := by rw [hpow]; field_simp
    have hpow_lt : (2 : ℝ) ^ d₀ < 49 * (r : ℝ) := by
      have hlt_sq : (1 / 7 : ℝ) ^ 2 < (Real.sqrt (r : ℝ) / Real.sqrt ((2 : ℝ) ^ d₀)) ^ 2 :=
        pow_lt_pow_left₀ hcontra (by positivity) two_ne_zero
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (by positivity),
        one_pow] at hlt_sq
      have h49 : (1 / 49 : ℝ) < (r : ℝ) / (2 : ℝ) ^ d₀ := by linarith
      rw [lt_div_iff₀ (by positivity)] at h49
      linarith
    have hlog_lt : (d₀ : ℝ) < 6 + Real.logb 2 (r : ℝ) := by
      have h2d : Real.logb 2 ((2 : ℝ) ^ d₀) = (d₀ : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hlt1 : Real.logb 2 ((2 : ℝ) ^ d₀) < Real.logb 2 (49 * (r : ℝ)) :=
        Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_lt
      have hlt2 : Real.logb 2 (49 * (r : ℝ)) = Real.logb 2 49 + Real.logb 2 (r : ℝ) :=
        Real.logb_mul (by norm_num) hr_pos.ne'
      have hlt49 : Real.logb 2 49 < 6 := by
        calc Real.logb 2 49 < Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) :=
              Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
          _ = 6 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      linarith
    have hlt_fl : R / 2001 < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one (R / 2001)
    have h_final : R / 40000 ≤ Real.logb 2 (r : ℝ) := by linarith
    exact (by gcongr : Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) / 40000 ≤ R / 40000).trans h_final

end Papers.lipics_stacs_2024_39
