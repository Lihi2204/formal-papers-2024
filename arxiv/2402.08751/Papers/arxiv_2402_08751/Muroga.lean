module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Muroga's Weight Bound and Rational Unit-Sphere Approximation for Linear Threshold Functions

This helper module provides two self-contained results used for Corollary 3.1 (`cor:sym_lt`) in
`SymCircuits.lean`:

1. `exists_muroga_weights`: Every `n`-input linear threshold function `f` has an integer
   representation `(w, b)` with `|w_j| ≤ (n + 1)^(n + 1)` and `|b| ≤ (n + 1)^(n + 1)` (proved via
   exact rational extreme-point pivoting and Cramer's rule).
2. `exists_ratUnit_threshold`: Every non-constant `n`-input linear threshold function `f` has a
   rational unit-norm representation `(v, β) ∈ ℚⁿ × ℚ` (`∑ (v j)² = 1`) with uniform positive
   margin `δ_n = 1 / (8 * (n + 1)^(n + 2))` and rational entries of resolution `O(n log n)` (proved
   via stereographic projection onto the rational unit sphere `S^{n-1} ∩ ℚⁿ`).
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

/-! ### Part 1: Determinant bound for `{-1, 0, 1}` matrices -/

private lemma prod_abs_le_one {k : ℕ} (f : Fin k → ℤ) (hf : ∀ i, |f i| ≤ 1) :
    ∏ i : Fin k, |f i| ≤ 1 := by
  classical
  have hgen : ∀ s : Finset (Fin k), ∏ i ∈ s, |f i| ≤ 1 := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha]
    have hnn : 0 ≤ ∏ i ∈ s, |f i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    nlinarith [hf a, abs_nonneg (f a)]
  exact hgen Finset.univ

private lemma abs_det_le_pow_of_abs_le_one {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (k : ℤ) ^ k := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (1 : ℤ) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp only [h, Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_smul,
          abs_neg, Finset.abs_prod] <;>
        exact prod_abs_le_one (fun i => M (σ i) i) (fun i => hM (σ i) i)
    _ = ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℤ) := by simp
    _ = ((Nat.factorial k : ℕ) : ℤ) := by simp [Fintype.card_perm]
    _ ≤ (k : ℤ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k

/-! ### Part 2: Rational extreme-point pivoting for Muroga's weight bound -/

private lemma exists_nonzero_orth_of_finrank_lt {N : ℕ}
    (S : Submodule ℚ (Fin N → ℚ)) (hS : Module.finrank ℚ S < N) :
    ∃ d : Fin N → ℚ, d ≠ 0 ∧ ∀ u ∈ S, ∑ k : Fin N, u k * d k = 0 := by
  classical
  let φ : (Fin N → ℚ) →ₗ[ℚ] Module.Dual ℚ S :=
    { toFun := fun d =>
        { toFun := fun u => ∑ k : Fin N, u.1 k * d k
          map_add' := fun u v => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, Finset.mul_sum] }
      map_add' := fun d₁ d₂ => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c d => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_left_comm, Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank ℚ (Fin N → ℚ) = N := by simp
    have hcod : Module.finrank ℚ (Module.Dual ℚ S) = Module.finrank ℚ S :=
      Subspace.dual_finrank_eq
    have hrng : Module.finrank ℚ (LinearMap.range φ) ≤ Module.finrank ℚ (Module.Dual ℚ S) :=
      Submodule.finrank_le _
    omega
  have hne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨d, hd_ne, fun u hu => ?_⟩
  have h0 : φ d ⟨u, hu⟩ = 0 := by
    rw [LinearMap.mem_ker.mp hd_mem]
    rfl
  exact h0

private lemma exists_vertex_of_constraints {N : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Fin N → ℚ) (rhs : ι → ℚ) (σ : Fin N → ℚ)
    (hσ_ne : ∀ k : Fin N, σ k ≠ 0)
    (h_orth : ∀ k : Fin N, ∃ i ∈ I, A i = (fun j => if j = k then σ k else 0) ∧ rhs i = 0)
    (v₀ : Fin N → ℚ)
    (hv₀ : ∀ i ∈ I, rhs i ≤ ∑ j : Fin N, A i j * v₀ j) :
    ∃ (v : Fin N → ℚ) (B : Fin N → ι),
      (∀ r : Fin N, B r ∈ I) ∧
      (∀ i ∈ I, rhs i ≤ ∑ j : Fin N, A i j * v j) ∧
      (∀ r : Fin N, ∑ j : Fin N, A (B r) j * v j = rhs (B r)) ∧
      LinearIndependent ℚ (fun r : Fin N => A (B r)) := by
  classical
  let tight : (Fin N → ℚ) → Finset ι := fun v =>
    I.filter fun i => ∑ j : Fin N, A i j * v j = rhs i
  let spanTight : (Fin N → ℚ) → Submodule ℚ (Fin N → ℚ) := fun v =>
    Submodule.span ℚ ((fun i => A i) '' (tight v : Set ι))
  have hstep : ∀ d : ℕ, ∀ v : Fin N → ℚ,
      (∀ i ∈ I, rhs i ≤ ∑ j : Fin N, A i j * v j) →
      N - Module.finrank ℚ (spanTight v) ≤ d →
      ∃ v' : Fin N → ℚ,
        (∀ i ∈ I, rhs i ≤ ∑ j : Fin N, A i j * v' j) ∧
        Module.finrank ℚ (spanTight v') = N := by
    intro d
    induction d with
    | zero =>
      intro v hv hle
      have hleN : Module.finrank ℚ (spanTight v) ≤ N := by
        simpa using Submodule.finrank_le (spanTight v)
      exact ⟨v, hv, by omega⟩
    | succ d ih =>
      intro v hv hle
      by_cases hfull : Module.finrank ℚ (spanTight v) = N
      · exact ⟨v, hv, hfull⟩
      · have hlt : Module.finrank ℚ (spanTight v) < N := by
          have hleN : Module.finrank ℚ (spanTight v) ≤ N := by
            simpa using Submodule.finrank_le (spanTight v)
          omega
        obtain ⟨dir₀, hdir₀_ne, hdir₀_orth⟩ :=
          exists_nonzero_orth_of_finrank_lt (spanTight v) hlt
        have hex_coord : ∃ k : Fin N, dir₀ k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hdir₀_ne (funext hall)
        obtain ⟨k₀, hk₀⟩ := hex_coord
        let dir : Fin N → ℚ := if σ k₀ * dir₀ k₀ < 0 then dir₀ else -dir₀
        have hdir_orth : ∀ u ∈ spanTight v, ∑ j : Fin N, u j * dir j = 0 := by
          intro u hu
          by_cases hneg : σ k₀ * dir₀ k₀ < 0
          · simp only [dir, hneg, ↓reduceIte]
            exact hdir₀_orth u hu
          · simp only [dir, hneg, ↓reduceIte, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
              neg_eq_zero]
            exact hdir₀_orth u hu
        have hdir_neg : σ k₀ * dir k₀ < 0 := by
          by_cases hneg : σ k₀ * dir₀ k₀ < 0
          · simp [dir, hneg]
          · have hne : σ k₀ * dir₀ k₀ ≠ 0 := mul_ne_zero (hσ_ne k₀) hk₀
            have hpos : 0 < σ k₀ * dir₀ k₀ := lt_of_le_of_ne (not_lt.mp hneg) hne.symm
            simp only [dir, hneg, ↓reduceIte, Pi.neg_apply, mul_neg, Left.neg_neg_iff]
            exact hpos
        let S : Finset ι := I.filter fun i => ∑ j : Fin N, A i j * dir j < 0
        have hS_ne : S.Nonempty := by
          obtain ⟨i₀, hi₀I, hi₀A, _⟩ := h_orth k₀
          refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀I, ?_⟩⟩
          rw [hi₀A]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hdir_neg
        let stepLen : ι → ℚ := fun i =>
          ((∑ j : Fin N, A i j * v j) - rhs i) / (-(∑ j : Fin N, A i j * dir j))
        obtain ⟨iStar, hiStar_S, hiStar_min⟩ := Finset.exists_min_image S stepLen hS_ne
        let tStar : ℚ := stepLen iStar
        have hiStar_I : iStar ∈ I := (Finset.mem_filter.mp hiStar_S).1
        have hiStar_neg : ∑ j : Fin N, A iStar j * dir j < 0 := (Finset.mem_filter.mp hiStar_S).2
        have htStar_nonneg : 0 ≤ tStar := by
          apply div_nonneg
          · linarith [hv iStar hiStar_I]
          · linarith
        let v₁ : Fin N → ℚ := fun j => v j + tStar * dir j
        have hv₁_feas : ∀ i ∈ I, rhs i ≤ ∑ j : Fin N, A i j * v₁ j := by
          intro i hiI
          have hlin : (∑ j : Fin N, A i j * v₁ j) =
              (∑ j : Fin N, A i j * v j) + tStar * (∑ j : Fin N, A i j * dir j) := by
            simp only [v₁, mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
          rw [hlin]
          by_cases hiS : i ∈ S
          · have hi_neg : ∑ j : Fin N, A i j * dir j < 0 := (Finset.mem_filter.mp hiS).2
            have hle_step : tStar ≤ stepLen i := hiStar_min i hiS
            have hden_pos : 0 < -(∑ j : Fin N, A i j * dir j) := by linarith
            have hmul : tStar * (-(∑ j : Fin N, A i j * dir j)) ≤
                (∑ j : Fin N, A i j * v j) - rhs i := by
              have h1 := mul_le_mul_of_nonneg_right hle_step (le_of_lt hden_pos)
              dsimp only [stepLen] at h1
              rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at h1
            linarith
          · have hi_nonneg : 0 ≤ ∑ j : Fin N, A i j * dir j := by
              simp only [S, Finset.mem_filter, hiI, true_and, not_lt] at hiS
              exact hiS
            have : 0 ≤ tStar * (∑ j : Fin N, A i j * dir j) := mul_nonneg htStar_nonneg hi_nonneg
            linarith [hv i hiI]
        have htight_sub : tight v ⊆ tight v₁ := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          have hlin : (∑ j : Fin N, A i j * v₁ j) =
              (∑ j : Fin N, A i j * v j) + tStar * (∑ j : Fin N, A i j * dir j) := by
            simp only [v₁, mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
          have horth_i : ∑ j : Fin N, A i j * dir j = 0 :=
            hdir_orth (A i) (Submodule.subset_span ⟨i, Finset.mem_filter.mpr hi, rfl⟩)
          rw [hlin, horth_i, mul_zero, add_zero, hi.2]
        have hiStar_tight : iStar ∈ tight v₁ := by
          rw [Finset.mem_filter]
          refine ⟨hiStar_I, ?_⟩
          have hlin : (∑ j : Fin N, A iStar j * v₁ j) =
              (∑ j : Fin N, A iStar j * v j) + tStar * (∑ j : Fin N, A iStar j * dir j) := by
            simp only [v₁, mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
          have hden_ne : -(∑ j : Fin N, A iStar j * dir j) ≠ 0 := by linarith
          have hmul : tStar * (-(∑ j : Fin N, A iStar j * dir j)) =
              (∑ j : Fin N, A iStar j * v j) - rhs iStar :=
            div_mul_cancel₀ _ hden_ne
          linarith
        have hspan_lt : spanTight v < spanTight v₁ := by
          refine lt_of_le_of_ne ?_ ?_
          · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))
          · intro hEq
            have hmem : A iStar ∈ spanTight v := by
              rw [hEq]
              exact Submodule.subset_span ⟨iStar, hiStar_tight, rfl⟩
            have h0 := hdir_orth (A iStar) hmem
            linarith
        have hrank_lt : Module.finrank ℚ (spanTight v) < Module.finrank ℚ (spanTight v₁) :=
          Submodule.finrank_lt_finrank_of_lt hspan_lt
        exact ih v₁ hv₁_feas (by omega)
  obtain ⟨v, hv_feas, hrank⟩ := hstep N v₀ hv₀ (Nat.sub_le _ _)
  have htop : spanTight v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using hrank
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℚ ((fun i => A i) '' (tight v : Set ι))
  have hs_top : Submodule.span ℚ s = ⊤ := hs_span.trans htop
  have hs_fin : s.Finite := ((Finset.finite_toSet (tight v)).image (fun i => A i)).subset hs_sub
  let sF : Finset (Fin N → ℚ) := hs_fin.toFinset
  have hsF_eq : (sF : Set (Fin N → ℚ)) = s := Set.Finite.coe_toFinset hs_fin
  have hsF_li : LinearIndependent ℚ (fun x : sF => (x : Fin N → ℚ)) := by
    let eS : sF ≃ s :=
      { toFun := fun x => ⟨x.1, by rw [← hsF_eq]; exact Finset.mem_coe.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_coe.mp (by rw [hsF_eq]; exact x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact hs_li.comp eS eS.injective
  have hsF_span : ⊤ ≤ Submodule.span ℚ (Set.range (fun x : sF => (x : Fin N → ℚ))) := by
    have hrange : Set.range (fun x : sF => (x : Fin N → ℚ)) = s := by
      ext y
      simp only [Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hsF_eq]; exact Finset.mem_coe.mpr hx
      · intro hy
        exact ⟨y, Finset.mem_coe.mp (by rw [hsF_eq]; exact hy), rfl⟩
    rw [hrange, hs_top]
  let b : Module.Basis sF ℚ (Fin N → ℚ) := Module.Basis.mk hsF_li hsF_span
  have hcard_s : Fintype.card sF = N := by
    have h1 := Module.finrank_eq_card_basis b
    simpa using h1.symm
  let e : Fin N ≃ sF := (Fintype.equivFinOfCardEq hcard_s).symm
  have hpick : ∀ r : Fin N, ∃ i ∈ tight v, A i = (e r).1 := by
    intro r
    have hmem : (e r).1 ∈ s := by rw [← hsF_eq]; exact (e r).2
    exact hs_sub hmem
  choose B hB_tight hB_eq using hpick
  refine ⟨v, B, fun r => (Finset.mem_filter.mp (hB_tight r)).1, hv_feas,
    fun r => (Finset.mem_filter.mp (hB_tight r)).2, ?_⟩
  have hfun : (fun r : Fin N => A (B r)) = (fun x : sF => (x : Fin N → ℚ)) ∘ e := by
    funext r
    exact hB_eq r
  rw [hfun]
  exact hsF_li.comp e e.injective

private lemma det_ne_zero_of_linearIndependent_rows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ)
    (hli : LinearIndependent ℚ M) : M.det ≠ 0 := by
  cases N with
  | zero => simp
  | succ N =>
    let bM : Module.Basis (Fin (N + 1)) ℚ (Fin (N + 1) → ℚ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
      fun c r => bM.repr (Pi.single (M := fun _ : Fin (N + 1) => ℚ) c 1) r
    have hLM : L * M = 1 := by
      ext c j
      have hcomb := bM.sum_repr (Pi.single (M := fun _ : Fin (N + 1) => ℚ) c (1 : ℚ))
      have hj := congrFun hcomb j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hbM_eq : ∀ x : Fin (N + 1), bM x j = M x j := fun x =>
        congrFun (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)) x) j
      simp_rw [hbM_eq] at hj
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hpi : Pi.single (M := fun _ : Fin (N + 1) => ℚ) c (1 : ℚ) j =
          if c = j then 1 else 0 := by
        by_cases h : j = c
        · subst h; simp
        · simp [h, Ne.symm h]
      simpa [L, hpi] using hj
    exact Matrix.det_ne_zero_of_left_inverse hLM

/-- **Muroga's integer weight bound**: Every `n`-input linear threshold function admits integer
weights `w ∈ ℤⁿ` and bias `b ∈ ℤ` satisfying `|w_j| ≤ (n + 1)^(n + 1)` and
`|b| ≤ (n + 1)^(n + 1)`. -/
theorem exists_muroga_weights {n : ℕ} {f : BooleanFunction n} (hf : IsLinearThreshold f) :
    ∃ (w : Fin n → ℤ) (b : ℤ),
      (∀ x : BitString n, f x = linearThresholdFn w b x) ∧
      (∀ j : Fin n, (w j).natAbs ≤ (n + 1) ^ (n + 1)) ∧
      b.natAbs ≤ (n + 1) ^ (n + 1) := by
  classical
  obtain ⟨w₀, b₀, hw₀⟩ := hf
  let N := n + 1
  let v₀ : Fin N → ℚ := fun k =>
    Fin.lastCases ((2 * b₀ - 1 : ℤ) : ℚ) (fun j => ((2 * w₀ j : ℤ) : ℚ)) k
  let σ : Fin N → ℚ := fun k => if 0 ≤ v₀ k then 1 else -1
  let ι := BitString n ⊕ Fin N
  let A_int : ι → Fin N → ℤ := fun i k =>
    match i with
    | Sum.inl x =>
      let s : ℤ := if f x then 1 else -1
      Fin.lastCases (-s) (fun j => s * bitVal (x j)) k
    | Sum.inr m =>
      if k = m then (if 0 ≤ v₀ m then 1 else -1) else 0
  let rhs_int : ι → ℤ := fun i =>
    match i with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let A : ι → Fin N → ℚ := fun i k => (A_int i k : ℚ)
  let rhs : ι → ℚ := fun i => (rhs_int i : ℚ)
  have hσ_ne : ∀ k : Fin N, σ k ≠ 0 := by
    intro k; dsimp only [σ]; split_ifs <;> norm_num
  have h_orth : ∀ k : Fin N,
      ∃ i ∈ (Finset.univ : Finset ι), A i = (fun j => if j = k then σ k else 0) ∧ rhs i = 0 := by
    intro k
    refine ⟨Sum.inr k, Finset.mem_univ _, ?_, by simp [rhs, rhs_int]⟩
    funext j
    simp only [A, A_int, σ]
    split_ifs <;> simp
  have hv₀_feas : ∀ i ∈ (Finset.univ : Finset ι), rhs i ≤ ∑ j : Fin N, A i j * v₀ j := by
    intro i _
    cases i with
    | inl x =>
      simp only [rhs, rhs_int, Int.cast_one]
      rw [Fin.sum_univ_castSucc]
      simp only [A, A_int, v₀, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hdot : (∑ j : Fin n, (((if f x then (1 : ℤ) else -1) * bitVal (x j) : ℤ) : ℚ) *
          ((2 * w₀ j : ℤ) : ℚ)) =
          ((if f x then (1 : ℤ) else -1 : ℤ) : ℚ) * ((2 * dotBit w₀ x : ℤ) : ℚ) := by
        simp only [dotBit_eq]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      cases hfx : f x with
      | true =>
        have hlt : b₀ ≤ dotBit w₀ x := by
          have := hw₀ x; rw [hfx] at this; simpa [linearThresholdFn_eq] using this.symm
        simp only [↓reduceIte, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
        have : (1 : ℤ) ≤ 2 * dotBit w₀ x - (2 * b₀ - 1) := by omega
        have hq : (1 : ℚ) ≤ ((2 * dotBit w₀ x - (2 * b₀ - 1) : ℤ) : ℚ) := by exact_mod_cast this
        push_cast at hq ⊢
        linarith
      | false =>
        have hlt : dotBit w₀ x < b₀ := by
          have := hw₀ x; rw [hfx] at this; simpa [linearThresholdFn_eq] using this.symm
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg,
          one_mul, neg_mul]
        have : (1 : ℤ) ≤ (2 * b₀ - 1) - 2 * dotBit w₀ x := by omega
        have hq : (1 : ℚ) ≤ (((2 * b₀ - 1) - 2 * dotBit w₀ x : ℤ) : ℚ) := by exact_mod_cast this
        push_cast at hq ⊢
        linarith
    | inr m =>
      simp only [rhs, rhs_int, Int.cast_zero, A, A_int]
      have hsum : (∑ j : Fin N, ((if j = m then (if 0 ≤ v₀ m then (1 : ℤ) else -1) else 0 : ℤ) : ℚ)
          * v₀ j) = σ m * v₀ m := by
        have hpt : ∀ j : Fin N,
            ((if j = m then (if 0 ≤ v₀ m then (1 : ℤ) else -1) else 0 : ℤ) : ℚ) * v₀ j =
              if j = m then σ m * v₀ m else 0 := by
          intro j
          by_cases hjm : j = m
          · subst hjm; simp only [↓reduceIte, σ]; split_ifs <;> simp
          · simp [hjm]
        rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_ite_eq']
        simp
      rw [hsum]
      simp only [σ]
      split_ifs with h <;> linarith
  obtain ⟨v, B, _, hv_feas, hv_tight, hB_lin⟩ :=
    exists_vertex_of_constraints (Finset.univ : Finset ι) A rhs σ hσ_ne h_orth v₀ hv₀_feas
  let M_int : Matrix (Fin N) (Fin N) ℤ := fun r c => A_int (B r) c
  let M_q : Matrix (Fin N) (Fin N) ℚ := M_int.map (Int.castRingHom ℚ)
  have hM_det_ne : M_q.det ≠ 0 := det_ne_zero_of_linearIndependent_rows M_q hB_lin
  have hdet_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hM_det_ne
    rw [show M_q.det = (M_int.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) M_int).symm,
      h0, Int.cast_zero]
  let rhs_B : Fin N → ℤ := fun r => rhs_int (B r)
  let sgn : ℤ := if 0 < M_int.det then 1 else -1
  let D : ℤ := sgn * M_int.det
  have hD_pos : 0 < D := by
    simp only [D, sgn]
    split_ifs with h
    · linarith
    · have : M_int.det < 0 := lt_of_le_of_ne (not_lt.mp h) hdet_int_ne
      linarith
  let u : Fin N → ℤ := fun k => sgn * (M_int.adjugate.mulVec rhs_B k)
  have hu_eq : ∀ k : Fin N, (u k : ℚ) = (D : ℚ) * v k := by
    have hMv : M_q.mulVec v = fun r => (rhs_B r : ℚ) := by
      funext r
      change ∑ c : Fin N, (A_int (B r) c : ℚ) * v c = (rhs_int (B r) : ℚ)
      exact hv_tight r
    let adj_q : Matrix (Fin N) (Fin N) ℚ := M_int.adjugate.map (Int.castRingHom ℚ)
    have hadj_mul : adj_q * M_q = (M_int.det : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) := by
      ext i j
      have h := congrFun (congrFun (Matrix.adjugate_mul M_int) i) j
      simp only [adj_q, M_q, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [show (∑ k : Fin N, (M_int.adjugate i k : ℚ) * (M_int k j : ℚ)) =
          (((M_int.adjugate * M_int) i j : ℤ) : ℚ) by simp [Matrix.mul_apply]]
      rw [h]
      by_cases hij : i = j <;> simp [hij]
    have hadj : adj_q.mulVec (M_q.mulVec v) = (M_int.det : ℚ) • v := by
      rw [Matrix.mulVec_mulVec, hadj_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMv] at hadj
    intro k
    have hk := congrFun hadj k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    have hadj_q : adj_q.mulVec (fun r => (rhs_B r : ℚ)) k =
        ((M_int.adjugate.mulVec rhs_B k : ℤ) : ℚ) := by
      simp [adj_q, Matrix.mulVec, dotProduct]
    rw [hadj_q] at hk
    simp only [u, D]
    rw [Int.cast_mul, Int.cast_mul, mul_assoc, ← hk]
  have hu_bound : ∀ k : Fin N, (u k).natAbs ≤ N ^ N := by
    intro k
    let M_rep : Matrix (Fin N) (Fin N) ℤ := M_int.updateCol k (fun r => sgn * rhs_B r)
    have hdet_rep : M_rep.det = u k := by
      have hcram : M_rep.det = M_int.cramer (fun r => sgn * rhs_B r) k := by
        simp [M_rep, Matrix.cramer_apply]
      rw [hcram, Matrix.cramer_eq_adjugate_mulVec]
      simp only [u, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hM_rep_le : ∀ r c : Fin N, |M_rep r c| ≤ 1 := by
      intro r c
      by_cases hck : c = k
      · subst hck
        simp only [M_rep, Matrix.updateCol_self, abs_mul]
        have hs : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
        have hr : |rhs_B r| ≤ 1 := by
          simp only [rhs_B, rhs_int]
          cases B r <;> norm_num
        rw [hs, one_mul]; exact hr
      · have hne : M_rep r c = M_int r c := Matrix.updateCol_ne hck
        rw [hne]
        dsimp only [M_int]
        cases hB : B r with
        | inl x =>
          simp only [A_int]
          refine Fin.lastCases ?_ (fun j => ?_) c
          · simp only [Fin.lastCases_last, abs_neg]; split_ifs <;> norm_num
          · simp only [Fin.lastCases_castSucc, abs_mul]
            cases f x <;> cases x j <;> simp [bitVal_eq]
        | inr m =>
          simp only [A_int]
          split_ifs <;> norm_num
    have hle := abs_det_le_pow_of_abs_le_one M_rep hM_rep_le
    rw [hdet_rep] at hle
    exact_mod_cast (show ((u k).natAbs : ℤ) ≤ (N : ℤ) ^ N by rw [Int.natCast_natAbs]; exact hle)
  refine ⟨fun j => u j.castSucc, u (Fin.last n), ?_, fun j => hu_bound j.castSucc,
    hu_bound (Fin.last n)⟩
  intro x
  have hfeas_x := hv_feas (Sum.inl x) (Finset.mem_univ _)
  simp only [rhs, rhs_int, Int.cast_one] at hfeas_x
  have hmul_D : (D : ℚ) ≤ (D : ℚ) * (∑ k : Fin N, A (Sum.inl x) k * v k) := by
    have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
    nlinarith
  have hsum_u : (D : ℚ) * (∑ k : Fin N, A (Sum.inl x) k * v k) =
      ((∑ k : Fin N, A_int (Sum.inl x) k * u k : ℤ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => by
      simp only [A, hu_eq k]
      ring
  rw [hsum_u] at hmul_D
  have hint : D ≤ ∑ k : Fin N, A_int (Sum.inl x) k * u k := by exact_mod_cast hmul_D
  rw [Fin.sum_univ_castSucc] at hint
  simp only [A_int, Fin.lastCases_castSucc, Fin.lastCases_last] at hint
  have hdot : (∑ j : Fin n, (if f x then (1 : ℤ) else -1) * bitVal (x j) * u j.castSucc) =
      (if f x then (1 : ℤ) else -1) * dotBit (fun j => u j.castSucc) x := by
    simp only [dotBit_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdot] at hint
  cases hfx : f x with
  | true =>
    simp only [hfx, ↓reduceIte, one_mul, neg_mul] at hint
    have : u (Fin.last n) ≤ dotBit (fun j => u j.castSucc) x := by omega
    simp [linearThresholdFn_eq, this]
  | false =>
    simp only [hfx, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] at hint
    have : ¬ (u (Fin.last n) ≤ dotBit (fun j => u j.castSucc) x) := by omega
    simp [linearThresholdFn_eq, this]

/-! ### Part 3: Rational unit-sphere approximation via stereographic projection -/

private lemma stereographic_sqNorm_eq_one {n : ℕ} (hn : 0 < n) (s : ℚ) (hs : s ^ 2 = 1)
    (t : Fin (n - 1) → ℚ) :
    let den : ℚ := (∑ k : Fin (n - 1), (t k) ^ 2) + 1
    let v : Fin n → ℚ := fun j =>
      if h : j.val = 0 then s * ((∑ k : Fin (n - 1), (t k) ^ 2) - 1) / den
      else 2 * t ⟨j.val - 1, by omega⟩ / den
    ∑ j : Fin n, (v j) ^ 2 = 1 := by
  intro den v
  have hden_pos : (0 : ℚ) < den := by
    have : (0 : ℚ) ≤ ∑ k : Fin (n - 1), (t k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hden_ne : den ≠ 0 := ne_of_gt hden_pos
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    set S : ℚ := ∑ k : Fin m, (t k) ^ 2
    have htail : (∑ x : Fin m, (2 * t ⟨x.val, x.isLt⟩ / den) ^ 2) = 4 * S / den ^ 2 := by
      simp only [div_pow, ← Finset.sum_div]
      congr 1
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        have hk : (⟨k.val, k.isLt⟩ : Fin m) = k := Fin.ext rfl
        rw [hk]
        ring
    rw [htail]
    have hden_eq : den = S + 1 := rfl
    rw [div_pow, mul_pow, hs, one_mul, ← add_div]
    rw [div_eq_iff (pow_ne_zero 2 hden_ne), one_mul, hden_eq]
    change (S - 1) ^ 2 + 4 * S = (S + 1) ^ 2
    ring

private lemma stereographic_approx_unit {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (hu_sq : ∑ j : Fin n, (u j) ^ 2 = 1) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (v : Fin n → ℚ) (D_nat : ℕ),
      0 < D_nat ∧
      D_nat ≤ n * Q ^ 2 ∧
      (∑ j : Fin n, (v j) ^ 2 = 1) ∧
      (∀ j : Fin n, |(v j : ℝ) - u j| ≤ (2 + 4 * (n : ℝ)) / (Q : ℝ)) ∧
      (∀ j : Fin n, ∃ num : ℤ, num.natAbs ≤ 2 * D_nat ∧ v j = (num : ℚ) / (D_nat : ℚ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQne : (Q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hQ
  let j0 : Fin n := ⟨0, hn⟩
  let sInt : ℤ := if 0 ≤ u j0 then -1 else 1
  let s : ℚ := (sInt : ℚ)
  have hs_abs : |sInt| = 1 := by simp only [sInt]; split_ifs <;> norm_num
  have hs_sq : s ^ 2 = 1 := by simp only [s, sInt]; split_ifs <;> norm_num
  have hs_real_sq : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq
  have hsu_nonpos : (s : ℝ) * u j0 ≤ 0 := by
    simp only [s, sInt]; split_ifs with h <;> push_cast <;> linarith
  have h1_sub_ge : (1 : ℝ) ≤ 1 - (s : ℝ) * u j0 := by linarith
  have h1_sub_ne : 1 - (s : ℝ) * u j0 ≠ 0 := by linarith
  let tReal : Fin (n - 1) → ℝ := fun k =>
    u ⟨k.val + 1, by omega⟩ / (1 - (s : ℝ) * u j0)
  have htReal_abs_le : ∀ k : Fin (n - 1), |tReal k| ≤ 1 := by
    intro k
    have hu_le : |u ⟨k.val + 1, by omega⟩| ≤ 1 := by
      have hsq : (u ⟨k.val + 1, by omega⟩) ^ 2 ≤ 1 := by
        rw [← hu_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ _)
      nlinarith [sq_abs (u ⟨k.val + 1, by omega⟩), abs_nonneg (u ⟨k.val + 1, by omega⟩)]
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - (s : ℝ) * u j0)]
    exact (div_le_one (by linarith)).mpr (le_trans hu_le h1_sub_ge)
  let tNum : Fin (n - 1) → ℤ := fun k => ⌊(Q : ℝ) * tReal k⌋
  let tRat : Fin (n - 1) → ℚ := fun k => (tNum k : ℚ) / (Q : ℚ)
  have ht_diff : ∀ k : Fin (n - 1), |(tRat k : ℝ) - tReal k| ≤ 1 / (Q : ℝ) := by
    intro k
    have hfl1 : (tNum k : ℝ) ≤ (Q : ℝ) * tReal k := Int.floor_le _
    have hfl2 : (Q : ℝ) * tReal k < (tNum k : ℝ) + 1 := Int.lt_floor_add_one _
    have hrat : (tRat k : ℝ) = (tNum k : ℝ) / (Q : ℝ) := by simp [tRat]
    rw [hrat, abs_le]
    constructor
    · rw [le_sub_iff_add_le, div_eq_mul_inv]
      have h1 : -1 + (Q : ℝ) * tReal k ≤ (tNum k : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hQpos))
      field_simp [ne_of_gt hQpos] at h2 ⊢
      linarith
    · have h1 : (tNum k : ℝ) - (Q : ℝ) * tReal k ≤ 0 := by linarith
      have h0 : (tNum k : ℝ) / (Q : ℝ) - tReal k ≤ 0 := by
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hQpos)
        rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hQpos), zero_div] at h2
        exact h2
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) hQpos]
  have htRat_abs_le : ∀ k : Fin (n - 1), |(tRat k : ℝ)| ≤ 1 := by
    intro k
    have hle := abs_le.mp (htReal_abs_le k)
    have hfl1 : (tNum k : ℝ) ≤ (Q : ℝ) := le_trans (Int.floor_le _) (by nlinarith)
    have hfl2 : -(Q : ℝ) ≤ (tNum k : ℝ) := by
      have h1 : ((-(Q : ℤ) : ℤ) : ℝ) ≤ (Q : ℝ) * tReal k := by push_cast; nlinarith
      have h2 : -(Q : ℤ) ≤ tNum k := Int.le_floor.mpr h1
      exact_mod_cast h2
    have hrat : (tRat k : ℝ) = (tNum k : ℝ) / (Q : ℝ) := by simp [tRat]
    rw [hrat, abs_le]
    exact ⟨(le_div_iff₀ hQpos).mpr (by linarith), (div_le_iff₀ hQpos).mpr (by linarith)⟩
  have htNum_le : ∀ k : Fin (n - 1), (tNum k).natAbs ≤ Q := by
    intro k
    have h1 := htRat_abs_le k
    have hrat : (tRat k : ℝ) = (tNum k : ℝ) / (Q : ℝ) := by simp [tRat]
    rw [hrat, abs_div, abs_of_pos hQpos, div_le_one hQpos] at h1
    have h2 : ((tNum k).natAbs : ℝ) ≤ (Q : ℝ) := by
      have hcast : ((tNum k).natAbs : ℝ) = |(tNum k : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      rw [hcast]
      exact h1
    exact_mod_cast h2
  let denRat : ℚ := (∑ k : Fin (n - 1), (tRat k) ^ 2) + 1
  let v : Fin n → ℚ := fun j =>
    if h : j.val = 0 then s * ((∑ k : Fin (n - 1), (tRat k) ^ 2) - 1) / denRat
    else 2 * tRat ⟨j.val - 1, by omega⟩ / denRat
  let D_nat : ℕ := (∑ k : Fin (n - 1), (tNum k).natAbs ^ 2) + Q ^ 2
  have hD_pos : 0 < D_nat := by positivity
  have hD_le : D_nat ≤ n * Q ^ 2 := by
    have hsum : (∑ k : Fin (n - 1), (tNum k).natAbs ^ 2) ≤ (n - 1) * Q ^ 2 := by
      calc
        ∑ k : Fin (n - 1), (tNum k).natAbs ^ 2
          ≤ ∑ _k : Fin (n - 1), Q ^ 2 :=
            Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left (htNum_le k) 2
        _ = (n - 1) * Q ^ 2 := by simp
    have hadd : (n - 1) * Q ^ 2 + Q ^ 2 = n * Q ^ 2 := by
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ m => simp [add_mul]
    omega
  let SReal : ℝ := ∑ k : Fin (n - 1), (tReal k) ^ 2
  let SRat : ℝ := ∑ k : Fin (n - 1), (tRat k : ℝ) ^ 2
  have hSReal_eq : SReal + 1 = 2 / (1 - (s : ℝ) * u j0) := by
    have htail_sq : (∑ k : Fin (n - 1), (u ⟨k.val + 1, by omega⟩) ^ 2) = 1 - (u j0) ^ 2 := by
      cases n with
      | zero => exact absurd hn (Nat.lt_irrefl 0)
      | succ m =>
        have h1 := hu_sq
        rw [Fin.sum_univ_succ] at h1
        have heq : (∑ x : Fin m, (u x.succ) ^ 2) =
            ∑ k : Fin (m + 1 - 1), (u ⟨k.val + 1, by omega⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 2
        have hj0_eq : j0 = (0 : Fin (m + 1)) := Fin.ext rfl
        rw [hj0_eq]
        linarith
    have hSReal_calc : SReal = (1 - (u j0) ^ 2) / (1 - (s : ℝ) * u j0) ^ 2 := by
      simp only [SReal, tReal, div_pow, ← Finset.sum_div, htail_sq]
    have hnum_eq : (1 - (u j0) ^ 2) + (1 - (s : ℝ) * u j0) ^ 2 = 2 * (1 - (s : ℝ) * u j0) := by
      nlinarith [hs_real_sq]
    rw [hSReal_calc]
    have hne2 : (1 - (s : ℝ) * u j0) ^ 2 ≠ 0 := pow_ne_zero 2 h1_sub_ne
    rw [div_add_one hne2, hnum_eq, sq, mul_div_mul_right _ _ h1_sub_ne]
  have hu_from_tReal : ∀ j : Fin n,
      u j = if h : j.val = 0 then (s : ℝ) * (SReal - 1) / (SReal + 1)
            else 2 * tReal ⟨j.val - 1, by omega⟩ / (SReal + 1) := by
    intro j
    by_cases hj : j.val = 0
    · have hj_eq : j = j0 := Fin.ext hj
      simp only [hj, ↓reduceDIte]
      rw [hj_eq, hSReal_eq]
      have hSReal_sub : SReal - 1 = 2 * (s : ℝ) * u j0 / (1 - (s : ℝ) * u j0) := by
        have h1 : SReal - 1 = 2 / (1 - (s : ℝ) * u j0) - 2 := by linarith
        rw [h1, div_sub' h1_sub_ne]
        ring
      rw [hSReal_sub]
      have h2ne : (2 : ℝ) / (1 - (s : ℝ) * u j0) ≠ 0 := div_ne_zero (by norm_num) h1_sub_ne
      rw [eq_div_iff h2ne]
      field_simp [h1_sub_ne]
      rw [hs_real_sq, mul_one]
    · simp only [hj, ↓reduceDIte]
      rw [hSReal_eq]
      simp only [tReal]
      have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
      rw [hidx]
      field_simp [h1_sub_ne]
  have hS_diff : |SRat - SReal| ≤ 2 * (n : ℝ) / (Q : ℝ) := by
    calc
      |SRat - SReal| = |∑ k : Fin (n - 1), ((tRat k : ℝ) ^ 2 - (tReal k) ^ 2)| := by
        simp only [SRat, SReal, Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin (n - 1), |(tRat k : ℝ) ^ 2 - (tReal k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (n - 1), 2 / (Q : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac : (tRat k : ℝ) ^ 2 - (tReal k) ^ 2 =
            ((tRat k : ℝ) - tReal k) * ((tRat k : ℝ) + tReal k) := by ring
        rw [hfac, abs_mul]
        have hsum_le : |(tRat k : ℝ) + tReal k| ≤ 2 := by
          calc
            |(tRat k : ℝ) + tReal k| ≤ |(tRat k : ℝ)| + |tReal k| := abs_add_le _ _
            _ ≤ 1 + 1 := add_le_add (htRat_abs_le k) (htReal_abs_le k)
            _ = 2 := by norm_num
        have hmul := mul_le_mul (ht_diff k) hsum_le (abs_nonneg _) (by positivity)
        have heq2 : 1 / (Q : ℝ) * 2 = 2 / (Q : ℝ) := by ring
        linarith
      _ = ((n - 1 : ℕ) : ℝ) * (2 / (Q : ℝ)) := by simp
      _ ≤ (n : ℝ) * (2 / (Q : ℝ)) := by
        gcongr; exact_mod_cast Nat.sub_le n 1
      _ = 2 * (n : ℝ) / (Q : ℝ) := by ring
  have hv_u_diff : ∀ j : Fin n, |(v j : ℝ) - u j| ≤ (2 + 4 * (n : ℝ)) / (Q : ℝ) := by
    intro j
    have hSRat_nn : 0 ≤ SRat := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSReal_nn : 0 ≤ SReal := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdenRat_real : (denRat : ℝ) = SRat + 1 := by simp [denRat, SRat]
    have hden1 : (1 : ℝ) ≤ SRat + 1 := by linarith
    have hden2 : (1 : ℝ) ≤ SReal + 1 := by linarith
    have hprod_pos : (0 : ℝ) < (SRat + 1) * (SReal + 1) := by positivity
    rw [hu_from_tReal j]
    by_cases hj : j.val = 0
    · simp only [v, hj, ↓reduceDIte]
      push_cast
      rw [hdenRat_real]
      have hid : (s : ℝ) * (SRat - 1) / (SRat + 1) - (s : ℝ) * (SReal - 1) / (SReal + 1) =
          (s : ℝ) * (2 * (SRat - SReal)) / ((SRat + 1) * (SReal + 1)) := by
        field_simp [show SRat + 1 ≠ 0 by linarith, show SReal + 1 ≠ 0 by linarith]
        ring
      rw [hid, abs_div, abs_mul, abs_mul,
        show |(s : ℝ)| = 1 by simp only [s, sInt]; split_ifs <;> norm_num,
        one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hprod_pos]
      calc
        2 * |SRat - SReal| / ((SRat + 1) * (SReal + 1))
          ≤ 2 * |SRat - SReal| / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        _ = 2 * |SRat - SReal| := div_one _
        _ ≤ 2 * (2 * (n : ℝ) / (Q : ℝ)) := by linarith [hS_diff]
        _ ≤ (2 + 4 * (n : ℝ)) / (Q : ℝ) := by
          have heq : 2 * (2 * (n : ℝ) / (Q : ℝ)) = 4 * (n : ℝ) / (Q : ℝ) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hQpos)
    · simp only [v, hj, ↓reduceDIte]
      push_cast
      rw [hdenRat_real]
      let k : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      have hid : 2 * (tRat k : ℝ) / (SRat + 1) - 2 * tReal k / (SReal + 1) =
          (2 * ((tRat k : ℝ) - tReal k) * (SReal + 1) + 2 * tReal k * (SReal - SRat)) /
            ((SRat + 1) * (SReal + 1)) := by
        field_simp [show SRat + 1 ≠ 0 by linarith, show SReal + 1 ≠ 0 by linarith]
        ring
      rw [hid, abs_div, abs_of_pos hprod_pos]
      have hnum_le : |2 * ((tRat k : ℝ) - tReal k) * (SReal + 1) + 2 * tReal k * (SReal - SRat)| ≤
          (2 / (Q : ℝ)) * (SReal + 1) + 2 * (2 * (n : ℝ) / (Q : ℝ)) := by
        calc
          |2 * ((tRat k : ℝ) - tReal k) * (SReal + 1) + 2 * tReal k * (SReal - SRat)|
            ≤ |2 * ((tRat k : ℝ) - tReal k) * (SReal + 1)| + |2 * tReal k * (SReal - SRat)| :=
              abs_add_le _ _
          _ ≤ (2 / (Q : ℝ)) * (SReal + 1) + 2 * (2 * (n : ℝ) / (Q : ℝ)) := by
            apply add_le_add
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by linarith : (0 : ℝ) < SReal + 1)]
              have h1 := mul_le_mul_of_nonneg_right (ht_diff k) (by linarith : (0 : ℝ) ≤ SReal + 1)
              have h2 : 2 * (1 / (Q : ℝ) * (SReal + 1)) = 2 / (Q : ℝ) * (SReal + 1) := by ring
              linarith
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
              have h1 : |tReal k| * |SRat - SReal| ≤ 1 * (2 * (n : ℝ) / (Q : ℝ)) :=
                mul_le_mul (htReal_abs_le k) hS_diff (abs_nonneg _) (by norm_num)
              linarith
      calc
        |2 * ((tRat k : ℝ) - tReal k) * (SReal + 1) + 2 * tReal k * (SReal - SRat)| /
            ((SRat + 1) * (SReal + 1))
          ≤ ((2 / (Q : ℝ)) * (SReal + 1) + 2 * (2 * (n : ℝ) / (Q : ℝ))) /
              ((SRat + 1) * (SReal + 1)) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hprod_pos)
        _ = (2 / (Q : ℝ)) / (SRat + 1) +
              (4 * (n : ℝ) / (Q : ℝ)) / ((SRat + 1) * (SReal + 1)) := by
            field_simp [show SRat + 1 ≠ 0 by linarith, show SReal + 1 ≠ 0 by linarith]
            ring
        _ ≤ (2 / (Q : ℝ)) / 1 + (4 * (n : ℝ) / (Q : ℝ)) / 1 := by
            apply add_le_add
            · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden1
            · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        _ = (2 + 4 * (n : ℝ)) / (Q : ℝ) := by ring
  have hden_eq : denRat = (D_nat : ℚ) / ((Q : ℚ) ^ 2) := by
    simp only [denRat, tRat, D_nat]
    simp only [div_pow, ← Finset.sum_div]
    push_cast
    have hsq : (∑ k : Fin (n - 1), ((tNum k).natAbs : ℚ) ^ 2) =
        ∑ k : Fin (n - 1), (tNum k : ℚ) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        ((tNum k).natAbs : ℚ) ^ 2 = ((((tNum k).natAbs : ℤ) ^ 2 : ℤ) : ℚ) := by simp
        _ = ((tNum k ^ 2 : ℤ) : ℚ) := by rw [Int.natAbs_sq]
        _ = (tNum k : ℚ) ^ 2 := by push_cast; rfl
    rw [hsq]
    field_simp [hQne]
  have hDne : (D_nat : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD_pos
  have hv_frac : ∀ j : Fin n,
      ∃ num : ℤ, num.natAbs ≤ 2 * D_nat ∧ v j = (num : ℚ) / (D_nat : ℚ) := by
    intro j
    by_cases hj : j.val = 0
    · refine ⟨sInt * ((∑ k : Fin (n - 1), (tNum k) ^ 2) - (Q : ℤ) ^ 2), ?_, ?_⟩
      · have htri : |((∑ k : Fin (n - 1), (tNum k) ^ 2) - (Q : ℤ) ^ 2)| ≤ (D_nat : ℤ) := by
          have hnn : (0 : ℤ) ≤ ∑ k : Fin (n - 1), (tNum k) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hDint : (D_nat : ℤ) = (∑ k : Fin (n - 1), (tNum k) ^ 2) + (Q : ℤ) ^ 2 := by
            simp only [D_nat]
            push_cast
            congr 1
            refine Finset.sum_congr rfl fun k _ => sq_abs (tNum k)
          rw [hDint, abs_le]
          constructor <;> linarith [sq_nonneg (Q : ℤ)]
        have hna : ((sInt * ((∑ k : Fin (n - 1), (tNum k) ^ 2) - (Q : ℤ) ^ 2)).natAbs : ℤ) ≤
            (D_nat : ℤ) := by
          rw [Int.natCast_natAbs, abs_mul, hs_abs, one_mul]
          exact htri
        have : (sInt * ((∑ k : Fin (n - 1), (tNum k) ^ 2) - (Q : ℤ) ^ 2)).natAbs ≤ D_nat := by
          exact_mod_cast hna
        omega
      · simp only [v, hj, ↓reduceDIte, hden_eq, tRat, s]
        simp only [div_pow, ← Finset.sum_div]
        push_cast
        field_simp [hQne, hDne]
    · let k : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      refine ⟨2 * tNum k * (Q : ℤ), ?_, ?_⟩
      · have hna : (2 * tNum k * (Q : ℤ)).natAbs ≤ 2 * Q ^ 2 := by
          have h1 : (2 * tNum k * (Q : ℤ)).natAbs = 2 * (tNum k).natAbs * Q := by
            simp [Int.natAbs_mul]
          rw [h1]
          calc
            2 * (tNum k).natAbs * Q ≤ 2 * Q * Q :=
              Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 (htNum_le k))
            _ = 2 * Q ^ 2 := by ring
        have hQ2_le : Q ^ 2 ≤ D_nat := Nat.le_add_left _ _
        omega
      · simp only [v, hj, ↓reduceDIte, hden_eq, tRat, k]
        push_cast
        field_simp [hQne, hDne]
  exact ⟨v, D_nat, hD_pos, hD_le, stereographic_sqNorm_eq_one hn s hs_sq tRat, hv_u_diff, hv_frac⟩

private lemma ratUnit_pow_bounds {n D_nat : ℕ} (hn : 0 < n)
    (hD : D_nat ≤ n * (32 * n ^ 2 * (n + 1) ^ (n + 2)) ^ 2) :
    2 * D_nat + 1 ≤ 2 ^ (6 * (n + 2) * Nat.clog 2 (n + 2) + 20) := by
  let B : ℕ := (n + 1) ^ (n + 2)
  let Q : ℕ := 32 * n ^ 2 * B
  let L : ℕ := Nat.clog 2 (n + 2)
  have hlog : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  have hn_pow : n ≤ 2 ^ L := le_trans (by omega) hlog
  have hB_pow : B ≤ 2 ^ ((n + 2) * L) := by
    calc
      B = (n + 1) ^ (n + 2) := rfl
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ L) ^ (n + 2) := Nat.pow_le_pow_left hlog _
      _ = 2 ^ ((n + 2) * L) := by rw [← pow_mul, mul_comm]
  have hQ_pos : 0 < Q := by positivity
  have hn2_pow : n ^ 2 ≤ 2 ^ (2 * L) := by
    calc
      n ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hn_pow 2
      _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
  have hQ_pow : Q ≤ 2 ^ (2 * (n + 2) * L + 5) := by
    calc
      Q = 32 * n ^ 2 * B := rfl
      _ ≤ 32 * 2 ^ (2 * L) * 2 ^ ((n + 2) * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 32 hn2_pow) hB_pow
      _ = 2 ^ (5 + 2 * L + (n + 2) * L) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (2 * (n + 2) * L + 5) := by
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
  have hQ2 : Q ^ 2 ≤ 2 ^ (4 * (n + 2) * L + 10) := by
    calc
      Q ^ 2 ≤ (2 ^ (2 * (n + 2) * L + 5)) ^ 2 := Nat.pow_le_pow_left hQ_pow 2
      _ = 2 ^ (4 * (n + 2) * L + 10) := by rw [← pow_mul]; ring_nf
  have hD' : D_nat ≤ n * Q ^ 2 := hD
  calc
    2 * D_nat + 1 ≤ 2 * (n * Q ^ 2) + 1 := by omega
    _ ≤ 4 * (n * Q ^ 2) := by
      have : 1 ≤ n * Q ^ 2 := Nat.mul_pos hn (pow_pos hQ_pos 2)
      omega
    _ ≤ 4 * (2 ^ L * 2 ^ (4 * (n + 2) * L + 10)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul hn_pow hQ2)
    _ = 2 ^ (2 + L + (4 * (n + 2) * L + 10)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      ring_nf
    _ ≤ 2 ^ (6 * (n + 2) * L + 20) := by
      apply Nat.pow_le_pow_right (by norm_num)
      nlinarith

private lemma ratUnit_beta_res_bound {n : ℕ} (hn : 0 < n) (b : ℤ) (normW : ℝ)
    (hb_le : b.natAbs ≤ (n + 1) ^ (n + 1)) (hnorm_ge : (1 : ℝ) ≤ normW) :
    let B : ℕ := (n + 1) ^ (n + 2)
    let cReal : ℝ := ((b : ℝ) - 1 / 2) / normW
    let β : ℚ := ((⌊(8 * (B : ℝ)) * cReal⌋ : ℤ) : ℚ) / (8 * (B : ℚ))
    ratResolution β ≤ 4 * (n + 2) * Nat.clog 2 (n + 2) + 12 := by
  intro B cReal β
  have hB_pos : 0 < B := pow_pos (Nat.succ_pos n) (n + 2)
  have hnorm_pos : (0 : ℝ) < normW := by linarith
  have hden_pos : 0 < 8 * B := by positivity
  let βNum : ℤ := ⌊(8 * (B : ℝ)) * cReal⌋
  have hβ_eq : β = (βNum : ℚ) / ((8 * B : ℕ) : ℚ) := by simp only [β, βNum]; push_cast; rfl
  rw [hβ_eq]
  have hcReal_le : |cReal| ≤ (B : ℝ) := by
    simp only [cReal, abs_div, abs_of_pos hnorm_pos]
    have hb_real : |(b : ℝ)| ≤ (n + 1 : ℝ) ^ (n + 1) := by
      have hcast : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
      rw [← hcast]
      exact_mod_cast hb_le
    have h1 : |(b : ℝ) - 1 / 2| ≤ (B : ℝ) := by
      have htri := abs_sub (b : ℝ) (1 / 2 : ℝ)
      have hB_exp : (n + 1 : ℝ) ^ (n + 1) + 1 / 2 ≤ (B : ℝ) := by
        have : (B : ℝ) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ (n + 1) := by
          simp only [B]; push_cast; ring
        have hn1 : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        have hp1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (n + 1) := one_le_pow₀ (by linarith)
        nlinarith
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith
    exact (div_le_iff₀ hnorm_pos).mpr (by nlinarith)
  have hβNum_le : βNum.natAbs ≤ 8 * B ^ 2 + 1 := by
    have hfl1 : (βNum : ℝ) ≤ 8 * (B : ℝ) * cReal := Int.floor_le _
    have hfl2 : 8 * (B : ℝ) * cReal - 1 < (βNum : ℝ) := by
      linarith [Int.lt_floor_add_one (8 * (B : ℝ) * cReal)]
    have hc1 : -(B : ℝ) ≤ cReal := (abs_le.mp hcReal_le).1
    have hc2 : cReal ≤ (B : ℝ) := (abs_le.mp hcReal_le).2
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have habs : |(βNum : ℝ)| ≤ 8 * (B : ℝ) ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hcast : ((βNum.natAbs : ℕ) : ℝ) ≤ ((8 * B ^ 2 + 1 : ℕ) : ℝ) := by
      have heq : ((βNum.natAbs : ℕ) : ℝ) = |(βNum : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
      rw [heq]; push_cast; exact habs
    exact_mod_cast hcast
  have hlog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  have hB_pow : B ≤ 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by
    calc
      B = (n + 1) ^ (n + 2) := rfl
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (n + 2) := Nat.pow_le_pow_left hlog _
      _ = 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]
  apply ratResolution_div_le βNum (8 * B) hden_pos
  · calc
      βNum.natAbs + 1 ≤ 8 * B ^ 2 + 2 := by omega
      _ ≤ 16 * B ^ 2 := by
        have : 1 ≤ B ^ 2 := pow_pos hB_pos 2
        omega
      _ ≤ 16 * (2 ^ ((n + 2) * Nat.clog 2 (n + 2))) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hB_pow 2)
      _ = 2 ^ (2 * (n + 2) * Nat.clog 2 (n + 2) + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]
        ring_nf
      _ ≤ 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · calc
      8 * B + 1 ≤ 16 * B := by omega
      _ ≤ 16 * 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := Nat.mul_le_mul_left 16 hB_pow
      _ = 2 ^ ((n + 2) * Nat.clog 2 (n + 2) + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        ring_nf
      _ ≤ 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Every non-constant `n`-input linear threshold function `f` can be represented by a rational
unit vector `v : Fin n → ℚ` (`∑ (v j)² = 1`) and rational threshold `β : ℚ` with uniform margin
`δ_n = 1 / (8 * (n + 1)^(n + 2))` and resolution `O(n log n)`. -/
theorem exists_ratUnit_threshold {n : ℕ} {f : BooleanFunction n}
    (hf : IsLinearThreshold f) (hnc : ∃ x y : BitString n, f x ≠ f y) :
    let B : ℕ := (n + 1) ^ (n + 2)
    let δ : ℚ := 1 / (8 * (B : ℚ))
    ∃ (v : Fin n → ℚ) (β : ℚ),
      (∑ j : Fin n, (v j) ^ 2 = 1) ∧
      (∀ x : BitString n,
        (f x = true → δ ≤ (∑ j : Fin n, v j * bitVal (x j)) - β) ∧
        (f x = false → (∑ j : Fin n, v j * bitVal (x j)) - β ≤ -δ)) ∧
      (∀ j : Fin n, ratResolution (v j) ≤ 6 * (n + 2) * Nat.clog 2 (n + 2) + 20) ∧
      ratResolution β ≤ 4 * (n + 2) * Nat.clog 2 (n + 2) + 12 := by
  intro B δ
  obtain ⟨w, b, hwf, hw_le, hb_le⟩ := exists_muroga_weights hf
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (congrArg f (funext fun i => Fin.elim0 i))
  have hw_ne : ∃ j : Fin n, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : dotBit w x = 0 := by simp [dotBit_eq, hall]
    have hy : dotBit w y = 0 := by simp [dotBit_eq, hall]
    rw [hwf x, hwf y, linearThresholdFn_eq, linearThresholdFn_eq, hx, hy] at hxy
    exact hxy rfl
  let S_int : ℤ := ∑ j : Fin n, (w j) ^ 2
  have hS_pos : 0 < S_int := by
    obtain ⟨j₀, hj₀⟩ := hw_ne
    have h1 : 0 < (w j₀) ^ 2 := sq_pos_of_ne_zero hj₀
    have h2 : (w j₀) ^ 2 ≤ S_int :=
      Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ j₀)
    linarith
  let normW : ℝ := Real.sqrt (S_int : ℝ)
  have hnorm_pos : 0 < normW := Real.sqrt_pos.mpr (by exact_mod_cast hS_pos)
  have hnorm_ge_one : (1 : ℝ) ≤ normW := by
    have : (1 : ℝ) ≤ (S_int : ℝ) := by exact_mod_cast hS_pos
    simpa [normW] using Real.sqrt_le_sqrt this
  have hB_pos : 0 < B := pow_pos (Nat.succ_pos n) (n + 2)
  have hnorm_le_B : normW ≤ (B : ℝ) := by
    have h1 : S_int ≤ (n : ℤ) * ((n + 1 : ℤ) ^ (n + 1)) ^ 2 := by
      calc
        S_int = ∑ j : Fin n, (w j) ^ 2 := rfl
        _ ≤ ∑ _j : Fin n, ((n + 1 : ℤ) ^ (n + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : |w j| ≤ (n + 1 : ℤ) ^ (n + 1) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hw_le j
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
        _ = (n : ℤ) * ((n + 1 : ℤ) ^ (n + 1)) ^ 2 := by simp
    have h2 : (n : ℤ) * ((n + 1 : ℤ) ^ (n + 1)) ^ 2 ≤ ((n + 1 : ℤ) ^ (n + 2)) ^ 2 := by
      have hpow : ((n + 1 : ℤ) ^ (n + 2)) ^ 2 = (n + 1 : ℤ) ^ 2 * ((n + 1 : ℤ) ^ (n + 1)) ^ 2 := by
        ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hS_le_B2 : (S_int : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast le_trans h1 h2
    calc
      normW = Real.sqrt (S_int : ℝ) := rfl
      _ ≤ Real.sqrt ((B : ℝ) ^ 2) := Real.sqrt_le_sqrt hS_le_B2
      _ = (B : ℝ) := Real.sqrt_sq (Nat.cast_nonneg B)
  let u : Fin n → ℝ := fun j => (w j : ℝ) / normW
  have hu_sq : ∑ j : Fin n, (u j) ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    have hnum : (∑ j : Fin n, (w j : ℝ) ^ 2) = (S_int : ℝ) := by simp [S_int]
    rw [hnum, Real.sq_sqrt (by exact_mod_cast le_of_lt hS_pos)]
    exact div_self (by exact_mod_cast ne_of_gt hS_pos)
  let Q : ℕ := 32 * n ^ 2 * B
  have hQ_pos : 0 < Q := by positivity
  obtain ⟨v, D_nat, hD_pos, hD_le, hv_unit, hv_diff0, hv_frac⟩ :=
    stereographic_approx_unit hn_pos u hu_sq Q hQ_pos
  have hv_u_diff : ∀ j : Fin n, |(v j : ℝ) - u j| ≤ 1 / (4 * (n : ℝ) * (B : ℝ)) := by
    intro j
    refine le_trans (hv_diff0 j) ?_
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hQR : (Q : ℝ) = 32 * (n : ℝ) ^ 2 * (B : ℝ) := by simp [Q]
    rw [hQR, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (show (0 : ℝ) < (n : ℝ) by linarith) (show (0 : ℝ) < (B : ℝ) by linarith)]
  let cReal : ℝ := ((b : ℝ) - 1 / 2) / normW
  let βNum : ℤ := ⌊(8 * (B : ℝ)) * cReal⌋
  let β : ℚ := (βNum : ℚ) / (8 * (B : ℚ))
  have hβ_diff : |(β : ℝ) - cReal| ≤ 1 / (8 * (B : ℝ)) := by
    have h8B_pos : (0 : ℝ) < 8 * (B : ℝ) := by positivity
    have hfl1 : (βNum : ℝ) ≤ 8 * (B : ℝ) * cReal := Int.floor_le _
    have hfl2 : 8 * (B : ℝ) * cReal < (βNum : ℝ) + 1 := Int.lt_floor_add_one _
    have hrat : (β : ℝ) = (βNum : ℝ) / (8 * (B : ℝ)) := by simp [β]
    rw [hrat, abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      have h1 : -1 + 8 * (B : ℝ) * cReal ≤ (βNum : ℝ) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h8B_pos)
      field_simp [ne_of_gt h8B_pos] at h2 ⊢
      linarith
    · have h1 : (βNum : ℝ) - 8 * (B : ℝ) * cReal ≤ 0 := by linarith
      have h0 : (βNum : ℝ) / (8 * (B : ℝ)) - cReal ≤ 0 := by
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h8B_pos)
        rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt h8B_pos), zero_div] at h2
        exact h2
      linarith [div_pos (by norm_num : (0 : ℝ) < 1) h8B_pos]
  have hmargin : ∀ x : BitString n,
      (f x = true → δ ≤ (∑ j : Fin n, v j * bitVal (x j)) - β) ∧
      (f x = false → (∑ j : Fin n, v j * bitVal (x j)) - β ≤ -δ) := by
    intro x
    have happrox : |(((∑ j : Fin n, v j * bitVal (x j)) - β : ℚ) : ℝ) -
        ((dotBit w x : ℝ) - ((b : ℝ) - 1 / 2)) / normW| ≤ 3 / (8 * (B : ℝ)) := by
      have hsplit : (((∑ j : Fin n, v j * bitVal (x j)) - β : ℚ) : ℝ) -
          ((dotBit w x : ℝ) - ((b : ℝ) - 1 / 2)) / normW =
          (∑ j : Fin n, ((v j : ℝ) - u j) * bitVal (x j)) - ((β : ℝ) - cReal) := by
        have hdot_u : (∑ j : Fin n, u j * bitVal (x j)) = (dotBit w x : ℝ) / normW := by
          simp only [u, dotBit_eq]
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp [bitVal_eq]
        have hdot_v : ((∑ j : Fin n, v j * bitVal (x j) : ℚ) : ℝ) =
            ∑ j : Fin n, (v j : ℝ) * bitVal (x j) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => by cases x j <;> simp [bitVal_eq]
        rw [Rat.cast_sub, hdot_v, sub_div, ← hdot_u]
        simp only [cReal, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hsplit]
      have h1 : |∑ j : Fin n, ((v j : ℝ) - u j) * bitVal (x j)| ≤ 1 / (4 * (B : ℝ)) := by
        calc
          |∑ j : Fin n, ((v j : ℝ) - u j) * bitVal (x j)|
            ≤ ∑ j : Fin n, |((v j : ℝ) - u j) * bitVal (x j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, 1 / (4 * (n : ℝ) * (B : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            cases x j with
            | false =>
              simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero]
              positivity
            | true =>
              simp only [bitVal_eq, ↓reduceIte, mul_one]
              exact hv_u_diff j
          _ = (n : ℝ) * (1 / (4 * (n : ℝ) * (B : ℝ))) := by simp
          _ = 1 / (4 * (B : ℝ)) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn_pos
            field_simp [hn_ne]
      have htri := abs_sub (∑ j : Fin n, ((v j : ℝ) - u j) * bitVal (x j)) ((β : ℝ) - cReal)
      have hsum_eq : 1 / (4 * (B : ℝ)) + 1 / (8 * (B : ℝ)) = 3 / (8 * (B : ℝ)) := by ring
      linarith [h1, hβ_diff]
    have hhalf_ge : 1 / (2 * (B : ℝ)) ≤ (1 / 2 : ℝ) / normW := by
      have : 1 / (2 * (B : ℝ)) = (1 / 2 : ℝ) / (B : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by norm_num) hnorm_pos hnorm_le_B
    have hδ_real : (δ : ℝ) = 1 / (8 * (B : ℝ)) := by simp [δ]
    have hsub_eq : 1 / (2 * (B : ℝ)) - 3 / (8 * (B : ℝ)) = 1 / (8 * (B : ℝ)) := by ring
    constructor
    · intro hfx
      have hle : b ≤ dotBit w x := by
        have := hwf x; rw [hfx] at this; simpa [linearThresholdFn_eq] using this.symm
      have hpos : (1 / 2 : ℝ) / normW ≤ ((dotBit w x : ℝ) - ((b : ℝ) - 1 / 2)) / normW := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hnorm_pos)
        have : (b : ℝ) ≤ (dotBit w x : ℝ) := by exact_mod_cast hle
        linarith
      have hreal : (δ : ℝ) ≤ (((∑ j : Fin n, v j * bitVal (x j)) - β : ℚ) : ℝ) := by
        rw [hδ_real]
        have := (abs_le.mp happrox).1
        linarith
      exact_mod_cast hreal
    · intro hfx
      have hlt : dotBit w x ≤ b - 1 := by
        have := hwf x; rw [hfx] at this
        have : ¬ (b ≤ dotBit w x) := by simpa [linearThresholdFn_eq] using this.symm
        omega
      have hneg : ((dotBit w x : ℝ) - ((b : ℝ) - 1 / 2)) / normW ≤ -((1 / 2 : ℝ) / normW) := by
        rw [← neg_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hnorm_pos)
        have : (dotBit w x : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast hlt
        linarith
      have hreal : (((∑ j : Fin n, v j * bitVal (x j)) - β : ℚ) : ℝ) ≤ -(δ : ℝ) := by
        rw [hδ_real]
        have := (abs_le.mp happrox).2
        linarith
      exact_mod_cast hreal
  have hD_pow := ratUnit_pow_bounds hn_pos hD_le
  have hv_res : ∀ j : Fin n, ratResolution (v j) ≤ 6 * (n + 2) * Nat.clog 2 (n + 2) + 20 := by
    intro j
    obtain ⟨num, hnum_le, hvj⟩ := hv_frac j
    rw [hvj]
    exact ratResolution_div_le num D_nat hD_pos _ (by omega) (by omega)
  have hβ_res : ratResolution β ≤ 4 * (n + 2) * Nat.clog 2 (n + 2) + 12 :=
    ratUnit_beta_res_bound hn_pos b normW hb_le hnorm_ge_one
  exact ⟨v, β, hv_unit, hmargin, hv_res, hβ_res⟩

end Papers.arxiv_2402_08751
