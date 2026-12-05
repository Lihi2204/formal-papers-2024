module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Robertson, "A Multidimensional Rado
   Theorem", arXiv:2406.17657, https://arxiv.org/abs/2406.17657v1, DOI:
   https://doi.org/10.1016/j.aam.2026.103050. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17657.OffDiagRado

import PaperLib.Combinatorics.HypergraphRegularity.RadoColumns
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Multidimensional Rado Theorem, Degenerate Bounds, and Sharpness

This module formalizes Remark `LastRem`, the repaired Multidimensional Rado Theorem (`MRado`),
compiled-source discrepancy counterexamples, and the `k - ℓ = 1` sharpness witness from Aaron
Robertson's
*A Multidimensional Rado Theorem* (`arXiv:2406.17657`) inside `namespace Papers.arxiv_2406_17657`:

1. **Degenerate solution counting bounds (`monoDegenerateVectorSols`, `num_oneDim_sols_lower_bound`,
   `card_oneDim_sols_le`, `card_monoDegenerateVectorSols_le`)**: quantitative `Ω(N ^ (k - ℓ))`
   lower bounds and `N ^ (k - ℓ)` upper bounds on 1-dimensional solutions, the general
   `N ^ (k - ℓ + d)` upper bound on degenerate monochromatic solutions, and the
   sharpened `2 * N ^ 3` upper bound for `d = 2` and `k - ℓ = 2` via a 2-column basis complement
   and telescoping sum.
2. **Main theorem, non-vacuity, errata witnesses, and sharpness (`multidim_rado_theorem`,
   `multidim_rado_schur3_nonvacuous`, `multidim_rado_dim_one_counterexample`,
   `rado_theorem_fixed_r_counterexample`, `multidim_rado_sharp_rank_diff_one`)**: the repaired
   Multidimensional Rado Theorem for `2 ≤ d`, `1 ≤ r`, `ℓ + 2 ≤ k`, concrete
   intended-domain instantiation on the `1 × 3` Schur matrix, and compiling counterexamples for the
   unrepaired `d = 1` case of `\label{MRado}`, the fixed-`r` literal form of `\label{RadoFullThm}`,
   and the sharp rank-nullity boundary `k - ℓ = 1`.

## Main declarations

- `monoDegenerateVectorSols`, `num_oneDim_sols_lower_bound`, `card_oneDim_sols_le`,
  `card_monoDegenerateVectorSols_le`: degenerate solution counting bounds.
- `multidim_rado_theorem`, `multidim_rado_schur3_nonvacuous`: repaired Multidimensional Rado
  Theorem (`\label{MRado}`, requiring `2 ≤ d`) and intended-domain Schur instantiation.
- `multidim_rado_dim_one_counterexample`, `rado_theorem_fixed_r_counterexample`,
  `multidim_rado_sharp_rank_diff_one`: compiled-source discrepancy counterexamples and `k - ℓ = 1`
  sharpness witness.

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- `\label{LastRem}`: `num_oneDim_sols_lower_bound`, `card_monoDegenerateVectorSols_le`.
- `\label{MRado}`: `multidim_rado_theorem` (repaired with `2 ≤ d`),
  `multidim_rado_dim_one_counterexample` (`d = 1` counterexample).
- `\label{RadoFullThm}` (quantifier-scope note): `rado_theorem_fixed_r_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in `\label{RadoFullThm}`
(quantifier scope of `r ∈ ℤ⁺`) and `\label{MRado}` (omission of `d ≥ 2`).
-/

public section

namespace Papers.arxiv_2406_17657

open Finset Matrix Combinatorics
open scoped BigOperators

/-! ### 1. Degenerate Solution Counting Bounds -/

section DegenerateCounting

/-- The finset of monochromatic ordered `k`-tuple solutions `p` in `{1, ..., N}^d` to the
diagonal system `A` whose underlying point set `{p 0, ..., p (k - 1)}` is degenerate. -/
noncomputable def monoDegenerateVectorSols {d ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) : Finset (Fin k → Fin d → ↥(Icc 1 N)) := by
  classical
  exact (monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N χ).filter fun p ↦
    IsDegeneratePointSet (Set.range fun i j ↦ ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩)

/-- Definitional equality for `monoDegenerateVectorSols`. -/
theorem monoDegenerateVectorSols_def {d ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) :
    monoDegenerateVectorSols A N χ = (by
      classical
      exact (monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N χ).filter fun p ↦
        IsDegeneratePointSet (Set.range fun i j ↦ ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩)) := by rfl

/-- Membership characterization for `monoDegenerateVectorSols`. -/
@[simp, grind =] theorem mem_monoDegenerateVectorSols_iff {d ℓ k r : ℕ}
    {A : Matrix (Fin ℓ) (Fin k) ℤ} {N : ℕ} {χ : (Fin d → ↥(Icc 1 N)) → Fin r}
    {p : Fin k → Fin d → ↥(Icc 1 N)} :
    p ∈ monoDegenerateVectorSols A N χ ↔
      p ∈ monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N χ ∧
        IsDegeneratePointSet (Set.range fun i j ↦ ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩) := by
  classical
  simp [monoDegenerateVectorSols]

/-- Every degenerate monochromatic solution belongs to `monoVectorSols`. -/
theorem monoDegenerateVectorSols_subset {d ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) :
    monoDegenerateVectorSols A N χ ⊆ monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N χ := by
  classical
  exact filter_subset _ _

/-- Lower bound `Ω(N ^ (k - ℓ))` on `1`-dimensional solutions in `{1, ..., N}^k` (`LastRem(1)`). -/
theorem num_oneDim_sols_lower_bound {ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ) (hcc : ColumnsCondRenumbered A) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        c * (N : ℝ) ^ (k - ℓ) ≤
          #((univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
            A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0) := by
  obtain ⟨c, N₀, hc, hN₀, hbound⟩ := exists_mono_sol_card_lower_bound (r := 1) le_rfl A hrank
    ((columnsCondRenumbered_iff_satisfiesColumnsCondition A).mp hcc)
  refine ⟨c, N₀, hc, hN₀, fun N hN ↦ ?_⟩
  have h1 := hbound N hN (fun _ ↦ (0 : Fin 1))
  rw [monoSols_def] at h1
  have hcard : #((univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
      (∃ γ : Fin 1, ∀ i : Fin k, (0 : Fin 1) = γ) ∧
      A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0) =
      #((univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
        A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0) := by
    congr 1; ext x; simp
  exact hcard ▸ h1

/-- Upper bound `#Sols ≤ N ^ (k - ℓ)` on `1`-dimensional solutions in `{1, ..., N}^k` for any
full-row-rank integer matrix `A : Matrix (Fin ℓ) (Fin k) ℤ`. -/
theorem card_oneDim_sols_le {ℓ k : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ) (N : ℕ) :
    #((univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
      A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0) ≤ N ^ (k - ℓ) := by
  classical
  have hfib := coord_fiber_card_le A hrank ∅ N fun j ↦ (notMem_empty _ j.2).elim
  have hr : ((A.map (Int.cast : ℤ → ℚ)).submatrix id
      fun j : {j : Fin k // j ∉ (∅ : Finset (Fin k))} ↦ j.1).rank = ℓ :=
    (rank_submatrix (A.map (Int.cast : ℤ → ℚ)) (Equiv.refl _)
      ⟨Subtype.val, fun j ↦ ⟨j, notMem_empty j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans hrank
  dsimp only at hfib
  rw [card_empty, hr, zero_add, Nat.sub_self, Nat.sub_zero] at hfib
  refine le_trans (Finset.card_le_card_of_injOn (fun x i ↦ (x i).1)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))) hfib
  rw [mem_coe, mem_filter] at hx
  rw [mem_coe, mem_filter, Fintype.mem_piFinset]
  exact ⟨fun i ↦ (x i).2, hx.2, fun j ↦ (notMem_empty _ j.2).elim⟩

/-- Upper bound `N ^ (k - ℓ + d)` on degenerate monochromatic solutions in `{1, ..., N}^d`
(`LastRem(2)`). -/
theorem card_monoDegenerateVectorSols_le {d ℓ k r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ)
    (N : ℕ) (χ : (Fin d → ↥(Icc 1 N)) → Fin r) :
    #(monoDegenerateVectorSols A N χ) ≤ N ^ (k - ℓ + d) := by
  classical
  by_cases hN : N = 0
  · subst hN
    have hempty : monoDegenerateVectorSols A 0 χ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p _
      have hmem := (p ⟨0, hk⟩ ⟨0, hd⟩).2
      simp at hmem
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  let OneSols : Finset (Fin k → ↥(Icc 1 N)) :=
    (univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
      A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0
  let BoxD : Finset (Fin d → ↥(Icc 1 N)) := univ
  have hmap : ∀ p : ↥(monoDegenerateVectorSols A N χ),
      ∃ (v : Fin d → ↥(Icc 1 N)) (t : Fin k → ↥(Icc 1 N)),
        t ∈ OneSols ∧
        ∀ i j, (p.1 i j).1 = (v j).1 * (t i).1 := by
    intro ⟨p, hp⟩
    obtain ⟨hp_sol, hdeg⟩ := mem_monoDegenerateVectorSols_iff.mp hp
    obtain ⟨v, hv⟩ :=
      (isDegeneratePointSet_iff_scalar_ray (Set.finite_range _)).mp hdeg
    rcases (mem_monoVectorSols_iff.mp hp_sol) with ⟨-, hA⟩
    have ht_ex : ∀ i : Fin k, ∃ ti : ℕ+,
        (fun j : Fin d ↦ (⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩ : ℕ+)) =
          hadamardProd v (fun _ ↦ ti) := fun i ↦
      hv _ (Set.mem_range_self i)
    choose t ht using ht_ex
    have hp_eq : ∀ i j, (p i j).1 = (v j : ℕ) * (t i : ℕ) := fun i j ↦ by
      have h1 := congrFun (ht i) j
      simpa only [hadamardProd_apply, PNat.mul_coe, PNat.mk_coe] using
        congrArg PNat.val h1
    have hv_mem : ∀ j : Fin d, (v j : ℕ) ∈ Icc 1 N := fun j ↦ by
      have hp0 := mem_Icc.mp (p ⟨0, hk⟩ j).2
      have hmul : (v j : ℕ) ≤ (p ⟨0, hk⟩ j).1 := by
        rw [hp_eq ⟨0, hk⟩ j]
        exact Nat.le_mul_of_pos_right _ (t ⟨0, hk⟩).pos
      exact mem_Icc.mpr ⟨(v j).pos, hmul.trans hp0.2⟩
    have ht_mem : ∀ i : Fin k, (t i : ℕ) ∈ Icc 1 N := fun i ↦ by
      have hpi := mem_Icc.mp (p i ⟨0, hd⟩).2
      have hmul : (t i : ℕ) ≤ (p i ⟨0, hd⟩).1 := by
        rw [hp_eq i ⟨0, hd⟩]
        exact Nat.le_mul_of_pos_left _ (v ⟨0, hd⟩).pos
      exact mem_Icc.mpr ⟨(t i).pos, hmul.trans hpi.2⟩
    have hAt : A.mulVec (fun i : Fin k ↦ ((t i : ℕ) : ℤ)) = 0 := by
      ext row
      have hrow := congrFun (hA ⟨0, hd⟩) row
      simp only [mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
      have hmul_eq : ∑ i : Fin k, A row i * ((p i ⟨0, hd⟩).1 : ℤ) =
          ((v ⟨0, hd⟩ : ℕ) : ℤ) * ∑ i : Fin k, A row i * ((t i : ℕ) : ℤ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hcast : ((p i ⟨0, hd⟩).1 : ℤ) = ((v ⟨0, hd⟩ : ℕ) : ℤ) * ((t i : ℕ) : ℤ) := by
          exact_mod_cast hp_eq i ⟨0, hd⟩
        rw [hcast]; ring
      rw [hmul_eq] at hrow
      have hv0 : ((v ⟨0, hd⟩ : ℕ) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (v ⟨0, hd⟩).ne_zero
      exact (mul_eq_zero.mp hrow).resolve_left hv0
    refine ⟨fun j ↦ ⟨(v j : ℕ), hv_mem j⟩, fun i ↦ ⟨(t i : ℕ), ht_mem i⟩,
      mem_filter.mpr ⟨mem_univ _, hAt⟩, fun i j ↦ hp_eq i j⟩
  choose v_w t_w ht_mem hvt_eq using hmap
  let S := (monoDegenerateVectorSols A N χ).attach
  let toPair (p : ↥(monoDegenerateVectorSols A N χ)) :
      (Fin d → ↥(Icc 1 N)) × (Fin k → ↥(Icc 1 N)) := (v_w p, t_w p)
  have hinj : Set.InjOn toPair (S : Set _) := by
    intro p₁ _ p₂ _ heq
    have hv_eq : v_w p₁ = v_w p₂ := congrArg Prod.fst heq
    have ht_eq : t_w p₁ = t_w p₂ := congrArg Prod.snd heq
    apply Subtype.ext; ext i j
    rw [hvt_eq p₁ i j, hvt_eq p₂ i j, hv_eq, ht_eq]
  have hsub : S.image toPair ⊆ BoxD ×ˢ OneSols := by
    intro y hy
    rcases mem_image.mp hy with ⟨p, _, rfl⟩
    exact mem_product.mpr ⟨mem_univ _, ht_mem p⟩
  calc #(monoDegenerateVectorSols A N χ)
      = #S := card_attach.symm
    _ = #(S.image toPair) := (card_image_of_injOn hinj).symm
    _ ≤ #(BoxD ×ˢ OneSols) := card_le_card hsub
    _ = #BoxD * #OneSols := card_product _ _
    _ ≤ N ^ d * N ^ (k - ℓ) := Nat.mul_le_mul (by
        simp [BoxD, Fintype.card_pi, Fintype.card_fin, Nat.card_Icc])
        (card_oneDim_sols_le A hrank N)
    _ = N ^ (k - ℓ + d) := by rw [← pow_add, Nat.add_comm]

private lemma inv_sub_succ_telescope (N : ℕ) (hN : 1 ≤ N) :
    ∑ w ∈ Icc 2 N, (1 / ((w : ℝ) - 1) - 1 / (w : ℝ)) = 1 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hIcc : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
        ext w; simp only [mem_Icc, mem_insert]; omega
      have hnot : n + 1 ∉ Icc 2 n := by simp
      rw [hIcc, sum_insert hnot, ih hn]
      push_cast
      ring

private lemma card_monoDegenerateVectorSols_dim_two_rank_sub_two_le
    {ℓ k r : ℕ} (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ) (hkℓ : k - ℓ = 2)
    (N : ℕ) (hN : 1 ≤ N) (χ : (Fin 2 → ↥(Icc 1 N)) → Fin r) :
    (#(monoDegenerateVectorSols A N χ) : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
  classical
  let AQ := A.map (Int.cast : ℤ → ℚ)
  obtain ⟨b, hbv, hbsp, hbli⟩ := exists_linearIndependent ℚ (Set.range AQ.col)
  have hb_fin : Finite b := ((Set.finite_range _).subset hbv).to_subtype
  cases nonempty_fintype b
  let g (y : b) : Fin k := (hbv y.2).choose
  have hg (y : b) : AQ.col (g y) = y.1 := (hbv y.2).choose_spec
  have hginj : Function.Injective g := fun _ _ h ↦ Subtype.ext (by rw [← hg, ← hg, h])
  let B : Finset (Fin k) := univ.image g
  have hBcard : #B = ℓ := by
    rw [card_image_of_injective _ hginj, card_univ, ← finrank_span_eq_card hbli,
      Subtype.range_coe, hbsp, ← Matrix.rank_eq_finrank_span_cols]
    exact hrank
  have hcomp_card : #(univ \ B) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard, hkℓ]
  obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Finset.card_eq_two.mp hcomp_card
  let W : Finset (Fin k) := {j₁, j₂}
  have hWcard : #W = 2 := card_pair hj_ne
  have hW_eq : W = univ \ B := hj_eq.symm
  have hB_not_mem : ∀ y : b, g y ∉ W := fun y hmem ↦ by
    rw [hW_eq, mem_sdiff] at hmem
    exact hmem.2 (mem_image_of_mem _ (mem_univ y))
  let Wc := {j : Fin k // j ∉ W}
  let A_Wc : Matrix (Fin ℓ) Wc ℚ := AQ.submatrix id fun j : Wc ↦ j.1
  have hrWc : A_Wc.rank = ℓ := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_height A_Wc) ?_
    have hsub : b ⊆ Set.range A_Wc.col := by
      rintro v hv
      refine ⟨⟨g ⟨v, hv⟩, hB_not_mem ⟨v, hv⟩⟩, ?_⟩
      ext r₀
      exact congrFun (hg ⟨v, hv⟩) r₀
    calc ℓ = AQ.rank := hrank.symm
      _ = Module.finrank ℚ (Submodule.span ℚ b) := by
          rw [Matrix.rank_eq_finrank_span_cols, hbsp]
      _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A_Wc.col)) :=
          Submodule.finrank_mono (Submodule.span_mono hsub)
      _ = A_Wc.rank := (Matrix.rank_eq_finrank_span_cols A_Wc).symm
  have huniq : ∀ (x₁ x₂ : Fin k → ↥(Icc 1 N)),
      A.mulVec (fun i ↦ ((x₁ i).1 : ℤ)) = 0 →
      A.mulVec (fun i ↦ ((x₂ i).1 : ℤ)) = 0 →
      (x₁ j₁).1 = (x₂ j₁).1 → (x₁ j₂).1 = (x₂ j₂).1 → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ heq₁ heq₂
    let val : W → ℕ := fun j ↦ (x₁ j.1).1
    have hfib := coord_fiber_card_le A hrank W N val
    have hr_sub : (AQ.submatrix id fun j : {j : Fin k // j ∉ W} ↦ j.1).rank = ℓ := hrWc
    dsimp only at hfib
    rw [hWcard, hr_sub, hkℓ, add_comm 2 ℓ, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero] at hfib
    have hx₁_mem : (fun i ↦ (x₁ i).1) ∈
        (Fintype.piFinset fun _ : Fin k ↦ Icc 1 N).filter fun x ↦
          A.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ ∀ j : W, x j.1 = val j :=
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (x₁ i).2, hx₁, fun _ ↦ rfl⟩
    have hx₂_mem : (fun i ↦ (x₂ i).1) ∈
        (Fintype.piFinset fun _ : Fin k ↦ Icc 1 N).filter fun x ↦
          A.mulVec (fun j ↦ (x j : ℤ)) = 0 ∧ ∀ j : W, x j.1 = val j := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (x₂ i).2, hx₂, fun ⟨j, hj⟩ ↦ ?_⟩
      simp only [W, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact heq₁.symm
      · exact heq₂.symm
    have heq_fun := Finset.card_le_one.mp hfib _ hx₁_mem _ hx₂_mem
    exact funext fun i ↦ Subtype.ext (congrFun heq_fun i)
  let phi (p : Fin k → Fin 2 → ↥(Icc 1 N)) : ℕ × ℕ × ℕ × ℕ :=
    ((p j₁ 0).1, (p j₂ 0).1, (p j₁ 1).1, (p j₂ 1).1)
  have hphi_inj : Set.InjOn phi (monoDegenerateVectorSols A N χ : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe] at hp₁ hp₂
    have hp₁_sol := (mem_monoVectorSols_iff.mp (mem_monoDegenerateVectorSols_iff.mp hp₁).1).2
    have hp₂_sol := (mem_monoVectorSols_iff.mp (mem_monoDegenerateVectorSols_iff.mp hp₂).1).2
    have h0 : (fun i ↦ p₁ i 0) = (fun i ↦ p₂ i 0) :=
      huniq _ _ (hp₁_sol 0) (hp₂_sol 0) (congrArg Prod.fst heq)
        (congrArg (fun z ↦ z.2.1) heq)
    have h1 : (fun i ↦ p₁ i 1) = (fun i ↦ p₂ i 1) :=
      huniq _ _ (hp₁_sol 1) (hp₂_sol 1) (congrArg (fun z ↦ z.2.2.1) heq)
        (congrArg (fun z ↦ z.2.2.2) heq)
    ext i j
    fin_cases j
    · exact congrArg Subtype.val (congrFun h0 i)
    · exact congrArg Subtype.val (congrFun h1 i)
  let Ω : Finset (Σ w : ↥(Icc 1 N), ↥(Icc 1 (N / w.1)) × ↥(Icc 1 (N / w.1)) × ↥(Icc 1 N)) :=
    univ
  let psi (z : Σ w : ↥(Icc 1 N), ↥(Icc 1 (N / w.1)) × ↥(Icc 1 (N / w.1)) × ↥(Icc 1 N)) :
      ℕ × ℕ × ℕ × ℕ :=
    (z.2.1.1 * z.2.2.2.1, z.2.1.1 * z.1.1, z.2.2.1.1 * z.2.2.2.1, z.2.2.1.1 * z.1.1)
  have hphi_sub : (monoDegenerateVectorSols A N χ).image phi ⊆ Ω.image psi := by
    intro y hy
    rcases mem_image.mp hy with ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ :=
      (isDegeneratePointSet_iff_scalar_ray (Set.finite_range _)).mp
        (mem_monoDegenerateVectorSols_iff.mp hp).2
    obtain ⟨t₁, ht₁⟩ := hv _ (Set.mem_range_self j₁)
    obtain ⟨t₂, ht₂⟩ := hv _ (Set.mem_range_self j₂)
    have hx1 : (p j₁ 0).1 = (v 0 : ℕ) * (t₁ : ℕ) := by
      simpa only [hadamardProd_apply, PNat.mul_coe, PNat.mk_coe] using
        congrArg PNat.val (congrFun ht₁ 0)
    have hx2 : (p j₁ 1).1 = (v 1 : ℕ) * (t₁ : ℕ) := by
      simpa only [hadamardProd_apply, PNat.mul_coe, PNat.mk_coe] using
        congrArg PNat.val (congrFun ht₁ 1)
    have hy1 : (p j₂ 0).1 = (v 0 : ℕ) * (t₂ : ℕ) := by
      simpa only [hadamardProd_apply, PNat.mul_coe, PNat.mk_coe] using
        congrArg PNat.val (congrFun ht₂ 0)
    have hy2 : (p j₂ 1).1 = (v 1 : ℕ) * (t₂ : ℕ) := by
      simpa only [hadamardProd_apply, PNat.mul_coe, PNat.mk_coe] using
        congrArg PNat.val (congrFun ht₂ 1)
    have hw_le : (t₂ : ℕ) ≤ N := by
      have hpj₂ := (mem_Icc.mp (p j₂ 0).2).2
      have hmul : (t₂ : ℕ) ≤ (v 0 : ℕ) * (t₂ : ℕ) := Nat.le_mul_of_pos_left _ (v 0).pos
      omega
    have hu_le : (t₁ : ℕ) ≤ N := by
      have hpj₁ := (mem_Icc.mp (p j₁ 0).2).2
      have hmul : (t₁ : ℕ) ≤ (v 0 : ℕ) * (t₁ : ℕ) := Nat.le_mul_of_pos_left _ (v 0).pos
      omega
    have ha_le : (v 0 : ℕ) ≤ N / (t₂ : ℕ) :=
      (Nat.le_div_iff_mul_le (t₂).pos).mpr (hy1 ▸ (mem_Icc.mp (p j₂ 0).2).2)
    have hb_le : (v 1 : ℕ) ≤ N / (t₂ : ℕ) :=
      (Nat.le_div_iff_mul_le (t₂).pos).mpr (hy2 ▸ (mem_Icc.mp (p j₂ 1).2).2)
    refine mem_image.mpr ⟨⟨⟨t₂, mem_Icc.mpr ⟨t₂.pos, hw_le⟩⟩,
        ⟨v 0, mem_Icc.mpr ⟨(v 0).pos, ha_le⟩⟩,
        ⟨v 1, mem_Icc.mpr ⟨(v 1).pos, hb_le⟩⟩,
        ⟨t₁, mem_Icc.mpr ⟨t₁.pos, hu_le⟩⟩⟩, mem_univ _, ?_⟩
    simp only [psi, phi, hx1, hy1, hx2, hy2]
  have hcard_le : #(monoDegenerateVectorSols A N χ) ≤
      ∑ w ∈ Icc 1 N, (N / w) * (N / w) * N := by
    calc #(monoDegenerateVectorSols A N χ)
        = #((monoDegenerateVectorSols A N χ).image phi) := (card_image_of_injOn hphi_inj).symm
      _ ≤ #(Ω.image psi) := card_le_card hphi_sub
      _ ≤ #Ω := card_image_le
      _ = ∑ w : ↥(Icc 1 N), (N / w.1) * (N / w.1) * N := by
          simp [Ω, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc, mul_assoc]
      _ = ∑ w ∈ Icc 1 N, (N / w) * (N / w) * N :=
          Finset.sum_coe_sort (Icc 1 N) (fun w ↦ (N / w) * (N / w) * N)
  have hsum_real : ((∑ w ∈ Icc 1 N, (N / w) * (N / w) * N : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
    have hle_div : ∀ w ∈ Icc 1 N, ((N / w : ℕ) : ℝ) ≤ (N : ℝ) / (w : ℝ) := fun w hw ↦ by
      have hw0 : (0 : ℝ) < w := Nat.cast_pos.mpr (mem_Icc.mp hw).1
      rw [le_div_iff₀ hw0]
      exact_mod_cast Nat.div_mul_le_self N w
    have hsplit : ∑ w ∈ Icc 1 N, ((N / w : ℕ) : ℝ) ^ 2 =
        (N : ℝ) ^ 2 + ∑ w ∈ Icc 2 N, ((N / w : ℕ) : ℝ) ^ 2 := by
      have hIcc : Icc 1 N = insert 1 (Icc 2 N) := by
        ext w; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), Nat.div_one, sq]
    have htail : ∑ w ∈ Icc 2 N, ((N / w : ℕ) : ℝ) ^ 2 ≤
        (N : ℝ) ^ 2 * ∑ w ∈ Icc 2 N, (1 / ((w : ℝ) - 1) - 1 / (w : ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun w hw ↦ ?_
      have hw2 : 2 ≤ w := (mem_Icc.mp hw).1
      have hwN : w ≤ N := (mem_Icc.mp hw).2
      have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
        have : (2 : ℝ) ≤ w := by exact_mod_cast hw2
        linarith
      have hw0 : (0 : ℝ) < w := by
        have : (2 : ℝ) ≤ w := by exact_mod_cast hw2
        linarith
      have h1 : ((N / w : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (w : ℝ)) ^ 2 := by
        have hpos : 0 ≤ ((N / w : ℕ) : ℝ) := by positivity
        have hle := hle_div w (mem_Icc.mpr ⟨by omega, hwN⟩)
        nlinarith
      have h2 : ((N : ℝ) / (w : ℝ)) ^ 2 ≤
          (N : ℝ) ^ 2 * (1 / ((w : ℝ) - 1) - 1 / (w : ℝ)) := by
        have hsub : 1 / ((w : ℝ) - 1) - 1 / (w : ℝ) = 1 / (((w : ℝ) - 1) * (w : ℝ)) := by
          field_simp [hw1.ne', hw0.ne']
          ring
        rw [div_pow, hsub, mul_one_div]
        refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hw1 hw0) ?_
        nlinarith
      exact h1.trans h2
    have hsq_sum : ∑ w ∈ Icc 1 N, ((N / w : ℕ) : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
      rw [hsplit]
      have htel := inv_sub_succ_telescope N hN
      have hle1 : 1 - 1 / (N : ℝ) ≤ 1 := sub_le_self _ (by positivity)
      nlinarith [htail, htel, hle1, sq_nonneg (N : ℝ)]
    calc ((∑ w ∈ Icc 1 N, (N / w) * (N / w) * N : ℕ) : ℝ)
        = (∑ w ∈ Icc 1 N, ((N / w : ℕ) : ℝ) ^ 2) * (N : ℝ) := by
          push_cast; rw [sum_mul]; exact sum_congr rfl fun w _ ↦ by ring
      _ ≤ (2 * (N : ℝ) ^ 2) * (N : ℝ) := mul_le_mul_of_nonneg_right hsq_sum (by positivity)
      _ = 2 * (N : ℝ) ^ 3 := by ring
  exact (Nat.cast_le.mpr hcard_le).trans hsum_real

end DegenerateCounting

/-! ### 2. Main Theorem, Errata Witnesses, and Sharpness -/

section MultidimensionalRado

/-- **Multidimensional Rado Theorem** (`MRado`, repaired with `2 ≤ d`): for `2 ≤ d`, `1 ≤ r`,
`ℓ + 2 ≤ k`, and any `ℓ × k` integer matrix `A` of `ℚ`-rank `ℓ` satisfying Rado's columns condition,
every `r`-coloring of `(ℕ+)^d` admits a monochromatic non-degenerate solution to `A X^T = 0`. -/
theorem multidim_rado_theorem {d ℓ k r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hℓk : ℓ + 2 ≤ k)
    (A : Matrix (Fin ℓ) (Fin k) ℤ) (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ)
    (hcc : ColumnsCondRenumbered A) (χ : (Fin d → ℕ+) → Fin r) :
    ∃ (c : Fin r) (X : Fin k → Fin d → ℕ+),
      (∀ i, χ (X i) = c) ∧
      IsDiagLinearVectorSol A X ∧
      ¬ IsDegeneratePointSet (Set.range X) := by
  classical
  obtain ⟨c, f, hc, hf, hbound⟩ := num_mono_vector_sols_lower_bound (d := d) hr A hrank hcc
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N₁, hN₁⟩ := hf (1 / 2) (by norm_num)
  have hf_ge : ∀ N, N₁ ≤ N → (1 / 2 : ℝ) ≤ 1 + f N := fun N hN ↦ by
    have hdist := hN₁ N hN
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  let restrictCol (N : ℕ) : (Fin d → ↥(Icc 1 N)) → Fin r :=
    fun v ↦ χ fun j ↦ ⟨(v j).1, (mem_Icc.mp (v j).2).1⟩
  have hstrict_card : ∃ N : ℕ, 1 ≤ N ∧
      #(monoDegenerateVectorSols A N (restrictCol N)) <
        #(monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N (restrictCol N)) := by
    by_cases h22 : d = 2 ∧ k - ℓ = 2
    · rcases h22 with ⟨rfl, hkl⟩
      let N : ℕ := max 1 (max N₁ (Nat.ceil (4 / c) + 1))
      have hN : 1 ≤ N := le_max_left _ _
      have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have hN_c : (4 / c : ℝ) < (N : ℝ) := by
        have h1 : (Nat.ceil (4 / c) : ℝ) < (N : ℝ) := by
          exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_right _ _))
        exact (Nat.le_ceil _).trans_lt h1
      have hdeg := card_monoDegenerateVectorSols_dim_two_rank_sub_two_le A hrank hkl N hN
        (restrictCol N)
      have htot := hbound N (restrictCol N)
      rw [hkl] at htot
      have hcN : (2 : ℝ) * (N : ℝ) ^ 3 < c * (N : ℝ) ^ (2 * 2) * (1 + f N) := by
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        have h4 : (4 : ℝ) < c * (N : ℝ) := (div_lt_iff₀' hc).mp hN_c
        have hf1 : (1 / 2 : ℝ) ≤ 1 + f N := hf_ge N hN_N1
        have h2 : (2 : ℝ) < (c / 2) * (N : ℝ) := by linarith
        have hmul : 2 * (N : ℝ) ^ 3 < ((c / 2) * (N : ℝ)) * (N : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_right h2 (pow_pos hN_pos 3)
        have hle : ((c / 2) * (N : ℝ)) * (N : ℝ) ^ 3 ≤ c * (N : ℝ) ^ (2 * 2) * (1 + f N) := by
          have hpow : (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ (2 * 2) := by ring
          rw [mul_assoc, hpow]
          have hcN0 : 0 ≤ c * (N : ℝ) ^ (2 * 2) := by positivity
          calc (c / 2) * (N : ℝ) ^ (2 * 2) = c * (N : ℝ) ^ (2 * 2) * (1 / 2) := by ring
            _ ≤ c * (N : ℝ) ^ (2 * 2) * (1 + f N) := mul_le_mul_of_nonneg_left hf1 hcN0
        exact hmul.trans_le hle
      exact ⟨N, hN, by exact_mod_cast hdeg.trans_lt (hcN.trans_le htot)⟩
    · have hexp : k - ℓ + d + 1 ≤ d * (k - ℓ) := by
        rcases eq_or_lt_of_le hd with rfl | hd3
        · have hkl3 : 3 ≤ k - ℓ := by omega
          omega
        · have hkl2 : 2 ≤ k - ℓ := by omega
          nlinarith
      let N : ℕ := max 1 (max N₁ (Nat.ceil (2 / c) + 1))
      have hN : 1 ≤ N := le_max_left _ _
      have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have hN_c : (2 / c : ℝ) < (N : ℝ) := by
        have h1 : (Nat.ceil (2 / c) : ℝ) < (N : ℝ) := by
          exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_right _ _))
        exact (Nat.le_ceil _).trans_lt h1
      have hdeg : (#(monoDegenerateVectorSols A N (restrictCol N)) : ℝ) ≤
          (N : ℝ) ^ (k - ℓ + d) := by
        exact_mod_cast card_monoDegenerateVectorSols_le (by omega) (by omega) A hrank N
          (restrictCol N)
      have htot := hbound N (restrictCol N)
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : (1 : ℝ) < (c / 2) * (N : ℝ) := by
        have h2 : (2 : ℝ) < c * (N : ℝ) := (div_lt_iff₀' hc).mp hN_c
        linarith
      have hcN : (N : ℝ) ^ (k - ℓ + d) < c * (N : ℝ) ^ (d * (k - ℓ)) * (1 + f N) := by
        have hmul : 1 * (N : ℝ) ^ (k - ℓ + d) < ((c / 2) * (N : ℝ)) * (N : ℝ) ^ (k - ℓ + d) :=
          mul_lt_mul_of_pos_right h1 (pow_pos hN_pos _)
        rw [one_mul] at hmul
        have hpow_le : (N : ℝ) ^ (k - ℓ + d + 1) ≤ (N : ℝ) ^ (d * (k - ℓ)) :=
          pow_le_pow_right₀ hN_ge1 hexp
        have hf1 : (1 / 2 : ℝ) ≤ 1 + f N := hf_ge N hN_N1
        have hle : ((c / 2) * (N : ℝ)) * (N : ℝ) ^ (k - ℓ + d) ≤
            c * (N : ℝ) ^ (d * (k - ℓ)) * (1 + f N) := by
          calc ((c / 2) * (N : ℝ)) * (N : ℝ) ^ (k - ℓ + d)
              = (c / 2) * (N : ℝ) ^ (k - ℓ + d + 1) := by rw [mul_assoc, ← pow_succ']
            _ ≤ (c / 2) * (N : ℝ) ^ (d * (k - ℓ)) := by
                exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = c * (N : ℝ) ^ (d * (k - ℓ)) * (1 / 2) := by ring
            _ ≤ c * (N : ℝ) ^ (d * (k - ℓ)) * (1 + f N) := by
                exact mul_le_mul_of_nonneg_left hf1 (by positivity)
        exact hmul.trans_le hle
      exact ⟨N, hN, by exact_mod_cast hdeg.trans_lt (hcN.trans_le htot)⟩
  obtain ⟨N, _, hlt⟩ := hstrict_card
  have hne : (monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N (restrictCol N) \
      monoDegenerateVectorSols A N (restrictCol N)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (monoDegenerateVectorSols_subset A N (restrictCol N))]
    omega
  obtain ⟨p, hp⟩ := hne
  rw [mem_sdiff] at hp
  rcases hp with ⟨hp_sol, hp_nondeg⟩
  rcases mem_monoVectorSols_iff.mp hp_sol with ⟨⟨c₀, hc₀⟩, hAp⟩
  let X : Fin k → Fin d → ℕ+ := fun i j ↦ ⟨(p i j).1, (mem_Icc.mp (p i j).2).1⟩
  refine ⟨c₀, X, fun i ↦ ?_, isDiagLinearVectorSol_iff.mpr fun j ↦ ?_, fun hdeg ↦ ?_⟩
  · simpa [restrictCol, X] using hc₀ i
  · exact hAp j
  · exact hp_nondeg (mem_monoDegenerateVectorSols_iff.mpr ⟨hp_sol, hdeg⟩)

private lemma schur3_matrix_props :
    let A : Matrix (Fin 1) (Fin 3) ℤ := Matrix.of fun _ j ↦ (![1, 1, -1] : Fin 3 → ℤ) j
    (A.map (Int.cast : ℤ → ℚ)).rank = 1 ∧ ColumnsCondRenumbered A := by
  intro A
  refine ⟨le_antisymm (by simpa using Matrix.rank_le_card_height (A.map (Int.cast : ℤ → ℚ))) ?_, ?_⟩
  · have htop : LinearMap.range (A.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨![y 0, 0, 0], ?_⟩
      ext r
      rw [Fin.eq_zero r]
      simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  · rw [columnsCondRenumbered_iff_satisfiesColumnsCondition, satisfiesColumnsCondition_iff]
    let AQ := A.map (Int.cast : ℤ → ℚ)
    let B : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1}]
    refine ⟨2, B, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [B]
    · intro j₁ j₂ hne c hc₁ hc₂
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all [B]
    · intro c; fin_cases c
      · exact ⟨0, by simp [B]⟩
      · exact ⟨1, by simp [B]⟩
      · exact ⟨0, by simp [B]⟩
    · intro j
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · have h0 : ∑ c ∈ B 0, AQ.col c = 0 := by
          ext r; rw [Fin.eq_zero r]
          simp [B, AQ, A, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        rw [h0]; exact Submodule.zero_mem _
      · have hmem : AQ.col 0 ∈ {v : Fin 1 → ℚ | ∃ u < (1 : Fin 2), ∃ c ∈ B u, AQ.col c = v} :=
          ⟨0, by decide, 0, by simp [B], rfl⟩
        have hcol : ∑ c ∈ B 1, AQ.col c = AQ.col 0 := by
          ext r; rw [Fin.eq_zero r]; simp [B, AQ, A]
        rw [hcol]
        exact Submodule.subset_span hmem

/-- **Intended-domain instantiation of `multidim_rado_theorem`** on the `1 × 3` Schur matrix
`A = [1, 1, -1]`: for all `2 ≤ d` and `1 ≤ r`, every `r`-coloring of `(ℕ+)^d` admits a
monochromatic non-degenerate Schur triple `X 0 + X 1 = X 2`. -/
theorem multidim_rado_schur3_nonvacuous {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (χ : (Fin d → ℕ+) → Fin r) :
    ∃ (c : Fin r) (X : Fin 3 → Fin d → ℕ+),
      (∀ i, χ (X i) = c) ∧
      (∀ j, X 0 j + X 1 j = X 2 j) ∧
      ¬ IsDegeneratePointSet (Set.range X) := by
  let A : Matrix (Fin 1) (Fin 3) ℤ := Matrix.of fun _ j ↦ (![1, 1, -1] : Fin 3 → ℤ) j
  obtain ⟨c, X, hmono, hsol, hnondeg⟩ :=
    multidim_rado_theorem hd hr (by omega) A schur3_matrix_props.1 schur3_matrix_props.2 χ
  refine ⟨c, X, hmono, fun j ↦ ?_, hnondeg⟩
  have hj := congrFun (isDiagLinearVectorSol_iff.mp hsol j) 0
  simp only [A, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply] at hj
  have hj2 : (![1, 1, -1] : Fin 3 → ℤ) 2 = -1 := rfl
  rw [hj2] at hj
  change X 0 j + X 1 j = X 2 j
  apply PNat.coe_injective
  simp only [PNat.add_coe]
  omega

/-- **Counterexample to the unrepaired `d = 1` case of `MRado`**: for `d = 1`, `r = 1`, and the
`1 × 3` Schur matrix `A = [1, 1, -1]` (which has rank `1 ≤ 3 - 2` and satisfies the columns
condition), every finite point set in `(ℕ+)^1` is degenerate, so no `1`-coloring admits a
monochromatic non-degenerate solution. -/
theorem multidim_rado_dim_one_counterexample :
    ∃ (d ℓ k r : ℕ) (A : Matrix (Fin ℓ) (Fin k) ℤ) (χ : (Fin d → ℕ+) → Fin r),
      1 ≤ d ∧ 1 ≤ r ∧ ℓ + 2 ≤ k ∧
      (A.map (Int.cast : ℤ → ℚ)).rank = ℓ ∧
      ColumnsCondRenumbered A ∧
      ¬ ∃ (c : Fin r) (X : Fin k → Fin d → ℕ+),
        (∀ i, χ (X i) = c) ∧
        IsDiagLinearVectorSol A X ∧
        ¬ IsDegeneratePointSet (Set.range X) := by
  let A : Matrix (Fin 1) (Fin 3) ℤ := Matrix.of fun _ j ↦ (![1, 1, -1] : Fin 3 → ℤ) j
  refine ⟨1, 1, 3, 1, A, fun _ ↦ 0, le_rfl, le_rfl, by omega,
    schur3_matrix_props.1, schur3_matrix_props.2, ?_⟩
  rintro ⟨_, X, -, -, hnondeg⟩
  exact hnondeg (isDegeneratePointSet_of_dim_one (Set.finite_range X))

/-- **Counterexample to the fixed-`r` quantifier scope of `RadoFullThm`**: for `r = 1`, the
`1 × 2` integer matrix `A = [2, -1]` admits a monochromatic solution under every `1`-coloring of
`ℕ+` (`x₁ = 1, x₂ = 2`), yet `A` fails Rado's columns condition. -/
theorem rado_theorem_fixed_r_counterexample :
    ∃ (r ℓ k : ℕ) (A : Matrix (Fin ℓ) (Fin k) ℤ),
      1 ≤ r ∧
      (∀ χ : ℕ+ → Fin r, ∃ v : Fin k → ℕ+,
        (∃ c : Fin r, ∀ j, χ (v j) = c) ∧ A.mulVec (fun j ↦ (v j : ℤ)) = 0) ∧
      ¬ ColumnsCondRenumbered A := by
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ (![2, -1] : Fin 2 → ℤ) j
  refine ⟨1, 1, 2, A, le_rfl, fun χ ↦ ?_, ?_⟩
  · refine ⟨![1, 2], ⟨χ 1, fun j ↦ ?_⟩, ?_⟩
    · fin_cases j <;> exact Subsingleton.elim _ _
    · ext r₀; rw [Fin.eq_zero r₀]
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [columnsCondRenumbered_iff_satisfiesColumnsCondition,
      satisfiesColumnsCondition_iff_head_zero_and_tail_span]
    rintro ⟨_, B, hne, -, -, hzero, -⟩
    let AQ := A.map (Int.cast : ℤ → ℚ)
    have hval : (∑ j ∈ B 0, AQ.col j) 0 = 0 := congrFun hzero 0
    rw [Finset.sum_apply] at hval
    by_cases h0 : (0 : Fin 2) ∈ B 0 <;> by_cases h1 : (1 : Fin 2) ∈ B 0
    · have hB : B 0 = {0, 1} := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hB, Finset.sum_pair (by decide)] at hval
      norm_num [col, AQ, A] at hval
    · have hB : B 0 = {0} := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hB, Finset.sum_singleton] at hval
      norm_num [col, AQ, A] at hval
    · have hB : B 0 = {1} := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hB, Finset.sum_singleton] at hval
      norm_num [col, AQ, A] at hval
    · obtain ⟨j, hj⟩ := hne 0
      fin_cases j
      · exact h0 hj
      · exact h1 hj

/-- **Sharpness witness at `k - ℓ = 1` for `MRado`**: for `d = 2`, `r = 1`, and the `1 × 2`
matrix `A = [1, -1]` (rank `1`, satisfying the columns condition, with `k - ℓ = 1`), every solution
satisfies `X 0 = X 1`, so its point set is a singleton and hence degenerate. -/
theorem multidim_rado_sharp_rank_diff_one :
    ∃ (d ℓ k r : ℕ) (A : Matrix (Fin ℓ) (Fin k) ℤ) (χ : (Fin d → ℕ+) → Fin r),
      2 ≤ d ∧ 1 ≤ r ∧ k - ℓ = 1 ∧
      (A.map (Int.cast : ℤ → ℚ)).rank = ℓ ∧
      ColumnsCondRenumbered A ∧
      ¬ ∃ (c : Fin r) (X : Fin k → Fin d → ℕ+),
        (∀ i, χ (X i) = c) ∧
        IsDiagLinearVectorSol A X ∧
        ¬ IsDegeneratePointSet (Set.range X) := by
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ (![1, -1] : Fin 2 → ℤ) j
  have hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 1 := by
    refine le_antisymm (by simpa using Matrix.rank_le_card_height (A.map (Int.cast : ℤ → ℚ))) ?_
    have htop : LinearMap.range (A.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨![y 0, 0], ?_⟩
      ext r; rw [Fin.eq_zero r]; simp [A, mulVec, dotProduct]
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
  have hcc : ColumnsCondRenumbered A := by
    rw [columnsCondRenumbered_iff_satisfiesColumnsCondition, satisfiesColumnsCondition_iff]
    let AQ := A.map (Int.cast : ℤ → ℚ)
    refine ⟨1, fun _ ↦ univ, fun _ ↦ ⟨0, mem_univ 0⟩,
      fun j₁ j₂ hne ↦ absurd (Fin.eq_zero j₁ ▸ Fin.eq_zero j₂ ▸ rfl) hne,
      fun c ↦ ⟨0, mem_univ c⟩, fun j ↦ ?_⟩
    rw [Fin.eq_zero j]
    have h0 : ∑ c ∈ (univ : Finset (Fin 2)), AQ.col c = 0 := by
      ext r; rw [Fin.eq_zero r]; simp [AQ, A, Fin.sum_univ_two]
    rw [h0]; exact Submodule.zero_mem _
  refine ⟨2, 1, 2, 1, A, fun _ ↦ 0, le_rfl, le_rfl, rfl, hrank, hcc, ?_⟩
  rintro ⟨_, X, -, hsol, hnondeg⟩
  have hXeq : X 0 = X 1 := by
    ext j
    have hj := congrFun (isDiagLinearVectorSol_iff.mp hsol j) 0
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at hj
    exact PNat.coe_injective (by omega)
  apply hnondeg
  rw [isDegeneratePointSet_iff]
  refine ⟨Set.finite_range X, X 0, 1, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨1, le_rfl, ?_⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · ext j; simp [hadamardProd_apply]
  · rw [← hXeq]; ext j; simp [hadamardProd_apply]

end MultidimensionalRado

end Papers.arxiv_2406_17657
