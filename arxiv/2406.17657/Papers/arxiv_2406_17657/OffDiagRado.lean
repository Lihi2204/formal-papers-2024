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

public import PaperLib.Combinatorics.Ramsey.QuantitativeRado
public import Papers.arxiv_2406_17657.MultidimDeuber

import PaperLib.Combinatorics.HypergraphRegularity.RadoDeuber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Counting Lower Bounds and the Off-Diagonal Multidimensional Rado Theorem

This module formalizes Section 3.2's one-dimensional and diagonal multidimensional quantitative
Frankl--Graham--Rödl counting lower bounds and Section 3.3's
Off-Diagonal Multidimensional Rado Theorem together with dummy-variable
column padding from Aaron Robertson's *A Multidimensional Rado Theorem* (`arXiv:2406.17657`) inside
`namespace Papers.arxiv_2406_17657`.

## Main declarations

- `fgr_theorem`: one-dimensional Frankl--Graham--Rödl quantitative lower bound.
- `monoVectorSols`, `monoPointSets`: finsets of monochromatic ordered `k`-tuple vector solutions
  and unordered point-set images in `{1, ..., N}^d`.
- `exists_mono_deuber_levels_pi`, `exists_mono_sol_card_lower_bound_pi`,
  `exists_mono_sol_image_card_lower_bound_pi`: multidimensional monochromatic Deuber levels and
  quantitative `c * N ^ ∑ j, (k - ℓ j)` lower bounds.
- `offDiag_multidim_rado_theorem`, `num_mono_vector_sols_lower_bound`,
  `offDiag_multidim_rado_theorem_padCols`: asymptotic `1 + o(1)` off-diagonal and diagonal
  multidimensional Rado counting theorems (`\label{OffDiagMRado}`, and
  variable-padding remark).

## Source correspondence

Corresponds to `MultidimRadoAIC.tex`:
- `\label{FGRThm}` (lines 608--610): `fgr_theorem`.
- `\label{NumSolThm}` (lines 619--621): `num_mono_vector_sols_lower_bound`.
- `\label{OffDiagMRado}` (lines 785--794): `offDiag_multidim_rado_theorem`.
- Dummy-variable remark (lines 796--798): `offDiag_multidim_rado_theorem_padCols`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17657

open Finset Matrix Combinatorics
open scoped BigOperators

/-! ### 1. One-Dimensional Frankl--Graham--Rödl Theorem -/

section OneDimFGR

/-- **Frankl--Graham--Rödl Theorem**: for an integer matrix
`A : Matrix (Fin ℓ) (Fin k) ℤ` of `ℚ`-rank `ℓ` satisfying Rado's columns condition and `1 ≤ r`,
there exist `c > 0` and `f : ℕ → ℝ` with `f n → 0` such that every `r`-coloring of `{1, ..., N}`
admits at least `c * N ^ (k - ℓ) * (1 + f N)` monochromatic solutions to `A v = 0`. -/
theorem fgr_theorem {ℓ k r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ) (hcc : ColumnsCondRenumbered A) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : ↥(Icc 1 N) → Fin r),
        c * (N : ℝ) ^ (k - ℓ) * (1 + f N) ≤
          #((univ : Finset (Fin k → ↥(Icc 1 N))).filter fun x ↦
            (∃ γ : Fin r, ∀ i : Fin k, χ (x i) = γ) ∧
            A.mulVec (fun i : Fin k ↦ ((x i).1 : ℤ)) = 0) := by
  classical
  obtain ⟨c, f, hc, hf, hbound⟩ := exists_mono_sol_card_lower_bound_tendsto hr A hrank
    ((columnsCondRenumbered_iff_satisfiesColumnsCondition A).mp hcc)
  refine ⟨c, f, hc, hf, fun N χ ↦ ?_⟩
  simpa [monoSols_def] using hbound N χ

end OneDimFGR

/-! ### 2. Multidimensional Deuber Levels and Off-Diagonal Quantitative Rado Theorems -/

section MultidimQuantitativeRado

/-- **Multidimensional monochromatic Deuber levels** via Gallai--Witt: for any `d, q : ℕ` and
parameters `p, c, M : Fin d → ℕ` with `∀ j, 1 ≤ c j`, there exist uniform coefficient bounds
`B, P : Fin d → ℕ` (`1 ≤ B j`, `1 ≤ P j`) yielding Gallai--Witt Deuber levels `g j k` whose
`(p j, c j)`-combinations color-stabilize jointly as a function `γ k` of the level index vector
`k : ∀ j, Fin (M j)` alone. -/
theorem exists_mono_deuber_levels_pi :
    ∀ {d : ℕ} (q : ℕ) {p c : Fin d → ℕ}, (∀ j, 1 ≤ c j) → (M : Fin d → ℕ) →
      ∃ (B P : Fin d → ℕ), (∀ j, 1 ≤ B j) ∧ (∀ j, 1 ≤ P j) ∧
        ∀ (a : ∀ j, Fin (M j) → ℤ) (χ : (Fin d → ℤ) → Fin q),
          ∃ (α : ∀ j, Fin (M j) → ℕ)
            (β : ∀ j, Fin (M j) → Fin (M j) → ℤ)
            (γ : (∀ j, Fin (M j)) → Fin q),
            (∀ j k, 1 ≤ α j k ∧ α j k ≤ B j) ∧
            (∀ j k i, i ≤ k → β j k i = 0) ∧
            (∀ j k i, (β j k i).natAbs ≤ B j) ∧
            let g : ∀ j, Fin (M j) → ℤ := fun j k ↦
              (α j k : ℤ) * a j k + ∑ i : Fin (M j), β j k i * a j i
            ∀ (k : ∀ j, Fin (M j)) (lam : ∀ j, Fin (M j) → ℤ),
              (∀ j t, t ≤ k j → lam j t = 0) →
              (∀ j t, (lam j t).natAbs ≤ p j) →
              let v : Fin d → ℤ := fun j ↦
                (c j : ℤ) * g j (k j) + ∑ t : Fin (M j), lam j t * g j t
              χ v = γ k ∧
              ∀ j : Fin d, ∃ (μ₀ : ℕ) (μ : Fin (M j) → ℤ),
                1 ≤ μ₀ ∧ μ₀ ≤ P j ∧
                (∀ i, i ≤ k j → μ i = 0) ∧
                (∀ i, (μ i).natAbs ≤ P j) ∧
                v j = (c j : ℤ) * (μ₀ : ℤ) * a j (k j) + ∑ i : Fin (M j), μ i * a j i := by
  classical
  intro d
  induction d with
  | zero =>
    intro q p c _ M
    refine ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ χ ↦ ?_⟩
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ χ Fin.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun _ _ _ _ ↦ ⟨congrArg χ (Subsingleton.elim _ _), fun j ↦ j.elim0⟩⟩
  | succ d ih =>
    intro q p c hc M
    let q_t := Fintype.card (Fin (M 0) → Fin q)
    obtain ⟨B_t, P_t, hB_t, hP_t, hD_t⟩ :=
      ih q_t (p := fun j ↦ p j.succ) (c := fun j ↦ c j.succ) (fun j ↦ hc j.succ)
        (fun j ↦ M j.succ)
    let Pat (j : Fin d) :=
      Fin (M j.succ) × Icc 1 (P_t j) × (Fin (M j.succ) → Icc (-(P_t j : ℤ)) (P_t j))
    let q₀ := Fintype.card ((∀ j : Fin d, Pat j) → Fin q)
    obtain ⟨B₀, P₀, hB₀, hP₀, hD₀⟩ := exists_mono_deuber_levels (p := p 0) (q := q₀) (hc 0) (M 0)
    refine ⟨Fin.cases B₀ B_t, Fin.cases P₀ P_t, Fin.cases hB₀ hB_t, Fin.cases hP₀ hP_t,
      fun a χ ↦ ?_⟩
    let ePat : ((∀ j : Fin d, Pat j) → Fin q) ≃ Fin q₀ := Fintype.equivFin _
    let eFun : (Fin (M 0) → Fin q) ≃ Fin q_t := Fintype.equivFin _
    let evalTail (π : ∀ j : Fin d, Pat j) (j : Fin d) : ℤ :=
      (c j.succ : ℤ) * ((π j).2.1.1 : ℤ) * a j.succ (π j).1 +
        ∑ i : Fin (M j.succ), ((π j).2.2 i).1 * a j.succ i
    let χ₀ (z : ℤ) : Fin q₀ := ePat fun π ↦ χ (Fin.cons z (evalTail π))
    obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀0, hβ₀b, hDe₀⟩ := hD₀ (a 0) χ₀
    let g₀ (k : Fin (M 0)) : ℤ := (α₀ k : ℤ) * a 0 k + ∑ i : Fin (M 0), β₀ k i * a 0 i
    let χ_t (y : Fin d → ℤ) : Fin q_t := eFun fun k₀ ↦ χ (Fin.cons ((c 0 : ℤ) * g₀ k₀) y)
    obtain ⟨α_t, β_t, γ_t, hα_t, hβ_t0, hβ_tb, hDe_t⟩ := hD_t (fun j ↦ a j.succ) χ_t
    let α : ∀ j, Fin (M j) → ℕ := Fin.cases α₀ α_t
    let β : ∀ j, Fin (M j) → Fin (M j) → ℤ := Fin.cases β₀ β_t
    refine ⟨α, β, fun k ↦ (eFun.symm (γ_t fun j ↦ k j.succ)) (k 0),
      Fin.cases hα₀ hα_t, Fin.cases hβ₀0 hβ_t0, Fin.cases hβ₀b hβ_tb, ?_⟩
    dsimp only
    intro k lam hlam0 hlam_bd
    obtain ⟨hχ₀_v, μ₀_0, μ_0, hμ₀_1, hμ₀_P, hμ₀_0, hμ₀_b, hv₀⟩ :=
      hDe₀ (k 0) (lam 0) (hlam0 0) (hlam_bd 0)
    obtain ⟨hχ₀_z, -, -, -, -, -, hz₀⟩ :=
      hDe₀ (k 0) 0 (fun _ _ ↦ rfl) (fun _ ↦ by simp)
    obtain ⟨hχ_t, hPat_t⟩ :=
      hDe_t (fun j ↦ k j.succ) (fun j ↦ lam j.succ)
        (fun j ↦ hlam0 j.succ) (fun j ↦ hlam_bd j.succ)
    choose μ₀_t μ_t hμ₁_t hμP_t hμ0_t hμb_t hv_t using hPat_t
    let π (j : Fin d) : Pat j :=
      ⟨k j.succ, ⟨μ₀_t j, mem_Icc.mpr ⟨hμ₁_t j, hμP_t j⟩⟩,
        fun i ↦ ⟨μ_t j i, mem_Icc.mpr (by have := hμb_t j i; omega)⟩⟩
    have hv_tail : (fun j : Fin d ↦
        (c j.succ : ℤ) * ((α_t j (k j.succ) : ℤ) * a j.succ (k j.succ) +
        ∑ i, β_t j (k j.succ) i * a j.succ i) +
        ∑ t, lam j.succ t * ((α_t j t : ℤ) * a j.succ t + ∑ i, β_t j t i * a j.succ i)) =
        evalTail π := funext fun j ↦ hv_t j
    let g_t (j : Fin (d + 1)) (s : Fin (M j)) : ℤ :=
      (α j s : ℤ) * a j s + ∑ i : Fin (M j), β j s i * a j i
    let v_vec (j : Fin (d + 1)) : ℤ :=
      (c j : ℤ) * g_t j (k j) + ∑ t : Fin (M j), lam j t * g_t j t
    have hv_eq : v_vec = Fin.cons (v_vec 0) (evalTail π) := by
      ext j; induction j using Fin.cases with
      | zero => simp [v_vec, g_t, α, β]
      | succ j => exact congrFun hv_tail j
    have hz₀_sim : (c 0 : ℤ) * g₀ (k 0) + ∑ t : Fin (M 0), (0 : Fin (M 0) → ℤ) t * g₀ t =
        (c 0 : ℤ) * g₀ (k 0) := by simp
    have hcol₀ : χ (Fin.cons (v_vec 0) (evalTail π)) =
        χ (Fin.cons ((c 0 : ℤ) * g₀ (k 0)) (evalTail π)) := by
      have h1 : χ₀ (v_vec 0) = χ₀ ((c 0 : ℤ) * g₀ (k 0)) := by
        dsimp only [v_vec, g_t, α, β]
        exact hχ₀_v.trans (hz₀_sim ▸ hχ₀_z).symm
      exact congrFun (ePat.injective h1) π
    have hcol_t : χ (Fin.cons ((c 0 : ℤ) * g₀ (k 0)) (evalTail π)) =
        (eFun.symm (γ_t fun j ↦ k j.succ)) (k 0) := by
      have h1 : χ_t (evalTail π) = γ_t (fun j ↦ k j.succ) := by
        rw [← hv_tail]; exact hχ_t
      have h2 := congrFun (congrArg eFun.symm h1) (k 0)
      simpa [χ_t] using h2
    refine ⟨?_, Fin.cases ⟨μ₀_0, μ_0, hμ₀_1, hμ₀_P, hμ₀_0, hμ₀_b, by
        simpa [v_vec, g_t, α, β] using hv₀⟩
      fun j ↦ ⟨μ₀_t j, μ_t j, hμ₁_t j, hμP_t j, hμ0_t j, hμb_t j, by
        simpa [v_vec, g_t, α, β] using hv_t j⟩⟩
    calc χ v_vec = χ (Fin.cons (v_vec 0) (evalTail π)) := congrArg χ hv_eq
      _ = χ (Fin.cons ((c 0 : ℤ) * g₀ (k 0)) (evalTail π)) := hcol₀
      _ = (eFun.symm (γ_t fun j ↦ k j.succ)) (k 0) := hcol_t

private def consNat {d : ℕ} (a : ℕ) (f : Fin d → ℕ) : Fin (d + 1) → ℕ
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def consOrderEmb {d : ℕ} {t : Fin (d + 1) → ℕ} {M₀ : ℕ} {M_t : Fin d → ℕ}
    (κ₀ : Fin (t 0) ↪o Fin M₀) (κ_t : ∀ j : Fin d, Fin (t j.succ) ↪o Fin (M_t j)) :
    ∀ j : Fin (d + 1), Fin (t j) ↪o Fin (consNat M₀ M_t j)
  | ⟨0, _⟩ => κ₀
  | ⟨k + 1, hk⟩ => κ_t ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma exists_mono_prod_grid :
    ∀ {d : ℕ} (r : ℕ) (t : Fin d → ℕ), 1 ≤ r →
      ∃ (M : Fin d → ℕ), (∀ j, t j ≤ M j) ∧
        ∀ γ : (∀ j, Fin (M j)) → Fin r,
          ∃ (c₀ : Fin r) (κ : ∀ j, Fin (t j) ↪o Fin (M j)),
            ∀ s : ∀ j, Fin (t j), γ (fun j ↦ κ j (s j)) = c₀ := by
  classical
  intro d
  induction d with
  | zero =>
    intro r t _
    refine ⟨fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun γ ↦ ⟨γ (fun j ↦ j.elim0), fun j ↦ j.elim0, fun s ↦ ?_⟩⟩
    exact congrArg γ (Subsingleton.elim _ _)
  | succ d ih =>
    intro r t hr
    obtain ⟨M_t, hle_t, hgrid_t⟩ := ih r (fun j ↦ t j.succ) hr
    let E := Fintype.card (∀ j : Fin d, Fin (M_t j))
    let M₀ := r ^ E * (t 0 - 1) + 1
    have hM₀ : t 0 ≤ M₀ := by
      have hre : 1 ≤ r ^ E := Nat.one_le_pow E r hr
      rcases Nat.eq_zero_or_pos (t 0) with h0 | hpos
      · omega
      · have hmul : t 0 - 1 ≤ r ^ E * (t 0 - 1) := by
          simpa [one_mul] using Nat.mul_le_mul_right (t 0 - 1) hre
        dsimp only [M₀]; omega
    refine ⟨consNat M₀ M_t, fun j ↦ match j with
        | ⟨0, _⟩ => hM₀
        | ⟨k + 1, hk⟩ => hle_t ⟨k, Nat.lt_of_succ_lt_succ hk⟩, fun γ ↦ ?_⟩
    let Φ (k₀ : Fin M₀) (k_t : ∀ j : Fin d, Fin (M_t j)) : Fin r :=
      γ fun j ↦ match j with
        | ⟨0, _⟩ => k₀
        | ⟨k + 1, hk⟩ => k_t ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, t 0 ≤ #(univ.filter fun k₀ : Fin M₀ ↦ Φ k₀ = τ) := by
      by_cases ht0 : t 0 = 0
      · exact ⟨Φ ⟨0, by dsimp only [M₀]; omega⟩, by omega⟩
      · by_contra! h
        have h1 := card_eq_sum_card_fiberwise (f := Φ) (s := univ)
          (t := (univ : Finset ((∀ j : Fin d, Fin (M_t j)) → Fin r))) fun _ _ ↦ mem_univ _
        have h2 : ∑ τ ∈ (univ : Finset ((∀ j : Fin d, Fin (M_t j)) → Fin r)),
            #(univ.filter fun k₀ : Fin M₀ ↦ Φ k₀ = τ) ≤ r ^ E * (t 0 - 1) :=
          (sum_le_sum fun τ _ ↦ Nat.le_sub_one_of_lt (h τ)).trans_eq (by simp [E])
        rw [card_fin] at h1
        have hmul : r ^ E * (t 0 - 1) < M₀ := Nat.lt_succ_self _
        omega
    let S₀ := univ.filter fun k₀ : Fin M₀ ↦ Φ k₀ = τ
    let κ₀ : Fin (t 0) ↪o Fin M₀ := (Fin.castLEOrderEmb hτ).trans (S₀.orderEmbOfFin rfl)
    obtain ⟨c₀, κ_t, hκ_t⟩ := hgrid_t τ
    refine ⟨c₀, consOrderEmb κ₀ κ_t, fun s ↦ ?_⟩
    have hs₀ : κ₀ (s 0) ∈ S₀ := S₀.orderEmbOfFin_mem rfl ⟨(s 0).1, (s 0).2.trans_le hτ⟩
    have hΦ : Φ (κ₀ (s 0)) = τ := (mem_filter.mp hs₀).2
    have hcons : (fun j : Fin (d + 1) ↦ consOrderEmb κ₀ κ_t j (s j)) =
        (fun j ↦ match j with
          | ⟨0, _⟩ => κ₀ (s 0)
          | ⟨k + 1, hk⟩ => κ_t ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              (s (Fin.succ (n := d) ⟨k, Nat.lt_of_succ_lt_succ hk⟩))) := by
      funext j
      rcases j with ⟨_ | k, hk⟩ <;> rfl
    rw [hcons]
    exact (congrFun hΦ _).trans (hκ_t fun j ↦ s j.succ)

private lemma lacTail_pi {M Q R t : ℕ} {L a : Fin M → ℕ} {c : Fin M → ℤ} {k : Fin M}
    (hs : ∀ {i j : Fin M}, i < j → Q * L j ≤ L i) (ha : ∀ i, a i ≤ 2 * L i)
    (hc0 : ∀ i ≤ k, c i = 0) (hcR : ∀ i, (c i).natAbs ≤ R)
    (hQ : t * (2 * M * R) < Q) (hL : 1 ≤ L k) :
    t * (∑ i, c i * (a i : ℤ)).natAbs < L k := by
  let s := univ.filter (k < ·)
  rw [(sum_subset (filter_subset _ _) fun i _ hi ↦ by
    rw [hc0 i (not_lt.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)), zero_mul]).symm]
  refine Nat.lt_of_mul_lt_mul_left (a := Q) (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hQ hL))
  calc Q * (t * (∑ i ∈ s, c i * (a i : ℤ)).natAbs)
      ≤ ∑ i ∈ s, Q * (t * (R * (2 * L i))) := by
        rw [← mul_sum, ← mul_sum]; gcongr
        exact (natAbs_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (hcR i) (ha i)
    _ ≤ ∑ _i ∈ s, 2 * t * R * L k := sum_le_sum fun i hi ↦ by
        rw [show Q * (t * (R * (2 * L i))) = 2 * t * R * (Q * L i) by ring]
        gcongr; exact hs (mem_filter.mp hi).2
    _ ≤ t * (2 * M * R) * L k := by
        rw [sum_const, smul_eq_mul, show t * (2 * M * R) * L k = M * (2 * t * R * L k) by ring]
        gcongr; exact (card_le_univ _).trans_eq (card_fin M)

private lemma pi_overcount {d k B N : ℕ} {ℓ : Fin d → ℕ} {M : Fin d → ℕ}
    (u : ∀ j : Fin d, Fin (k - ℓ j) → (Fin k → ℤ))
    (hu : ∀ j : Fin d, LinearIndependent ℚ (fun s i ↦ (u j s i : ℚ)))
    {L : ∀ j : Fin d, Fin (M j) → ℕ} (hLN : ∀ j t, L j t + 1 ≤ N)
    {E : Finset (Fin k → Fin d → ↥(Icc 1 N))}
    (hW : ∀ a ∈ Fintype.piFinset (fun j : Fin d ↦ Fintype.piFinset fun t : Fin (M j) ↦
        Icc (L j t) (2 * L j t)),
      ∃ (κ : ∀ j : Fin d, Fin (k - ℓ j) → Fin (M j))
        (α : ∀ j : Fin d, Fin (M j) → ℕ)
        (β : ∀ j : Fin d, Fin (M j) → Fin (M j) → ℤ)
        (p : Fin k → Fin d → ↥(Icc 1 N)),
        (∀ j, Function.Injective (κ j)) ∧
        (∀ j t, 1 ≤ α j t ∧ α j t ≤ B) ∧
        (∀ j t i, i ≤ t → β j t i = 0) ∧
        (∀ j t i, (β j t i).natAbs ≤ B) ∧
        (∀ j i, ((p i j).1 : ℤ) = ∑ s : Fin (k - ℓ j), u j s i *
          ((α j (κ j s) : ℤ) * a j (κ j s) + ∑ t, β j (κ j s) t * (a j t : ℤ))) ∧
        p ∈ E) :
    let Box := Fintype.piFinset fun j : Fin d ↦ Fintype.piFinset fun t : Fin (M j) ↦
      Icc (L j t) (2 * L j t);
    let C := (∏ j : Fin d, (M j) ^ (k - ℓ j)) * (∏ j : Fin d, (B + 1) ^ (M j)) *
      (∏ j : Fin d, (2 * B + 1) ^ (M j * M j));
    #Box ≤ #E * (C * ∏ j : Fin d, N ^ (M j - (k - ℓ j))) := by
  classical
  intro Box C
  have hW' : ∀ a : Box, ∃ (κ : ∀ j : Fin d, Fin (k - ℓ j) → Fin (M j))
      (α : ∀ j : Fin d, Fin (M j) → ℕ) (β : ∀ j : Fin d, Fin (M j) → Fin (M j) → ℤ)
      (p : Fin k → Fin d → ↥(Icc 1 N)),
      (∀ j, Function.Injective (κ j)) ∧ (∀ j t, 1 ≤ α j t ∧ α j t ≤ B) ∧
      (∀ j t i, i ≤ t → β j t i = 0) ∧ (∀ j t i, (β j t i).natAbs ≤ B) ∧
      (∀ j i, ((p i j).1 : ℤ) = ∑ s : Fin (k - ℓ j), u j s i *
        ((α j (κ j s) : ℤ) * a.1 j (κ j s) + ∑ t, β j (κ j s) t * (a.1 j t : ℤ))) ∧
      p ∈ E := fun a ↦ hW a.1 a.2
  choose κ α β p hκi hα hβ0 hβb hp he using hW'
  let Ω := (∀ j : Fin d, Fin (k - ℓ j) → Fin (M j)) ×
    (∀ j : Fin d, Fin (M j) → Fin (B + 1)) ×
    (∀ j : Fin d, Fin (M j) → Fin (M j) → Icc (-(B : ℤ)) B) × E
  have hΩ : Fintype.card Ω = #E * C := by
    dsimp only [Ω, C]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
    rw [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    ring
  let D (a : Box) : Ω :=
    (κ a, fun j t ↦ ⟨α a j t, Nat.lt_succ_of_le (hα a j t).2⟩,
     fun j t i ↦ ⟨β a j t i, mem_Icc.mpr (by have := hβb a j t i; omega)⟩,
     ⟨p a, he a⟩)
  have hf : ∀ y ∈ Box.attach.image D,
      #(Box.attach.filter fun a ↦ D a = y) ≤ ∏ j : Fin d, N ^ (M j - (k - ℓ j)) := by
    intro y hy
    let T := Box.attach.filter fun a ↦ D a = y
    rcases mem_image.mp hy with ⟨a₀, _, rfl⟩
    let κ₀ := κ a₀
    let W (j : Fin d) : Finset (Fin (M j)) := univ \ univ.image (κ₀ j)
    have hWcard (j : Fin d) : #(W j) = M j - (k - ℓ j) := by
      rw [card_sdiff_of_subset (subset_univ _), card_fin,
        card_image_of_injective _ (hκi a₀ j), card_fin]
    let π (a : Box) (j : Fin d) (t : W j) : ℕ := a.1 j t.1
    have hinj : Set.InjOn π (T : Set _) := by
      intro a₁ h1 a₂ h2 hπ
      have h10 := (mem_filter.mp h1).2; have h20 := (mem_filter.mp h2).2
      have h12 := h10.trans h20.symm
      ext j t
      have hκ1 : κ a₁ j = κ₀ j := congrFun (congrArg (·.1) h10) j
      have hκ2 : κ a₂ j = κ₀ j := congrFun (congrArg (·.1) h20) j
      have hαe t' : α a₁ j t' = α a₂ j t' :=
        congrArg Fin.val (congrFun (congrFun (congrArg (·.2.1) h12) j) t')
      have hβe t' i' : β a₁ j t' i' = β a₂ j t' i' :=
        congrArg Subtype.val (congrFun (congrFun (congrFun (congrArg (·.2.2.1) h12) j) t') i')
      have hpe i : (p a₁ i j).1 = (p a₂ i j).1 :=
        congrArg (fun z : Ω ↦ (z.2.2.2.1 i j).1) h12
      let g (a : Box) t' : ℤ := (α a₁ j t' : ℤ) * a.1 j t' + ∑ i, β a₁ j t' i * (a.1 j i : ℤ)
      have hg s : g a₁ (κ₀ j s) = g a₂ (κ₀ j s) := by
        refine sub_eq_zero.mp (Int.cast_eq_zero.mp <| (Fintype.linearIndependent_iff.mp (hu j))
          (fun s ↦ ((g a₁ (κ₀ j s) - g a₂ (κ₀ j s) : ℤ) : ℚ)) ?_ s)
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hp1 := hp a₁ j i; have hp2 := hp a₂ j i
        rw [hκ1] at hp1; simp only [hκ2, ← hαe, ← hβe] at hp2
        have h3 : ∑ s, (u j s i : ℚ) * g a₁ (κ₀ j s) = ∑ s, (u j s i : ℚ) * g a₂ (κ₀ j s) := by
          exact_mod_cast hp1.symm.trans ((congrArg (Nat.cast : ℕ → ℤ) (hpe i)).trans hp2)
        push_cast; simp_rw [sub_mul, mul_comm _ (u j _ i : ℚ)]
        rw [sum_sub_distrib, h3, sub_self]
      have hd : ∀ m (t' : Fin (M j)), M j - 1 - t'.1 = m → a₁.1 j t' = a₂.1 j t' := fun m ↦
        Nat.strongRecOn m fun m ih t' hm ↦ by
          by_cases ht' : t' ∈ univ.image (κ₀ j)
          · rcases mem_image.mp ht' with ⟨s, -, rfl⟩
            have hs : ∑ i, β a₁ j (κ₀ j s) i * (a₁.1 j i : ℤ) =
                ∑ i, β a₁ j (κ₀ j s) i * (a₂.1 j i : ℤ) :=
              sum_congr rfl fun i _ ↦ if hik : i ≤ κ₀ j s then by
                rw [hβ0 a₁ j _ _ hik, zero_mul, zero_mul]
              else by rw [ih (M j - 1 - i.1) (by omega) i rfl]
            have h1 := hg s
            exact Nat.cast_inj.mp <| mul_left_cancel₀
              (by have := (hα a₁ j (κ₀ j s)).1; omega : (α a₁ j (κ₀ j s) : ℤ) ≠ 0)
              (by dsimp only [g] at h1; linarith)
          · exact congrFun (congrFun hπ j) ⟨t', mem_sdiff.mpr ⟨mem_univ _, ht'⟩⟩
      exact hd (M j - 1 - t.1) t rfl
    calc #T = #(T.image π) := (card_image_of_injOn hinj).symm
      _ ≤ #(Fintype.piFinset fun j : Fin d ↦
            Fintype.piFinset fun t : W j ↦ Icc (L j t.1) (2 * L j t.1)) :=
          card_le_card fun y hy ↦ by
            rcases mem_image.mp hy with ⟨a, _, rfl⟩
            exact Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mpr fun t ↦
              Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp a.2 j) t.1
      _ = ∏ j : Fin d, ∏ t : W j, (L j t.1 + 1) := by
          simp only [Fintype.card_piFinset, Nat.card_Icc]; exact prod_congr rfl fun j _ ↦
            prod_congr rfl fun t _ ↦ by omega
      _ ≤ ∏ j : Fin d, ∏ _t : W j, N :=
          prod_le_prod fun j _ ↦ prod_le_prod fun t _ ↦ hLN j t.1
      _ = ∏ j : Fin d, N ^ (M j - (k - ℓ j)) := by
          simp only [prod_const, card_univ, Fintype.card_coe, hWcard]
  calc #Box = #Box.attach := card_attach.symm
    _ ≤ (∏ j : Fin d, N ^ (M j - (k - ℓ j))) * #(Box.attach.image D) :=
        card_le_mul_card_image Box.attach _ hf
    _ ≤ (∏ j : Fin d, N ^ (M j - (k - ℓ j))) * Fintype.card Ω := by gcongr; exact card_le_univ _
    _ = #E * (C * ∏ j : Fin d, N ^ (M j - (k - ℓ j))) := by rw [hΩ]; ring

/-- The finset of monochromatic ordered `k`-tuple solutions in `{1, ..., N}^d` to the linear
vector system `(A j)_{j : Fin d}`. -/
def monoVectorSols {d k r : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) : Finset (Fin k → Fin d → ↥(Icc 1 N)) := by
  classical
  exact (univ : Finset (Fin k → Fin d → ↥(Icc 1 N))).filter fun p ↦
    (∃ γ : Fin r, ∀ i : Fin k, χ (p i) = γ) ∧
    ∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ ((p i j).1 : ℤ)) = 0

/-- Definitional equality for `monoVectorSols`. -/
theorem monoVectorSols_def {d k r : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) :
    monoVectorSols ℓ A N χ = (by
      classical
      exact (univ : Finset (Fin k → Fin d → ↥(Icc 1 N))).filter fun p ↦
        (∃ γ : Fin r, ∀ i : Fin k, χ (p i) = γ) ∧
        ∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ ((p i j).1 : ℤ)) = 0) := by rfl

/-- Membership characterization for `monoVectorSols`. -/
@[simp, grind =] theorem mem_monoVectorSols_iff {d k r : ℕ} {ℓ : Fin d → ℕ}
    {A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ} {N : ℕ}
    {χ : (Fin d → ↥(Icc 1 N)) → Fin r} {p : Fin k → Fin d → ↥(Icc 1 N)} :
    p ∈ monoVectorSols ℓ A N χ ↔
      (∃ γ : Fin r, ∀ i : Fin k, χ (p i) = γ) ∧
      ∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ ((p i j).1 : ℤ)) = 0 := by
  classical
  simp [monoVectorSols]

/-- The finset of monochromatic point-set images `{p 0, ..., p (k - 1)}` formed by solutions `p`
in `{1, ..., N}^d` to `(A j)_{j : Fin d}`. -/
def monoPointSets {d k r : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) : Finset (Finset (Fin d → ↥(Icc 1 N))) := by
  classical
  exact (monoVectorSols ℓ A N χ).image fun p ↦ univ.image p

/-- Definitional equality for `monoPointSets`. -/
theorem monoPointSets_def {d k r : ℕ} (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ) (N : ℕ)
    (χ : (Fin d → ↥(Icc 1 N)) → Fin r) :
    monoPointSets ℓ A N χ = (by
      classical
      exact (monoVectorSols ℓ A N χ).image fun p ↦ univ.image p) := by rfl

/-- Membership characterization for `monoPointSets`. -/
@[simp, grind =] theorem mem_monoPointSets_iff {d k r : ℕ} {ℓ : Fin d → ℕ}
    {A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ} {N : ℕ}
    {χ : (Fin d → ↥(Icc 1 N)) → Fin r} {P : Finset (Fin d → ↥(Icc 1 N))} :
    P ∈ monoPointSets ℓ A N χ ↔
      ∃ p : Fin k → Fin d → ↥(Icc 1 N),
        (∃ γ : Fin r, ∀ i : Fin k, χ (p i) = γ) ∧
        (∀ j : Fin d, (A j).mulVec (fun i : Fin k ↦ ((p i j).1 : ℤ)) = 0) ∧
        univ.image p = P := by
  classical
  simp [monoPointSets, mem_image, mem_monoVectorSols_iff, and_assoc]

private lemma pi_box_witness {d k r B N : ℕ} {ℓ : Fin d → ℕ}
    {A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ}
    {u : ∀ j : Fin d, Fin (k - ℓ j) → (Fin k → ℤ)}
    {blk : ∀ j : Fin d, Fin k → Fin (k - ℓ j)}
    {c₀ p₀ M_b P Q b : Fin d → ℕ}
    (hsol : ∀ j s, (A j).mulVec (u j s) = 0)
    (hdg : ∀ j i, u j (blk j i) i = (c₀ j : ℤ))
    (hlt : ∀ j i s, s < blk j i → u j s i = 0)
    (hgt : ∀ j i s, blk j i < s → (u j s i).natAbs ≤ p₀ j)
    (hc₀ : ∀ j, 1 ≤ c₀ j)
    (hb : ∀ j, b j = 2 * c₀ j * P j + 1)
    (hQ : ∀ j, 2 * M_b j * P j < Q j)
    {L : ∀ j : Fin d, Fin (M_b j) → ℕ}
    (hL1 : ∀ j t, 1 ≤ L j t)
    (hLs : ∀ j {t₁ t₂ : Fin (M_b j)}, t₁ < t₂ → Q j * L j t₂ ≤ L j t₁)
    (hLN : ∀ j t, b j * L j t ≤ N)
    {a : ∀ j : Fin d, Fin (M_b j) → ℕ}
    (ha : ∀ j t, L j t ≤ a j t ∧ a j t ≤ 2 * L j t)
    {χ : (Fin d → ↥(Icc 1 N)) → Fin r} {χZ : (Fin d → ℤ) → Fin r}
    (hχZ : ∀ v : Fin d → ↥(Icc 1 N), χZ (fun j ↦ ((v j).1 : ℤ)) = χ v)
    {α : ∀ j, Fin (M_b j) → ℕ} {β : ∀ j, Fin (M_b j) → Fin (M_b j) → ℤ}
    {γ : (∀ j, Fin (M_b j)) → Fin r}
    (hα : ∀ j t, 1 ≤ α j t ∧ α j t ≤ B)
    (hβ0 : ∀ j t i, i ≤ t → β j t i = 0)
    (hβb : ∀ j t i, (β j t i).natAbs ≤ B)
    (hDe : ∀ (lvl : ∀ j, Fin (M_b j)) (lam : ∀ j, Fin (M_b j) → ℤ),
      (∀ j t, t ≤ lvl j → lam j t = 0) → (∀ j t, (lam j t).natAbs ≤ p₀ j) →
      let g : ∀ j, Fin (M_b j) → ℤ := fun j t ↦
        (α j t : ℤ) * (a j t : ℤ) + ∑ i : Fin (M_b j), β j t i * (a j i : ℤ)
      let v : Fin d → ℤ := fun j ↦ (c₀ j : ℤ) * g j (lvl j) + ∑ t, lam j t * g j t
      χZ v = γ lvl ∧
      ∀ j : Fin d, ∃ (μ₀ : ℕ) (μ : Fin (M_b j) → ℤ),
        1 ≤ μ₀ ∧ μ₀ ≤ P j ∧ (∀ i, i ≤ lvl j → μ i = 0) ∧ (∀ i, (μ i).natAbs ≤ P j) ∧
        v j = (c₀ j : ℤ) * (μ₀ : ℤ) * (a j (lvl j) : ℤ) + ∑ i, μ i * (a j i : ℤ))
    (c_col : Fin r) (κ : ∀ j, Fin (k - ℓ j) ↪o Fin (M_b j))
    (hκ : ∀ s : ∀ j, Fin (k - ℓ j), γ (fun j ↦ κ j (s j)) = c_col) :
    ∃ (κ' : ∀ j, Fin (k - ℓ j) → Fin (M_b j))
      (α' : ∀ j, Fin (M_b j) → ℕ) (β' : ∀ j, Fin (M_b j) → Fin (M_b j) → ℤ)
      (p : Fin k → Fin d → ↥(Icc 1 N)),
      (∀ j, Function.Injective (κ' j)) ∧
      (∀ j t, 1 ≤ α' j t ∧ α' j t ≤ B) ∧
      (∀ j t i, i ≤ t → β' j t i = 0) ∧
      (∀ j t i, (β' j t i).natAbs ≤ B) ∧
      (∀ j i, ((p i j).1 : ℤ) = ∑ s : Fin (k - ℓ j), u j s i *
        ((α' j (κ' j s) : ℤ) * a j (κ' j s) + ∑ t, β' j (κ' j s) t * (a j t : ℤ))) ∧
      p ∈ monoVectorSols ℓ A N χ := by
  classical
  let g (j : Fin d) (t : Fin (M_b j)) : ℤ :=
    (α j t : ℤ) * (a j t : ℤ) + ∑ m : Fin (M_b j), β j t m * (a j m : ℤ)
  let xZ (i : Fin k) (j : Fin d) : ℤ := ∑ s : Fin (k - ℓ j), u j s i * g j (κ j s)
  have hxP (i : Fin k) : χZ (xZ i) = c_col ∧ ∀ j : Fin d, 1 ≤ xZ i j ∧ xZ i j ≤ (N : ℤ) := by
    let lvl (j : Fin d) : Fin (M_b j) := κ j (blk j i)
    let lam (j : Fin d) (t : Fin (M_b j)) : ℤ :=
      if h : ∃ s : Fin (k - ℓ j), blk j i < s ∧ κ j s = t then u j h.choose i else 0
    have hlam0 (j : Fin d) (t : Fin (M_b j)) (ht : t ≤ lvl j) : lam j t = 0 := by
      dsimp only [lam]; split_ifs with hex
      · rcases hex with ⟨s, hs, hst⟩
        exact absurd ((κ j).lt_iff_lt.mpr hs) (not_lt.mpr (hst ▸ ht))
      · rfl
    have hlamb (j : Fin d) (t : Fin (M_b j)) : (lam j t).natAbs ≤ p₀ j := by
      dsimp only [lam]; split_ifs with hex
      · exact hgt j i hex.choose hex.choose_spec.1
      · simp
    have hx_eq (j : Fin d) :
        xZ i j = (c₀ j : ℤ) * g j (lvl j) + ∑ t, lam j t * g j t := by
      have h1 : ∑ t, lam j t * g j t =
          ∑ s ∈ univ.filter (blk j i < ·), u j s i * g j (κ j s) := by
        rw [← sum_subset (subset_univ ((univ.filter (blk j i < ·)).image (κ j))) fun t _ ht ↦ by
          have hn : ¬ ∃ s, blk j i < s ∧ κ j s = t := fun ⟨s, hs, hst⟩ ↦
            ht (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩, hst⟩)
          simp only [lam, hn, ↓reduceDIte, zero_mul],
          sum_image fun _ _ _ _ he ↦ (κ j).injective he]
        refine sum_congr rfl fun s hs ↦ ?_
        have hex : ∃ s', blk j i < s' ∧ κ j s' = κ j s := ⟨s, (mem_filter.mp hs).2, rfl⟩
        simp only [lam, hex, ↓reduceDIte, (κ j).injective hex.choose_spec.2]
      rw [h1, ← hdg j i]
      dsimp only [xZ]
      rw [← add_sum_erase univ (fun s ↦ u j s i * g j (κ j s)) (mem_univ (blk j i))]
      congr 1
      refine (sum_subset (fun s hs ↦ mem_erase.mpr ⟨(mem_filter.mp hs).2.ne', mem_univ _⟩)
        fun s hs hns ↦ ?_).symm
      have hs_lt : s < blk j i := lt_of_le_of_ne
        (not_lt.mp fun h ↦ hns (mem_filter.mpr ⟨mem_univ _, h⟩)) (mem_erase.mp hs).1
      rw [hlt j i s hs_lt, zero_mul]
    obtain ⟨hcol, hrep⟩ := hDe lvl lam hlam0 hlamb
    have hcol' : χZ (xZ i) = c_col := by
      have hx_fun : xZ i = fun j ↦ (c₀ j : ℤ) * g j (lvl j) + ∑ t, lam j t * g j t :=
        funext hx_eq
      exact hx_fun ▸ hcol.trans (hκ fun j ↦ blk j i)
    refine ⟨hcol', fun j ↦ ?_⟩
    obtain ⟨μ₀, μ, hμ1, hμP, hμ0, hμb, hvj⟩ := hrep j
    have hveq : xZ i j = (c₀ j : ℤ) * (μ₀ : ℤ) * (a j (lvl j) : ℤ) +
        ∑ m : Fin (M_b j), μ m * (a j m : ℤ) := (hx_eq j).trans hvj
    have htail := lacTail_pi (t := 1) (hLs j) (fun m ↦ (ha j m).2) hμ0 hμb
      (by simpa using hQ j) (hL1 j (lvl j))
    have h_low : (L j (lvl j) : ℤ) ≤ (c₀ j : ℤ) * (μ₀ : ℤ) * (a j (lvl j) : ℤ) := by
      exact_mod_cast (one_mul _).symm.trans_le
        (Nat.mul_le_mul (Nat.mul_le_mul (hc₀ j) hμ1) (ha j (lvl j)).1)
    have h_up : (c₀ j : ℤ) * (μ₀ : ℤ) * (a j (lvl j) : ℤ) + (L j (lvl j) : ℤ) ≤ (N : ℤ) := by
      have h1 : c₀ j * μ₀ * a j (lvl j) ≤ 2 * c₀ j * P j * L j (lvl j) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left (c₀ j) hμP) (ha j (lvl j)).2).trans_eq (by ring)
      have h2 : (2 * c₀ j * P j + 1) * L j (lvl j) ≤ N := (hb j) ▸ hLN j (lvl j)
      exact_mod_cast (by linarith : c₀ j * μ₀ * a j (lvl j) + L j (lvl j) ≤ N)
    rw [hveq]; omega
  let p (i : Fin k) (j : Fin d) : ↥(Icc 1 N) :=
    ⟨(xZ i j).toNat, mem_Icc.mpr (by have := (hxP i).2 j; omega)⟩
  have hp_cast (i : Fin k) (j : Fin d) : ((p i j).1 : ℤ) = xZ i j := by
    have := (hxP i).2 j; dsimp only [p]; omega
  refine ⟨fun j ↦ κ j, α, β, p, fun j ↦ (κ j).injective, hα, hβ0, hβb,
    fun j i ↦ hp_cast i j, mem_monoVectorSols_iff.mpr ⟨⟨c_col, fun i ↦ ?_⟩, fun j ↦ ?_⟩⟩
  · have heq : (fun j ↦ ((p i j).1 : ℤ)) = xZ i := funext (hp_cast i)
    exact (hχZ (p i)).symm.trans (heq ▸ (hxP i).1)
  · ext r₀
    simp only [mulVec, dotProduct, Pi.zero_apply, hp_cast, xZ, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    have h0 : ∑ i : Fin k, A j r₀ i * u j s i = 0 := by
      simpa [mulVec, dotProduct] using congrFun (hsol j s) r₀
    simp_rw [← mul_assoc]; rw [← sum_mul, h0, zero_mul]

/-- **Multidimensional Quantitative Counting Bound (Ordered Solutions)**: for `d, k, r : ℕ`
(`1 ≤ r`) and full-row-rank partition-regular matrices `A j : Matrix (Fin (ℓ j)) (Fin k) ℤ`, there
exist `c > 0` and `N₀ ≥ 1` such that every `r`-coloring of `{1, ..., N}^d` (`N₀ ≤ N`) admits at
least `c * N ^ ∑ j, (k - ℓ j)` monochromatic ordered `k`-tuple solutions to `(A j)_{j : Fin d}`. -/
theorem exists_mono_sol_card_lower_bound_pi {d k r : ℕ} (hr : 1 ≤ r) (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ)
    (hrank : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).rank = ℓ j)
    (hcc : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ χ : (Fin d → ↥(Icc 1 N)) → Fin r,
        c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) ≤ #(monoVectorSols ℓ A N χ) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hℓ0 : ∀ j, ℓ j = 0 := fun j ↦ by
      have h := Matrix.rank_le_card_width ((A j).map (Int.cast : ℤ → ℚ))
      rw [hrank j, Fintype.card_fin] at h; omega
    refine ⟨1, 1, one_pos, le_rfl, fun N _ χ ↦ ?_⟩
    simp only [hℓ0, Nat.sub_self, sum_const_zero, pow_zero, mul_one]
    have hmem : (Fin.elim0 : Fin 0 → Fin d → ↥(Icc 1 N)) ∈ monoVectorSols ℓ A N χ := by
      rw [mem_monoVectorSols_iff]
      refine ⟨⟨⟨0, hr⟩, fun i ↦ i.elim0⟩, fun j ↦ ?_⟩
      ext i; exact Fin.elim0 (i.cast (hℓ0 j))
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hKB := fun j : Fin d ↦
    exists_deuber_kernel_basis_of_columnsCondition (A j) hk (hrank j) (hcc j)
  choose hℓk c₀ p₀ u blk hc₀ _ hsol hli hdg hlt hgt using hKB
  let tDim : Fin d → ℕ := fun j ↦ k - ℓ j
  obtain ⟨M_b, hM_le, hGrid⟩ := exists_mono_prod_grid r tDim hr
  obtain ⟨B_v, P, _, hP1, hD⟩ :=
    exists_mono_deuber_levels_pi (p := p₀) (c := c₀) r hc₀ M_b
  let B : ℕ := univ.sup B_v
  let b : Fin d → ℕ := fun j ↦ 2 * c₀ j * P j + 1
  let Q : Fin d → ℕ := fun j ↦ 2 * M_b j * P j + 1
  let K (j : Fin d) := lacunaryScale (b j) (Q j)
  have hK (j : Fin d) : ∀ t, 1 ≤ K j t :=
    lacunaryScale_pos (by dsimp only [b]; omega) (by dsimp only [Q]; omega)
  let Kmax : ℕ := max 1 (univ.sup fun j ↦ K j (M_b j))
  let C : ℕ := (∏ j : Fin d, (M_b j) ^ (k - ℓ j)) * (∏ j : Fin d, (B + 1) ^ (M_b j)) *
    (∏ j : Fin d, (2 * B + 1) ^ (M_b j * M_b j))
  let Mtot : ℕ := ∑ j : Fin d, M_b j
  have hMpos (j : Fin d) : 0 < M_b j := lt_of_lt_of_le (Nat.sub_pos_of_lt (hℓk j)) (hM_le j)
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (prod_pos fun j _ ↦ Nat.pow_pos (hMpos j))
      (prod_pos fun j _ ↦ Nat.pow_pos (Nat.succ_pos _)))
      (prod_pos fun j _ ↦ Nat.pow_pos (Nat.succ_pos _))
  refine ⟨1 / ((C : ℝ) * (Kmax : ℝ) ^ Mtot), Kmax, by positivity, le_max_left _ _, fun N hN χ ↦ ?_⟩
  have hK_le (j : Fin d) : K j (M_b j) ≤ Kmax :=
    (le_sup (f := fun i ↦ K i (M_b i)) (mem_univ j)).trans (le_max_right _ _)
  let L (j : Fin d) (t : Fin (M_b j)) : ℕ := N / K j t.1
  have hL1 (j : Fin d) (t : Fin (M_b j)) : 1 ≤ L j t :=
    Nat.div_pos ((lacunaryScale_mono (by dsimp only [Q]; omega) t.2.le).trans
      ((hK_le j).trans hN)) (hK j t.1)
  have hLN_b (j : Fin d) (t : Fin (M_b j)) : b j * L j t ≤ N :=
    (Nat.mul_le_mul_right (L j t) ((lacunaryScale_zero (b j) (Q j)).symm.trans_le
      (lacunaryScale_mono (by dsimp only [Q]; omega) (Nat.zero_le _)))).trans
      (Nat.mul_div_le N _)
  have hLN (j : Fin d) (t : Fin (M_b j)) : L j t + 1 ≤ N := by
    have hb2 : 2 ≤ b j := by
      have hcp : 1 ≤ c₀ j * P j := Nat.mul_pos (hc₀ j) (hP1 j)
      have h2 : 2 ≤ 2 * (c₀ j * P j) + 1 := by omega
      simpa [b, mul_assoc] using h2
    have h1 := (Nat.mul_le_mul_right (L j t) hb2).trans (hLN_b j t)
    have h2 := hL1 j t; omega
  have hLs (j : Fin d) {t₁ t₂ : Fin (M_b j)} (h : t₁ < t₂) : Q j * L j t₂ ≤ L j t₁ := by
    have h1 := Nat.div_le_div_left (a := N)
      (lacunaryScale_step_le (base := b j) (by dsimp only [Q]; omega) h)
      (Nat.mul_pos (by dsimp only [Q]; omega) (hK j t₁.1))
    rw [mul_comm, ← Nat.div_div_eq_div_mul] at h1
    exact (Nat.mul_le_mul_left (Q j) h1).trans (Nat.mul_div_le _ _)
  let χZ (v : Fin d → ℤ) : Fin r :=
    if hv : ∀ j, v j ∈ Icc (1 : ℤ) (N : ℤ) then
      χ fun j ↦ ⟨(v j).toNat, mem_Icc.mpr (by have := mem_Icc.mp (hv j); omega)⟩
    else ⟨0, hr⟩
  have hχZ (v : Fin d → ↥(Icc 1 N)) : χZ (fun j ↦ ((v j).1 : ℤ)) = χ v := by
    have hv : ∀ j, ((v j).1 : ℤ) ∈ Icc (1 : ℤ) (N : ℤ) := fun j ↦ by
      have := mem_Icc.mp (v j).2; exact mem_Icc.mpr (by omega)
    dsimp only [χZ]
    split_ifs
    exact congrArg χ (funext fun j ↦ Subtype.ext (by simp))
  have hover := pi_overcount u hli hLN (E := monoVectorSols ℓ A N χ) fun a ha ↦ by
    have ha' (j : Fin d) (t : Fin (M_b j)) :=
      mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ha j) t)
    obtain ⟨α, β, γ, hα, hβ0, hβb, hDe⟩ := hD (fun j t ↦ (a j t : ℤ)) χZ
    obtain ⟨c_col, κ, hκ⟩ := hGrid γ
    exact pi_box_witness hsol hdg hlt hgt hc₀ (fun _ ↦ rfl)
      (fun _ ↦ by dsimp only [Q]; omega) hL1 hLs hLN_b ha' hχZ
      (fun j t ↦ ⟨(hα j t).1, (hα j t).2.trans (le_sup (mem_univ j))⟩) hβ0
      (fun j t i ↦ (hβb j t i).trans (le_sup (mem_univ j))) hDe c_col κ hκ
  have hover' : (#(Fintype.piFinset fun j : Fin d ↦
      Fintype.piFinset fun t : Fin (M_b j) ↦ Icc (L j t) (2 * L j t)) : ℝ) ≤
      (#(monoVectorSols ℓ A N χ) : ℝ) *
      ((C : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j)))) := by
    have hoverN : #(Fintype.piFinset fun j : Fin d ↦
        Fintype.piFinset fun t : Fin (M_b j) ↦ Icc (L j t) (2 * L j t)) ≤
        #(monoVectorSols ℓ A N χ) * (C * N ^ ∑ j : Fin d, (M_b j - (k - ℓ j))) := by
      simpa only [← Finset.prod_pow_eq_pow_sum] using hover
    exact_mod_cast hoverN
  have hBoxCard : #(Fintype.piFinset fun j : Fin d ↦
      Fintype.piFinset fun t : Fin (M_b j) ↦ Icc (L j t) (2 * L j t)) =
      ∏ j : Fin d, ∏ t : Fin (M_b j), (L j t + 1) := by
    simp only [Fintype.card_piFinset, Nat.card_Icc]
    exact prod_congr rfl fun j _ ↦ prod_congr rfl fun t _ ↦ by omega
  have hNK (j : Fin d) (t : Fin (M_b j)) : N ≤ Kmax * (L j t + 1) :=
    (Nat.lt_mul_div_succ N (hK j t.1)).le.trans (Nat.mul_le_mul_right _
      ((lacunaryScale_mono (by dsimp only [Q]; omega) t.2.le).trans (hK_le j)))
  have hKmax : (0 : ℝ) < Kmax := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left 1 _))
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le ((le_max_left 1 _).trans hN))
  have hBge : ((N : ℝ) / Kmax) ^ Mtot ≤
      (#(Fintype.piFinset fun j : Fin d ↦
        Fintype.piFinset fun t : Fin (M_b j) ↦ Icc (L j t) (2 * L j t)) : ℝ) := by
    rw [hBoxCard, Nat.cast_prod]
    calc ((N : ℝ) / Kmax) ^ Mtot
        = ∏ j : Fin d, ((N : ℝ) / Kmax) ^ (M_b j) := by
          simp only [Mtot, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ j : Fin d, ((∏ t : Fin (M_b j), (L j t + 1) : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
            rw [Nat.cast_prod, show ((N : ℝ) / Kmax) ^ (M_b j) =
              ∏ _t : Fin (M_b j), ((N : ℝ) / Kmax) by rw [Finset.prod_const, card_fin]]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ by
              rw [div_le_iff₀ hKmax, mul_comm]; exact_mod_cast hNK j t
  refine le_of_mul_le_mul_right (a := (C : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j))))
    ?_ (by positivity)
  calc (1 / ((C : ℝ) * (Kmax : ℝ) ^ Mtot) * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j))) *
        ((C : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j))))
      = ((N : ℝ) / Kmax) ^ Mtot := by
        have hpow : (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) *
            (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j))) = (N : ℝ) ^ Mtot := by
          rw [← pow_add, ← sum_add_distrib]
          congr 1; exact sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (hM_le j)
        rw [div_pow]
        calc (1 / ((C : ℝ) * (Kmax : ℝ) ^ Mtot) * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j))) *
              ((C : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j))))
            = ((N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) *
                (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j)))) / (Kmax : ℝ) ^ Mtot *
                ((C : ℝ) / (C : ℝ)) := by ring
          _ = (N : ℝ) ^ Mtot / (Kmax : ℝ) ^ Mtot := by
              rw [hpow, div_self (by positivity), mul_one]
    _ ≤ (#(monoVectorSols ℓ A N χ) : ℝ) *
          ((C : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (M_b j - (k - ℓ j)))) :=
        hBge.trans hover'

/-- **Multidimensional Quantitative Counting Bound (Unordered Point Sets)**: for `d, k, r : ℕ`
(`1 ≤ r`) and full-row-rank partition-regular matrices `A j : Matrix (Fin (ℓ j)) (Fin k) ℤ`, there
exist `c > 0` and `N₀ ≥ 1` such that every `r`-coloring of `{1, ..., N}^d` (`N₀ ≤ N`) admits at
least `c * N ^ ∑ j, (k - ℓ j)` distinct monochromatic point-set images `{p 0, ..., p (k - 1)}` of
solutions `p` to `(A j)_{j : Fin d}`. -/
theorem exists_mono_sol_image_card_lower_bound_pi {d k r : ℕ} (hr : 1 ≤ r) (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ)
    (hrank : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).rank = ℓ j)
    (hcc : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ χ : (Fin d → ↥(Icc 1 N)) → Fin r,
        c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) ≤ #(monoPointSets ℓ A N χ) := by
  classical
  obtain ⟨c, N₀, hc, hN₀, hsol⟩ := exists_mono_sol_card_lower_bound_pi hr ℓ A hrank hcc
  have hkk_nat : 1 ≤ k ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.one_le_pow k k hk
  have hkk : (0 : ℝ) < (k ^ k : ℕ) := Nat.cast_pos.mpr hkk_nat
  refine ⟨c / (k ^ k : ℕ), N₀, div_pos hc hkk, hN₀, fun N hN χ ↦ ?_⟩
  have hfib : #(monoVectorSols ℓ A N χ) ≤ k ^ k * #(monoPointSets ℓ A N χ) := by
    rw [monoPointSets_def]
    refine Finset.card_le_mul_card_image (monoVectorSols ℓ A N χ)
      (f := fun p ↦ univ.image p) (k ^ k) ?_
    intro P hP
    have hcardP : P.card ≤ k := by
      rcases mem_image.mp hP with ⟨p, _, rfl⟩
      exact card_image_le.trans (by simp)
    calc #((monoVectorSols ℓ A N χ).filter fun p ↦ univ.image p = P)
        ≤ #(Fintype.piFinset fun _ : Fin k ↦ P) :=
          card_le_card fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦ by
            rw [← (mem_filter.mp hp).2]; exact mem_image_of_mem _ (mem_univ i)
      _ = P.card ^ k := by simp [Fintype.card_piFinset]
      _ ≤ k ^ k := Nat.pow_le_pow_left hcardP k
  have h1 := hsol N hN χ
  have h2 : (#(monoVectorSols ℓ A N χ) : ℝ) ≤ ((k ^ k : ℕ) : ℝ) * #(monoPointSets ℓ A N χ) := by
    exact_mod_cast hfib
  calc c / ((k ^ k : ℕ) : ℝ) * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j))
      = (c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j))) / ((k ^ k : ℕ) : ℝ) := by ring
    _ ≤ (#(monoPointSets ℓ A N χ) : ℝ) := (div_le_iff₀' hkk).mpr (by linarith)

/-- **Off-Diagonal Multidimensional Rado Theorem**: for `d, k, r : ℕ`
(`1 ≤ r`), `ℓ : Fin d → ℕ`, and `A j : Matrix (Fin (ℓ j)) (Fin k) ℤ` of `ℚ`-rank `ℓ j` satisfying
Rado's columns condition, there exist `c > 0` and `f : ℕ → ℝ` with `f n → 0` such that every
`r`-coloring of `{1, ..., N}^d` admits at least `c * N ^ ∑ j, (k - ℓ j) * (1 + f N)` monochromatic
ordered `k`-tuple solutions AND at least `c * N ^ ∑ j, (k - ℓ j) * (1 + f N)` distinct
monochromatic point-set images solving `(A j)_{j : Fin d}`. -/
theorem offDiag_multidim_rado_theorem {d k r : ℕ} (hr : 1 ≤ r) (ℓ : Fin d → ℕ)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin k) ℤ)
    (hrank : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).rank = ℓ j)
    (hcc : ∀ j, ColumnsCondRenumbered (A j)) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : (Fin d → ↥(Icc 1 N)) → Fin r),
        c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) * (1 + f N) ≤ #(monoVectorSols ℓ A N χ) ∧
        c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) * (1 + f N) ≤ #(monoPointSets ℓ A N χ) := by
  have hcc' : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).SatisfiesColumnsCondition :=
    fun j ↦ (columnsCondRenumbered_iff_satisfiesColumnsCondition (A j)).mp (hcc j)
  obtain ⟨c₁, N₁, hc₁, _, hsol₁⟩ := exists_mono_sol_card_lower_bound_pi hr ℓ A hrank hcc'
  obtain ⟨c₂, N₂, hc₂, _, hsol₂⟩ := exists_mono_sol_image_card_lower_bound_pi hr ℓ A hrank hcc'
  let c : ℝ := min c₁ c₂
  let N₀ : ℕ := max N₁ N₂
  let f : ℕ → ℝ := fun N ↦ if N < N₀ then -1 else 0
  refine ⟨c, f, lt_min hc₁ hc₂, ?_, fun N χ ↦ ?_⟩
  · exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      simp [f, Nat.not_lt.mpr hN]⟩)
  · by_cases hN : N < N₀
    · simp [f, hN]
    · have hge : N₀ ≤ N := Nat.le_of_not_lt hN
      simp only [f, hN, ↓reduceIte, add_zero, mul_one]
      have hnonneg : (0 : ℝ) ≤ (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg).trans
          (hsol₁ N ((le_max_left _ _).trans hge) χ),
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg).trans
          (hsol₂ N ((le_max_right _ _).trans hge) χ)⟩

/-- **Multidimensional Quantitative FGR Theorem**: for `d, ℓ, k, r : ℕ`
(`1 ≤ r`) and `A : Matrix (Fin ℓ) (Fin k) ℤ` of `ℚ`-rank `ℓ` satisfying Rado's columns condition,
there exist `c > 0` and `f : ℕ → ℝ` with `f n → 0` such that every `r`-coloring of `{1, ..., N}^d`
admits at least `c * N ^ (d * (k - ℓ)) * (1 + f N)` monochromatic ordered `k`-tuple solutions to
`A`. -/
theorem num_mono_vector_sols_lower_bound {d ℓ k r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin ℓ) (Fin k) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = ℓ) (hcc : ColumnsCondRenumbered A) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : (Fin d → ↥(Icc 1 N)) → Fin r),
        c * (N : ℝ) ^ (d * (k - ℓ)) * (1 + f N) ≤
          #(monoVectorSols (fun _ ↦ ℓ) (fun _ ↦ A) N χ) := by
  obtain ⟨c, f, hc, hf, hbound⟩ := offDiag_multidim_rado_theorem (d := d) (k := k) hr
    (fun _ ↦ ℓ) (fun _ ↦ A) (fun _ ↦ hrank) (fun _ ↦ hcc)
  refine ⟨c, f, hc, hf, fun N χ ↦ ?_⟩
  simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul] using (hbound N χ).1

/-- **Off-Diagonal Multidimensional Rado Theorem with Variable Padding**: handles systems
`A j : Matrix (Fin (ℓ j)) (Fin (k₀ j)) ℤ` with differing numbers of variables `k₀ j ≤ k` by
padding with dummy variables via `padCols`. -/
theorem offDiag_multidim_rado_theorem_padCols {d k r : ℕ} (hr : 1 ≤ r) (ℓ k₀ : Fin d → ℕ)
    (hk₀ : ∀ j, k₀ j ≤ k)
    (A : ∀ j : Fin d, Matrix (Fin (ℓ j)) (Fin (k₀ j)) ℤ)
    (hrank : ∀ j, ((A j).map (Int.cast : ℤ → ℚ)).rank = ℓ j)
    (hcc : ∀ j, ColumnsCondRenumbered (A j)) :
    ∃ (c : ℝ) (f : ℕ → ℝ), 0 < c ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ (N : ℕ) (χ : (Fin d → ↥(Icc 1 N)) → Fin r),
        c * (N : ℝ) ^ (∑ j : Fin d, (k - ℓ j)) * (1 + f N) ≤
          #(monoPointSets ℓ (fun j ↦ padCols (k := k) (A j)) N χ) := by
  obtain ⟨c, f, hc, hf, hbound⟩ := offDiag_multidim_rado_theorem hr ℓ
    (fun j ↦ padCols (k := k) (A j))
    (fun j ↦ (rank_padCols_map (hk₀ j) (A j)).trans (hrank j))
    (fun j ↦ (columnsCondRenumbered_iff_satisfiesColumnsCondition _).mpr <|
      satisfiesColumnsCondition_padCols_map (hk₀ j) (A j)
        ((columnsCondRenumbered_iff_satisfiesColumnsCondition (A j)).mp (hcc j)))
  exact ⟨c, f, hc, hf, fun N χ ↦ (hbound N χ).2⟩

end MultidimQuantitativeRado

end Papers.arxiv_2406_17657
