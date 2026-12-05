module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Jung, "Stop using Landau gauge for
   Tight-binding Models", arXiv:2410.11909 (v1), https://arxiv.org/abs/2410.11909v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11909.CrystalModel
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.CoprimeErasure
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.MatrixGcd
public import PaperLib.NumberTheory.IntegralLattice.RationalMatrixLattice.PreimageSublattice

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Witnesses for `arXiv:2410.11909v1`

This module provides concrete, machine-checked witnesses on canonical tight-binding and lattice
carriers illustrating each statement discrepancy documented in `Papers/arxiv_2410_11909/README.md`
(`## Formalization Notes`) for `arXiv:2410.11909v1` under standard Lean axioms.

## Main declarations

* `errata_item1_missing_I_nonunitary_and_nonhermitian`: omitting `Complex.I` in the magnetic
  Peierls exponent terms (`main.tex:210–214, 234–238, 447–451`) produces real exponential weights
  with modulus `≠ 1` and breaks conjugate reversal symmetry, whereas restoring `Complex.I`
  preserves both.
* `errata_item2_nondiagonal_latFloor_and_latRem`: on `T = !![5, 1; 1, 2]` (`main.tex:86`), `V = 1`,
  `j = ![5, 2] ∈ mucSet T`, and `r_n = ![4 / 5, 1 / 10]`, `latFloor (V * intMatToReal T) r =
  ![1, 0] ≠ 0 = intLatFloor T (latFloor V r)` and `V⁻¹ *ᵥ latRem (V * intMatToReal T) r ≠
  intVecToReal j + V⁻¹ *ᵥ r_n` (`main.tex:194–195, 531–541`).
* `errata_item3a_singular_linear_commensurable_rank_three` and
  `errata_item3b_intracell_nonlinear_commensurable_without_int_TAT`: singular `A = !![0, 0; 1, 0]`
  allows `zRank S = 3 > 2` (`main.tex:119`), and a disconnected crystal with `Δ_m = 0` satisfies
  trivial MUC floor shifts even when `Tᵀ A T ∉ ℤ^{2×2}` (`main.tex:438, 576–578`).
* `errata_item4a_rank_one_unsigned_colGcd_mismatch` and
  `errata_item4b_unimodular_orientation_sign`: unsigned column GCDs lose relative signs on
  `Q = !![1 / 3, -1 / 3; 0, 0]` (`main.tex:740, 766`), and omitting `0 < T.det` allows
  `M.det = -1` (`main.tex:686, 754`).
* `errata_item5a_zero_and_neg_modulus` and `errata_item5b_coprime_progression_incompleteness`:
  boundary hypothesis `a > 0` / `a ≠ 0` and Bézout shift incompleteness at `(a, b, c) = (5, 1, 2)`
  (`main.tex:877–890`).
* `errata_item6a_weaker_gcd_k_b_c_fails` and `errata_item6b_bilinear_gcd_incompleteness`:
  insufficiency of `gcd(k, b, c) = 1` at `(a, b, c, k) = (2, 1, 2, 2)` and incompleteness at
  `(a, b, c) = (5, 1, 2)` (`main.tex:944–963`).
* `errata_item7_zero_matrixD_formula_degenerate`: degeneration of the explicit `(A, T)` formula at
  `D = 0` (`main.tex:1016–1028`).

## Source correspondence

* `main.tex`: `\label{eq:Nonlinear vector potential}`,
  `\label{theorem:main theorem for linear vector potential}`.

## Formalization notes

Documents concrete witnesses for Items 1–7 in `Papers/arxiv_2410_11909/README.md`
(`## Formalization Notes`) on `arXiv:2410.11909v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_11909

open Matrix PaperLib Submodule

/-! ### Item 1: Missing `Complex.I` in Display Exponentials (`main.tex:210–214, 234–238`) -/

/-- Concrete 2-atom crystal with intra-cell bond between `r₀ = (1, 0)` and `r₁ = (0, 1)`, used to
evaluate the antisymmetric Peierls phase at `k = 0` and `Φ = 1 / 2` (`main.tex:212, 236`). -/
def errataItem1Crystal : TightBindingCrystal where
  N_atom := 2
  N_hop := 1
  V := 1
  hV := by simp
  atomPos n := if n = 0 then ![1, 0] else ![0, 1]
  bonds _ := ⟨0, 1, 0, 1⟩

/-- At `k = 0`, `Φ = 1 / 2`, `j = 0`, on `errataItem1Crystal` bond `0` (`R_i = (1, 0)`,
`R_f = (0, 1)`, `⌊j + Δ₀⌋_T = 0`), the antisymmetric term `π Φ R_fᵀ J R_i` equals `π / 2` (and
`-π / 2` on the reversed hop). Without `Complex.I`, `exp(π / 2)` does not have unit norm and
`exp(-π / 2) ≠ star (exp(π / 2))`; multiplying by `Complex.I` restores both properties
(`main.tex:210–217, 234–238, 447–451, 622`). -/
theorem errata_item1_missing_I_nonunitary_and_nonhermitian :
    let C := errataItem1Crystal
    let m₀ : Fin C.N_hop := ⟨0, by simp [C, errataItem1Crystal]⟩
    let R_i : Fin 2 → ℝ := C.V⁻¹ *ᵥ C.atomPos (C.bonds m₀).src
    let R_f : Fin 2 → ℝ := C.V⁻¹ *ᵥ C.atomPos (C.bonds m₀).dst
    let θ_fwd : ℝ := Real.pi * (1 / 2 : ℝ) * (R_f ⬝ᵥ (Matrix.stdSkewTwo ℝ *ᵥ R_i))
    let θ_rev : ℝ := Real.pi * (1 / 2 : ℝ) * (R_i ⬝ᵥ (Matrix.stdSkewTwo ℝ *ᵥ R_f))
    θ_fwd = Real.pi / 2 ∧
      θ_rev = -(Real.pi / 2) ∧
      ‖Complex.exp (θ_fwd : ℂ)‖ ≠ 1 ∧
      Complex.exp (θ_rev : ℂ) ≠ star (Complex.exp (θ_fwd : ℂ)) ∧
      ‖Complex.exp (Complex.I * (θ_fwd : ℂ))‖ = 1 ∧
      Complex.exp (Complex.I * (θ_rev : ℂ)) = star (Complex.exp (Complex.I * (θ_fwd : ℂ))) := by
  intro C m₀ R_i R_f θ_fwd θ_rev
  have hRi : R_i = ![1, 0] := by ext a; fin_cases a <;> simp [R_i, m₀, C, errataItem1Crystal]
  have hRf : R_f = ![0, 1] := by ext a; fin_cases a <;> simp [R_f, m₀, C, errataItem1Crystal]
  have hfwd : θ_fwd = Real.pi / 2 := by
    dsimp only [θ_fwd]; rw [hRi, hRf]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hrev : θ_rev = -(Real.pi / 2) := by
    dsimp only [θ_rev]; rw [hRi, hRf]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  refine ⟨hfwd, hrev, ?_, ?_, ?_, ?_⟩
  · rw [hfwd, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.one_lt_exp_iff.mpr hpi2_pos).ne'
  · rw [hfwd, hrev, ← Complex.ofReal_exp, ← Complex.ofReal_exp, RCLike.star_def,
      Complex.conj_ofReal]
    intro heq
    exact (Real.exp_lt_exp.mpr (by linarith)).ne (Complex.ofReal_injective heq)
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rw [hfwd, hrev, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]

/-! ### Item 2: Non-Diagonal `T` in `{r}_{VT}` (`main.tex:194–195, 433–434, 531–541`) -/

/-- On the MUC matrix `T = !![5, 1; 1, 2]` of Figure 1 (`main.tex:86`) with `V = 1`,
`j = ![5, 2] ∈ mucSet T`, and `r_n = ![4 / 5, 1 / 10] ∈ [0, 1)²`, the superlattice floor
`latFloor (V * intMatToReal T) (V *ᵥ j + r_n)` equals `![1, 0] ≠ 0 = intLatFloor T (latFloor V r)`,
so `V⁻¹ *ᵥ latRem (V * intMatToReal T) r ≠ j + V⁻¹ *ᵥ r_n` (`main.tex:194–195, 536`). -/
theorem errata_item2_nondiagonal_latFloor_and_latRem :
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![5, 1; 1, 2]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let j : Fin 2 → ℤ := ![5, 2]
    let r_n : Fin 2 → ℝ := ![4 / 5, 1 / 10]
    let r : Fin 2 → ℝ := V *ᵥ intVecToReal j + r_n
    0 < T.det ∧
      j ∈ mucSet T ∧
      (∀ a : Fin 2, r_n a ∈ Set.Ico (0 : ℝ) 1) ∧
      intLatFloor T (latFloor V r) = 0 ∧
      latFloor (V * intMatToReal T) r = ![1, 0] ∧
      latFloor (V * intMatToReal T) r ≠ intLatFloor T (latFloor V r) ∧
      V⁻¹ *ᵥ latRem (V * intMatToReal T) r ≠ intVecToReal j + V⁻¹ *ᵥ r_n := by
  intro T V j r_n r
  have hTdet : T.det = 9 := by simp [T, Matrix.det_fin_two]
  have hTinv : (intMatToReal T)⁻¹ = (1 / 9 : ℝ) • !![(2 : ℝ), -1; -1, 5] := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [T, intMatToReal_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hj_muc : intLatFloor T j = 0 := by
    rw [intLatFloor_def, latFloor_eq_zero_iff, hTinv]
    intro a; fin_cases a <;> simp [j, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hrn_Ico : ∀ a : Fin 2, r_n a ∈ Set.Ico (0 : ℝ) 1 := by
    intro a; fin_cases a <;> simp [r_n] <;> norm_num
  have hlatV_rn : latFloor V r_n = 0 :=
    (latFloor_eq_zero_iff V r_n).mpr fun a ↦ by simpa [V] using hrn_Ico a
  have hlatV_r : latFloor V r = j := by
    rw [show r = V *ᵥ intVecToReal j + r_n from rfl,
      latFloor_mulVec_add V (by simp [V]) j r_n, hlatV_rn, add_zero]
  have hiter0 : intLatFloor T (latFloor V r) = 0 := by rw [hlatV_r, hj_muc]
  have hVT : V * intMatToReal T = intMatToReal T := by simp [V]
  have hlatVT_r : latFloor (V * intMatToReal T) r = ![1, 0] := by
    rw [hVT]; ext a; rw [latFloor_apply, hTinv]
    fin_cases a <;>
      simp only [V, j, r_n, r, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, intVecToReal_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] <;>
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hne_floor : latFloor (V * intMatToReal T) r ≠ intLatFloor T (latFloor V r) := by
    rw [hlatVT_r, hiter0]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have hne_rem : V⁻¹ *ᵥ latRem (V * intMatToReal T) r ≠ intVecToReal j + V⁻¹ *ᵥ r_n := by
    rw [latRem_def, hlatVT_r, hVT]; intro h
    have h0 := congr_fun h 0
    simp only [V, T, j, r_n, r, inv_one, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
      intVecToReal_apply, intMatToReal_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at h0
    norm_num at h0
  exact ⟨by omega, mem_mucSet_iff.mpr hj_muc, hrn_Ico, hiter0, hlatVT_r, hne_floor, hne_rem⟩

/-! ### Item 3: Singular `A` (`main.tex:119`) and Intra-Cell `Δ_m = 0` (`main.tex:438, 576–578`) -/

/-- For singular Landau matrix `A = !![0, 0; 1, 0]` (`A 1 0 - A 0 1 = 1`, `A.det = 0`) and `T = 1`,
the set `S = {![1, 0], ![0, 1], ![√2, 0]}` satisfies `∀ R ∈ S, Tᵀ Aᵀ R ∈ ℤ²` even though
`zRank S = 3 > 2` (`main.tex:110, 119`). -/
theorem errata_item3a_singular_linear_commensurable_rank_three :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let T : Matrix (Fin 2) (Fin 2) ℤ := 1
    let S : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![Real.sqrt 2, 0]}
    A 1 0 - A 0 1 = 1 ∧
      0 < T.det ∧
      zRank S = 3 ∧
      ∀ R ∈ S, ∀ i : Fin 2, ∃ z : ℤ, (((intMatToReal T)ᵀ * Aᵀ) *ᵥ R) i = z := by
  intro A T S
  have hrank : zRank S = 3 := by
    rw [zRank_def, zSpan_def]
    let g : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1], ![Real.sqrt 2, 0]]
    have hrange : Set.range g = S := by
      ext v; constructor
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp [g, S]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    let φ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℝ) := Fintype.linearCombination ℤ g
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hc0 : (c 0 : ℝ) + (c 2 : ℝ) * Real.sqrt 2 = 0 := by
        simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_three, g] using congr_fun hc 0
      have hc1 : c 1 = 0 := by
        simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_three, g] using congr_fun hc 1
      have h2 : c 2 = 0 := by
        by_contra hne
        have hrat : Real.sqrt 2 = (-c 0 : ℤ) / (c 2 : ℤ) := by
          rw [eq_div_iff (Int.cast_ne_zero.mpr hne)]; push_cast; linarith
        exact irrational_sqrt_two.ne_rational (-c 0) (c 2) hrat
      have h0 : c 0 = 0 := by simpa [h2] using hc0
      ext k; fin_cases k <;> assumption
    rw [← hrange, ← Fintype.range_linearCombination ℤ g, LinearMap.finrank_range_of_inj hφ_inj]
    simp
  refine ⟨by simp [A], by simp [T], hrank, ?_⟩
  intro R hR i
  have hTreal : (intMatToReal T)ᵀ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [T, intMatToReal_apply]
  rw [hTreal, Matrix.one_mul]
  rcases hR with rfl | rfl | rfl
  · exact ⟨0, by fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · fin_cases i
    · exact ⟨1, by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨0, by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨0, by fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- Disconnected 3-atom crystal whose intra-cell bonds (`Δ_m = 0`) have relative displacements
`![1, 0]` and `![0, 1]`, spanning `ℤ²` inside `hopSet` while never crossing unit cells
(`main.tex:78, 438, 576–578`). -/
def disconnectedIntraCellCrystal : TightBindingCrystal where
  N_atom := 3
  N_hop := 2
  V := 1
  hV := by simp
  atomPos n := if n = 0 then ![0, 0] else if n = 1 then ![1, 0] else ![0, 1]
  bonds m := if m = 0 then ⟨0, 1, 0, 1⟩ else ⟨0, 2, 0, 1⟩

/-- On `disconnectedIntraCellCrystal` with `T = 1` and `A = !![0, 0; 1 / 2, 0]`, both `![1, 0]` and
`![0, 1]` belong to `hopSet`, and for every `j ∈ mucSet T` and bond `m` the MUC shift
`⌊j + Δ_m⌋_T` vanishes so the momentum shift lies in the reciprocal lattice, even though
`((Tᵀ A T) 1 0) = 1 / 2 ∉ ℤ` (`main.tex:438, 576–578`). -/
theorem errata_item3b_intracell_nonlinear_commensurable_without_int_TAT :
    let C := disconnectedIntraCellCrystal
    let T : Matrix (Fin 2) (Fin 2) ℤ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (1 / 2 : ℝ), 0]
    (![1, 0] : Fin 2 → ℝ) ∈ C.hopSet ∧
      (![0, 1] : Fin 2 → ℝ) ∈ C.hopSet ∧
      ¬ C.hopGraph.Connected ∧
      (∀ j ∈ mucSet T, ∀ m : Fin C.N_hop,
        (2 * Real.pi) • (((C.Vᵀ)⁻¹ * Aᵀ * intMatToReal T) *ᵥ
          intVecToReal (intLatFloor T (j + (C.bonds m).delta))) ∈
          Set.range (fun u : Fin 2 → ℤ ↦ recipMatrix C.V T *ᵥ intVecToReal u)) ∧
      ¬ ∃ z : ℤ, ((intMatToReal T)ᵀ * A * intMatToReal T) 1 0 = z := by
  intro C T A
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ C.hopSet := by
    rw [TightBindingCrystal.hopSet_def]
    refine ⟨⟨0, by simp [C, disconnectedIntraCellCrystal]⟩, ?_⟩
    rw [TightBindingCrystal.hopDisp_def]
    ext a; fin_cases a <;> simp [C, disconnectedIntraCellCrystal]
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ C.hopSet := by
    rw [TightBindingCrystal.hopSet_def]
    refine ⟨⟨1, by simp [C, disconnectedIntraCellCrystal]⟩, ?_⟩
    rw [TightBindingCrystal.hopDisp_def]
    ext a; fin_cases a <;> simp [C, disconnectedIntraCellCrystal]
  have hdisconn : ¬ C.hopGraph.Connected := by
    intro hconn
    have hcell_eq : ∀ {x y : (Fin 2 → ℤ) × Fin C.N_atom},
        C.hopGraph.Walk x y → x.1 = y.1 := by
      intro x y p
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        have huv : u.1 = v.1 := by
          rcases (TightBindingCrystal.hopGraph_adj_iff C u v).mp hadj with
            ⟨_, ⟨m, _, _, hv⟩ | ⟨m, _, _, hu⟩⟩
          · have hd : (C.bonds m).delta = 0 := by
              rcases m with ⟨_ | _ | m, hm⟩ <;> simp [C, disconnectedIntraCellCrystal] at hm ⊢
            rw [hd, add_zero] at hv; exact hv.symm
          · have hd : (C.bonds m).delta = 0 := by
              rcases m with ⟨_ | _ | m, hm⟩ <;> simp [C, disconnectedIntraCellCrystal] at hm ⊢
            rw [hd, add_zero] at hu; exact hu
        exact huv.trans ih
    let n₀ : Fin C.N_atom := ⟨0, by simp [C, disconnectedIntraCellCrystal]⟩
    obtain ⟨p⟩ := hconn (0, n₀) (![1, 0], n₀)
    have h01_eq := congr_fun (hcell_eq p) 0
    simp at h01_eq
  have hshift : ∀ j ∈ mucSet T, ∀ m : Fin C.N_hop,
      (2 * Real.pi) • (((C.Vᵀ)⁻¹ * Aᵀ * intMatToReal T) *ᵥ
        intVecToReal (intLatFloor T (j + (C.bonds m).delta))) ∈
        Set.range (fun u : Fin 2 → ℤ ↦ recipMatrix C.V T *ᵥ intVecToReal u) := by
    intro j hj m
    have hj_floor : intLatFloor T j = 0 := mem_mucSet_iff.mp hj
    have hdelta0 : (C.bonds m).delta = 0 := by
      rcases m with ⟨_ | _ | m, hm⟩ <;> simp [C, disconnectedIntraCellCrystal] at hm ⊢
    rw [hdelta0, add_zero, hj_floor, intVecToReal_zero, Matrix.mulVec_zero, smul_zero]
    exact ⟨0, by simp⟩
  have hnot_int : ¬ ∃ z : ℤ, ((intMatToReal T)ᵀ * A * intMatToReal T) 1 0 = z := by
    rintro ⟨z, hz⟩
    have hTreal : intMatToReal T = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [T, intMatToReal_apply]
    rw [hTreal, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hz
    have hz' : (1 / 2 : ℝ) = (z : ℝ) := by simpa [A] using hz
    have h2 : 2 * z = 1 := by exact_mod_cast (show (2 : ℝ) * (z : ℝ) = 1 by linarith)
    omega
  exact ⟨h10, h01, hdisconn, hshift, hnot_int⟩

/-! ### Item 4: Rank-1 Sign Loss (`main.tex:740, 766`) and `GL₂(ℤ)` Orientation (`main.tex:754`) -/

/-- For rank-1 `Q = !![1 / 3, -1 / 3; 0, 0]`, `Q.primPart = !![1, -1; 0, 0]` has nonnegative column
GCDs `(1, 1)`, so plugging nonnegative column GCDs into `unitDetRowBasis 1 1 * !![3, 0; 0, 1]`
(`main.tex:740`) excludes `v = ![1, 1]` even though `Q *ᵥ v = 0 ∈ ℤ²` (`main.tex:740, 766`). -/
theorem errata_item4a_rank_one_unsigned_colGcd_mismatch :
    let Q : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 3 : ℚ), -1 / 3; 0, 0]
    let c₀ : ℤ := Int.gcd (Q.primPart 0 0) (Q.primPart 1 0)
    let c₁ : ℤ := Int.gcd (Q.primPart 0 1) (Q.primPart 1 1)
    let T_unsigned : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.unitDetRowBasis c₀ c₁ * !![(Q.ratGcd.den : ℤ), 0; 0, 1]
    let v : Fin 2 → ℤ := ![1, 1]
    Q ≠ 0 ∧
      Q.det = 0 ∧
      c₀ = 1 ∧
      c₁ = 1 ∧
      (∀ i : Fin 2, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z) ∧
      v ∉ Set.range (fun u : Fin 2 → ℤ ↦ T_unsigned *ᵥ u) ∧
      Set.range (fun u : Fin 2 → ℤ ↦ T_unsigned *ᵥ u) ≠
        {w : Fin 2 → ℤ | ∀ i : Fin 2, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ w)) i = z} := by
  intro Q c₀ c₁ T_unsigned v
  have hQ_ne : Q ≠ 0 := by
    intro h0; have := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 0) h0; norm_num [Q] at this
  have hQ_det : Q.det = 0 := by simp [Q, Matrix.det_fin_two]
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 0]
  have hP_gcd : P.intGcd = 1 := by
    refine Nat.dvd_one.mp ?_
    exact Int.natCast_dvd.mp (by simpa [P] using (Matrix.intGcd_dvd (M := P) 0 0))
  have hQ_smul : Q = (1 / 3 : ℚ) • P.map (Int.cast : ℤ → ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, P]
  have hQ_ratGcd : Q.ratGcd = 1 / 3 := by
    rw [hQ_smul]; exact Matrix.ratGcd_smul_prim_intMatrix hP_gcd (by norm_num)
  have hQ_prim : Q.primPart = P := by
    rw [hQ_smul]; exact Matrix.primPart_smul_prim_intMatrix hP_gcd (by norm_num)
  have hc₀ : c₀ = 1 := by simp [c₀, hQ_prim, P]
  have hc₁ : c₁ = 1 := by simp [c₁, hQ_prim, P]
  have hden : (Q.ratGcd.den : ℤ) = 3 := by rw [hQ_ratGcd]; norm_num
  have hv_mem : ∀ i : Fin 2, ∃ z : ℤ, (Q *ᵥ (Int.cast ∘ v)) i = z := by
    intro i; refine ⟨0, ?_⟩
    fin_cases i <;> norm_num [Q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_not_range : v ∉ Set.range (fun u : Fin 2 → ℤ ↦ T_unsigned *ᵥ u) := by
    rintro ⟨u, hu⟩
    dsimp only at hu
    have hsum : (T_unsigned *ᵥ u) 0 + (T_unsigned *ᵥ u) 1 =
        3 * ((Int.gcdA 1 1 + Int.gcdB 1 1) * u 0) := by
      simp [T_unsigned, hc₀, hc₁, hden, Matrix.unitDetRowBasis_def, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hu] at hsum
    simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    omega
  refine ⟨hQ_ne, hQ_det, hc₀, hc₁, hv_mem, hv_not_range, fun heq ↦ ?_⟩
  exact hv_not_range (heq.symm ▸ hv_mem)

/-- Without the positive-orientation condition `0 < T.det`, `T = !![-1, 0; 0, 1]` and `T₀ = 1` span
the exact same lattice `ℤ²` while no `M` with `M.det = 1` satisfies `T = T₀ * M`, and
`linearCongruenceBasis 1 0 (-2)` has negative determinant `-2` (`main.tex:676, 686, 754`). -/
theorem errata_item4b_unimodular_orientation_sign :
    let T₀ : Matrix (Fin 2) (Fin 2) ℤ := 1
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]
    Set.range (fun u : Fin 2 → ℤ ↦ T *ᵥ u) = Set.range (fun u : Fin 2 → ℤ ↦ T₀ *ᵥ u) ∧
      (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ T = T₀ * M) ∧
      (Matrix.linearCongruenceBasis 1 0 (-2)).det = -2 := by
  intro T₀ T
  refine ⟨?_, ?_, ?_⟩
  · refine (Matrix.range_mulVec_eq_iff_exists_unimodular T₀ T (by simp [T₀])).mpr ⟨T, ?_, ?_⟩
    · simp [T, Matrix.det_fin_two]
    · simp [T₀]
  · rintro ⟨M, hM1, hTM⟩
    have hdetT : T.det = -1 := by simp [T, Matrix.det_fin_two]
    rw [hTM, Matrix.det_mul, show T₀.det = 1 by simp [T₀], hM1, one_mul] at hdetT
    omega
  · rw [Matrix.det_linearCongruenceBasis]; norm_num

/-! ### Item 5: Boundary and Completeness Counterexamples (`main.tex:877–890`) -/

/-- At `a = -1, c = 1` (`gcd(a, c) = 1`), `[0, a)` is empty; and at `a = 0, b = 3, c = 2`
(`gcd(b, c) = 1`), `Int.coprimePart c a = 0` so every Bézout coefficient `u` solving
`c * u + (Int.coprimePart c a) * v = Int.gcd c (Int.coprimePart c a)` equals `1`, giving
`Int.gcd a (c * (1 + b * u) - b) = 5 ≠ 1` (`main.tex:880–887`). -/
theorem errata_item5a_zero_and_neg_modulus :
    Int.gcd (-1 : ℤ) 1 = 1 ∧
      Finset.Ico (0 : ℤ) (-1) = ∅ ∧
      Int.gcd (3 : ℤ) 2 = 1 ∧
      Int.coprimePart 2 0 = 0 ∧
      ∀ u v : ℤ, 2 * u + (Int.coprimePart 2 0 : ℤ) * v =
          (Int.gcd 2 (Int.coprimePart 2 0) : ℤ) →
        Int.gcd 0 (2 * (1 + 3 * u) - 3) = 5 := by
  refine ⟨by decide, by simp, by decide, by simp, fun u v huv ↦ ?_⟩
  simp only [Int.coprimePart_zero_right, Nat.cast_zero, zero_mul, add_zero] at huv
  have hg : (Int.gcd 2 0 : ℤ) = 2 := by decide
  rw [hg] at huv
  have hu1 : u = 1 := by omega
  subst hu1; decide

/-- At `a = 5, b = 1, c = 2` (`gcd(b, c) = 1`, `Int.coprimePart 2 5 = 5`), `x = 0` satisfies
`Int.gcd 5 (2 * 0 - 1) = 1`, yet `1 + b * u ≠ 0` for every Bézout coefficient `u` of `(2, 5)`
(`2 * u + 5 * v = 1`, i.e., `u = 3 + 5 * n`), refuting completeness (`main.tex:889, 905`). -/
theorem errata_item5b_coprime_progression_incompleteness :
    Int.gcd (1 : ℤ) 2 = 1 ∧
      Int.coprimePart 2 5 = 5 ∧
      Int.gcd (5 : ℤ) (2 * 0 - 1) = 1 ∧
      ∀ u v : ℤ, 2 * u + (Int.coprimePart 2 5 : ℤ) * v = 1 → 1 + 1 * u ≠ 0 := by
  have hcp : Int.coprimePart 2 5 = 5 := by
    have hdvd5 : 5 ∣ Nat.coprimePart (2 : ℤ).natAbs (5 : ℤ).natAbs :=
      Nat.dvd_coprimePart (by decide) dvd_rfl (by decide)
    have hdvd_le : Nat.coprimePart (2 : ℤ).natAbs (5 : ℤ).natAbs ≤ 5 :=
      Nat.le_of_dvd (by decide) (Nat.coprimePart_dvd (by decide))
    have hge : 5 ≤ Nat.coprimePart (2 : ℤ).natAbs (5 : ℤ).natAbs :=
      Nat.le_of_dvd (Nat.coprimePart_pos (by decide)) hdvd5
    rw [Int.coprimePart_def]; omega
  refine ⟨by decide, hcp, by decide, fun u v huv h0 ↦ ?_⟩
  rw [hcp] at huv; omega

/-! ### Item 6: Insufficiency of `(k, b, c) = 1` and Completeness (`main.tex:944–963`) -/

/-- At `a = 2, b = 1, c = 2, k = 2`, both `gcd(a, b, c) = 1` and `gcd(k, b, c) = 1` hold
(`main.tex:945, 960`), yet for `y = a * k = 4` and every `x : ℤ` with `Int.gcd x y = 1`,
`Int.gcd (a * x + b * y) (c * y) = 2 ≠ 4 = (a * c).natAbs` (`main.tex:956–960`). -/
theorem errata_item6a_weaker_gcd_k_b_c_fails :
    let a : ℤ := 2
    let b : ℤ := 1
    let c : ℤ := 2
    let k : ℤ := 2
    let y : ℤ := a * k
    Int.gcd (Int.gcd a b : ℤ) c = 1 ∧
      Int.gcd (Int.gcd k b : ℤ) c = 1 ∧
      (a * c).natAbs = 4 ∧
      ∀ x : ℤ, Int.gcd x y = 1 → Int.gcd (a * x + b * y) (c * y) = 2 := by
  intro a b c k y
  refine ⟨by decide, by decide, by decide, fun x hx ↦ ?_⟩
  have hx_not_even : ¬ (2 : ℤ) ∣ x := by
    rintro ⟨m, rfl⟩
    have h2 : 2 ∣ Int.gcd (2 * m) y :=
      Nat.dvd_gcd (by rw [Int.natAbs_mul]; exact dvd_mul_right 2 m.natAbs) (by decide)
    rw [hx] at h2; omega
  have hx_odd : ∃ m : ℤ, x = 2 * m + 1 := by
    refine ⟨x / 2, ?_⟩
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h0 | h1
    · exact False.elim (hx_not_even (Int.dvd_of_emod_eq_zero h0))
    · omega
  obtain ⟨m, rfl⟩ := hx_odd
  have h1 : a * (2 * m + 1) + b * y = 2 * (2 * m + 3) := by dsimp [a, b, y, k]; ring
  have h2 : c * y = (2 : ℤ) * 4 := rfl
  rw [h1, h2]
  have hcop : Nat.gcd (2 * m + 3).natAbs 4 = 1 := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp4 ↦ ?_
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
    have hpeq : p = 2 := (Nat.le_of_dvd (by decide) hp2).antisymm hp.two_le
    subst hpeq
    have hdvd_int : (2 : ℤ) ∣ 2 * m + 3 := Int.natCast_dvd.mpr hp1
    omega
  change Nat.gcd ((2 : ℤ) * (2 * m + 3)).natAbs ((2 : ℤ) * 4).natAbs = 2
  rw [Int.natAbs_mul, Int.natAbs_mul]
  change Nat.gcd (2 * (2 * m + 3).natAbs) (2 * 4) = 2
  rw [Nat.gcd_mul_left, hcop, mul_one]

/-- At `a = 5, b = 1, c = 2`, `(x, y) = (1, 5)` satisfies `Int.gcd x y = 1` and
`Int.gcd (a * x + b * y) (c * y) = 10 = (a * c).natAbs`, yet no `k, u, v : ℤ` with `a * k = y` and
`2 * u + (Int.coprimePart 2 (a * k)) * v = 1` produce `c * (1 + b * k * u) - b * k = x`
(`main.tex:958–962`). -/
theorem errata_item6b_bilinear_gcd_incompleteness :
    let a : ℤ := 5
    let b : ℤ := 1
    let c : ℤ := 2
    let x : ℤ := 1
    let y : ℤ := 5
    Int.gcd (Int.gcd a b : ℤ) c = 1 ∧
      Int.gcd x y = 1 ∧
      Int.gcd (a * x + b * y) (c * y) = (a * c).natAbs ∧
      ¬ ∃ k u v : ℤ, a * k = y ∧
          2 * u + (Int.coprimePart 2 (a * k) : ℤ) * v = 1 ∧
          c * (1 + b * k * u) - b * k = x := by
  intro a b c x y
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨k, u, v, hk, huv, hx_eq⟩
  have hk1 : k = 1 := by dsimp [a, y] at hk; omega
  subst hk1
  have hcp : Int.coprimePart 2 (a * 1) = 5 := by
    simpa [a] using errata_item5b_coprime_progression_incompleteness.2.1
  rw [hcp] at huv; dsimp [b, c, x] at hx_eq; omega

/-! ### Item 7: Degeneration of Explicit `(A, T)` Formula at `D = 0` (`main.tex:1016–1028`) -/

/-- At `D = 0` and `Φ = 1`, `D.primPart = 0` gives `D̃₁₁ = 0` and `δ = 0`, so the explicit formula
(`main.tex:1016–1027`) evaluates to `A = 0` and `T = 0`, violating both `A 1 0 - A 0 1 = Φ` and
`0 < T.det`. -/
theorem errata_item7_zero_matrixD_formula_degenerate :
    let D : Matrix (Fin 2) (Fin 2) ℚ := 0
    let Φ : ℚ := 1
    let d₁₁ : ℤ := D.primPart 0 0
    let d₂₁ : ℤ := D.primPart 1 0
    let d₂₂ : ℤ := D.primPart 1 1
    let g : ℤ := Int.gcd d₂₁ d₂₂
    let δ : ℤ := d₂₂ * (1 + (d₂₁ / g) *
      Int.gcdA (d₂₂ / g) (Int.coprimePart (d₂₂ / g) d₁₁)) - d₂₁
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      Φ • !![(δ : ℚ) * Int.gcdA d₁₁ δ, -(δ : ℚ) * Int.gcdB d₁₁ δ;
        (d₁₁ : ℚ) * Int.gcdA d₁₁ δ, -(d₁₁ : ℚ) * Int.gcdB d₁₁ δ]
    let q_bound : ℤ := (Φ * (D.primPart.det : ℚ) * D.ratGcd).den
    let T : Matrix (Fin 2) (Fin 2) ℤ :=
      !![d₁₁, Int.gcdB d₁₁ δ; -δ, Int.gcdA d₁₁ δ] * !![q_bound, 0; 0, 1]
    δ = 0 ∧ A = 0 ∧ A 1 0 - A 0 1 ≠ Φ ∧ T.det = 0 := by
  intro D Φ d₁₁ d₂₁ d₂₂ g δ A q_bound T
  have hd₁₁ : d₁₁ = 0 := by simp [d₁₁, D]
  have hd₂₁ : d₂₁ = 0 := by simp [d₂₁, D]
  have hd₂₂ : d₂₂ = 0 := by simp [d₂₂, D]
  have hδ : δ = 0 := by simp [δ, hd₂₁, hd₂₂]
  have hA : A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, hd₁₁, hδ]
  have hTdet : T.det = 0 := by simp [T, hd₁₁, hδ, Matrix.det_fin_two]
  exact ⟨hδ, hA, by rw [hA]; simp [Φ], hTdet⟩

end Papers.arxiv_2410_11909
