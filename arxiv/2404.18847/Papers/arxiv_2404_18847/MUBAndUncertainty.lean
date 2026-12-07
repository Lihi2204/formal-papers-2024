module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_18847.CyclicBounds
public import Papers.arxiv_2404_18847.Defs
public import Papers.arxiv_2404_18847.WelchBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Design Cardinality Bounds, MUB Characterization, and Entropic Uncertainty

This module formalizes the cardinality and basis-count lower bounds for $2$-designs, the
Bloch-hypersphere equivalence between $d + 1$ mutually unbiased bases and projective $2$-designs,
and the Sussman–Wootters average Rényi-$2$ entropic uncertainty relation for cyclic $2$-designs
from `arXiv:2404.18847v4`:

1. **Simplex $2$-design cardinality lower bound**: `simplexDesign_two_card_ge` proves $d \le |s|$
   for every simplex $2$-design $s$ in $\Delta_d$.
2. **Cyclic $2$-design basis count lower bound**: `isCyclicDesign_two_dim_le` proves $d \le k$
   for every cyclic $2$-design in dimension $d \ge 2$.
3. **Bloch-hypersphere MUB characterization** (Proposition 22):
   `isComplexProjectiveDesign_two_bases_iff_isMUB` and `isCyclicDesign_two_eq_dim_iff_isCyclicMUB`.
4. **Average Rényi-$2$ entropic uncertainty relation** (Proposition 23, Eq. (19)):
   `renyiTwoEntropy`, `avgRenyiTwoEntropy`, `sussman_wootters_avgRenyiTwoEntropy_ge`,
   `avgRenyiTwoEntropy_eq_of_eigenvector`, and
   `exists_cyclicDesign_two_three_avgRenyiTwoEntropy_lt`.

## Main declarations

In `Papers.arxiv_2404_18847`:
- `simplexDesign_two_card_ge`, `isCyclicDesign_two_dim_le`.
- `isComplexProjectiveDesign_two_bases_iff_isMUB`, `isCyclicDesign_two_eq_dim_iff_isCyclicMUB`.
- `renyiTwoEntropy`, `avgRenyiTwoEntropy`, `sussman_wootters_avgRenyiTwoEntropy_ge`,
  `avgRenyiTwoEntropy_eq_of_eigenvector`, `exists_cyclicDesign_two_three_avgRenyiTwoEntropy_lt`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2404.18847v4`), Section 2
(`k \ge d` and cyclic MUB saturation), Section 3.1 (`simplex 2-design` $N \ge d$ bound,
Proposition 22 `\label{prop2d_d+1}`, and Proposition 23 Eq. (19) `\label{ARE}`).

## Formalization Notes

- In Section 3.1, Eq. (19) states the average Rényi-$2$ uncertainty lower bound
  as $\log_2(k + 1) - 1$ for a cyclic $t$-design with $k + 1$ bases, whereas the Sussman–Wootters
  bound is $\log_2(d + 1) - 1$ in terms of the Hilbert-space dimension $d$ (matching
  $\log_2(k + 1) - 1$ when $k = d$, i.e., for cyclic MUBs, and requiring $t \ge 2$).
  `sussman_wootters_avgRenyiTwoEntropy_ge` and `avgRenyiTwoEntropy_eq_of_eigenvector` establish
  the corrected bound $\log_2(d + 1) - 1$, and
  `exists_cyclicDesign_two_three_avgRenyiTwoEntropy_lt` provides an explicit $d = 2, k = 3$
  cyclic $2$-design (and $3$-design) eigenvector whose average Rényi-$2$ entropy is strictly less
  than $\log_2(3 + 1) - 1$.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma inner_eq_sum_star_m {d : ℕ} (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪φ, ψ⟫_ℂ = ∑ α : Fin d, star (φ α) * ψ α := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma one_le_dim_of_design_m {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : IsComplexProjectiveDesign d t s ψ) : 1 ≤ d := by
  have hψ' := (isComplexProjectiveDesign_iff d t s ψ).mp hψ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨i, hi⟩ := hψ'.1
    have h1 := hψ'.2.1 i hi
    have h0 : ψ i = 0 := by ext α; exact Fin.elim0 α
    rw [h0, norm_zero] at h1
    exact absurd h1 zero_ne_one
  · exact hd

private lemma choose_succ_two_real (d : ℕ) :
    (Nat.choose (d + 1) 2 : ℝ) = ((d : ℝ) + 1) * (d : ℝ) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

/-! ### 1. Simplex $2$-Design Cardinality Lower Bound -/

section SimplexCardinalityBound

private lemma prod_pow_pi_single_one_add {d : ℕ} {α β : Fin d} (hαβ : α ≠ β) (x : Fin d → ℝ) :
    (∏ γ : Fin d, x γ ^ ((Pi.single α 1 + Pi.single β 1 : Fin d → ℕ) γ)) = x α * x β := by
  let f : Fin d → ℝ := fun γ ↦ x γ ^ ((Pi.single α 1 + Pi.single β 1 : Fin d → ℕ) γ)
  have h1 : (∏ γ : Fin d, f γ) = f α * ∏ γ ∈ Finset.univ.erase α, f γ :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ α)).symm
  have hβ_mem : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩
  have h2 : (∏ γ ∈ Finset.univ.erase α, f γ) =
      f β * ∏ γ ∈ (Finset.univ.erase α).erase β, f γ :=
    (Finset.mul_prod_erase (Finset.univ.erase α) f hβ_mem).symm
  have hrest : (∏ γ ∈ (Finset.univ.erase α).erase β, f γ) = 1 := by
    refine Finset.prod_eq_one fun γ hγ ↦ ?_
    have hγβ : γ ≠ β := (Finset.mem_erase.mp hγ).1
    have hγα : γ ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
    simp [f, hγα, hγβ]
  have hfα : f α = x α := by simp [f, hαβ]
  have hfβ : f β = x β := by simp [f, hαβ.symm]
  rw [h1, h2, hrest, mul_one, hfα, hfβ]

private lemma simplexMonomialExpectation_pair_off_diag {d : ℕ} (hd : 1 ≤ d)
    {α β : Fin d} (hαβ : α ≠ β) :
    simplexMonomialExpectation d (Pi.single α 1 + Pi.single β 1) =
      1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  rw [simplexMonomialExpectation_def]
  have hsum : (∑ γ : Fin d, (Pi.single α 1 + Pi.single β 1 : Fin d → ℕ) γ) = 2 := by
    simp [Finset.sum_add_distrib]
  have hfac_prod :
      (∏ γ : Fin d, (Nat.factorial ((Pi.single α 1 + Pi.single β 1 : Fin d → ℕ) γ) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun γ _ ↦ ?_
    by_cases hγα : γ = α
    · simp [hγα, hαβ]
    · by_cases hγβ : γ = β
      · simp [hγβ, hαβ.symm]
      · simp [hγα, hγβ]
  have hsub1 : d - 1 + 2 = d + 1 := by omega
  have hsub2 : d - 1 + 1 = d := by omega
  have hfac : Nat.factorial (d + 1) = (d + 1) * (d * Nat.factorial (d - 1)) := by
    rw [Nat.factorial_succ]
    congr 1
    conv_lhs => rw [← hsub2]
    rw [Nat.factorial_succ, hsub2]
  rw [hsum, hfac_prod, mul_one, hsub1, hfac]
  push_cast
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  field_simp [hd_ne, hd1_ne, hfac_ne]

/-- **Simplex $2$-design cardinality lower bound** (`Section 3.1` of `arXiv:2404.18847v4`):
every simplex $2$-design in $\Delta_d$ has at least $d$ points. -/
theorem simplexDesign_two_card_ge {d : ℕ} {ι : Type*} {s : Finset ι} {p : ι → Fin d → ℝ}
    (hp : IsSimplexDesign d 2 s p) : d ≤ s.card := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Nat.zero_le _
  have hd : 1 ≤ d := hd_pos
  have hp' := (isSimplexDesign_iff_monomials d 2 s p).mp hp
  let G : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun α β ↦ (1 / (s.card : ℝ)) * ∑ i ∈ s, p i α * p i β
  have hG_entry : ∀ α β : Fin d,
      G α β = ((if α = β then (1 : ℝ) else 0) + 1) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    intro α β
    by_cases hαβ : α = β
    · subst hαβ
      have hκ := hp'.2.2 (Pi.single α 2) (by simp)
      have hprod : ∀ i ∈ s, (∏ γ : Fin d, p i γ ^ (Pi.single α 2 : Fin d → ℕ) γ) =
          p i α * p i α := fun i _ ↦ by
        rw [Finset.prod_eq_single α]
        · simp [sq]
        · intro γ _ hγ
          simp [hγ]
        · intro hmem
          exact absurd (Finset.mem_univ α) hmem
      rw [Finset.sum_congr rfl hprod, simplexMonomialExpectation_single_two α] at hκ
      simp only [G, Matrix.of_apply, ↓reduceIte]
      rw [hκ]
      ring
    · have hκ := hp'.2.2 (Pi.single α 1 + Pi.single β 1) (by
        simp [Finset.sum_add_distrib])
      have hprod : ∀ i ∈ s,
          (∏ γ : Fin d, p i γ ^ (Pi.single α 1 + Pi.single β 1 : Fin d → ℕ) γ) =
            p i α * p i β := fun i _ ↦ prod_pow_pi_single_one_add hαβ (p i)
      rw [Finset.sum_congr rfl hprod, simplexMonomialExpectation_pair_off_diag hd hαβ] at hκ
      simp only [G, Matrix.of_apply, hαβ, ↓reduceIte, zero_add]
      exact hκ
  have hG_inj : Function.Injective G.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hmul0 : G *ᵥ v = 0 := hv
    have hdot : dotProduct v (G *ᵥ v) = 0 := by rw [hmul0, dotProduct_zero]
    have hquad : dotProduct v (G *ᵥ v) =
        ((∑ α : Fin d, v α ^ 2) + (∑ α : Fin d, v α) ^ 2) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      simp only [dotProduct, Matrix.mulVec]
      have hrow : ∀ α : Fin d,
          v α * (∑ β : Fin d, G α β * v β) =
            (v α ^ 2 + v α * ∑ β : Fin d, v β) / ((d : ℝ) * ((d : ℝ) + 1)) := fun α ↦ by
        simp_rw [hG_entry, div_mul_eq_mul_div, ← Finset.sum_div, div_eq_mul_inv]
        rw [← mul_assoc, Finset.mul_sum]
        have hterm : ∀ β : Fin d,
            v α * (((if α = β then (1 : ℝ) else 0) + 1) * v β) =
              (if β = α then v α ^ 2 else 0) + v α * v β := fun β ↦ by
          by_cases h : α = β
          · subst h; simp; ring
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun α _ ↦ hrow α, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.sum_mul, sq]
    rw [hquad] at hdot
    have hden_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      positivity
    have hsum0 : (∑ α : Fin d, v α ^ 2) + (∑ α : Fin d, v α) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdot).resolve_right hden_pos.ne'
    have hsq0 : (∑ α : Fin d, v α ^ 2) = 0 := by
      have h1 : 0 ≤ ∑ α : Fin d, v α ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ (∑ α : Fin d, v α) ^ 2 := sq_nonneg _
      linarith
    ext α
    have hα : v α ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq0 α (Finset.mem_univ α)
    exact sq_eq_zero_iff.mp hα
  have hrange : LinearMap.range G.mulVecLin ≤ Submodule.span ℝ (s.image p : Set (Fin d → ℝ)) := by
    rintro _ ⟨v, rfl⟩
    have hvec : G.mulVecLin v =
        ∑ i ∈ s, ((1 / (s.card : ℝ)) * ∑ β : Fin d, p i β * v β) • p i := by
      ext α
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ β : Fin d, ((1 / (s.card : ℝ)) * ∑ i ∈ s, p i α * p i β) * v β
          = (1 / (s.card : ℝ)) * ∑ β : Fin d, ∑ i ∈ s, (p i α * p i β) * v β := by
            simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (1 / (s.card : ℝ)) * ∑ i ∈ s, ∑ β : Fin d, (p i α * p i β) * v β := by
            rw [Finset.sum_comm]
        _ = ∑ i ∈ s, (1 / (s.card : ℝ)) * ∑ β : Fin d, (p i β * v β) * p i α := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun β _ ↦ by ring
        _ = ∑ i ∈ s, ((1 / (s.card : ℝ)) * ∑ β : Fin d, p i β * v β) * p i α := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul, mul_assoc]
    rw [hvec]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hi)))
  have hle : Module.finrank ℝ (Fin d → ℝ) ≤
      Module.finrank ℝ (Submodule.span ℝ (s.image p : Set (Fin d → ℝ))) := by
    rw [(LinearEquiv.ofInjective G.mulVecLin hG_inj).finrank_eq]
    exact Submodule.finrank_mono hrange
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  exact hle.trans ((finrank_span_finset_le_card (s.image p)).trans Finset.card_image_le)

end SimplexCardinalityBound

/-! ### 2. Cyclic $2$-Design Basis Count Lower Bound -/

section CyclicBasisCountBound

private def permTwoEquiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun k := if k = 0 then 1 else Equiv.swap 0 1
  invFun σ := σ 0
  left_inv k := by fin_cases k <;> simp
  right_inv σ := by
    ext r
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases h0 with h | h
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        omega
      fin_cases r <;> simp [h, h1]
    · have h1 : σ 1 = 0 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        omega
      fin_cases r <;> simp [h, h1]

private lemma symSubspaceProj_two_apply (d : ℕ) (α δ β γ : Fin d) :
    symSubspaceProj d 2 ![α, δ] ![β, γ] =
      (1 / 2 : ℂ) * ((if α = β ∧ δ = γ then 1 else 0) + (if α = γ ∧ δ = β then 1 else 0)) := by
  rw [symSubspaceProj_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin 2), permMatrix d 2 σ ![α, δ] ![β, γ]) =
      permMatrix d 2 1 ![α, δ] ![β, γ] +
        permMatrix d 2 (Equiv.swap 0 1) ![α, δ] ![β, γ] := by
    rw [← Fintype.sum_equiv permTwoEquiv
      (fun k ↦ permMatrix d 2 (permTwoEquiv k) ![α, δ] ![β, γ])
      (fun σ ↦ permMatrix d 2 σ ![α, δ] ![β, γ]) (fun _ ↦ rfl), Fin.sum_univ_two]
    simp [permTwoEquiv]
  have h1 : permMatrix d 2 1 ![α, δ] ![β, γ] = if α = β ∧ δ = γ then 1 else 0 := by
    simp [permMatrix_apply, Fin.forall_fin_two]
  have h2 : permMatrix d 2 (Equiv.swap 0 1) ![α, δ] ![β, γ] =
      if α = γ ∧ δ = β then 1 else 0 := by
    simp [permMatrix_apply, Fin.forall_fin_two]
  rw [hsum, h1, h2]
  norm_num

private lemma sum_inner_toEuclideanLin_smul_stateProj {d : ℕ} (hd : 1 ≤ d) {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hψ : IsComplexProjectiveDesign d 2 s ψ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i ∈ s, ⟪ψ i, Matrix.toEuclideanLin X (ψ i)⟫_ℂ • stateProj (ψ i)) =
      ((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ) / 2) •
        (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X) := by
  have hψ' := (isComplexProjectiveDesign_iff d 2 s ψ).mp hψ
  have hs_ne : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hψ'.1.card_ne_zero
  have hdes : (∑ i ∈ s, tensorPowerProj 2 (ψ i)) =
      ((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ)) • symSubspaceProj d 2 := by
    have hmat := congrArg (fun M ↦ (s.card : ℂ) • M) hψ'.2.2
    rw [smul_smul, mul_one_div_cancel hs_ne, one_smul, smul_smul, mul_one_div,
      show d + 2 - 1 = d + 1 by omega] at hmat
    exact hmat
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, stateProj_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  have hinner : ∀ i ∈ s,
      ⟪ψ i, Matrix.toEuclideanLin X (ψ i)⟫_ℂ * (ψ i α * star (ψ i β)) =
        ∑ γ : Fin d, ∑ δ : Fin d, X γ δ * tensorPowerProj 2 (ψ i) ![α, δ] ![β, γ] := by
    intro i _
    rw [inner_eq_sum_star_m]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      tensorPowerProj_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_mul']
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hswap : ∀ γ : Fin d,
      (∑ i ∈ s, ∑ δ : Fin d, X γ δ * tensorPowerProj 2 (ψ i) ![α, δ] ![β, γ]) =
        ∑ δ : Fin d, X γ δ * ∑ i ∈ s, tensorPowerProj 2 (ψ i) ![α, δ] ![β, γ] := fun γ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ ↦ by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun γ _ ↦ hswap γ]
  have hentry : ∀ γ δ : Fin d,
      (∑ i ∈ s, tensorPowerProj 2 (ψ i) ![α, δ] ![β, γ]) =
        ((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ)) * symSubspaceProj d 2 ![α, δ] ![β, γ] := by
    intro γ δ
    have h := congrArg (fun M : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ ↦
      M ![α, δ] ![β, γ]) hdes
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  simp_rw [hentry, symSubspaceProj_two_apply]
  have hterm : ∀ γ δ : Fin d,
      X γ δ * (((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ)) *
        ((1 / 2 : ℂ) * ((if α = β ∧ δ = γ then 1 else 0) +
          (if α = γ ∧ δ = β then 1 else 0)))) =
        ((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ) / 2) *
          ((if α = β ∧ δ = γ then X γ δ else 0) + (if α = γ ∧ δ = β then X γ δ else 0)) := by
    intro γ δ
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : (∑ γ : Fin d, ∑ δ : Fin d, if α = β ∧ δ = γ then X γ δ else 0) =
      X.trace * if α = β then 1 else 0 := by
    by_cases hαβ : α = β
    · subst hαβ
      simp [Matrix.trace]
    · simp [hαβ]
  have h2 : (∑ γ : Fin d, ∑ δ : Fin d, if α = γ ∧ δ = β then X γ δ else 0) = X α β := by
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro δ _ hδ; simp [hδ]
      · intro hmem; exact absurd (Finset.mem_univ β) hmem
    · intro γ _ hγ
      exact Finset.sum_eq_zero fun δ _ ↦ by simp [Ne.symm hγ]
    · intro hmem
      exact absurd (Finset.mem_univ α) hmem
  rw [h1, h2]

private lemma span_stateProj_eq_top_of_design_two {d : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : IsComplexProjectiveDesign d 2 s ψ) :
    Submodule.span ℂ (s.image (fun i ↦ stateProj (ψ i)) : Set (Matrix (Fin d) (Fin d) ℂ)) = ⊤ := by
  have hd : 1 ≤ d := one_le_dim_of_design_m hψ
  have hψ' := (isComplexProjectiveDesign_iff d 2 s ψ).mp hψ
  have hc_ne : ((s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ) / 2) ≠ 0 := by
    have h1 : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hψ'.1.card_ne_zero
    have h2 : (Nat.choose (d + 1) 2 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact div_ne_zero (div_ne_zero h1 h2) (by norm_num)
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + 1 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    exact_mod_cast this.ne'
  rw [Submodule.eq_top_iff']
  intro Y
  let c : ℂ := (s.card : ℂ) / (Nat.choose (d + 1) 2 : ℂ) / 2
  let X : Matrix (Fin d) (Fin d) ℂ :=
    Y - (Y.trace / ((d : ℂ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have htrX : X.trace = Y.trace / ((d : ℂ) + 1) := by
    dsimp only [X]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hd1_ne]
    ring
  have hrec : X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + X = Y := by
    rw [htrX]
    dsimp only [X]
    abel
  have hsum := sum_inner_toEuclideanLin_smul_stateProj hd hψ X
  change (∑ i ∈ s, ⟪ψ i, Matrix.toEuclideanLin X (ψ i)⟫_ℂ • stateProj (ψ i)) = c • (X.trace • 1 + X)
    at hsum
  rw [hrec] at hsum
  have hY : Y = ∑ i ∈ s, (c⁻¹ * ⟪ψ i, Matrix.toEuclideanLin X (ψ i)⟫_ℂ) • stateProj (ψ i) := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ c⁻¹ • M) hsum
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, Finset.smul_sum] at h
    simp_rw [smul_smul] at h
    exact h.symm
  rw [hY]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))

/-- **Cyclic $2$-design basis count lower bound** (`Section 2` of `arXiv:2404.18847v4`):
any cyclic $2$-design of $k + 1$ bases in dimension $d \ge 2$ satisfies $d \le k$. -/
theorem isCyclicDesign_two_dim_le {d k : ℕ} (hd : 2 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsCyclicDesign d k 2 U) : d ≤ k := by
  classical
  have hU' := (isCyclicDesign_iff d k 2 U).mp hU
  have hd1 : 1 ≤ d := by omega
  let zeroFin : Fin d := ⟨0, hd1⟩
  let f : Fin (k + 1) × Fin d → Matrix (Fin d) (Fin d) ℂ :=
    fun p ↦ stateProj (cyclicMeasurementVectors d k U p)
  let rest : Finset (Fin (k + 1) × Fin d) := Finset.univ ×ˢ (Finset.univ.erase zeroFin)
  let T : Finset (Matrix (Fin d) (Fin d) ℂ) := insert 1 (rest.image f)
  have hmem_span : ∀ p : Fin (k + 1) × Fin d, f p ∈ Submodule.span ℂ (T : Set _) := by
    rintro ⟨j, β⟩
    by_cases hβ : β = zeroFin
    · subst hβ
      have hb : Orthonormal ℂ (fun γ : Fin d ↦ cyclicMeasurementVectors d k U (j, γ)) := by
        simpa only [cyclicMeasurementVectors_apply] using unitary_pow_col_orthonormal hU'.1 (j : ℕ)
      have hcomp := orthonormal_sum_stateProj_eq_one hb
      have hsplit : stateProj (cyclicMeasurementVectors d k U (j, zeroFin)) +
          ∑ γ ∈ Finset.univ.erase zeroFin, stateProj (cyclicMeasurementVectors d k U (j, γ)) =
          1 := by
        simpa [Finset.add_sum_erase Finset.univ
          (fun γ ↦ stateProj (cyclicMeasurementVectors d k U (j, γ)))
          (Finset.mem_univ zeroFin)] using hcomp
      have h0_eq : f (j, zeroFin) =
          1 - ∑ γ ∈ Finset.univ.erase zeroFin, f (j, γ) := by
        exact eq_sub_of_add_eq hsplit
      rw [h0_eq]
      refine Submodule.sub_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_insert_self 1 (rest.image f)))) (Submodule.sum_mem _ fun γ hγ ↦ ?_)
      refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨Finset.mem_univ j, hγ⟩)
    · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_image_of_mem f
        (Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩⟩)
  have hspan_top : Submodule.span ℂ (T : Set (Matrix (Fin d) (Fin d) ℂ)) = ⊤ := by
    refine top_unique ?_
    rw [← span_stateProj_eq_top_of_design_two hU'.2]
    refine Submodule.span_le.mpr ?_
    intro M hM
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hM) with ⟨p, _, rfl⟩
    exact hmem_span p
  have hfin : d * d ≤ T.card := by
    have hmat_rank : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d * d := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have htop_rank : Module.finrank ℂ (Submodule.span ℂ (T : Set (Matrix (Fin d) (Fin d) ℂ))) =
        d * d := by
      rw [hspan_top, finrank_top, hmat_rank]
    rw [← htop_rank]
    exact finrank_span_finset_le_card T
  have hcard : T.card ≤ 1 + (k + 1) * (d - 1) := by
    calc T.card ≤ (rest.image f).card + 1 := Finset.card_insert_le _ _
      _ ≤ rest.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + (k + 1) * (d - 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_univ, Fintype.card_fin,
          add_comm]
  have hbound : d * d ≤ 1 + (k + 1) * (d - 1) := hfin.trans hcard
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hbound
  nlinarith

end CyclicBasisCountBound

/-! ### 3. Bloch-Hypersphere Characterization of $d + 1$ MUBs (Proposition 22) -/

section MUBCharacterization

private lemma sum_sq_sub_inv_dim {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ}
    (hx : ∑ β : Fin d, x β = 1) :
    (∑ β : Fin d, (x β - 1 / (d : ℝ)) ^ 2) = (∑ β : Fin d, (x β) ^ 2) - 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ β : Fin d,
      (x β - 1 / (d : ℝ)) ^ 2 = (x β) ^ 2 - (2 / (d : ℝ)) * x β + (1 / (d : ℝ)) ^ 2 :=
    fun β ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Proposition 22** (`\label{prop2d_d+1}` of `arXiv:2404.18847v4`): for $d \ge 1$, a family of
$d + 1$ orthonormal bases in $\mathbb{C}^d$ forms a complex projective $2$-design if and only if
the bases are mutually unbiased (`IsMUB`). -/
theorem isComplexProjectiveDesign_two_bases_iff_isMUB {d : ℕ} (hd : 1 ≤ d)
    (B : Fin (d + 1) → Fin d → EuclideanSpace ℂ (Fin d))
    (hB : ∀ i, Orthonormal ℂ (B i)) :
    IsComplexProjectiveDesign d 2 Finset.univ (fun p : Fin (d + 1) × Fin d ↦ B p.1 p.2) ↔
      IsMUB B := by
  have hnorm : ∀ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin d)), ‖B p.1 p.2‖ = 1 :=
    fun p _ ↦ (hB p.1).norm_eq_one p.2
  have hne : (Finset.univ : Finset (Fin (d + 1) × Fin d)).Nonempty :=
    ⟨⟨0, ⟨0, hd⟩⟩, Finset.mem_univ _⟩
  rw [isComplexProjectiveDesign_iff_welchBound_eq hd hne hnorm, framePotential_def, welchBound_def,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreord : ∀ i : Fin (d + 1),
      (∑ α : Fin d, ∑ i' : Fin (d + 1), ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2)) =
      ∑ i' : Fin (d + 1), ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) := fun i ↦ by
    rw [Finset.sum_comm]
  simp_rw [hreord]
  have hdiag : ∀ i : Fin (d + 1),
      (∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i β⟫_ℂ‖ ^ (2 * 2)) = (d : ℝ) := fun i ↦ by
    simp_rw [show ∀ α β : Fin d, ‖⟪B i α, B i β⟫_ℂ‖ ^ (2 * 2) = if α = β then 1 else 0 from
      fun α β ↦ by rw [orthonormal_iff_ite.mp (hB i) α β]; split_ifs <;> norm_num]
    simp
  have hsplit : (∑ i : Fin (d + 1), ∑ i' : Fin (d + 1), ∑ α : Fin d, ∑ β : Fin d,
      ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2)) =
      ((d : ℝ) + 1) * (d : ℝ) +
        ∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
          if i ≠ i' then ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) else 0 := by
    have hrow : ∀ i : Fin (d + 1),
        (∑ i' : Fin (d + 1), ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2)) =
        (d : ℝ) + ∑ i' : Fin (d + 1),
          if i ≠ i' then ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) else 0 := by
      intro i
      have hterm : ∀ i' : Fin (d + 1),
          (∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2)) =
          (if i' = i then (d : ℝ) else 0) +
            (if i ≠ i' then ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) else 0) := by
        intro i'
        by_cases h : i' = i
        · subst h; simp [hdiag i']
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl fun i' _ ↦ hterm i', Finset.sum_add_distrib]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsplit, show d + 2 - 1 = d + 1 by omega, choose_succ_two_real]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hparseval : ∀ (i i' : Fin (d + 1)) (α : Fin d),
      (∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ 2) = 1 := fun i i' α ↦ by
    simpa only [decohereState_apply] using
      (decohereState_isProbDist (hB i') ((hB i).norm_eq_one α)).sum_eq_one
  have hexcess : ∀ (i i' : Fin (d + 1)) (α : Fin d),
      (∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2)) =
      1 / (d : ℝ) + ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2 := fun i i' α ↦ by
    have h := sum_sq_sub_inv_dim hd (hparseval i i' α)
    have hpow : ∀ β : Fin d,
        ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) = (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2) ^ 2 := fun β ↦ by ring
    simp_rw [hpow]
    linarith
  have hsum_excess :
      (∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
        if i ≠ i' then ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) else 0) =
      ((d : ℝ) + 1) * (d : ℝ) +
        ∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
          if i ≠ i' then
            ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
          else 0 := by
    have hrow_cnt : ∀ i : Fin (d + 1),
        (∑ i' : Fin (d + 1), if i ≠ i' then (1 : ℝ) else 0) = (d : ℝ) := fun i ↦ by
      have hsingle : (∑ i' : Fin (d + 1), if i' = i then (1 : ℝ) else 0) = 1 := by simp
      have htot : (∑ i' : Fin (d + 1), ((if i ≠ i' then (1 : ℝ) else 0) +
          (if i' = i then (1 : ℝ) else 0))) = (d : ℝ) + 1 := by
        have h1 : ∀ i' : Fin (d + 1),
            (if i ≠ i' then (1 : ℝ) else 0) + (if i' = i then (1 : ℝ) else 0) = 1 := fun i' ↦ by
          by_cases h : i' = i
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl fun i' _ ↦ h1 i', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      rw [Finset.sum_add_distrib, hsingle] at htot
      linarith
    have hinner : ∀ i i' : Fin (d + 1),
        (if i ≠ i' then ∑ α : Fin d, ∑ β : Fin d, ‖⟪B i α, B i' β⟫_ℂ‖ ^ (2 * 2) else 0) =
        (if i ≠ i' then (1 : ℝ) else 0) +
          (if i ≠ i' then
            ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
          else 0) := fun i i' ↦ by
      by_cases h : i ≠ i'
      · simp_rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), hexcess i i',
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [mul_one_div_cancel hd_ne]
      · simp [h]
    simp_rw [hinner, Finset.sum_add_distrib, hrow_cnt, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum_excess]
  constructor
  · intro hfp
    push_cast at hfp
    have hzero : (∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
        if i ≠ i' then
          ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
        else 0) = 0 := by
      have hmul := congrArg (fun x : ℝ ↦ (((d : ℝ) + 1) * (d : ℝ)) ^ 2 * x) hfp
      have hlhs : (((d : ℝ) + 1) * (d : ℝ)) ^ 2 *
          (1 / (((d : ℝ) + 1) * (d : ℝ)) ^ 2 *
            (((d : ℝ) + 1) * (d : ℝ) + (((d : ℝ) + 1) * (d : ℝ) +
              ∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
                if i ≠ i' then
                  ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
                else 0))) =
          ((d : ℝ) + 1) * (d : ℝ) + (((d : ℝ) + 1) * (d : ℝ) +
            ∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
              if i ≠ i' then
                ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
              else 0) := by field_simp
      have hrhs : (((d : ℝ) + 1) * (d : ℝ)) ^ 2 * (1 / (((d : ℝ) + 1) * (d : ℝ) / 2)) =
          2 * (((d : ℝ) + 1) * (d : ℝ)) := by field_simp
      rw [hlhs, hrhs] at hmul
      linarith
    rw [isMUB_iff]
    refine ⟨hB, fun i i' hii' ↦ ?_⟩
    rw [isUnbiasedBasisPair_iff]
    refine ⟨hB i, hB i', fun α β ↦ ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact le_rfl)).mp hzero i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact le_rfl)).mp h1 i' (Finset.mem_univ i')
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hii' hn)] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h2 α (Finset.mem_univ α)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h3 β
      (Finset.mem_univ β)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h4)
  · intro hMUB
    have hMUB' := (isMUB_iff).mp hMUB
    have hzero : (∑ i : Fin (d + 1), ∑ i' : Fin (d + 1),
        if i ≠ i' then
          ∑ α : Fin d, ∑ β : Fin d, (‖⟪B i α, B i' β⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      split_ifs with h
      · exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
          rw [((isUnbiasedBasisPair_iff).mp (hMUB'.2 h)).2.2 α β, sub_self, sq, mul_zero]
      · rfl
    rw [hzero, add_zero]
    push_cast
    field_simp
    ring

/-- **Cyclic $2$-design at $k = d$ iff cyclic MUB** (`Section 2` of `arXiv:2404.18847v4`):
for $d \ge 1$, a matrix $U$ generates a cyclic $2$-design of $d + 1$ bases if and only if $U$
generates a maximal set of cyclic MUB. -/
theorem isCyclicDesign_two_eq_dim_iff_isCyclicMUB {d : ℕ} (hd : 1 ≤ d)
    (U : Matrix (Fin d) (Fin d) ℂ) :
    IsCyclicDesign d d 2 U ↔ IsCyclicMUB d U := by
  rw [isCyclicDesign_iff, isCyclicMUB_iff, cyclicMeasurementVectors_def]
  exact ⟨fun ⟨hU, hdes⟩ ↦ ⟨hU, (isComplexProjectiveDesign_two_bases_iff_isMUB hd
      (fun j β ↦ matColState (U ^ (j : ℕ)) β)
      (fun j ↦ unitary_pow_col_orthonormal hU (j : ℕ))).mp hdes⟩,
    fun ⟨hU, hMUB⟩ ↦ ⟨hU, (isComplexProjectiveDesign_two_bases_iff_isMUB hd
      (fun j β ↦ matColState (U ^ (j : ℕ)) β)
      (fun j ↦ unitary_pow_col_orthonormal hU (j : ℕ))).mpr hMUB⟩⟩

end MUBCharacterization

/-! ### 4. Average Rényi-$2$ Entropic Uncertainty Relation (Proposition 23, Eq. (19)) -/

section RenyiEntropy

/-- Order-$2$ Rényi entropy
$H_j = -\log_2 \sum_{\alpha=1}^d |\langle\phi, \psi^j_\alpha\rangle|^4$
of state $\phi$ with respect to the columns of $U^j$ (Eq. (19)). -/
noncomputable def renyiTwoEntropy (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (j : ℕ)
    (φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  -Real.logb 2 (∑ α : Fin d, (‖⟪φ, matColState (U ^ j) α⟫_ℂ‖ ^ 2) ^ 2)

/-- Definitional unfolding of `renyiTwoEntropy`. -/
lemma renyiTwoEntropy_def (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (j : ℕ)
    (φ : EuclideanSpace ℂ (Fin d)) :
    renyiTwoEntropy d U j φ =
      -Real.logb 2 (∑ α : Fin d, (‖⟪φ, matColState (U ^ j) α⟫_ℂ‖ ^ 2) ^ 2) := by
  rfl

/-- Average order-$2$ Rényi entropy $\frac{1}{k+1} \sum_{j=0}^k H_j$ across powers
$U^0, \dots, U^k$ (Eq. (19)). -/
noncomputable def avgRenyiTwoEntropy (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  (1 / ((k : ℝ) + 1)) * ∑ j : Fin (k + 1), renyiTwoEntropy d U (j : ℕ) φ

/-- Definitional unfolding of `avgRenyiTwoEntropy`. -/
lemma avgRenyiTwoEntropy_def (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ)
    (φ : EuclideanSpace ℂ (Fin d)) :
    avgRenyiTwoEntropy d k U φ =
      (1 / ((k : ℝ) + 1)) * ∑ j : Fin (k + 1), renyiTwoEntropy d U (j : ℕ) φ := by
  rfl

private lemma purity_pos_of_unit {d : ℕ} (hd : 1 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : ℕ) {φ : EuclideanSpace ℂ (Fin d)}
    (hφ : ‖φ‖ = 1) :
    0 < ∑ α : Fin d, (‖⟪φ, matColState (U ^ j) α⟫_ℂ‖ ^ 2) ^ 2 := by
  have hb : Orthonormal ℂ (matColState (U ^ j)) := unitary_pow_col_orthonormal hU j
  have hex := sum_sq_sub_inv_dim hd (decohereState_isProbDist hb hφ).sum_eq_one
  have hnonneg : 0 ≤ ∑ α : Fin d, (‖⟪φ, matColState (U ^ j) α⟫_ℂ‖ ^ 2 - 1 / (d : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < 1 / (d : ℝ) := div_pos zero_lt_one hd_pos
  simp only [decohereState_apply] at hex
  linarith

private lemma avg_purity_eq_of_isCyclicDesign_two {d k : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsCyclicDesign d k 2 U)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) :
    (1 / ((k : ℝ) + 1)) *
      ∑ j : Fin (k + 1), ∑ α : Fin d, (‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2 =
    2 / ((d : ℝ) + 1) := by
  have hU' := (isCyclicDesign_iff d k 2 U).mp hU
  have hdes' := (isComplexProjectiveDesign_iff d 2 Finset.univ
    (cyclicMeasurementVectors d k U)).mp hU'.2
  have hdes := congrArg (fun M : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ ↦
    (tensorPowerProj 2 φ * M).trace) hdes'.2.2
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum] at hdes
  simp_rw [trace_tensorPowerProj_mul] at hdes
  rw [Matrix.mul_smul, Matrix.trace_smul, tensorPowerProj_mul_symSubspaceProj,
    trace_tensorPowerProj, hφ] at hdes
  simp only [one_pow, Complex.ofReal_one, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.sum_prod_type, cyclicMeasurementVectors_apply, pow_mul,
    ← Complex.ofReal_pow] at hdes
  have hre := congrArg Complex.re hdes
  have hinnerC : ∀ j : Fin (k + 1),
      (∑ α : Fin d, (((‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2 : ℝ) : ℂ)) =
        ((∑ α : Fin d, (‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2 : ℝ) : ℂ) :=
    fun j ↦ (Complex.ofReal_sum _ _).symm
  have hlhs_re : ((1 / (((k + 1) * d : ℕ) : ℂ)) *
      ∑ j : Fin (k + 1), ∑ α : Fin d,
        (((‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2 : ℝ) : ℂ)).re =
      (1 / (((k + 1) * d : ℕ) : ℝ)) *
        ∑ j : Fin (k + 1), ∑ α : Fin d, (‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hinnerC j, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs_re : (1 / (Nat.choose (d + 2 - 1) 2 : ℂ)).re =
      1 / (Nat.choose (d + 2 - 1) 2 : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  rw [hlhs_re, hrhs_re, show d + 2 - 1 = d + 1 by omega, choose_succ_two_real] at hre
  push_cast at hre
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmul_d := congrArg (fun x : ℝ ↦ (d : ℝ) * x) hre
  field_simp at hmul_d ⊢
  linarith

/-- **Proposition 23 (Sussman–Wootters average Rényi-$2$ entropic uncertainty bound)**
(`Section 3.1`, Eq. (19) of `arXiv:2404.18847v4`): if $U$ generates a cyclic $2$-design in
dimension $d \ge 1$, then every pure state $\phi$ ($\|\phi\| = 1$) satisfies
$\frac{1}{k+1} \sum_{j=0}^k H_j \ge \log_2(d + 1) - 1$. -/
theorem sussman_wootters_avgRenyiTwoEntropy_ge {d k : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsCyclicDesign d k 2 U)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1) :
    Real.logb 2 ((d : ℝ) + 1) - 1 ≤ avgRenyiTwoEntropy d k U φ := by
  have hU' := (isCyclicDesign_iff d k 2 U).mp hU
  let S : Fin (k + 1) → ℝ := fun j ↦
    ∑ α : Fin d, (‖⟪φ, matColState (U ^ (j : ℕ)) α⟫_ℂ‖ ^ 2) ^ 2
  let μ : ℝ := 2 / ((d : ℝ) + 1)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hS_pos : ∀ j : Fin (k + 1), 0 < S j := fun j ↦ purity_pos_of_unit hd hU'.1 (j : ℕ) hφ
  have hS_avg : (1 / ((k : ℝ) + 1)) * ∑ j : Fin (k + 1), S j = μ :=
    avg_purity_eq_of_isCyclicDesign_two hd hU hφ
  have hlog_le : ∀ j : Fin (k + 1), Real.log (S j) - Real.log μ ≤ S j / μ - 1 := fun j ↦ by
    rw [← Real.log_div (hS_pos j).ne' hμ_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hS_pos j) hμ_pos)
  have hsum_log : (1 / ((k : ℝ) + 1)) * ∑ j : Fin (k + 1), Real.log (S j) ≤ Real.log μ := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 1)))) ↦ hlog_le j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div] at h
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one hk1_pos.le)
    rw [mul_sub, mul_sub, mul_div_assoc', hS_avg] at hmul
    push_cast at hmul
    have h1 : (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * Real.log μ) = Real.log μ := by
      field_simp [hk1_pos.ne']
    have h2 : (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * 1) = 1 := by
      field_simp [hk1_pos.ne']
    rw [h1, h2, div_self hμ_pos.ne', sub_self] at hmul
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_le : ((1 / ((k : ℝ) + 1)) * ∑ j : Fin (k + 1), Real.log (S j)) / Real.log 2 ≤
      Real.logb 2 μ := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hsum_log hlog2_pos.le
  have hlogb_μ : -Real.logb 2 μ = Real.logb 2 ((d : ℝ) + 1) - 1 := by
    dsimp only [μ]
    rw [Real.logb_div (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    ring
  rw [avgRenyiTwoEntropy_def]
  simp only [renyiTwoEntropy_def, Real.logb, Finset.sum_neg_distrib, ← Finset.sum_div,
    mul_neg, mul_div_assoc'] at hdiv_le hlogb_μ ⊢
  dsimp only [S] at hdiv_le
  linarith

/-- **Proposition 23 (equality for eigenvectors)** (`Section 3.1`, Eq. (19) of
`arXiv:2404.18847v4`): if $U$ generates a cyclic $2$-design and $\phi$ is a unit eigenvector of
$U$, then $\frac{1}{k+1} \sum_{j=0}^k H_j = \log_2(d + 1) - 1$ (which equals $\log_2(k + 1) - 1$
when $k = d$). -/
theorem avgRenyiTwoEntropy_eq_of_eigenvector {d k : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsCyclicDesign d k 2 U)
    {φ : EuclideanSpace ℂ (Fin d)} (hφ : ‖φ‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1) (heig : Matrix.toEuclideanLin U φ = c • φ) :
    avgRenyiTwoEntropy d k U φ = Real.logb 2 ((d : ℝ) + 1) - 1 := by
  have hU' := (isCyclicDesign_iff d k 2 U).mp hU
  have hd : 1 ≤ d := one_le_dim_of_design_m hU'.2
  have hlin_mul : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)),
      Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
    intro A B v
    ext γ
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have heig_pow : ∀ j : ℕ, Matrix.toEuclideanLin (U ^ j) φ = c ^ j • φ := by
    intro j
    induction j with
    | zero =>
      ext γ
      simp [Matrix.toEuclideanLin]
    | succ j ih =>
      rw [pow_succ', hlin_mul, ih, map_smul, heig, smul_smul, mul_comm (c ^ j), ← pow_succ']
  have hcol_lin : ∀ (j : ℕ) (α : Fin d),
      matColState (U ^ j) α = Matrix.toEuclideanLin (U ^ j) (stdBasisVec d α) := by
    intro j α
    ext γ
    simp only [matColState_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, stdBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hconst_p : ∀ (j : ℕ) (α : Fin d),
      ‖⟪φ, matColState (U ^ j) α⟫_ℂ‖ ^ 2 = ‖⟪φ, stdBasisVec d α⟫_ℂ‖ ^ 2 := by
    intro j α
    have hUj : U ^ j ∈ Matrix.unitaryGroup (Fin d) ℂ := Submonoid.pow_mem _ hU'.1 j
    have hinner := inner_toEuclideanLin_of_unitary hUj φ (stdBasisVec d α)
    rw [heig_pow j, ← hcol_lin j α, inner_smul_left] at hinner
    have hnorm := congrArg norm hinner
    simp only [norm_mul, RCLike.norm_conj, norm_pow, hc, one_pow, one_mul] at hnorm
    rw [hnorm]
  let S₀ : ℝ := ∑ α : Fin d, (‖⟪φ, stdBasisVec d α⟫_ℂ‖ ^ 2) ^ 2
  have hS_avg := avg_purity_eq_of_isCyclicDesign_two hd hU hφ
  simp_rw [hconst_p] at hS_avg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS_avg
  push_cast at hS_avg
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hS₀_eq : S₀ = 2 / ((d : ℝ) + 1) := by
    dsimp only [S₀]
    field_simp at hS_avg ⊢
    linarith
  rw [avgRenyiTwoEntropy_def]
  simp only [renyiTwoEntropy_def, hconst_p]
  change (1 / ((k : ℝ) + 1)) * ∑ _ : Fin (k + 1), (-Real.logb 2 S₀) = _
  rw [hS₀_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.logb_div (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  push_cast
  field_simp
  ring

/-- **Sharpness witness for Eq. (19) when $k > d$**: at $d = 2, k = 3$, the Appendix A unitary
$U(\theta, \pi / 2)$ with $\sin^2 \theta = 2/3$ generates a cyclic $2$-design (in fact a cyclic
$3$-design) whose eigenvector $\phi$ achieves $\frac{1}{k+1}\sum_{j=0}^k H_j = \log_2 3 - 1 <
\log_2(k + 1) - 1 = \log_2 4 - 1$. -/
theorem exists_cyclicDesign_two_three_avgRenyiTwoEntropy_lt :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : EuclideanSpace ℂ (Fin 2)),
      IsCyclicDesign 2 3 2 U ∧ ‖φ‖ = 1 ∧
        avgRenyiTwoEntropy 2 3 U φ < Real.logb 2 ((3 : ℝ) + 1) - 1 := by
  let θ : ℝ := Real.arcsin (Real.sqrt (2 / 3))
  have hsin : Real.sin θ ^ 2 = 2 / 3 := by
    dsimp only [θ]
    rw [Real.sin_arcsin (by
      have h0 : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
      linarith) (by
      calc Real.sqrt (2 / 3) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one), Real.sq_sqrt (by norm_num)]
  let U := qubitConeUnitary θ (2 * Real.pi / ((3 : ℕ) + 1 : ℝ))
  let φ := matColState (qubitConeBasis θ) 0
  have hU3 : IsCyclicDesign 2 3 3 U :=
    (isCyclicDesign_three_qubitConeUnitary_iff (by omega : 2 ≤ 3) θ).mpr hsin
  have hU2 : IsCyclicDesign 2 3 2 U := isCyclicDesign_mono (by omega : 2 ≤ 3) hU3
  have hV := qubitConeBasis_mem_unitaryGroup θ
  have hφ_norm : ‖φ‖ = 1 := (unitary_col_orthonormal hV).norm_eq_one 0
  have heig : Matrix.toEuclideanLin U φ = (1 : ℂ) • φ := by
    have hVhV : (qubitConeBasis θ)ᴴ * qubitConeBasis θ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hV
    have hangle : (2 * Real.pi / ((3 : ℕ) + 1 : ℝ)) = Real.pi / 2 := by
      push_cast
      ring
    ext γ
    have hmul : U * qubitConeBasis θ =
        qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * (Real.pi / 2))] := by
      dsimp only [U]
      rw [qubitConeUnitary_def, hangle]
      push_cast
      calc qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * (↑Real.pi / 2))] *
            (qubitConeBasis θ)ᴴ * qubitConeBasis θ
        _ = qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * (↑Real.pi / 2))] *
              ((qubitConeBasis θ)ᴴ * qubitConeBasis θ) := by simp only [Matrix.mul_assoc]
        _ = qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * (↑Real.pi / 2))] := by
            rw [hVhV, Matrix.mul_one]
    have hcol := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M γ 0) hmul
    simpa [φ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two] using hcol
  refine ⟨U, φ, hU2, hφ_norm, ?_⟩
  rw [avgRenyiTwoEntropy_eq_of_eigenvector hU2 hφ_norm norm_one heig]
  simp only [Nat.cast_ofNat]
  exact sub_lt_sub_right (Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)) 1

end RenyiEntropy

end Papers.arxiv_2404_18847
