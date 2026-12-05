module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Levin, "Multivariate
   Bernstein-type Polynomials of Finitely Generated D-Modules", arXiv:2404.02069,
   https://arxiv.org/abs/2404.02069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_02069/README.md.
-/

public import Papers.arxiv_2404_02069.BernsteinPolynomial
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength

import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Graded
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Holonomic Invariants, Multivariate Dimension Polynomial Invariants, and Example 4.5

This module completes the formalization of `arXiv:2404.02069`:

1. **Holonomic invariants (Theorem 2.2, `main.tex:133–145`)**: abelian closure and multiplicity
   additivity along short exact sequences (`thm_2_2_i`), finite length with sharp repaired
   strict-chain bound `r ≤ e(M)` (`thm_2_2_ii`) plus counterexample
   `erratum1_chain_length_counterexample` to the literal `≤ e(M)` terms wording in
   `main.tex:139`, and asymptotic degree/multiplicity bound (`thm_2_2_iii`).
2. **Invariants of `φ_M` (Theorem 4.4, `main.tex:520–555`)**: generator-independence of
   `totalDegree φ_M`, top-binomial coefficient `a_{2n_1,…,2n_p}`, the `<_π`-maximal support set
   `S(φ_M)'` and its coefficients, and the full top homogeneous component
   `homogeneousComponent d φ_M` (`thm_4_4`), together with counterexample
   `erratum3_blockCard_upperBound_counterexample` to the `i_k ≤ n_k` typo (`main.tex:532–534`)
   and gap witness `erratum3_proof_gap_witness` (`main.tex:553–554`).
3. **Example 4.5 (`main.tex:562–580`)**: explicit Gröbner basis, exact `multiDimPoly` formula
   `C(t₀+2,2)C(t₁+2,2) - C(t₀+2-α,2)C(t₁+2-γ,2)`, top homogeneous component recovering both `γ`
   and `α`, univariate `bernsteinPoly`, and proof that `totalDegree = 3` (`Erratum #4` refuting
   `4` in `main.tex:578`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra
open scoped Polynomial

/-! ### Theorem 2.2 and Erratum #1 -/

section Theorem2_2

private lemma exists_fin_gen {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hfin : Module.Finite R M) :
    ∃ (n : ℕ) (f : Fin n → M), Submodule.span R (Set.range f) = ⊤ := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨s.card, fun i ↦ (s.equivFin.symm i).1, ?_⟩
  have hr : Set.range (fun i : Fin s.card ↦ (s.equivFin.symm i).1) = (s : Set M) := by
    ext x; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s.equivFin.symm i).2, fun hx ↦ ?_⟩
    exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  rw [hr]; exact hs

private lemma coeff_comp_X_add_C_top (Q : ℚ[X]) (c : ℚ) {n : ℕ} (hQ : Q.natDegree ≤ n) :
    (Q.comp (Polynomial.X + Polynomial.C c)).coeff n = Q.coeff n := by
  rcases eq_or_lt_of_le hQ with rfl | hlt
  · by_cases h0 : Q.natDegree = 0
    · rw [h0]; conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.C_comp]
      exact Polynomial.coeff_C_zero
    · have h1 : (Polynomial.X + Polynomial.C c : ℚ[X]).natDegree = 1 :=
        Polynomial.natDegree_X_add_C c
      conv_lhs =>
        rw [show Q.natDegree = Q.natDegree * (Polynomial.X + Polynomial.C c).natDegree by
          rw [h1, mul_one]]
      rw [Polynomial.coeff_comp_degree_mul_degree (by rw [h1]; exact one_ne_zero),
        Polynomial.Monic.leadingCoeff (Polynomial.monic_X_add_C c), one_pow, mul_one,
        Polynomial.leadingCoeff]
  · have hcomp_lt : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree < n := by
      rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcomp_lt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma coeff_le_of_eventually_le_shift {P Q : ℚ[X]} {n d k₀ : ℕ}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hev : ∀ k ≥ k₀, P.eval (k : ℚ) ≤ Q.eval ((k + d : ℕ) : ℚ)) :
    P.coeff n ≤ Q.coeff n := by
  let Δ := Q.comp (Polynomial.X + Polynomial.C (d : ℚ)) - P
  have hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ.eval (k : ℚ) := fun k hk ↦ by
    simp only [Δ, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add]
    exact sub_nonneg.mpr (hev k hk)
  have hΔ_deg : Δ.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans <| max_le
    (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQ) hP
  have hΔ_coeff : Δ.coeff n = Q.coeff n - P.coeff n := by
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_top Q (d : ℚ) hQ]
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, Polynomial.coeff_zero] at hΔ_coeff; linarith
  · rcases eq_or_lt_of_le hΔ_deg with heq | hlt
    · have hpos := leadingCoeff_pos_of_eventually_nonneg hΔ0 hΔ_nn
      rw [Polynomial.leadingCoeff, heq, hΔ_coeff] at hpos; linarith
    · have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hΔ_coeff] at hc0; linarith

private lemma bernsteinPoly_eq_zero_of_subsingleton' {K σ : Type*} {m : ℕ} [Field K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Subsingleton M] (f : Fin m → M) :
    bernsteinPoly K σ f = 0 := by
  let Γ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have h0 : HasHilbertBernsteinPoly K Γ 0 := (hasHilbertBernsteinPoly_iff Γ 0).mpr
    ⟨fun _ ↦ inferInstance, 0, fun k _ ↦ by
      have hbot : Γ k = ⊥ := Subsingleton.elim _ _
      simp [hbot]⟩
  exact (hasHilbertBernsteinPoly_stdModuleFiltration K σ f).unique h0

private lemma bernsteinPoly_natDegree_le_of_holonomic {K σ : Type*} {m : ℕ} [Field K]
    [CharZero K] [Fintype σ] {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [hfin : Module.Finite (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) {f : Fin m → M}
    (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    (bernsteinPoly K σ f).natDegree ≤ Fintype.card σ ∧
      bernsteinMultiplicity (Fintype.card σ) (bernsteinPoly K σ f) =
        (bernsteinMult K σ M : ℚ) := by
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · have hpoly : bernsteinPoly K σ f = 0 := bernsteinPoly_eq_zero_of_subsingleton' f
    have hmult0 : bernsteinMult K σ M = 0 := by
      have hq : (bernsteinMult K σ M : ℚ) = 0 := by
        simpa [hpoly, bernsteinMultiplicity_def] using (thm_2_1_iii K σ hf).2.1.symm
      exact_mod_cast hq
    refine ⟨by simp [hpoly], ?_⟩
    rw [hpoly, hmult0]; simp [bernsteinMultiplicity_def]
  · obtain ⟨hdeg, hmult⟩ := thm_2_1_iii K σ hf
    have hdim := (isHolonomic_iff_bernsteinDim_eq K σ M).mp hM
    rw [hdim] at hdeg
    exact ⟨hdeg.le, hdeg ▸ hmult.1⟩

/-- **Multiplicity additivity along a short exact sequence of holonomic modules**
(`main.tex:134–135`, complemented by `e(M₂) = e(M₁) + e(M₃)`). -/
theorem bernsteinMult_add_of_shortExact {K σ N M Q : Type*} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M]
    [AddCommGroup Q] [Module K Q] [Module (WeylAlgebra K σ) Q]
    [IsScalarTower K (WeylAlgebra K σ) Q]
    {ι : N →ₗ[WeylAlgebra K σ] M} {π : M →ₗ[WeylAlgebra K σ] Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π)
    (hM : IsHolonomic K σ M) [hfinN : Module.Finite (WeylAlgebra K σ) N]
    [hfinM : Module.Finite (WeylAlgebra K σ) M] [hfinQ : Module.Finite (WeylAlgebra K σ) Q] :
    bernsteinMult K σ M = bernsteinMult K σ N + bernsteinMult K σ Q := by
  have hN : IsHolonomic K σ N := hM.of_injective hι
  have hQ : IsHolonomic K σ Q := hM.of_surjective hπ
  obtain ⟨mN, fN, hfN⟩ := exists_fin_gen hfinN
  obtain ⟨mM, fM, hfM⟩ := exists_fin_gen hfinM
  obtain ⟨mQ, fQ, hfQ⟩ := exists_fin_gen hfinQ
  let ΓN := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset fN)
  let ΓM := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset fM)
  let ΓQ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset fQ)
  have hspN : Submodule.span (WeylAlgebra K σ) (genFinset fN : Set N) = ⊤ := by simpa using hfN
  have hspM : Submodule.span (WeylAlgebra K σ) (genFinset fM : Set M) = ⊤ := by simpa using hfM
  have hspQ : Submodule.span (WeylAlgebra K σ) (genFinset fQ : Set Q) = ⊤ := by simpa using hfQ
  have hgoodN := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
    (bernsteinFiltration K σ) hspN
  have hgoodM := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
    (bernsteinFiltration K σ) hspM
  have hgoodQ := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
    (bernsteinFiltration K σ) hspQ
  have hgoodPull := Algebra.Filtration.isGoodModuleFiltration_pullback_of_injective hgoodM hι
  have hgoodPush := Algebra.Filtration.isGoodModuleFiltration_pushforward_of_surjective hgoodM hπ
  obtain ⟨d₁, hd₁⟩ := (Algebra.Filtration.areBoundedlyEquivalent_iff _ _).mp
    (Algebra.Filtration.areBoundedlyEquivalent_of_isGoodModuleFiltration hgoodPull hgoodN)
  obtain ⟨d₂, hd₂⟩ := (Algebra.Filtration.areBoundedlyEquivalent_iff _ _).mp
    (Algebra.Filtration.areBoundedlyEquivalent_of_isGoodModuleFiltration hgoodPush hgoodQ)
  let d : ℕ := max d₁ d₂
  have hpb_le : ∀ k, (ΓM k).comap (ι.restrictScalars K) ≤ ΓN (k + d) := fun k ↦ by
    rw [← Algebra.Filtration.pullbackModuleFiltration_def]
    exact (hd₁ k).1.trans (Algebra.Filtration.moduleMono ΓN (by omega))
  have hle_pb : ∀ k, ΓN k ≤ (ΓM (k + d)).comap (ι.restrictScalars K) := fun k ↦ by
    rw [← Algebra.Filtration.pullbackModuleFiltration_def]
    exact (hd₁ k).2.trans (Algebra.Filtration.moduleMono _ (by omega))
  have hpf_le : ∀ k, (ΓM k).map (π.restrictScalars K) ≤ ΓQ (k + d) := fun k ↦ by
    rw [← Algebra.Filtration.pushforwardModuleFiltration_def]
    exact (hd₂ k).1.trans (Algebra.Filtration.moduleMono ΓQ (by omega))
  have hle_pf : ∀ k, ΓQ k ≤ (ΓM (k + d)).map (π.restrictScalars K) := fun k ↦ by
    rw [← Algebra.Filtration.pushforwardModuleFiltration_def]
    exact (hd₂ k).2.trans (Algebra.Filtration.moduleMono _ (by omega))
  let ψN := bernsteinPoly K σ fN
  let ψM := bernsteinPoly K σ fM
  let ψQ := bernsteinPoly K σ fQ
  obtain ⟨hfin_N, kN, hkN⟩ :=
    (hasHilbertBernsteinPoly_iff ΓN ψN).mp (hasHilbertBernsteinPoly_stdModuleFiltration K σ fN)
  obtain ⟨hfin_M, kM, hkM⟩ :=
    (hasHilbertBernsteinPoly_iff ΓM ψM).mp (hasHilbertBernsteinPoly_stdModuleFiltration K σ fM)
  obtain ⟨hfin_Q, kQ, hkQ⟩ :=
    (hasHilbertBernsteinPoly_iff ΓQ ψQ).mp (hasHilbertBernsteinPoly_stdModuleFiltration K σ fQ)
  let k₀ := max kN (max kM kQ)
  have hk_exact : ∀ k, Module.finrank K (ΓM k) =
      Module.finrank K ((ΓM k).comap (ι.restrictScalars K)) +
        Module.finrank K ((ΓM k).map (π.restrictScalars K)) := fun k ↦ by
    have _ := hfin_M k
    exact finrank_eq_add_of_strict_shortExact (ι := ι.restrictScalars K)
      (π := π.restrictScalars K) hι hexact ΓM k
  have hev₁ : ∀ k ≥ k₀, ψM.eval (k : ℚ) ≤ (ψN + ψQ).eval ((k + d : ℕ) : ℚ) := fun k hk ↦ by
    have hkM' : kM ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkN' : kN ≤ k + d := (le_max_left _ _).trans (hk.trans (Nat.le_add_right k d))
    have hkQ' : kQ ≤ k + d :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hk.trans (Nat.le_add_right k d)))
    rw [Polynomial.eval_add, ← hkM k hkM', ← hkN (k + d) hkN', ← hkQ (k + d) hkQ', ← Nat.cast_add]
    have _ := hfin_N (k + d); have _ := hfin_Q (k + d)
    have hfin_pb : Module.Finite K ((ΓM k).comap (ι.restrictScalars K)) := by
      have _ := hfin_M k
      let emb : (ΓM k).comap (ι.restrictScalars K) →ₗ[K] ΓM k :=
        { toFun := fun x ↦ ⟨ι x.1, x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add ι x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext ((ι.restrictScalars K).map_smul r x.1) }
      exact Module.Finite.of_injective emb fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
    have hfin_pf : Module.Finite K ((ΓM k).map (π.restrictScalars K)) := by
      have _ := hfin_M k
      exact Module.Finite.map (ΓM k) (π.restrictScalars K)
    exact_mod_cast (hk_exact k).le.trans
      (Nat.add_le_add (Submodule.finrank_mono (hpb_le k)) (Submodule.finrank_mono (hpf_le k)))
  have hev₂ : ∀ k ≥ k₀, (ψN + ψQ).eval (k : ℚ) ≤ ψM.eval ((k + d : ℕ) : ℚ) := fun k hk ↦ by
    have hkN' : kN ≤ k := (le_max_left _ _).trans hk
    have hkQ' : kQ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hkM' : kM ≤ k + d :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hk.trans (Nat.le_add_right k d)))
    rw [Polynomial.eval_add, ← hkN k hkN', ← hkQ k hkQ', ← hkM (k + d) hkM', ← Nat.cast_add]
    have _ := hfin_M (k + d); have _ := hfin_N k; have _ := hfin_Q k
    have hfin_pb : Module.Finite K ((ΓM (k + d)).comap (ι.restrictScalars K)) := by
      let emb : (ΓM (k + d)).comap (ι.restrictScalars K) →ₗ[K] ΓM (k + d) :=
        { toFun := fun x ↦ ⟨ι x.1, x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add ι x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext ((ι.restrictScalars K).map_smul r x.1) }
      exact Module.Finite.of_injective emb fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
    have hfin_pf : Module.Finite K ((ΓM (k + d)).map (π.restrictScalars K)) :=
      Module.Finite.map (ΓM (k + d)) (π.restrictScalars K)
    exact_mod_cast (Nat.add_le_add (Submodule.finrank_mono (hle_pb k))
      (Submodule.finrank_mono (hle_pf k))).trans (hk_exact (k + d)).symm.le
  obtain ⟨hdN, hmN⟩ := bernsteinPoly_natDegree_le_of_holonomic hN hfN
  obtain ⟨hdM, hmM⟩ := bernsteinPoly_natDegree_le_of_holonomic hM hfM
  obtain ⟨hdQ, hmQ⟩ := bernsteinPoly_natDegree_le_of_holonomic hQ hfQ
  have hdNQ : (ψN + ψQ).natDegree ≤ Fintype.card σ :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hdN hdQ)
  have hcoeff_eq : ψM.coeff (Fintype.card σ) = ψN.coeff (Fintype.card σ) +
      ψQ.coeff (Fintype.card σ) := by
    have hc1 := coeff_le_of_eventually_le_shift hdM hdNQ hev₁
    have hc2 := coeff_le_of_eventually_le_shift hdNQ hdM hev₂
    rw [Polynomial.coeff_add] at hc1 hc2; exact le_antisymm hc1 hc2
  have hq_eq : (bernsteinMult K σ M : ℚ) =
      (bernsteinMult K σ N : ℚ) + (bernsteinMult K σ Q : ℚ) := by
    rw [← hmM, ← hmN, ← hmQ, bernsteinMultiplicity_def, bernsteinMultiplicity_def,
      bernsteinMultiplicity_def, hcoeff_eq, mul_add]
  exact_mod_cast hq_eq

/-- **Theorem 2.2(i) (`main.tex:134–135`)**: along an exact sequence `0 → N →[ι] M →[π] Q → 0`,
`M` is holonomic iff `N` and `Q` are holonomic; in that case `e(M) = e(N) + e(Q)`. -/
theorem thm_2_2_i {K σ N M Q : Type*} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M]
    [AddCommGroup Q] [Module K Q] [Module (WeylAlgebra K σ) Q]
    [IsScalarTower K (WeylAlgebra K σ) Q]
    {ι : N →ₗ[WeylAlgebra K σ] M} {π : M →ₗ[WeylAlgebra K σ] Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π) :
    (IsHolonomic K σ M ↔ IsHolonomic K σ N ∧ IsHolonomic K σ Q) ∧
      (∀ (hM : IsHolonomic K σ M),
        let _ := hM.moduleFinite
        let _ := (hM.of_injective hι).moduleFinite
        let _ := (hM.of_surjective hπ).moduleFinite
        bernsteinMult K σ M = bernsteinMult K σ N + bernsteinMult K σ Q) :=
  ⟨isHolonomic_iff_of_shortExact hι hπ hexact, fun hM ↦ by
    let _ := hM.moduleFinite
    let _ := (hM.of_injective hι).moduleFinite
    let _ := (hM.of_surjective hπ).moduleFinite
    exact bernsteinMult_add_of_shortExact hι hπ hexact hM⟩

private lemma bernsteinMult_strict_chain_bound {K σ M : Type*} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    ∀ {r : ℕ} (N : Fin (r + 1) → Submodule (WeylAlgebra K σ) M), StrictMono N →
      r ≤ let _ := hM.moduleFinite; bernsteinMult K σ M
  | 0, _, _ => Nat.zero_le _
  | s + 1, N, hN => by
    let _ := hM.moduleFinite
    let S := N ⟨s, Nat.lt_succ_of_le (Nat.le_succ s)⟩
    have hS : IsHolonomic K σ S := hM.of_injective S.subtype_injective
    let _ := hS.moduleFinite
    have hlt_top : S < ⊤ := lt_of_lt_of_le (hN (show (⟨s, by omega⟩ : Fin (s + 2)) <
      Fin.last (s + 1) from by simp [Fin.lt_def])) le_top
    have hnt : Nontrivial (M ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hlt_top.ne
    have hQ : IsHolonomic K σ (M ⧸ S) := hM.of_surjective S.mkQ_surjective
    let _ := hQ.moduleFinite
    have heQ : 1 ≤ bernsteinMult K σ (M ⧸ S) := by
      have _ : Nontrivial (M ⧸ S) := hnt
      obtain ⟨n, f, hf⟩ := exists_fin_gen hQ.moduleFinite
      exact (thm_2_1_iii K σ hf).2.2 hnt
    let N' : Fin (s + 1) → Submodule (WeylAlgebra K σ) S := fun i ↦ (N i.castSucc).comap S.subtype
    have hN' : StrictMono N' := fun i j hij ↦ by
      have hsub : N i.castSucc < N j.castSucc := hN hij
      have hj_le : N j.castSucc ≤ S := hN.monotone (show j.castSucc ≤ ⟨s, by omega⟩ from by
        simp only [Fin.le_def, Fin.val_castSucc]; omega)
      obtain ⟨x, hx_mem, hx_not⟩ := IsConcreteLE.exists_of_lt hsub
      exact lt_of_le_not_ge (Submodule.comap_mono hsub.le) fun hrev ↦
        hx_not (hrev (show (⟨x, hj_le hx_mem⟩ : S) ∈ N' j from hx_mem))
    have ih : s ≤ bernsteinMult K σ S := bernsteinMult_strict_chain_bound hS N' hN'
    have hadd := bernsteinMult_add_of_shortExact S.subtype_injective S.mkQ_surjective
      (LinearMap.exact_subtype_mkQ S) hM
    change s + 1 ≤ bernsteinMult K σ M
    omega

/-- **Theorem 2.2(ii) (`main.tex:139–140`)**: every holonomic module `M` is Noetherian and
Artinian (hence has finite length), and every strictly ascending chain of submodules
`N 0 ⊊ N 1 ⊊ … ⊊ N r` has `r ≤ e(M)` (i.e., at most `e(M) + 1` terms; see
`erratum1_chain_length_counterexample` for why the literal `≤ e(M)` terms wording in
`main.tex:139` fails). -/
theorem thm_2_2_ii {K σ M : Type*} [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    IsNoetherian (WeylAlgebra K σ) M ∧ IsArtinian (WeylAlgebra K σ) M ∧
      ∀ {r : ℕ} (N : Fin (r + 1) → Submodule (WeylAlgebra K σ) M), StrictMono N →
        r ≤ let _ := hM.moduleFinite; bernsteinMult K σ M :=
  ⟨hM.isNoetherian, hM.isArtinian, fun N hN ↦ bernsteinMult_strict_chain_bound hM N hN⟩

/-- **Erratum #1 helper**: the holonomic polynomial module `MvPolynomial (Fin 1) ℚ` has
Bernstein multiplicity `1`. -/
theorem erratum1_mvPolynomial_bernsteinMult_eq_one :
    let _ := (WeylAlgebra.isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 1)).moduleFinite
    bernsteinMult ℚ (Fin 1) (MvPolynomial (Fin 1) ℚ) = 1 := by
  dsimp only
  let _ := (WeylAlgebra.isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 1)).moduleFinite
  let f : Fin 1 → MvPolynomial (Fin 1) ℚ := ![1]
  have hf : Submodule.span (WeylAlgebra ℚ (Fin 1)) (Set.range f) = ⊤ := by
    refine eq_top_iff.mpr fun p _ ↦ ?_
    have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ Set.range f := ⟨0, rfl⟩
    rw [show p = WeylAlgebra.ofMvPolynomialX ℚ (Fin 1) p • (1 : MvPolynomial (Fin 1) ℚ) by
      rw [WeylAlgebra.ofMvPolynomialX_smul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  let Γ_std := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration ℚ (Fin 1)) (genFinset f)
  let Γ_res := MvPolynomial.restrictTotalDegree (Fin 1) ℚ
  have h1 : ∀ k : ℕ, Γ_std k ≤ Γ_res k := fun k ↦ by
    dsimp only [Γ_std, Γ_res]
    rw [Algebra.Filtration.stdModuleFiltration_apply]; refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    have hx1 : x = 1 := by
      rw [← Finset.mem_coe, coe_genFinset] at hx; rcases hx with ⟨i, rfl⟩; simp [f]
    subst hx1; rintro _ ⟨D, hD, rfl⟩
    have h10 : (1 : MvPolynomial (Fin 1) ℚ) ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℚ 0 :=
      MvPolynomial.monomial_mem_restrictTotalDegree (by simp) 1
    simpa [add_zero] using
      (WeylAlgebra.isBernsteinFiltration_restrictTotalDegree ℚ (Fin 1)).smul_mem hD h10
  have h2 : ∀ k : ℕ, Γ_res k ≤ Γ_std k := fun k ↦ by
    dsimp only [Γ_std, Γ_res]
    rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hmem : MvPolynomial.monomial s (1 : ℚ) =
        (WeylAlgebra.X ℚ (0 : Fin 1) ^ s 0) • (1 : MvPolynomial (Fin 1) ℚ) := by
      have hpow : ∀ n : ℕ, (WeylAlgebra.X ℚ (0 : Fin 1) ^ n) • (1 : MvPolynomial (Fin 1) ℚ) =
          MvPolynomial.X 0 ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', pow_succ', mul_smul, ih, WeylAlgebra.X_smul_mvPolynomial]
      rw [hpow, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
      simp
    have hXmem : WeylAlgebra.X ℚ (0 : Fin 1) ^ s 0 ∈ bernsteinFiltration ℚ (Fin 1) k := by
      have hs0 : s 0 ≤ k := by
        have hsum : s.sum (fun _ e ↦ e) ≤ k := hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hsum; exact hsum
      refine bernsteinFiltration_mono hs0 ?_
      clear hs hs0
      generalize s 0 = m
      induction m with
      | zero => rw [pow_zero]; exact SetLike.one_mem_graded (bernsteinFiltration ℚ (Fin 1))
      | succ n ih =>
        rw [pow_succ]; exact SetLike.mul_mem_graded ih (X_mem_bernsteinFiltration_one 0)
    change MvPolynomial.monomial s (1 : ℚ) ∈ _
    rw [hmem, Algebra.Filtration.stdModuleFiltration_apply]
    exact Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by rw [← Finset.mem_coe, coe_genFinset]; exact ⟨0, rfl⟩)
        ⟨_, hXmem, rfl⟩)
  have hbeq : ∃ d : ℕ, ∀ k, Γ_std k ≤ Γ_res (k + d) ∧ Γ_res k ≤ Γ_std (k + d) :=
    ⟨0, fun k ↦ ⟨h1 k, h2 k⟩⟩
  have heq := WeylAlgebra.bernsteinMultiplicity_eq_of_boundedly_equivalent (n := 1) hbeq
    (hasHilbertBernsteinPoly_stdModuleFiltration ℚ (Fin 1) f)
    (WeylAlgebra.hasHilbertBernsteinPoly_restrictTotalDegree ℚ (Fin 1))
    (bernsteinPoly_natDegree_le_of_holonomic (WeylAlgebra.isHolonomic_mvPolynomial ℚ (Fin 1)) hf).1
    (by rw [(WeylAlgebra.bernsteinMultiplicity_preHilbertPoly (Fintype.card (Fin 1))).1,
      Fintype.card_fin 1])
  have hbm := (bernsteinPoly_natDegree_le_of_holonomic
    (WeylAlgebra.isHolonomic_mvPolynomial ℚ (Fin 1)) hf).2
  rw [Fintype.card_fin 1] at hbm
  rw [hbm, show Fintype.card (Fin 1) = 1 from Fintype.card_fin 1,
    (WeylAlgebra.bernsteinMultiplicity_preHilbertPoly 1).2] at heq
  exact_mod_cast heq

/-- **Erratum #1 counterexample (`main.tex:139`)**: `MvPolynomial (Fin 1) ℚ` is holonomic with
`e(M) = 1`, yet the strict chain `![⊥, ⊤] : Fin 2 → Submodule _ _` has `2 > 1` terms. -/
theorem erratum1_chain_length_counterexample :
    ∃ (N : Fin 2 → Submodule (WeylAlgebra ℚ (Fin 1)) (MvPolynomial (Fin 1) ℚ)),
      StrictMono N ∧
        let _ := (WeylAlgebra.isHolonomic_mvPolynomial (K := ℚ) (σ := Fin 1)).moduleFinite
        bernsteinMult ℚ (Fin 1) (MvPolynomial (Fin 1) ℚ) < 2 := by
  refine ⟨![⊥, ⊤], fun i j hij ↦ ?_, by
    dsimp only; have h1 := erratum1_mvPolynomial_bernsteinMult_eq_one; dsimp only at h1; omega⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Theorem 2.2(iii) (`main.tex:143–144`)**: if `M` admits an exhaustive `bernsteinFiltration`
`Γ` with `finrank K (Γ k) ≤ a * k ^ n + b * (k + 1) ^ (n - 1)` for all `k : ℕ` (with `n ≥ 1`, i.e.,
`[Nonempty σ]`), then `M` is holonomic and `e(M) ≤ n! * a`. -/
theorem thm_2_2_iii {K σ M : Type*} [Field K] [CharZero K] [Fintype σ] [Nonempty σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] {Γ : ℕ → Submodule K M}
    (hΓ : IsBernsteinFiltration K σ Γ) (htop : (⨆ k : ℕ, Γ k) = ⊤)
    [∀ k, Module.Finite K (Γ k)] (a b : ℕ)
    (hbound : ∀ k : ℕ, Module.finrank K (Γ k) ≤
      a * k ^ Fintype.card σ + b * (k + 1) ^ (Fintype.card σ - 1)) :
    ∃ hM : IsHolonomic K σ M,
      let _ := hM.moduleFinite
      bernsteinMult K σ M ≤ (Fintype.card σ).factorial * a := by
  have hn_pos : 0 < Fintype.card σ := Fintype.card_pos
  have hM : IsHolonomic K σ M := by
    refine (isHolonomic_iff K σ M).mpr ⟨Γ, (isHolonomicFiltration_iff K σ Γ).mpr
      ⟨hΓ, htop, inferInstance, a + b, 0, fun k _ ↦ ?_⟩⟩
    have hk1 : k ^ Fintype.card σ ≤ (k + 1) ^ Fintype.card σ :=
      Nat.pow_le_pow_left (Nat.le_succ k) _
    have hk2 : (k + 1) ^ (Fintype.card σ - 1) ≤ (k + 1) ^ Fintype.card σ :=
      Nat.pow_le_pow_right (Nat.succ_pos k) (Nat.sub_le _ 1)
    exact (hbound k).trans ((Nat.add_le_add (Nat.mul_le_mul_left a hk1)
      (Nat.mul_le_mul_left b hk2)).trans_eq (by ring))
  refine ⟨hM, ?_⟩
  let _ := hM.moduleFinite
  obtain ⟨m, f, hf⟩ := exists_fin_gen hM.moduleFinite
  let Γ_std := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have hsp : Submodule.span (WeylAlgebra K σ) (genFinset f : Set M) = ⊤ := by simpa using hf
  have hgood := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
    (bernsteinFiltration K σ) hsp
  let _ : SetLike.GradedSMul (bernsteinFiltration K σ) Γ :=
    ⟨fun _ _ _ _ ha hm ↦ hΓ.smul_mem ha hm⟩
  let _ := Algebra.Filtration.isModuleFiltration (F := bernsteinFiltration K σ) hΓ.mono
  let _ : Algebra.Filtration.IsExhaustiveModule Γ := ⟨htop⟩
  obtain ⟨d, hd⟩ := (Algebra.Filtration.isModuleFiltrationDominated_iff _ _).mp
    (Algebra.Filtration.exists_le_shift_of_isGoodModuleFiltration (Γ := Γ_std) (Γ' := Γ) hgood)
  let ψ := bernsteinPoly K σ f
  obtain ⟨_, r₀, hr₀⟩ := (hasHilbertBernsteinPoly_iff Γ_std ψ).mp
    (hasHilbertBernsteinPoly_stdModuleFiltration K σ f)
  let n := Fintype.card σ
  let Q : ℚ[X] := Polynomial.C (a : ℚ) * (Polynomial.X + Polynomial.C (d : ℚ)) ^ n +
    Polynomial.C (b : ℚ) * (Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)) ^ (n - 1)
  have hQ1_deg : (Polynomial.C (a : ℚ) * (Polynomial.X + Polynomial.C (d : ℚ)) ^ n).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
  have hQ2_deg :
      (Polynomial.C (b : ℚ) * (Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)) ^ (n - 1)).natDegree ≤
        n - 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
  have hQ_deg : Q.natDegree ≤ n :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hQ1_deg (hQ2_deg.trans (Nat.sub_le _ 1)))
  have hQ_coeff : Q.coeff n = (a : ℚ) := by
    have hlt : (Polynomial.C (b : ℚ) *
        (Polynomial.X + Polynomial.C ((d + 1 : ℕ) : ℚ)) ^ (n - 1)).natDegree < n :=
      lt_of_le_of_lt hQ2_deg (Nat.sub_lt hn_pos one_pos)
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero,
      Polynomial.coeff_C_mul]
    have hm : ((Polynomial.X + Polynomial.C (d : ℚ)) ^ n).Monic :=
      (Polynomial.monic_X_add_C (d : ℚ)).pow n
    have hdeg : ((Polynomial.X + Polynomial.C (d : ℚ)) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hcoeff_one : ((Polynomial.X + Polynomial.C (d : ℚ)) ^ n).coeff n = 1 := by
      have hlc := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hlc
    rw [hcoeff_one, mul_one]
  have hev : ∀ k ≥ r₀, ψ.eval (k : ℚ) ≤ Q.eval ((k + 0 : ℕ) : ℚ) := fun k hk ↦ by
    rw [add_zero, ← hr₀ k hk]
    have hfin_le := (Submodule.finrank_mono (hd k)).trans (hbound (k + d))
    have hq : (Module.finrank K (Γ_std k) : ℚ) ≤ Q.eval (k : ℚ) := by
      calc (Module.finrank K (Γ_std k) : ℚ)
          ≤ ((a * (k + d) ^ n + b * (k + d + 1) ^ (n - 1) : ℕ) : ℚ) := by exact_mod_cast hfin_le
        _ = Q.eval (k : ℚ) := by
            simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
              Nat.cast_one]
            ring
    exact hq
  obtain ⟨hdψ, hmψ⟩ := bernsteinPoly_natDegree_le_of_holonomic hM hf
  have hcoeff_le : ψ.coeff n ≤ (a : ℚ) :=
    hQ_coeff ▸ coeff_le_of_eventually_le_shift hdψ hQ_deg hev
  have hq : (bernsteinMult K σ M : ℚ) ≤ ((n.factorial * a : ℕ) : ℚ) := by
    rw [← hmψ, bernsteinMultiplicity_def, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hcoeff_le (Nat.cast_nonneg _)
  exact_mod_cast hq

end Theorem2_2

/-! ### Theorem 4.4 and Erratum #3 -/

section Theorem4_4

/-- Unique integer coefficients `a_i` (`i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j)`) in
the canonical shifted-binomial expansion of `multiDimPoly K part f` (`Theorem 4.2(ii)`). -/
noncomputable def canonCoeffs (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (f : Fin m → M) : (Fin p → ℕ) → ℤ :=
  Classical.choose (multiDimPoly_canonical_rep K part f).exists

/-- Specification of `canonCoeffs K part f`: supported inside
`Finset.Iic (fun j ↦ 2 * Order.blockCard part j)` and expands `multiDimPoly K part f`. -/
theorem canonCoeffs_spec (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (f : Fin m → M) :
    (∀ i, i ∉ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) → canonCoeffs K part f i = 0) ∧
      multiDimPoly K part f = ∑ i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j),
        (canonCoeffs K part f i : ℚ) •
          ∏ j : Fin p, Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin p) ℚ)) (i j) :=
  Classical.choose_spec (multiDimPoly_canonical_rep K part f).exists

/-- Uniqueness of `canonCoeffs K part f`. -/
theorem canonCoeffs_unique (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (f : Fin m → M) {a : (Fin p → ℕ) → ℤ}
    (ha_supp : ∀ i, i ∉ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) → a i = 0)
    (ha_eq : multiDimPoly K part f = ∑ i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j),
      (a i : ℚ) • ∏ j : Fin p,
        Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin p) ℚ)) (i j)) :
    a = canonCoeffs K part f :=
  (multiDimPoly_canonical_rep K part f).unique ⟨ha_supp, ha_eq⟩ (canonCoeffs_spec K part f)

/-- Support set `S(φ_M)` of nonzero canonical shifted-binomial indices inside
`Finset.Iic (fun j ↦ 2 * Order.blockCard part j)` (`main.tex:533`, repaired `2n_k`). -/
def canonSupport (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (f : Fin m → M) : Set (Fin p → ℕ) :=
  {i | i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) ∧ canonCoeffs K part f i ≠ 0}

/-- The set `S'` of all `i ∈ S` that are maximal with respect to at least one of the `p!`
permuted lexicographic orders `≤_{j₁,…,j_p}` (`main.tex:520–523`). -/
def permLexMaxSet {p : ℕ} (S : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {i ∈ S | ∃ π : Equiv.Perm (Fin p), ∀ k ∈ S, toLex (k ∘ π) ≤ toLex (i ∘ π)}

/-- Membership characterization for `permLexMaxSet S`. -/
theorem mem_permLexMaxSet_iff {p : ℕ} {S : Set (Fin p → ℕ)} {i : Fin p → ℕ} :
    i ∈ permLexMaxSet S ↔
      i ∈ S ∧ ∃ π : Equiv.Perm (Fin p), ∀ k ∈ S, toLex (k ∘ π) ≤ toLex (i ∘ π) := Iff.rfl

private lemma stdMultiFilt_le_shift {K σ : Type*} {p m₁ m₂ : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (f₁ : Fin m₁ → M) {f₂ : Fin m₂ → M}
    (hf₂ : Submodule.span (WeylAlgebra K σ) (Set.range f₂) = ⊤) :
    ∃ s : Fin p → ℕ, ∀ r : Fin p → ℕ,
      stdMultiFilt K part f₁ (Nat.cast ∘ r) ≤ stdMultiFilt K part f₂ (Nat.cast ∘ (r + s)) := by
  have hexh := isExcellentMultiFiltration_stdMultiFilt K part hf₂
  choose si hsi using fun i : Fin m₁ ↦ hexh.toIsMultiFiltration.exists_mem_nonneg (f₁ i)
  let s : Fin p → ℕ := fun j ↦ Finset.univ.sup fun i : Fin m₁ ↦ si i j
  refine ⟨s, fun r ↦ ?_⟩
  rw [stdMultiFilt_def]
  refine Finset.sum_induction _
    (fun T : Submodule K M ↦ T ≤ stdMultiFilt K part f₂ (Nat.cast ∘ (r + s)))
    (fun T₁ T₂ h₁ h₂ ↦ (Submodule.add_eq_sup T₁ T₂).symm ▸ sup_le h₁ h₂) bot_le fun i _ ↦ ?_
  rintro _ ⟨a, ha, rfl⟩
  have hfi : f₁ i ∈ stdMultiFilt K part f₂ (Nat.cast ∘ s) :=
    hexh.mono (fun j ↦ Int.ofNat_le.mpr (Finset.le_sup (f := fun i ↦ si i j)
      (Finset.mem_univ i))) (hsi i)
  have hsm := hexh.smul_mem (Nat.cast ∘ r) (Nat.cast ∘ s) a ha (f₁ i) hfi
  rw [show (Nat.cast ∘ (r + s) : Fin p → ℤ) = (Nat.cast ∘ r) + (Nat.cast ∘ s) from
    funext fun j ↦ by simp [Nat.cast_add]]
  exact hsm

/-- Mutual shift-boundedness of multivariate dimension polynomials associated with two finite
generating sets of `M` (`main.tex:540–548`). -/
theorem stdMultiFilt_eventually_shift_le {K σ : Type*} {p m₁ m₂ : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {f₁ : Fin m₁ → M} {f₂ : Fin m₂ → M}
    (hf₁ : Submodule.span (WeylAlgebra K σ) (Set.range f₁) = ⊤)
    (hf₂ : Submodule.span (WeylAlgebra K σ) (Set.range f₂) = ⊤) :
    ∃ s r₀ : Fin p → ℕ, ∀ r, r₀ ≤ r →
      MvPolynomial.eval (Nat.cast ∘ r) (multiDimPoly K part f₁) ≤
        MvPolynomial.eval (Nat.cast ∘ (r + s)) (multiDimPoly K part f₂) ∧
      MvPolynomial.eval (Nat.cast ∘ r) (multiDimPoly K part f₂) ≤
        MvPolynomial.eval (Nat.cast ∘ (r + s)) (multiDimPoly K part f₁) := by
  obtain ⟨s₁, hs₁⟩ := stdMultiFilt_le_shift part f₁ hf₂
  obtain ⟨s₂, hs₂⟩ := stdMultiFilt_le_shift part f₂ hf₁
  obtain ⟨z₁, hz₁⟩ := thm_4_2_i (K := K) part f₁
  obtain ⟨z₂, hz₂⟩ := thm_4_2_i (K := K) part f₂
  let s : Fin p → ℕ := fun j ↦ max (s₁ j) (s₂ j)
  let r₀ : Fin p → ℕ := fun j ↦ max (z₁ j).toNat (z₂ j).toNat
  refine ⟨s, r₀, fun r hr ↦ ?_⟩
  have hzr₁ : z₁ ≤ Nat.cast ∘ r := fun j ↦
    (Int.self_le_toNat (z₁ j)).trans (Int.ofNat_le.mpr ((le_max_left _ _).trans (hr j)))
  have hzr₂ : z₂ ≤ Nat.cast ∘ r := fun j ↦
    (Int.self_le_toNat (z₂ j)).trans (Int.ofNat_le.mpr ((le_max_right _ _).trans (hr j)))
  have hzrs₁ : z₁ ≤ Nat.cast ∘ (r + s) := fun j ↦
    (hzr₁ j).trans (Int.ofNat_le.mpr (Nat.le_add_right (r j) (s j)))
  have hzrs₂ : z₂ ≤ Nat.cast ∘ (r + s) := fun j ↦
    (hzr₂ j).trans (Int.ofNat_le.mpr (Nat.le_add_right (r j) (s j)))
  have hmon₁ : stdMultiFilt K part f₁ (Nat.cast ∘ r) ≤
      stdMultiFilt K part f₂ (Nat.cast ∘ (r + s)) :=
    (hs₁ r).trans ((isExcellentMultiFiltration_stdMultiFilt K part hf₂).mono fun j ↦
      Int.ofNat_le.mpr (Nat.add_le_add_left (le_max_left _ _) _))
  have hmon₂ : stdMultiFilt K part f₂ (Nat.cast ∘ r) ≤
      stdMultiFilt K part f₁ (Nat.cast ∘ (r + s)) :=
    (hs₂ r).trans ((isExcellentMultiFiltration_stdMultiFilt K part hf₁).mono fun j ↦
      Int.ofNat_le.mpr (Nat.add_le_add_left (le_max_right _ _) _))
  have _ := finite_stdMultiFilt (K := K) part f₁ (Nat.cast ∘ r)
  have _ := finite_stdMultiFilt (K := K) part f₂ (Nat.cast ∘ r)
  have _ := finite_stdMultiFilt (K := K) part f₁ (Nat.cast ∘ (r + s))
  have _ := finite_stdMultiFilt (K := K) part f₂ (Nat.cast ∘ (r + s))
  have heq₁ := hz₁ _ hzr₁; have heq₂ := hz₂ _ hzr₂
  have heqs₁ := hz₁ _ hzrs₁; have heqs₂ := hz₂ _ hzrs₂
  have hc : ∀ (x : ℕ) (P : MvPolynomial (Fin p) ℚ) (q : Fin p → ℕ),
      MvPolynomial.eval (Int.cast ∘ (Nat.cast ∘ q)) P = (x : ℚ) →
      MvPolynomial.eval (Nat.cast ∘ q) P = (x : ℚ) := fun x P q hq ↦ by
    simpa [Function.comp_def] using hq
  rw [hc _ _ _ heq₁.symm, hc _ _ _ heqs₂.symm, hc _ _ _ heq₂.symm, hc _ _ _ heqs₁.symm]
  exact ⟨Nat.cast_le.mpr (Submodule.finrank_mono hmon₁),
    Nat.cast_le.mpr (Submodule.finrank_mono hmon₂)⟩

private lemma multiDimPoly_ne_zero_of_nontrivial {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    multiDimPoly K part f ≠ 0 := by
  intro h0
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) part f
  let r : Fin p → ℕ := fun j ↦ (z₀ j).toNat
  have hzr : z₀ ≤ Nat.cast ∘ r := fun j ↦ Int.self_le_toNat (z₀ j)
  have heq := hz₀ _ hzr
  rw [h0, map_zero] at heq
  have h0fin : Module.finrank K (stdMultiFilt K part f (Nat.cast ∘ r)) = 0 := by exact_mod_cast heq
  have _ : Module.Finite K (stdMultiFilt K part f (Nat.cast ∘ r)) :=
    finite_stdMultiFilt (K := K) part f _
  have hne : stdMultiFilt K part f (Nat.cast ∘ r) ≠ ⊥ := by
    intro hbot
    have h0le := ((isExcellentMultiFiltration_stdMultiFilt K part hf).mono
      (fun j ↦ Int.natCast_nonneg (r j))).trans hbot.le
    exact stdMultiFilt_zero_ne_bot K part hf (le_antisymm h0le bot_le)
  exact hne (Submodule.finrank_eq_zero.mp h0fin)

private lemma multiDimPoly_eq_zero_of_subsingleton {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Subsingleton M]
    (f : Fin m → M) : multiDimPoly K part f = 0 :=
  (multiDimPoly_unique (K := K) part f (Q := 0) (s := 0) fun r _ ↦ by
    have hbot : stdMultiFilt K part f (Nat.cast ∘ r) = ⊥ := Subsingleton.elim _ _
    simp [hbot]).symm

/-- **Theorem 4.4 (`main.tex:530–534`, repaired `2 * Order.blockCard`)**: for any two finite
generating tuples `f₁, f₂` of `M`, the associated dimension polynomials `φ₁, φ₂` have identical
total degree `d`, identical top binomial coefficient `a_{2n₁,…,2n_p}`, identical `<_π`-maximal
canonical index set `S(φ_M)'` and corresponding coefficients, and identical homogeneous degree-`d`
component. -/
theorem thm_4_4 {K σ : Type*} {p m₁ m₂ : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {f₁ : Fin m₁ → M} {f₂ : Fin m₂ → M}
    (hf₁ : Submodule.span (WeylAlgebra K σ) (Set.range f₁) = ⊤)
    (hf₂ : Submodule.span (WeylAlgebra K σ) (Set.range f₂) = ⊤) :
    (multiDimPoly K part f₁).totalDegree = (multiDimPoly K part f₂).totalDegree ∧
      canonCoeffs K part f₁ (fun j ↦ 2 * Order.blockCard part j) =
        canonCoeffs K part f₂ (fun j ↦ 2 * Order.blockCard part j) ∧
      permLexMaxSet (canonSupport K part f₁) = permLexMaxSet (canonSupport K part f₂) ∧
      (∀ i ∈ permLexMaxSet (canonSupport K part f₁),
        canonCoeffs K part f₁ i = canonCoeffs K part f₂ i) ∧
      (multiDimPoly K part f₁).homogeneousComponent (multiDimPoly K part f₁).totalDegree =
        (multiDimPoly K part f₂).homogeneousComponent (multiDimPoly K part f₂).totalDegree := by
  let φ₁ := multiDimPoly K part f₁
  let φ₂ := multiDimPoly K part f₂
  let hshift := stdMultiFilt_eventually_shift_le part hf₁ hf₂
  have hhom := MvPolynomial.totalDegree_eq_and_homogeneousComponent_eq_of_eventually_shift_le
    (multiDimPoly_eventually_nonneg_mono (K := K) part f₁)
    (multiDimPoly_eventually_nonneg_mono (K := K) part f₂) hshift
  refine ⟨hhom.1, ?_, ?_, ?_, hhom.2⟩
  · rcases subsingleton_or_nontrivial M with hsub | hnt
    · have h0₁ : multiDimPoly K part f₁ = 0 := multiDimPoly_eq_zero_of_subsingleton part f₁
      have h0₂ : multiDimPoly K part f₂ = 0 := multiDimPoly_eq_zero_of_subsingleton part f₂
      have hc₁ : canonCoeffs K part f₁ = 0 :=
        (canonCoeffs_unique K part f₁ (fun _ _ ↦ rfl) (by simp [h0₁])).symm
      have hc₂ : canonCoeffs K part f₂ = 0 :=
        (canonCoeffs_unique K part f₂ (fun _ _ ↦ rfl) (by simp [h0₂])).symm
      simp [hc₁, hc₂]
    · have hne₁ : φ₁ ≠ 0 := multiDimPoly_ne_zero_of_nontrivial part hf₁
      obtain ⟨a₁, a₂, i₀, ha₁_s, ha₂_s, ha₁_eq, ha₂_eq, _, _, hi₀_eq, hmax₁, hmax₂⟩ :=
        MvPolynomial.exists_permLex_max_upperChoose_eq_of_eventually_shift_le
          (Equiv.refl (Fin p)) hne₁ (isNumericalPoly_multiDimPoly K part f₁)
          (isNumericalPoly_multiDimPoly K part f₂)
          (degreeOf_multiDimPoly_le K part f₁) (degreeOf_multiDimPoly_le K part f₂)
          (multiDimPoly_eventually_nonneg_mono (K := K) part f₁)
          (multiDimPoly_eventually_nonneg_mono (K := K) part f₂) hshift
      have hca₁ := canonCoeffs_unique K part f₁ ha₁_s ha₁_eq
      have hca₂ := canonCoeffs_unique K part f₂ ha₂_s ha₂_eq
      let top : Fin p → ℕ := fun j ↦ 2 * Order.blockCard part j
      have htop_mem : top ∈ Finset.Iic top := Finset.mem_Iic.mpr le_rfl
      have hi_le_top : ∀ i ∈ Finset.Iic top, toLex (i ∘ Equiv.refl (Fin p)) ≤
          toLex (top ∘ Equiv.refl (Fin p)) := fun i hi ↦ by
        by_cases heq : i = top
        · subst heq; exact le_rfl
        · refine le_of_lt ?_
          have hne : ∃ j, i j < top j := by
            by_contra! hge; exact heq (funext fun j ↦ le_antisymm (Finset.mem_Iic.mp hi j) (hge j))
          let S_lt := Finset.univ.filter fun j ↦ i j < top j
          have hS_ne : S_lt.Nonempty :=
            let ⟨j, hj⟩ := hne; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          let j₀ := S_lt.min' hS_ne
          have hj₀_mem := Finset.mem_filter.mp (S_lt.min'_mem hS_ne)
          refine ⟨j₀, fun j hj ↦ ?_, hj₀_mem.2⟩
          have hnot : ¬ (i j < top j) := fun hlt ↦
            not_lt_of_ge (S_lt.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)) hj
          exact le_antisymm (Finset.mem_Iic.mp hi j) (not_lt.mp hnot)
      change canonCoeffs K part f₁ top = canonCoeffs K part f₂ top
      rw [← hca₁, ← hca₂]
      by_cases h1 : a₁ top = 0 <;> by_cases h2 : a₂ top = 0
      · rw [h1, h2]
      · have hle : toLex (top ∘ Equiv.refl (Fin p)) ≤ toLex (i₀ ∘ Equiv.refl (Fin p)) :=
          hmax₂ top htop_mem h2
        have htop_eq : i₀ = top := by
          have heq := le_antisymm (hi_le_top i₀ ‹_›) hle
          funext j; exact congrFun (congrArg ofLex heq) j
        rw [← htop_eq]; exact hi₀_eq
      · have hle : toLex (top ∘ Equiv.refl (Fin p)) ≤ toLex (i₀ ∘ Equiv.refl (Fin p)) :=
          hmax₁ top htop_mem h1
        have htop_eq : i₀ = top := by
          have heq := le_antisymm (hi_le_top i₀ ‹_›) hle
          funext j; exact congrFun (congrArg ofLex heq) j
        rw [← htop_eq]; exact hi₀_eq
      · have hle : toLex (top ∘ Equiv.refl (Fin p)) ≤ toLex (i₀ ∘ Equiv.refl (Fin p)) :=
          hmax₁ top htop_mem h1
        have htop_eq : i₀ = top := by
          have heq := le_antisymm (hi_le_top i₀ ‹_›) hle
          funext j; exact congrFun (congrArg ofLex heq) j
        rw [← htop_eq]; exact hi₀_eq
  · have hone : ∀ (mA mB : ℕ) (gA : Fin mA → M) (gB : Fin mB → M),
        Submodule.span (WeylAlgebra K σ) (Set.range gA) = ⊤ →
        Submodule.span (WeylAlgebra K σ) (Set.range gB) = ⊤ →
        ∀ i ∈ permLexMaxSet (canonSupport K part gA),
          i ∈ permLexMaxSet (canonSupport K part gB) ∧
            canonCoeffs K part gA i = canonCoeffs K part gB i := by
      intro mA mB gA gB hgA hgB i ⟨hi_mem, π, hi_max⟩
      rcases subsingleton_or_nontrivial M with hsub | hnt
      · have h0 : multiDimPoly K part gA = 0 := multiDimPoly_eq_zero_of_subsingleton part gA
        have hc : canonCoeffs K part gA = 0 :=
          (canonCoeffs_unique K part gA (fun _ _ ↦ rfl) (by simp [h0])).symm
        exact absurd (hc ▸ rfl : canonCoeffs K part gA i = 0) hi_mem.2
      · have hneA : multiDimPoly K part gA ≠ 0 := multiDimPoly_ne_zero_of_nontrivial part hgA
        obtain ⟨aA, aB, i₀, haA_s, haB_s, haA_eq, haB_eq, hi₀_mem, hi₀_ne, hi₀_eq, hmaxA, hmaxB⟩ :=
          MvPolynomial.exists_permLex_max_upperChoose_eq_of_eventually_shift_le π hneA
            (isNumericalPoly_multiDimPoly K part gA) (isNumericalPoly_multiDimPoly K part gB)
            (degreeOf_multiDimPoly_le K part gA) (degreeOf_multiDimPoly_le K part gB)
            (multiDimPoly_eventually_nonneg_mono (K := K) part gA)
            (multiDimPoly_eventually_nonneg_mono (K := K) part gB)
            (stdMultiFilt_eventually_shift_le part hgA hgB)
        have hcaA := canonCoeffs_unique K part gA haA_s haA_eq
        have hcaB := canonCoeffs_unique K part gB haB_s haB_eq
        subst hcaA; subst hcaB
        have hle1 : toLex (i₀ ∘ π) ≤ toLex (i ∘ π) := hi_max i₀ ⟨hi₀_mem, hi₀_ne⟩
        have hle2 : toLex (i ∘ π) ≤ toLex (i₀ ∘ π) := hmaxA i hi_mem.1 hi_mem.2
        have hii₀ : i = i₀ := by
          have heq := le_antisymm hle1 hle2
          funext j; exact Eq.symm (by simpa using congrFun (congrArg ofLex heq) (π.symm j))
        subst hii₀
        refine ⟨⟨⟨hi₀_mem, fun h ↦ hi₀_ne (hi₀_eq.trans h)⟩, π, fun k hk ↦ hmaxB k hk.1 hk.2⟩,
          hi₀_eq⟩
    ext i; exact ⟨fun h ↦ (hone m₁ m₂ f₁ f₂ hf₁ hf₂ i h).1,
      fun h ↦ (hone m₂ m₁ f₂ f₁ hf₂ hf₁ i h).1⟩
  · rcases subsingleton_or_nontrivial M with hsub | hnt
    · intro i ⟨hi_mem, _⟩
      have h0 : multiDimPoly K part f₁ = 0 := multiDimPoly_eq_zero_of_subsingleton part f₁
      have hc : canonCoeffs K part f₁ = 0 :=
        (canonCoeffs_unique K part f₁ (fun _ _ ↦ rfl) (by simp [h0])).symm
      exact absurd (hc ▸ rfl : canonCoeffs K part f₁ i = 0) hi_mem.2
    · intro i ⟨hi_mem, π, hi_max⟩
      have hne₁ : φ₁ ≠ 0 := multiDimPoly_ne_zero_of_nontrivial part hf₁
      obtain ⟨a₁, a₂, i₀, ha₁_s, ha₂_s, ha₁_eq, ha₂_eq, hi₀_mem, hi₀_ne, hi₀_eq, hmax₁, _⟩ :=
        MvPolynomial.exists_permLex_max_upperChoose_eq_of_eventually_shift_le π hne₁
          (isNumericalPoly_multiDimPoly K part f₁) (isNumericalPoly_multiDimPoly K part f₂)
          (degreeOf_multiDimPoly_le K part f₁) (degreeOf_multiDimPoly_le K part f₂)
          (multiDimPoly_eventually_nonneg_mono (K := K) part f₁)
          (multiDimPoly_eventually_nonneg_mono (K := K) part f₂) hshift
      have hca₁ := canonCoeffs_unique K part f₁ ha₁_s ha₁_eq
      have hca₂ := canonCoeffs_unique K part f₂ ha₂_s ha₂_eq
      subst hca₁; subst hca₂
      have heq : i = i₀ := by
        have hle := le_antisymm (hi_max i₀ ⟨hi₀_mem, hi₀_ne⟩) (hmax₁ i hi_mem.1 hi_mem.2)
        funext j; exact Eq.symm (by simpa using congrFun (congrArg ofLex hle) (π.symm j))
      exact heq ▸ hi₀_eq

/-- **Erratum #3a counterexample (`main.tex:532–534`)**: on the free cyclic `A₁(ℚ)`-module
`WeylAlgebra ℚ (Fin 1)` with `part = id`, `Order.blockCard part 0 = 1`, yet `multiDimPoly`
equals `Ring.choose (X 0 + 2) 2`, so `(multiDimPoly ℚ part f).degreeOf 0 = 2 > 1` and
`canonCoeffs ℚ part f ![2] = 1 ≠ 0` exceeds the `i_k ≤ n_k` range in `main.tex:532–534`. -/
theorem erratum3_blockCard_upperBound_counterexample :
    let part : Fin 1 → Fin 1 := id
    let f : Fin 1 → WeylAlgebra ℚ (Fin 1) := ![1]
    multiDimPoly ℚ part f = Ring.choose (MvPolynomial.X 0 + 2) 2 ∧
      Order.blockCard part 0 < (multiDimPoly ℚ part f).degreeOf 0 ∧
      canonCoeffs ℚ part f ![2] = 1 ∧ Order.blockCard part 0 < (![2] : Fin 1 → ℕ) 0 := by
  intro part f
  let P : MvPolynomial (Fin 1) ℚ := Ring.choose (MvPolynomial.X 0 + 2) 2
  have hbc : Order.blockCard part 0 = 1 := by rw [Order.blockCard_def]; decide
  have heq : multiDimPoly ℚ part f = P := by
    refine (multiDimPoly_unique (K := ℚ) part f (s := 0) fun r _ ↦ ?_).symm
    have hst : stdMultiFilt ℚ part f (Nat.cast ∘ r) = weylMultiFilt ℚ part (Nat.cast ∘ r) := by
      rw [stdMultiFilt_def, Fin.sum_univ_one]
      ext w; change w ∈ (weylMultiFilt ℚ part (Nat.cast ∘ r)).map
        ((LinearMap.toSpanSingleton (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1))
          1).restrictScalars ℚ) ↔ _
      simp
    rw [hst]
    have hfin := finrank_weylMultiFilt ℚ part (r := Nat.cast ∘ r) (fun _ ↦ Int.natCast_nonneg _)
    rw [Fin.prod_univ_one, hbc, mul_one] at hfin
    rw [hfin]
    have hev : MvPolynomial.eval (Nat.cast ∘ r) P = ((r 0 + 2).choose 2 : ℚ) := by
      simp only [P, Ring.map_choose, map_add, MvPolynomial.eval_X, map_ofNat, Function.comp_apply]
      rw [show (r 0 : ℚ) + 2 = ((r 0 + 2 : ℕ) : ℚ) by norm_cast,
        ← Ring.choose_natCast (R := ℚ) (r 0 + 2) 2]
    simpa [Function.comp_def] using hev.symm
  have hP_eq : P = (2 : ℚ)⁻¹ • (MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 0 + 2) := by
    have h2 : Nat.factorial 2 • P = (MvPolynomial.X 0 + 2) * (MvPolynomial.X 0 + 1) := by
      rw [← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_right,
        descPochhammer_one]
      simp only [Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_sub,
        Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [Nat.factorial_two, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] at h2
    calc P = (2 : ℚ)⁻¹ • ((2 : ℚ) • P) := by rw [inv_smul_smul₀ (by norm_num)]
      _ = (2 : ℚ)⁻¹ • (MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 0 + 2) := by rw [h2]; ring
  have hdeg : P.degreeOf 0 = 2 := by
    rw [hP_eq, MvPolynomial.smul_eq_C_mul]
    have hcoeff_m : ∀ m : Fin 1 →₀ ℕ,
        (MvPolynomial.C (2 : ℚ)⁻¹ *
          (MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 0 + 2 : MvPolynomial (Fin 1) ℚ)).coeff m =
        (2 : ℚ)⁻¹ * ((if m = Finsupp.single 0 2 then 1 else 0) +
          3 * (if m = Finsupp.single 0 1 then 1 else 0) +
          2 * (if m = 0 then 1 else 0)) := fun m ↦ by
      rw [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.coeff_X_pow,
        show (3 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
          MvPolynomial.C 3 * MvPolynomial.X 0 from by rw [map_ofNat],
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        show (2 : MvPolynomial (Fin 1) ℚ) = MvPolynomial.C 2 from by rw [map_ofNat],
        MvPolynomial.coeff_C]
      simp only [eq_comm]; split_ifs <;> ring
    refine le_antisymm ?_ ?_
    · rw [MvPolynomial.degreeOf_le_iff]; intro m hm
      rw [MvPolynomial.mem_support_iff, hcoeff_m] at hm
      by_contra! hgt
      have hne2 : m ≠ Finsupp.single 0 2 := fun h ↦ by subst h; simp at hgt
      have hne1 : m ≠ Finsupp.single 0 1 := fun h ↦ by subst h; simp at hgt
      have hne0 : m ≠ 0 := fun h ↦ by subst h; simp at hgt
      simp [hne2, hne1, hne0] at hm
    · refine (MvPolynomial.le_degreeOf_of_mem_support (s := Finsupp.single 0 2) _ ?_).trans_eq'
        (by simp)
      rw [MvPolynomial.mem_support_iff, hcoeff_m]
      have h1 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (· 0) h; simp at this
      have h0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := fun h ↦ by
        have := congrArg (· 0) h; simp at this
      simp [h1, h0]
  have hcanon : canonCoeffs ℚ part f ![2] = 1 := by
    let a : (Fin 1 → ℕ) → ℤ := fun i ↦ if i = ![2] then 1 else 0
    have ha_supp : ∀ i, i ∉ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) → a i = 0 :=
      fun i hi ↦ by
        dsimp only [a]; split_ifs with h
        · subst h; exfalso; apply hi; rw [Finset.mem_Iic]; intro j
          fin_cases j; simp [hbc]
        · rfl
    have ha_eq : multiDimPoly ℚ part f = ∑ i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j),
        (a i : ℚ) • ∏ j : Fin 1,
          Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin 1) ℚ)) (i j) := by
      have hmem : (![2] : Fin 1 → ℕ) ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) := by
        rw [Finset.mem_Iic]; intro j; fin_cases j; simp [hbc]
      rw [heq, Finset.sum_eq_single ![2] (fun i _ hi ↦ by simp [a, hi]) (fun h ↦ (h hmem).elim)]
      simp [a, P]
    rw [← canonCoeffs_unique ℚ part f ha_supp ha_eq]; simp [a]
  refine ⟨heq, ?_, hcanon, ?_⟩
  · rw [heq, hdeg, hbc]; decide
  · rw [hbc]; decide

/-- **Erratum #3b proof-gap witness (`main.tex:553–554`)**: `P = X₀² + X₀ X₁ + X₁²` and
`Q = X₀² + 2 X₀ X₁ + X₁²` have the exact same `<_π`-maximal monomial of total degree `2` with
equal coefficients for every `π : Equiv.Perm (Fin 2)` (`X₀²` and `X₁²`), yet their degree-`2`
homogeneous components are distinct. -/
theorem erratum3_proof_gap_witness :
    let P : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
    let Q : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
    P.totalDegree = 2 ∧ Q.totalDegree = 2 ∧
      (∀ π : Equiv.Perm (Fin 2), ∃ m : Fin 2 → ℕ, (m 0 + m 1 = 2) ∧
        P.coeff (Finsupp.equivFunOnFinite.symm m) = Q.coeff (Finsupp.equivFunOnFinite.symm m) ∧
        P.coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0 ∧
        (∀ m' : Fin 2 → ℕ, (m' 0 + m' 1 = 2) →
          P.coeff (Finsupp.equivFunOnFinite.symm m') ≠ 0 →
            toLex (m' ∘ π) ≤ toLex (m ∘ π)) ∧
        (∀ m' : Fin 2 → ℕ, (m' 0 + m' 1 = 2) →
          Q.coeff (Finsupp.equivFunOnFinite.symm m') ≠ 0 →
            toLex (m' ∘ π) ≤ toLex (m ∘ π))) ∧
      P.homogeneousComponent 2 ≠ Q.homogeneousComponent 2 := by
  intro P Q
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hx11 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.monomial m11 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hP_eq : P = MvPolynomial.monomial m02 1 + MvPolynomial.monomial m11 1 +
      MvPolynomial.monomial m20 1 := by
    simp [P, m02, m20, MvPolynomial.X_pow_eq_monomial, hx11]
  have hQ_eq : Q = MvPolynomial.monomial m02 1 + MvPolynomial.monomial m11 2 +
      MvPolynomial.monomial m20 1 := by
    dsimp only [Q]
    rw [show (2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.monomial m11 2 by
      rw [mul_assoc, hx11, show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 from rfl,
        MvPolynomial.C_mul_monomial, mul_one]]
    simp [m02, m20, MvPolynomial.X_pow_eq_monomial]
  have hne01 : m02 ≠ m11 := fun h ↦ by have := congrArg (· 0) h; simp [m02, m11] at this
  have hne02 : m02 ≠ m20 := fun h ↦ by have := congrArg (· 0) h; simp [m02, m20] at this
  have hne12 : m11 ≠ m20 := fun h ↦ by have := congrArg (· 0) h; simp [m11, m20] at this
  have hcoeffP : ∀ m, P.coeff m = if m = m02 then 1 else if m = m11 then 1 else
      if m = m20 then 1 else 0 := fun m ↦ by
    rw [hP_eq, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases h0 : m = m02
    · subst h0; simp [hne01.symm, hne02.symm]
    · by_cases h1 : m = m11
      · subst h1; simp [hne01, hne12.symm]
      · by_cases h2 : m = m20
        · subst h2; simp [hne02, hne12]
        · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  have hcoeffQ : ∀ m, Q.coeff m = if m = m02 then 1 else if m = m11 then 2 else
      if m = m20 then 1 else 0 := fun m ↦ by
    rw [hQ_eq, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases h0 : m = m02
    · subst h0; simp [hne01.symm, hne02.symm]
    · by_cases h1 : m = m11
      · subst h1; simp [hne01, hne01.symm, hne12.symm]
      · by_cases h2 : m = m20
        · subst h2; simp [hne02, hne02.symm, hne12, hne12.symm]
        · simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  have hdeg02 : m02.sum (fun _ e ↦ e) = 2 := by simp [m02]
  have hdeg11 : m11.degree = 2 := by simp [m11, map_add]
  have hdegP : P.totalDegree = 2 := by
    have hsupp : m02 ∈ P.support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeffP]; simp)
    refine le_antisymm ?_ ((le_of_eq hdeg02.symm).trans (MvPolynomial.le_totalDegree hsupp))
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff, hcoeffP] at hm
    split_ifs at hm with h0 h1 h2
    · subst h0; simp [m02]
    · subst h1; exact hdeg11.le
    · subst h2; simp [m20]
    · exact absurd rfl hm
  have hdegQ : Q.totalDegree = 2 := by
    have hsupp : m02 ∈ Q.support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeffQ]; simp)
    refine le_antisymm ?_ ((le_of_eq hdeg02.symm).trans (MvPolynomial.le_totalDegree hsupp))
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff, hcoeffQ] at hm
    split_ifs at hm with h0 h1 h2
    · subst h0; simp [m02]
    · subst h1; exact hdeg11.le
    · subst h2; simp [m20]
    · exact absurd rfl hm
  refine ⟨hdegP, hdegQ, fun π ↦ ?_, fun heq ↦ ?_⟩
  · have hpi : π = Equiv.refl (Fin 2) ∨ π = Equiv.swap (0 : Fin 2) 1 := by
      obtain ⟨i0, hi0⟩ : ∃ x, π 0 = x := ⟨π 0, rfl⟩
      obtain ⟨i1, hi1⟩ : ∃ x, π 1 = x := ⟨π 1, rfl⟩
      fin_cases i0 <;> fin_cases i1
      · exact absurd (π.injective (hi0.trans hi1.symm)) (by decide)
      · left; ext j; fin_cases j <;> simp [hi0, hi1]
      · right; ext j; fin_cases j <;> simp [hi0, hi1]
      · exact absurd (π.injective (hi0.trans hi1.symm)) (by decide)
    have hcase : ∀ (k₀ : Fin 2 → ℕ) (hk₀ : k₀ 0 + k₀ 1 = 2)
        (h_id : P.coeff (Finsupp.equivFunOnFinite.symm k₀) = 1 ∧
          Q.coeff (Finsupp.equivFunOnFinite.symm k₀) = 1)
        (hmax : ∀ m' : Fin 2 → ℕ, (m' 0 + m' 1 = 2) →
          (m' = Finsupp.equivFunOnFinite m02 ∨ m' = Finsupp.equivFunOnFinite m11 ∨
            m' = Finsupp.equivFunOnFinite m20) →
          toLex (m' ∘ π) ≤ toLex (k₀ ∘ π)),
        ∃ m : Fin 2 → ℕ, (m 0 + m 1 = 2) ∧
          P.coeff (Finsupp.equivFunOnFinite.symm m) = Q.coeff (Finsupp.equivFunOnFinite.symm m) ∧
          P.coeff (Finsupp.equivFunOnFinite.symm m) ≠ 0 ∧
          (∀ m' : Fin 2 → ℕ, (m' 0 + m' 1 = 2) →
            P.coeff (Finsupp.equivFunOnFinite.symm m') ≠ 0 → toLex (m' ∘ π) ≤ toLex (m ∘ π)) ∧
          (∀ m' : Fin 2 → ℕ, (m' 0 + m' 1 = 2) →
            Q.coeff (Finsupp.equivFunOnFinite.symm m') ≠ 0 → toLex (m' ∘ π) ≤ toLex (m ∘ π)) := by
      intro k₀ hk₀ h_id hmax
      have hc : ∀ (F : MvPolynomial (Fin 2) ℚ) (hF : ∀ m, F.coeff m ≠ 0 → m = m02 ∨ m = m11 ∨
          m = m20) (m' : Fin 2 → ℕ), (m' 0 + m' 1 = 2) →
          F.coeff (Finsupp.equivFunOnFinite.symm m') ≠ 0 → toLex (m' ∘ π) ≤ toLex (k₀ ∘ π) := by
        intro F hF m' hm' hne
        refine hmax m' hm' ?_
        rcases hF _ hne with h | h | h
        · left; exact (Equiv.symm_apply_eq Finsupp.equivFunOnFinite).mp h
        · right; left; exact (Equiv.symm_apply_eq Finsupp.equivFunOnFinite).mp h
        · right; right; exact (Equiv.symm_apply_eq Finsupp.equivFunOnFinite).mp h
      refine ⟨k₀, hk₀, h_id.1.trans h_id.2.symm, by rw [h_id.1]; norm_num,
        hc P (fun m hm ↦ by rw [hcoeffP] at hm; split_ifs at hm <;> simp_all),
        hc Q (fun m hm ↦ by rw [hcoeffQ] at hm; split_ifs at hm <;> simp_all)⟩
    have hm02 : Finsupp.equivFunOnFinite m02 = ![2, 0] := by ext i; fin_cases i <;> simp [m02]
    have hm20 : Finsupp.equivFunOnFinite m20 = ![0, 2] := by ext i; fin_cases i <;> simp [m20]
    rcases hpi with rfl | rfl
    · refine hcase ![2, 0] rfl ⟨by simp [hcoeffP, show Finsupp.equivFunOnFinite.symm ![2, 0] =
        m02 from hm02 ▸ Finsupp.equivFunOnFinite.symm_apply_apply m02], by simp [hcoeffQ,
        show Finsupp.equivFunOnFinite.symm ![2, 0] = m02 from
          hm02 ▸ Finsupp.equivFunOnFinite.symm_apply_apply m02]⟩ ?_
      rintro m' _ (rfl | rfl | rfl)
      · rw [hm02]
      · exact le_of_lt ⟨0, fun j hj ↦ by fin_cases j <;> simp at hj, by simp [m11]⟩
      · exact le_of_lt ⟨0, fun j hj ↦ by fin_cases j <;> simp at hj, by simp [m20]⟩
    · refine hcase ![0, 2] rfl ⟨by simp [hcoeffP, hne02.symm, hne12.symm,
        show Finsupp.equivFunOnFinite.symm ![0, 2] = m20 from
          hm20 ▸ Finsupp.equivFunOnFinite.symm_apply_apply m20], by simp [hcoeffQ, hne02.symm,
        hne12.symm, show Finsupp.equivFunOnFinite.symm ![0, 2] = m20 from
          hm20 ▸ Finsupp.equivFunOnFinite.symm_apply_apply m20]⟩ ?_
      rintro m' _ (rfl | rfl | rfl)
      · exact le_of_lt ⟨0, fun j hj ↦ by fin_cases j <;> simp at hj, by simp [m02]⟩
      · exact le_of_lt ⟨0, fun j hj ↦ by fin_cases j <;> simp at hj, by simp [m11]⟩
      · rw [hm20]
  · have hc := congrArg (fun f : MvPolynomial (Fin 2) ℚ ↦ f.coeff m11) heq
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent] at hc
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdeg11 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hdeg11 h), hcoeffP m11, hcoeffQ m11] at hc
    simp only [hne01.symm, ite_false, ite_true] at hc; norm_num at hc

end Theorem4_4

/-! ### Example 4.5 and Erratum #4 -/

section Example4_5

/-- Defining relation generator `(x₀^α ∂₁^β + x₁^γ ∂₀^α) e₀` of `Example 4.5`
(`main.tex:566–569`). -/
noncomputable def ex45Gen (K : Type*) [CommRing K] (α β γ : ℕ) : FreeWeyl K (Fin 2) 1 :=
  (X K (0 : Fin 2) ^ α * D K (1 : Fin 2) ^ β + X K (1 : Fin 2) ^ γ * D K (0 : Fin 2) ^ α) •
    freeWeylBasis K (Fin 2) 1 0

/-- Relation submodule `A₂(K) · ex45Gen` (`main.tex:568–569`). -/
noncomputable def ex45Sub (K : Type*) [CommRing K] (α β γ : ℕ) :
    Submodule (WeylAlgebra K (Fin 2)) (FreeWeyl K (Fin 2) 1) :=
  Submodule.span (WeylAlgebra K (Fin 2)) {ex45Gen K α β γ}

/-- Quotient module `M = E / N` of `Example 4.5` (`main.tex:563–569`). -/
abbrev Ex45Mod (K : Type*) [CommRing K] (α β γ : ℕ) : Type _ :=
  FreeWeyl K (Fin 2) 1 ⧸ ex45Sub K α β γ

/-- Cyclic generator `f` (`1`-tuple) of `Ex45Mod K α β γ` (`main.tex:563–564`). -/
noncomputable def ex45Cyclic (K : Type*) [CommRing K] (α β γ : ℕ) :
    Fin 1 → Ex45Mod K α β γ :=
  ![Submodule.Quotient.mk (freeWeylBasis K (Fin 2) 1 0)]

/-- `ex45Cyclic` generates `Ex45Mod K α β γ` over `WeylAlgebra K (Fin 2)`. -/
theorem ex45Cyclic_span_eq_top (K : Type*) [CommRing K] (α β γ : ℕ) :
    Submodule.span (WeylAlgebra K (Fin 2)) (Set.range (ex45Cyclic K α β γ)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hu : u = u 0 • freeWeylBasis K (Fin 2) 1 0 := by
    ext i; fin_cases i; simp [freeWeylBasis_apply]
  rw [hu, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Exact kernel identification: `ker (freeWeylEval K (Fin 2) (ex45Cyclic K α β γ)) = ex45Sub`. -/
theorem ker_freeWeylEval_ex45Cyclic (K : Type*) [CommRing K] (α β γ : ℕ) :
    LinearMap.ker (freeWeylEval K (Fin 2) (ex45Cyclic K α β γ)) = ex45Sub K α β γ := by
  ext u
  have hev : freeWeylEval K (Fin 2) (ex45Cyclic K α β γ) u = Submodule.Quotient.mk u := by
    have hu : u = u 0 • freeWeylBasis K (Fin 2) 1 0 := by
      ext i; fin_cases i; simp [freeWeylBasis_apply]
    rw [freeWeylEval_apply, Fin.sum_univ_one]
    change u 0 • Submodule.Quotient.mk (freeWeylBasis K (Fin 2) 1 0) = _
    rw [← Submodule.Quotient.mk_smul, ← hu]
  rw [LinearMap.mem_ker, hev, Submodule.Quotient.mk_eq_zero]

private noncomputable def ex45Theta1 (α β : ℕ) : WeylMonomial (Fin 2) :=
  (Finsupp.single 0 α, Finsupp.single 1 β)

private noncomputable def ex45Theta2 (α γ : ℕ) : WeylMonomial (Fin 2) :=
  (Finsupp.single 1 γ, Finsupp.single 0 α)

private lemma ex45Gen_eq (K : Type*) [CommRing K] (α β γ : ℕ) :
    ex45Gen K α β γ = freeTermBasis K (Fin 2) 1 (ex45Theta1 α β, 0) +
      freeTermBasis K (Fin 2) 1 (ex45Theta2 α γ, 0) := by
  rw [ex45Gen, add_smul, freeTermBasis_eq_smul_freeWeylBasis,
    freeTermBasis_eq_smul_freeWeylBasis, universalPbwBasis_apply, universalPbwBasis_apply]
  simp only [ex45Theta1, ex45Theta2, XMonomial_single, DMonomial_single]

private lemma ex45Theta_ne {α β γ : ℕ} (hγ : β < γ) : ex45Theta1 α β ≠ ex45Theta2 α γ := by
  intro h; have h1 := congrArg (fun θ : WeylMonomial (Fin 2) ↦ θ.1 1) h
  simp [ex45Theta1, ex45Theta2] at h1; omega

private lemma ex45_monLT_of_lt {α β γ : ℕ} (hγ : β < γ) (j : Fin 2) :
    monLT (id : Fin 2 → Fin 2) j (ex45Theta1 α β) (ex45Theta2 α γ) := by
  have hb1 : ∀ i : Fin 2, monBlockOrder (id : Fin 2 → Fin 2) i (ex45Theta1 α β) =
      if i = 0 then α else β := fun i ↦ by
    fin_cases i <;> simp [ex45Theta1, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def,
      Finsupp.single_apply]
  have hb2 : ∀ i : Fin 2, monBlockOrder (id : Fin 2 → Fin 2) i (ex45Theta2 α γ) =
      if i = 0 then α else γ := fun i ↦ by
    fin_cases i <;> simp [ex45Theta2, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def,
      Finsupp.single_apply]
  rw [monLT_iff]; fin_cases j
  · right; refine ⟨by simp [hb1, hb2], Or.inl ?_⟩
    exact ⟨1, fun k hk ↦ by fin_cases k <;> simp_all, by simp [hb1, hb2, hγ]⟩
  · left; simp [hb1, hb2, hγ]

private lemma ex45Gen_ne_zero (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    ex45Gen K α β γ ≠ 0 := by
  intro h0
  have hc := congrArg (termCoeff K · (ex45Theta2 α γ, 0)) h0
  rw [ex45Gen_eq, termCoeff_add, termCoeff_freeTermBasis, termCoeff_freeTermBasis_self,
    termCoeff_zero] at hc
  split_ifs at hc with h
  · exact absurd (Prod.ext_iff.mp h).1 (ex45Theta_ne hγ)
  · rw [zero_add] at hc; exact one_ne_zero hc

private lemma ex45Gen_leader (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ)
    (hg : ex45Gen K α β γ ≠ 0) (j : Fin 2) :
    leader K (id : Fin 2 → Fin 2) j hg = (ex45Theta2 α γ, 0) := by
  have hmem : (ex45Theta2 α γ, 0) ∈ termSupport K (ex45Gen K α β γ) := by
    rw [mem_termSupport_iff, ex45Gen_eq, termCoeff_add, termCoeff_freeTermBasis,
      termCoeff_freeTermBasis_self]
    split_ifs with h
    · exact absurd (Prod.ext_iff.mp h).1 (ex45Theta_ne hγ)
    · rw [zero_add]; exact one_ne_zero
  refine eq_leader_of_mem_of_forall _ hmem fun w hw ↦ ?_
  rw [mem_termSupport_iff, ex45Gen_eq, termCoeff_add, termCoeff_freeTermBasis,
    termCoeff_freeTermBasis] at hw
  by_cases h1 : (ex45Theta1 α β, 0) = w
  · subst h1; left; exact (termLT_iff id j _ _).mpr (Or.inl (ex45_monLT_of_lt hγ j))
  · by_cases h2 : (ex45Theta2 α γ, 0) = w
    · subst h2; right; rfl
    · simp [h1, h2] at hw

/-- **Example 4.5 Gröbner basis (`main.tex:569`)**: `{ex45Gen K α β γ}` is a generalized
Gröbner basis of `ker (freeWeylEval K (Fin 2) (ex45Cyclic K α β γ))` with respect to `<₀, <₁`. -/
theorem ex45_isMultiGrobnerBasis (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    IsMultiGrobnerBasis K (id : Fin 2 → Fin 2)
      (LinearMap.ker (freeWeylEval K (Fin 2) (ex45Cyclic K α β γ)))
      ({ex45Gen K α β γ} : Finset (FreeWeyl K (Fin 2) 1)) := by
  classical
  rw [ker_freeWeylEval_ex45Cyclic, ex45Sub, isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero]
  let N := Submodule.span (WeylAlgebra K (Fin 2)) ({ex45Gen K α β γ} : Set (FreeWeyl K (Fin 2) 1))
  let G : Finset (FreeWeyl K (Fin 2) 1) := {ex45Gen K α β γ}
  have hGne : ∀ g ∈ G, g ≠ 0 := fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]; exact ex45Gen_ne_zero K hγ
  have h1 : IsMultiGrobnerBasisFrom K (id : Fin 2 → Fin 2) 1 ∅ N G := by
    refine isMultiGrobnerBasisFrom_last id N G (by simp [N, G]) hGne (by simp [N, G])
      fun g₁ hg₁ h1 g₂ hg₂ h2 ↦ ?_
    obtain rfl := Finset.mem_singleton.mp hg₁
    obtain rfl := Finset.mem_singleton.mp hg₂
    rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0
  have hf0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = Finset.univ.erase 0 := by
    ext i; simp [Fin.pos_iff_ne_zero]
  have hf1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; exact Fin.le_last i
  rw [← hf0]
  refine prop_3_7 id 0 (by decide) N G (fun k hk ↦ ?_) fun g₁ hg₁ h1' g₂ hg₂ h2' ↦ ?_
  · have hk1 : k = 1 := by fin_cases k <;> simp_all
    subst hk1; rw [hf1]; exact h1
  · obtain rfl := Finset.mem_singleton.mp hg₁
    obtain rfl := Finset.mem_singleton.mp hg₂
    rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0

/-- **Example 4.5 multivariate dimension polynomial (`main.tex:570–571`)**:
`φ_M(t₀, t₁) = C(t₀ + 2, 2) C(t₁ + 2, 2) - C(t₀ + 2 - α, 2) C(t₁ + 2 - γ, 2)`. -/
theorem multiDimPoly_ex45Cyclic (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    multiDimPoly K (id : Fin 2 → Fin 2) (ex45Cyclic K α β γ) =
      Ring.choose (MvPolynomial.X 0 + 2) 2 * Ring.choose (MvPolynomial.X 1 + 2) 2 -
        Ring.choose (MvPolynomial.X 0 + 2 - (α : MvPolynomial (Fin 2) ℚ)) 2 *
          Ring.choose (MvPolynomial.X 1 + 2 - (γ : MvPolynomial (Fin 2) ℚ)) 2 := by
  classical
  let g := ex45Gen K α β γ
  have hgb := ex45_isMultiGrobnerBasis K (α := α) hγ
  rw [multiDimPoly_eq_dimPolyU id (ex45Cyclic K α β γ) hgb, dimPolyU_def, Fin.sum_univ_one]
  have hgne : g ≠ 0 := ex45Gen_ne_zero K hγ
  have hcomp : componentGen K (id : Fin 2 → Fin 2) 1 {g} 0 = {g} := by
    ext x; simp only [mem_componentGen_iff, Finset.mem_singleton]
    exact ⟨(·.1), fun h ↦ ⟨h, h ▸ hgne, Fin.eq_zero _⟩⟩
  have hpow : ({g} : Finset (FreeWeyl K (Fin 2) 1)).powerset = {∅, {g}} := by
    ext S; simp [Finset.subset_singleton_iff]
  rw [hcomp, hpow, Finset.sum_pair (Finset.empty_ne_singleton g)]
  have hbc : ∀ j : Fin 2, 2 * Order.blockCard (id : Fin 2 → Fin 2) j = 2 := fun j ↦ by
    simp [Order.blockCard_def, Finset.filter_eq']
  have hd0 : ∀ j, dCoeff K (id : Fin 2 → Fin 2) hgne j = 0 := fun j ↦ by
    rw [dCoeff_def, ex45Gen_leader K hγ hgne 0, ex45Gen_leader K hγ hgne j, Nat.sub_self]
  have hs0 : shiftBound K (id : Fin 2 → Fin 2) {g} 0 = α := by
    rw [shiftBound_def, lcmMon_def]
    simp_rw [Finset.sup_singleton, dite_eq_left hgne, ex45Gen_leader K hγ hgne 0]
    rw [hd0, add_zero]; simp [ex45Theta2, monBlockOrder_def, monBlockOrderX_def,
      monBlockOrderD_def, Finsupp.single_apply]
  have hs1 : shiftBound K (id : Fin 2 → Fin 2) {g} 1 = γ := by
    rw [shiftBound_def, lcmMon_def]
    simp_rw [Finset.sup_singleton, dite_eq_left hgne, ex45Gen_leader K hγ hgne 0]
    rw [hd0, add_zero]; simp [ex45Theta2, monBlockOrder_def, monBlockOrderX_def,
      monBlockOrderD_def, Finsupp.single_apply]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one,
    Fin.prod_univ_two, hbc, shiftBound_empty, Nat.cast_zero, sub_zero, hs0, hs1,
    neg_one_smul]
  rw [← sub_eq_add_neg]; simp [Nat.cast_ofNat]

private lemma ringChoose_two_mv (p : MvPolynomial (Fin 2) ℚ) :
    Ring.choose p 2 = (2 : ℚ)⁻¹ • (p * (p - 1)) := by
  have h2 : Nat.factorial 2 • Ring.choose p 2 = p * (p - 1) := by
    rw [← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_right,
      descPochhammer_one]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_sub,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [Nat.factorial_two, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] at h2
  rw [← h2, inv_smul_smul₀ (by norm_num)]

private lemma ex45_poly_expand (α γ : ℕ) :
    ∃ R : MvPolynomial (Fin 2) ℚ, R.totalDegree ≤ 2 ∧
      Ring.choose (MvPolynomial.X 0 + 2) 2 * Ring.choose (MvPolynomial.X 1 + 2) 2 -
        Ring.choose (MvPolynomial.X 0 + 2 - (α : MvPolynomial (Fin 2) ℚ)) 2 *
          Ring.choose (MvPolynomial.X 1 + 2 - (γ : MvPolynomial (Fin 2) ℚ)) 2 =
        MvPolynomial.C ((γ : ℚ) / 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C ((α : ℚ) / 2) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + R := by
  let x₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  let a : ℚ := α
  let c : ℚ := γ
  let c₁ : ℚ := 6 * c + 6 * a - 4 * a * c
  let c₂ : ℚ := c * (3 - c)
  let c₃ : ℚ := a * (3 - a)
  let c₄ : ℚ := 4 * a + (3 - 2 * a) * c * (3 - c)
  let c₅ : ℚ := 4 * c + (3 - 2 * c) * a * (3 - a)
  let c₆ : ℚ := 2 * c * (3 - c) + 2 * a * (3 - a) - a * (3 - a) * c * (3 - c)
  let R : MvPolynomial (Fin 2) ℚ := (1 / 4 : ℚ) • (
    MvPolynomial.C c₁ * x₀ * x₁ + MvPolynomial.C c₂ * x₀ ^ 2 + MvPolynomial.C c₃ * x₁ ^ 2 +
    MvPolynomial.C c₄ * x₀ + MvPolynomial.C c₅ * x₁ + MvPolynomial.C c₆)
  have hR_deg : R.totalDegree ≤ 2 := by
    have hx0 : x₀.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 0).le
    have hx1 : x₁.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
    have hcx : ∀ (r : ℚ) (p : MvPolynomial (Fin 2) ℚ),
        (MvPolynomial.C r * p).totalDegree ≤ p.totalDegree := fun r p ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    repeat refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((hcx _ _).trans hx0) hx1)
    · exact (hcx _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans (by omega))
    · exact (hcx _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans (by omega))
    · exact (hcx _ _).trans (hx0.trans (by omega))
    · exact (hcx _ _).trans (hx1.trans (by omega))
    · exact (MvPolynomial.totalDegree_C _).le.trans (by omega)
  refine ⟨R, hR_deg, ?_⟩
  rw [ringChoose_two_mv, ringChoose_two_mv, ringChoose_two_mv, ringChoose_two_mv,
    smul_mul_smul_comm, smul_mul_smul_comm]
  norm_num only
  change (1 / 4 : ℚ) • ((x₀ + 2) * (x₀ + 2 - 1) * ((x₁ + 2) * (x₁ + 2 - 1))) -
      (1 / 4 : ℚ) • ((x₀ + 2 - MvPolynomial.C a) * (x₀ + 2 - MvPolynomial.C a - 1) *
        ((x₁ + 2 - MvPolynomial.C c) * (x₁ + 2 - MvPolynomial.C c - 1))) =
    MvPolynomial.C (c / 2) * x₀ ^ 2 * x₁ + MvPolynomial.C (a / 2) * x₀ * x₁ ^ 2 + R
  rw [show MvPolynomial.C (c / 2) = (1 / 4 : ℚ) • MvPolynomial.C (2 * c) by
      rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]; congr 1; ring,
    show MvPolynomial.C (a / 2) = (1 / 4 : ℚ) • MvPolynomial.C (2 * a) by
      rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]; congr 1; ring,
    ← smul_sub]
  dsimp only [R, c₁, c₂, c₃, c₄, c₅, c₆]
  simp only [smul_mul_assoc, ← smul_add, map_add, map_sub, map_mul, map_ofNat]
  congr 1; ring

/-- **Example 4.5 homogeneous degree-`3` component (`main.tex:571`)**: recovers both `γ / 2` and
`α / 2` from the degree-`3` component of `multiDimPoly K id (ex45Cyclic K α β γ)`. -/
theorem ex45_homogeneousComponent_three (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    (multiDimPoly K (id : Fin 2 → Fin 2) (ex45Cyclic K α β γ)).homogeneousComponent 3 =
      MvPolynomial.C ((γ : ℚ) / 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C ((α : ℚ) / 2) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  obtain ⟨R, hR_deg, hR_eq⟩ := ex45_poly_expand α γ
  rw [multiDimPoly_ex45Cyclic K hγ, hR_eq, map_add, map_add]
  have hR0 : R.homogeneousComponent 3 = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero 3 R (lt_of_le_of_lt hR_deg (by norm_num))
  have h1 : (MvPolynomial.C ((γ : ℚ) / 2) * MvPolynomial.X 0 ^ 2 *
      MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 := by
    have hh : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 :=
      ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2).mul
        (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))
    rw [mul_assoc]; exact hh.C_mul _
  have h2 : (MvPolynomial.C ((α : ℚ) / 2) * MvPolynomial.X 0 *
      MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 := by
    have hh : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul
        ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2)
    rw [mul_assoc]; exact hh.C_mul _
  rw [MvPolynomial.homogeneousComponent_eq_self h1, MvPolynomial.homogeneousComponent_eq_self h2,
    hR0, add_zero]

/-- **Erratum #4 (`main.tex:578`)**: for every `α, β, γ` with `β < γ`, the total degree of
`multiDimPoly K id (ex45Cyclic K α β γ)` equals `3`, refuting `totalDegree = 4` claimed in
`main.tex:578`. -/
theorem ex45_multiDimPoly_totalDegree_eq_three (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    (multiDimPoly K (id : Fin 2 → Fin 2) (ex45Cyclic K α β γ)).totalDegree = 3 := by
  obtain ⟨R, hR_deg, hR_eq⟩ := ex45_poly_expand α γ
  let φ := multiDimPoly K (id : Fin 2 → Fin 2) (ex45Cyclic K α β γ)
  have hφ : φ = MvPolynomial.C ((γ : ℚ) / 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C ((α : ℚ) / 2) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + R := by
    dsimp only [φ]; rw [multiDimPoly_ex45Cyclic K hγ, hR_eq]
  have hle : φ.totalDegree ≤ 3 := by
    rw [hφ]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) (hR_deg.trans (by norm_num)))
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 : (MvPolynomial.C ((γ : ℚ) / 2) *
            (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ)).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_pow _ _).trans (by simp))
        have h2 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_X 1).le
        omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have h1 : (MvPolynomial.C ((α : ℚ) / 2) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 0).le)
        have h2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_pow _ _).trans (by simp)
        omega)
  have hge : 3 ≤ φ.totalDegree := by
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    have hm_deg : m.degree = 3 := by simp [m, map_add]
    have hcoeff : φ.coeff m = (γ : ℚ) / 2 := by
      have hhom_eq : φ.coeff m = (φ.homogeneousComponent 3).coeff m := by
        rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ absurd hm_deg h)]
      rw [hhom_eq, ex45_homogeneousComponent_three K hγ, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, mul_assoc, mul_assoc]
      have hx1 : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
          MvPolynomial.monomial m 1 := by
        simp [m, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial]
      have hx2 : (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial]
      have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠ m := fun h ↦ by
        have := congrArg (· 0) h; simp [m] at this
      rw [hx1, hx2, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      simp [hne]
    have hm_ne : φ.coeff m ≠ 0 := by
      rw [hcoeff]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
    exact hm_deg ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm_ne)
  exact le_antisymm hle hge

/-- **Example 4.5 univariate Bernstein polynomial (`main.tex:575`)**:
`ψ_M(t) = C(t + 4, 4) - C(t + 4 - (α + γ), 4)`. -/
theorem ex45_bernsteinPoly (K : Type*) [Field K] {α β γ : ℕ} (hγ : β < γ) :
    bernsteinPoly K (Fin 2) (ex45Cyclic K α β γ) =
      Ring.choose (Polynomial.X + 4) 4 -
        Ring.choose (Polynomial.X + 4 - ((α + γ : ℕ) : ℚ[X])) 4 := by
  classical
  let part₁ : Fin 2 → Fin 1 := fun _ ↦ 0
  let g := ex45Gen K α β γ
  have hgne : g ≠ 0 := ex45Gen_ne_zero K hγ
  have hlt1 : monLT part₁ 0 (ex45Theta1 α β) (ex45Theta2 α γ) := by
    rw [monLT_iff]; left
    simp [part₁, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def,
      ex45Theta1, ex45Theta2]
    omega
  have hg_lead : leader K part₁ 0 hgne = (ex45Theta2 α γ, 0) := by
    have hmem : (ex45Theta2 α γ, 0) ∈ termSupport K g := by
      rw [mem_termSupport_iff, show g = ex45Gen K α β γ from rfl, ex45Gen_eq, termCoeff_add,
        termCoeff_freeTermBasis, termCoeff_freeTermBasis_self]
      split_ifs with h
      · exact absurd (Prod.ext_iff.mp h).1 (ex45Theta_ne hγ)
      · rw [zero_add]; exact one_ne_zero
    refine eq_leader_of_mem_of_forall _ hmem fun w hw ↦ ?_
    rw [mem_termSupport_iff, show g = ex45Gen K α β γ from rfl, ex45Gen_eq, termCoeff_add,
      termCoeff_freeTermBasis, termCoeff_freeTermBasis] at hw
    by_cases h1 : (ex45Theta1 α β, 0) = w
    · subst h1; left; exact (termLT_iff part₁ 0 _ _).mpr (Or.inl hlt1)
    · by_cases h2 : (ex45Theta2 α γ, 0) = w
      · subst h2; right; rfl
      · simp [h1, h2] at hw
  have hgb₁ : IsMultiGrobnerBasis K part₁
      (LinearMap.ker (freeWeylEval K (Fin 2) (ex45Cyclic K α β γ))) {g} := by
    rw [ker_freeWeylEval_ex45Cyclic, ex45Sub, isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero]
    refine isMultiGrobnerBasisFrom_last part₁ _ {g} (by simp [g])
      (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hgne) (by simp [g]) fun g₁ hg₁ _ g₂ hg₂ _ ↦ ?_
    obtain rfl := Finset.mem_singleton.mp hg₁
    obtain rfl := Finset.mem_singleton.mp hg₂
    rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0
  rw [bernsteinPoly_def, multiDimPoly_eq_dimPolyU part₁ (ex45Cyclic K α β γ) hgb₁,
    dimPolyU_def, Fin.sum_univ_one]
  have hcomp : componentGen K part₁ 1 {g} 0 = {g} := by
    ext x; simp only [mem_componentGen_iff, Finset.mem_singleton]
    exact ⟨(·.1), fun h ↦ ⟨h, h ▸ hgne, Fin.eq_zero _⟩⟩
  have hpow : ({g} : Finset (FreeWeyl K (Fin 2) 1)).powerset = {∅, {g}} := by
    ext S; simp [Finset.subset_singleton_iff]
  rw [hcomp, hpow, Finset.sum_pair (Finset.empty_ne_singleton g)]
  have hbc : 2 * Order.blockCard part₁ 0 = 4 := by simp [part₁, Order.blockCard_def]
  have hs : shiftBound K part₁ {g} 0 = α + γ := by
    rw [shiftBound_def, lcmMon_def]
    simp_rw [Finset.sup_singleton, dite_eq_left hgne, hg_lead]
    rw [dCoeff_def, Nat.sub_self, add_zero]
    simp [part₁, ex45Theta2, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def,
      Nat.add_comm γ α]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one,
    Fin.prod_univ_one, hbc, shiftBound_empty, Nat.cast_zero, sub_zero, hs,
    neg_one_smul, map_neg, map_sub, map_add, map_natCast, MvPolynomial.aeval_X, Ring.map_choose]
  rw [← sub_eq_add_neg]; simp [Nat.cast_ofNat]

/-- **Example 4.5 univariate invariants (`main.tex:574–579`)**: in characteristic zero with
`β < γ`, `bernsteinDim K (Fin 2) (Ex45Mod K α β γ) = 3` and
`bernsteinMult K (Fin 2) (Ex45Mod K α β γ) = α + γ`. -/
theorem ex45_bernstein_invariants (K : Type*) [Field K] [CharZero K] {α β γ : ℕ} (hγ : β < γ) :
    have _ : Module.Finite (WeylAlgebra K (Fin 2)) (Ex45Mod K α β γ) :=
      ⟨⟨genFinset (ex45Cyclic K α β γ), by simpa using ex45Cyclic_span_eq_top K α β γ⟩⟩
    bernsteinDim K (Fin 2) (Ex45Mod K α β γ) = 3 ∧
      bernsteinMult K (Fin 2) (Ex45Mod K α β γ) = α + γ := by
  have _ : Module.Finite (WeylAlgebra K (Fin 2)) (Ex45Mod K α β γ) :=
    ⟨⟨genFinset (ex45Cyclic K α β γ), by simpa using ex45Cyclic_span_eq_top K α β γ⟩⟩
  let ψ := bernsteinPoly K (Fin 2) (ex45Cyclic K α β γ)
  have hch : ∀ p : ℚ[X], Ring.choose p 4 =
      (24 : ℚ)⁻¹ • (p * (p - 1) * (p - 2) * (p - 3)) := fun p ↦ by
    have h4 : Nat.factorial 4 • Ring.choose p 4 = p * (p - 1) * (p - 2) * (p - 3) := by
      rw [← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_right,
        descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_one]
      simp only [Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_sub,
        Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hf : (4 : ℕ).factorial = 24 := by decide
    rw [hf, ← Nat.cast_smul_eq_nsmul ℚ] at h4
    norm_num only at h4
    rw [← h4, inv_smul_smul₀ (by norm_num)]
  let s : ℚ := (α + γ : ℕ)
  let q : ℚ[X] := (24 : ℚ)⁻¹ • (
    Polynomial.C (-6 * s ^ 2 + 30 * s) * Polynomial.X ^ 2 +
    Polynomial.C (4 * s ^ 3 - 30 * s ^ 2 + 70 * s) * Polynomial.X +
    Polynomial.C (-s ^ 4 + 10 * s ^ 3 - 35 * s ^ 2 + 50 * s))
  have hq_deg : q.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (Polynomial.natDegree_mul_le).trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact (Polynomial.natDegree_X_le).trans (by omega))
    · exact (Polynomial.natDegree_C _).le.trans (by omega)
  have hψ_eq : ψ = Polynomial.C (s / 6) * Polynomial.X ^ 3 + q := by
    dsimp only [ψ]; rw [ex45_bernsteinPoly K hγ, hch, hch]
    rw [show Polynomial.C (s / 6) = (24 : ℚ)⁻¹ • Polynomial.C (4 * s) by
        rw [Polynomial.smul_eq_C_mul, ← Polynomial.C_mul]; congr 1; ring,
      smul_mul_assoc, ← smul_sub, ← smul_add]
    dsimp only [q, s]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_natCast, map_ofNat]
    congr 1; ring
  have hlt : q.natDegree < 3 := lt_of_le_of_lt hq_deg (by norm_num)
  have hs_ne : s / 6 ≠ 0 := by
    dsimp [s]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
  have hψ_deg : ψ.natDegree = 3 := by
    rw [hψ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 3 _ hs_ne
    · rwa [Polynomial.natDegree_C_mul_X_pow 3 _ hs_ne]
  have hψ_lc : ψ.coeff 3 = s / 6 := by
    rw [hψ_eq, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero,
      Polynomial.coeff_C_mul_X_pow]
    simp
  obtain ⟨hdim, hmult, _⟩ := thm_2_1_iii K (Fin 2) (ex45Cyclic_span_eq_top K α β γ)
  refine ⟨by rw [← hdim]; exact hψ_deg, ?_⟩
  rw [hψ_deg, WeylAlgebra.bernsteinMultiplicity_def, hψ_lc] at hmult
  have hq_mult : (bernsteinMult K (Fin 2) (Ex45Mod K α β γ) : ℚ) = ((α + γ : ℕ) : ℚ) := by
    rw [← hmult, show Nat.factorial 3 = 6 by decide]; dsimp only [s]; push_cast; ring
  exact_mod_cast hq_mult

end Example4_5

end Papers.arxiv_2404_02069
