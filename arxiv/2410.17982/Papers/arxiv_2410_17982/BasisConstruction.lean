module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Zhang, Yingpu Deng, "An Explicit
   Construction of Orthogonal Basis in $p$-adic Fields", arXiv:2410.17982v1,
   https://arxiv.org/abs/2410.17982v1, DOI: https://doi.org/10.4208/cmr.2025-0025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.PrimitiveElement
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import Papers.arxiv_2410_17982.EquivCriterion

/-!
# Section 4: Construction of Specific Orthogonal Bases

This module formalizes Section 4 of Chi Zhang and Yingpu Deng, *An Explicit Construction of
Orthogonal Basis in $p$-adic Fields* (`arXiv:2410.17982`):

* Lemma 4.1 (`lemma_4_1` / `\label{le-2.1}`): if `K = ℚ_[p](θ)` with `‖θ‖ = 1` and `minpoly ℚ_[p] θ`
  is reducible modulo `p`, then `1, θ, ..., θ^{n-1}` is not an orthogonal basis of `K/ℚ_[p]`.
* Example 4.2 (`example_4_2_norm_sub_one`, `example_4_2_counterexample_p2_l1`, `example_4_2`):
  for a primitive `p^l`-th root of unity `θ`, `K = ℚ_[p](θ)` is totally ramified of degree
  `φ(p^l) = p^{l-1}(p - 1)` with `‖θ - 1‖ = ‖p‖^{1/φ(p^l)} < 1`, and `1, θ, ..., θ^{n-1}` fails to
  be an orthogonal basis when `2 < p ^ l` (with `p = 2, l = 1` recorded as a compiled counterexample
  to the unguarded boundary case).
* Theorem 4.3 (`theorem_4_3` / `\label{th-2.3}`): in an unramified extension `K = ℚ_[p](θ)` with
  `‖θ‖ = 1`, `1, θ, ..., θ^{n-1}` is an orthogonal basis iff `minpoly ℚ_[p] θ` is irreducible
  modulo `p`.
* Remark 4.4 (`remark_4_4`): without unramifiedness, `1, θ, ..., θ^{n-1}` is an orthogonal basis iff
  the residue minimal polynomial over `𝔽_p` has degree `n` (which in fact forces `K/ℚ_[p]` to be
  unramified).
* Corollary 4.5 (`corollary_4_5` / `\label{co-2.6}`): if `deg(minpoly 𝔽_p θ̄) = m`, then
  `1, θ, ..., θ^{m-1}` is an orthogonal basis of its `ℚ_[p]`-span.
* Lemma 4.6 (`lemma_4_6_subspaceFamily`, `lemma_4_6` / `\label{le-2.7}`): concatenating orthogonal
  bases of subspaces with pairwise disjoint nonzero norm sets yields an orthogonal basis of their
  direct sum.
* Theorem 4.7 (`theorem_4_7` / `\label{th-2.8}`): `(s_i π^j)_{0 ≤ i < f, 0 ≤ j < e}` is an
  orthogonal basis of `K` over `ℚ_[p]`.
* Lemma 4.9 (`lemma_4_9` / `\label{le-2.10}`): compositum `K = ℚ_[p](θ, π)` of unramified `K₁`
  (degree `f`) and totally ramified `K₂` (degree `e`) has degree `e * f`, residue degree `f`, and
  ramification index `e`.
* Theorem 4.10 (`theorem_4_10`, `theorem_4_10_of_eisenstein` / `\label{th-2.11}`): `(θ^i π^j)` is
  an orthogonal basis of `K = ℚ_[p](θ, π)` over `ℚ_[p]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_17982

open scoped NNReal ValuativeRel IntermediateField
open Polynomial

/-! ### Power Linear Independence and Residue Minimal Polynomials -/

section PowerCriterion

/-- Over any field extension `E/F`, the first `m` powers `1, α, ..., α^{m-1}` of an algebraic
element `α : E` are `F`-linearly independent iff `m ≤ (minpoly F α).natDegree`. -/
theorem linearIndependent_powers_iff_le_minpoly_natDegree {F E : Type*} [Field F] [Field E]
    [Algebra F E] {α : E} (hα : IsIntegral F α) (m : ℕ) :
    LinearIndependent F (fun i : Fin m => α ^ (i : ℕ)) ↔ m ≤ (minpoly F α).natDegree := by
  constructor
  · intro hli
    by_contra hnot
    push Not at hnot
    set G := minpoly F α
    set d := G.natDegree
    have hd : d < m := hnot
    have hG_sum : G = ∑ j : Fin m, C (G.coeff (j : ℕ)) * X ^ (j : ℕ) := by
      ext n
      conv_rhs => rw [← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
      by_cases hnm : n < m
      · rw [Finset.sum_eq_single ⟨n, hnm⟩]
        · simp
        · intro j _ hjn
          have hne : n ≠ (j : ℕ) := fun h => hjn (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ (⟨n, hnm⟩ : Fin m)) hmem
      · push Not at hnm
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd hnm), Finset.sum_eq_zero]
        intro j _
        have hne : n ≠ (j : ℕ) := ne_of_gt (lt_of_lt_of_le j.2 hnm)
        simp [hne]
    have h0 : ∑ j : Fin m, G.coeff (j : ℕ) • α ^ (j : ℕ) = 0 := by
      have haev : aeval α G = 0 := minpoly.aeval F α
      rw [hG_sum] at haev
      simpa only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def] using haev
    have hcoeff0 : G.coeff d = 0 := Fintype.linearIndependent_iff.mp hli
      (fun j => G.coeff (j : ℕ)) h0 ⟨d, hd⟩
    have hcoeff1 : G.coeff d = 1 := (minpoly.monic hα).leadingCoeff
    exact one_ne_zero (hcoeff1.symm.trans hcoeff0)
  · intro hm
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    have hm_pos : 0 < m := Nat.zero_lt_of_lt i.2
    let P : F[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)
    have hP_coeff : P.coeff (i : ℕ) = c i := by
      dsimp only [P]
      rw [← lcoeff_apply, map_sum]
      simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    have hP_ne : P ≠ 0 := fun h0 => hci (by rw [← hP_coeff, h0, coeff_zero])
    have hP_deg : P.natDegree ≤ m - 1 := by
      refine (natDegree_sum_le Finset.univ (fun j : Fin m => C (c j) * X ^ (j : ℕ))).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => ?_⟩
      exact (natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans (Nat.le_sub_one_of_lt j.2)
    have hP_aeval : aeval α P = 0 := by
      simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def] at hc ⊢
      exact hc
    have hdvd : minpoly F α ∣ P := minpoly.dvd F α hP_aeval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
    omega

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]

/-- For `θ : K` with `‖θ‖ ≤ 1`, its residue `θ̄` in `𝓀[K]` is integral over `ZMod p` and its
minimal polynomial over `ZMod p` divides `minpolyModP θ`. -/
theorem residue_isIntegral_and_minpoly_dvd {θ : K} (hθ : ‖θ‖ ≤ 1) :
    let _ := residueFieldAlgebraZMod p K
    let θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩
    IsIntegral (ZMod p) (IsLocalRing.residue 𝒪[K] θO) ∧
      minpoly (ZMod p) (IsLocalRing.residue 𝒪[K] θO) ∣ minpolyModP (p := p) θ := by
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩
  have haev := aeval_residue_minpolyModP (p := p) hθ
  have hint : IsIntegral (ZMod p) (IsLocalRing.residue 𝒪[K] θO) :=
    ⟨minpolyModP (p := p) θ, minpolyModP_monic (p := p) hθ, haev⟩
  exact ⟨hint, minpoly.dvd (ZMod p) _ haev⟩

/-- General span-basis criterion for powers of a unit-norm element `θ`: for `0 < m ≤ deg(minpoly θ)`
and any uniformizer `π` of `K`, `1, θ, ..., θ^{m-1}` is an orthogonal basis of its `ℚ_[p]`-span
iff `m ≤ deg(minpoly_{𝔽_p} θ̄)`. -/
theorem isOrthogonalBasis_powers_span_iff {θ : K} (hθ : ‖θ‖ = 1) {m : ℕ} (hm : 0 < m)
    (hm_le : m ≤ (minpoly ℚ_[p] θ).natDegree)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer (K := K) π) :
    let V := Submodule.span ℚ_[p] (Set.range fun i : Fin m => θ ^ (i : ℕ))
    IsOrthogonalBasis p (fun i : Fin m =>
      (⟨θ ^ (i : ℕ), Submodule.subset_span (Set.mem_range_self i)⟩ : V)) ↔
      (let _ := residueFieldAlgebraZMod p K
       m ≤ (minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
        ).natDegree) := by
  dsimp only
  set φ_pow : Fin m → K := fun i => θ ^ (i : ℕ)
  set V : Submodule ℚ_[p] K := Submodule.span ℚ_[p] (Set.range φ_pow)
  set β : Fin m → V := fun i => ⟨φ_pow i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hli_K : LinearIndependent ℚ_[p] φ_pow :=
    (linearIndependent_powers_iff_le_minpoly_natDegree (IsIntegral.of_finite ℚ_[p] θ) m).mpr hm_le
  have hli_V : LinearIndependent ℚ_[p] β := hli_K.of_comp V.subtype
  have hspan_V : Submodule.span ℚ_[p] (Set.range β) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.map V.subtype (Submodule.span ℚ_[p] (Set.range β)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hx
    rcases hx' with ⟨y, hy, hyx⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hy_eq]
  let b : Module.Basis (Fin m) ℚ_[p] V := Module.Basis.mk hli_V (le_of_eq hspan_V.symm)
  have hb_coe : ⇑b = β := by simp [b]
  have heq_norm : ∀ i : Fin m, ‖(b i : K)‖ = ‖(b ⟨0, hm⟩ : K)‖ := by
    intro i
    rw [hb_coe]
    change ‖θ ^ (i : ℕ)‖ = ‖θ ^ (0 : ℕ)‖
    rw [norm_pow, hθ, one_pow, pow_zero, norm_one]
  have hs0 : ‖(π : K) ^ (0 : ℤ)‖ = ‖(b ⟨0, hm⟩ : K)‖ := by
    rw [hb_coe]
    change ‖(π : K) ^ (0 : ℤ)‖ = ‖θ ^ (0 : ℕ)‖
    rw [zpow_zero, pow_zero]
  have hth33 := theorem_3_3 p hm b heq_norm hπ hs0
  rw [hb_coe] at hth33
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩
  have hscaled_eq : (fun i : Fin m => scaledResidue π 0 (β i : K)) =
      fun i : Fin m => (IsLocalRing.residue 𝒪[K] θO) ^ (i : ℕ) := by
    ext i
    have hmem : (π : K) ^ (-(0 : ℤ)) * θ ^ (i : ℕ) ∈ 𝒪[K] := by
      rw [neg_zero, zpow_zero, one_mul, mem_integerRing_iff_norm_le_one (p := p),
        norm_pow, hθ, one_pow]
    rw [scaledResidue_eq_residue hmem, ← map_pow]
    congr 1
    apply Subtype.ext
    simp [θO]
  rw [hscaled_eq] at hth33
  rw [hth33]
  let _ := residueFieldAlgebraZMod p K
  obtain ⟨hint_bar, _⟩ := residue_isIntegral_and_minpoly_dvd p hθ.le
  exact linearIndependent_powers_iff_le_minpoly_natDegree hint_bar m

/-- Lemma 4.1 (`\label{le-2.1}`): let `K = ℚ_[p](θ)` be a finite extension of degree `n` over
`ℚ_[p]` with `‖θ‖ = 1`, and let `F` be the minimal polynomial of `θ` over `ℚ_[p]`. If `F` is
reducible modulo `p` (`¬ Irreducible (minpolyModP θ)`), then `1, θ, ..., θ^{n-1}` is not an
orthogonal basis of `K` over `ℚ_[p]`. -/
theorem lemma_4_1 {n : ℕ} {θ : K} (hK : ℚ_[p]⟮θ⟯ = ⊤) (hn : Module.finrank ℚ_[p] K = n)
    (hθ : ‖θ‖ = 1) (hred : ¬ Irreducible (minpolyModP (p := p) θ)) :
    ¬ IsOrthogonalBasis p (fun i : Fin n => θ ^ (i : ℕ)) := by
  intro horth
  have hn_pos : 0 < n := hn ▸ Module.finrank_pos
  have hdeg_mp : (minpoly ℚ_[p] θ).natDegree = n := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hn]
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer K
  have hspan_orth : IsOrthogonalBasis p (fun i : Fin n =>
      (⟨θ ^ (i : ℕ), Submodule.subset_span (Set.mem_range_self i)⟩ :
        Submodule.span ℚ_[p] (Set.range fun i : Fin n => θ ^ (i : ℕ)))) :=
    IsOrthogonalFamily.isOrthogonalBasis_span p ⟨horth.1, horth.2.2⟩
  have hle := (isOrthogonalBasis_powers_span_iff p hθ hn_pos (le_of_eq hdeg_mp.symm) hπ).mp
    hspan_orth
  let _ := residueFieldAlgebraZMod p K
  obtain ⟨hint_bar, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ.le
  have hdeg_mod : (minpolyModP (p := p) θ).natDegree = n := by
    rw [minpolyModP_natDegree (p := p) hθ.le, hdeg_mp]
  have heq : minpolyModP (p := p) θ =
      minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_bar) (minpolyModP_monic (p := p) hθ.le)
      hdvd (by omega)
  exact hred (heq ▸ minpoly.irreducible hint_bar)

/-- Canonical uniformizer of an unramified extension `K/ℚ_[p]` obtained by pushing `p` forward. -/
theorem exists_isUniformizer_of_isUnramified [TauCeti.IsUnramified ℚ_[p] K] :
    ∃ π : Kˣ, TauCeti.IsUniformizer (K := K) π := by
  let ϖ : 𝒪[K] := algebraMap 𝒪[ℚ_[p]] 𝒪[K] (p : 𝒪[ℚ_[p]])
  have hϖ : Irreducible ϖ :=
    TauCeti.IsUnramified.irreducible_algebraMap (TauCeti.Padic.irreducible_natCast_self p)
  refine ⟨Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h)), ?_⟩
  exact (TauCeti.isUniformizer_iff_exists_irreducible K _).mpr ⟨ϖ, hϖ, rfl⟩

/-- Theorem 4.3 (`\label{th-2.3}`): let `K = ℚ_[p](θ)` be an unramified extension of degree `n`
over `ℚ_[p]` with `‖θ‖ = 1`. Then `1, θ, ..., θ^{n-1}` is an orthogonal basis of `K` over `ℚ_[p]`
if and only if the minimal polynomial of `θ` over `ℚ_[p]` is irreducible modulo `p`. -/
theorem theorem_4_3 [TauCeti.IsUnramified ℚ_[p] K] {n : ℕ} {θ : K}
    (hK : ℚ_[p]⟮θ⟯ = ⊤) (hn : Module.finrank ℚ_[p] K = n) (hθ : ‖θ‖ = 1) :
    IsOrthogonalBasis p (fun i : Fin n => θ ^ (i : ℕ)) ↔
      Irreducible (minpolyModP (p := p) θ) := by
  constructor
  · intro horth
    by_contra hred
    exact lemma_4_1 p hK hn hθ hred horth
  · intro hirr
    have hn_pos : 0 < n := hn ▸ Module.finrank_pos
    have hdeg_mp : (minpoly ℚ_[p] θ).natDegree = n := by
      rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hn]
    obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isUnramified p (K := K)
    let _ := residueFieldAlgebraZMod p K
    obtain ⟨hint_bar, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ.le
    have hdeg_mod : (minpolyModP (p := p) θ).natDegree = n := by
      rw [minpolyModP_natDegree (p := p) hθ.le, hdeg_mp]
    have hdvd_rev : minpolyModP (p := p) θ ∣
        minpoly (ZMod p)
          (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩) :=
      (minpoly.irreducible hint_bar).dvd_symm hirr hdvd
    have hn_le : n ≤ (minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
        ).natDegree := by
      rw [← hdeg_mod]
      exact Polynomial.natDegree_le_of_dvd hdvd_rev (minpoly.ne_zero hint_bar)
    have hspan_orth :=
      (isOrthogonalBasis_powers_span_iff p hθ hn_pos (le_of_eq hdeg_mp.symm) hπ).mpr hn_le
    have hfam : IsOrthogonalFamily p (fun i : Fin n => θ ^ (i : ℕ)) :=
      hspan_orth.isOrthogonalFamily_coe p
    have hspan_top : Submodule.span ℚ_[p] (Set.range fun i : Fin n => θ ^ (i : ℕ)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hfam.1).trans (by rw [Fintype.card_fin, hn]))
    exact ⟨hfam.1, hspan_top, hfam.2⟩

/-- Remark 4.4: without assuming `K/ℚ_[p]` is unramified, `1, θ, ..., θ^{n-1}` is an orthogonal
basis of `K = ℚ_[p](θ)` (`‖θ‖ = 1`) iff the residue minimal polynomial of `θ̄` over `𝔽_p` has
degree `n`, and whenever this holds `K/ℚ_[p]` is automatically unramified. -/
theorem remark_4_4 {n : ℕ} {θ : K} (hK : ℚ_[p]⟮θ⟯ = ⊤) (hn : Module.finrank ℚ_[p] K = n)
    (hθ : ‖θ‖ = 1) :
    (IsOrthogonalBasis p (fun i : Fin n => θ ^ (i : ℕ)) ↔
      (let _ := residueFieldAlgebraZMod p K
       (minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
        ).natDegree = n)) ∧
    (IsOrthogonalBasis p (fun i : Fin n => θ ^ (i : ℕ)) → TauCeti.IsUnramified ℚ_[p] K) := by
  have hn_pos : 0 < n := hn ▸ Module.finrank_pos
  have hdeg_mp : (minpoly ℚ_[p] θ).natDegree = n := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hn]
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer K
  let _ := residueFieldAlgebraZMod p K
  obtain ⟨hint_bar, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ.le
  have hdeg_le : (minpoly (ZMod p)
      (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
      ).natDegree ≤ n := by
    have hmod_deg : (minpolyModP (p := p) θ).natDegree = n := by
      rw [minpolyModP_natDegree (p := p) hθ.le, hdeg_mp]
    rw [← hmod_deg]
    exact Polynomial.natDegree_le_of_dvd hdvd (minpolyModP_monic (p := p) hθ.le).ne_zero
  have hiff : IsOrthogonalBasis p (fun i : Fin n => θ ^ (i : ℕ)) ↔
      (minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
        ).natDegree = n := by
    constructor
    · intro horth
      have hspan_orth := IsOrthogonalFamily.isOrthogonalBasis_span p ⟨horth.1, horth.2.2⟩
      have hn_le :=
        (isOrthogonalBasis_powers_span_iff p hθ hn_pos (le_of_eq hdeg_mp.symm) hπ).mp hspan_orth
      omega
    · intro heq
      have hspan_orth :=
        (isOrthogonalBasis_powers_span_iff p hθ hn_pos (le_of_eq hdeg_mp.symm) hπ).mpr heq.ge
      have hfam : IsOrthogonalFamily p (fun i : Fin n => θ ^ (i : ℕ)) :=
        hspan_orth.isOrthogonalFamily_coe p
      have hspan_top : Submodule.span ℚ_[p] (Set.range fun i : Fin n => θ ^ (i : ℕ)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hfam.1).trans (by rw [Fintype.card_fin, hn]))
      exact ⟨hfam.1, hspan_top, hfam.2⟩
  refine ⟨hiff, fun horth => ?_⟩
  have hdeg_eq : (minpoly (ZMod p)
      (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)
      ).natDegree = n := hiff.mp horth
  have hli_res : LinearIndependent (ZMod p) (fun i : Fin n =>
      (IsLocalRing.residue 𝒪[K]
        ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩) ^ (i : ℕ)) :=
    (linearIndependent_powers_iff_le_minpoly_natDegree hint_bar n).mpr hdeg_eq.ge
  have hn_le_f : n ≤ TauCeti.inertiaDegree ℚ_[p] K := by
    have hcard := hli_res.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_zmod_residueField (p := p) (K := K)] at hcard
    exact hcard
  have hef := ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)
  have he_pos : 0 < TauCeti.ramificationIndex ℚ_[p] K := TauCeti.ramificationIndex_pos
  rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank]
  have hf_le_n : TauCeti.inertiaDegree ℚ_[p] K ≤ n := by
    rw [← hn, ← hef]
    exact Nat.le_mul_of_pos_left _ he_pos
  omega

/-- Corollary 4.5 (`\label{co-2.6}`): let `K = ℚ_[p](θ)` be an unramified extension of degree `n`
over `ℚ_[p]` with `‖θ‖ = 1`, and let `G` be the minimal polynomial of `θ̄` over `𝔽_p = ZMod p`.
If `deg(G) = m`, then `1, θ, ..., θ^{m-1}` is an orthogonal basis of the `ℚ_[p]`-subspace `V` it
generates. -/
theorem corollary_4_5 [TauCeti.IsUnramified ℚ_[p] K] {n m : ℕ} {θ : K}
    (hK : ℚ_[p]⟮θ⟯ = ⊤) (hn : Module.finrank ℚ_[p] K = n) (hθ : ‖θ‖ = 1)
    (hm : (let _ := residueFieldAlgebraZMod p K
           (minpoly (ZMod p)
            (IsLocalRing.residue 𝒪[K]
              ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ.le⟩)).natDegree) = m) :
    let V := Submodule.span ℚ_[p] (Set.range fun i : Fin m => θ ^ (i : ℕ))
    IsOrthogonalBasis p (fun i : Fin m =>
      (⟨θ ^ (i : ℕ), Submodule.subset_span (Set.mem_range_self i)⟩ : V)) := by
  dsimp only at hm ⊢
  let _ := residueFieldAlgebraZMod p K
  obtain ⟨hint_bar, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ.le
  have hm_pos : 0 < m := hm ▸ minpoly.natDegree_pos hint_bar
  have hdeg_mp : (minpoly ℚ_[p] θ).natDegree = n := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hn]
  have hm_le_n : m ≤ (minpoly ℚ_[p] θ).natDegree := by
    rw [← hm, ← minpolyModP_natDegree (p := p) hθ.le]
    exact Polynomial.natDegree_le_of_dvd hdvd (minpolyModP_monic (p := p) hθ.le).ne_zero
  obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isUnramified p (K := K)
  exact (isOrthogonalBasis_powers_span_iff p hθ hm_pos hm_le_n hπ).mpr hm.ge

end PowerCriterion

/-! ### Example 4.2: Prime-Power Roots of Unity and the `p = 2, l = 1` Boundary -/

section Example42

/-- Example 4.2 (ramification, degree, and ultrametric distance, valid for all `l ≥ 1`): if `θ`
is a primitive `p^l`-th root of unity generating `K = ℚ_[p](θ)`, then `K/ℚ_[p]` is totally
ramified of degree `φ(p^l) = p^{l-1}(p - 1)`, `‖θ - 1‖ < 1`, and
`‖θ - 1‖ = ‖(p : ℚ_[p])‖ ^ (1 / φ(p^l))`. -/
theorem example_4_2_norm_sub_one (p : ℕ) [Fact p.Prime] {l : ℕ} (hl : 1 ≤ l)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    {θ : K} (hθ : IsPrimitiveRoot θ (p ^ l)) (hK : ℚ_[p]⟮θ⟯ = ⊤) :
    Module.finrank ℚ_[p] K = (p ^ l).totient ∧
    (p ^ l).totient = p ^ (l - 1) * (p - 1) ∧
    TauCeti.IsTotallyRamified ℚ_[p] K ∧
    ‖θ - 1‖ < 1 ∧
    ‖θ - 1‖ = ‖(p : ℚ_[p])‖ ^ ((1 : ℝ) / ((p ^ l).totient : ℝ)) := by
  have _ : IsUltrametricDist K := isUltrametricDist_of_padicExtension p K
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hpl_pos : 0 < p ^ l := pow_pos (Fact.out : p.Prime).pos l
  have htot_eq : (p ^ l).totient = p ^ (l - 1) * (p - 1) :=
    Nat.totient_prime_pow (Fact.out : p.Prime) (by omega : 0 < l)
  have htot_pos : 0 < (p ^ l).totient := Nat.totient_pos.mpr hpl_pos
  have haev_cyc : aeval θ (cyclotomic (p ^ l) ℚ_[p]) = 0 := by
    have hroot : (cyclotomic (p ^ l) K).IsRoot θ := hθ.isRoot_cyclotomic hpl_pos
    rw [← map_cyclotomic (p ^ l) (algebraMap ℚ_[p] K), IsRoot, eval_map, ← aeval_def] at hroot
    exact hroot
  have hmp_cyc : minpoly ℚ_[p] θ = cyclotomic (p ^ l) ℚ_[p] :=
    (minpoly.eq_of_irreducible_of_monic
      (TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p l) haev_cyc
      (cyclotomic.monic (p ^ l) ℚ_[p])).symm
  have hfinrank : Module.finrank ℚ_[p] K = (p ^ l).totient := by
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hmp_cyc,
      natDegree_cyclotomic]
  have hθ_pow_norm : ‖θ - 1‖ ^ (p ^ l).totient = ‖(p : ℚ_[p])‖ := by
    have hl_succ : l = (l - 1) + 1 := by omega
    have hθ' : IsPrimitiveRoot θ (p ^ ((l - 1) + 1)) := hl_succ ▸ hθ
    have hpow := hθ'.norm'_sub_one_pow_totient_prime_pow
    rw [← hl_succ] at hpow
    have hpK : ‖(p : K)‖ = ‖(p : ℚ_[p])‖ := by
      rw [← map_natCast (algebraMap ℚ_[p] K) p, Algebra.algebraMap_eq_smul_one,
        norm_smul, norm_one, mul_one]
    exact hpow.trans hpK
  have hp_lt_one : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp_pos : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hlt1 : ‖θ - 1‖ < 1 := by
    by_contra hge
    push Not at hge
    have hge_pow : 1 ≤ ‖θ - 1‖ ^ (p ^ l).totient := one_le_pow₀ hge
    linarith
  have hrpow : ‖θ - 1‖ = ‖(p : ℚ_[p])‖ ^ ((1 : ℝ) / ((p ^ l).totient : ℝ)) := by
    rw [← hθ_pow_norm, ← Real.rpow_natCast ‖θ - 1‖ (p ^ l).totient,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (Nat.cast_ne_zero.mpr htot_pos.ne'),
      Real.rpow_one]
  -- Total ramification via `dvd_ramificationIndex_of_normalizedValuation_pow_eq`
  have hsub_ne : θ - 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow htot_pos.ne'] at hθ_pow_norm
    linarith
  let αu : Kˣ := Units.mk0 (θ - 1) hsub_ne
  let pu : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpu_val : (TauCeti.normalizedValuation ℚ_[p] pu).toAdd = 1 := by
    have hp1_ne : (p : ℚ_[p]) ^ 1 ≠ 0 :=
      pow_ne_zero 1 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have h1 := Padic.toAdd_normalizedValuation_mk0_natCast_pow p 1 hp1_ne
    have hpu_eq : Units.mk0 ((p : ℚ_[p]) ^ 1) hp1_ne = pu := by
      apply Units.ext
      exact pow_one _
    rw [← hpu_eq, h1, Nat.cast_one]
  have hcop : (TauCeti.normalizedValuation ℚ_[p] pu).toAdd.natAbs.Coprime (p ^ l).totient := by
    rw [hpu_val]
    exact Nat.coprime_one_left _
  have hval_eq : TauCeti.normalizedValuation K αu ^ (p ^ l).totient =
      TauCeti.normalizedValuation K (Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) pu) := by
    rw [← map_pow]
    apply Multiplicative.toAdd.injective
    rw [TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq,
      ← (ValuativeRel.valuation K).veq_iff_eq]
    have hnorm_eq : ‖((αu ^ (p ^ l).totient : Kˣ) : K)‖ =
        ‖((Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) pu : Kˣ) : K)‖ := by
      rw [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
        Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, norm_pow]
      exact hθ_pow_norm
    exact ⟨(vle_iff_norm_le (p := p) _ _).mpr hnorm_eq.le,
      (vle_iff_norm_le (p := p) _ _).mpr hnorm_eq.ge⟩
  have hdvd_e : (p ^ l).totient ∣ TauCeti.ramificationIndex ℚ_[p] K :=
    TauCeti.dvd_ramificationIndex_of_normalizedValuation_pow_eq hcop hval_eq
  have he_le : TauCeti.ramificationIndex ℚ_[p] K ≤ (p ^ l).totient := by
    rw [← hfinrank, ← ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)]
    exact Nat.le_mul_of_pos_right _ TauCeti.inertiaDegree_pos
  have he_eq : TauCeti.ramificationIndex ℚ_[p] K = Module.finrank ℚ_[p] K := by
    rw [hfinrank]
    exact le_antisymm he_le (Nat.le_of_dvd TauCeti.ramificationIndex_pos hdvd_e)
  have hram : TauCeti.IsTotallyRamified ℚ_[p] K := by
    have hef := ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)
    rw [he_eq] at hef
    have hfin_pos : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
    have hf1 : TauCeti.inertiaDegree ℚ_[p] K = 1 :=
      Nat.eq_of_mul_eq_mul_left hfin_pos (by linarith)
    exact (TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one ℚ_[p] K).mpr hf1
  exact ⟨hfinrank, htot_eq, hram, hlt1, hrpow⟩

/-- Compiled counterexample for the `p = 2, l = 1` boundary case of Example 4.2
(`An_Explicit_Construction_of_Orthogonal_Basis_in_p-adic_Fields.tex:L220`): at `p = 2, l = 1`,
`θ = -1 ∈ ℚ_[2]` is a primitive `2^1`-th root of unity with `[ℚ_[2](-1) : ℚ_[2]] = φ(2) = 1`, and
the `1`-element family `(1)` IS an orthogonal basis of `ℚ_[2]` over `ℚ_[2]`. -/
theorem example_4_2_counterexample_p2_l1 :
    ¬ (∀ (p l : ℕ) (_hp : Fact p.Prime) (_hl : 1 ≤ l)
        (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
        (θ : K), IsPrimitiveRoot θ (p ^ l) → ℚ_[p]⟮θ⟯ = ⊤ →
        ¬ IsOrthogonalBasis p (fun i : Fin (Module.finrank ℚ_[p] K) => θ ^ (i : ℕ))) := by
  intro hall
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprim : IsPrimitiveRoot (-1 : ℚ_[2]) (2 ^ 1) := by
    rw [pow_one, IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun m hm => ?_⟩
    by_contra hndvd
    have hdiv : m = 2 * (m / 2) + 1 := by omega
    have hsq : (-1 : ℚ_[2]) ^ 2 = 1 := by norm_num
    rw [hdiv, pow_add, pow_mul, hsq, one_pow, pow_one, one_mul] at hm
    have hne : (-1 : ℚ_[2]) ≠ 1 := by norm_num
    exact hne hm
  have hadj : ℚ_[2]⟮(-1 : ℚ_[2])⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact IntermediateField.algebraMap_mem _ x
  have horth : IsOrthogonalBasis 2
      (fun i : Fin (Module.finrank ℚ_[2] ℚ_[2]) => (-1 : ℚ_[2]) ^ (i : ℕ)) := by
    have hfin1 : Module.finrank ℚ_[2] ℚ_[2] = 1 := Module.finrank_self ℚ_[2]
    let i₀ : Fin (Module.finrank ℚ_[2] ℚ_[2]) := ⟨0, hfin1 ▸ zero_lt_one⟩
    have hi_eq : ∀ i : Fin (Module.finrank ℚ_[2] ℚ_[2]), i = i₀ := fun i => by
      apply Fin.ext
      have hi_lt : (i : ℕ) < 1 := hfin1 ▸ i.2
      omega
    have huniv : (Finset.univ : Finset (Fin (Module.finrank ℚ_[2] ℚ_[2]))) = {i₀} := by
      ext i
      simp [hi_eq i]
    have hli : LinearIndependent ℚ_[2]
        (fun i : Fin (Module.finrank ℚ_[2] ℚ_[2]) => (-1 : ℚ_[2]) ^ (i : ℕ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [hi_eq i]
      rw [huniv, Finset.sum_singleton] at hg
      have hi0_pow : (-1 : ℚ_[2]) ^ (i₀ : ℕ) = 1 := pow_zero _
      rw [hi0_pow, smul_eq_mul, mul_one] at hg
      exact hg
    have hspan : Submodule.span ℚ_[2]
        (Set.range fun i : Fin (Module.finrank ℚ_[2] ℚ_[2]) => (-1 : ℚ_[2]) ^ (i : ℕ)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (Fintype.card_fin _))
    refine ⟨hli, hspan, fun a => ?_⟩
    rw [huniv, Finset.sum_singleton, Finset.sup_singleton, coe_nnNorm]
  exact hall 2 1 ⟨Nat.prime_two⟩ le_rfl ℚ_[2] (-1) hprim hadj horth

/-- Example 4.2 (sharp non-orthogonality statement): for every prime `p`, `l ≥ 1` with
`2 < p ^ l` (equivalently `φ(p^l) ≥ 2`), and primitive `p^l`-th root of unity `θ` generating
`K = ℚ_[p](θ)`, the minimal polynomial of `θ` is reducible modulo `p` and `1, θ, ..., θ^{n-1}` is
NOT an orthogonal basis of `K` over `ℚ_[p]`. -/
theorem example_4_2 (p : ℕ) [Fact p.Prime] {l : ℕ} (hl : 1 ≤ l) (hgt : 2 < p ^ l)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    {θ : K} (hθ : IsPrimitiveRoot θ (p ^ l)) (hK : ℚ_[p]⟮θ⟯ = ⊤) :
    ¬ Irreducible (minpolyModP (p := p) θ) ∧
      ¬ IsOrthogonalBasis p (fun i : Fin (Module.finrank ℚ_[p] K) => θ ^ (i : ℕ)) := by
  obtain ⟨hfinrank, htot_eq, _, hlt1, _⟩ := example_4_2_norm_sub_one p hl hθ hK
  have hpl_ne : p ^ l ≠ 0 := pow_ne_zero l (Fact.out : p.Prime).ne_zero
  have hθ_norm : ‖θ‖ = 1 := by
    have hpow : ‖θ‖ ^ (p ^ l) = 1 := by rw [← norm_pow, hθ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg θ) hpl_ne).mp hpow
  have htot_ge_two : 2 ≤ (p ^ l).totient := by
    rw [htot_eq]
    by_cases hp2 : p = 2
    · subst hp2
      have hl2 : 2 ≤ l := by
        by_contra hlt2
        have hl1 : l = 1 := by omega
        subst hl1
        omega
      have hpow_ge : 2 ≤ 2 ^ (l - 1) := by
        have hpos : 1 ≤ l - 1 := by omega
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hpos
      omega
    · have hp3 : 3 ≤ p := by
        have := (Fact.out : p.Prime).two_le
        omega
      have hpow_pos : 1 ≤ p ^ (l - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      calc
        2 = 1 * 2 := by ring
        _ ≤ p ^ (l - 1) * (p - 1) := Nat.mul_le_mul hpow_pos (by omega)
  -- Since `‖θ - 1‖ < 1`, the residue of `θ` in `𝓀[K]` is `1`, so `X - 1 ∣ minpolyModP θ`.
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ_norm.le⟩
  have hsub_mem : θ - 1 ∈ 𝒪[K] :=
    (mem_integerRing_iff_norm_le_one (p := p) (θ - 1)).mpr hlt1.le
  have hres_sub : IsLocalRing.residue 𝒪[K] ⟨θ - 1, hsub_mem⟩ = 0 :=
    (residue_eq_zero_iff_norm_lt_one (p := p) ⟨θ - 1, hsub_mem⟩).mpr hlt1
  have hres_eq_one : IsLocalRing.residue 𝒪[K] θO = 1 := by
    have hsub_O : (⟨θ - 1, hsub_mem⟩ : 𝒪[K]) = θO - 1 := by
      apply Subtype.ext
      simp [θO]
    rw [hsub_O, map_sub, map_one, sub_eq_zero] at hres_sub
    exact hres_sub
  have hred : ¬ Irreducible (minpolyModP (p := p) θ) := by
    intro hirr
    let _ := residueFieldAlgebraZMod p K
    obtain ⟨_, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ_norm.le
    rw [hres_eq_one, minpoly.one, ← C_1] at hdvd
    have hdvd_rev : minpolyModP (p := p) θ ∣ (X - C 1 : (ZMod p)[X]) :=
      (irreducible_X_sub_C (1 : ZMod p)).dvd_symm hirr hdvd
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_rev (X_sub_C_ne_zero 1)
    have hdeg_mod : (minpolyModP (p := p) θ).natDegree = (p ^ l).totient := by
      rw [minpolyModP_natDegree (p := p) hθ_norm.le,
        (Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK, hfinrank]
    rw [hdeg_mod, natDegree_X_sub_C] at hdeg_le
    omega
  exact ⟨hred, lemma_4_1 p hK rfl hθ_norm hred⟩

end Example42

/-! ### Lemma 4.6 and Theorem 4.7: Direct Sums of Norm-Disjoint Subspaces and Ramified Bases -/

section RamifiedBasis

/-- Helper: every element of `s.sup V` is a sum `∑ i ∈ s, (v i : E)` with `v i ∈ V i`. -/
private theorem mem_finset_sup_exists_sum {R E ι : Type*} [Semiring R] [AddCommMonoid E]
    [Module R E] (V : ι → Submodule R E) (s : Finset ι) {x : E}
    (hx : x ∈ s.sup V) :
    ∃ v : ∀ i, V i, x = ∑ j ∈ s, (v j : E) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sup_empty, Submodule.mem_bot] at hx
    exact ⟨fun _ => 0, by simp [hx]⟩
  | @insert a t ha ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    rcases ih hz with ⟨w, rfl⟩
    let v : ∀ i, V i := fun i => if h : i = a then h ▸ ⟨y, hy⟩ else w i
    refine ⟨v, ?_⟩
    rw [Finset.sum_insert ha]
    have hva : (v a : E) = y := by simp [v]
    have hvt : ∑ j ∈ t, (v j : E) = ∑ j ∈ t, (w j : E) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ a := fun h => ha (h ▸ hj)
      simp [v, hne]
    rw [hva, hvt]

/-- Lemma 4.6 (subspace-family form, `\label{le-2.7}`): if `V : ι → Submodule ℚ_[p] E` is a finite
family of subspaces of an ultrametric `ℚ_[p]`-normed space `E` whose norm sets satisfy
`{‖u‖ | u ∈ V i} ∩ {‖w‖ | w ∈ V j} = {0}` for all `i ≠ j`, then `V` is an orthogonal subspace
family (`IsOrthogonalSubspaceFamily p V`). -/
theorem lemma_4_6_subspaceFamily (p : ℕ) [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [IsUltrametricDist E]
    {ι : Type*} [Fintype ι] (V : ι → Submodule ℚ_[p] E)
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j →
      (Set.image norm (V i : Set E)) ∩ (Set.image norm (V j : Set E)) = {0}) :
    IsOrthogonalSubspaceFamily p V := by
  classical
  have hdisj_zero : ∀ ⦃i j : ι⦄, i ≠ j → ∀ u ∈ V i, ∀ w ∈ V j, ‖u‖ = ‖w‖ → u = 0 := by
    intro i j hij u hu w hw heq
    have hmem : ‖u‖ ∈ (Set.image norm (V i : Set E)) ∩ (Set.image norm (V j : Set E)) :=
      ⟨⟨u, hu, rfl⟩, ⟨w, hw, heq.symm⟩⟩
    rw [hdisj hij, Set.mem_singleton_iff] at hmem
    exact norm_eq_zero.mp hmem
  -- Prove by Finset induction that partial sums attain their norm at some summand and equal sup.
  have hsum_norm : ∀ (s : Finset ι) (v : ∀ i, V i),
      ‖∑ i ∈ s, (v i : E)‖ = ((s.sup (fun i => ‖(v i : E)‖₊) : ℝ≥0) : ℝ) ∧
      (∑ i ∈ s, (v i : E) = 0 ∨ ∃ i ∈ s, ‖∑ j ∈ s, (v j : E)‖ = ‖(v i : E)‖) := by
    intro s v
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a t ha ih =>
      rcases ih with ⟨hsup_t, hzero_or_att⟩
      rw [Finset.sum_insert ha, Finset.sup_insert, NNReal.coe_max, coe_nnNorm, ← hsup_t]
      set u : E := (v a : E)
      set S : E := ∑ j ∈ t, (v j : E)
      by_cases hne_norm : ‖u‖ = ‖S‖
      · rcases hzero_or_att with hS0 | ⟨j, hj_mem, hS_eq⟩
        · have hu0 : u = 0 := by
            rw [hS0, norm_zero] at hne_norm
            exact norm_eq_zero.mp hne_norm
          refine ⟨by simp [hu0, hS0], Or.inl (by simp [hu0, hS0])⟩
        · have haj : a ≠ j := fun h => ha (h ▸ hj_mem)
          have hu0 : u = 0 := hdisj_zero haj u (v a).2 (v j : E) (v j).2 (hne_norm.trans hS_eq)
          have hS0 : S = 0 := by
            rw [hu0, norm_zero] at hne_norm
            exact norm_eq_zero.mp hne_norm.symm
          refine ⟨by simp [hu0, hS0], Or.inl (by simp [hu0, hS0])⟩
      · have hmax := norm_add_eq_max_of_norm_ne hne_norm
        refine ⟨hmax, Or.inr ?_⟩
        rcases le_total ‖u‖ ‖S‖ with hle | hge
        · rw [hmax, max_eq_right hle]
          rcases hzero_or_att with hS0 | ⟨j, hj_mem, hS_eq⟩
          · rw [hS0, norm_zero] at hle
            have hu0 : (v a : E) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg u))
            exact ⟨a, Finset.mem_insert_self a t, by simp [hu0, hS0]⟩
          · exact ⟨j, Finset.mem_insert_of_mem hj_mem, hS_eq⟩
        · rw [hmax, max_eq_left hge]
          exact ⟨a, Finset.mem_insert_self a t, rfl⟩
  refine ⟨?_, fun v => (hsum_norm Finset.univ v).1⟩
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx_i hx_other
  have hx_sup : x ∈ (Finset.univ.erase i).sup V := by
    have hle : (⨆ j ≠ i, V j) ≤ (Finset.univ.erase i).sup V :=
      iSup_le fun j => iSup_le fun hj =>
        Finset.le_sup (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact hle hx_other
  obtain ⟨v, hx_sum⟩ := mem_finset_sup_exists_sum V (Finset.univ.erase i) hx_sup
  let w : ∀ k, V k := fun k => if hk : k = i then hk ▸ ⟨-x, (V i).neg_mem hx_i⟩ else v k
  have hw_sum : ∑ k : ι, (w k : E) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hwi : (w i : E) = -x := by simp [w]
    have hwe : ∑ k ∈ Finset.univ.erase i, (w k : E) = ∑ k ∈ Finset.univ.erase i, (v k : E) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [w, hne]
    rw [hwi, hwe, ← hx_sum, neg_add_cancel]
  have hnorm_w := (hsum_norm Finset.univ w).1
  rw [hw_sum, norm_zero] at hnorm_w
  have hle_sup : ‖(w i : E)‖ ≤ ((Finset.univ.sup (fun k => ‖(w k : E)‖₊) : ℝ≥0) : ℝ) := by
    rw [← coe_nnNorm]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k => ‖(w k : E)‖₊) (Finset.mem_univ i))
  rw [← hnorm_w] at hle_sup
  have hwi : (w i : E) = -x := by simp [w]
  rw [hwi, norm_neg] at hle_sup
  exact norm_eq_zero.mp (le_antisymm hle_sup (norm_nonneg x))

/-- Lemma 4.6 (`\label{le-2.7}`): if `(α i)` is an orthogonal basis of `V i` for each `i : ι` and
`{‖u‖ | u ∈ V i} ∩ {‖w‖ | w ∈ V j} = {0}` for all `i ≠ j`, then the concatenated family
`((α p.1 p.2))_{p : Σ i, κ i}` is an orthogonal basis of `⨆ i, V i` over `ℚ_[p]`. -/
theorem lemma_4_6 (p : ℕ) [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [IsUltrametricDist E]
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (V : ι → Submodule ℚ_[p] E) (α : ∀ i, κ i → V i)
    (hα : ∀ i, IsOrthogonalBasis p (α i))
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j →
      (Set.image norm (V i : Set E)) ∩ (Set.image norm (V j : Set E)) = {0}) :
    IsOrthogonalBasis p (fun q : Σ i : ι, κ i =>
      (⟨(α q.1 q.2 : E), Submodule.mem_iSup_of_mem q.1 (α q.1 q.2).2⟩ : ↥(⨆ i, V i))) := by
  have hV_orth : IsOrthogonalSubspaceFamily p V := lemma_4_6_subspaceFamily p V hdisj
  set W : Submodule ℚ_[p] E := ⨆ i, V i
  set β : (Σ i, κ i) → W := fun q => ⟨(α q.1 q.2 : E), Submodule.mem_iSup_of_mem q.1 (α q.1 q.2).2⟩
  have hnorm_eq : ∀ c : (Σ i, κ i) → ℚ_[p],
      ‖∑ q : Σ i, κ i, c q • β q‖ =
        ((Finset.univ.sup (fun q : Σ i, κ i => ‖c q • β q‖₊) : ℝ≥0) : ℝ) := by
    intro c
    change ‖((∑ q : Σ i, κ i, c q • β q : W) : E)‖ = _
    rw [Submodule.coe_sum, Fintype.sum_sigma]
    let v : ∀ i, V i := fun i => ∑ r : κ i, c ⟨i, r⟩ • α i r
    have hv_coe : ∀ i, (v i : E) = ∑ r : κ i, ((c ⟨i, r⟩ • β ⟨i, r⟩ : W) : E) := by
      intro i
      dsimp only [v, β]
      rw [Submodule.coe_sum]
      rfl
    have hsum_v : ∑ i : ι, ∑ r : κ i, ((c ⟨i, r⟩ • β ⟨i, r⟩ : W) : E) = ∑ i : ι, (v i : E) :=
      Finset.sum_congr rfl fun i _ => (hv_coe i).symm
    rw [hsum_v, hV_orth.2 v]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      have h_i : ‖(v i : E)‖₊ = Finset.univ.sup (fun r : κ i => ‖c ⟨i, r⟩ • α i r‖₊) := by
        apply NNReal.eq
        simpa [v] using (hα i).2.2 (fun r => c ⟨i, r⟩)
      rw [h_i]
      refine Finset.sup_le fun r _ => ?_
      exact Finset.le_sup (f := fun q : Σ i, κ i => ‖c q • β q‖₊)
        (Finset.mem_univ (⟨i, r⟩ : Σ i, κ i))
    · refine Finset.sup_le fun q _ => ?_
      have h_i : ‖(v q.1 : E)‖₊ = Finset.univ.sup (fun r : κ q.1 => ‖c ⟨q.1, r⟩ • α q.1 r‖₊) := by
        apply NNReal.eq
        simpa [v] using (hα q.1).2.2 (fun r => c ⟨q.1, r⟩)
      have h1 : ‖c q • β q‖₊ ≤ ‖(v q.1 : E)‖₊ := by
        rw [h_i]
        exact Finset.le_sup (f := fun r : κ q.1 => ‖c ⟨q.1, r⟩ • α q.1 r‖₊) (Finset.mem_univ q.2)
      exact le_trans h1 (Finset.le_sup (f := fun i : ι => ‖(v i : E)‖₊) (Finset.mem_univ q.1))
  have hli : LinearIndependent ℚ_[p] β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h0 := hnorm_eq c
    rw [hc, norm_zero] at h0
    have hle : ‖c q • β q‖ ≤ ((Finset.univ.sup (fun r => ‖c r • β r‖₊) : ℝ≥0) : ℝ) := by
      rw [← coe_nnNorm]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r => ‖c r • β r‖₊) (Finset.mem_univ q))
    rw [← h0, norm_smul] at hle
    have hβ_ne : (β q : E) ≠ 0 := by
      intro hz
      exact (hα q.1).ne_zero p q.2 (Subtype.ext hz)
    have hmul0 : ‖c q‖ * ‖(β q : E)‖ = 0 :=
      le_antisymm hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact norm_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (norm_ne_zero_iff.mpr hβ_ne))
  have hspan : Submodule.span ℚ_[p] (Set.range β) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    suffices hmap : x ∈ Submodule.map W.subtype (Submodule.span ℚ_[p] (Set.range β)) by
      rcases hmap with ⟨y, hy, hyx⟩
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← hy_eq]
    have hle_W : W ≤ Submodule.map W.subtype (Submodule.span ℚ_[p] (Set.range β)) := by
      refine iSup_le fun i y hy => ?_
      have hy_i : (⟨y, hy⟩ : V i) ∈ Submodule.span ℚ_[p] (Set.range (α i)) := by
        rw [(hα i).2.1]
        trivial
      exact Submodule.span_induction
        (p := fun (z : V i) _ =>
          (z : E) ∈ Submodule.map W.subtype (Submodule.span ℚ_[p] (Set.range β)))
        (fun z hz => by
          rcases hz with ⟨r, rfl⟩
          exact ⟨β ⟨i, r⟩, Submodule.subset_span (Set.mem_range_self (⟨i, r⟩ : Σ i, κ i)), rfl⟩)
        (Submodule.zero_mem _)
        (fun u w _ _ hu hw => Submodule.add_mem _ hu hw)
        (fun a u _ hu => Submodule.smul_mem _ a hu)
        hy_i
    exact hle_W hx
  exact ⟨hli, hspan, hnorm_eq⟩

/-- Theorem 4.7 (`\label{th-2.8}`): let `K` be a finite extension of `ℚ_[p]` with residue degree
`f = inertiaDegree ℚ_[p] K` and ramification index `e = ramificationIndex ℚ_[p] K`. Let `π` be a
uniformizer of `K` and `s : Fin f → 𝒪[K]` a family whose residues in `𝓀[K]` form a basis of `𝓀[K]`
over `𝔽_p = ZMod p`. Then `(s_i * π^j)_{(i, j) : Fin f × Fin e}` is an orthogonal basis of `K` over
`ℚ_[p]`. -/
theorem theorem_4_7 (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    {π : Kˣ} (hπ : TauCeti.IsUniformizer (K := K) π)
    (s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K])
    (hs_basis : let _ := residueFieldAlgebraZMod p K
                LinearIndependent (ZMod p) (fun i => IsLocalRing.residue 𝒪[K] (s i)) ∧
                Submodule.span (ZMod p) (Set.range fun i => IsLocalRing.residue 𝒪[K] (s i)) = ⊤) :
    IsOrthogonalBasis p
      (fun ij : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.ramificationIndex ℚ_[p] K) =>
        (s ij.1 : K) * (π : K) ^ (ij.2 : ℕ)) := by
  have _ : IsUltrametricDist K := isUltrametricDist_of_padicExtension p K
  let f := TauCeti.inertiaDegree ℚ_[p] K
  let e := TauCeti.ramificationIndex ℚ_[p] K
  have hf_pos : 0 < f := TauCeti.inertiaDegree_pos
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos
  dsimp only at hs_basis
  let _ := residueFieldAlgebraZMod p K
  have hs_li : LinearIndependent (ZMod p) (fun i : Fin f => IsLocalRing.residue 𝒪[K] (s i)) :=
    hs_basis.1
  have hs_norm : ∀ i : Fin f, ‖(s i : K)‖ = 1 := by
    intro i
    have hres_ne : IsLocalRing.residue 𝒪[K] (s i) ≠ 0 := hs_li.ne_zero i
    have hunit : IsUnit (s i) := (IsLocalRing.residue_ne_zero_iff_isUnit (s i)).mp hres_ne
    exact (isUnit_integerRing_iff_norm_eq_one (p := p) (s i)).mp hunit
  -- Step 1: `(s i : K)` is `ℚ_[p]`-linearly independent (hence so is `(s i * π^j)` for each `j`).
  have hs_li_Qp : LinearIndependent ℚ_[p] (fun i : Fin f => (s i : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    by_contra hci₀
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin f => ‖c i‖)
      ⟨i₀, Finset.mem_univ i₀⟩
    have hm_ne : c m ≠ 0 := by
      have hpos : 0 < ‖c i₀‖ := norm_pos_iff.mpr hci₀
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos (hm_max i₀ (Finset.mem_univ i₀))))
    let d : Fin f → ℤ_[p] := fun i =>
      ⟨c i / c m, by
        rw [PadicInt.mem_subring_iff, norm_div]
        exact div_le_one_of_le₀ (hm_max i (Finset.mem_univ i)) (norm_nonneg (c m))⟩
    have hd_sum : ∑ i : Fin f, (d i : ℚ_[p]) • (s i : K) = 0 := by
      have hdiv : (c m)⁻¹ • ∑ i : Fin f, c i • (s i : K) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at hdiv
      convert hdiv using 2 with i
      change (c i / c m) • (s i : K) = (c m)⁻¹ • (c i • (s i : K))
      rw [smul_smul, div_eq_inv_mul]
    have hterm_O : ∀ i : Fin f, (d i : ℚ_[p]) • (s i : K) ∈ 𝒪[K] := fun i => by
      rw [mem_integerRing_iff_norm_le_one (p := p), norm_smul, hs_norm i, mul_one,
        ← PadicInt.norm_def]
      exact PadicInt.norm_le_one (d i)
    have hsum_O : (∑ i : Fin f, ⟨(d i : ℚ_[p]) • (s i : K), hterm_O i⟩ : 𝒪[K]) = 0 := by
      apply Subtype.ext
      simpa using hd_sum
    have hres_sum : ∑ i : Fin f, PadicInt.toZMod (d i) • IsLocalRing.residue 𝒪[K] (s i) = 0 := by
      have h0 := congrArg (IsLocalRing.residue 𝒪[K]) hsum_O
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (residue_smul_padicInt (p := p) (d i) (s i) (hterm_O i)).symm
    have hdm_zero : PadicInt.toZMod (d m) = 0 :=
      Fintype.linearIndependent_iff.mp hs_li (fun i => PadicInt.toZMod (d i)) hres_sum m
    have hdm_one : d m = 1 := by
      apply Subtype.ext
      exact div_self hm_ne
    rw [hdm_one, map_one] at hdm_zero
    exact one_ne_zero hdm_zero
  -- Step 2: define `V j` for `j : Fin e` and apply Theorem 3.3 to get an orthogonal basis on each.
  let φ : Fin e → Fin f → K := fun j i => (s i : K) * (π : K) ^ (j : ℕ)
  let V : Fin e → Submodule ℚ_[p] K := fun j => Submodule.span ℚ_[p] (Set.range (φ j))
  let α : ∀ j : Fin e, Fin f → V j := fun j i =>
    ⟨φ j i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hα_orth : ∀ j : Fin e, IsOrthogonalBasis p (α j) := by
    intro j
    have hφ_li : LinearIndependent ℚ_[p] (φ j) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hπj_ne : (π : K) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ π.ne_zero
      have hc' : (∑ k : Fin f, c k • (s k : K)) * (π : K) ^ (j : ℕ) = 0 := by
        rw [Finset.sum_mul]
        simpa only [φ, smul_mul_assoc] using hc
      exact Fintype.linearIndependent_iff.mp hs_li_Qp c
        ((mul_eq_zero.mp hc').resolve_right hπj_ne) i
    have hα_li : LinearIndependent ℚ_[p] (α j) := hφ_li.of_comp (V j).subtype
    have hα_span : Submodule.span ℚ_[p] (Set.range (α j)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.map (V j).subtype (Submodule.span ℚ_[p] (Set.range (α j))) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hx
      rcases hx' with ⟨y, hy, hyx⟩
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← hy_eq]
    let bj : Module.Basis (Fin f) ℚ_[p] (V j) := Module.Basis.mk hα_li (le_of_eq hα_span.symm)
    have hbj_coe : ⇑bj = α j := by simp [bj]
    have heq_norm : ∀ i : Fin f, ‖(bj i : K)‖ = ‖(bj ⟨0, hf_pos⟩ : K)‖ := by
      intro i
      rw [hbj_coe]
      change ‖(s i : K) * (π : K) ^ (j : ℕ)‖ = ‖(s ⟨0, hf_pos⟩ : K) * (π : K) ^ (j : ℕ)‖
      rw [norm_mul, norm_mul, hs_norm i, hs_norm ⟨0, hf_pos⟩]
    have hs_j : ‖(π : K) ^ ((j : ℕ) : ℤ)‖ = ‖(bj ⟨0, hf_pos⟩ : K)‖ := by
      rw [hbj_coe]
      change ‖(π : K) ^ ((j : ℕ) : ℤ)‖ = ‖(s ⟨0, hf_pos⟩ : K) * (π : K) ^ (j : ℕ)‖
      rw [zpow_natCast, norm_mul, hs_norm ⟨0, hf_pos⟩, one_mul]
    have hscaled : (fun i : Fin f => scaledResidue π ((j : ℕ) : ℤ) (bj i : K)) =
        fun i : Fin f => IsLocalRing.residue 𝒪[K] (s i) := by
      ext i
      rw [hbj_coe]
      have hcancel : (π : K) ^ (-((j : ℕ) : ℤ)) * ((s i : K) * (π : K) ^ (j : ℕ)) = (s i : K) := by
        calc
          (π : K) ^ (-((j : ℕ) : ℤ)) * ((s i : K) * (π : K) ^ (j : ℕ))
            = (s i : K) * ((π : K) ^ (-((j : ℕ) : ℤ)) * (π : K) ^ ((j : ℕ) : ℤ)) := by
              rw [zpow_natCast]
              ring
          _ = (s i : K) := by
            rw [← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero, mul_one]
      have hmem : (π : K) ^ (-((j : ℕ) : ℤ)) * (α j i : K) ∈ 𝒪[K] := by
        change (π : K) ^ (-((j : ℕ) : ℤ)) * ((s i : K) * (π : K) ^ (j : ℕ)) ∈ 𝒪[K]
        rw [hcancel]
        exact (s i).2
      rw [scaledResidue_eq_residue hmem]
      congr 1
      apply Subtype.ext
      exact hcancel
    have hth := (theorem_3_3 p hf_pos bj heq_norm hπ hs_j).mpr (by
      dsimp only
      rwa [hscaled])
    rwa [hbj_coe] at hth
  -- Step 3: pairwise disjoint nonzero norm sets via normalizedValuation modulo `e`.
  have hval_V : ∀ (j : Fin e) {v : K}, v ∈ V j → ∀ hv : v ≠ 0,
      ∃ k : ℤ, (TauCeti.normalizedValuation K (Units.mk0 v hv)).toAdd = (e : ℤ) * k + (j : ℕ) := by
    intro j v hv_mem hv_ne
    let vj : V j := ⟨v, hv_mem⟩
    let bj : Module.Basis (Fin f) ℚ_[p] (V j) := (hα_orth j).toBasis p
    have hv_sum : vj = ∑ i : Fin f, bj.repr vj i • α j i := by
      have h1 := (bj.sum_repr vj).symm
      simpa [bj] using h1
    have hv_norm : ‖v‖ =
        ((Finset.univ.sup (fun i : Fin f => ‖bj.repr vj i • α j i‖₊) : ℝ≥0) : ℝ) := by
      change ‖vj‖ = _
      conv_lhs => rw [hv_sum]
      exact (hα_orth j).2.2 (bj.repr vj)
    have h_univ : (Finset.univ : Finset (Fin f)).Nonempty := ⟨⟨0, hf_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ h_univ
      (fun i : Fin f => ‖bj.repr vj i • α j i‖₊)
    rw [hi₀_eq, coe_nnNorm] at hv_norm
    change ‖v‖ = ‖bj.repr vj i₀ • ((s i₀ : K) * (π : K) ^ (j : ℕ))‖ at hv_norm
    rw [norm_smul, norm_mul, hs_norm i₀, one_mul] at hv_norm
    have hai₀ : bj.repr vj i₀ ≠ 0 := by
      intro ha0
      rw [ha0, norm_zero, zero_mul] at hv_norm
      exact hv_ne (norm_eq_zero.mp hv_norm)
    let au : ℚ_[p]ˣ := Units.mk0 (bj.repr vj i₀) hai₀
    let wu : Kˣ := Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) au * π ^ (j : ℕ)
    have hnorm_wu : ‖v‖ = ‖(wu : K)‖ := by
      dsimp only [wu]
      rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val,
        norm_mul, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
      exact hv_norm
    have hval_eq : (TauCeti.normalizedValuation K (Units.mk0 v hv_ne)).toAdd =
        (TauCeti.normalizedValuation K wu).toAdd := by
      rw [TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq,
        ← (ValuativeRel.valuation K).veq_iff_eq]
      exact ⟨(vle_iff_norm_le (p := p) _ _).mpr hnorm_wu.le,
        (vle_iff_norm_le (p := p) _ _).mpr hnorm_wu.ge⟩
    refine ⟨(TauCeti.normalizedValuation ℚ_[p] au).toAdd, ?_⟩
    have hπ_val : (TauCeti.normalizedValuation K π).toAdd = 1 := by
      rw [(TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]
    rw [hval_eq]
    dsimp only [wu]
    rw [map_mul, toAdd_mul, TauCeti.toAdd_normalizedValuation_algebraMap,
      map_pow, toAdd_pow, hπ_val, nsmul_eq_mul, mul_one]
  have hdisj : ∀ ⦃j₁ j₂ : Fin e⦄, j₁ ≠ j₂ →
      (Set.image norm (V j₁ : Set K)) ∩ (Set.image norm (V j₂ : Set K)) = {0} := by
    intro j₁ j₂ hj_ne
    ext r
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, hw_eq⟩⟩
      by_contra hu_norm_ne
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_norm_ne
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by
        rw [hw_eq]
        exact hu_norm_ne)
      obtain ⟨k₁, hk₁⟩ := hval_V j₁ hu hu_ne
      obtain ⟨k₂, hk₂⟩ := hval_V j₂ hw hw_ne
      have hval_uw : (TauCeti.normalizedValuation K (Units.mk0 u hu_ne)).toAdd =
          (TauCeti.normalizedValuation K (Units.mk0 w hw_ne)).toAdd := by
        rw [TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq,
          ← (ValuativeRel.valuation K).veq_iff_eq]
        exact ⟨(vle_iff_norm_le (p := p) _ _).mpr hw_eq.symm.le,
          (vle_iff_norm_le (p := p) _ _).mpr hw_eq.symm.ge⟩
      rw [hk₁, hk₂] at hval_uw
      have hj1_lt : ((j₁ : ℕ) : ℤ) < (e : ℤ) := Nat.cast_lt.mpr j₁.2
      have hj2_lt : ((j₂ : ℕ) : ℤ) < (e : ℤ) := Nat.cast_lt.mpr j₂.2
      have hj1_nn : (0 : ℤ) ≤ ((j₁ : ℕ) : ℤ) := Nat.cast_nonneg _
      have hj2_nn : (0 : ℤ) ≤ ((j₂ : ℕ) : ℤ) := Nat.cast_nonneg _
      have hk_eq : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq_k | hgt
        · exfalso
          nlinarith
        · exact heq_k
        · exfalso
          nlinarith
      rw [hk_eq] at hval_uw
      have hj_eq_int : ((j₁ : ℕ) : ℤ) = ((j₂ : ℕ) : ℤ) := add_left_cancel hval_uw
      exact hj_ne (Fin.ext (Int.ofNat.inj hj_eq_int))
    · rintro rfl
      exact ⟨⟨0, (V j₁).zero_mem, norm_zero⟩, ⟨0, (V j₂).zero_mem, norm_zero⟩⟩
  -- Step 4: concatenate via Lemma 4.6 and reindex along `(Fin f × Fin e) ≃ (Σ _ : Fin e, Fin f)`.
  have hsigma := (lemma_4_6 p V α hα_orth hdisj).isOrthogonalFamily_coe p
  let eqv : (Fin f × Fin e) ≃ (Σ _ : Fin e, Fin f) :=
    { toFun := fun ij => ⟨ij.2, ij.1⟩
      invFun := fun ji => (ji.2, ji.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let fam : Fin f × Fin e → K := fun ij => (s ij.1 : K) * (π : K) ^ (ij.2 : ℕ)
  have hfam_li : LinearIndependent ℚ_[p] fam :=
    LinearIndependent.comp hsigma.1 eqv eqv.injective
  have hfam_norm : ∀ c : Fin f × Fin e → ℚ_[p],
      ‖∑ ij, c ij • fam ij‖ = ((Finset.univ.sup (fun ij => ‖c ij • fam ij‖₊) : ℝ≥0) : ℝ) := by
    intro c
    have hsum_eq : ∑ ij : Fin f × Fin e, c ij • fam ij =
        ∑ q : Σ _ : Fin e, Fin f, c (eqv.symm q) • (α q.1 q.2 : K) :=
      Equiv.sum_comp eqv.symm (fun ij => c ij • fam ij) |>.symm
    rw [hsum_eq, hsigma.2 (fun q => c (eqv.symm q))]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      exact Finset.le_sup (f := fun ij => ‖c ij • fam ij‖₊) (Finset.mem_univ (eqv.symm q))
    · refine Finset.sup_le fun ij _ => ?_
      have hval : ‖c ij • fam ij‖₊ =
          ‖c (eqv.symm (eqv ij)) • (α (eqv ij).1 (eqv ij).2 : K)‖₊ := by
        rw [eqv.symm_apply_apply]
        rfl
      rw [hval]
      exact Finset.le_sup
        (f := fun q : Σ _ : Fin e, Fin f => ‖c (eqv.symm q) • (α q.1 q.2 : K)‖₊)
        (Finset.mem_univ (eqv ij))
  have hcard : Fintype.card (Fin f × Fin e) = Module.finrank ℚ_[p] K := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)
  have hfam_span : Submodule.span ℚ_[p] (Set.range fam) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hfam_li).trans hcard)
  exact ⟨hfam_li, hfam_span, hfam_norm⟩

end RamifiedBasis

/-! ### Lemma 4.9 and Theorem 4.10: Compositum `ℚ_[p](θ, π)` Orthogonal Basis -/

section CompositumBasis

/-- Lemma 4.9 (`\label{le-2.10}`): let `K₁ = ℚ_[p](θ)` be an unramified extension of degree `f`
over `ℚ_[p]` and `K₂ = ℚ_[p](π)` be a totally ramified extension of degree `e` over `ℚ_[p]` inside
a local field `K = ℚ_[p](θ, π)`. Then `[K : ℚ_[p]] = e * f`, `inertiaDegree ℚ_[p] K = f`, and
`ramificationIndex ℚ_[p] K = e`. -/
theorem lemma_4_9 (p : ℕ) [Fact p.Prime]
    {K K₁ K₂ : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    [Algebra ℚ_[p] K₁] [ValuativeExtension ℚ_[p] K₁] [Algebra K₁ K] [IsScalarTower ℚ_[p] K₁ K]
    [ValuativeExtension K₁ K]
    [Field K₂] [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂]
    [Algebra ℚ_[p] K₂] [ValuativeExtension ℚ_[p] K₂] [Algebra K₂ K] [IsScalarTower ℚ_[p] K₂ K]
    [ValuativeExtension K₂ K]
    [TauCeti.IsUnramified ℚ_[p] K₁] (hram₂ : TauCeti.IsTotallyRamified ℚ_[p] K₂)
    {θ : K₁} {π : K₂} (_hK₁ : ℚ_[p]⟮θ⟯ = ⊤) (hK₂ : ℚ_[p]⟮π⟯ = ⊤)
    (hK : ℚ_[p]⟮algebraMap K₁ K θ, algebraMap K₂ K π⟯ = ⊤) :
    Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] K₂ * Module.finrank ℚ_[p] K₁ ∧
    TauCeti.inertiaDegree ℚ_[p] K = Module.finrank ℚ_[p] K₁ ∧
    TauCeti.ramificationIndex ℚ_[p] K = Module.finrank ℚ_[p] K₂ := by
  have _ : FiniteDimensional ℚ_[p] K₁ := TauCeti.finite_of_valuativeExtension ℚ_[p] K₁
  have _ : FiniteDimensional ℚ_[p] K₂ := TauCeti.finite_of_valuativeExtension ℚ_[p] K₂
  have _ : FiniteDimensional K₁ K := Module.Finite.of_restrictScalars_finite ℚ_[p] K₁ K
  set f := Module.finrank ℚ_[p] K₁
  set e := Module.finrank ℚ_[p] K₂
  have hf_pos : 0 < f := Module.finrank_pos
  have he_pos : 0 < e := Module.finrank_pos
  -- Residue degree is at least `f`.
  have hf_le : f ≤ TauCeti.inertiaDegree ℚ_[p] K := by
    rw [TauCeti.IsUnramified.inertiaDegree_tower_eq ℚ_[p] K₁ K]
    exact Nat.le_mul_of_pos_right f TauCeti.inertiaDegree_pos
  -- Ramification index is at least `e`.
  have he_K₂ : TauCeti.ramificationIndex ℚ_[p] K₂ = e := by
    have hf1 : TauCeti.inertiaDegree ℚ_[p] K₂ = 1 :=
      (TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one ℚ_[p] K₂).mp hram₂
    have hef2 := TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K₂
    rw [hf1, mul_one] at hef2
    exact hef2
  have he_le : e ≤ TauCeti.ramificationIndex ℚ_[p] K := by
    rw [TauCeti.ramificationIndex_tower (K := ℚ_[p]) (L := K₂) K, he_K₂]
    exact Nat.le_mul_of_pos_right e TauCeti.ramificationIndex_pos
  -- `[K : ℚ_[p]] ≤ e * f` because `K = K₁(πK)` and `minpoly K₁ πK ∣ minpoly ℚ_[p] π`.
  set πK : K := algebraMap K₂ K π
  set θK : K := algebraMap K₁ K θ
  have hK₁_top : K₁⟮πK⟯ = (⊤ : IntermediateField K₁ K) := by
    rw [eq_top_iff]
    intro x _
    have hle : (⊤ : IntermediateField ℚ_[p] K) ≤ (K₁⟮πK⟯).restrictScalars ℚ_[p] := by
      rw [← hK, IntermediateField.adjoin_le_iff]
      intro y hy
      rcases hy with rfl | hy'
      · exact IntermediateField.algebraMap_mem (K₁⟮πK⟯) θ
      · rw [Set.mem_singleton_iff] at hy'
        subst hy'
        exact IntermediateField.mem_adjoin_simple_self K₁ πK
    exact hle trivial
  have htop_le : Module.finrank K₁ K ≤ e := by
    have hdeg1 : Module.finrank K₁ K = (minpoly K₁ πK).natDegree :=
      ((Field.primitive_element_iff_minpoly_natDegree_eq K₁ πK).mp hK₁_top).symm
    have hdeg2 : (minpoly ℚ_[p] π).natDegree = e :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] π).mp hK₂
    have hint_π : IsIntegral ℚ_[p] π := IsIntegral.of_finite ℚ_[p] π
    have haev_πK : aeval πK ((minpoly ℚ_[p] π).map (algebraMap ℚ_[p] K₁)) = 0 := by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply K π (minpoly ℚ_[p] π),
        minpoly.aeval, map_zero]
    have hdvd : minpoly K₁ πK ∣ (minpoly ℚ_[p] π).map (algebraMap ℚ_[p] K₁) :=
      minpoly.dvd K₁ πK haev_πK
    have hle_deg := Polynomial.natDegree_le_of_dvd hdvd ((minpoly.monic hint_π).map _).ne_zero
    rw [(minpoly.monic hint_π).natDegree_map, hdeg2, ← hdeg1] at hle_deg
    exact hle_deg
  have hfin_le : Module.finrank ℚ_[p] K ≤ e * f := by
    rw [← Module.finrank_mul_finrank ℚ_[p] K₁ K, mul_comm e f]
    exact Nat.mul_le_mul_left f htop_le
  have hef_K := ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)
  have hprod_le : e * f ≤ TauCeti.ramificationIndex ℚ_[p] K * TauCeti.inertiaDegree ℚ_[p] K :=
    Nat.mul_le_mul he_le hf_le
  have hfin_eq : Module.finrank ℚ_[p] K = e * f := by nlinarith
  have he_eq : TauCeti.ramificationIndex ℚ_[p] K = e := by nlinarith
  have hf_eq : TauCeti.inertiaDegree ℚ_[p] K = f := by nlinarith
  exact ⟨hfin_eq, hf_eq, he_eq⟩

/-- Theorem 4.10 (`\label{th-2.11}`): let `K₁ = ℚ_[p](θ)` be an unramified extension of degree `f`
over `ℚ_[p]` and `K₂ = ℚ_[p](π)` be a totally ramified extension of degree `e` over `ℚ_[p]` inside
`K = ℚ_[p](θ, π)`, where `‖θ_K‖ = 1`, `minpoly ℚ_[p] θ_K` is irreducible modulo `p`, and `π` is a
uniformizer of `K₂`. Then `(θ_K ^ i * π_K ^ j)_{(i, j) : Fin f × Fin e}` is an orthogonal basis of
`K` over `ℚ_[p]`. -/
theorem theorem_4_10 (p : ℕ) [Fact p.Prime]
    {K K₁ K₂ : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    [Algebra ℚ_[p] K₁] [ValuativeExtension ℚ_[p] K₁] [Algebra K₁ K] [IsScalarTower ℚ_[p] K₁ K]
    [ValuativeExtension K₁ K]
    [Field K₂] [ValuativeRel K₂] [TopologicalSpace K₂] [IsNonarchimedeanLocalField K₂]
    [Algebra ℚ_[p] K₂] [ValuativeExtension ℚ_[p] K₂] [Algebra K₂ K] [IsScalarTower ℚ_[p] K₂ K]
    [ValuativeExtension K₂ K]
    [TauCeti.IsUnramified ℚ_[p] K₁] (hram₂ : TauCeti.IsTotallyRamified ℚ_[p] K₂)
    {θ : K₁} {π : K₂ˣ} (hK₁ : ℚ_[p]⟮θ⟯ = ⊤) (hK₂ : ℚ_[p]⟮(π : K₂)⟯ = ⊤)
    (hK : ℚ_[p]⟮algebraMap K₁ K θ, algebraMap K₂ K (π : K₂)⟯ = ⊤)
    (hθ_norm : ‖algebraMap K₁ K θ‖ = 1)
    (hirr : Irreducible (minpolyModP (p := p) (algebraMap K₁ K θ)))
    (hπ_unif : TauCeti.IsUniformizer (K := K₂) π) :
    IsOrthogonalBasis p
      (fun ij : Fin (Module.finrank ℚ_[p] K₁) × Fin (Module.finrank ℚ_[p] K₂) =>
        (algebraMap K₁ K θ) ^ (ij.1 : ℕ) * (algebraMap K₂ K (π : K₂)) ^ (ij.2 : ℕ)) := by
  have _ : FiniteDimensional ℚ_[p] K₁ := TauCeti.finite_of_valuativeExtension ℚ_[p] K₁
  have _ : FiniteDimensional ℚ_[p] K₂ := TauCeti.finite_of_valuativeExtension ℚ_[p] K₂
  obtain ⟨_, hf_eq, he_eq⟩ := lemma_4_9 p hram₂ hK₁ hK₂ hK
  -- Step 1: `K/K₂` is unramified since `e(K/ℚ_[p]) = e(K₂/ℚ_[p]) = e`, so `π_K` is a uniformizer.
  have he_K₂ : TauCeti.ramificationIndex ℚ_[p] K₂ = Module.finrank ℚ_[p] K₂ := by
    have hf1 : TauCeti.inertiaDegree ℚ_[p] K₂ = 1 :=
      (TauCeti.isTotallyRamified_iff_inertiaDegree_eq_one ℚ_[p] K₂).mp hram₂
    have hef2 := TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K₂
    rw [hf1, mul_one] at hef2
    exact hef2
  have hunram_top : TauCeti.IsUnramified K₂ K := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one]
    have htower := TauCeti.ramificationIndex_tower (K := ℚ_[p]) (L := K₂) K
    rw [he_eq, he_K₂] at htower
    have he_pos : 0 < Module.finrank ℚ_[p] K₂ := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
  obtain ⟨ϖ₂, hϖ₂, hϖ₂_coe⟩ :=
    (TauCeti.isUniformizer_iff_exists_irreducible K₂ π).mp hπ_unif
  let πK_u : Kˣ := Units.map (algebraMap K₂ K : K₂ →* K) π
  have hπK_unif : TauCeti.IsUniformizer (K := K) πK_u := by
    rw [TauCeti.isUniformizer_iff_exists_irreducible]
    refine ⟨algebraMap 𝒪[K₂] 𝒪[K] ϖ₂, TauCeti.IsUnramified.irreducible_algebraMap hϖ₂, ?_⟩
    change algebraMap K₂ K (ϖ₂ : K₂) = algebraMap K₂ K (π : K₂)
    rw [hϖ₂_coe]
  -- Step 2: `minpoly (ZMod p) θ̄_K` has degree `f = inertiaDegree ℚ_[p] K`, giving a residue basis.
  set θK : K := algebraMap K₁ K θ
  have hmp_eq : minpoly ℚ_[p] θK = minpoly ℚ_[p] θ :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ_[p] K₁ K) (algebraMap K₁ K).injective θ
  have hdeg_mod : (minpolyModP (p := p) θK).natDegree = Module.finrank ℚ_[p] K₁ := by
    rw [minpolyModP_natDegree (p := p) hθ_norm.le, hmp_eq,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p] θ).mp hK₁]
  let _ := residueFieldAlgebraZMod p K
  obtain ⟨hint_bar, hdvd⟩ := residue_isIntegral_and_minpoly_dvd p hθ_norm.le
  have hdvd_rev : minpolyModP (p := p) θK ∣
      minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K]
          ⟨θK, (mem_integerRing_iff_norm_le_one (p := p) θK).mpr hθ_norm.le⟩) :=
    (minpoly.irreducible hint_bar).dvd_symm hirr hdvd
  have hf_le_deg : Module.finrank ℚ_[p] K₁ ≤
      (minpoly (ZMod p)
        (IsLocalRing.residue 𝒪[K]
          ⟨θK, (mem_integerRing_iff_norm_le_one (p := p) θK).mpr hθ_norm.le⟩)).natDegree := by
    rw [← hdeg_mod]
    exact Polynomial.natDegree_le_of_dvd hdvd_rev (minpoly.ne_zero hint_bar)
  set θKO : 𝒪[K] := ⟨θK, (mem_integerRing_iff_norm_le_one (p := p) θK).mpr hθ_norm.le⟩
  let s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K] := fun i => θKO ^ (i : ℕ)
  have hs_res_li : LinearIndependent (ZMod p) (fun i => IsLocalRing.residue 𝒪[K] (s i)) := by
    have heq_fn : (fun i : Fin (TauCeti.inertiaDegree ℚ_[p] K) => IsLocalRing.residue 𝒪[K] (s i)) =
        fun i : Fin (TauCeti.inertiaDegree ℚ_[p] K) =>
          (IsLocalRing.residue 𝒪[K] θKO) ^ (i : ℕ) := by
      ext i
      exact map_pow _ _ _
    rw [heq_fn]
    exact (linearIndependent_powers_iff_le_minpoly_natDegree hint_bar _).mpr (by omega)
  have hs_res_span :
      Submodule.span (ZMod p) (Set.range fun i => IsLocalRing.residue 𝒪[K] (s i)) = ⊤ := by
    have _ : FiniteDimensional (ZMod p) 𝓀[K] := Module.Finite.of_finite
    exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hs_res_li).trans
        (by rw [Fintype.card_fin, finrank_zmod_residueField (p := p) (K := K)]))
  -- Step 3: apply Theorem 4.7 and transport along `hf_eq` and `he_eq`.
  have horth47 := theorem_4_7 p hπK_unif s ⟨hs_res_li, hs_res_span⟩
  let eqv_idx : (Fin (Module.finrank ℚ_[p] K₁) × Fin (Module.finrank ℚ_[p] K₂)) ≃
      (Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.ramificationIndex ℚ_[p] K)) :=
    (finCongr hf_eq.symm).prodCongr (finCongr he_eq.symm)
  exact IsOrthogonalBasis.comp_equiv p horth47 eqv_idx

/-- Polynomial-generator specialization of Lemma 4.9 and Theorem 4.10 (`\label{th-2.11}`): when
`K = ℚ_[p](θ, π)` is generated by `θ` with `‖θ‖ = 1` and `minpolyModP θ` irreducible over `𝔽_p`,
together with a root `π` of a monic Eisenstein polynomial `G : 𝒪[ℚ_[p]][X]`, the extension `K/ℚ_[p]`
has degree `deg(minpoly ℚ_[p] θ) * deg G`, residue degree `deg(minpoly ℚ_[p] θ)`, ramification index
`deg G`, `π` is a uniformizer of `K`, and `(θ ^ i * π ^ j)` is an orthogonal basis of `K/ℚ_[p]`. -/
theorem theorem_4_10_of_eisenstein (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K]
    {θ π : K} {G : 𝒪[ℚ_[p]][X]}
    (hK : ℚ_[p]⟮θ, π⟯ = ⊤) (hθ_norm : ‖θ‖ = 1)
    (hirr : Irreducible (minpolyModP (p := p) θ))
    (hG_monic : G.Monic) (hG_eis : G.IsEisensteinAt 𝓂[ℚ_[p]])
    (hπ_root : aeval π G = 0) :
    Module.finrank ℚ_[p] K = (minpoly ℚ_[p] θ).natDegree * G.natDegree ∧
      TauCeti.inertiaDegree ℚ_[p] K = (minpoly ℚ_[p] θ).natDegree ∧
      TauCeti.ramificationIndex ℚ_[p] K = G.natDegree ∧
      (∃ hπ_ne : π ≠ 0, TauCeti.IsUniformizer (K := K) (Units.mk0 π hπ_ne)) ∧
      IsOrthogonalBasis p
        (fun ij : Fin (minpoly ℚ_[p] θ).natDegree × Fin G.natDegree =>
          θ ^ (ij.1 : ℕ) * π ^ (ij.2 : ℕ)) := by
  set f₀ := (minpoly ℚ_[p] θ).natDegree
  set e₀ := G.natDegree
  -- Step 1: bound `[K : ℚ_[p]] ≤ f₀ * e₀` via the tower `ℚ_[p] ≤ ℚ_[p]⟮θ⟯ ≤ K`.
  have hθ_int : IsIntegral ℚ_[p] θ := IsIntegral.of_finite ℚ_[p] θ
  have _ : FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯ := IntermediateField.adjoin.finiteDimensional hθ_int
  have hfin₁ : Module.finrank ℚ_[p] ℚ_[p]⟮θ⟯ = f₀ := IntermediateField.adjoin.finrank hθ_int
  have hK₁_top : (ℚ_[p]⟮θ⟯)⟮π⟯ = (⊤ : IntermediateField ℚ_[p]⟮θ⟯ K) := by
    apply IntermediateField.restrictScalars_injective ℚ_[p]
    rw [IntermediateField.restrictScalars_top, eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxeq | hxeq
    · rw [hxeq]
      exact IntermediateField.algebraMap_mem (ℚ_[p]⟮θ⟯)⟮π⟯
        (IntermediateField.AdjoinSimple.gen ℚ_[p] θ)
    · rw [hxeq]
      exact IntermediateField.mem_adjoin_simple_self _ π
  let GK₁ : (ℚ_[p]⟮θ⟯)[X] := (G.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])).map (algebraMap ℚ_[p] ℚ_[p]⟮θ⟯)
  have hGK₁_monic : GK₁.Monic := (hG_monic.map _).map _
  have hGK₁_deg : GK₁.natDegree = e₀ := by
    dsimp only [GK₁]
    rw [(hG_monic.map _).natDegree_map, hG_monic.natDegree_map]
  have hGK₁_root : aeval π GK₁ = 0 := by
    dsimp only [GK₁]
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact hπ_root
  have hfin_top_le : Module.finrank ℚ_[p]⟮θ⟯ K ≤ e₀ := by
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ_[p]⟮θ⟯ π).mp hK₁_top, ← hGK₁_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[p]⟮θ⟯ π hGK₁_root) hGK₁_monic.ne_zero
  have hfin_le : Module.finrank ℚ_[p] K ≤ f₀ * e₀ := by
    rw [← Module.finrank_mul_finrank ℚ_[p] ℚ_[p]⟮θ⟯ K, hfin₁]
    exact Nat.mul_le_mul_left f₀ hfin_top_le
  -- Step 2: bound `f₀ ≤ inertiaDegree ℚ_[p] K` from irreducibility of `minpolyModP θ`.
  let _ := residueFieldAlgebraZMod p K
  have _ : FiniteDimensional (ZMod p) 𝓀[K] := Module.Finite.of_finite
  obtain ⟨hint_bar, hdvd_mod⟩ := residue_isIntegral_and_minpoly_dvd p hθ_norm.le
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ_norm.le⟩
  have hdvd_rev : minpolyModP (p := p) θ ∣ minpoly (ZMod p) (IsLocalRing.residue 𝒪[K] θO) :=
    (minpoly.irreducible hint_bar).dvd_symm hirr hdvd_mod
  have hf₀_le_bar : f₀ ≤ (minpoly (ZMod p) (IsLocalRing.residue 𝒪[K] θO)).natDegree := by
    have hdeg_mod : (minpolyModP (p := p) θ).natDegree = f₀ :=
      minpolyModP_natDegree (p := p) hθ_norm.le
    rw [← hdeg_mod]
    exact Polynomial.natDegree_le_of_dvd hdvd_rev (minpoly.ne_zero hint_bar)
  have hf₀_le : f₀ ≤ TauCeti.inertiaDegree ℚ_[p] K := by
    rw [← finrank_zmod_residueField (p := p) (K := K)]
    have hli_bar : LinearIndependent (ZMod p)
        (fun i : Fin f₀ => (IsLocalRing.residue 𝒪[K] θO) ^ (i : ℕ)) :=
      (linearIndependent_powers_iff_le_minpoly_natDegree hint_bar f₀).mpr hf₀_le_bar
    simpa [Fintype.card_fin] using hli_bar.fintype_card_le_finrank
  -- Step 3: compute `e₀ * v_K(π) = ramificationIndex ℚ_[p] K` from the Eisenstein equation.
  have he₀_pos : 0 < e₀ := hG_monic.natDegree_pos.mpr (by
    rintro rfl
    simp at hπ_root)
  have hπ_ne : π ≠ 0 := hG_eis.ne_zero_of_aeval_eq_zero hG_monic hπ_root
  let π_u : Kˣ := Units.mk0 π hπ_ne
  have hc0_irr : Irreducible (G.coeff 0) := hG_eis.irreducible_coeff_zero he₀_pos
  have hc0_ne : (G.coeff 0 : ℚ_[p]) ≠ 0 := fun h => hc0_irr.ne_zero (Subtype.ext h)
  let c0_u : ℚ_[p]ˣ := Units.mk0 (G.coeff 0 : ℚ_[p]) hc0_ne
  have hc0_val : (TauCeti.normalizedValuation ℚ_[p] c0_u).toAdd = 1 := by
    rw [TauCeti.normalizedValuation_irreducible hc0_irr, toAdd_ofAdd]
  have hπ_mem : π ∈ 𝒪[K] := by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[p] K]
    exact ⟨G, hG_monic, hπ_root⟩
  set πO : 𝒪[K] := ⟨π, hπ_mem⟩
  have hπO_root : aeval πO G = 0 :=
    Subtype.ext ((aeval_algebraMap_apply K πO G).symm.trans hπ_root)
  obtain ⟨g, hg0, hpow_eq⟩ := hG_eis.exists_pow_natDegree_eq hG_monic hπO_root
  let c0_K : Kˣ := Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) c0_u
  have hc0_K_val : (TauCeti.normalizedValuation K c0_K).toAdd =
      TauCeti.ramificationIndex ℚ_[p] K := by
    rw [TauCeti.toAdd_normalizedValuation_algebraMap, hc0_val, mul_one]
  have hc0_O_max : algebraMap 𝒪[ℚ_[p]] 𝒪[K] (G.coeff 0) ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hval1 : ValuativeRel.valuation K (c0_K : K) = 1 := by
      have hcoe : (c0_K : K) = ((hu.unit : 𝒪[K]) : K) := rfl
      rw [hcoe]
      exact (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation K))).mp hu.unit.isUnit
    have hnv1 : TauCeti.normalizedValuation K c0_K = 1 :=
      (TauCeti.normalizedValuation_eq_one_iff c0_K).mpr hval1
    have h0 : (TauCeti.normalizedValuation K c0_K).toAdd = 0 := by rw [hnv1, toAdd_one]
    have he_pos : (0 : ℤ) < TauCeti.ramificationIndex ℚ_[p] K :=
      Nat.cast_pos.mpr TauCeti.ramificationIndex_pos
    linarith
  have hπO_max : πO ∈ 𝓂[K] := by
    have hpow_max : πO ^ e₀ ∈ 𝓂[K] := by
      rw [hpow_eq]
      exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hc0_O_max)
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance e₀ hpow_max
  have hg_unit : IsUnit (aeval πO g) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem_g
    obtain ⟨q, hq⟩ : X ∣ g - 1 := by
      rw [Polynomial.X_dvd_iff]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, ↓reduceIte, hg0, sub_self]
    have haev_g : aeval πO g - 1 = πO * aeval πO q := by
      have := congrArg (aeval πO) hq
      simpa [map_sub, map_one, map_mul, aeval_X] using this
    have h1_mem : (1 : 𝒪[K]) ∈ 𝓂[K] := by
      have hdiff : (1 : 𝒪[K]) = aeval πO g - πO * aeval πO q := by linear_combination -haev_g
      rw [hdiff]
      exact Ideal.sub_mem _ hmem_g (Ideal.mul_mem_right _ _ hπO_max)
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1_mem
  let uO : 𝒪[K]ˣ := (hg_unit.neg).unit
  let uK : Kˣ := Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) uO
  have huK_val : (TauCeti.normalizedValuation K uK).toAdd = 0 := by
    have hval1 : ValuativeRel.valuation K (uK : K) = 1 :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation K))).mp uO.isUnit
    rw [(TauCeti.normalizedValuation_eq_one_iff uK).mpr hval1, toAdd_one]
  have hπ_pow_u : π_u ^ e₀ = c0_K * uK := by
    apply Units.ext
    have hcoe := congrArg (algebraMap 𝒪[K] K) hpow_eq
    rw [map_pow, map_neg, map_mul, ← IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] 𝒪[K] K,
      IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] K] at hcoe
    have huO_coe : (uK : K) = -(algebraMap 𝒪[K] K (aeval πO g)) := by
      change ((((hg_unit.neg).unit : 𝒪[K]ˣ) : 𝒪[K]) : K) = _
      rw [IsUnit.unit_spec]
      rfl
    change π ^ e₀ = algebraMap ℚ_[p] K (G.coeff 0 : ℚ_[p]) * (uK : K)
    rw [huO_coe, mul_neg]
    exact hcoe
  have hπ_val_mul : (e₀ : ℤ) * (TauCeti.normalizedValuation K π_u).toAdd =
      TauCeti.ramificationIndex ℚ_[p] K := by
    have h := congrArg (fun z : Kˣ => (TauCeti.normalizedValuation K z).toAdd) hπ_pow_u
    simpa [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, toAdd_mul, hc0_K_val, huK_val] using h
  have hπ_val_pos : 1 ≤ (TauCeti.normalizedValuation K π_u).toAdd := by
    have hlt1 : ‖π‖ < 1 := (mem_maximalIdeal_iff_norm_lt_one (p := p) πO).mp hπO_max
    have hnn : 0 ≤ (TauCeti.normalizedValuation K π_u).toAdd :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg π_u).mp hπ_mem
    have hne0 : (TauCeti.normalizedValuation K π_u).toAdd ≠ 0 := by
      intro h0
      have hnv1 : TauCeti.normalizedValuation K π_u = 1 :=
        Multiplicative.toAdd.injective (by rw [h0, toAdd_one])
      have hv1 : ValuativeRel.valuation K π = 1 :=
        (TauCeti.normalizedValuation_eq_one_iff π_u).mp hnv1
      have hunit : IsUnit πO := (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation K))).mpr hv1
      have hnorm1 : ‖π‖ = 1 := (isUnit_integerRing_iff_norm_eq_one (p := p) πO).mp hunit
      exact hlt1.ne hnorm1
    omega
  have he₀_le : e₀ ≤ TauCeti.ramificationIndex ℚ_[p] K := by
    have h1 : (e₀ : ℤ) * 1 ≤ (e₀ : ℤ) * (TauCeti.normalizedValuation K π_u).toAdd :=
      Int.mul_le_mul_of_nonneg_left hπ_val_pos (Nat.cast_nonneg e₀)
    rw [mul_one, hπ_val_mul] at h1
    exact_mod_cast h1
  -- Step 4: deduce equalities of degree, inertia degree, ramification index, and uniformizer.
  have hf₀_pos : 0 < f₀ := minpoly.natDegree_pos hθ_int
  have hef_K := ramificationIndex_mul_inertiaDegree_eq_finrank (p := p) (K := K)
  have hprod_le : e₀ * f₀ ≤ TauCeti.ramificationIndex ℚ_[p] K * TauCeti.inertiaDegree ℚ_[p] K :=
    Nat.mul_le_mul he₀_le hf₀_le
  have hprod_eq : TauCeti.ramificationIndex ℚ_[p] K * TauCeti.inertiaDegree ℚ_[p] K = e₀ * f₀ :=
    le_antisymm (by
      rw [hef_K, mul_comm]
      exact hfin_le) hprod_le
  have hfin_eq : Module.finrank ℚ_[p] K = f₀ * e₀ := by
    rw [← hef_K, hprod_eq, mul_comm]
  have he_eq : TauCeti.ramificationIndex ℚ_[p] K = e₀ := by
    by_contra hne
    have hlt : e₀ + 1 ≤ TauCeti.ramificationIndex ℚ_[p] K := by omega
    have hmul : (e₀ + 1) * f₀ ≤
        TauCeti.ramificationIndex ℚ_[p] K * TauCeti.inertiaDegree ℚ_[p] K :=
      Nat.mul_le_mul hlt hf₀_le
    rw [hprod_eq, add_mul, one_mul] at hmul
    omega
  have hf_eq : TauCeti.inertiaDegree ℚ_[p] K = f₀ := by
    rw [he_eq] at hprod_eq
    exact Nat.eq_of_mul_eq_mul_left he₀_pos hprod_eq
  have hπ_val_one : (TauCeti.normalizedValuation K π_u).toAdd = 1 := by
    rw [he_eq] at hπ_val_mul
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr he₀_pos.ne') (by rw [hπ_val_mul, mul_one])
  have hπ_unif : TauCeti.IsUniformizer (K := K) π_u :=
    (TauCeti.isUniformizer_def π_u).mpr
      (Multiplicative.toAdd.injective (by rw [hπ_val_one, toAdd_ofAdd]))
  -- Step 5: apply Theorem 4.7 to `(θ^i * π^j)`.
  let s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K] := fun i => θO ^ (i : ℕ)
  have hs_res_li : LinearIndependent (ZMod p) (fun i => IsLocalRing.residue 𝒪[K] (s i)) := by
    have heq_fn : (fun i : Fin (TauCeti.inertiaDegree ℚ_[p] K) => IsLocalRing.residue 𝒪[K] (s i)) =
        fun i : Fin (TauCeti.inertiaDegree ℚ_[p] K) =>
          (IsLocalRing.residue 𝒪[K] θO) ^ (i : ℕ) := by
      ext i
      exact map_pow _ _ _
    rw [heq_fn]
    exact (linearIndependent_powers_iff_le_minpoly_natDegree hint_bar _).mpr (by omega)
  have hs_res_span :
      Submodule.span (ZMod p) (Set.range fun i => IsLocalRing.residue 𝒪[K] (s i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hs_res_li).trans
        (by rw [Fintype.card_fin, finrank_zmod_residueField (p := p) (K := K)]))
  have horth47 := theorem_4_7 p hπ_unif s ⟨hs_res_li, hs_res_span⟩
  let eqv_idx : (Fin f₀ × Fin e₀) ≃
      (Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.ramificationIndex ℚ_[p] K)) :=
    (finCongr hf_eq.symm).prodCongr (finCongr he_eq.symm)
  exact ⟨hfin_eq, hf_eq, he_eq, ⟨hπ_ne, hπ_unif⟩, IsOrthogonalBasis.comp_equiv p horth47 eqv_idx⟩

end CompositumBasis

end Papers.arxiv_2410_17982
