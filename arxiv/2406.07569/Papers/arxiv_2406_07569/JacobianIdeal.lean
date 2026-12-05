module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.FittingIdeal.Projective
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2406_07569.IdealStructure
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Multivariate Hasse Derivatives, Jacobian Ideals, and Section 3 Presentations

This module formalizes the polynomial differential-operator simplicity and Jacobian presentation
machinery of V. V. Bavula, arXiv:2406.07569v1, in Lean under standard Lean axioms:

1. **Multivariate Hasse derivatives and simplicity of $\mathcal{D}(K[\sigma])$**: filtration order
   bounds for `MvPolynomial.hasseDeriv`, the multivariate Hasse Leibniz rule, and simplicity of
   `diffOpSubalgebra K (MvPolynomial σ K)` over an arbitrary field `K`.
2. **Intrinsic Jacobian ideal and Section 3 presentation minors**: `jacobianIdeal K A` via
   `TauCeti.fittingIdeal`, localization invariance, explicit affine-localization presentations
   `EssFinitePresentation K A`, maximal-rank minors $\Delta(\mathbf{i}, \mathbf{j})$, non-singular
   row and column index sets $\mathrm{II}_r$ and $\mathrm{JJ}_r$, the rank-minor equivalence, and
   the Fitting-ideal bridge.

## Main declarations

- `Papers.«arxiv-2406.07569».hasseDeriv_mem_diffOpFiltration`,
  `Papers.«arxiv-2406.07569».hasseDeriv_mul`,
  `Papers.«arxiv-2406.07569».isSimpleRing_diffOpSubalgebra_mvPolynomial`.
- `Papers.«arxiv-2406.07569».jacobianIdeal`,
  `Papers.«arxiv-2406.07569».jacobianIdeal_ne_bot`,
  `Papers.«arxiv-2406.07569».jacobianIdeal_eq_map_of_isLocalization`,
  `Papers.«arxiv-2406.07569».EssFinitePresentation`,
  `Papers.«arxiv-2406.07569».jacobiRank_add_finrank_kaehler_eq`,
  `Papers.«arxiv-2406.07569».span_jacobiMinor_eq_jacobianIdeal`,
  `Papers.«arxiv-2406.07569».jacobiMinor_ne_zero_iff`,
  `Papers.«arxiv-2406.07569».span_nonSingular_jacobiMinor_eq_jacobianIdeal`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1655–1709).
- Section `\label{SIMCRIT}` (`main.tex` lines 1655–1691): Jacobi matrix, maximal-rank minors
  $\Delta(\mathbf{i}, \mathbf{j})$, $\mathrm{II}_r$, $\mathrm{JJ}_r$, rank-minor equivalence
  `jacobiMinor_ne_zero_iff`, and Fitting-ideal bridge `span_jacobiMinor_eq_jacobianIdeal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 1. Multivariate Hasse derivatives and simplicity of $\mathcal{D}(K[\sigma])$ -/

section HasseDerivAndPolynomialSimplicity

private lemma smulCommutator_mul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a b : A) (D : Module.End K A) :
    TauCeti.smulCommutator K (a * b) D =
      TauCeti.smulCommutator K a D * Algebra.lmul K A b +
        Algebra.lmul K A a * TauCeti.smulCommutator K b D := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul, LinearMap.add_apply,
    mul_apply_eq_comp]
  change D (a * b * x) - a * b * D x =
    (D (a * (b * x)) - a * D (b * x)) + a * (D (b * x) - b * D x)
  rw [mul_assoc a b x, mul_sub, ← mul_assoc a b (D x)]
  abel

private lemma smulCommutator_X_hasseDeriv {K σ : Type*} [CommRing K] (d : σ →₀ ℕ) (i : σ) :
    TauCeti.smulCommutator K (MvPolynomial.X i : MvPolynomial σ K)
        (MvPolynomial.hasseDeriv (R := K) d) =
      if d i = 0 then 0 else MvPolynomial.hasseDeriv (R := K) (d - Finsupp.single i 1) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul]
  rw [mul_comm (MvPolynomial.X i) p, MvPolynomial.hasseDeriv_mul_X,
    mul_comm (MvPolynomial.X i) (MvPolynomial.hasseDeriv d p), add_sub_cancel_right]
  split_ifs with hdi
  · simp
  · rfl

private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  simp [Finsupp.degree_eq_weight_one]

/-- For any commutative ring $K$ and multi-index $d : \sigma \to_0 \mathbb{N}$, the $d$-th
multivariate Hasse derivative on `MvPolynomial σ K` has differential operator order at most
`d.degree`. -/
theorem hasseDeriv_mem_diffOpFiltration {K σ : Type*} [CommRing K] (d : σ →₀ ℕ) :
    MvPolynomial.hasseDeriv (R := K) d ∈ diffOpFiltration K (MvPolynomial σ K) d.degree := by
  generalize hn : d.degree = n
  induction n generalizing d with
  | zero =>
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hn
    rw [hd0, MvPolynomial.hasseDeriv_zero]
    exact SetLike.one_mem_graded _
  | succ n ih =>
    rw [TauCeti.mem_differentialOperators_succ_iff]
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h0 : TauCeti.smulCommutator K (MvPolynomial.C c : MvPolynomial σ K)
          (MvPolynomial.hasseDeriv (R := K) d) = 0 := by
        refine LinearMap.ext fun q ↦ ?_
        rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, smul_eq_mul,
          ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, sub_self,
          LinearMap.zero_apply]
      rw [h0]
      exact Submodule.zero_mem _
    | add p₁ p₂ hp₁ hp₂ =>
      have hadd : TauCeti.smulCommutator K (p₁ + p₂) (MvPolynomial.hasseDeriv (R := K) d) =
          TauCeti.smulCommutator K p₁ (MvPolynomial.hasseDeriv (R := K) d) +
            TauCeti.smulCommutator K p₂ (MvPolynomial.hasseDeriv (R := K) d) := by
        refine LinearMap.ext fun q ↦ ?_
        simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul, add_mul, map_add,
          LinearMap.add_apply]
        ring
      rw [hadd]
      exact add_mem hp₁ hp₂
    | mul_X p i hp =>
      rw [smulCommutator_mul, smulCommutator_X_hasseDeriv]
      have hlmul : ∀ g : MvPolynomial σ K,
          Algebra.lmul K (MvPolynomial σ K) g ∈
            diffOpFiltration K (MvPolynomial σ K) 0 := fun g ↦
        TauCeti.mem_differentialOperators_zero_iff.mpr fun a x ↦ by
          change g * (a * x) = a * (g * x)
          ring
      have h1 : TauCeti.smulCommutator K p (MvPolynomial.hasseDeriv (R := K) d) *
          Algebra.lmul K (MvPolynomial σ K) (MvPolynomial.X i) ∈
            diffOpFiltration K (MvPolynomial σ K) n := by
        simpa using SetLike.mul_mem_graded hp (hlmul (MvPolynomial.X i))
      refine add_mem h1 ?_
      split_ifs with hdi
      · rw [mul_zero]; exact Submodule.zero_mem _
      · have hle : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hdi)
        have hdeg : (d - Finsupp.single i 1).degree = n := by
          have hadd := finsupp_degree_add (d - Finsupp.single i 1) (Finsupp.single i 1)
          rw [tsub_add_cancel_of_le hle, hn, Finsupp.degree_single] at hadd
          omega
        have h2 := ih (d - Finsupp.single i 1) hdeg
        simpa using SetLike.mul_mem_graded (hlmul p) h2

/-- Product Leibniz formula for multivariate Hasse derivatives:
$\partial^d(f g) = \sum_{a + b = d} (\partial^a f)(\partial^b g)$. -/
theorem hasseDeriv_mul {K σ : Type*} [CommSemiring K] [DecidableEq σ] (d : σ →₀ ℕ)
    (f g : MvPolynomial σ K) :
    MvPolynomial.hasseDeriv d (f * g) =
      ∑ x ∈ Finset.antidiagonal d,
        MvPolynomial.hasseDeriv x.1 f * MvPolynomial.hasseDeriv x.2 g := by
  induction g using MvPolynomial.induction_on generalizing d with
  | C c =>
    have hsum : ∑ x ∈ Finset.antidiagonal d,
        MvPolynomial.hasseDeriv x.1 f * MvPolynomial.hasseDeriv x.2 (MvPolynomial.C c) =
          MvPolynomial.hasseDeriv d f * MvPolynomial.C c := by
      rw [Finset.sum_eq_single (d, (0 : σ →₀ ℕ))]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have hb0 : b ≠ 0 := by
          intro hb0; subst hb0
          have ha : a = d := by simpa using Finset.mem_antidiagonal.mp hab
          exact hne (Prod.ext ha rfl)
        simp [MvPolynomial.hasseDeriv_C hb0]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr (add_zero d))).elim
    rw [hsum, mul_comm f, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul,
      mul_comm]
  | add g₁ g₂ hg₁ hg₂ =>
    simp only [mul_add, map_add, hg₁, hg₂, ← Finset.sum_add_distrib]
  | mul_X g i hg =>
    rw [← mul_assoc, MvPolynomial.hasseDeriv_mul_X, hg d]
    simp_rw [MvPolynomial.hasseDeriv_mul_X, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul]
    congr 1
    split_ifs with hdi
    · symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx2 : x.2 i = 0 := by
        have h := congr_arg (fun m : σ →₀ ℕ ↦ m i) (Finset.mem_antidiagonal.mp hx)
        simp only [Finsupp.add_apply, hdi] at h
        omega
      simp [hx2]
    · rw [hg (d - Finsupp.single i 1)]
      have hle : Finsupp.single i 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hdi)
      have hfilt : (∑ x ∈ Finset.antidiagonal d,
          MvPolynomial.hasseDeriv x.1 f *
            (if x.2 i = 0 then 0 else MvPolynomial.hasseDeriv (x.2 - Finsupp.single i 1) g)) =
          ∑ x ∈ (Finset.antidiagonal d).filter (fun x ↦ x.2 i ≠ 0),
            MvPolynomial.hasseDeriv x.1 f *
              MvPolynomial.hasseDeriv (x.2 - Finsupp.single i 1) g := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx2 : x.2 i = 0
        · simp [hx2]
        · simp [hx2]
      rw [hfilt]
      refine Finset.sum_nbij' (fun y ↦ (y.1, y.2 + Finsupp.single i 1))
        (fun x ↦ (x.1, x.2 - Finsupp.single i 1)) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        rw [Finset.mem_antidiagonal] at hy
        refine ⟨?_, by simp⟩
        rw [← add_assoc, hy, tsub_add_cancel_of_le hle]
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rw [Finset.mem_antidiagonal]
        have hxle : Finsupp.single i 1 ≤ x.2 :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hx.2)
        ext j
        have hj := congr_arg (fun m : σ →₀ ℕ ↦ m j) hx.1
        have hle_j := hxle j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
        omega
      · intro y _
        ext j <;> simp
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxle : Finsupp.single i 1 ≤ x.2 :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hx.2)
        exact Prod.ext rfl (tsub_add_cancel_of_le hxle)
      · intro y _
        simp only [add_tsub_cancel_right]

private lemma totalDegree_hasseDeriv_lt {K σ : Type*} [CommSemiring K] {d : σ →₀ ℕ} (hd : d ≠ 0)
    {f : MvPolynomial σ K} (hf : f.totalDegree ≠ 0) :
    (MvPolynomial.hasseDeriv d f).totalDegree < f.totalDegree := by
  have hd_pos : 1 ≤ d.degree := by
    have hne : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp hd
    omega
  have hle : (MvPolynomial.hasseDeriv d f).totalDegree ≤ f.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun μ hμ ↦ ?_
    change μ.degree ≤ f.totalDegree - 1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at hμ
    have hcoeff : f.coeff (μ + d) ≠ 0 := right_ne_zero_of_mul hμ
    have hdeg_le : (μ + d).degree ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hdeg_add : (μ + d).degree = μ.degree + d.degree := finsupp_degree_add μ d
    omega
  omega

/-- Over any field $K$ and any variable set $\sigma$, the differential operator algebra
$\mathcal{D}(K[\sigma])$ is a simple ring. -/
theorem isSimpleRing_diffOpSubalgebra_mvPolynomial (K σ : Type*) [Field K] :
    IsSimpleRing (diffOpSubalgebra K (MvPolynomial σ K)) := by
  classical
  let P := MvPolynomial σ K
  let ι := diffOpSubalgebraMap (K := K) (A := P) range_lmul_le_diffOpSubalgebra
  have hnt : Nontrivial (diffOpSubalgebra K P) :=
    ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one
      (diffOpSubalgebraMap_injective range_lmul_le_diffOpSubalgebra h)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  let I₀ : Ideal P := (I.comap ι.toRingHom).asIdeal
  have hI₀_ne : I₀ ≠ ⊥ := (diffOp_ideal_zero_ne_bot hI).1
  obtain ⟨f₀, hf₀I, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_ne
  let S : Set ℕ := {n | ∃ f ∈ I₀, f ≠ 0 ∧ f.totalDegree = n}
  have hS_ne : S.Nonempty := ⟨f₀.totalDegree, f₀, hf₀I, hf₀0, rfl⟩
  obtain ⟨f, hfI, hf0, hf_deg⟩ := Nat.sInf_mem hS_ne
  rcases eq_or_ne (sInf S) 0 with hn0 | hn_pos
  · have htd0 : f.totalDegree = 0 := hf_deg.trans hn0
    have hfC : f = MvPolynomial.C (f.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf0 (by rw [hfC, hc, map_zero])
    have hunit : IsUnit f := hfC ▸ (IsUnit.mk0 (f.coeff 0) hc0).map MvPolynomial.C
    have h1_I₀ : (1 : P) ∈ I₀ := (I₀.eq_top_of_isUnit_mem hfI hunit) ▸ Submodule.mem_top
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h1_I₀
    exact (TwoSidedIdeal.one_mem_iff I).mp h1_I₀
  · have hf_not_C : f ≠ MvPolynomial.C (f.coeff 0) := fun h ↦
      hn_pos (hf_deg.symm.trans (h ▸ MvPolynomial.totalDegree_C (f.coeff 0)))
    have hex_m : ∃ m ∈ f.support, m ≠ 0 := by
      by_contra! hall
      apply hf_not_C
      ext μ
      rcases eq_or_ne μ 0 with rfl | hμ
      · simp
      · have hnot : μ ∉ f.support := fun hm ↦ hμ (hall μ hm)
        rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C,
          ite_eq_right (Ne.symm hμ)]
    obtain ⟨m, hm_supp, hm0⟩ := hex_m
    have hhm : MvPolynomial.hasseDeriv m f ≠ 0 := by
      intro h0
      have hc0 : (MvPolynomial.hasseDeriv m f).coeff 0 = 0 := by rw [h0]; simp
      rw [MvPolynomial.hasseDeriv_coeff, zero_add] at hc0
      have hprod : (m.prod fun j k ↦ ((0 : σ →₀ ℕ) j + k).choose k) = 1 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_one fun j _ ↦ by simp
      rw [hprod, Nat.cast_one, one_mul] at hc0
      exact (MvPolynomial.mem_support_iff.mp hm_supp) hc0
    let T : Set ℕ := {k | ∃ d : σ →₀ ℕ, d ≠ 0 ∧ MvPolynomial.hasseDeriv d f ≠ 0 ∧ d.degree = k}
    have hT_ne : T.Nonempty := ⟨m.degree, m, hm0, hhm, rfl⟩
    obtain ⟨d, hd0, hdf, hd_deg⟩ := Nat.sInf_mem hT_ne
    let D : diffOpSubalgebra K P :=
      ⟨MvPolynomial.hasseDeriv d,
        (mem_diffOpSubalgebra_iff K P).mpr ⟨d.degree, hasseDeriv_mem_diffOpFiltration d⟩⟩
    have hcomm_eq : D * ι f - ι f * D = ι (MvPolynomial.hasseDeriv d f) := by
      refine Subtype.ext (LinearMap.ext fun g ↦ ?_)
      change MvPolynomial.hasseDeriv d (f * g) - f * MvPolynomial.hasseDeriv d g =
        MvPolynomial.hasseDeriv d f * g
      rw [hasseDeriv_mul]
      have hpair_ne : ((0 : σ →₀ ℕ), d) ≠ (d, 0) := fun h ↦ hd0 (Prod.mk.inj h).1.symm
      have hsub : {((0 : σ →₀ ℕ), d), (d, 0)} ⊆ Finset.antidiagonal d := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_antidiagonal.mpr (zero_add d)
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_antidiagonal.mpr (add_zero d)
      have hsum_eq : (∑ x ∈ Finset.antidiagonal d,
          MvPolynomial.hasseDeriv x.1 f * MvPolynomial.hasseDeriv x.2 g) =
          f * MvPolynomial.hasseDeriv d g + MvPolynomial.hasseDeriv d f * g := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hpair_ne]
          simp
        · rintro ⟨a, b⟩ hab hnot
          have ha0 : a ≠ 0 := by
            intro ha; subst ha
            have hb : b = d := by simpa using Finset.mem_antidiagonal.mp hab
            exact hnot (by simp [hb])
          have had : a ≠ d := by
            intro ha; subst ha
            have hb : b = 0 := add_left_cancel
              ((Finset.mem_antidiagonal.mp hab).trans (add_zero a).symm)
            exact hnot (by simp [hb])
          have hb0 : b ≠ 0 := fun hb ↦ had (by simpa [hb] using Finset.mem_antidiagonal.mp hab)
          have hb_pos : 1 ≤ b.degree := by
            have := mt (Finsupp.degree_eq_zero_iff b).mp hb0; omega
          have hab_deg : a.degree + b.degree = d.degree := by
            rw [← finsupp_degree_add, Finset.mem_antidiagonal.mp hab]
          have ha_lt : a.degree < sInf T := by omega
          have haf0 : MvPolynomial.hasseDeriv a f = 0 := by
            by_contra hne
            exact (Nat.sInf_le (s := T) ⟨a, ha0, hne, rfl⟩).not_gt ha_lt
          simp [haf0]
      rw [hsum_eq, add_sub_cancel_left]
    have hf_mem_I : ι f ∈ I := by
      rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hfI
    have hdf_mem_I : ι (MvPolynomial.hasseDeriv d f) ∈ I := by
      rw [← hcomm_eq]
      exact I.sub_mem (I.mul_mem_left D (ι f) hf_mem_I) (I.mul_mem_right (ι f) D hf_mem_I)
    have hdf_I₀ : MvPolynomial.hasseDeriv d f ∈ I₀ := by
      rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    have hlt : (MvPolynomial.hasseDeriv d f).totalDegree < sInf S :=
      hf_deg ▸ totalDegree_hasseDeriv_lt hd0 (hf_deg.symm ▸ hn_pos)
    exact ((Nat.sInf_le (s := S) ⟨MvPolynomial.hasseDeriv d f, hdf_I₀, hdf, rfl⟩).not_gt hlt).elim

end HasseDerivAndPolynomialSimplicity

/-! ### 2. Intrinsic Jacobian ideal, Section 3 presentations, and Fitting ideal bridge -/

section JacobianIdealAndPresentation

open scoped TensorProduct

/-- The fraction field of any commutative ring essentially of finite type over a field $K$ is
itself essentially of finite type over $K$. -/
theorem essFiniteType_fractionRing (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] :
    Algebra.EssFiniteType K (FractionRing A) := by
  have : Algebra.EssFiniteType A (FractionRing A) :=
    .of_isLocalization (FractionRing A) (nonZeroDivisors A)
  exact .comp K A (FractionRing A)

/-- Intrinsic Jacobian ideal $\mathfrak{a}_r$ of a commutative ring $A$ essentially of finite
type over a field $K$, defined as the $d$-th Fitting ideal of $\Omega_{A/K}$ where
$d = \dim_{\mathrm{Frac}(A)} \Omega_{\mathrm{Frac}(A)/K}$. -/
noncomputable def jacobianIdeal (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.EssFiniteType K A] : Ideal A :=
  TauCeti.fittingIdeal A Ω[A⁄K] (Module.finrank (FractionRing A) Ω[FractionRing A⁄K])

/-- Definitional unfolding of `jacobianIdeal`. -/
theorem jacobianIdeal_def (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.EssFiniteType K A] :
    jacobianIdeal K A =
      TauCeti.fittingIdeal A Ω[A⁄K] (Module.finrank (FractionRing A) Ω[FractionRing A⁄K]) := by
  unfold jacobianIdeal; rfl

private lemma finrank_tensor_kaehler_fractionRing (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] :
    Module.finrank (FractionRing A) (FractionRing A ⊗[A] Ω[A⁄K]) =
      Module.finrank (FractionRing A) Ω[FractionRing A⁄K] := by
  have : Algebra.FormallyEtale A (FractionRing A) :=
    .of_isLocalization (M := nonZeroDivisors A) (Rₘ := FractionRing A)
  exact LinearEquiv.finrank_eq
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A (FractionRing A))

/-- Every Fitting ideal of $\Omega_{A/K}$ strictly below the generic Kähler rank
$\dim_{\mathrm{Frac}(A)} \Omega_{\mathrm{Frac}(A)/K}$ vanishes. -/
theorem fittingIdeal_kaehler_eq_bot_of_lt (K A : Type*) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.EssFiniteType K A] {k : ℕ}
    (hk : k < Module.finrank (FractionRing A) Ω[FractionRing A⁄K]) :
    TauCeti.fittingIdeal A Ω[A⁄K] k = ⊥ := by
  let Q := FractionRing A
  have hk' : k < Module.finrank Q (Q ⊗[A] Ω[A⁄K]) :=
    (finrank_tensor_kaehler_fractionRing K A).symm ▸ hk
  have hmap : (TauCeti.fittingIdeal A Ω[A⁄K] k).map (algebraMap A Q) = ⊥ :=
    (TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank Q k).mpr hk'
  rw [eq_bot_iff]
  intro x hx
  have hx0 : algebraMap A Q x = 0 :=
    Ideal.mem_bot.mp (hmap ▸ Ideal.mem_map_of_mem (algebraMap A Q) hx)
  exact Ideal.mem_bot.mpr (IsFractionRing.injective A Q (hx0.trans (map_zero _).symm))

/-- For any domain $A$ essentially of finite type over a field $K$, the Jacobian ideal
`jacobianIdeal K A` is nonzero. -/
theorem jacobianIdeal_ne_bot (K A : Type*) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.EssFiniteType K A] :
    jacobianIdeal K A ≠ ⊥ := by
  intro hbot
  let Q := FractionRing A
  have hmap : (jacobianIdeal K A).map (algebraMap A Q) = ⊥ := by rw [hbot, Ideal.map_bot]
  rw [jacobianIdeal_def, TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank,
    finrank_tensor_kaehler_fractionRing] at hmap
  exact lt_irrefl _ hmap

/-- Induced $K$-algebra isomorphism on fraction fields $\mathrm{Frac}(A) \simeq_K \mathrm{Frac}(B)$
for any localization $B = S^{-1} A$ of a domain $A$ at $S \subseteq A \setminus \{0\}$. -/
noncomputable def fractionRingAlgEquivOfIsLocalization (K A B : Type*) [CommRing K]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] (S : Submonoid A) (hS : S ≤ nonZeroDivisors A) [IsLocalization S B] :
    FractionRing A ≃ₐ[K] FractionRing B := by
  let QA := FractionRing A
  let QB := FractionRing B
  let φ : A →ₐ[K] QB := (IsScalarTower.toAlgHom K B QB).comp (IsScalarTower.toAlgHom K A B)
  have hinjAB : Function.Injective (algebraMap A B) := IsLocalization.injective B hS
  have hinjφ : Function.Injective φ := (IsFractionRing.injective B QB).comp hinjAB
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (φ y) := fun y ↦
    IsUnit.mk0 _ fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp y.2) (hinjφ (h.trans (map_zero φ).symm))
  let ψ : QA →ₐ[K] QB := IsLocalization.liftAlgHom (M := nonZeroDivisors A) (f := φ) hunit
  refine AlgEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, fun z ↦ ?_⟩
  obtain ⟨⟨b₁, b₂⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors B) z
  obtain ⟨⟨a₁, s₁⟩, hs₁⟩ := IsLocalization.surj S b₁
  obtain ⟨⟨a₂, s₂⟩, hs₂⟩ := IsLocalization.surj S b₂.1
  have hb₂0 : (b₂ : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
  have hs₂0 : algebraMap A B s₂ ≠ 0 := fun h ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp (hS s₂.2)) (hinjAB (h.trans (map_zero _).symm))
  have ha₂0 : a₂ ≠ 0 := fun ha ↦ mul_ne_zero hb₂0 hs₂0 (hs₂.trans (by simp [ha]))
  have hd_mem : a₂ * s₁ ∈ nonZeroDivisors A :=
    Submonoid.mul_mem _ (mem_nonZeroDivisors_iff_ne_zero.mpr ha₂0) (hS s₁.2)
  refine ⟨IsLocalization.mk' QA (a₁ * s₂) ⟨a₂ * s₁, hd_mem⟩, ?_⟩
  dsimp only at hb hs₁ hs₂
  have hφ_eq : φ (a₂ * s₁) = ψ (algebraMap A QA (a₂ * s₁)) :=
    ((IsLocalization.liftAlgHom_apply _ _).trans (IsLocalization.lift_eq _ _)).symm
  have hψ_mk : ψ (IsLocalization.mk' QA (a₁ * s₂) ⟨a₂ * s₁, hd_mem⟩) * φ (a₂ * s₁) =
      φ (a₁ * s₂) := by
    rw [hφ_eq, ← map_mul, IsLocalization.mk'_spec, IsLocalization.liftAlgHom_apply,
      IsLocalization.lift_eq]
    rfl
  have hd_ne : φ (a₂ * s₁) ≠ 0 := (hunit ⟨a₂ * s₁, hd_mem⟩).ne_zero
  apply mul_right_cancel₀ hd_ne
  rw [hψ_mk]
  change φ (a₁ * s₂) = z * φ (a₂ * s₁)
  simp only [φ, QB, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [map_mul (algebraMap A B) a₁, map_mul (algebraMap A B) a₂, ← hs₁, ← hs₂,
    map_mul (algebraMap B (FractionRing B)), map_mul (algebraMap B (FractionRing B)),
    map_mul (algebraMap B (FractionRing B)), map_mul (algebraMap B (FractionRing B)),
    ← mul_assoc z, ← mul_assoc z, hb]
  ring

private lemma finrank_kaehler_eq_of_algEquiv {K F₁ F₂ : Type*} [Field K] [Field F₁] [Field F₂]
    [Algebra K F₁] [Algebra K F₂] [Module.Finite F₁ Ω[F₁⁄K]] (e : F₁ ≃ₐ[K] F₂) :
    Module.finrank F₁ Ω[F₁⁄K] = Module.finrank F₂ Ω[F₂⁄K] := by
  let _ : Algebra F₁ F₂ := e.toRingHom.toAlgebra
  have : IsScalarTower K F₁ F₂ := .of_algebraMap_eq fun k ↦ (e.commutes k).symm
  have : Algebra.FormallyEtale F₁ F₂ :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl : F₁ ≃ₐ[F₁] F₂)
  let b₁ := Module.finBasis F₁ Ω[F₁⁄K]
  let b₂ : Module.Basis (Fin (Module.finrank F₁ Ω[F₁⁄K])) F₂ Ω[F₂⁄K] :=
    (b₁.baseChange F₂).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F₁ F₂)
  exact ((Module.finrank_eq_card_basis b₂).trans (Fintype.card_fin _)).symm

/-- Localization invariance of the intrinsic Jacobian ideal: for any localization $B = S^{-1} A$
of a domain $A$ at $S \subseteq A \setminus \{0\}$, `jacobianIdeal K B` is the extension of
`jacobianIdeal K A`. -/
theorem jacobianIdeal_eq_map_of_isLocalization (K A B : Type*) [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.EssFiniteType K A] [Algebra.EssFiniteType K B] (S : Submonoid A)
    (hS : S ≤ nonZeroDivisors A) [IsLocalization S B] :
    jacobianIdeal K B = (jacobianIdeal K A).map (algebraMap A B) := by
  have : Module.Finite (FractionRing A) Ω[FractionRing A⁄K] := by
    have := essFiniteType_fractionRing K A
    infer_instance
  have : Algebra.FormallyEtale A B := .of_isLocalization (M := S) (Rₘ := B)
  have hrank : Module.finrank (FractionRing B) Ω[FractionRing B⁄K] =
      Module.finrank (FractionRing A) Ω[FractionRing A⁄K] :=
    (finrank_kaehler_eq_of_algEquiv (fractionRingAlgEquivOfIsLocalization K A B S hS)).symm
  rw [jacobianIdeal_def, jacobianIdeal_def, hrank]
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale K A B).fittingIdeal_eq_map _

/-- Explicit affine-localization presentation of a commutative domain $A$ over a field $K$ as a
localization $S^{-1}(K[x_1, \dots, x_n] / (f_1, \dots, f_m))$. -/
structure EssFinitePresentation (K A : Type*) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] where
  /-- Number of polynomial variables $x_1, \dots, x_n$. -/
  n : ℕ
  /-- Number of defining polynomial generators $f_1, \dots, f_m$. -/
  m : ℕ
  /-- Images $\bar{x}_1, \dots, \bar{x}_n \in A$ of the polynomial variables. -/
  val : Fin n → A
  /-- Defining polynomial generators $f_1, \dots, f_m \in K[x_1, \dots, x_n]$. -/
  f : Fin m → MvPolynomial (Fin n) K
  /-- The polynomials $f_1, \dots, f_m$ generate the kernel of evaluation at `val`. -/
  span_range_f_eq_ker :
    Ideal.span (Set.range f) = RingHom.ker (MvPolynomial.aeval (R := K) val).toRingHom
  /-- Multiplicatively closed subset of the affine subalgebra $K[\bar{x}_1, \dots, \bar{x}_n]$. -/
  submonoid : Submonoid ↥(MvPolynomial.aeval (R := K) val).range
  /-- $A$ is the localization of $K[\bar{x}_1, \dots, \bar{x}_n]$ at `submonoid`. -/
  isLocalization : IsLocalization submonoid A

namespace EssFinitePresentation

section Definitions

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  (P : EssFinitePresentation K A)

/-- Every domain admitting an `EssFinitePresentation` is essentially of finite type over $K$. -/
theorem essFiniteType (P : EssFinitePresentation K A) : Algebra.EssFiniteType K A := by
  rw [Algebra.essFiniteType_iff_exists_subalgebra]
  refine ⟨(MvPolynomial.aeval (R := K) P.val).range, P.submonoid, ?_, P.isLocalization⟩
  exact Algebra.FiniteType.of_surjective (MvPolynomial.aeval (R := K) P.val).rangeRestrict
    (MvPolynomial.aeval (R := K) P.val).rangeRestrict_surjective

/-- Every element of `P.submonoid` is a non-zero-divisor in the affine subalgebra. -/
theorem submonoid_le_nonZeroDivisors :
    P.submonoid ≤ nonZeroDivisors ↥(MvPolynomial.aeval (R := K) P.val).range := by
  have := P.isLocalization
  intro s hs
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro hs0
  have hu : IsUnit (algebraMap ↥(MvPolynomial.aeval (R := K) P.val).range A s) :=
    IsLocalization.map_units A ⟨s, hs⟩
  rw [hs0, map_zero] at hu
  exact not_isUnit_zero hu

/-- The $m \times n$ polynomial Jacobi matrix $J = (\partial f_a / \partial x_b)$. -/
noncomputable def jacobiMatrix : Matrix (Fin P.m) (Fin P.n) (MvPolynomial (Fin P.n) K) :=
  Matrix.of fun a b ↦ MvPolynomial.pderiv b (P.f a)

/-- The $m \times n$ evaluated Jacobi matrix $\bar{J} = (\overline{\partial f_a / \partial x_b})$
with entries in $A$. -/
noncomputable def barJacobiMatrix : Matrix (Fin P.m) (Fin P.n) A :=
  P.jacobiMatrix.map (MvPolynomial.aeval (R := K) P.val)

@[simp]
theorem barJacobiMatrix_apply (a : Fin P.m) (b : Fin P.n) :
    P.barJacobiMatrix a b = MvPolynomial.aeval (R := K) P.val (MvPolynomial.pderiv b (P.f a)) := by
  unfold barJacobiMatrix jacobiMatrix; rfl

/-- The Jacobi matrix viewed over $\mathrm{Frac}(A)$. -/
noncomputable def fracJacobiMatrix : Matrix (Fin P.m) (Fin P.n) (FractionRing A) :=
  P.barJacobiMatrix.map (algebraMap A (FractionRing A))

/-- The rank $r = \mathrm{rk}_{\mathrm{Frac}(A)}(\bar{J})$ of the Jacobi matrix over
$\mathrm{Frac}(A)$. -/
noncomputable def jacobiRank : ℕ :=
  Module.finrank (FractionRing A) (Submodule.span (FractionRing A) (Set.range P.fracJacobiMatrix))

/-- The $r \times r$ minor $\Delta(\mathbf{i}, \mathbf{j}) = \det(\bar{J}_{i_\nu, j_\mu})$
associated to strictly increasing $r$-tuples $\mathbf{i}$ and $\mathbf{j}$. -/
noncomputable def jacobiMinor (i : Fin P.jacobiRank ↪o Fin P.m)
    (j : Fin P.jacobiRank ↪o Fin P.n) : A :=
  (P.barJacobiMatrix.submatrix i j).det

/-- Definitional unfolding of `jacobiMinor`. -/
theorem jacobiMinor_def (i : Fin P.jacobiRank ↪o Fin P.m) (j : Fin P.jacobiRank ↪o Fin P.n) :
    P.jacobiMinor i j = (P.barJacobiMatrix.submatrix i j).det := by
  unfold jacobiMinor; rfl

/-- Set $\mathrm{II}_r$ of non-singular row index $r$-tuples $\mathbf{i}$. -/
def nonSingularRows : Set (Fin P.jacobiRank ↪o Fin P.m) :=
  {i | ∃ j : Fin P.jacobiRank ↪o Fin P.n, P.jacobiMinor i j ≠ 0}

/-- Set $\mathrm{JJ}_r$ of non-singular column index $r$-tuples $\mathbf{j}$. -/
def nonSingularCols : Set (Fin P.jacobiRank ↪o Fin P.n) :=
  {j | ∃ i : Fin P.jacobiRank ↪o Fin P.m, P.jacobiMinor i j ≠ 0}

end Definitions

/-- Canonical construction of an `EssFinitePresentation K A` for any domain $A$ essentially of
finite type over a field $K$. -/
noncomputable def ofEssFiniteType (K A : Type*) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.EssFiniteType K A] : EssFinitePresentation K A := by
  classical
  let s := Algebra.EssFiniteType.finset K A
  let e : Fin s.card ≃ s := s.equivFin.symm
  let val : Fin s.card → A := fun j ↦ (e j).1
  have hrange : (MvPolynomial.aeval (R := K) val).range =
      Algebra.EssFiniteType.subalgebra K A := by
    rw [MvPolynomial.aeval_range]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [val]⟩⟩
  have hfg : (RingHom.ker (MvPolynomial.aeval (R := K) val).toRingHom).FG :=
    IsNoetherian.noetherian _
  have hex := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let m := hex.choose
  let f := hex.choose_spec.choose
  have hf := hex.choose_spec.choose_spec
  let S₀ : Submonoid ↥(MvPolynomial.aeval (R := K) val).range :=
    (IsUnit.submonoid A).comap (algebraMap ↥(MvPolynomial.aeval (R := K) val).range A)
  have hloc : IsLocalization S₀ A := by
    have hcond := (Algebra.essFiniteType_cond_iff K A s).mp
      (Algebra.EssFiniteType.isLocalization K A)
    refine ⟨fun y ↦ y.2, fun a ↦ ?_, fun {x y} hxy ↦ ⟨1, by simpa using Subtype.ext hxy⟩⟩
    obtain ⟨t, ht, htu, hat⟩ := hcond a
    have ht' : t ∈ (MvPolynomial.aeval (R := K) val).range := hrange.symm ▸ ht
    have hat' : a * t ∈ (MvPolynomial.aeval (R := K) val).range := hrange.symm ▸ hat
    exact ⟨⟨⟨a * t, hat'⟩, ⟨⟨t, ht'⟩, htu⟩⟩, rfl⟩
  exact
    { n := s.card
      m := m
      val := val
      f := f
      span_range_f_eq_ker := hf
      submonoid := S₀
      isLocalization := hloc }

end EssFinitePresentation

section KaehlerPresentation

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

/-- Chain-rule expansion of Kähler differentials on an evaluated multivariate polynomial. -/
theorem kaehler_D_aeval_eq_sum {B : Type*} [CommRing B] [Algebra K B] {n : ℕ}
    (val : Fin n → B) (g : MvPolynomial (Fin n) K) :
    KaehlerDifferential.D K B (MvPolynomial.aeval val g) =
      ∑ b : Fin n, MvPolynomial.aeval val (MvPolynomial.pderiv b g) •
        KaehlerDifferential.D K B (val b) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, (KaehlerDifferential.D K B).map_algebraMap]
    symm
    exact Finset.sum_eq_zero fun b _ ↦ by simp
  | add g₁ g₂ hg₁ hg₂ =>
    simp only [map_add, hg₁, hg₂, add_smul, Finset.sum_add_distrib]
  | mul_X g j hg =>
    rw [map_mul, MvPolynomial.aeval_X, (KaehlerDifferential.D K B).leibniz, hg, Finset.smul_sum]
    simp_rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [MvPolynomial.aeval_X, smul_smul, mul_comm]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        have h0 : (Pi.single b (1 : MvPolynomial (Fin n) K) : Fin n → _) j = 0 :=
          Pi.single_eq_of_ne (Ne.symm hbj) 1
        simp [h0]
      · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Surjective $A$-linear presentation `(Fin P.n → A) →ₗ[A] Ω[A⁄K]` sending standard basis vectors
to $d(\bar{x}_b)$. -/
noncomputable def kaehlerPresentationMap (P : EssFinitePresentation K A) :
    (Fin P.n → A) →ₗ[A] Ω[A⁄K] :=
  Fintype.linearCombination A (fun b : Fin P.n ↦ KaehlerDifferential.D K A (P.val b))

/-- `kaehlerPresentationMap P` is surjective onto $\Omega_{A/K}$. -/
theorem kaehlerPresentationMap_surjective (P : EssFinitePresentation K A) :
    Function.Surjective (kaehlerPresentationMap P) := by
  let A₀ := (MvPolynomial.aeval (R := K) P.val).range
  have := P.isLocalization
  rw [← LinearMap.range_eq_top, eq_top_iff, ← KaehlerDifferential.span_range_derivation K A,
    Submodule.span_le]
  have hA₀ : ∀ z : A₀, KaehlerDifferential.D K A (algebraMap A₀ A z) ∈
      LinearMap.range (kaehlerPresentationMap P) := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    refine ⟨fun b ↦ MvPolynomial.aeval (R := K) P.val (MvPolynomial.pderiv b g), ?_⟩
    simpa [kaehlerPresentationMap, Fintype.linearCombination_apply] using
      (kaehler_D_aeval_eq_sum P.val g).symm
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.submonoid x
  have hu : IsUnit (algebraMap A₀ A s) := IsLocalization.map_units A s
  have hleib := (KaehlerDifferential.D K A).leibniz x (algebraMap A₀ A s)
  rw [hs] at hleib
  have hsolve : KaehlerDifferential.D K A x =
      hu.unit⁻¹ • (KaehlerDifferential.D K A (algebraMap A₀ A a) -
        x • KaehlerDifferential.D K A (algebraMap A₀ A s)) := by
    have hmul : hu.unit • KaehlerDifferential.D K A x =
        KaehlerDifferential.D K A (algebraMap A₀ A a) -
          x • KaehlerDifferential.D K A (algebraMap A₀ A s) := by
      rw [Units.smul_def]
      change algebraMap A₀ A s • KaehlerDifferential.D K A x = _
      rw [hleib]; abel
    rw [← hmul, inv_smul_smul]
  rw [hsolve]
  exact Submodule.smul_mem _ _ (sub_mem (hA₀ a) (Submodule.smul_mem _ _ (hA₀ s)))

/-- The kernel of `kaehlerPresentationMap P` is spanned over $A$ by the rows of
`P.barJacobiMatrix`. -/
theorem ker_kaehlerPresentationMap_eq_span (P : EssFinitePresentation K A) :
    LinearMap.ker (kaehlerPresentationMap P) =
      Submodule.span A (Set.range P.barJacobiMatrix) := by
  refine le_antisymm ?_ ?_
  · let Rn := MvPolynomial (Fin P.n) K
    let A₀ := (MvPolynomial.aeval (R := K) P.val).range
    let π₀ : Rn →ₐ[K] A₀ := (MvPolynomial.aeval (R := K) P.val).rangeRestrict
    have hπ₀ : Function.Surjective π₀ :=
      (MvPolynomial.aeval (R := K) P.val).rangeRestrict_surjective
    let _ : Algebra Rn A₀ := π₀.toRingHom.toAlgebra
    have : IsScalarTower K Rn A₀ := .of_algebraMap_eq fun k ↦ (π₀.commutes k).symm
    have := P.isLocalization
    have : Algebra.FormallyEtale A₀ A := .of_isLocalization (M := P.submonoid) (Rₘ := A)
    let ψ₀ : (Fin P.n → A₀) →ₗ[A₀] Ω[A₀⁄K] :=
      Fintype.linearCombination A₀ (fun b : Fin P.n ↦ KaehlerDifferential.D K A₀ (π₀ (.X b)))
    have hπ₀_aeval : π₀ = MvPolynomial.aeval (fun b : Fin P.n ↦ π₀ (.X b)) := by
      ext b; simp
    have hker₀ : LinearMap.ker ψ₀ ≤
        Submodule.span A₀ (Set.range fun a b ↦ π₀ (MvPolynomial.pderiv b (P.f a))) := by
      intro v hv
      let bR := KaehlerDifferential.mvPolynomialBasis K (Fin P.n)
      let w : A₀ ⊗[Rn] Ω[Rn⁄K] := ∑ b : Fin P.n, v b ⊗ₜ[Rn] bR b
      have hw_ker : KaehlerDifferential.mapBaseChange K Rn A₀ w = 0 := by
        have hmap : KaehlerDifferential.mapBaseChange K Rn A₀ w = ψ₀ v := by
          simp only [w, bR, ψ₀, Fintype.linearCombination_apply, map_sum,
            KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.mvPolynomialBasis_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [KaehlerDifferential.map_D K K Rn A₀]
          rfl
        rw [hmap, LinearMap.mem_ker.mp hv]
      obtain ⟨c, hc⟩ :=
        (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange K Rn A₀ hπ₀ w).mp hw_ker
      obtain ⟨⟨g, hg⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
      have hker_eq : RingHom.ker (algebraMap Rn A₀) = Ideal.span (Set.range P.f) := by
        rw [P.span_range_f_eq_ker]
        ext h
        simp [RingHom.algebraMap_toAlgebra, π₀, Subtype.ext_iff]
      have hg_span : g ∈ Ideal.span (Set.range P.f) := hker_eq ▸ hg
      let e₀ : A₀ ⊗[Rn] Ω[Rn⁄K] ≃ₗ[A₀] (Fin P.n → A₀) := (bR.baseChange A₀).equivFun
      have he₀_w : e₀ w = v := by
        funext b
        rw [show w = ∑ i : Fin P.n, v i ⊗ₜ[Rn] bR i from rfl, map_sum, Finset.sum_apply]
        have hterm : ∀ i : Fin P.n, e₀ (v i ⊗ₜ[Rn] bR i) b =
            if i = b then v i else 0 := fun i ↦ by
          change ((bR.baseChange A₀).repr (v i ⊗ₜ[Rn] bR i)) b = _
          rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self, Finsupp.single_apply]
          split_ifs <;> simp
        simp [hterm]
      have he₀_Dg : e₀ (1 ⊗ₜ[Rn] KaehlerDifferential.D K Rn g) =
          fun b ↦ π₀ (MvPolynomial.pderiv b g) := by
        funext b
        have hr : e₀ (1 ⊗ₜ[Rn] KaehlerDifferential.D K Rn g) b =
            ((bR.baseChange A₀).repr (1 ⊗ₜ[Rn] KaehlerDifferential.D K Rn g)) b := rfl
        rw [hr, Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
          Algebra.smul_def, mul_one]
        rfl
      have hv_eq : v = fun b ↦ π₀ (MvPolynomial.pderiv b g) := by
        rw [← he₀_w, ← hc, KaehlerDifferential.kerCotangentToTensor_toCotangent, he₀_Dg]
      rw [hv_eq]
      refine Submodule.span_induction (p := fun h _ ↦
          (fun b ↦ π₀ (MvPolynomial.pderiv b h)) ∈
            Submodule.span A₀ (Set.range fun a b ↦ π₀ (MvPolynomial.pderiv b (P.f a))))
        (fun h hh ↦ ?_) (show (fun _ : Fin P.n ↦ (0 : A₀)) ∈ _ from Submodule.zero_mem _)
        (fun h₁ h₂ _ _ ih₁ ih₂ ↦ by
          simpa [Pi.add_def] using add_mem ih₁ ih₂)
        (fun r h hh ih ↦ ?_) hg_span
      · obtain ⟨a, rfl⟩ := hh
        exact Submodule.subset_span ⟨a, rfl⟩
      · have hh0 : π₀ h = 0 := RingHom.mem_ker.mp (hker_eq.symm ▸ hh)
        have hmul : (fun b ↦ π₀ (MvPolynomial.pderiv b (r • h))) =
            π₀ r • (fun b ↦ π₀ (MvPolynomial.pderiv b h)) := by
          ext b
          rw [smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hh0, mul_zero,
            zero_add, Pi.smul_apply, smul_eq_mul]
        rw [hmul]
        exact Submodule.smul_mem _ _ ih
    have hsurj₀ : Function.Surjective ψ₀ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← KaehlerDifferential.span_range_derivation K A₀,
        Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      obtain ⟨g, rfl⟩ := hπ₀ z
      refine ⟨fun b ↦ π₀ (MvPolynomial.pderiv b g), ?_⟩
      have hsum := kaehler_D_aeval_eq_sum (K := K) (fun b : Fin P.n ↦ π₀ (.X b)) g
      rw [← hπ₀_aeval] at hsum
      simpa [ψ₀, Fintype.linearCombination_apply] using hsum.symm
    let eF : A ⊗[A₀] (Fin P.n → A₀) ≃ₗ[A] (Fin P.n → A) :=
      TensorProduct.piScalarRight A₀ A A (Fin P.n)
    let eK : A ⊗[A₀] Ω[A₀⁄K] ≃ₗ[A] Ω[A⁄K] :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A₀ A
    have hcomp : eK.toLinearMap ∘ₗ (ψ₀.baseChange A) =
        kaehlerPresentationMap P ∘ₗ eF.toLinearMap := by
      refine LinearMap.restrictScalars_injective A₀ <| TensorProduct.ext' fun a v ↦ ?_
      have hv_eq : eF (a ⊗ₜ[A₀] v) = fun b ↦ a * algebraMap A₀ A (v b) := by
        ext b; simp [eF, Algebra.smul_def, mul_comm]
      change eK (a ⊗ₜ[A₀] ψ₀ v) = kaehlerPresentationMap P (eF (a ⊗ₜ[A₀] v))
      rw [hv_eq, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      simp only [ψ₀, kaehlerPresentationMap, Fintype.linearCombination_apply, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(KaehlerDifferential.map K K A₀ A).map_smulₛₗ, KaehlerDifferential.map_D K K A₀ A,
        show algebraMap A₀ A (π₀ (.X b)) = P.val b from MvPolynomial.aeval_X P.val b, mul_smul]
      rfl
    have hexact := LinearMap.exact_iff.mp (lTensor_exact A ψ₀.exact_subtype_ker_map hsurj₀)
    intro u hu
    have hu' : eF.symm u ∈ LinearMap.ker (LinearMap.lTensor A ψ₀) := by
      change (ψ₀.baseChange A) (eF.symm u) = 0
      apply eK.injective
      rw [map_zero]
      have hc := LinearMap.congr_fun hcomp (eF.symm u)
      simpa [LinearMap.mem_ker.mp hu] using hc
    rw [hexact] at hu'
    obtain ⟨t, ht⟩ := hu'
    rw [← eF.apply_symm_apply u, ← ht]
    refine TensorProduct.inductionOn t (fun a x ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
    · have hx_span : x.1 ∈ Submodule.span A₀
          (Set.range fun c b ↦ π₀ (MvPolynomial.pderiv b (P.f c))) := hker₀ x.2
      have hmap_x : (fun b : Fin P.n ↦ algebraMap A₀ A (x.1 b)) ∈
          Submodule.span A (Set.range P.barJacobiMatrix) := by
        refine Submodule.span_induction (p := fun y _ ↦
            (fun b : Fin P.n ↦ algebraMap A₀ A (y b)) ∈
              Submodule.span A (Set.range P.barJacobiMatrix))
          (fun y hy ↦ ?_)
          (by
            have h0 : (fun b : Fin P.n ↦ algebraMap A₀ A ((0 : Fin P.n → A₀) b)) = 0 := by
              funext b; simp
            rw [h0]; exact Submodule.zero_mem _)
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
            have hadd : (fun b : Fin P.n ↦ algebraMap A₀ A ((y₁ + y₂) b)) =
                (fun b ↦ algebraMap A₀ A (y₁ b)) + (fun b ↦ algebraMap A₀ A (y₂ b)) := by
              funext b; simp
            rw [hadd]; exact add_mem hy₁ hy₂)
          (fun r y _ hy ↦ by
            have hsmul : (fun b : Fin P.n ↦ algebraMap A₀ A ((r • y) b)) =
                algebraMap A₀ A r • (fun b ↦ algebraMap A₀ A (y b)) := by
              funext b; simp
            rw [hsmul]; exact Submodule.smul_mem _ (algebraMap A₀ A r) hy) hx_span
        obtain ⟨c, rfl⟩ := hy
        exact Submodule.subset_span ⟨c, rfl⟩
      have heF : eF ((LinearMap.lTensor A ψ₀.ker.subtype) (a ⊗ₜ[A₀] x)) =
          a • (fun b : Fin P.n ↦ algebraMap A₀ A (x.1 b)) := by
        ext b; simp [eF, Algebra.smul_def, mul_comm]
      rw [heF]
      exact Submodule.smul_mem _ a hmap_x
    · rw [map_add, map_add]; exact add_mem ih₁ ih₂
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have ha0 : MvPolynomial.aeval (R := K) P.val (P.f a) = 0 := by
      change (MvPolynomial.aeval (R := K) P.val).toRingHom (P.f a) = 0
      rw [← RingHom.mem_ker, ← P.span_range_f_eq_ker]
      exact Ideal.subset_span ⟨a, rfl⟩
    have hsum := kaehler_D_aeval_eq_sum P.val (P.f a)
    rw [ha0, map_zero] at hsum
    simpa [kaehlerPresentationMap, Fintype.linearCombination_apply] using hsum.symm

/-- Rank-nullity identity for an `EssFinitePresentation`:
$\mathrm{rk}_{\mathrm{Frac}(A)}(\bar{J}) + \dim_{\mathrm{Frac}(A)} \Omega_{\mathrm{Frac}(A)/K} = n$.
-/
theorem jacobiRank_add_finrank_kaehler_eq (P : EssFinitePresentation K A) :
    P.jacobiRank + Module.finrank (FractionRing A) Ω[FractionRing A⁄K] = P.n := by
  have := P.essFiniteType
  have := essFiniteType_fractionRing K A
  have : Algebra.FormallyEtale A (FractionRing A) :=
    .of_isLocalization (M := nonZeroDivisors A) (Rₘ := FractionRing A)
  let eF : FractionRing A ⊗[A] (Fin P.n → A) ≃ₗ[FractionRing A] (Fin P.n → FractionRing A) :=
    TensorProduct.piScalarRight A (FractionRing A) (FractionRing A) (Fin P.n)
  let eK : FractionRing A ⊗[A] Ω[A⁄K] ≃ₗ[FractionRing A] Ω[FractionRing A⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A (FractionRing A)
  let ψQ : (Fin P.n → FractionRing A) →ₗ[FractionRing A] Ω[FractionRing A⁄K] :=
    eK.toLinearMap ∘ₗ ((kaehlerPresentationMap P).baseChange (FractionRing A)) ∘ₗ
      eF.symm.toLinearMap
  have hsurjQ : Function.Surjective ψQ :=
    eK.surjective.comp ((LinearMap.baseChange_surjective (FractionRing A)
      (kaehlerPresentationMap_surjective P)).comp eF.symm.surjective)
  have hkerQ : LinearMap.ker ψQ =
      Submodule.span (FractionRing A) (Set.range P.fracJacobiMatrix) := by
    have hex := LinearMap.exact_iff.mp
      (lTensor_exact (FractionRing A) (kaehlerPresentationMap P).exact_subtype_ker_map
        (kaehlerPresentationMap_surjective P))
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hw' : eF.symm w ∈
          LinearMap.ker (LinearMap.lTensor (FractionRing A) (kaehlerPresentationMap P)) := by
        change ((kaehlerPresentationMap P).baseChange (FractionRing A)) (eF.symm w) = 0
        apply eK.injective
        simpa [ψQ] using LinearMap.mem_ker.mp hw
      obtain ⟨t, ht⟩ := hex ▸ hw'
      rw [← eF.apply_symm_apply w, ← ht]
      refine TensorProduct.inductionOn t (fun q x ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
      · have hx_span : x.1 ∈ Submodule.span A (Set.range P.barJacobiMatrix) :=
          ker_kaehlerPresentationMap_eq_span P ▸ x.2
        have hmap_x : (fun b : Fin P.n ↦ algebraMap A (FractionRing A) (x.1 b)) ∈
            Submodule.span (FractionRing A) (Set.range P.fracJacobiMatrix) := by
          refine Submodule.span_induction (p := fun y _ ↦
              (fun b : Fin P.n ↦ algebraMap A (FractionRing A) (y b)) ∈
                Submodule.span (FractionRing A) (Set.range P.fracJacobiMatrix))
            (fun y hy ↦ ?_)
            (by
              have h0 : (fun b : Fin P.n ↦ algebraMap A (FractionRing A) ((0 : Fin P.n → A) b)) =
                  0 := by funext b; simp
              rw [h0]; exact Submodule.zero_mem _)
            (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by
              have hadd : (fun b : Fin P.n ↦ algebraMap A (FractionRing A) ((y₁ + y₂) b)) =
                  (fun b ↦ algebraMap A (FractionRing A) (y₁ b)) +
                    (fun b ↦ algebraMap A (FractionRing A) (y₂ b)) := by funext b; simp
              rw [hadd]; exact add_mem hy₁ hy₂)
            (fun r y _ hy ↦ by
              have hsmul : (fun b : Fin P.n ↦ algebraMap A (FractionRing A) ((r • y) b)) =
                  algebraMap A (FractionRing A) r •
                    (fun b ↦ algebraMap A (FractionRing A) (y b)) := by funext b; simp
              rw [hsmul]; exact Submodule.smul_mem _ (algebraMap A (FractionRing A) r) hy) hx_span
          obtain ⟨c, rfl⟩ := hy
          exact Submodule.subset_span ⟨c, rfl⟩
        have heF : eF ((LinearMap.lTensor (FractionRing A)
              (kaehlerPresentationMap P).ker.subtype) (q ⊗ₜ[A] x)) =
            q • (fun b : Fin P.n ↦ algebraMap A (FractionRing A) (x.1 b)) := by
          ext b; simp [eF, Algebra.smul_def, mul_comm]
        rw [heF]
        exact Submodule.smul_mem _ q hmap_x
      · rw [map_add, map_add]; exact add_mem ih₁ ih₂
    · rintro _ ⟨c, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hker_c : P.barJacobiMatrix c ∈ LinearMap.ker (kaehlerPresentationMap P) := by
        rw [ker_kaehlerPresentationMap_eq_span]; exact Submodule.subset_span ⟨c, rfl⟩
      have heF_c : eF.symm (P.fracJacobiMatrix c) = 1 ⊗ₜ[A] P.barJacobiMatrix c := by
        apply eF.injective
        rw [eF.apply_symm_apply]
        ext b
        simp [eF, EssFinitePresentation.fracJacobiMatrix, Algebra.smul_def]
      simp [ψQ, heF_c, LinearMap.mem_ker.mp hker_c]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψQ
  rw [LinearMap.range_eq_top.mpr hsurjQ, finrank_top, hkerQ, Module.finrank_fin_fun] at hrn
  exact (add_comm _ _).trans hrn

private lemma submatrix_det_mem_span_jacobiMinor (P : EssFinitePresentation K A)
    (i₀ : Fin P.jacobiRank → Fin P.m) (j₀ : Fin P.jacobiRank → Fin P.n) :
    (P.barJacobiMatrix.submatrix i₀ j₀).det ∈
      Ideal.span {Δ : A | ∃ (i : Fin P.jacobiRank ↪o Fin P.m)
        (j : Fin P.jacobiRank ↪o Fin P.n), P.jacobiMinor i j = Δ} := by
  classical
  by_cases hi : Function.Injective i₀
  · by_cases hj : Function.Injective j₀
    · let σ₁ : Equiv.Perm (Fin P.jacobiRank) := Tuple.sort i₀
      let σ₂ : Equiv.Perm (Fin P.jacobiRank) := Tuple.sort j₀
      let i : Fin P.jacobiRank ↪o Fin P.m := OrderEmbedding.ofStrictMono (i₀ ∘ σ₁)
        ((Tuple.monotone_sort i₀).strictMono_of_injective (hi.comp σ₁.injective))
      let j : Fin P.jacobiRank ↪o Fin P.n := OrderEmbedding.ofStrictMono (j₀ ∘ σ₂)
        ((Tuple.monotone_sort j₀).strictMono_of_injective (hj.comp σ₂.injective))
      let M₀ := P.barJacobiMatrix.submatrix i₀ j₀
      have hmat : P.barJacobiMatrix.submatrix i j = (M₀.submatrix id σ₂).submatrix σ₁ id := rfl
      have hdet₁ : ((M₀.submatrix id σ₂).submatrix σ₁ id).det =
          Equiv.Perm.sign σ₁ • (M₀.submatrix id σ₂).det := by
        simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute σ₁ (M₀.submatrix id σ₂)
      have hdet₂ : (M₀.submatrix id σ₂).det = Equiv.Perm.sign σ₂ • M₀.det := by
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
        simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute σ₂ M₀.transpose
      have hminor_eq : P.jacobiMinor i j =
          (Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂) • M₀.det := by
        rw [EssFinitePresentation.jacobiMinor_def, hmat, hdet₁, hdet₂, mul_smul]
      have hsign : M₀.det =
          (Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂) • P.jacobiMinor i j := by
        rw [hminor_eq, smul_smul, ← sq, Int.units_sq, one_smul]
      rw [hsign, Units.smul_def, zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, j, rfl⟩)
    · obtain ⟨b₁, b₂, hb_eq, hb_ne⟩ : ∃ b₁ b₂, j₀ b₁ = j₀ b₂ ∧ b₁ ≠ b₂ := by
        simpa [Function.Injective] using hj
      rw [Matrix.det_zero_of_column_eq hb_ne (fun a ↦ by simp [hb_eq])]
      exact Ideal.zero_mem _
  · obtain ⟨a₁, a₂, ha_eq, ha_ne⟩ : ∃ a₁ a₂, i₀ a₁ = i₀ a₂ ∧ a₁ ≠ a₂ := by
      simpa [Function.Injective] using hi
    rw [Matrix.det_zero_of_row_eq ha_ne (by ext b; simp [ha_eq])]
    exact Ideal.zero_mem _

/-- Fitting-ideal bridge: the $r \times r$ minors $\Delta(\mathbf{i}, \mathbf{j})$ of any
`EssFinitePresentation K A` generate the intrinsic Jacobian ideal `jacobianIdeal K A`. -/
theorem span_jacobiMinor_eq_jacobianIdeal [Algebra.EssFiniteType K A]
    (P : EssFinitePresentation K A) :
    Ideal.span {Δ : A | ∃ (i : Fin P.jacobiRank ↪o Fin P.m)
      (j : Fin P.jacobiRank ↪o Fin P.n), P.jacobiMinor i j = Δ} = jacobianIdeal K A := by
  let d := Module.finrank (FractionRing A) Ω[FractionRing A⁄K]
  have hr : P.n - d = P.jacobiRank := by
    have := jacobiRank_add_finrank_kaehler_eq P
    omega
  rw [jacobianIdeal_def,
    TauCeti.fittingIdeal_eq_minorsIdeal_ker (kaehlerPresentationMap_surjective P),
    Module.finrank_fin_fun, hr, ker_kaehlerPresentationMap_eq_span,
    Submodule.minorsIdeal_pi_eq_span]
  set S_ord : Set A := {Δ : A | ∃ (i : Fin P.jacobiRank ↪o Fin P.m)
    (j : Fin P.jacobiRank ↪o Fin P.n), P.jacobiMinor i j = Δ}
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, j, rfl⟩
    exact Ideal.subset_span ⟨fun a ↦ P.barJacobiMatrix (i a), j,
      fun a ↦ Submodule.subset_span ⟨i a, rfl⟩, rfl⟩
  · rintro _ ⟨v, c, hv, rfl⟩
    let ev : Fin P.jacobiRank → Module.Dual A (Fin P.n → A) := fun b ↦ LinearMap.proj (c b)
    have hmem := TauCeti.det_mem_of_mem_span (I := Ideal.span S_ord) ev hv fun w hw ↦ by
      choose i₀ hi₀ using hw
      have hmat : (Matrix.of fun a b ↦ ev b (w a)) = P.barJacobiMatrix.submatrix i₀ c := by
        ext a b; simp [ev, ← hi₀ a]
      rw [hmat]
      exact submatrix_det_mem_span_jacobiMinor P i₀ c
    simpa [ev] using hmem

/-- For any `EssFinitePresentation K A`, the set $\mathrm{II}_r$ of non-singular row $r$-tuples
is nonempty. -/
theorem nonSingularRows_nonempty (P : EssFinitePresentation K A) :
    P.nonSingularRows.Nonempty := by
  have := P.essFiniteType
  have hne := jacobianIdeal_ne_bot K A
  rw [← span_jacobiMinor_eq_jacobianIdeal P] at hne
  by_contra hemp
  apply hne
  rw [Ideal.span_eq_bot]
  rintro _ ⟨i, j, rfl⟩
  by_contra h0
  exact hemp ⟨i, j, h0⟩

/-- For any `EssFinitePresentation K A`, the set $\mathrm{JJ}_r$ of non-singular column $r$-tuples
is nonempty. -/
theorem nonSingularCols_nonempty (P : EssFinitePresentation K A) :
    P.nonSingularCols.Nonempty := by
  obtain ⟨i, j, hij⟩ := nonSingularRows_nonempty P
  exact ⟨j, i, hij⟩

/-- Rank-minor characterization: an $r \times r$ minor $\Delta(\mathbf{i}, \mathbf{j})$ is nonzero
if and only if $\mathbf{i} \in \mathrm{II}_r$ and $\mathbf{j} \in \mathrm{JJ}_r$. -/
theorem jacobiMinor_ne_zero_iff (P : EssFinitePresentation K A)
    (i : Fin P.jacobiRank ↪o Fin P.m) (j : Fin P.jacobiRank ↪o Fin P.n) :
    P.jacobiMinor i j ≠ 0 ↔ i ∈ P.nonSingularRows ∧ j ∈ P.nonSingularCols := by
  refine ⟨fun h ↦ ⟨⟨j, h⟩, ⟨i, h⟩⟩, ?_⟩
  rintro ⟨⟨j', hij'⟩, ⟨i', hi'j⟩⟩
  let Q := FractionRing A
  let B := P.fracJacobiMatrix
  have hinj : Function.Injective (algebraMap A Q) := IsFractionRing.injective A Q
  have hmap_det : ∀ (u : Fin P.jacobiRank ↪o Fin P.m) (v : Fin P.jacobiRank ↪o Fin P.n),
      (B.submatrix u v).det = algebraMap A Q (P.jacobiMinor u v) := fun u v ↦ by
    rw [EssFinitePresentation.jacobiMinor_def, RingHom.map_det]
    congr 1
  have hdet_ij' : (B.submatrix i j').det ≠ 0 := by
    rw [hmap_det]; exact fun h ↦ hij' (hinj (h.trans (map_zero _).symm))
  have hdet_i'j : (B.submatrix i' j).det ≠ 0 := by
    rw [hmap_det]; exact fun h ↦ hi'j (hinj (h.trans (map_zero _).symm))
  let V := Submodule.span Q (Set.range B)
  have : Module.Finite Q V := Module.Finite.span_of_finite Q (Set.finite_range B)
  let w : Fin P.jacobiRank → V := fun a ↦ ⟨B (i a), Submodule.subset_span ⟨i a, rfl⟩⟩
  have hli : LinearIndependent Q w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : Matrix.vecMul c (B.submatrix i j') = 0 := by
      ext b
      have hcb := congr_arg (fun z : V ↦ z.1 (j' b)) hc
      simpa [w, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hcb
    have h0 : c = 0 := by
      by_contra hc0
      exact hdet_ij' (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc0, hvec⟩)
    exact congr_fun h0
  have hspan_V : Submodule.span Q (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (Fintype.card_fin P.jacobiRank))
  have hex_M : ∀ a' : Fin P.jacobiRank, ∃ c : Fin P.jacobiRank → Q,
      ∑ a : Fin P.jacobiRank, c a • B (i a) = B (i' a') := fun a' ↦ by
    have hmem : (⟨B (i' a'), Submodule.subset_span ⟨i' a', rfl⟩⟩ : V) ∈
        Submodule.span Q (Set.range w) := hspan_V ▸ Submodule.mem_top
    rw [← Fintype.range_linearCombination] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    simpa [Fintype.linearCombination_apply, w] using congr_arg Subtype.val hc
  choose M hM using hex_M
  have hprod : B.submatrix i' j = Matrix.of M * B.submatrix i j := by
    ext a' b
    have h := congr_fun (hM a') (j b)
    simpa [Matrix.mul_apply, Finset.sum_apply] using h.symm
  have hdet_prod : (B.submatrix i' j).det = (Matrix.of M).det * (B.submatrix i j).det := by
    rw [hprod, Matrix.det_mul]
  have hdet_ij : (B.submatrix i j).det ≠ 0 := right_ne_zero_of_mul (hdet_prod ▸ hdet_i'j)
  intro h0
  exact hdet_ij ((hmap_det i j).trans (by rw [h0, map_zero]))

/-- The intrinsic Jacobian ideal `jacobianIdeal K A` is spanned by the non-singular $r \times r$
minors $\Delta(\mathbf{i}, \mathbf{j})$ with $\mathbf{i} \in \mathrm{II}_r$ and
$\mathbf{j} \in \mathrm{JJ}_r$. -/
theorem span_nonSingular_jacobiMinor_eq_jacobianIdeal [Algebra.EssFiniteType K A]
    (P : EssFinitePresentation K A) :
    Ideal.span {Δ : A | ∃ i ∈ P.nonSingularRows, ∃ j ∈ P.nonSingularCols,
      P.jacobiMinor i j = Δ} = jacobianIdeal K A := by
  rw [← span_jacobiMinor_eq_jacobianIdeal P]
  refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, _, j, _, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro _ ⟨i, j, rfl⟩
    rcases eq_or_ne (P.jacobiMinor i j) 0 with h0 | hne
    · rw [SetLike.mem_coe, h0]
      exact Ideal.zero_mem _
    · obtain ⟨hi, hj⟩ := (jacobiMinor_ne_zero_iff P i j).mp hne
      exact Ideal.subset_span ⟨i, hi, j, hj, rfl⟩

end KaehlerPresentation

end JacobianIdealAndPresentation

end Papers.arxiv_2406_07569
