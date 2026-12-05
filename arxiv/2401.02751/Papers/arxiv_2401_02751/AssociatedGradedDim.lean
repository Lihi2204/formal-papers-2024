module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs

import PaperLib.RingTheory.KrullDimension.DimensionDrop
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Papers.arxiv_2401_02751.ExtendedRees
import Papers.arxiv_2401_02751.ExtendedReesDim
import Papers.arxiv_2401_02751.GradedKrullDim

/-!
# Krull Dimension of Associated Graded Rings over a Local Base (Bruns–Herzog 4.5.6)

This module proves Bruns–Herzog Theorem 4.5.6: if `(A, 𝔪)` is a Noetherian local ring, `R` is a
Noetherian `ℕ`-graded `A`-algebra with `R_0 = A`, and `I` is a homogeneous ideal contained in the
irrelevant ideal `R_+`, then `ringKrullDim I.AssociatedGraded = ringKrullDim R`.

## Main declarations

* `Papers.«arxiv-2401.02751».ringKrullDim_associatedGraded_eq`: Bruns–Herzog Theorem 4.5.6.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{amao}`, line 596), citing Bruns–Herzog Theorem 4.5.6.
-/

public section

namespace Papers.arxiv_2401_02751

section AssociatedGradedDim

private lemma laurent_coeff_C_mul_T' {R : Type*} [Semiring R] (r : R) (m k : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff k = if m = k then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_sum_C_mul_T' {R : Type*} [Semiring R] (f : LaurentPolynomial R) :
    ∑ m ∈ f.coeff.support, LaurentPolynomial.C (f.coeff m) * LaurentPolynomial.T m = f := by
  ext k
  rw [laurent_coeff_sum]
  simp_rw [laurent_coeff_C_mul_T']
  by_cases hk : k ∈ f.coeff.support
  · rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · intro m _ hmk; exact ite_eq_right hmk
    · intro hnot; exact absurd hk hnot
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := fun h ↦ hk (h ▸ hm)
    exact ite_eq_right hmk

private def liftPrimeToExtRees {R : Type*} [CommRing R] (I : Ideal R) (p : Ideal R) :
    Ideal (extendedReesSubalgebra I) where
  carrier := { f : extendedReesSubalgebra I | ∀ m : ℤ, f.1.coeff m ∈ p }
  add_mem' {f g} hf hg m := p.add_mem (hf m) (hg m)
  zero_mem' m := by simp
  smul_mem' g {f} hf m := by
    rw [smul_eq_mul]
    change (g.1 * f.1).coeff m ∈ p
    have hgf : g.1 * f.1 =
        (∑ i ∈ g.1.coeff.support, LaurentPolynomial.C (g.1.coeff i) * LaurentPolynomial.T i) *
          (∑ j ∈ f.1.coeff.support, LaurentPolynomial.C (f.1.coeff j) * LaurentPolynomial.T j) := by
      rw [laurent_sum_C_mul_T' g.1, laurent_sum_C_mul_T' f.1]
    rw [hgf, Finset.sum_mul_sum, laurent_coeff_sum]
    refine p.sum_mem fun i _ ↦ ?_
    rw [laurent_coeff_sum]
    refine p.sum_mem fun j _ ↦ ?_
    have hprod : (LaurentPolynomial.C (g.1.coeff i) * LaurentPolynomial.T i) *
        (LaurentPolynomial.C (f.1.coeff j) * LaurentPolynomial.T j) =
        LaurentPolynomial.C (g.1.coeff i * f.1.coeff j) * LaurentPolynomial.T (i + j) := by
      rw [map_mul, LaurentPolynomial.T_add]; ring
    rw [hprod, laurent_coeff_C_mul_T']
    split_ifs with hij
    · exact p.mul_mem_left _ (hf j)
    · exact p.zero_mem

private lemma liftPrimeToExtRees_isPrime {R : Type*} [CommRing R] (I : Ideal R)
    {p : Ideal R} (hp : p.IsPrime) :
    (liftPrimeToExtRees I p).IsPrime := by
  classical
  refine ⟨fun htop ↦ hp.ne_top ?_, fun {f g} hfg ↦ ?_⟩
  · have h1 : (1 : extendedReesSubalgebra I) ∈ liftPrimeToExtRees I p := htop ▸ Submodule.mem_top
    have h10 := h1 0
    change ((1 : LaurentPolynomial R)).coeff 0 ∈ p at h10
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, ite_eq_left rfl] at h10
    exact Ideal.eq_top_of_isUnit_mem p h10 isUnit_one
  · by_contra! hnot
    obtain ⟨hf, hg⟩ := hnot
    let Sf := f.1.coeff.support.filter (fun m ↦ f.1.coeff m ∉ p)
    let Sg := g.1.coeff.support.filter (fun k ↦ g.1.coeff k ∉ p)
    have hSf_ne : Sf.Nonempty := by
      obtain ⟨m, hm⟩ := not_forall.mp hf
      refine ⟨m, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hm⟩⟩
      exact fun h0 ↦ hm (h0 ▸ p.zero_mem)
    have hSg_ne : Sg.Nonempty := by
      obtain ⟨k, hk⟩ := not_forall.mp hg
      refine ⟨k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hk⟩⟩
      exact fun h0 ↦ hk (h0 ▸ p.zero_mem)
    let m₀ := Sf.min' hSf_ne
    let k₀ := Sg.min' hSg_ne
    have hm₀_not : f.1.coeff m₀ ∉ p := (Finset.mem_filter.mp (Finset.min'_mem Sf hSf_ne)).2
    have hk₀_not : g.1.coeff k₀ ∉ p := (Finset.mem_filter.mp (Finset.min'_mem Sg hSg_ne)).2
    have hfg_eq : f.1 * g.1 =
        (∑ m ∈ f.1.coeff.support, LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
          (∑ k ∈ g.1.coeff.support, LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k) := by
      rw [laurent_sum_C_mul_T' f.1, laurent_sum_C_mul_T' g.1]
    have hcoeff : (f.1 * g.1).coeff (m₀ + k₀) ∈ p := hfg (m₀ + k₀)
    rw [hfg_eq, Finset.sum_mul_sum, laurent_coeff_sum] at hcoeff
    have hinner : ∀ m ∈ f.1.coeff.support,
        (∑ k ∈ g.1.coeff.support,
          ((LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
            (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k)).coeff (m₀ + k₀)) -
        (if m = m₀ then f.1.coeff m₀ * g.1.coeff k₀ else 0) ∈ p := by
      intro m hm
      by_cases hmm₀ : m = m₀
      · subst hmm₀
        rw [ite_eq_left rfl]
        have hk₀_supp : k₀ ∈ g.1.coeff.support :=
          (Finset.mem_filter.mp (Finset.min'_mem Sg hSg_ne)).1
        rw [← Finset.add_sum_erase _ _ hk₀_supp]
        have hprod₀ : ((LaurentPolynomial.C (f.1.coeff m₀) * LaurentPolynomial.T m₀) *
            (LaurentPolynomial.C (g.1.coeff k₀) * LaurentPolynomial.T k₀)).coeff (m₀ + k₀) =
            f.1.coeff m₀ * g.1.coeff k₀ := by
          have h1 : (LaurentPolynomial.C (f.1.coeff m₀) * LaurentPolynomial.T m₀) *
              (LaurentPolynomial.C (g.1.coeff k₀) * LaurentPolynomial.T k₀) =
              LaurentPolynomial.C (f.1.coeff m₀ * g.1.coeff k₀) *
                LaurentPolynomial.T (m₀ + k₀) := by
            rw [map_mul, LaurentPolynomial.T_add]; ring
          rw [h1, laurent_coeff_C_mul_T', ite_eq_left rfl]
        rw [hprod₀, add_sub_cancel_left]
        refine p.sum_mem fun k hk ↦ ?_
        have hkk₀ : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        have h1 : (LaurentPolynomial.C (f.1.coeff m₀) * LaurentPolynomial.T m₀) *
            (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k) =
            LaurentPolynomial.C (f.1.coeff m₀ * g.1.coeff k) * LaurentPolynomial.T (m₀ + k) := by
          rw [map_mul, LaurentPolynomial.T_add]; ring
        rw [h1, laurent_coeff_C_mul_T']
        split_ifs with hmk
        · omega
        · exact p.zero_mem
      · rw [ite_eq_right hmm₀, sub_zero]
        refine p.sum_mem fun k hk ↦ ?_
        have h1 : (LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
            (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k) =
            LaurentPolynomial.C (f.1.coeff m * g.1.coeff k) * LaurentPolynomial.T (m + k) := by
          rw [map_mul, LaurentPolynomial.T_add]; ring
        rw [h1, laurent_coeff_C_mul_T']
        split_ifs with hmk
        · rcases lt_or_gt_of_ne hmm₀ with hlt_m | hgt_m
          · have hfm : f.1.coeff m ∈ p := by
              by_contra hnot_m
              exact (Finset.min'_le Sf m (Finset.mem_filter.mpr ⟨hm, hnot_m⟩)).not_gt hlt_m
            exact p.mul_mem_right _ hfm
          · have hgk : g.1.coeff k ∈ p := by
              by_contra hnot_k
              exact (Finset.min'_le Sg k (Finset.mem_filter.mpr ⟨hk, hnot_k⟩)).not_gt (by omega)
            exact p.mul_mem_left _ hgk
        · exact p.zero_mem
    have hdiff : (∑ m ∈ f.1.coeff.support,
        (∑ k ∈ g.1.coeff.support,
          ((LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
            (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k)).coeff (m₀ + k₀))) -
        (∑ m ∈ f.1.coeff.support, if m = m₀ then f.1.coeff m₀ * g.1.coeff k₀ else 0) ∈ p := by
      rw [← Finset.sum_sub_distrib]
      exact p.sum_mem hinner
    have hm₀_supp : m₀ ∈ f.1.coeff.support :=
      (Finset.mem_filter.mp (Finset.min'_mem Sf hSf_ne)).1
    have hsum_m₀ :
        (∑ m ∈ f.1.coeff.support, if m = m₀ then f.1.coeff m₀ * g.1.coeff k₀ else 0) =
          f.1.coeff m₀ * g.1.coeff k₀ := by
      rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left rfl]
      · intro m _ hmm₀; rw [ite_eq_right hmm₀]
      · intro hnot; exact absurd hm₀_supp hnot
    rw [hsum_m₀] at hdiff
    have hprod_mem : f.1.coeff m₀ * g.1.coeff k₀ ∈ p := by
      simpa using p.sub_mem hcoeff hdiff
    rcases hp.mem_or_mem hprod_mem with hfm₀ | hgk₀
    · exact hm₀_not hfm₀
    · exact hk₀_not hgk₀

/-- **Bruns–Herzog Theorem 4.5.6.** Let `(A, 𝔪)` be a Noetherian local ring, `R` a Noetherian
`ℕ`-graded `A`-algebra with `R_0 = A`, and `I` a homogeneous ideal contained in the irrelevant
ideal `R_+`. Then `ringKrullDim I.AssociatedGraded = ringKrullDim R`. -/
theorem ringKrullDim_associatedGraded_eq
    {A R : Type*} [CommRing A] [IsLocalRing A]
    [CommRing R] [IsNoetherianRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    (hR₀ : ∀ x ∈ ℛ 0, x ∈ (⊥ : Subalgebra A R))
    {I : Ideal R} (_hI_hom : I.IsHomogeneous ℛ)
    (hI_irr : I ≤ (HomogeneousIdeal.irrelevant ℛ).toIdeal) :
    ringKrullDim I.AssociatedGraded = ringKrullDim R := by
  classical
  cases subsingleton_or_nontrivial R
  · have : Subsingleton I.AssociatedGraded :=
      ⟨fun x y ↦ DirectSum.ext fun n ↦ Subsingleton.elim _ _⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · let E := extendedReesSubalgebra I
    let u := extendedReesInvT I
    have : IsNoetherianRing E := isNoetherianRing_extendedReesSubalgebra I
    have hu_nzd : u ∈ nonZeroDivisors E := extendedReesInvT_mem_nonZeroDivisors I
    have heq_quot : ringKrullDim (E ⧸ Ideal.span {u}) = ringKrullDim I.AssociatedGraded :=
      ringKrullDim_eq_of_ringEquiv (quotientExtendedReesEquivAssociatedGraded I).toRingEquiv
    rw [← heq_quot]
    let 𝔐 : Ideal R := gradedMaximalIdeal ℛ
    have hdim_R : ringKrullDim R = 𝔐.height := ringKrullDim_eq_height_gradedMaximal ℛ hR₀
    have h𝔐_prime : 𝔐.IsPrime := (gradedMaximalIdeal_isMaximal ℛ hR₀).isPrime
    have h𝔐_ne_top : 𝔐.height ≠ ⊤ := Ideal.height_ne_top h𝔐_prime.ne_top
    let d : ℕ := 𝔐.height.toNat
    have hd : 𝔐.height = d := (ENat.natCast_toNat h𝔐_ne_top).symm
    have hdim_R_d : ringKrullDim R = (d : WithBot ℕ∞) := by rw [hdim_R, hd]; rfl
    have hI_le_𝔐 : I ≤ 𝔐 := hI_irr.trans (irrelevant_le_gradedMaximalIdeal ℛ)
    refine le_antisymm ?_ ?_
    · -- `≤` direction: every prime chain in `E ⧸ (u)` lifts to `E` and prepends a minimal prime
      rw [hdim_R_d, ringKrullDim, Order.krullDim]
      refine iSup_le fun l ↦ ?_
      let f : E →+* E ⧸ Ideal.span {u} := Ideal.Quotient.mk (Ideal.span {u})
      have hcomap_strict : StrictMono (PrimeSpectrum.comap f) := by
        intro p q hpq
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
        refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
        ext y
        obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
        have h1 : e ∈ p.asIdeal.comap f ↔ e ∈ q.asIdeal.comap f := by
          rw [← PrimeSpectrum.comap_asIdeal, ← PrimeSpectrum.comap_asIdeal, heq]
        simpa [f] using h1
      let l₁ := l.map (PrimeSpectrum.comap f) hcomap_strict
      obtain ⟨Q₀, hQ₀_min, hQ₀_le⟩ :=
        Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal E) ≤ l₁.head.asIdeal)
      have hu_not_Q₀ : u ∉ Q₀ := fun hu ↦
        Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ₀_min)
          hu hu_nzd
      have hu_head : u ∈ l₁.head.asIdeal := by
        change f u ∈ (l.head).asIdeal
        have hfu : f u = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
        rw [hfu]
        exact (l.head).asIdeal.zero_mem
      have hQ₀_lt : (⟨Q₀, hQ₀_min.isPrime⟩ : PrimeSpectrum E) < l₁.head := by
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        refine lt_of_le_of_ne hQ₀_le fun heq ↦ hu_not_Q₀ ?_
        have heq' : Q₀ = l₁.head.asIdeal := heq
        rw [heq']; exact hu_head
      let l₂ : LTSeries (PrimeSpectrum E) := l₁.cons ⟨Q₀, hQ₀_min.isPrime⟩ hQ₀_lt
      have hlen₂ : (l₂.length : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
        calc (l₂.length : WithBot ℕ∞) ≤ ringKrullDim E := Order.LTSeries.length_le_krullDim l₂
          _ ≤ ringKrullDim R + 1 := ringKrullDim_extendedReesSubalgebra_le I
          _ = ((d + 1 : ℕ) : WithBot ℕ∞) := by rw [hdim_R_d]; simp [Nat.cast_add]
      have hlen_l₂ : l₂.length = l.length + 1 := by simp [l₂, l₁]
      rw [hlen_l₂] at hlen₂
      have hlen_nat : l.length + 1 ≤ d + 1 := by exact_mod_cast hlen₂
      exact_mod_cast Nat.le_of_succ_le_succ hlen_nat
    · -- `≥` direction: lift a maximal chain of `𝔐` to `E` and extend by `𝔐_E`
      obtain ⟨l, hl_last, hl_len⟩ := 𝔐.exists_ltSeries_length_eq_height
      have hl_len_d : l.length = d := by
        have : (l.length : ℕ∞) = (d : ℕ∞) := hl_len.trans hd
        exact_mod_cast this
      let maxExtRees : Ideal E :=
        { carrier := { f : E | f.1.coeff 0 ∈ 𝔐 }
          add_mem' := fun {f g} hf hg ↦ 𝔐.add_mem hf hg
          zero_mem' := by simp
          smul_mem' := fun g {f} hf ↦ by
            rw [smul_eq_mul]
            change (g.1 * f.1).coeff 0 ∈ 𝔐
            have hgf : g.1 * f.1 =
                (∑ i ∈ g.1.coeff.support,
                  LaurentPolynomial.C (g.1.coeff i) * LaurentPolynomial.T i) *
                (∑ j ∈ f.1.coeff.support,
                  LaurentPolynomial.C (f.1.coeff j) * LaurentPolynomial.T j) := by
              rw [laurent_sum_C_mul_T' g.1, laurent_sum_C_mul_T' f.1]
            rw [hgf, Finset.sum_mul_sum, laurent_coeff_sum]
            refine 𝔐.sum_mem fun i _ ↦ ?_
            rw [laurent_coeff_sum]
            refine 𝔐.sum_mem fun j _ ↦ ?_
            have hprod : (LaurentPolynomial.C (g.1.coeff i) * LaurentPolynomial.T i) *
                (LaurentPolynomial.C (f.1.coeff j) * LaurentPolynomial.T j) =
                LaurentPolynomial.C (g.1.coeff i * f.1.coeff j) * LaurentPolynomial.T (i + j) := by
              rw [map_mul, LaurentPolynomial.T_add]; ring
            rw [hprod, laurent_coeff_C_mul_T']
            split_ifs with hij
            · rcases lt_trichotomy j 0 with hj_neg | rfl | hj_pos
              · have hi_pos : 0 < i := by omega
                lift i to ℕ using (by omega : 0 ≤ i)
                have hgi : g.1.coeff (i : ℤ) ∈ I ^ i := (mem_extendedReesSubalgebra_iff.mp g.2) i
                exact 𝔐.mul_mem_right _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hgi))
              · exact 𝔐.mul_mem_left _ hf
              · lift j to ℕ using (by omega : 0 ≤ j)
                have hfj : f.1.coeff (j : ℤ) ∈ I ^ j := (mem_extendedReesSubalgebra_iff.mp f.2) j
                exact 𝔐.mul_mem_left _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hfj))
            · exact 𝔐.zero_mem }
      have hmax_prime : maxExtRees.IsPrime := by
        refine ⟨fun htop ↦ h𝔐_prime.ne_top ?_, fun {f g} hfg ↦ ?_⟩
        · have h1 : (1 : E) ∈ maxExtRees := htop ▸ Submodule.mem_top
          change ((1 : LaurentPolynomial R)).coeff 0 ∈ 𝔐 at h1
          rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, ite_eq_left rfl] at h1
          exact Ideal.eq_top_of_isUnit_mem 𝔐 h1 isUnit_one
        · change (f.1 * g.1).coeff 0 ∈ 𝔐 at hfg
          have hdiff : (f.1 * g.1).coeff 0 - f.1.coeff 0 * g.1.coeff 0 ∈ 𝔐 := by
            have hfg_eq : f.1 * g.1 =
                (∑ i ∈ f.1.coeff.support,
                  LaurentPolynomial.C (f.1.coeff i) * LaurentPolynomial.T i) *
                (∑ j ∈ g.1.coeff.support,
                  LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) := by
              rw [laurent_sum_C_mul_T' f.1, laurent_sum_C_mul_T' g.1]
            rw [hfg_eq, Finset.sum_mul_sum, laurent_coeff_sum]
            by_cases hf0 : 0 ∈ f.1.coeff.support
            · rw [← Finset.add_sum_erase _ _ hf0, laurent_coeff_sum]
              by_cases hg0 : 0 ∈ g.1.coeff.support
              · rw [← Finset.add_sum_erase _ _ hg0]
                have h00 : ((LaurentPolynomial.C (f.1.coeff 0) * LaurentPolynomial.T 0) *
                    (LaurentPolynomial.C (g.1.coeff 0) * LaurentPolynomial.T 0)).coeff 0 =
                    f.1.coeff 0 * g.1.coeff 0 := by
                  rw [LaurentPolynomial.T_zero, mul_one, mul_one, ← map_mul,
                    LaurentPolynomial.C_apply, ite_eq_left rfl]
                rw [h00, add_assoc, add_sub_cancel_left]
                refine 𝔐.add_mem (𝔐.sum_mem fun j hj ↦ ?_) (𝔐.sum_mem fun i hi ↦ ?_)
                · have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
                  have h1 : (LaurentPolynomial.C (f.1.coeff 0) * LaurentPolynomial.T 0) *
                      (LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) =
                      LaurentPolynomial.C (f.1.coeff 0 * g.1.coeff j) * LaurentPolynomial.T j := by
                    rw [LaurentPolynomial.T_zero, mul_one, ← mul_assoc, ← map_mul]
                  rw [h1, laurent_coeff_C_mul_T', ite_eq_right hj_ne]
                  exact 𝔐.zero_mem
                · rw [laurent_coeff_sum]
                  refine 𝔐.sum_mem fun j _ ↦ ?_
                  have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
                  have h1 : (LaurentPolynomial.C (f.1.coeff i) * LaurentPolynomial.T i) *
                      (LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) =
                      LaurentPolynomial.C (f.1.coeff i * g.1.coeff j) *
                        LaurentPolynomial.T (i + j) := by
                    rw [map_mul, LaurentPolynomial.T_add]; ring
                  rw [h1, laurent_coeff_C_mul_T']
                  split_ifs with hij
                  · rcases lt_or_gt_of_ne hi_ne with hi_neg | hi_pos
                    · have hj_pos : 0 < j := by omega
                      lift j to ℕ using (by omega : 0 ≤ j)
                      have hgj := (mem_extendedReesSubalgebra_iff.mp g.2) j
                      exact 𝔐.mul_mem_left _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hgj))
                    · lift i to ℕ using (by omega : 0 ≤ i)
                      have hfi := (mem_extendedReesSubalgebra_iff.mp f.2) i
                      exact 𝔐.mul_mem_right _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hfi))
                  · exact 𝔐.zero_mem
              · have hg_zero : g.1.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hg0
                rw [hg_zero, mul_zero, sub_zero]
                refine 𝔐.add_mem (𝔐.sum_mem fun j hj ↦ ?_) (𝔐.sum_mem fun i hi ↦ ?_)
                · have hj_ne : j ≠ 0 := fun h ↦ hg0 (h ▸ hj)
                  have h1 : (LaurentPolynomial.C (f.1.coeff 0) * LaurentPolynomial.T 0) *
                      (LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) =
                      LaurentPolynomial.C (f.1.coeff 0 * g.1.coeff j) * LaurentPolynomial.T j := by
                    rw [LaurentPolynomial.T_zero, mul_one, ← mul_assoc, ← map_mul]
                  rw [h1, laurent_coeff_C_mul_T', ite_eq_right hj_ne]
                  exact 𝔐.zero_mem
                · rw [laurent_coeff_sum]
                  refine 𝔐.sum_mem fun j _ ↦ ?_
                  have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
                  have h1 : (LaurentPolynomial.C (f.1.coeff i) * LaurentPolynomial.T i) *
                      (LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) =
                      LaurentPolynomial.C (f.1.coeff i * g.1.coeff j) *
                        LaurentPolynomial.T (i + j) := by
                    rw [map_mul, LaurentPolynomial.T_add]; ring
                  rw [h1, laurent_coeff_C_mul_T']
                  split_ifs with hij
                  · rcases lt_or_gt_of_ne hi_ne with hi_neg | hi_pos
                    · have hj_pos : 0 < j := by omega
                      lift j to ℕ using (by omega : 0 ≤ j)
                      have hgj := (mem_extendedReesSubalgebra_iff.mp g.2) j
                      exact 𝔐.mul_mem_left _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hgj))
                    · lift i to ℕ using (by omega : 0 ≤ i)
                      have hfi := (mem_extendedReesSubalgebra_iff.mp f.2) i
                      exact 𝔐.mul_mem_right _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hfi))
                  · exact 𝔐.zero_mem
            · have hf_zero : f.1.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hf0
              rw [hf_zero, zero_mul, sub_zero]
              refine 𝔐.sum_mem fun i hi ↦ ?_
              rw [laurent_coeff_sum]
              refine 𝔐.sum_mem fun j _ ↦ ?_
              have hi_ne : i ≠ 0 := fun h ↦ hf0 (h ▸ hi)
              have h1 : (LaurentPolynomial.C (f.1.coeff i) * LaurentPolynomial.T i) *
                  (LaurentPolynomial.C (g.1.coeff j) * LaurentPolynomial.T j) =
                  LaurentPolynomial.C (f.1.coeff i * g.1.coeff j) *
                    LaurentPolynomial.T (i + j) := by
                rw [map_mul, LaurentPolynomial.T_add]; ring
              rw [h1, laurent_coeff_C_mul_T']
              split_ifs with hij
              · rcases lt_or_gt_of_ne hi_ne with hi_neg | hi_pos
                · have hj_pos : 0 < j := by omega
                  lift j to ℕ using (by omega : 0 ≤ j)
                  have hgj := (mem_extendedReesSubalgebra_iff.mp g.2) j
                  exact 𝔐.mul_mem_left _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hgj))
                · lift i to ℕ using (by omega : 0 ≤ i)
                  have hfi := (mem_extendedReesSubalgebra_iff.mp f.2) i
                  exact 𝔐.mul_mem_right _ (hI_le_𝔐 (Ideal.pow_le_self (by omega) hfi))
              · exact 𝔐.zero_mem
          have hprod_mem : f.1.coeff 0 * g.1.coeff 0 ∈ 𝔐 := by
            simpa using 𝔐.sub_mem hfg hdiff
          exact h𝔐_prime.mem_or_mem hprod_mem
      let liftMap : PrimeSpectrum R → PrimeSpectrum E :=
        fun p ↦ ⟨liftPrimeToExtRees I p.asIdeal, liftPrimeToExtRees_isPrime I p.isPrime⟩
      have hlift_strict : StrictMono liftMap := by
        intro p q hpq
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
        refine lt_of_le_of_ne (fun f hf m ↦ hpq.le (hf m)) fun heq ↦ hpq.not_ge ?_
        intro r hr
        have hcoe_alg : ((algebraMap R E r : E) : LaurentPolynomial R) =
            LaurentPolynomial.C r := by
          rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
            Algebra.smul_def, mul_one]; rfl
        have hmem_q : algebraMap R E r ∈ liftPrimeToExtRees I q.asIdeal := by
          intro m
          change (algebraMap R E r).1.coeff m ∈ q.asIdeal
          rw [hcoe_alg, LaurentPolynomial.C_apply]
          split_ifs with hm
          · subst hm; exact hr
          · exact q.asIdeal.zero_mem
        have heq' : liftPrimeToExtRees I p.asIdeal = liftPrimeToExtRees I q.asIdeal := heq
        rw [← heq'] at hmem_q
        have h0 := hmem_q 0
        change (algebraMap R E r).1.coeff 0 ∈ p.asIdeal at h0
        rwa [hcoe_alg, LaurentPolynomial.C_apply, ite_eq_left rfl] at h0
      have hlast_lt : liftMap l.last < ⟨maxExtRees, hmax_prime⟩ := by
        rw [hl_last, ← PrimeSpectrum.asIdeal_lt_asIdeal]
        refine lt_of_le_of_ne (fun f hf ↦ hf 0) fun heq ↦ ?_
        have hu_mem : u ∈ maxExtRees := by
          change u.1.coeff 0 ∈ 𝔐
          rw [coe_extendedReesInvT, LaurentPolynomial.T_apply, ite_eq_right (by omega)]
          exact 𝔐.zero_mem
        have heq' : liftPrimeToExtRees I 𝔐 = maxExtRees := heq
        rw [← heq'] at hu_mem
        have hu1 := hu_mem (-1)
        change u.1.coeff (-1) ∈ 𝔐 at hu1
        rw [coe_extendedReesInvT, LaurentPolynomial.T_apply, ite_eq_left rfl] at hu1
        exact h𝔐_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔐 hu1 isUnit_one)
      let l_E : LTSeries (PrimeSpectrum E) :=
        (l.map liftMap hlift_strict).snoc ⟨maxExtRees, hmax_prime⟩ hlast_lt
      let E_max := Localization.AtPrime maxExtRees
      have hmax_ht : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim E_max := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height maxExtRees E_max]
        have hlen_E : ((d + 1 : ℕ) : WithBot ℕ∞) = (l_E.length : WithBot ℕ∞) := by
          have hlE : l_E.length = d + 1 := by
            change l.length + 1 = d + 1
            rw [hl_len_d]
          rw [hlE]
        rw [hlen_E]
        have hlast_eq : l_E.last = ⟨maxExtRees, hmax_prime⟩ := RelSeries.last_snoc _ _ _
        have h1 : (l_E.length : ℕ∞) ≤ maxExtRees.height := by
          have h2 : maxExtRees.height = Order.height (⟨maxExtRees, hmax_prime⟩ : PrimeSpectrum E) :=
            PrimeSpectrum.height_eq_orderHeight ⟨maxExtRees, hmax_prime⟩
          rw [h2, ← hlast_eq]
          exact Order.length_le_height_last
        exact WithBot.coe_le_coe.mpr h1
      have hu_max : algebraMap E E_max u ∈ IsLocalRing.maximalIdeal E_max := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        refine Ideal.mem_map_of_mem _ ?_
        change u.1.coeff 0 ∈ 𝔐
        rw [coe_extendedReesInvT, LaurentPolynomial.T_apply, ite_eq_right (by omega)]
        exact 𝔐.zero_mem
      have hdrop := IsLocalRing.ringKrullDim_le_quotient_span_singleton_add_one hu_max
      let Q_loc := E_max ⧸ Ideal.span {algebraMap E E_max u}
      let Q_ext := E ⧸ Ideal.span {u}
      let π_loc : E_max →+* Q_loc := Ideal.Quotient.mk (Ideal.span {algebraMap E E_max u})
      let φ_loc : Q_ext →+* Q_loc :=
        Ideal.Quotient.lift (Ideal.span {u}) (π_loc.comp (algebraMap E E_max))
          (fun a ha ↦ by
            rw [Ideal.mem_span_singleton] at ha
            rcases ha with ⟨c, rfl⟩
            simp only [RingHom.comp_apply, map_mul]
            rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), zero_mul])
      have hφ_strict : StrictMono (PrimeSpectrum.comap φ_loc) := by
        intro p q hpq
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
        refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
        let P_loc : Ideal E_max := p.asIdeal.comap π_loc
        let Q_loc_id : Ideal E_max := q.asIdeal.comap π_loc
        have hunder_eq : P_loc.under E = Q_loc_id.under E := by
          ext e
          have h1 : Ideal.Quotient.mk (Ideal.span {u}) e ∈ (PrimeSpectrum.comap φ_loc p).asIdeal ↔
              Ideal.Quotient.mk (Ideal.span {u}) e ∈ (PrimeSpectrum.comap φ_loc q).asIdeal := by
            rw [heq]
          exact h1
        have hPQ_eq : P_loc = Q_loc_id := by
          rw [← IsLocalization.map_under maxExtRees.primeCompl E_max P_loc,
            ← IsLocalization.map_under maxExtRees.primeCompl E_max Q_loc_id, hunder_eq]
        ext y
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        change z ∈ P_loc ↔ z ∈ Q_loc_id
        rw [hPQ_eq]
      have hQ_le : ringKrullDim Q_loc ≤ ringKrullDim Q_ext :=
        Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ_loc) hφ_strict
      have htot : ((d : WithBot ℕ∞) + 1) ≤ ringKrullDim Q_ext + 1 := by
        calc ((d : WithBot ℕ∞) + 1) = ((d + 1 : ℕ) : WithBot ℕ∞) := by simp [Nat.cast_add]
          _ ≤ ringKrullDim E_max := hmax_ht
          _ ≤ ringKrullDim Q_loc + 1 := hdrop
          _ ≤ ringKrullDim Q_ext + 1 := add_le_add_left hQ_le 1
      rw [hdim_R_d]
      cases hQ : ringKrullDim Q_ext with
      | bot =>
        rw [hQ] at htot
        simp at htot
      | coe e =>
        cases e with
        | top => exact le_top
        | coe m =>
          rw [hQ] at htot
          have hdm : d + 1 ≤ m + 1 := by exact_mod_cast htot
          exact_mod_cast Nat.le_of_succ_le_succ hdm

end AssociatedGradedDim

end Papers.arxiv_2401_02751
