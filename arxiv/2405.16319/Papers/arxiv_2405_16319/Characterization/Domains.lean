module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2405_16319.Caratheodory.MasterCert
import Papers.arxiv_2405_16319.HolomorphicDomains
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Domains of Convergence and Passage from Formal to Strong Shimorin Certificates

Domains of convergence, formal power-series reciprocals `s = (1 - t)⁻¹`, and passage from formal
Shimorin certificates and complete Carathéodory pairs to strong Shimorin certificates on maximal
domains of convergence (Section 6.1 of McCullough and Tsikalas, *"The complete Pick property for
pairs of kernels and Shimorin's factorization"*, `arXiv:2405.16319`), under standard Lean axioms.

## Main declarations
* `recipDiagCoeff`, `recipDiagCoeff_nonneg`, `recipDiagCoeff_pos`,
  `isFormalShimorinCertificate_recipDiagCoeff`, `diagUnitDomain_eq_diagConvDomain_recipDiagCoeff`,
  `diagSeriesKernel_recipDiagCoeff_eq_inv_one_sub`,
  `isNormalizedDiagHolomorphicKernelOn_inv_one_sub_diagSeriesKernel`.
* `formalQuotientCoeff`, `formalDefectCoeff`, `coeff_le_of_isFormalShimorinCertificate`,
  `formalQuotientCoeff_add_le_of_isFormalShimorinCertificate`,
  `formalDefectCoeff_le_of_isFormalShimorinCertificate`,
  `diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate`,
  `diagUnitDomain_subset_diagConvDomain_of_isFormalShimorinCertificate`,
  `domains_and_strongShimorinCertificate_of_isFormalShimorinCertificate`,
  `domains_and_strongShimorinCertificate_of_normalizedDiagHolomorphic`.
* `masterCert_domains_of_normalizedDiagHolomorphic`,
  `isNormalizedDiagHolomorphicKernelOn_masterCertKernel`,
  `masterCertDefect_holomorphic_and_factorization`,
  `domains_and_strongShimorinCertificate_of_isCompleteCaratheodoryPair`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Definition 6.1 (updatestrcertdef), Eq. (6.1) (e:ltg:1): `recipDiagCoeff`,
  `formalQuotientCoeff`, `formalDefectCoeff`, `diagUnitDomain_eq_diagConvDomain_recipDiagCoeff`,
  `diagUnitDomain_subset_diagConvDomain_of_isFormalShimorinCertificate`,
  `domains_and_strongShimorinCertificate_of_isFormalShimorinCertificate`,
  `domains_and_strongShimorinCertificate_of_normalizedDiagHolomorphic`.
* Corollary 6.3 (c:tlg): `masterCert_domains_of_normalizedDiagHolomorphic`,
  `isNormalizedDiagHolomorphicKernelOn_masterCertKernel`,
  `masterCertDefect_holomorphic_and_factorization`,
  `domains_and_strongShimorinCertificate_of_isCompleteCaratheodoryPair`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319
open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Formal Reciprocal Power Series and Sub-Unit Diagonal Domains -/
section ReciprocalPowerSeries
variable {g : ℕ}

/-- Formal reciprocal coefficient sequence `s_a` of `1 - t` associated with `tc : (Fin g → ℕ) → ℝ`,
defined recursively on `multiLen a` by `s_0 = 1` and `s_a = ∑_{0 < u ≤ a} tc u * s_{a - u}`. -/
def recipDiagCoeff (tc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) : ℝ :=
  if a = 0 then 1
  else ∑ u ∈ (multiBox a).attach, if hu : u.1 ≠ 0 then
    have : multiLen (a - u.1) < multiLen a := by
      have hle := mem_multiBox_iff.mp u.2
      have : 0 < multiLen u.1 := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu)
      have := multiLen_sub hle; have := multiLen_mono hle; omega
    tc u.1 * recipDiagCoeff tc (a - u.1) else 0
termination_by multiLen a

/-- The constant coefficient of `recipDiagCoeff tc` is `1`. -/
@[simp] theorem recipDiagCoeff_zero (tc : (Fin g → ℕ) → ℝ) : recipDiagCoeff tc 0 = 1 := by
  rw [recipDiagCoeff]; simp

/-- Recursive convolution formula for `recipDiagCoeff tc a` when `a ≠ 0`. -/
theorem recipDiagCoeff_ne_zero (tc : (Fin g → ℕ) → ℝ) {a : Fin g → ℕ} (ha : a ≠ 0) :
    recipDiagCoeff tc a = ∑ u ∈ multiBoxPos a, tc u * recipDiagCoeff tc (a - u) := by
  classical
  rw [recipDiagCoeff]; simp only [ha, ↓reduceIte]
  have hdite : (∑ u ∈ (multiBox a).attach,
      if hu : u.1 ≠ 0 then tc u.1 * recipDiagCoeff tc (a - u.1) else 0) =
      ∑ u ∈ (multiBox a).attach, if u.1 ≠ 0 then tc u.1 * recipDiagCoeff tc (a - u.1) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hdite, Finset.sum_attach (s := multiBox a)
    (f := fun u ↦ if u ≠ 0 then tc u * recipDiagCoeff tc (a - u) else 0),
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

/-- On every standard basis multi-index `Pi.single j 1`, `recipDiagCoeff tc` agrees with `tc`. -/
@[simp] theorem recipDiagCoeff_single (tc : (Fin g → ℕ) → ℝ) (j : Fin g) :
    recipDiagCoeff tc (Pi.single j 1) = tc (Pi.single j 1) := by
  let a : Fin g → ℕ := Pi.single j 1; have ha1 : multiLen a = 1 := multiLen_single j 1
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha1
  have hs : multiBoxPos a = {a} := by
    ext u; simp only [mem_multiBoxPos_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hle, hu0⟩ ↦ by_contra fun hua ↦ ?_, fun h ↦ ⟨h ▸ le_rfl, h ▸ ha0⟩⟩
    have := multiLen_lt_of_lt (lt_of_le_of_ne hle hua)
    have : 0 < multiLen u := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu0); omega
  rw [recipDiagCoeff_ne_zero tc ha0, hs, Finset.sum_singleton,
    show a - a = 0 from funext fun _ ↦ Nat.sub_self _, recipDiagCoeff_zero, mul_one]

/-- Nonnegativity of all formal reciprocal coefficients when `∀ a, 0 ≤ tc a`. -/
theorem recipDiagCoeff_nonneg {tc : (Fin g → ℕ) → ℝ} (ht_nn : ∀ a, 0 ≤ tc a) (a : Fin g → ℕ) :
    0 ≤ recipDiagCoeff tc a := by
  have hmain : ∀ n : ℕ, ∀ b : Fin g → ℕ, multiLen b = n → 0 ≤ recipDiagCoeff tc b := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro b hnb; by_cases hb0 : b = 0; exacts [by subst hb0; simp, by
      rw [recipDiagCoeff_ne_zero tc hb0]
      refine Finset.sum_nonneg fun u hu ↦ mul_nonneg (ht_nn u) ?_
      obtain ⟨hle, hu0⟩ := mem_multiBoxPos_iff.mp hu
      have : 0 < multiLen u := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu0)
      have := multiLen_sub hle; have := multiLen_mono hle
      exact ih (multiLen (b - u)) (by omega) (b - u) rfl]
  exact hmain (multiLen a) a rfl

/-- Strict positivity of `recipDiagCoeff tc` when `tc ≥ 0` and `∀ j, 0 < tc (Pi.single j 1)`. -/
theorem recipDiagCoeff_pos {tc : (Fin g → ℕ) → ℝ} (ht_nn : ∀ a, 0 ≤ tc a)
    (ht_pos : ∀ j : Fin g, 0 < tc (Pi.single j 1)) (a : Fin g → ℕ) : 0 < recipDiagCoeff tc a := by
  have hmain : ∀ n : ℕ, ∀ b : Fin g → ℕ, multiLen b = n → 0 < recipDiagCoeff tc b := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro b hnb; by_cases hb0 : b = 0; exacts [by subst hb0; simp, by
      obtain ⟨j, hj⟩ : ∃ j : Fin g, b j ≠ 0 := Function.ne_iff.mp hb0
      let u : Fin g → ℕ := Pi.single j 1
      have hu_le : u ≤ b := fun i ↦ by
        by_cases hij : i = j; exacts [by subst hij; simp only [u, Pi.single_eq_same]; omega,
          by simp [u, Pi.single_eq_of_ne hij]]
      have hu_ne : u ≠ 0 := fun h0 ↦ by have := congrFun h0 j; simp [u] at this
      have hlt : multiLen (b - u) < n := by
        have := multiLen_sub hu_le; have := multiLen_mono hu_le
        have : multiLen u = 1 := multiLen_single j 1; omega
      rw [recipDiagCoeff_ne_zero tc hb0]
      exact (mul_pos (ht_pos j) (ih (multiLen (b - u)) hlt (b - u) rfl)).trans_le
        (Finset.single_le_sum (fun v _ ↦ mul_nonneg (ht_nn v) (recipDiagCoeff_nonneg ht_nn _))
          (mem_multiBoxPos_iff.mpr ⟨hu_le, hu_ne⟩))]
  exact hmain (multiLen a) a rfl

/-- Formal Shimorin certificate property of `tc` for `(kc, recipDiagCoeff tc)`. -/
theorem isFormalShimorinCertificate_recipDiagCoeff {kc tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    (ht_nn : ∀ a, 0 ≤ tc a) (hk0 : kc 0 ≤ 1)
    (hk : ∀ a, a ≠ 0 → kc a ≤ ∑ u ∈ multiBoxPos a, tc u * kc (a - u)) :
    IsFormalShimorinCertificate kc (recipDiagCoeff tc) tc := by
  classical
  rw [isFormalShimorinCertificate_iff]
  refine ⟨ht0, ht_nn, fun a ↦ if a = 0 then 1 else 0,
    fun a ↦ if a = 0 then 1 - kc 0 else (∑ u ∈ multiBoxPos a, tc u * kc (a - u)) - kc a,
    fun a ↦ by dsimp only; split_ifs <;> norm_num,
    fun a ↦ by dsimp only; split_ifs with ha <;> [linarith; linarith [hk a ha]],
    by simp, by simp, fun a ha ↦ by simp [ha, recipDiagCoeff_ne_zero tc ha],
    fun a ha ↦ by simp [ha]⟩

/-- Comparison of diagonal convergence domains when `∀ a, |c a| ≤ |d a|`. -/
theorem diagConvDomain_mono {c d : (Fin g → ℕ) → ℝ} (hcd : ∀ a, |c a| ≤ |d a|) :
    Complex.diagConvDomain d ⊆ Complex.diagConvDomain c := by
  intro x hx; rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable] at hx ⊢
  rcases hx with ⟨r, hr, hsum⟩; exact ⟨r, hr, fun y hy ↦ Summable.of_nonneg_of_le
    (fun a ↦ mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
    (fun a ↦ mul_le_mul_of_nonneg_right (hcd a)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)) (hsum y hy)⟩

private lemma summable_diag_at_of_mem {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 ≤ c a) {x : Fin g → ℂ}
    (hx : x ∈ Complex.diagConvDomain c) :
    Summable fun a : Fin g → ℕ ↦ c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) := by
  obtain ⟨r, hr, hsum⟩ := (Set.ext_iff.mp
    (Complex.diagConvDomain_eq_setOf_exists_ball_summable c) x).mp hx
  exact (hsum x (mem_ball_self hr)).congr fun a ↦ by rw [abs_of_nonneg (hc a)]
private lemma diagSeriesKernel_diag_eq_ofReal {c : (Fin g → ℕ) → ℝ} (x : Fin g → ℂ) :
    Complex.diagSeriesKernel c x x =
      ((∑' a : Fin g → ℕ, c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) : ℝ) : ℂ) := by
  have hterm (a : Fin g → ℕ) : (c a : ℂ) * ∏ j : Fin g, (x j * starRingEnd ℂ (x j)) ^ a j =
      ((c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) : ℝ) : ℂ) := by
    push_cast; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
  rw [Complex.diagSeriesKernel_def]; simp only [hterm, ← Complex.ofReal_tsum]
private lemma prod_pow_sub_mul {M : Type*} [CommMonoid M] (x : Fin g → M) {a u : Fin g → ℕ}
    (hle : u ≤ a) :
    (∏ j : Fin g, x j ^ u j) * (∏ j : Fin g, x j ^ (a - u) j) = ∏ j : Fin g, x j ^ a j := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, Pi.sub_apply, Nat.add_sub_of_le (hle j)]
private lemma summable_recipDiagCoeff_mul_prod_of_tsum_lt_one {tc : (Fin g → ℕ) → ℝ}
    (ht_nn : ∀ a, 0 ≤ tc a) {r : Fin g → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hsum : Summable fun u : Fin g → ℕ ↦ tc u * ∏ j : Fin g, r j ^ u j)
    (hlt : (∑' u : Fin g → ℕ, tc u * ∏ j : Fin g, r j ^ u j) < 1) :
    Summable fun a : Fin g → ℕ ↦ recipDiagCoeff tc a * ∏ j : Fin g, r j ^ a j := by
  classical
  let A (u : Fin g → ℕ) : ℝ := tc u * ∏ j : Fin g, r j ^ u j
  let R (a : Fin g → ℕ) : ℝ := recipDiagCoeff tc a * ∏ j : Fin g, r j ^ a j
  have hA_nn (u) : 0 ≤ A u :=
    mul_nonneg (ht_nn u) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hr _) _)
  have hR_nn (a) : 0 ≤ R a :=
    mul_nonneg (recipDiagCoeff_nonneg ht_nn a) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j) _)
  have hR_rec {a : Fin g → ℕ} (ha : a ≠ 0) : R a = ∑ u ∈ multiBoxPos a, A u * R (a - u) := by
    simp only [R, A, recipDiagCoeff_ne_zero tc ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← prod_pow_sub_mul r (mem_multiBoxPos_iff.mp hu).1]; ring
  let L (n : ℕ) : Finset (Fin g → ℕ) := (multiBox fun _ ↦ n).filter fun a ↦ multiLen a ≤ n
  have hmem_L (n : ℕ) (a : Fin g → ℕ) : a ∈ L n ↔ multiLen a ≤ n := by
    simp only [L, Finset.mem_filter, mem_multiBox_iff, Pi.le_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (apply_le_multiLen a j).trans h, h⟩⟩
  let S : ℝ := ∑' u, A u; have h1S_pos : 0 < 1 - S := sub_pos.mpr hlt
  have hbd : ∀ n : ℕ, ∑ a ∈ L n, R a ≤ (1 - S)⁻¹ := by
    intro n; induction n with
    | zero =>
      rw [show L 0 = {0} by ext a; simp [hmem_L], Finset.sum_singleton, show R 0 = 1 by simp [R]]
      exact (one_le_inv₀ h1S_pos).mpr (sub_le_self 1 (tsum_nonneg hA_nn))
    | succ n ih =>
      rw [← Finset.add_sum_erase _ _ ((hmem_L (n + 1) 0).mpr (by simp)), show R 0 = 1 by simp [R]]
      have hstep : ∑ a ∈ (L (n + 1)).erase 0, R a ≤ (∑ u ∈ L (n + 1), A u) * ∑ b ∈ L n, R b := by
        rw [Finset.sum_congr rfl fun a ha ↦ hR_rec (Finset.mem_erase.mp ha).1,
          Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
        let φ : (a : Fin g → ℕ) × (Fin g → ℕ) → (Fin g → ℕ) × (Fin g → ℕ) :=
          fun p ↦ (p.2, p.1 - p.2)
        have hmap : ∀ p ∈ ((L (n + 1)).erase 0).sigma multiBoxPos, φ p ∈ L (n + 1) ×ˢ L n := by
          rintro ⟨a, u⟩ hp
          obtain ⟨⟨_, haL⟩, hua, hu0⟩ := by
            simpa [Finset.mem_sigma, Finset.mem_erase, mem_multiBoxPos_iff] using hp
          rw [hmem_L] at haL
          have : 0 < multiLen u := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu0)
          have hlen_u := multiLen_mono hua; have := multiLen_sub hua
          exact Finset.mem_product.mpr ⟨(hmem_L (n + 1) u).mpr (hlen_u.trans haL),
            (hmem_L n (a - u)).mpr (by omega)⟩
        have hinj : Set.InjOn φ (((L (n + 1)).erase 0).sigma multiBoxPos : Set _) := by
          rintro ⟨a₁, u₁⟩ hp₁ ⟨a₂, u₂⟩ hp₂ heq
          have hu_eq : u₁ = u₂ := congrArg Prod.fst heq; subst hu_eq
          have hsub_eq : a₁ - u₁ = a₂ - u₁ := congrArg Prod.snd heq
          have h1 := (mem_multiBoxPos_iff.mp (Finset.mem_sigma.mp hp₁).2).1
          have h2 := (mem_multiBoxPos_iff.mp (Finset.mem_sigma.mp hp₂).2).1
          refine Sigma.ext (funext fun j ↦ ?_) HEq.rfl
          have hj := congrFun hsub_eq j
          have h1j : u₁ j ≤ a₁ j := h1 j; have h2j : u₁ j ≤ a₂ j := h2 j
          simp only [Pi.sub_apply] at hj; change a₁ j = a₂ j; omega
        exact (Finset.sum_image (f := fun p : (Fin g → ℕ) × (Fin g → ℕ) ↦ A p.1 * R p.2)
          hinj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hmap p hp)
            fun p _ _ ↦ mul_nonneg (hA_nn p.1) (hR_nn p.2))
      have hprod_le : (∑ u ∈ L (n + 1), A u) * (∑ b ∈ L n, R b) ≤ S * (1 - S)⁻¹ :=
        mul_le_mul (hsum.sum_le_tsum (L (n + 1)) fun u _ ↦ hA_nn u) ih
          (Finset.sum_nonneg fun b _ ↦ hR_nn b) (tsum_nonneg hA_nn)
      have hid : 1 + S * (1 - S)⁻¹ = (1 - S)⁻¹ := by field_simp [h1S_pos.ne']; ring
      linarith
  refine summable_of_sum_le (c := (1 - S)⁻¹) hR_nn fun F ↦ (Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ (hmem_L (F.sup multiLen) a).mpr (Finset.le_sup (f := multiLen) ha))
    fun a _ _ ↦ hR_nn a).trans (hbd (F.sup multiLen))

private lemma tsum_mul_tsum_of_conv_eq {tc c r : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0) (hr0 : r 0 = 0)
    (hrec : ∀ a, a ≠ 0 → ∑ u ∈ multiBoxPos a, tc u * c (a - u) = r a) {ζ : Fin g → ℂ}
    (hB : Summable fun u : Fin g → ℕ ↦ ‖(tc u : ℂ) * ∏ j : Fin g, ζ j ^ u j‖)
    (hC : Summable fun v : Fin g → ℕ ↦ ‖(c v : ℂ) * ∏ j : Fin g, ζ j ^ v j‖) :
    (∑' u : Fin g → ℕ, (tc u : ℂ) * ∏ j : Fin g, ζ j ^ u j) *
      (∑' v : Fin g → ℕ, (c v : ℂ) * ∏ j : Fin g, ζ j ^ v j) =
      ∑' a : Fin g → ℕ, (r a : ℂ) * ∏ j : Fin g, ζ j ^ a j := by
  classical
  let f : (Fin g → ℕ) × (Fin g → ℕ) → ℂ := fun p ↦
    ((tc p.1 : ℂ) * ∏ j : Fin g, ζ j ^ p.1 j) * ((c p.2 : ℂ) * ∏ j : Fin g, ζ j ^ p.2 j)
  let e : (Σ a : Fin g → ℕ, multiBox a) ≃ (Fin g → ℕ) × (Fin g → ℕ) :=
    { toFun := fun x ↦ (x.2.1, x.1 - x.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, p.1, mem_multiBox_iff.mpr fun _ ↦ Nat.le_add_right _ _⟩
      left_inv := fun ⟨a, u, hu⟩ ↦ by
        have ha : u + (a - u) = a := funext fun j ↦ Nat.add_sub_of_le (mem_multiBox_iff.mp hu j)
        have haux : ∀ (b : Fin g → ℕ) (_ : b = a) (hb : u ∈ multiBox b),
            (⟨b, ⟨u, hb⟩⟩ : Σ x, multiBox x) = ⟨a, ⟨u, hu⟩⟩ := by rintro _ rfl _; rfl
        exact haux _ ha _
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext rfl (funext fun j ↦ Nat.add_sub_cancel_left (u j) (v j)) }
  have hprod : Summable f := summable_mul_of_summable_norm hB hC
  have hsig := (e.summable_iff.mpr hprod).tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
  rw [tsum_mul_tsum_of_summable_norm hB hC,
    show (∑' z, f z) = ∑' x, f (e x) from (e.tsum_eq f).symm,
    show (∑' x, f (e x)) = ∑' a, ∑' u : multiBox a, f (e ⟨a, u⟩) from hsig]
  refine tsum_congr fun a ↦ ?_; rw [tsum_fintype]
  change ∑ i : multiBox a, ((tc i.1 : ℂ) * ∏ j : Fin g, ζ j ^ i.1 j) *
    ((c (a - i.1) : ℂ) * ∏ j : Fin g, ζ j ^ (a - i.1) j) = _
  rw [Finset.sum_coe_sort (multiBox a) (fun u ↦
    ((tc u : ℂ) * ∏ j : Fin g, ζ j ^ u j) * ((c (a - u) : ℂ) * ∏ j : Fin g, ζ j ^ (a - u) j))]
  by_cases ha0 : a = 0
  · subst ha0; rw [show multiBox (0 : Fin g → ℕ) = {0} by
      ext u; simp only [mem_multiBox_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm h fun _ ↦ Nat.zero_le _, fun h ↦ h ▸ le_rfl⟩]; simp [ht0, hr0]
  · rw [← Finset.add_sum_erase _ _
        (show (0 : Fin g → ℕ) ∈ multiBox a from mem_multiBox_iff.mpr fun _ ↦ Nat.zero_le _),
      ht0, Complex.ofReal_zero, zero_mul, zero_mul, zero_add, ← multiBoxPos_def, ← hrec a ha0,
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Complex.ofReal_mul, ← prod_pow_sub_mul ζ (mem_multiBoxPos_iff.mp hu).1]; ring
private lemma one_sub_diagSeriesKernel_mul_recipDiagCoeff {tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    {z w : Fin g → ℂ} (hzt : z ∈ Complex.diagConvDomain tc) (hwt : w ∈ Complex.diagConvDomain tc)
    (hzs : z ∈ Complex.diagConvDomain (recipDiagCoeff tc))
    (hws : w ∈ Complex.diagConvDomain (recipDiagCoeff tc)) :
    (1 - Complex.diagSeriesKernel tc z w) *
      Complex.diagSeriesKernel (recipDiagCoeff tc) z w = 1 := by
  classical
  have hB := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzt hwt).norm
  have hR := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzs hws).norm
  have hprod := tsum_mul_tsum_of_conv_eq ht0 (r := fun a ↦ if a = 0 then 0 else recipDiagCoeff tc a)
    (by simp) (fun a ha ↦ by simp [ha, recipDiagCoeff_ne_zero tc ha]) hB hR
  have hsplit := hR.of_norm.tsum_eq_add_tsum_ite 0
  rw [show (∑' a : Fin g → ℕ, ((if a = 0 then 0 else recipDiagCoeff tc a : ℝ) : ℂ) *
      ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j) = ∑' a : Fin g → ℕ, if a = 0 then 0 else
        (recipDiagCoeff tc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j from
      tsum_congr fun a ↦ by split_ifs <;> simp] at hprod
  simp only [recipDiagCoeff_zero, Complex.ofReal_one, Finset.prod_const_one, mul_one,
    Pi.zero_apply, pow_zero, ← hprod] at hsplit
  rw [Complex.diagSeriesKernel_def, Complex.diagSeriesKernel_def]; linear_combination hsplit

/-- Domain equality `diagUnitDomain tc = Complex.diagConvDomain (recipDiagCoeff tc)`. -/
theorem diagUnitDomain_eq_diagConvDomain_recipDiagCoeff {tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    (ht_nn : ∀ a, 0 ≤ tc a) : diagUnitDomain tc = Complex.diagConvDomain (recipDiagCoeff tc) := by
  have hr_nn : ∀ a, 0 ≤ recipDiagCoeff tc a := recipDiagCoeff_nonneg ht_nn
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_diagUnitDomain ht_nn) x hx
    rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]; refine ⟨r, hr, fun y hy ↦ ?_⟩
    rcases mem_diagUnitDomain_iff.mp (hball hy) with ⟨hyD, hlt⟩
    have hsum_t : Summable fun u : Fin g → ℕ ↦ tc u * ∏ j : Fin g, (‖y j‖ ^ 2) ^ u j :=
      (summable_diag_at_of_mem ht_nn hyD).congr fun u ↦ by
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
    have hlt_t : (∑' u : Fin g → ℕ, tc u * ∏ j : Fin g, (‖y j‖ ^ 2) ^ u j) < 1 := by
      refine lt_of_eq_of_lt (tsum_congr fun u ↦ ?_).symm hlt
      split_ifs with hu
      · subst hu; simp [ht0]
      · congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
    refine (summable_recipDiagCoeff_mul_prod_of_tsum_lt_one ht_nn (fun _ ↦ sq_nonneg _)
      hsum_t hlt_t).congr fun a ↦ ?_
    rw [abs_of_nonneg (hr_nn a)]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
  · have hx_t : x ∈ Complex.diagConvDomain tc := diagConvDomain_mono (fun a ↦ by
      rw [abs_of_nonneg (ht_nn a), abs_of_nonneg (hr_nn a)]; by_cases ha : a = 0
      · subst ha; simp [ht0]
      · rw [recipDiagCoeff_ne_zero tc ha, show tc a = tc a * recipDiagCoeff tc (a - a) by
          rw [show a - a = 0 from funext fun _ ↦ Nat.sub_self _, recipDiagCoeff_zero, mul_one]]
        exact Finset.single_le_sum (fun u _ ↦ mul_nonneg (ht_nn u) (hr_nn _))
          (mem_multiBoxPos_iff.mpr ⟨le_rfl, ha⟩)) hx
    rw [mem_diagUnitDomain_iff]; refine ⟨hx_t, ?_⟩
    have hid := one_sub_diagSeriesKernel_mul_recipDiagCoeff ht0 hx_t hx_t hx hx
    rw [diagSeriesKernel_diag_eq_ofReal, diagSeriesKernel_diag_eq_ofReal] at hid
    have hid_r : (1 - ∑' u : Fin g → ℕ, tc u * ∏ j : Fin g, ‖x j‖ ^ (2 * u j)) *
        (∑' a : Fin g → ℕ, recipDiagCoeff tc a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j)) = 1 :=
      mod_cast hid
    have hSR_ge : 1 ≤ ∑' a : Fin g → ℕ, recipDiagCoeff tc a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j) := by
      simpa using (summable_diag_at_of_mem hr_nn hx).le_tsum 0 fun b _ ↦
        mul_nonneg (hr_nn b) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    have hite : (∑' u : Fin g → ℕ, if u = 0 then 0 else tc u * ∏ j : Fin g, ‖x j‖ ^ (2 * u j)) =
        ∑' u : Fin g → ℕ, tc u * ∏ j : Fin g, ‖x j‖ ^ (2 * u j) :=
      tsum_congr fun u ↦ by split_ifs with hu; exacts [by subst hu; simp [ht0], rfl]
    nlinarith

/-- On `diagUnitDomain tc × diagUnitDomain tc` (`tc 0 = 0`, `tc ≥ 0`), `diagSeriesKernel tc ≠ 1`. -/
theorem diagSeriesKernel_ne_one_of_mem_diagUnitDomain {tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    (ht_nn : ∀ a, 0 ≤ tc a) {z w : Fin g → ℂ} (hz : z ∈ diagUnitDomain tc)
    (hw : w ∈ diagUnitDomain tc) : Complex.diagSeriesKernel tc z w ≠ 1 := by
  have heq := diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn
  have hid := one_sub_diagSeriesKernel_mul_recipDiagCoeff ht0
    (diagUnitDomain_subset_diagConvDomain tc hz) (diagUnitDomain_subset_diagConvDomain tc hw)
    (heq ▸ hz) (heq ▸ hw)
  intro h1; rw [h1, sub_self, zero_mul] at hid; exact zero_ne_one hid

/-- Series identity `diagSeriesKernel (recipDiagCoeff tc) = (1 - diagSeriesKernel tc)⁻¹`. -/
theorem diagSeriesKernel_recipDiagCoeff_eq_inv_one_sub {tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    (ht_nn : ∀ a, 0 ≤ tc a) {z w : Fin g → ℂ} (hz : z ∈ diagUnitDomain tc)
    (hw : w ∈ diagUnitDomain tc) :
    Complex.diagSeriesKernel (recipDiagCoeff tc) z w = (1 - Complex.diagSeriesKernel tc z w)⁻¹ := by
  have heq := diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn
  have hid := one_sub_diagSeriesKernel_mul_recipDiagCoeff ht0
    (diagUnitDomain_subset_diagConvDomain tc hz) (diagUnitDomain_subset_diagConvDomain tc hw)
    (heq ▸ hz) (heq ▸ hw)
  have hne := sub_ne_zero.mpr (diagSeriesKernel_ne_one_of_mem_diagUnitDomain ht0 ht_nn hz hw).symm
  calc Complex.diagSeriesKernel (recipDiagCoeff tc) z w
      = (1 - Complex.diagSeriesKernel tc z w)⁻¹ * ((1 - Complex.diagSeriesKernel tc z w) *
          Complex.diagSeriesKernel (recipDiagCoeff tc) z w) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (1 - Complex.diagSeriesKernel tc z w)⁻¹ := by rw [hid, mul_one]

/-- Pointwise `HasSum` of the formal reciprocal series on `diagUnitDomain tc`. -/
theorem hasSum_recipDiagCoeff_of_mem_diagUnitDomain {tc : (Fin g → ℕ) → ℝ} (ht0 : tc 0 = 0)
    (ht_nn : ∀ a, 0 ≤ tc a) {z w : Fin g → ℂ} (hz : z ∈ diagUnitDomain tc)
    (hw : w ∈ diagUnitDomain tc) : HasSum (fun a : Fin g → ℕ ↦
      (recipDiagCoeff tc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j)
      ((1 - Complex.diagSeriesKernel tc z w)⁻¹) := by
  have heq := diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn
  rw [← diagSeriesKernel_recipDiagCoeff_eq_inv_one_sub ht0 ht_nn hz hw,
    Complex.diagSeriesKernel_def]
  exact (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (heq ▸ hz) (heq ▸ hw)).hasSum

/-- Normalized diagonal holomorphy of `(1 - diagSeriesKernel tc z w)⁻¹` on `diagUnitDomain tc`. -/
theorem isNormalizedDiagHolomorphicKernelOn_inv_one_sub_diagSeriesKernel {tc : (Fin g → ℕ) → ℝ}
    (ht0 : tc 0 = 0) (ht_nn : ∀ a, 0 ≤ tc a) (h0 : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain tc)
    (ht_pos : ∀ j : Fin g, 0 < tc (Pi.single j 1)) :
    IsNormalizedDiagHolomorphicKernelOn (diagUnitDomain tc)
      (fun z w ↦ (1 - Complex.diagSeriesKernel tc z w)⁻¹) (recipDiagCoeff tc) := by
  rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
  exact ⟨⟨isOpen_diagUnitDomain ht_nn, (isConnected_diagUnitDomain ht_nn h0).isPreconnected,
    zero_mem_diagUnitDomain h0, recipDiagCoeff_pos ht_nn ht_pos,
    (diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn).subset,
    fun z hz w hw ↦ (diagSeriesKernel_recipDiagCoeff_eq_inv_one_sub ht0 ht_nn hz hw).symm⟩,
    recipDiagCoeff_zero tc⟩
end ReciprocalPowerSeries

/-! ### 2. Domain Inclusions and Strong Shimorin Factorization from a Formal Certificate -/
section FormalToStrongDomains
variable {g : ℕ}

/-- Canonical formal quotient sequence `g = ℓ(1 - t)` associated with `(ℓc, tc)`. -/
def formalQuotientCoeff (ℓc tc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) : ℝ :=
  if a = 0 then ℓc 0 else ℓc a - ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u)
/-- Unfolding formula for `formalQuotientCoeff`. -/
theorem formalQuotientCoeff_def (ℓc tc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) :
    formalQuotientCoeff ℓc tc a =
      if a = 0 then ℓc 0 else ℓc a - ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u) := by rfl
/-- At `0`, `formalQuotientCoeff ℓc tc 0 = ℓc 0`. -/
@[simp] theorem formalQuotientCoeff_zero (ℓc tc : (Fin g → ℕ) → ℝ) :
    formalQuotientCoeff ℓc tc 0 = ℓc 0 := by simp [formalQuotientCoeff]
/-- For `a ≠ 0`, `formalQuotientCoeff ℓc tc a = ℓc a - ∑_{0 < u ≤ a} tc u * ℓc (a - u)`. -/
theorem formalQuotientCoeff_ne_zero (ℓc tc : (Fin g → ℕ) → ℝ) {a : Fin g → ℕ} (ha : a ≠ 0) :
    formalQuotientCoeff ℓc tc a = ℓc a - ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u) := by
  simp [formalQuotientCoeff, ha]

/-- Canonical formal defect sequence `h = 1 - k(1 - t)` associated with `(kc, tc)`. -/
def formalDefectCoeff (kc tc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) : ℝ :=
  if a = 0 then 1 - kc 0 else (∑ u ∈ multiBoxPos a, tc u * kc (a - u)) - kc a
/-- Unfolding formula for `formalDefectCoeff`. -/
theorem formalDefectCoeff_def (kc tc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) :
    formalDefectCoeff kc tc a =
      if a = 0 then 1 - kc 0 else (∑ u ∈ multiBoxPos a, tc u * kc (a - u)) - kc a := by rfl
/-- At `0`, `formalDefectCoeff kc tc 0 = 1 - kc 0`. -/
@[simp] theorem formalDefectCoeff_zero (kc tc : (Fin g → ℕ) → ℝ) :
    formalDefectCoeff kc tc 0 = 1 - kc 0 := by simp [formalDefectCoeff]
/-- For `a ≠ 0`, `formalDefectCoeff kc tc a = (∑_{0 < u ≤ a} tc u * kc (a - u)) - kc a`. -/
theorem formalDefectCoeff_ne_zero (kc tc : (Fin g → ℕ) → ℝ) {a : Fin g → ℕ} (ha : a ≠ 0) :
    formalDefectCoeff kc tc a = (∑ u ∈ multiBoxPos a, tc u * kc (a - u)) - kc a := by
  simp [formalDefectCoeff, ha]

/-- Coefficient domination `kc a ≤ ℓc a` under `kc 0 ≤ ℓc 0` and a formal certificate. -/
theorem coeff_le_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hk0_le : kc 0 ≤ ℓc 0) (hcert : IsFormalShimorinCertificate kc ℓc tc) (a : Fin g → ℕ) :
    kc a ≤ ℓc a := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨-, ht_nn, -, -, hℓ, hk⟩
  have hmain : ∀ n : ℕ, ∀ b : Fin g → ℕ, multiLen b = n → kc b ≤ ℓc b := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro b hnb; by_cases hb0 : b = 0; exacts [by subst hb0; exact hk0_le, by
      refine (hk b hb0).trans ((Finset.sum_le_sum fun u hu ↦ ?_).trans (hℓ b hb0))
      obtain ⟨hle, hu0⟩ := mem_multiBoxPos_iff.mp hu
      have : 0 < multiLen u := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu0)
      have := multiLen_sub hle; have := multiLen_mono hle
      exact mul_le_mul_of_nonneg_left (ih (multiLen (b - u)) (by omega) (b - u) rfl) (ht_nn u)]
  exact hmain (multiLen a) a rfl

/-- Nonnegativity of `formalQuotientCoeff ℓc tc` under `IsFormalShimorinCertificate kc ℓc tc`. -/
theorem formalQuotientCoeff_nonneg_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hcert : IsFormalShimorinCertificate kc ℓc tc) (a : Fin g → ℕ) :
    0 ≤ formalQuotientCoeff ℓc tc a := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨-, -, hℓ0, -, hℓ, -⟩
  by_cases ha : a = 0; exacts [by subst ha; simpa using hℓ0,
    by rw [formalQuotientCoeff_ne_zero ℓc tc ha]; linarith [hℓ a ha]]

/-- Nonnegativity of `formalDefectCoeff kc tc` under `IsFormalShimorinCertificate kc ℓc tc`. -/
theorem formalDefectCoeff_nonneg_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hcert : IsFormalShimorinCertificate kc ℓc tc) (a : Fin g → ℕ) :
    0 ≤ formalDefectCoeff kc tc a := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨-, -, -, hk0, -, hk⟩
  by_cases ha : a = 0; exacts [by subst ha; simp; linarith,
    by rw [formalDefectCoeff_ne_zero kc tc ha]; linarith [hk a ha]]

/-- Identity and bound `gc a + tc a = ℓc a - ∑_{0 < u < a} tc u * ℓc (a - u) ≤ ℓc a` (`a ≠ 0`). -/
theorem formalQuotientCoeff_add_le_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hℓ0 : ℓc 0 = 1) (hℓ_nn : ∀ b, 0 ≤ ℓc b) (hcert : IsFormalShimorinCertificate kc ℓc tc)
    {a : Fin g → ℕ} (ha : a ≠ 0) :
    formalQuotientCoeff ℓc tc a + tc a = ℓc a - ∑ u ∈ multiBoxProper a, tc u * ℓc (a - u) ∧
      formalQuotientCoeff ℓc tc a + tc a ≤ ℓc a := by
  classical
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨-, ht_nn, -, -, -, -⟩
  have herase : (multiBoxPos a).erase a = multiBoxProper a := by
    ext u; simp only [Finset.mem_erase, mem_multiBoxPos_iff, mem_multiBoxProper_iff]; tauto
  have hsplit : ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u) =
      tc a + ∑ u ∈ multiBoxProper a, tc u * ℓc (a - u) := by
    rw [← Finset.add_sum_erase _ _ (mem_multiBoxPos_iff.mpr ⟨le_rfl, ha⟩), herase,
      show a - a = 0 from funext fun _ ↦ Nat.sub_self _, hℓ0, mul_one]
  refine ⟨by rw [formalQuotientCoeff_ne_zero ℓc tc ha, hsplit]; ring, ?_⟩
  have hsum_nn : 0 ≤ ∑ u ∈ multiBoxProper a, tc u * ℓc (a - u) :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (ht_nn u) (hℓ_nn (a - u))
  linarith [formalQuotientCoeff_ne_zero ℓc tc ha]

/-- Upper bound `formalDefectCoeff kc tc a ≤ ℓc a` when `kc 0 = 1`, `ℓc 0 = 1`, and `kc ≥ 0`. -/
theorem formalDefectCoeff_le_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) (a : Fin g → ℕ) :
    formalDefectCoeff kc tc a ≤ ℓc a := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨-, ht_nn, -, -, hℓ, -⟩
  by_cases ha : a = 0
  · subst ha; rw [formalDefectCoeff_zero, hk0, sub_self, hℓ0]; exact zero_le_one
  rw [formalDefectCoeff_ne_zero kc tc ha]
  have hkle := coeff_le_of_isFormalShimorinCertificate (by linarith) hcert
  have := (Finset.sum_le_sum fun u _ ↦
    mul_le_mul_of_nonneg_left (hkle (a - u)) (ht_nn u)).trans (hℓ a ha)
  linarith [hk_nn a]

/-- Domain inclusions `Ω_ℓ ⊆ Ω_k`, `Ω_ℓ ⊆ Ω_t`, `Ω_ℓ ⊆ Ω_g`, and `Ω_ℓ ⊆ Ω_h`. -/
theorem diagConvDomain_subset_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b) (hℓ_nn : ∀ b, 0 ≤ ℓc b)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain kc ∧
      Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain tc ∧
      Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalQuotientCoeff ℓc tc) ∧
      Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalDefectCoeff kc tc) := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, ht_nn, -, -, -, -⟩
  have hg_nn := formalQuotientCoeff_nonneg_of_isFormalShimorinCertificate hcert
  refine ⟨diagConvDomain_mono fun a ↦ ?_, diagConvDomain_mono fun a ↦ ?_,
    diagConvDomain_mono fun a ↦ ?_, diagConvDomain_mono fun a ↦ ?_⟩
  · rw [abs_of_nonneg (hk_nn a), abs_of_nonneg (hℓ_nn a)]
    exact coeff_le_of_isFormalShimorinCertificate (by linarith) hcert a
  · rw [abs_of_nonneg (ht_nn a), abs_of_nonneg (hℓ_nn a)]
    by_cases ha : a = 0; exacts [by subst ha; rw [ht0, hℓ0]; exact zero_le_one, by linarith
      [(formalQuotientCoeff_add_le_of_isFormalShimorinCertificate hℓ0 hℓ_nn hcert ha).2, hg_nn a]]
  · rw [abs_of_nonneg (hg_nn a), abs_of_nonneg (hℓ_nn a)]
    by_cases ha : a = 0; exacts [by subst ha; simp, by linarith
      [(formalQuotientCoeff_add_le_of_isFormalShimorinCertificate hℓ0 hℓ_nn hcert ha).2, ht_nn a]]
  · rw [abs_of_nonneg (formalDefectCoeff_nonneg_of_isFormalShimorinCertificate hcert a),
      abs_of_nonneg (hℓ_nn a)]
    exact formalDefectCoeff_le_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hcert a

private lemma diagSeriesKernel_defect_eq {kc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1)
    (ht0 : tc 0 = 0) {z w : Fin g → ℂ} (hzk : z ∈ Complex.diagConvDomain kc)
    (hwk : w ∈ Complex.diagConvDomain kc) (hzt : z ∈ Complex.diagConvDomain tc)
    (hwt : w ∈ Complex.diagConvDomain tc)
    (hzh : z ∈ Complex.diagConvDomain (formalDefectCoeff kc tc))
    (hwh : w ∈ Complex.diagConvDomain (formalDefectCoeff kc tc)) :
    1 - Complex.diagSeriesKernel kc z w * (1 - Complex.diagSeriesKernel tc z w) =
      Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w := by
  classical
  have hB := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzt hwt).norm
  have hM := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzk hwk).norm
  have hH := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzh hwh).norm
  have hprod := tsum_mul_tsum_of_conv_eq ht0
    (r := fun a ↦ if a = 0 then 0 else kc a + formalDefectCoeff kc tc a) (by simp)
    (fun a ha ↦ by simp [ha, formalDefectCoeff_ne_zero kc tc ha]) hB hM
  have hsplit := (hM.of_norm.add hH.of_norm).tsum_eq_add_tsum_ite 0
  have hite : (∑' a : Fin g → ℕ, ((if a = 0 then 0 else kc a + formalDefectCoeff kc tc a : ℝ) : ℂ) *
      ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j) =
      ∑' a : Fin g → ℕ, if a = 0 then 0 else
        (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j +
          (formalDefectCoeff kc tc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j :=
    tsum_congr fun a ↦ by split_ifs <;> [simp; (push_cast; ring)]
  rw [hite] at hprod; rw [← hprod, hM.of_norm.tsum_add hH.of_norm] at hsplit
  simp only [hk0, formalDefectCoeff_zero, sub_self, Complex.ofReal_one, Complex.ofReal_zero,
    Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_zero] at hsplit
  rw [Complex.diagSeriesKernel_def, Complex.diagSeriesKernel_def, Complex.diagSeriesKernel_def]
  linear_combination -hsplit

/-- Pointwise series factorizations `ℓ(1 - t) = g` and `1 - k(1 - t) = h` on `Ω_ℓ`. -/
theorem diagSeriesKernel_mul_one_sub_eq_of_isFormalShimorinCertificate {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b) (hℓ_nn : ∀ b, 0 ≤ ℓc b)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) {z w : Fin g → ℂ}
    (hz : z ∈ Complex.diagConvDomain ℓc) (hw : w ∈ Complex.diagConvDomain ℓc) :
    Complex.diagSeriesKernel ℓc z w * (1 - Complex.diagSeriesKernel tc z w) =
        Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z w ∧
      1 - Complex.diagSeriesKernel kc z w * (1 - Complex.diagSeriesKernel tc z w) =
        Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w := by
  rcases diagConvDomain_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert with
    ⟨hsub_k, hsub_t, hsub_g, hsub_h⟩
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, -, -, -, -, -⟩
  refine ⟨?_, diagSeriesKernel_defect_eq hk0 ht0 (hsub_k hz) (hsub_k hw) (hsub_t hz) (hsub_t hw)
    (hsub_h hz) (hsub_h hw)⟩
  have hB := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hsub_t hz) (hsub_t hw)).norm
  have hL := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hz hw).norm
  have hG := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hsub_g hz) (hsub_g hw)).norm
  have hprod := tsum_mul_tsum_of_conv_eq ht0 (r := fun a ↦ ℓc a - formalQuotientCoeff ℓc tc a)
    (by simp) (fun a ha ↦ by rw [formalQuotientCoeff_ne_zero ℓc tc ha]; ring) hB hL
  have hsub : (∑' a : Fin g → ℕ, ((ℓc a - formalQuotientCoeff ℓc tc a : ℝ) : ℂ) *
      ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j) =
      (∑' a : Fin g → ℕ, (ℓc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j) -
        ∑' a : Fin g → ℕ,
          (formalQuotientCoeff ℓc tc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j := by
    rw [← hL.of_norm.tsum_sub hG.of_norm]; exact tsum_congr fun a ↦ by push_cast; ring
  rw [hsub] at hprod; rw [Complex.diagSeriesKernel_def, Complex.diagSeriesKernel_def,
    Complex.diagSeriesKernel_def]; linear_combination -hprod

/-- Inclusion `Ω_ℓ ⊆ diagUnitDomain tc` under a formal Shimorin certificate. -/
theorem diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate
    {kc ℓc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b)
    (hℓ_nn : ∀ b, 0 ≤ ℓc b) (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    Complex.diagConvDomain ℓc ⊆ diagUnitDomain tc := by
  intro z hz; rcases diagConvDomain_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert
    with ⟨-, hsub_t, hsub_g, -⟩
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, -, -, -, -, -⟩
  rw [mem_diagUnitDomain_iff]; refine ⟨hsub_t hz, ?_⟩
  have hfac := (diagSeriesKernel_mul_one_sub_eq_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn
    hcert hz hz).1
  rw [diagSeriesKernel_diag_eq_ofReal, diagSeriesKernel_diag_eq_ofReal,
    diagSeriesKernel_diag_eq_ofReal] at hfac
  have hfac_r : (∑' a : Fin g → ℕ, ℓc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) *
      (1 - ∑' a : Fin g → ℕ, tc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) =
      ∑' a : Fin g → ℕ, formalQuotientCoeff ℓc tc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) :=
    mod_cast hfac
  have hℓ_ge : 1 ≤ ∑' a : Fin g → ℕ, ℓc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) := by
    simpa [hℓ0] using (summable_diag_at_of_mem hℓ_nn hz).le_tsum 0 fun b _ ↦
      mul_nonneg (hℓ_nn b) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hg_ge : 1 ≤ ∑' a : Fin g → ℕ,
      formalQuotientCoeff ℓc tc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) := by
    simpa [hℓ0] using (summable_diag_at_of_mem
      (formalQuotientCoeff_nonneg_of_isFormalShimorinCertificate hcert) (hsub_g hz)).le_tsum 0
      fun b _ ↦ mul_nonneg (formalQuotientCoeff_nonneg_of_isFormalShimorinCertificate hcert b)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hite_eq : (∑' a : Fin g → ℕ, if a = 0 then 0 else tc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) =
      ∑' a : Fin g → ℕ, tc a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j) :=
    tsum_congr fun a ↦ by split_ifs with ha; exacts [by subst ha; simp [ht0], rfl]
  nlinarith

/-- Strong Shimorin certificate property of `(1 - diagSeriesKernel tc)⁻¹` on any `U ⊆ Ω_ℓ`. -/
theorem isStrongShimorinCertificate_inv_one_sub_on_subset_of_isFormalShimorinCertificate
    {kc ℓc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b)
    (hℓ_nn : ∀ b, 0 ≤ ℓc b) (hcert : IsFormalShimorinCertificate kc ℓc tc) {U : Set (Fin g → ℂ)}
    (hU : U ⊆ Complex.diagConvDomain ℓc) :
    IsStrongShimorinCertificate (fun z w : U ↦ Complex.diagSeriesKernel kc z.1 w.1)
      (fun z w : U ↦ Complex.diagSeriesKernel ℓc z.1 w.1)
      (fun z w : U ↦ (1 - Complex.diagSeriesKernel tc z.1 w.1)⁻¹) ∧
    (∀ z ∈ U, ∀ w ∈ U, Complex.diagSeriesKernel ℓc z w =
      Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z w *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹) ∧
    (∀ z ∈ U, ∀ w ∈ U, Complex.diagSeriesKernel kc z w =
      (1 - Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w) *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹) := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, ht_nn, -, -, -, -⟩
  rcases diagConvDomain_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert with
    ⟨-, -, hsub_g, hsub_h⟩
  have hU_unit := hU.trans
    (diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert)
  have hne {z w : Fin g → ℂ} (hz : z ∈ U) (hw : w ∈ U) : 1 - Complex.diagSeriesKernel tc z w ≠ 0 :=
    sub_ne_zero.mpr
      (diagSeriesKernel_ne_one_of_mem_diagUnitDomain ht0 ht_nn (hU_unit hz) (hU_unit hw)).symm
  have hfac_ℓ : ∀ z ∈ U, ∀ w ∈ U, Complex.diagSeriesKernel ℓc z w =
      Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z w *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹ := fun z hz w hw ↦ by
    rw [← (diagSeriesKernel_mul_one_sub_eq_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert
      (hU hz) (hU hw)).1, mul_assoc, mul_inv_cancel₀ (hne hz hw), mul_one]
  have hfac_k : ∀ z ∈ U, ∀ w ∈ U, Complex.diagSeriesKernel kc z w =
      (1 - Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w) *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹ := fun z hz w hw ↦ by
    have h1 := (diagSeriesKernel_mul_one_sub_eq_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn
      hcert (hU hz) (hU hw)).2
    rw [show 1 - Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w =
      Complex.diagSeriesKernel kc z w * (1 - Complex.diagSeriesKernel tc z w) by
        linear_combination h1, mul_assoc, mul_inv_cancel₀ (hne hz hw), mul_one]
  exact ⟨isStrongShimorinCertificate_iff.mpr
    ⟨isCompletePickKernel_inv_one_sub_diagSeriesKernel ht0 ht_nn hU_unit,
      ⟨fun z w ↦ Complex.diagSeriesKernel (formalDefectCoeff kc tc) z.1 w.1,
        ((Complex.isHolomorphicKernelOn_diagSeriesKernel
          (formalDefectCoeff_nonneg_of_isFormalShimorinCertificate hcert)).mono
          (hU.trans hsub_h)).posSemidef, fun z w ↦ hfac_k z.1 z.2 w.1 w.2⟩,
      ⟨fun z w ↦ Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z.1 w.1,
        ((Complex.isHolomorphicKernelOn_diagSeriesKernel
          (formalQuotientCoeff_nonneg_of_isFormalShimorinCertificate hcert)).mono
          (hU.trans hsub_g)).posSemidef, fun z w ↦ by rw [hfac_ℓ z.1 z.2 w.1 w.2, mul_comm]⟩⟩,
    hfac_ℓ, hfac_k⟩

/-- Strong Shimorin certificate property of `(1 - diagSeriesKernel tc)⁻¹` on `Ω_ℓ`. -/
theorem isStrongShimorinCertificate_inv_one_sub_of_isFormalShimorinCertificate
    {kc ℓc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ b, 0 ≤ kc b)
    (hℓ_nn : ∀ b, 0 ≤ ℓc b) (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    IsStrongShimorinCertificate
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel kc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel ℓc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ (1 - Complex.diagSeriesKernel tc z.1 w.1)⁻¹) :=
  (isStrongShimorinCertificate_inv_one_sub_on_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn
    hℓ_nn hcert Subset.rfl).1

private lemma differentiableOn_adjoint_apply_one_star {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Δ : Set (Fin g → ℂ)} (hΔ_open : IsOpen Δ)
    {Ψ : (Fin g → ℂ) → (E →L[ℂ] ℂ)} (hΨ : DifferentiableOn ℂ Ψ Δ) :
    DifferentiableOn ℂ (fun w : Fin g → ℂ ↦ (Ψ (star w)).adjoint 1) (star '' Δ) := by
  rintro w₀ ⟨z₀, hz₀, rfl⟩
  have hfderiv := (hΨ.differentiableAt (hΔ_open.mem_nhds hz₀)).hasFDerivAt
  let f' : (Fin g → ℂ) →L[ℂ] (E →L[ℂ] ℂ) := fderiv ℂ Ψ z₀
  have hnorm_adj_one (T : E →L[ℂ] ℂ) : ‖T.adjoint 1‖ ≤ ‖T‖ := by
    simpa [ContinuousLinearMap.adjoint.norm_map] using T.adjoint.le_opNorm (1 : ℂ)
  let g_lin : (Fin g → ℂ) →ₗ[ℂ] E :=
    { toFun := fun h ↦ (f' (star h)).adjoint 1, map_add' := fun _ _ ↦ by simp [star_add]
      map_smul' := fun c h ↦ by simp only [RingHom.id_apply, star_smul, map_smulₛₗ f',
        map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)), starRingEnd_apply, star_star,
        smul_apply] }
  let g' : (Fin g → ℂ) →L[ℂ] E := g_lin.mkContinuous ‖f'‖ fun h ↦
    (hnorm_adj_one _).trans ((f'.le_opNorm (star h)).trans_eq (by rw [norm_star]))
  have hg_fderiv : HasFDerivAt (fun w : Fin g → ℂ ↦ (Ψ (star w)).adjoint 1) g' (star z₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfderiv ⊢; intro c hc
    refine ((continuous_star.continuousAt (x := (0 : Fin g → ℂ))).tendsto.eventually
      (by simpa only [star_zero] using hfderiv hc)).mono fun h hh ↦ ?_
    have hdiff : (Ψ (star (star z₀ + h))).adjoint 1 - (Ψ (star (star z₀))).adjoint 1 - g' h =
        (Ψ (z₀ + star h) - Ψ z₀ - f' (star h)).adjoint 1 := by
      change (Ψ (star (star z₀ + h))).adjoint 1 - (Ψ (star (star z₀))).adjoint 1 -
        (f' (star h)).adjoint 1 = _
      rw [star_add, star_star z₀, map_sub, map_sub, sub_apply, sub_apply]
    rw [hdiff]; exact (hnorm_adj_one _).trans (hh.trans_eq (by rw [norm_star]))
  exact hg_fderiv.differentiableAt.differentiableWithinAt
private lemma innerSL_comp_adjoint_eq_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (u v : E) :
    innerSL ℂ u ∘L (innerSL ℂ v).adjoint = ⟪u, v⟫_ℂ • ContinuousLinearMap.id ℂ ℂ := by
  have hadj_one : (innerSL ℂ v).adjoint 1 = v := ext_inner_left ℂ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, innerSL_apply_apply, RCLike.inner_apply, one_mul,
      inner_conj_symm]
  apply ContinuousLinearMap.ext; intro c
  change (innerSL ℂ u) ((innerSL ℂ v).adjoint c) = ⟪u, v⟫_ℂ * c
  conv_lhs => rw [show c = c • (1 : ℂ) by simp, map_smul, hadj_one, map_smul, innerSL_apply_apply]
  simp [mul_comm]
private lemma isOpen_star_image {U : Set (Fin g → ℂ)} (hU : IsOpen U) : IsOpen (star '' U) := by
  rw [show star '' U = star ⁻¹' U by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (star_star y).symm ▸ hy, fun hx ↦ ⟨star x, hx, star_star x⟩⟩]
  exact hU.preimage continuous_star

/-- Key domain inclusion `diagUnitDomain tc ⊆ Complex.diagConvDomain kc`. -/
theorem diagUnitDomain_subset_diagConvDomain_of_isFormalShimorinCertificate
    {kc ℓc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_nn : ∀ a, 0 ≤ ℓc a) (h0k : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain kc)
    (h0ℓ : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain ℓc)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    diagUnitDomain tc ⊆ Complex.diagConvDomain kc := by
  classical
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, ht_nn, -, -, -, -⟩
  rcases diagConvDomain_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert with
    ⟨hsub_k, hsub_t, -, hsub_h⟩
  let Ωℓ : Set (Fin g → ℂ) := Complex.diagConvDomain ℓc; let Δ := diagUnitDomain tc
  have hΩℓ_Δ :=
    diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert
  have hΔ_open : IsOpen Δ := isOpen_diagUnitDomain ht_nn
  have hΔ_conn := (isConnected_diagUnitDomain ht_nn (hsub_t h0ℓ)).isPreconnected
  let s_ker : (Fin g → ℂ) → (Fin g → ℂ) → ℂ := Complex.diagSeriesKernel (recipDiagCoeff tc)
  have hs_holo : Complex.IsHolomorphicKernelOn Δ s_ker := by
    simpa only [Δ, s_ker, diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn] using
      Complex.isHolomorphicKernelOn_diagSeriesKernel (recipDiagCoeff_nonneg ht_nn)
  have hs_eq_inv {z w : Fin g → ℂ} (hz : z ∈ Δ) (hw : w ∈ Δ) :
      s_ker z w = (1 - Complex.diagSeriesKernel tc z w)⁻¹ :=
    diagSeriesKernel_recipDiagCoeff_eq_inv_one_sub ht0 ht_nn hz hw
  have hs_diag : ∀ z ∈ Δ, s_ker z z ≠ 0 := fun z hz ↦ hs_eq_inv hz hz ▸ inv_ne_zero
    (sub_ne_zero.mpr (diagSeriesKernel_ne_one_of_mem_diagUnitDomain ht0 ht_nn hz hz).symm)
  let hc := formalDefectCoeff kc tc; let h_ker : Ωℓ → Ωℓ → ℂ := fun z w ↦
    Complex.diagSeriesKernel hc z.1 w.1
  have hh_psd : Matrix.PosSemidef h_ker := ((Complex.isHolomorphicKernelOn_diagSeriesKernel
    (formalDefectCoeff_nonneg_of_isFormalShimorinCertificate hcert)).mono hsub_h).posSemidef
  let E := hh_psd.KolmogorovSpace
  let Φ : Ωℓ → (E →L[ℂ] ℂ) := fun z ↦ innerSL ℂ (hh_psd.kolmogorovFeature z)
  have hΦ_comp (z w : Ωℓ) : Φ z ∘L (Φ w).adjoint = h_ker z w • ContinuousLinearMap.id ℂ ℂ := by
    dsimp only [Φ]; rw [innerSL_comp_adjoint_eq_smul_id, Matrix.PosSemidef.inner_kolmogorovFeature]
  have hk_fac := (isStrongShimorinCertificate_inv_one_sub_on_subset_of_isFormalShimorinCertificate
    hk0 hℓ0 hk_nn hℓ_nn hcert Subset.rfl).2.2
  have hΦ_psd : (Matrix.of fun z w : Ωℓ ↦ s_ker z.1 w.1 • ContinuousLinearMap.id ℂ ℂ -
      s_ker z.1 w.1 • (Φ z ∘L (Φ w).adjoint)).PosSemidef := by
    have hmat_eq : (Matrix.of fun z w : Ωℓ ↦ s_ker z.1 w.1 • ContinuousLinearMap.id ℂ ℂ -
        s_ker z.1 w.1 • (Φ z ∘L (Φ w).adjoint)) = Matrix.of fun z w : Ωℓ ↦
          Complex.diagSeriesKernel kc z.1 w.1 • ContinuousLinearMap.id ℂ ℂ := by
      ext z w; simp only [Matrix.of_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        hΦ_comp z w, hk_fac z.1 z.2 w.1 w.2, hs_eq_inv (hΩℓ_Δ z.2) (hΩℓ_Δ w.2), h_ker, hc,
        smul_eq_mul]; ring
    exact hmat_eq ▸ Complex.posSemidef_smul_id_of_posSemidef
      (((Complex.isHolomorphicKernelOn_diagSeriesKernel hk_nn).mono hsub_k).posSemidef)
  obtain ⟨ΦExt, ⟨hΦExt_ag, hΦExt_psd⟩, -⟩ :=
    existsUnique_multiplier_extension_of_isHolomorphicKernelOn hΔ_open hΔ_conn
      (Complex.isOpen_diagConvDomain ℓc) ⟨0, h0ℓ⟩ hΩℓ_Δ hs_holo hs_diag hs_holo hΦ_psd
  let Ψ : (Fin g → ℂ) → (E →L[ℂ] ℂ) := fun z ↦ if hz : z ∈ Δ then ΦExt ⟨z, hz⟩ else 0
  have hΨ_diff : DifferentiableOn ℂ Ψ Δ :=
    Complex.differentiableOn_of_posSemidef_multiplier hΔ_open hs_holo hs_diag hs_holo hΦExt_psd
      fun x ↦ by simp [Ψ, x.2]
  let kExt : (Fin g → ℂ) → (Fin g → ℂ) → ℂ := fun z w ↦ (1 - (Ψ z ∘L (Ψ w).adjoint) 1) * s_ker z w
  have hkExt_psd : Matrix.PosSemidef (fun z w : Δ ↦ kExt z.1 w.1) := by
    rw [← RKHS.posSemidef_positiveDefiniteKernelOperator_iff']
    have hop_eq : TauCeti.positiveDefiniteKernelOperator (fun z w : Δ ↦ kExt z.1 w.1) =
        Matrix.of fun z w : Δ ↦ s_ker z.1 w.1 • ContinuousLinearMap.id ℂ ℂ -
          s_ker z.1 w.1 • (ΦExt z ∘L (ΦExt w).adjoint) := by
      ext z w; simp only [TauCeti.positiveDefiniteKernelOperator_apply, Matrix.of_apply, sub_apply,
        smul_apply, ContinuousLinearMap.id_apply, kExt, Ψ, z.2, w.2, ↓reduceDIte, smul_eq_mul]; ring
    exact hop_eq ▸ hΦExt_psd
  have h1 : DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ Ψ p.1) (Δ ×ˢ (star '' Δ)) :=
    hΨ_diff.comp differentiable_fst.differentiableOn fun p hp ↦ hp.1
  have h2 : DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ (Ψ (star p.2)).adjoint 1)
      (Δ ×ˢ (star '' Δ)) := (differentiableOn_adjoint_apply_one_star hΔ_open hΨ_diff).comp
        differentiable_snd.differentiableOn fun p hp ↦ hp.2
  have hkExt_diff : DifferentiableOn ℂ
      (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ kExt p.1 (star p.2)) (Δ ×ˢ (star '' Δ)) :=
    ((differentiableOn_const (1 : ℂ)).sub (h1.clm_apply h2)).mul
      (((Complex.isHolomorphicKernelOn_def Δ s_ker).mp hs_holo).2)
  refine subset_diagConvDomain_of_eqOn_holomorphic hk_nn h0k hΔ_open hΔ_conn (hΩℓ_Δ h0ℓ)
    ((Complex.isHolomorphicKernelOn_def Δ kExt).mpr ⟨hkExt_psd, hkExt_diff⟩) ?_
  let U : Set (Fin g → ℂ) := Δ ∩ Complex.diagConvDomain kc
  have hU_open : IsOpen U := hΔ_open.inter (Complex.isOpen_diagConvDomain kc)
  have h0U : (0 : Fin g → ℂ) ∈ U := ⟨hΩℓ_Δ h0ℓ, h0k⟩
  have hU_conn : IsPreconnected U := (((isCompleteReinhardt_diagUnitDomain ht_nn).inter
    (Complex.isCompleteReinhardt_diagConvDomain kc)).isConnected ⟨0, h0U⟩).isPreconnected
  have hprod_open : IsOpen (U ×ˢ (star '' U)) := hU_open.prod (isOpen_star_image hU_open)
  have han₁ := (hkExt_diff.mono (Set.prod_mono inter_subset_left
    (Set.image_mono inter_subset_left))).analyticOnNhd_of_finiteDimensional hprod_open
  have han₂ := ((((Complex.isHolomorphicKernelOn_def _ _).mp
    (Complex.isHolomorphicKernelOn_diagSeriesKernel hk_nn)).2).mono (Set.prod_mono
      inter_subset_right (Set.image_mono inter_subset_right))).analyticOnNhd_of_finiteDimensional
      hprod_open
  have hev : (fun p : (Fin g → ℂ) × (Fin g → ℂ) ↦ kExt p.1 (star p.2)) =ᶠ[𝓝 (0, 0)]
      fun p ↦ Complex.diagSeriesKernel kc p.1 (star p.2) := by
    have hΩℓ_open := Complex.isOpen_diagConvDomain ℓc
    filter_upwards [(hΩℓ_open.prod (isOpen_star_image hΩℓ_open)).mem_nhds
      ⟨h0ℓ, ⟨0, h0ℓ, by simp⟩⟩] with p ⟨hp1, w, hw, hp2⟩
    have hΨ1 : Ψ p.1 = Φ ⟨p.1, hp1⟩ := by
      dsimp only [Ψ]; split_ifs with h
      · exact hΦExt_ag ⟨p.1, hp1⟩
      · exact (h (hΩℓ_Δ hp1)).elim
    have hΨ2 : Ψ w = Φ ⟨w, hw⟩ := by
      dsimp only [Ψ]; split_ifs with h
      · exact hΦExt_ag ⟨w, hw⟩
      · exact (h (hΩℓ_Δ hw)).elim
    dsimp only [kExt]; rw [show star p.2 = w by rw [← hp2, star_star], hΨ1, hΨ2,
      hΦ_comp ⟨p.1, hp1⟩ ⟨w, hw⟩]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, h_ker, hc,
      hs_eq_inv (hΩℓ_Δ hp1) (hΩℓ_Δ hw)]; exact (hk_fac p.1 hp1 w hw).symm
  have heqOn := han₁.eqOn_of_preconnected_of_eventuallyEq han₂
    (hU_conn.prod (hU_conn.image _ continuous_star.continuousOn)) ⟨h0U, ⟨0, h0U, by simp⟩⟩ hev
  intro z hz w hw
  simpa only [star_star] using heqOn (show (z, star w) ∈ U ×ˢ (star '' U) from ⟨hz, ⟨w, hw, rfl⟩⟩)

/-- Full domain and strong-certificate package (Proposition 6.2 (l:tlg), Eq. (6.1) (e:ltg:1)). -/
theorem domains_and_strongShimorinCertificate_of_isFormalShimorinCertificate
    {kc ℓc tc : (Fin g → ℕ) → ℝ} (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_nn : ∀ a, 0 ≤ ℓc a) (h0k : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain kc)
    (h0ℓ : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain ℓc)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    (∀ a, kc a ≤ ℓc a) ∧ (∀ a, a ≠ 0 → formalQuotientCoeff ℓc tc a + tc a ≤ ℓc a) ∧
    (∀ a, formalDefectCoeff kc tc a ≤ ℓc a) ∧ Complex.diagConvDomain ℓc ⊆ diagUnitDomain tc ∧
    diagUnitDomain tc = Complex.diagConvDomain (recipDiagCoeff tc) ∧
    diagUnitDomain tc ⊆ Complex.diagConvDomain kc ∧
    Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalQuotientCoeff ℓc tc) ∧
    Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalDefectCoeff kc tc) ∧
    IsStrongShimorinCertificate
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel kc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel ℓc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ (1 - Complex.diagSeriesKernel tc z.1 w.1)⁻¹) ∧
    (∀ z ∈ Complex.diagConvDomain ℓc, ∀ w ∈ Complex.diagConvDomain ℓc,
      Complex.diagSeriesKernel ℓc z w = Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z w *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹ ∧
      Complex.diagSeriesKernel kc z w =
        (1 - Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w) *
          (1 - Complex.diagSeriesKernel tc z w)⁻¹) := by
  rcases isFormalShimorinCertificate_iff_le.mp hcert with ⟨ht0, ht_nn, -, -, -, -⟩
  rcases diagConvDomain_subset_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert with
    ⟨-, -, hsub_g, hsub_h⟩
  rcases isStrongShimorinCertificate_inv_one_sub_on_subset_of_isFormalShimorinCertificate hk0 hℓ0
    hk_nn hℓ_nn hcert Subset.rfl with ⟨hstr, hfac_ℓ, hfac_k⟩
  exact ⟨coeff_le_of_isFormalShimorinCertificate (by linarith) hcert,
    fun a ha ↦ (formalQuotientCoeff_add_le_of_isFormalShimorinCertificate hℓ0 hℓ_nn hcert ha).2,
    formalDefectCoeff_le_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hcert,
    diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn hcert,
    diagUnitDomain_eq_diagConvDomain_recipDiagCoeff ht0 ht_nn,
    diagUnitDomain_subset_diagConvDomain_of_isFormalShimorinCertificate hk0 hℓ0 hk_nn hℓ_nn h0k
      h0ℓ hcert, hsub_g, hsub_h, hstr, fun z hz w hw ↦ ⟨hfac_ℓ z hz w hw, hfac_k z hz w hw⟩⟩

/-- Ergonomic specialization of Proposition 6.2 (l:tlg) to normalized diagonal holomorphic
kernels. -/
theorem domains_and_strongShimorinCertificate_of_normalizedDiagHolomorphic
    {Ω₁ Ω₂ : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc tc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω₁ k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω₂ ℓ ℓc)
    (hcert : IsFormalShimorinCertificate kc ℓc tc) :
    Complex.diagConvDomain ℓc ⊆ diagUnitDomain tc ∧
    diagUnitDomain tc = Complex.diagConvDomain (recipDiagCoeff tc) ∧
    diagUnitDomain tc ⊆ Complex.diagConvDomain kc ∧
    Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalQuotientCoeff ℓc tc) ∧
    Complex.diagConvDomain ℓc ⊆ Complex.diagConvDomain (formalDefectCoeff kc tc) ∧
    IsStrongShimorinCertificate
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel kc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel ℓc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ (1 - Complex.diagSeriesKernel tc z.1 w.1)⁻¹) ∧
    (∀ z ∈ Complex.diagConvDomain ℓc, ∀ w ∈ Complex.diagConvDomain ℓc,
      Complex.diagSeriesKernel ℓc z w = Complex.diagSeriesKernel (formalQuotientCoeff ℓc tc) z w *
        (1 - Complex.diagSeriesKernel tc z w)⁻¹ ∧
      Complex.diagSeriesKernel kc z w =
        (1 - Complex.diagSeriesKernel (formalDefectCoeff kc tc) z w) *
          (1 - Complex.diagSeriesKernel tc z w)⁻¹) :=
  (domains_and_strongShimorinCertificate_of_isFormalShimorinCertificate hk.coeff_zero
    hℓ.coeff_zero (fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le)
    (fun a ↦ (hℓ.isDiagHolomorphicKernelOn.coeff_pos a).le)
    (hk.isDiagHolomorphicKernelOn.subset_diagConvDomain hk.isDiagHolomorphicKernelOn.zero_mem)
    (hℓ.isDiagHolomorphicKernelOn.subset_diagConvDomain hℓ.isDiagHolomorphicKernelOn.zero_mem)
    hcert).2.2.2
end FormalToStrongDomains

/-! ### 3. Master Certificate Domain Chain and Complete Carathéodory Corollary -/
section MasterCertificateCorollary
variable {g : ℕ}

/-- Domain chain `Ω_s = Ω_ϑ^1 ⊆ Ω_k ⊆ Ω_ϑ` for `ϑ := masterCertCoeff kc`. -/
theorem masterCert_domains_of_normalizedDiagHolomorphic {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) :
    Complex.diagConvDomain (recipDiagCoeff (masterCertCoeff kc)) =
        diagUnitDomain (masterCertCoeff kc) ∧
      diagUnitDomain (masterCertCoeff kc) ⊆ Complex.diagConvDomain kc ∧
      Complex.diagConvDomain kc ⊆ Complex.diagConvDomain (masterCertCoeff kc) := by
  let ϑ := masterCertCoeff kc; have hϑ0 : ϑ 0 = 0 := masterCertCoeff_zero kc
  have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le
  have hϑ_nn : ∀ a, 0 ≤ ϑ a := masterCertCoeff_nonneg' hk_nn
  have h0k :=
    hk.isDiagHolomorphicKernelOn.subset_diagConvDomain hk.isDiagHolomorphicKernelOn.zero_mem
  have hk_sub_ϑ : Complex.diagConvDomain kc ⊆ Complex.diagConvDomain ϑ := diagConvDomain_mono
    fun a ↦ by
      rw [abs_of_nonneg (hϑ_nn a), abs_of_nonneg (hk_nn a)]
      exact masterCertCoeff_le hk_nn a
  have heq_s := diagUnitDomain_eq_diagConvDomain_recipDiagCoeff hϑ0 hϑ_nn
  exact ⟨heq_s.symm, diagUnitDomain_subset_diagConvDomain_of_isFormalShimorinCertificate
    hk.coeff_zero (recipDiagCoeff_zero ϑ) hk_nn (recipDiagCoeff_nonneg hϑ_nn) h0k
    (heq_s ▸ zero_mem_diagUnitDomain (hk_sub_ϑ h0k))
    (isFormalShimorinCertificate_recipDiagCoeff hϑ0 hϑ_nn hk.coeff_zero.le fun a ha ↦
      le_sum_masterCertCoeff_mul hk_nn hk.coeff_zero ha), hk_sub_ϑ⟩

/-- `masterCertKernel kc` is a normalized diagonal holomorphic kernel on `diagUnitDomain ϑ`. -/
theorem isNormalizedDiagHolomorphicKernelOn_masterCertKernel {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) :
    IsNormalizedDiagHolomorphicKernelOn (diagUnitDomain (masterCertCoeff kc))
      (masterCertKernel kc) (recipDiagCoeff (masterCertCoeff kc)) :=
  (funext₂ fun z w ↦ (masterCertKernel_def kc z w).symm) ▸
    isNormalizedDiagHolomorphicKernelOn_inv_one_sub_diagSeriesKernel (masterCertCoeff_zero kc)
      (masterCertCoeff_nonneg' fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le)
      ((masterCert_domains_of_normalizedDiagHolomorphic hk).2.2
        (hk.isDiagHolomorphicKernelOn.subset_diagConvDomain hk.isDiagHolomorphicKernelOn.zero_mem))
      fun j ↦ by rw [masterCertCoeff_single]; exact hk.isDiagHolomorphicKernelOn.coeff_pos _

/-- Holomorphic positivity and Shimorin factorization `k = (1 - h) * masterCertKernel kc` of the
master defect kernel `h = 1 - k(1 - ϑ)` on `diagUnitDomain ϑ`. -/
theorem masterCertDefect_holomorphic_and_factorization {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) :
    formalDefectCoeff kc (masterCertCoeff kc) 0 = 0 ∧
    (∀ a, 0 ≤ formalDefectCoeff kc (masterCertCoeff kc) a) ∧
    diagUnitDomain (masterCertCoeff kc) ⊆
      Complex.diagConvDomain (formalDefectCoeff kc (masterCertCoeff kc)) ∧
    (∀ z ∈ diagUnitDomain (masterCertCoeff kc), ∀ w ∈ diagUnitDomain (masterCertCoeff kc),
      1 - Complex.diagSeriesKernel kc z w *
        (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w) =
        Complex.diagSeriesKernel (formalDefectCoeff kc (masterCertCoeff kc)) z w) ∧
    Complex.IsHolomorphicKernelOn (diagUnitDomain (masterCertCoeff kc)) (fun z w ↦
      1 - Complex.diagSeriesKernel kc z w *
        (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w)) ∧
    Matrix.PosSemidef (fun z w : diagUnitDomain (masterCertCoeff kc) ↦
      1 - Complex.diagSeriesKernel kc z.1 w.1 *
        (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z.1 w.1)) ∧
    (∀ z ∈ diagUnitDomain (masterCertCoeff kc), ∀ w ∈ diagUnitDomain (masterCertCoeff kc),
      Complex.diagSeriesKernel kc z w = (1 - (1 - Complex.diagSeriesKernel kc z w *
        (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w))) * masterCertKernel kc z w) := by
  let ϑ := masterCertCoeff kc; let hc := formalDefectCoeff kc ϑ
  let h : (Fin g → ℂ) → (Fin g → ℂ) → ℂ := fun z w ↦
    1 - Complex.diagSeriesKernel kc z w * (1 - Complex.diagSeriesKernel ϑ z w)
  have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le
  have hϑ0 : ϑ 0 = 0 := masterCertCoeff_zero kc; have hϑ_nn := masterCertCoeff_nonneg' hk_nn
  have hcert_ks := isFormalShimorinCertificate_recipDiagCoeff hϑ0 hϑ_nn hk.coeff_zero.le fun a ha ↦
    le_sum_masterCertCoeff_mul hk_nn hk.coeff_zero ha
  have hhc_nn := formalDefectCoeff_nonneg_of_isFormalShimorinCertificate hcert_ks
  rcases masterCert_domains_of_normalizedDiagHolomorphic hk with ⟨heq_s, hunit_sub_k, -⟩
  have hunit_sub_hc : diagUnitDomain ϑ ⊆ Complex.diagConvDomain hc :=
    heq_s.symm.subset.trans (diagConvDomain_subset_of_isFormalShimorinCertificate hk.coeff_zero
      (recipDiagCoeff_zero ϑ) hk_nn (recipDiagCoeff_nonneg hϑ_nn) hcert_ks).2.2.2
  have hh_eq : ∀ z ∈ diagUnitDomain ϑ, ∀ w ∈ diagUnitDomain ϑ,
      h z w = Complex.diagSeriesKernel hc z w := fun z hz w hw ↦
    diagSeriesKernel_defect_eq hk.coeff_zero hϑ0 (hunit_sub_k hz) (hunit_sub_k hw)
      (diagUnitDomain_subset_diagConvDomain ϑ hz) (diagUnitDomain_subset_diagConvDomain ϑ hw)
      (hunit_sub_hc hz) (hunit_sub_hc hw)
  have hdiag_holo := (Complex.isHolomorphicKernelOn_diagSeriesKernel hhc_nn).mono hunit_sub_hc
  have hh_holo : Complex.IsHolomorphicKernelOn (diagUnitDomain ϑ) h := by
    rw [Complex.isHolomorphicKernelOn_def] at hdiag_holo ⊢
    refine ⟨(show (fun x y : diagUnitDomain ϑ ↦ h x.1 y.1) =
        fun x y : diagUnitDomain ϑ ↦ Complex.diagSeriesKernel hc x.1 y.1 by
          ext x y; exact hh_eq x.1 x.2 y.1 y.2) ▸ hdiag_holo.1,
      hdiag_holo.2.congr fun ⟨z, w⟩ ⟨hz, u, hu, hwu⟩ ↦ ?_⟩
    subst hwu; simpa only [star_star] using hh_eq z hz u hu
  refine ⟨by simp [hk.coeff_zero], hhc_nn, hunit_sub_hc, hh_eq, hh_holo, hh_holo.posSemidef,
    fun z hz w hw ↦ ?_⟩
  rw [masterCertKernel_apply, show 1 - (1 - Complex.diagSeriesKernel kc z w *
    (1 - Complex.diagSeriesKernel ϑ z w)) =
    Complex.diagSeriesKernel kc z w * (1 - Complex.diagSeriesKernel ϑ z w) by ring, mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr
      (diagSeriesKernel_ne_one_of_mem_diagUnitDomain hϑ0 hϑ_nn hz hw).symm), mul_one]

/-- Complete Carathéodory pairs satisfy `Ω ⊆ Ω_ℓ ⊆ Ω_ϑ^1` and admit `masterCertKernel kc` as a
strong Shimorin certificate on both `Ω_ℓ` and `Ω`. -/
theorem domains_and_strongShimorinCertificate_of_isCompleteCaratheodoryPair
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hCC : IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc) :
    Ω ⊆ Complex.diagConvDomain ℓc ∧
    Complex.diagConvDomain ℓc ⊆ diagUnitDomain (masterCertCoeff kc) ∧
    IsStrongShimorinCertificate
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel kc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ Complex.diagSeriesKernel ℓc z.1 w.1)
      (fun z w : Complex.diagConvDomain ℓc ↦ masterCertKernel kc z.1 w.1) ∧
    IsStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z w : Ω ↦ masterCertKernel kc z.1 w.1) := by
  have hΩ_sub := hℓ.isDiagHolomorphicKernelOn.subset_diagConvDomain
  have hcert :=
    (isCompleteCaratheodoryPair_iff_isFormalShimorinCertificate_masterCertCoeff hk hℓ).mp hCC
  have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le
  have hℓ_nn : ∀ a, 0 ≤ ℓc a := fun a ↦ (hℓ.isDiagHolomorphicKernelOn.coeff_pos a).le
  have hk_eq : (fun z w : Ω ↦ k z.1 w.1) = fun z w : Ω ↦ Complex.diagSeriesKernel kc z.1 w.1 :=
    funext₂ fun z w ↦ hk.isDiagHolomorphicKernelOn.eq_diagSeriesKernel z.2 w.2
  have hℓ_eq : (fun z w : Ω ↦ ℓ z.1 w.1) = fun z w : Ω ↦ Complex.diagSeriesKernel ℓc z.1 w.1 :=
    funext₂ fun z w ↦ hℓ.isDiagHolomorphicKernelOn.eq_diagSeriesKernel z.2 w.2
  refine ⟨hΩ_sub, diagConvDomain_subset_diagUnitDomain_of_isFormalShimorinCertificate hk.coeff_zero
    hℓ.coeff_zero hk_nn hℓ_nn hcert, ?_, hk_eq.symm ▸ hℓ_eq.symm ▸ ?_⟩
  · simpa only [masterCertKernel_apply] using
      isStrongShimorinCertificate_inv_one_sub_of_isFormalShimorinCertificate hk.coeff_zero
        hℓ.coeff_zero hk_nn hℓ_nn hcert
  · simpa only [masterCertKernel_apply] using
      (isStrongShimorinCertificate_inv_one_sub_on_subset_of_isFormalShimorinCertificate
        hk.coeff_zero hℓ.coeff_zero hk_nn hℓ_nn hcert hΩ_sub).1
end MasterCertificateCorollary
end Papers.arxiv_2405_16319
