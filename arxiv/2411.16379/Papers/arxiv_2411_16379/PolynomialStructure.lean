module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.PolynomialModule

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Self-Duality, $\Lambda(2) \cong V_2(2) \cong V_1(2) \oplus V_0(2)$, and Structure of $V_p(p^r)$

Formalization of Section 3 (`\label{sec:structureV}`, lines 311--319) of Parker--van Beek:
self-duality of $V_n(p^r)$ for $0 \le n < p$, the trace isomorphism transferring field duals to
$\mathbb{F}_p$-duals, the decomposition $\Lambda(2) \cong V_2(2) \cong V_1(2) \oplus V_0(2)$, and
the submodule/quotient structure $U \le V_p(p^r)$ with $U \cong V_1(p^r)$ and
$V_p(p^r) / U \cong V_{p-2}(p^r)$ over $\mathbb{F}_p\mathrm{SL}_2(p^r)$.

## Main declarations

- `Papers.arxiv_2411_16379.dualRestrictScalarsIso`: field-trace isomorphism
  $(\rho^*)_{\mathbb{F}_p} \cong (\rho_{\mathbb{F}_p})^*$.
- `Papers.arxiv_2411_16379.polyRep_self_dual`,
  `Papers.arxiv_2411_16379.polyRepFp_self_dual`: self-duality of $V_n(p^r)$ for $0 \le n < p$.
- `Papers.arxiv_2411_16379.polyRepFp_two_two_iso_prod`,
  `Papers.arxiv_2411_16379.lambdaRep_two_iso_polyRep_two`:
  $\Lambda(2) \cong V_2(2) \cong V_1(2) \oplus V_0(2)$.
- `Papers.arxiv_2411_16379.polyPowSubmodule`,
  `Papers.arxiv_2411_16379.polyPowSubmodule_le_comap`,
  `Papers.arxiv_2411_16379.finrank_polyPowSubmodule`,
  `Papers.arxiv_2411_16379.polyPowSubmodule_iso_polyRep_one`,
  `Papers.arxiv_2411_16379.polyQuotient_iso_polyRep`, and
  `Papers.arxiv_2411_16379.polyQuotientFp_iso_polyRepFp`: the submodule $U = \langle x^p, y^p
  \rangle \le V_p(p^r)$ and quotient $V_p(p^r)/U \cong V_{p-2}(p^r)$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 3 (`\label{sec:structureV}`,
  lines 311--319).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

noncomputable section

section StructureAndDuality

/-- Transferring the dual of an $\mathbb{F}_{p^r} G$-representation along the field trace
$\mathrm{Tr}_{\mathbb{F}_{p^r}/\mathbb{F}_p}$ identifies
$(\rho^*)_{\mathbb{F}_p} \cong (\rho_{\mathbb{F}_p})^*$. -/
theorem dualRestrictScalarsIso {p r : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
    [AddCommGroup V] [Module (GaloisField p r) V] [FiniteDimensional (GaloisField p r) V]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) (GaloisField p r) V]
    (ρ : Representation (GaloisField p r) G V) :
    IsoRep (ρ.dual.restrictScalars (ZMod p)) (ρ.restrictScalars (ZMod p)).dual := by
  let tr : GaloisField p r →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) (GaloisField p r)
  let f : Module.Dual (GaloisField p r) V →ₗ[ZMod p] Module.Dual (ZMod p) V :=
    { toFun := fun φ ↦ tr.comp (φ.restrictScalars (ZMod p))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun c φ ↦ by ext v; simp [LinearMap.smul_apply, smul_eq_mul, map_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro φ hφ; by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
    obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) (GaloisField p r) (1 : ZMod p)
    have hfv := LinearMap.congr_fun hφ ((a * (φ v)⁻¹) • v)
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      LinearMap.coe_restrictScalars, Function.comp_apply, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hv, mul_one, LinearMap.zero_apply] at hfv
    exact one_ne_zero (ha.symm.trans hfv)
  have : Module.Finite (ZMod p) V := Module.Finite.trans (GaloisField p r) V
  have : Module.Finite (ZMod p) (Module.Dual (GaloisField p r) V) :=
    Module.Finite.trans (GaloisField p r) (Module.Dual (GaloisField p r) V)
  have hfin : Module.finrank (ZMod p) (Module.Dual (GaloisField p r) V) =
      Module.finrank (ZMod p) (Module.Dual (ZMod p) V) := by
    rw [← Module.finrank_mul_finrank (ZMod p) (GaloisField p r)
        (Module.Dual (GaloisField p r) V),
      Subspace.dual_finrank_eq, Module.finrank_mul_finrank (ZMod p) (GaloisField p r) V,
      Subspace.dual_finrank_eq]
  rw [isoRep_iff]
  refine ⟨LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩, fun g φ ↦ ?_⟩
  ext v; simp [f, Representation.restrictScalars_apply, Representation.dual_apply,
    Module.Dual.transpose_apply]; rfl

private lemma choose_ne_zero_of_lt_prime {p r n j : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hj : j ≤ n) : (Nat.choose n j : GaloisField p r) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]; intro hdvd
  have hpfac : p ∣ Nat.factorial n :=
    Nat.choose_mul_factorial_mul_factorial hj ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact absurd (hp.out.dvd_factorial.mp hpfac) (by omega)

private def polyDualMap (p r n : ℕ) [Fact p.Prime] :
    PolySpace p r n →ₗ[GaloisField p r] Module.Dual (GaloisField p r) (PolySpace p r n) :=
  LinearMap.mk₂ (GaloisField p r)
    (fun u v ↦ ∑ j : Fin (n + 1),
      (-1 : GaloisField p r) ^ j.1 * (Nat.choose n j.1 : GaloisField p r)⁻¹ *
        (polyMonomialBasis p r n).repr u j * (polyMonomialBasis p r n).repr v ⟨n - j.1, by omega⟩)
    (fun _ _ _ ↦ by
      simp only [map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma polyDualMap_monomial (p r n : ℕ) [Fact p.Prime] (j k : Fin (n + 1)) :
    polyDualMap p r n (polyMonomial p r n j) (polyMonomial p r n k) =
      if j.1 + k.1 = n then (-1 : GaloisField p r) ^ j.1 * (Nat.choose n j.1 : GaloisField p r)⁻¹
      else 0 := by
  simp only [polyDualMap, LinearMap.mk₂_apply, ← polyMonomialBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    have hj := j.isLt; have hk := k.isLt
    have hkj : k = ⟨n - j.1, by omega⟩ ↔ j.1 + k.1 = n := by simp only [Fin.ext_iff]; omega
    by_cases h : j.1 + k.1 = n
    · simp [hkj.mpr h, show j.1 + (n - j.1) = n by omega]
    · simp [mt hkj.mp h, h]
  · intro b _ hb; simp [hb.symm]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma polyDualMap_bilin_eq {p r n : ℕ} [Fact p.Prime]
    {f₁ f₂ g₁ g₂ : PolySpace p r n →ₗ[GaloisField p r] PolySpace p r n}
    (h : ∀ j k : Fin (n + 1),
      polyDualMap p r n (f₁ (polyMonomial p r n j)) (f₂ (polyMonomial p r n k)) =
      polyDualMap p r n (g₁ (polyMonomial p r n j)) (g₂ (polyMonomial p r n k)))
    (u v : PolySpace p r n) :
    polyDualMap p r n (f₁ u) (f₂ v) = polyDualMap p r n (g₁ u) (g₂ v) := by
  rw [polySpace_sum_repr p r n u, polySpace_sum_repr p r n v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j k]

private lemma polyDualMap_sl2S (p r n : ℕ) [Fact p.Prime] (u v : PolySpace p r n) :
    polyDualMap p r n (polyRep p r n (sl2S p r) u) (polyRep p r n (sl2S p r) v) =
      polyDualMap p r n u v := by
  refine polyDualMap_bilin_eq (f₁ := polyRep p r n (sl2S p r)) (f₂ := polyRep p r n (sl2S p r))
    (g₁ := LinearMap.id) (g₂ := LinearMap.id) (fun j k ↦ ?_) u v
  simp only [LinearMap.id_apply, polyRep_sl2S_monomial, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  rw [polyDualMap_monomial, polyDualMap_monomial]
  have hj := j.isLt; have hk := k.isLt
  have hiff : (n - j.1) + (n - k.1) = n ↔ j.1 + k.1 = n := by omega
  by_cases h : j.1 + k.1 = n
  · have hsq : (-1 : GaloisField p r) ^ k.1 * (-1 : GaloisField p r) ^ k.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hnj : n - j.1 = k.1 := by omega
    simp only [hiff.mpr h, h, ↓reduceIte]
    have hch : Nat.choose n k.1 = Nat.choose n j.1 := by
      rw [← hnj, Nat.choose_symm (show j.1 ≤ n by omega)]
    rw [hnj, hch]
    calc (-1 : GaloisField p r) ^ k.1 *
          ((-1 : GaloisField p r) ^ j.1 *
            ((-1 : GaloisField p r) ^ k.1 * (Nat.choose n j.1 : GaloisField p r)⁻¹))
      _ = (-1 : GaloisField p r) ^ j.1 *
            ((-1 : GaloisField p r) ^ k.1 * (-1 : GaloisField p r) ^ k.1) *
            (Nat.choose n j.1 : GaloisField p r)⁻¹ := by ring
      _ = (-1 : GaloisField p r) ^ j.1 * (Nat.choose n j.1 : GaloisField p r)⁻¹ := by
          rw [hsq, mul_one]
  · simp only [mt hiff.mp h, h, ↓reduceIte, mul_zero]

private lemma polyDualMap_sl2L_adj (p r n : ℕ) [Fact p.Prime] (hn : n < p) (t : GaloisField p r)
    (j k : Fin (n + 1)) :
    polyDualMap p r n (polyRep p r n (sl2L p r t) (polyMonomial p r n j))
        (polyMonomial p r n k) =
      polyDualMap p r n (polyMonomial p r n j)
        (polyRep p r n (sl2L p r (-t)) (polyMonomial p r n k)) := by
  have hj := j.isLt; have hk := k.isLt
  simp only [polyRep_sl2L_monomial, neg_neg, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp_rw [polyDualMap_monomial]
  rw [Finset.sum_eq_single ⟨n - k.1, by omega⟩, Finset.sum_eq_single ⟨n - j.1, by omega⟩]
  · simp only [show n - k.1 + k.1 = n by omega, show j.1 + (n - j.1) = n by omega, ↓reduceIte]
    by_cases hsum : n ≤ j.1 + k.1
    · have hne1 := choose_ne_zero_of_lt_prime (r := r) hn (show k.1 ≤ n by omega)
      have hne2 := choose_ne_zero_of_lt_prime (r := r) hn (show j.1 ≤ n by omega)
      have hexp : j.1 - (n - k.1) = k.1 - (n - j.1) := by omega
      have hpow1 : (-1 : GaloisField p r) ^ (j.1 - (n - k.1)) *
          (-1 : GaloisField p r) ^ (n - k.1) = (-1 : GaloisField p r) ^ j.1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hnat : j.1.choose (n - k.1) * n.choose j.1 = k.1.choose (n - j.1) * n.choose k.1 := by
        rw [mul_comm (j.1.choose _), Nat.choose_mul (by omega), Nat.choose_symm (by omega),
          show n - (n - k.1) = k.1 by omega, show j.1 - (n - k.1) = k.1 - (n - j.1) by omega,
          Nat.choose_symm (by omega), mul_comm (n.choose k.1)]
      have hch : (j.1.choose (n - k.1) : GaloisField p r) *
            (n.choose (n - k.1) : GaloisField p r)⁻¹ =
          (k.1.choose (n - j.1) : GaloisField p r) * (n.choose j.1 : GaloisField p r)⁻¹ := by
        rw [Nat.choose_symm (show k.1 ≤ n by omega), ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_eq_div_iff hne1 hne2]
        simpa only [← Nat.cast_mul] using congrArg (Nat.cast (R := GaloisField p r)) hnat
      rw [neg_eq_neg_one_mul t, mul_pow, hexp]
      calc (j.1.choose (n - k.1) : GaloisField p r) *
            ((-1) ^ (k.1 - (n - j.1)) * t ^ (k.1 - (n - j.1))) *
            ((-1) ^ (n - k.1) * (n.choose (n - k.1) : GaloisField p r)⁻¹)
        _ = (j.1.choose (n - k.1) : GaloisField p r) *
              (n.choose (n - k.1) : GaloisField p r)⁻¹ *
              ((-1) ^ (j.1 - (n - k.1)) * (-1) ^ (n - k.1)) * t ^ (k.1 - (n - j.1)) := by
            rw [hexp]; ring
        _ = (k.1.choose (n - j.1) : GaloisField p r) * t ^ (k.1 - (n - j.1)) *
              ((-1) ^ j.1 * (n.choose j.1 : GaloisField p r)⁻¹) := by rw [hpow1, hch]; ring
    · simp [Nat.choose_eq_zero_of_lt (show j.1 < n - k.1 by omega),
        Nat.choose_eq_zero_of_lt (show k.1 < n - j.1 by omega)]
  · intro b _ hb; simp [show j.1 + b.1 ≠ n from fun h ↦ hb (Fin.ext (by dsimp; omega))]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · intro a _ ha; simp [show a.1 + k.1 ≠ n from fun h ↦ ha (Fin.ext (by dsimp; omega))]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma polyDualMap_invariant (p r n : ℕ) [Fact p.Prime] (hn : n < p) (g : SL2 p r)
    (u v : PolySpace p r n) :
    polyDualMap p r n (polyRep p r n g u) (polyRep p r n g v) = polyDualMap p r n u v := by
  refine sl2_gen_induction p r
    (fun g' ↦ ∀ u v, polyDualMap p r n (polyRep p r n g' u) (polyRep p r n g' v) =
      polyDualMap p r n u v)
    (polyDualMap_sl2S p r n) (fun t ↦ ?_)
    (fun A B' hA hB u v ↦ by rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hA, hB]) g u v
  have hadj := polyDualMap_bilin_eq
    (f₁ := polyRep p r n (sl2L p r t)) (f₂ := LinearMap.id)
    (g₁ := LinearMap.id) (g₂ := polyRep p r n (sl2L p r (-t)))
    (polyDualMap_sl2L_adj p r n hn t)
  intro u v
  simp only [LinearMap.id_apply] at hadj
  rw [hadj u (polyRep p r n (sl2L p r t) v), ← mul_apply_eq_comp, ← map_mul, ← sl2L_inv,
    inv_mul_cancel, map_one, one_apply_eq_self]

/-- Self-duality of $V_n(p^r)$ as an $\mathbb{F}_{p^r} \mathrm{SL}_2(p^r)$-module for
$0 \le n < p$ (`LiftingRepresentations.tex`, line 311). -/
theorem polyRep_self_dual (p r n : ℕ) [Fact p.Prime] (hn : n < p) :
    IsoRep (polyRep p r n) (polyRep p r n).dual := by
  let B := polyMonomialBasis p r n; let Φ := polyDualMap p r n
  let Ψ : Module.Dual (GaloisField p r) (PolySpace p r n) →ₗ[GaloisField p r]
      PolySpace p r n :=
    { toFun := fun ψ ↦ ∑ j : Fin (n + 1),
        (((-1 : GaloisField p r) ^ j.1 * (Nat.choose n j.1 : GaloisField p r)) *
          ψ (B ⟨n - j.1, by omega⟩)) • B j
      map_add' := fun _ _ ↦ by
        simp only [LinearMap.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring }
  have hleft : Ψ.comp Φ = LinearMap.id := by
    apply B.ext; intro k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Φ, B, polyMonomialBasis_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [polyDualMap_monomial]]
    rw [Finset.sum_eq_single k]
    · have hk := k.isLt; have hne := choose_ne_zero_of_lt_prime (r := r) hn (Nat.lt_succ_iff.mp hk)
      have hpow : (-1 : GaloisField p r) ^ k.1 * (-1 : GaloisField p r) ^ k.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [show k.1 + (n - k.1) = n by omega, ↓reduceIte]
      calc ((-1 : GaloisField p r) ^ k.1 * (Nat.choose n k.1 : GaloisField p r) *
            ((-1 : GaloisField p r) ^ k.1 * (Nat.choose n k.1 : GaloisField p r)⁻¹)) •
              polyMonomial p r n k
        _ = ((-1) ^ k.1 * (-1) ^ k.1 *
              ((Nat.choose n k.1 : GaloisField p r) * (Nat.choose n k.1 : GaloisField p r)⁻¹)) •
              polyMonomial p r n k := by congr 1; ring
        _ = polyMonomial p r n k := by rw [hpow, mul_inv_cancel₀ hne, one_mul, one_smul]
    · intro j _ hj; have := j.isLt; have := k.isLt
      simp [show k.1 + (n - j.1) ≠ n from fun h ↦ hj (Fin.ext (by omega))]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hright : Φ.comp Ψ = LinearMap.id := by
    apply LinearMap.ext; intro ψ; apply B.ext; intro k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Φ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      B, polyMonomialBasis_apply]
    simp_rw [polyDualMap_monomial]
    rw [Finset.sum_eq_single ⟨n - k.1, by omega⟩]
    · have hk := k.isLt
      have hne := choose_ne_zero_of_lt_prime (r := r) hn (show n - k.1 ≤ n by omega)
      have hpow : (-1 : GaloisField p r) ^ (n - k.1) * (-1 : GaloisField p r) ^ (n - k.1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hkk : (⟨n - (n - k.1), by omega⟩ : Fin (n + 1)) = k := by ext; dsimp; omega
      simp only [show n - k.1 + k.1 = n by omega, hkk, ↓reduceIte]
      calc (-1 : GaloisField p r) ^ (n - k.1) * (Nat.choose n (n - k.1) : GaloisField p r) *
            ψ (polyMonomial p r n k) *
            ((-1 : GaloisField p r) ^ (n - k.1) * (Nat.choose n (n - k.1) : GaloisField p r)⁻¹)
        _ = ((-1) ^ (n - k.1) * (-1) ^ (n - k.1)) *
              ((Nat.choose n (n - k.1) : GaloisField p r) *
                (Nat.choose n (n - k.1) : GaloisField p r)⁻¹) *
              ψ (polyMonomial p r n k) := by ring
        _ = ψ (polyMonomial p r n k) := by rw [hpow, mul_inv_cancel₀ hne, one_mul, one_mul]
    · intro j _ hj; have := j.isLt; have := k.isLt
      simp [show j.1 + k.1 ≠ n from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [isoRep_iff]; refine ⟨LinearEquiv.ofLinearMap Φ Ψ hright hleft, fun g u ↦ ?_⟩; ext v
  simp only [LinearEquiv.coe_ofLinearMap, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, Φ]
  simpa [← mul_apply_eq_comp, ← map_mul] using
    polyDualMap_invariant p r n hn g u (polyRep p r n g⁻¹ v)

/-- Self-duality of $V_n(p^r)$ as an $\mathbb{F}_p \mathrm{SL}_2(p^r)$-module for
$0 \le n < p$. -/
theorem polyRepFp_self_dual (p r n : ℕ) [Fact p.Prime] (hn : n < p) :
    IsoRep (polyRepFp p r n) (polyRepFp p r n).dual := by
  have : FiniteDimensional (GaloisField p r) (PolySpace p r n) :=
    Module.Finite.of_basis (polyMonomialBasis p r n)
  obtain ⟨e, he⟩ := (isoRep_iff _ _).mp (polyRep_self_dual p r n hn)
  have hres1 : IsoRep (polyRepFp p r n) ((polyRep p r n).dual.restrictScalars (ZMod p)) :=
    (isoRep_iff _ _).mpr
      ⟨e.restrictScalars (ZMod p), fun g v ↦ by simpa [polyRepFp_apply] using he g v⟩
  have hres2 : IsoRep ((polyRep p r n).restrictScalars (ZMod p)).dual (polyRepFp p r n).dual :=
    IsoRep.dual ((isoRep_iff _ _).mpr ⟨LinearEquiv.refl (ZMod p) _,
      fun g v ↦ by simp [Representation.restrictScalars_apply, polyRepFp_apply]⟩)
  exact hres1.trans ((dualRestrictScalarsIso (polyRep p r n)).trans hres2)

private lemma dualProdIso {k G V₁ V₂ : Type*} [CommRing k] [Group G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsoRep (ρ₁.prod ρ₂).dual (ρ₁.dual.prod ρ₂.dual) := by
  rw [isoRep_iff]
  let f : Module.Dual k (V₁ × V₂) →ₗ[k] Module.Dual k V₁ × Module.Dual k V₂ :=
    { toFun := fun φ ↦ (φ.comp (LinearMap.inl k V₁ V₂), φ.comp (LinearMap.inr k V₁ V₂))
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }
  let g : Module.Dual k V₁ × Module.Dual k V₂ →ₗ[k] Module.Dual k (V₁ × V₂) :=
    { toFun := fun p ↦ p.1.comp (LinearMap.fst k V₁ V₂) + p.2.comp (LinearMap.snd k V₁ V₂)
      map_add' := fun a b ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by simp; abel
      map_smul' := fun c a ↦ LinearMap.ext fun ⟨x, y⟩ ↦ by simp }
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, fun g0 φ ↦ ?_⟩
  · apply LinearMap.ext; rintro ⟨φ₁, φ₂⟩; ext x <;> simp [f, g]
  · apply LinearMap.ext; intro φ; apply LinearMap.ext; rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
      LinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  · ext1
    · ext x; simp [LinearEquiv.coe_ofLinearMap, f, Representation.dual_apply,
        Module.Dual.transpose_apply]
    · ext y; simp [LinearEquiv.coe_ofLinearMap, f, Representation.dual_apply,
        Module.Dual.transpose_apply]

private lemma galoisField_two_one_two_eq_zero : (2 : GaloisField 2 1) = 0 :=
  CharP.cast_eq_zero (GaloisField 2 1) 2

private lemma galoisField_two_one_neg_one : (-1 : GaloisField 2 1) = 1 :=
  neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, mul_one, galoisField_two_one_two_eq_zero])

private lemma galoisField_two_one_eq_zero_or_one (t : GaloisField 2 1) : t = 0 ∨ t = 1 := by
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 1) = 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 1 one_ne_zero]; norm_num
  have ht : t ^ 2 = t := by simpa [hcard] using FiniteField.pow_card t
  rcases mul_eq_zero.mp (show t * (t - 1) = 0 by rw [mul_sub, mul_one, ← pow_two, ht, sub_self])
    with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private noncomputable def twoTwoPhi :
    PolySpace 2 1 2 →ₗ[GaloisField 2 1] PolySpace 2 1 1 × PolySpace 2 1 0 :=
  (polyMonomialBasis 2 1 2).constr (GaloisField 2 1)
    ![(polyMonomial 2 1 1 0, 0),
      (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 1, polyMonomial 2 1 0 0),
      (polyMonomial 2 1 1 1, 0)]

private noncomputable def twoTwoPsi :
    PolySpace 2 1 1 × PolySpace 2 1 0 →ₗ[GaloisField 2 1] PolySpace 2 1 2 :=
  ((polyMonomialBasis 2 1 1).constr (GaloisField 2 1)
      ![polyMonomial 2 1 2 0, polyMonomial 2 1 2 2]).coprod
    ((polyMonomialBasis 2 1 0).constr (GaloisField 2 1)
      ![polyMonomial 2 1 2 0 + polyMonomial 2 1 2 1 + polyMonomial 2 1 2 2])

private lemma twoTwoPhi_zero :
    twoTwoPhi (polyMonomial 2 1 2 0) = (polyMonomial 2 1 1 0, 0) := by
  dsimp only [twoTwoPhi]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

private lemma twoTwoPhi_one :
    twoTwoPhi (polyMonomial 2 1 2 1) =
      (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 1, polyMonomial 2 1 0 0) := by
  dsimp only [twoTwoPhi]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

private lemma twoTwoPhi_two :
    twoTwoPhi (polyMonomial 2 1 2 2) = (polyMonomial 2 1 1 1, 0) := by
  dsimp only [twoTwoPhi]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

private lemma twoTwoPsi_zero :
    twoTwoPsi (polyMonomial 2 1 1 0, 0) = polyMonomial 2 1 2 0 := by
  dsimp only [twoTwoPsi]; rw [LinearMap.coprod_apply, map_zero, add_zero]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

private lemma twoTwoPsi_one :
    twoTwoPsi (polyMonomial 2 1 1 1, 0) = polyMonomial 2 1 2 2 := by
  dsimp only [twoTwoPsi]; rw [LinearMap.coprod_apply, map_zero, add_zero]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

private lemma twoTwoPsi_snd :
    twoTwoPsi (0, polyMonomial 2 1 0 0) =
      polyMonomial 2 1 2 0 + polyMonomial 2 1 2 1 + polyMonomial 2 1 2 2 := by
  dsimp only [twoTwoPsi]; rw [LinearMap.coprod_apply, map_zero, zero_add]
  conv_lhs => arg 2; rw [← polyMonomialBasis_apply]
  rw [Module.Basis.constr_basis]; rfl

/-- Decomposition $V_2(2) \cong V_1(2) \oplus V_0(2)$ over $\mathbb{F}_2$
(`LiftingRepresentations.tex`, line 316). -/
theorem polyRepFp_two_two_iso_prod :
    IsoRep (polyRepFp 2 1 2) ((polyRepFp 2 1 1).prod (polyRepFp 2 1 0)) := by
  have h2 : (2 : GaloisField 2 1) = 0 := galoisField_two_one_two_eq_zero
  have hneg1 : (-1 : GaloisField 2 1) = 1 := galoisField_two_one_neg_one
  have h2_nat : ∀ x : PolySpace 2 1 2, (2 : ℕ) • x = 0 := fun x ↦ by
    rw [← Nat.cast_smul_eq_nsmul (GaloisField 2 1), Nat.cast_ofNat, h2, zero_smul]
  have hleft : twoTwoPsi.comp twoTwoPhi = LinearMap.id := by
    apply (polyMonomialBasis 2 1 2).ext; intro k
    rw [LinearMap.comp_apply, LinearMap.id_apply, polyMonomialBasis_apply]
    fin_cases k <;> dsimp only
    · exact (congrArg twoTwoPsi twoTwoPhi_zero).trans twoTwoPsi_zero
    · change twoTwoPsi (twoTwoPhi (polyMonomial 2 1 2 1)) = polyMonomial 2 1 2 1
      rw [twoTwoPhi_one]
      rw [show (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 1, polyMonomial 2 1 0 0) =
          (polyMonomial 2 1 1 0, 0) + (polyMonomial 2 1 1 1, 0) + (0, polyMonomial 2 1 0 0) by
        apply Prod.ext <;> simp]
      rw [map_add, map_add, twoTwoPsi_zero, twoTwoPsi_one, twoTwoPsi_snd]
      rw [show polyMonomial 2 1 2 0 + polyMonomial 2 1 2 2 +
          (polyMonomial 2 1 2 0 + polyMonomial 2 1 2 1 + polyMonomial 2 1 2 2) =
          (2 : ℕ) • polyMonomial 2 1 2 0 + (2 : ℕ) • polyMonomial 2 1 2 2 +
            polyMonomial 2 1 2 1 by module,
        h2_nat, h2_nat, zero_add, zero_add]
    · exact (congrArg twoTwoPsi twoTwoPhi_two).trans twoTwoPsi_one
  have hright : twoTwoPhi.comp twoTwoPsi = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨u, v⟩
    have hu := polySpace_sum_repr 2 1 1 u
    have hv := polySpace_sum_repr 2 1 0 v
    rw [hu, hv, Fin.sum_univ_two, Fin.sum_univ_one]
    have hbas : ∀ p : PolySpace 2 1 1 × PolySpace 2 1 0,
        p = (polyMonomial 2 1 1 0, 0) ∨ p = (polyMonomial 2 1 1 1, 0) ∨
        p = (0, polyMonomial 2 1 0 0) → twoTwoPhi (twoTwoPsi p) = p := by
      rintro p (rfl | rfl | rfl)
      · rw [twoTwoPsi_zero, twoTwoPhi_zero]
      · rw [twoTwoPsi_one, twoTwoPhi_two]
      · rw [twoTwoPsi_snd, map_add, map_add, twoTwoPhi_zero, twoTwoPhi_one, twoTwoPhi_two]
        apply Prod.ext
        · simp only [Prod.fst_add]
          have ha1 : ∀ x : PolySpace 2 1 1, x + x = 0 := fun x ↦ by
            rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (GaloisField 2 1), Nat.cast_ofNat, h2,
              zero_smul]
          calc polyMonomial 2 1 1 0 + (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 1) +
                polyMonomial 2 1 1 1
            _ = (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 0) +
                  (polyMonomial 2 1 1 1 + polyMonomial 2 1 1 1) := by abel
            _ = 0 := by rw [ha1, ha1, add_zero]
        · simp
    have h0 := hbas _ (Or.inl rfl)
    have h1 := hbas _ (Or.inr (Or.inl rfl))
    have h2' := hbas _ (Or.inr (Or.inr rfl))
    rw [show (((polyMonomialBasis 2 1 1).repr u 0 • polyMonomial 2 1 1 0 +
          (polyMonomialBasis 2 1 1).repr u 1 • polyMonomial 2 1 1 1),
          (polyMonomialBasis 2 1 0).repr v 0 • polyMonomial 2 1 0 0) =
        (polyMonomialBasis 2 1 1).repr u 0 • (polyMonomial 2 1 1 0, 0) +
          (polyMonomialBasis 2 1 1).repr u 1 • (polyMonomial 2 1 1 1, 0) +
          (polyMonomialBasis 2 1 0).repr v 0 • (0, polyMonomial 2 1 0 0) by
        apply Prod.ext <;> simp]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul, h0, h1, h2']
  have hprod : ∀ g' (x : PolySpace 2 1 1) (y : PolySpace 2 1 0),
      ((polyRep 2 1 1).prod (polyRep 2 1 0)) g' (x, y) =
        (polyRep 2 1 1 g' x, polyRep 2 1 0 g' y) := fun _ _ _ ↦ rfl
  have heq : ∀ g : SL2 2 1,
      twoTwoPsi.comp (((polyRep 2 1 1).prod (polyRep 2 1 0)) g) =
        (polyRep 2 1 2 g).comp twoTwoPsi := by
    have hbas : ∀ g' : SL2 2 1,
        (twoTwoPsi (((polyRep 2 1 1).prod (polyRep 2 1 0)) g' (polyMonomial 2 1 1 0, 0)) =
          polyRep 2 1 2 g' (twoTwoPsi (polyMonomial 2 1 1 0, 0))) →
        (twoTwoPsi (((polyRep 2 1 1).prod (polyRep 2 1 0)) g' (polyMonomial 2 1 1 1, 0)) =
          polyRep 2 1 2 g' (twoTwoPsi (polyMonomial 2 1 1 1, 0))) →
        (twoTwoPsi (((polyRep 2 1 1).prod (polyRep 2 1 0)) g' (0, polyMonomial 2 1 0 0)) =
          polyRep 2 1 2 g' (twoTwoPsi (0, polyMonomial 2 1 0 0))) →
        twoTwoPsi.comp (((polyRep 2 1 1).prod (polyRep 2 1 0)) g') =
          (polyRep 2 1 2 g').comp twoTwoPsi := by
      intro g' h0 h1 h2'; apply LinearMap.ext; rintro ⟨u, v⟩
      rw [polySpace_sum_repr 2 1 1 u, polySpace_sum_repr 2 1 0 v,
        Fin.sum_univ_two, Fin.sum_univ_one]
      have huv : (((polyMonomialBasis 2 1 1).repr u 0 • polyMonomial 2 1 1 0 +
            (polyMonomialBasis 2 1 1).repr u 1 • polyMonomial 2 1 1 1),
            (polyMonomialBasis 2 1 0).repr v 0 • polyMonomial 2 1 0 0) =
          (polyMonomialBasis 2 1 1).repr u 0 • (polyMonomial 2 1 1 0, 0) +
            (polyMonomialBasis 2 1 1).repr u 1 • (polyMonomial 2 1 1 1, 0) +
            (polyMonomialBasis 2 1 0).repr v 0 • (0, polyMonomial 2 1 0 0) := by
        apply Prod.ext <;> simp
      rw [LinearMap.comp_apply, LinearMap.comp_apply, huv]
      simp only [map_add, map_smul, h0, h1, h2']
    refine sl2_gen_induction 2 1 (fun g' ↦
        twoTwoPsi.comp (((polyRep 2 1 1).prod (polyRep 2 1 0)) g') =
          (polyRep 2 1 2 g').comp twoTwoPsi) ?_ ?_ ?_
    · refine hbas _ ?_ ?_ ?_
      · rw [hprod, map_zero, polyRep_sl2S_monomial, twoTwoPsi_zero, polyRep_sl2S_monomial]
        simp only [Fin.val_zero, pow_zero, one_smul, tsub_zero]
        change twoTwoPsi (polyMonomial 2 1 1 1, 0) = polyMonomial 2 1 2 2
        exact twoTwoPsi_one
      · rw [hprod, map_zero, polyRep_sl2S_monomial, twoTwoPsi_one, polyRep_sl2S_monomial]
        simp only [Fin.val_one, pow_one, hneg1, one_smul, Fin.val_two, one_pow]
        change twoTwoPsi (polyMonomial 2 1 1 0, 0) = polyMonomial 2 1 2 0
        exact twoTwoPsi_zero
      · rw [hprod, map_zero, polyRep_sl2S_monomial, twoTwoPsi_snd, map_add, map_add,
          polyRep_sl2S_monomial, polyRep_sl2S_monomial, polyRep_sl2S_monomial]
        simp only [Fin.val_zero, pow_zero, one_smul, tsub_zero, Fin.val_one, pow_one, hneg1,
          Fin.val_two, tsub_self, one_pow]
        change twoTwoPsi (0, polyMonomial 2 1 0 0) =
          polyMonomial 2 1 2 2 + polyMonomial 2 1 2 1 + polyMonomial 2 1 2 0
        rw [twoTwoPsi_snd]; abel
    · intro t; rcases galoisField_two_one_eq_zero_or_one t with rfl | rfl
      · rw [sl2L_zero, map_one, map_one]; rfl
      · refine hbas _ ?_ ?_ ?_
        · rw [hprod, map_zero, polyRep_sl2L_monomial, Fin.sum_univ_two, twoTwoPsi_zero,
            polyRep_sl2L_monomial, Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose_zero_right, Nat.cast_one,
            tsub_zero, pow_zero, mul_one, one_smul, show Nat.choose 0 1 = 0 by decide,
            show Nat.choose 0 2 = 0 by decide, Nat.cast_zero, zero_mul, zero_smul, add_zero]
          exact twoTwoPsi_zero
        · rw [hprod, map_zero, polyRep_sl2L_monomial, Fin.sum_univ_two, twoTwoPsi_one,
            polyRep_sl2L_monomial, Fin.sum_univ_three]
          simp only [Fin.val_one, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, tsub_zero,
            pow_one, hneg1, one_mul, one_smul, Nat.choose_self, tsub_self, pow_zero, Fin.val_two,
            show Nat.choose 2 0 = 1 by decide, show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat,
            h2, zero_mul, zero_smul, add_zero, one_pow]
          rw [show (polyMonomial 2 1 1 0 + polyMonomial 2 1 1 1, (0 : PolySpace 2 1 0)) =
              (polyMonomial 2 1 1 0, 0) + (polyMonomial 2 1 1 1, 0) by apply Prod.ext <;> simp,
            map_add, twoTwoPsi_zero, twoTwoPsi_one]
        · rw [hprod, map_zero, polyRep_sl2L_monomial, Fin.sum_univ_one, twoTwoPsi_snd, map_add,
            map_add, polyRep_sl2L_monomial, polyRep_sl2L_monomial, polyRep_sl2L_monomial,
            Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero,
            mul_one, one_smul, show Nat.choose 0 1 = 0 by decide,
            show Nat.choose 0 2 = 0 by decide, Nat.cast_zero, zero_smul, add_zero,
            Fin.val_one, pow_one, hneg1,
            show Nat.choose 1 2 = 0 by decide, Fin.val_two, show Nat.choose 2 0 = 1 by decide,
            show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat, h2, Nat.choose_self, tsub_self,
            one_pow, twoTwoPsi_snd]
          rw [show polyMonomial 2 1 2 0 + (polyMonomial 2 1 2 0 + polyMonomial 2 1 2 1) +
              (polyMonomial 2 1 2 0 + polyMonomial 2 1 2 2) =
              (2 : ℕ) • polyMonomial 2 1 2 0 +
                (polyMonomial 2 1 2 0 + polyMonomial 2 1 2 1 + polyMonomial 2 1 2 2) by module,
            h2_nat, zero_add]
    · intro A B' hA hB; apply LinearMap.ext; intro p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mul, map_mul]
      change twoTwoPsi (((polyRep 2 1 1).prod (polyRep 2 1 0) A)
        (((polyRep 2 1 1).prod (polyRep 2 1 0) B') p)) =
        polyRep 2 1 2 A (polyRep 2 1 2 B' (twoTwoPsi p))
      have hB' := LinearMap.congr_fun hB p
      have hA' := LinearMap.congr_fun hA (((polyRep 2 1 1).prod (polyRep 2 1 0)) B' p)
      simp only [LinearMap.comp_apply] at hA' hB'
      rw [hA', hB']
  let E : (PolySpace 2 1 1 × PolySpace 2 1 0) ≃ₗ[GaloisField 2 1] PolySpace 2 1 2 :=
    LinearEquiv.ofLinearMap twoTwoPsi twoTwoPhi hleft hright
  rw [isoRep_iff]; refine ⟨E.symm.restrictScalars (ZMod 2), fun g f ↦ ?_⟩
  apply E.injective
  simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply, polyRepFp_apply]
  have h1 := LinearMap.congr_fun (heq g) (E.symm f)
  simp only [LinearMap.comp_apply] at h1
  have hE : ∀ x, twoTwoPsi x = E x := fun _ ↦ rfl
  rw [hE, hE, E.apply_symm_apply] at h1
  have hfp : ((polyRepFp 2 1 1).prod (polyRepFp 2 1 0)) g (E.symm f) =
      ((polyRep 2 1 1).prod (polyRep 2 1 0)) g (E.symm f) := by
    apply Prod.ext <;> exact polyRepFp_apply _ _ _ _ _
  rw [hfp]; exact h1.symm

/-- Isomorphism $\Lambda(2) \cong V_2(2)$ as $\mathbb{F}_2 \mathrm{SL}_2(2)$-modules
(`LiftingRepresentations.tex`, line 316). -/
theorem lambdaRep_two_iso_polyRep_two :
    IsoRep (lambdaRepFp 2 1) (polyRepFp 2 1 2) := by
  have : FiniteDimensional (GaloisField 2 1) (PolySpace 2 1 2) :=
    Module.Finite.of_basis (polyMonomialBasis 2 1 2)
  have hlam : IsoRep (lambdaRepFp 2 1) ((polyRep 2 1 2).dual.restrictScalars (ZMod 2)) :=
    (isoRep_iff _ _).mpr ⟨LinearEquiv.refl (ZMod 2) _, fun g φ ↦ by ext v; simp⟩
  have hres2 : IsoRep ((polyRep 2 1 2).restrictScalars (ZMod 2)).dual (polyRepFp 2 1 2).dual :=
    IsoRep.dual ((isoRep_iff _ _).mpr ⟨LinearEquiv.refl (ZMod 2) _,
      fun g v ↦ by simp [Representation.restrictScalars_apply, polyRepFp_apply]⟩)
  have hprod_dual : IsoRep ((polyRepFp 2 1 1).prod (polyRepFp 2 1 0)).dual
      ((polyRepFp 2 1 1).prod (polyRepFp 2 1 0)) := by
    refine (dualProdIso (polyRepFp 2 1 1) (polyRepFp 2 1 0)).trans ?_
    obtain ⟨e1, he1⟩ := (isoRep_iff _ _).mp (polyRepFp_self_dual 2 1 1 (by decide))
    obtain ⟨e0, he0⟩ := (isoRep_iff _ _).mp (polyRepFp_self_dual 2 1 0 (by decide))
    rw [isoRep_iff]; refine ⟨e1.symm.prodCongr e0.symm, fun g ⟨x, y⟩ ↦ ?_⟩; ext1
    · apply e1.injective; simpa [e1.apply_symm_apply] using (he1 g (e1.symm x)).symm
    · apply e0.injective; simpa [e0.apply_symm_apply] using (he0 g (e0.symm y)).symm
  exact hlam.trans ((dualRestrictScalarsIso (polyRep 2 1 2)).trans (hres2.trans
    ((polyRepFp_two_two_iso_prod.dual).trans (hprod_dual.trans polyRepFp_two_two_iso_prod.symm))))

/-- The $2$-dimensional $\mathrm{SL}_2(p^r)$-submodule $U = \langle x^p, y^p \rangle \le V_p(p^r)$
(`LiftingRepresentations.tex`, line 314). -/
def polyPowSubmodule (p r : ℕ) [Fact p.Prime] : Submodule (GaloisField p r) (PolySpace p r p) :=
  Submodule.span (GaloisField p r)
    {polyMonomial p r p 0, polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩}

private lemma polyRep_pow_prime_zero (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyRep p r p g (polyMonomial p r p 0) =
      ((g⁻¹).1 0 0) ^ p • polyMonomial p r p 0 +
      ((g⁻¹).1 0 1) ^ p • polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩ := by
  apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val]
  simp only [Fin.val_zero, tsub_zero, pow_zero, mul_one, map_pow, polyAlgHom_X_zero,
    add_pow_char, Submodule.coe_add, SetLike.val_smul, polyMonomial_val, Nat.sub_self,
    one_mul, MvPolynomial.smul_eq_C_mul, mul_pow]

private lemma polyRep_pow_prime_p (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyRep p r p g (polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩) =
      ((g⁻¹).1 1 0) ^ p • polyMonomial p r p 0 +
      ((g⁻¹).1 1 1) ^ p • polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩ := by
  apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val]
  simp only [Nat.sub_self, pow_zero, one_mul, map_pow, polyAlgHom_X_one, add_pow_char,
    Submodule.coe_add, SetLike.val_smul, polyMonomial_val, MvPolynomial.smul_eq_C_mul,
    mul_pow, Fin.val_zero, tsub_zero, mul_one]

/-- $U = \langle x^p, y^p \rangle$ is $\mathrm{SL}_2(p^r)$-stable. -/
theorem polyPowSubmodule_le_comap (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyPowSubmodule p r ≤ (polyPowSubmodule p r).comap (polyRep p r p g) := by
  rw [polyPowSubmodule, Submodule.span_le]
  rintro x (rfl | rfl)
  · simp only [SetLike.mem_coe, Submodule.mem_comap, polyRep_pow_prime_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · simp only [SetLike.mem_coe, Submodule.mem_comap, polyRep_pow_prime_p]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Dimension of $U = \langle x^p, y^p \rangle$ over $\mathbb{F}_{p^r}$ is $2$. -/
theorem finrank_polyPowSubmodule (p r : ℕ) [Fact p.Prime] :
    Module.finrank (GaloisField p r) (polyPowSubmodule p r) = 2 := by
  let b0 : polyPowSubmodule p r := ⟨polyMonomial p r p 0, Submodule.subset_span (by simp)⟩
  let b1 : polyPowSubmodule p r :=
    ⟨polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩, Submodule.subset_span (by simp)⟩
  have hpne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.Prime.ne_zero Fact.out]
  let Φ : polyPowSubmodule p r ≃ₗ[GaloisField p r] (Fin 2 → GaloisField p r) :=
    { toFun := fun u ↦ ![(polyMonomialBasis p r p).repr u.1 0,
        (polyMonomialBasis p r p).repr u.1 ⟨p, Nat.lt_succ_self p⟩]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      invFun := fun v ↦ v 0 • b0 + v 1 • b1
      left_inv := fun u ↦ by
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
        apply Subtype.ext; simp [← hab, ← polyMonomialBasis_apply, hpne, hpne.symm, b0, b1]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [← polyMonomialBasis_apply, hpne, hpne.symm, b0, b1] }
  rw [Φ.finrank_eq, Module.finrank_fin_fun]

/-- Restriction of $U = \langle x^p, y^p \rangle$ to $\mathbb{F}_p \mathrm{SL}_2(p^r)$ is
isomorphic to $V_1(p^r)$ via the Frobenius twist (`LiftingRepresentations.tex`, line 314). -/
theorem polyPowSubmodule_iso_polyRep_one (p r : ℕ) [Fact p.Prime] :
    IsoRep
      (((polyRep p r p).subrepresentation (polyPowSubmodule p r)
        (polyPowSubmodule_le_comap p r)).restrictScalars (ZMod p))
      (polyRepFp p r 1) := by
  let F := GaloisField p r
  let σ : F ≃+* F := RingEquiv.ofBijective (frobenius F p)
    (Finite.injective_iff_bijective.mp (frobenius F p).injective)
  have hσ_zmod : ∀ c : ZMod p, σ (algebraMap (ZMod p) F c) = algebraMap (ZMod p) F c := fun c ↦ by
    change (algebraMap (ZMod p) F c) ^ p = _; rw [← map_pow, ZMod.pow_card]
  let b0 : polyPowSubmodule p r := ⟨polyMonomial p r p 0, Submodule.subset_span (by simp)⟩
  let b1 : polyPowSubmodule p r :=
    ⟨polyMonomial p r p ⟨p, Nat.lt_succ_self p⟩, Submodule.subset_span (by simp)⟩
  have hpne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.Prime.ne_zero Fact.out]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let Φ : PolySpace p r 1 →ₗ[ZMod p] polyPowSubmodule p r :=
    { toFun := fun f ↦
        σ ((polyMonomialBasis p r 1).repr f 0) • b0 + σ ((polyMonomialBasis p r 1).repr f 1) • b1
      map_add' := fun _ _ ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul F c f, map_smul, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hσ_zmod, mul_smul,
          mul_smul, ← smul_add, algebraMap_smul] }
  let Ψ : polyPowSubmodule p r →ₗ[ZMod p] PolySpace p r 1 :=
    { toFun := fun u ↦
        σ.symm ((polyMonomialBasis p r p).repr u.1 0) • polyMonomial p r 1 0 +
          σ.symm ((polyMonomialBasis p r p).repr u.1 ⟨p, Nat.lt_succ_self p⟩) •
            polyMonomial p r 1 1
      map_add' := fun _ _ ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c u ↦ by
        have hσs : σ.symm (algebraMap (ZMod p) F c) = algebraMap (ZMod p) F c :=
          σ.symm_apply_eq.mpr (hσ_zmod c).symm
        rw [RingHom.id_apply, ← algebraMap_smul F c u, SetLike.val_smul, map_smul,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hσs, mul_smul, mul_smul, ← smul_add, algebraMap_smul] }
  have hleft : Ψ.comp Φ = LinearMap.id := by
    ext1 f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      SetLike.val_smul, b0, b1, map_add, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ← polyMonomialBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, hpne, hpne.symm,
      ↓reduceIte, mul_one, mul_zero, σ.symm_apply_apply, map_zero, zero_smul, add_zero, zero_add]
    simp only [polyMonomialBasis_apply]
    conv_rhs => rw [← (polyMonomialBasis p r 1).sum_repr f, Fin.sum_univ_two,
      polyMonomialBasis_apply, polyMonomialBasis_apply]
  have hright : Φ.comp Ψ = LinearMap.id := by
    ext1 u; apply Subtype.ext
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      ← hab, map_add, map_smul, Finsupp.coe_add, Finsupp.smul_apply, Pi.add_apply, smul_eq_mul,
      ← polyMonomialBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, hpne, hpne.symm,
      h10, h10.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, σ.apply_symm_apply,
      Submodule.coe_add, SetLike.val_smul, b0, b1, map_zero, zero_smul]
  let E : PolySpace p r 1 ≃ₗ[ZMod p] polyPowSubmodule p r :=
    LinearEquiv.ofLinearMap Φ Ψ hright hleft
  have heq : ∀ g f, Φ (polyRepFp p r 1 g f) =
      (((polyRep p r p).subrepresentation (polyPowSubmodule p r)
        (polyPowSubmodule_le_comap p r)).restrictScalars (ZMod p) g) (Φ f) := by
    intro g f
    have hf : f = (polyMonomialBasis p r 1).repr f 0 • polyMonomial p r 1 0 +
        (polyMonomialBasis p r 1).repr f 1 • polyMonomial p r 1 1 := by
      conv_lhs => rw [← (polyMonomialBasis p r 1).sum_repr f, Fin.sum_univ_two,
        polyMonomialBasis_apply, polyMonomialBasis_apply]
    have hg0 : polyRep p r 1 g (polyMonomial p r 1 0) =
        ((g⁻¹).1 0 0) • polyMonomial p r 1 0 + ((g⁻¹).1 0 1) • polyMonomial p r 1 1 := by
      apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val]; simp [polyAlgHom_X_zero]
    have hg1 : polyRep p r 1 g (polyMonomial p r 1 1) =
        ((g⁻¹).1 1 0) • polyMonomial p r 1 0 + ((g⁻¹).1 1 1) • polyMonomial p r 1 1 := by
      apply Subtype.ext; rw [polyRep_apply_val, polyMonomial_val]; simp [polyAlgHom_X_one]
    have hLHS : (polyMonomialBasis p r 1).repr (polyRepFp p r 1 g f) 0 =
        (polyMonomialBasis p r 1).repr f 0 * (g⁻¹).1 0 0 +
          (polyMonomialBasis p r 1).repr f 1 * (g⁻¹).1 1 0 := by
      conv_lhs => rw [polyRepFp_apply, hf, map_add, map_smul, map_smul, hg0, hg1]
      simp [← polyMonomialBasis_apply]
    have hRHS : (polyMonomialBasis p r 1).repr (polyRepFp p r 1 g f) 1 =
        (polyMonomialBasis p r 1).repr f 0 * (g⁻¹).1 0 1 +
          (polyMonomialBasis p r 1).repr f 1 * (g⁻¹).1 1 1 := by
      conv_lhs => rw [polyRepFp_apply, hf, map_add, map_smul, map_smul, hg0, hg1]
      simp [← polyMonomialBasis_apply]
    apply Subtype.ext
    rw [Representation.restrictScalars_apply, Representation.subrepresentation_apply,
      LinearMap.restrict_apply]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, SetLike.val_smul,
      map_add, map_smul, b0, b1, polyRep_pow_prime_zero, polyRep_pow_prime_p, hLHS, hRHS,
      show ∀ a : F, σ a = a ^ p from fun _ ↦ rfl, add_pow_char, mul_pow]
    module
  rw [isoRep_iff]; refine ⟨E.symm, fun g u ↦ ?_⟩
  apply E.injective; simp only [LinearEquiv.apply_symm_apply]
  have h1 := heq g (E.symm u); change E _ = _ at h1; change _ = _ at h1
  have h2 : Φ (E.symm u) = E (E.symm u) := rfl
  rw [h2, E.apply_symm_apply] at h1; exact h1.symm

private def polyQuotientProj (p r : ℕ) [Fact p.Prime] :
    PolySpace p r p →ₗ[GaloisField p r] PolySpace p r (p - 2) :=
  (polyMonomialBasis p r p).constr (GaloisField p r) fun k ↦
    if _ : 1 ≤ k.1 ∧ k.1 < p then
      (k.1 : GaloisField p r) • polyMonomial p r (p - 2) ⟨k.1 - 1, by
        have := Nat.Prime.two_le (Fact.out : Nat.Prime p); omega⟩
    else 0

private lemma polyQuotientProj_monomial (p r : ℕ) [Fact p.Prime] (k : Fin (p + 1)) :
    polyQuotientProj p r (polyMonomial p r p k) =
      if _ : 1 ≤ k.1 ∧ k.1 < p then
        (k.1 : GaloisField p r) • polyMonomial p r (p - 2) ⟨k.1 - 1, by
          have := Nat.Prime.two_le (Fact.out : Nat.Prime p); omega⟩
      else 0 := by
  rw [polyQuotientProj, ← polyMonomialBasis_apply, Module.Basis.constr_basis]

private lemma polyQuotientProj_equivariant (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyQuotientProj p r ∘ₗ polyRep p r p g = polyRep p r (p - 2) g ∘ₗ polyQuotientProj p r := by
  have hlin : ∀ g' : SL2 p r,
      (∀ k : Fin (p + 1), polyQuotientProj p r (polyRep p r p g' (polyMonomial p r p k)) =
        polyRep p r (p - 2) g' (polyQuotientProj p r (polyMonomial p r p k))) →
      polyQuotientProj p r ∘ₗ polyRep p r p g' = polyRep p r (p - 2) g' ∘ₗ polyQuotientProj p r :=
    fun g' hg' ↦ (polyMonomialBasis p r p).ext fun k ↦ by
      simpa [polyMonomialBasis_apply] using hg' k
  refine sl2_gen_induction p r (fun g' ↦
      polyQuotientProj p r ∘ₗ polyRep p r p g' = polyRep p r (p - 2) g' ∘ₗ polyQuotientProj p r)
    ?_ ?_ ?_ g
  · apply hlin; intro k; have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
    rw [polyRep_sl2S_monomial, map_smul, polyQuotientProj_monomial, polyQuotientProj_monomial]
    split_ifs with hk1 hk2
    · rw [map_smul, polyRep_sl2S_monomial, smul_smul, smul_smul]
      change 1 ≤ p - k.1 ∧ p - k.1 < p at hk1
      change 1 ≤ k.1 ∧ k.1 < p at hk2
      have hsub : ((p - k.1 : ℕ) : GaloisField p r) = -(k.1 : GaloisField p r) := by
        rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, zero_sub]
      have hfin : (⟨p - k.1 - 1, by omega⟩ : Fin (p - 2 + 1)) =
          ⟨p - 2 - (k.1 - 1), by omega⟩ := by ext; dsimp; omega
      have hk1' : (k.1 - 1) + 1 = k.1 := by omega
      have hsc : (-1 : GaloisField p r) ^ k.1 * ((p - k.1 : ℕ) : GaloisField p r) =
          (k.1 : GaloisField p r) * (-1 : GaloisField p r) ^ (k.1 - 1) := by
        rw [hsub]
        conv_lhs => arg 1; rw [← hk1', pow_succ]
        ring
      rw [hsc, hfin]
    · change 1 ≤ p - k.1 ∧ p - k.1 < p at hk1; exfalso; omega
    · have := k.isLt; change ¬(1 ≤ p - k.1 ∧ p - k.1 < p) at hk1; exfalso; omega
    · simp
  · intro t; apply hlin; intro k; have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
    rw [polyRep_sl2L_monomial, map_sum, polyQuotientProj_monomial]
    simp only [map_smul, polyQuotientProj_monomial]
    split_ifs with hk
    · rw [map_smul, polyRep_sl2L_monomial, Finset.smul_sum]
      let s := Finset.univ.filter (fun j : Fin (p + 1) ↦ 1 ≤ j.1 ∧ j.1 < p)
      have hl : (∑ j : Fin (p + 1), ((k.1.choose j.1 : GaloisField p r) * (-t) ^ (k.1 - j.1)) •
          if h : 1 ≤ j.1 ∧ j.1 < p then
            (j.1 : GaloisField p r) • polyMonomial p r (p - 2) ⟨j.1 - 1, by have := h.2; omega⟩
          else 0) =
          ∑ j ∈ s, if h : 1 ≤ j.1 ∧ j.1 < p then
            ((k.1.choose j.1 : GaloisField p r) * (-t) ^ (k.1 - j.1) *
              (j.1 : GaloisField p r)) •
              polyMonomial p r (p - 2) ⟨j.1 - 1, by have := h.2; omega⟩
            else 0 := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ by
          have hj' : ¬(1 ≤ j.1 ∧ j.1 < p) :=
            fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          split_ifs
          exact smul_zero _)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : 1 ≤ j.1 ∧ j.1 < p := (Finset.mem_filter.mp hj).2
        split_ifs
        rw [smul_smul]
      rw [hl]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - 1, by
          have := (Finset.mem_filter.mp hj).2.2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2.1; have h2 := (Finset.mem_filter.mp hj₂).2.1
          ext; have := congrArg Fin.val heq; dsimp at this; omega)
        (fun m _ ↦ ⟨⟨m.1 + 1, by have := m.isLt; omega⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; omega, by have := m.isLt; dsimp; omega⟩,
          by ext; simp⟩)
        fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      split_ifs
      rw [smul_smul]; congr 1
      by_cases hjk : j.1 ≤ k.1
      · have hnat := Nat.add_one_mul_choose_eq (k.1 - 1) (j.1 - 1)
        rw [Nat.sub_add_cancel hk.1, Nat.sub_add_cancel hj'.1] at hnat
        have hF : (k.1 : GaloisField p r) * (Nat.choose (k.1 - 1) (j.1 - 1) : GaloisField p r) =
            (Nat.choose k.1 j.1 : GaloisField p r) * (j.1 : GaloisField p r) := by
          have := congrArg (Nat.cast (R := GaloisField p r)) hnat; push_cast at this; exact this
        dsimp; rw [show k.1 - 1 - (j.1 - 1) = k.1 - j.1 by omega]
        calc (Nat.choose k.1 j.1 : GaloisField p r) * (-t) ^ (k.1 - j.1) *
              (j.1 : GaloisField p r)
          _ = ((Nat.choose k.1 j.1 : _) * (j.1 : _)) * (-t) ^ (k.1 - j.1) := by ring
          _ = (k.1 : _) * ((Nat.choose (k.1 - 1) (j.1 - 1) : _) * (-t) ^ (k.1 - j.1)) := by
              rw [← hF]; ring
      · simp [Nat.choose_eq_zero_of_lt (show k.1 < j.1 by omega),
          Nat.choose_eq_zero_of_lt (show k.1 - 1 < j.1 - 1 by omega)]
    · rw [map_zero, Finset.sum_eq_zero]; intro j _; split_ifs with hj
      · have hkp : k.1 = 0 ∨ k.1 = p := by have := k.isLt; omega
        rcases hkp with h0 | hp_eq
        · simp [Nat.choose_eq_zero_of_lt (show k.1 < j.1 by omega)]
        · have hdvd : p ∣ Nat.choose p j.1 := Nat.Prime.dvd_choose_self Fact.out (by omega) hj.2
          have hch0 : (Nat.choose k.1 j.1 : GaloisField p r) = 0 := by
            rw [hp_eq, CharP.cast_eq_zero_iff (GaloisField p r) p]; exact hdvd
          simp [hch0]
      · simp
  · intro A B hA hB
    have hA' := fun y ↦ by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hA y
    have hB' := fun y ↦ by simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hB y
    ext1 x; simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp, hB', hA']

private def polyQuotientSec (p r : ℕ) [Fact p.Prime] :
    PolySpace p r (p - 2) →ₗ[GaloisField p r] PolySpace p r p :=
  (polyMonomialBasis p r (p - 2)).constr (GaloisField p r) fun m ↦
    ((m.1 + 1 : ℕ) : GaloisField p r)⁻¹ • polyMonomial p r p ⟨m.1 + 1, by
      have := Nat.Prime.two_le (Fact.out : Nat.Prime p); have := m.isLt; omega⟩

private lemma polyQuotient_le_ker (p r : ℕ) [Fact p.Prime] :
    polyPowSubmodule p r ≤ LinearMap.ker (polyQuotientProj p r) := by
  rw [polyPowSubmodule, Submodule.span_le]
  rintro x (rfl | rfl) <;>
    simp [LinearMap.mem_ker, polyQuotientProj_monomial, Nat.Prime.pos Fact.out]

private lemma polyQuotient_proj_sec (p r : ℕ) [Fact p.Prime] :
    (polyQuotientProj p r).comp (polyQuotientSec p r) = LinearMap.id := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
  apply (polyMonomialBasis p r (p - 2)).ext; intro m
  rw [LinearMap.comp_apply, LinearMap.id_apply, polyMonomialBasis_apply,
    polyQuotientSec, ← polyMonomialBasis_apply, Module.Basis.constr_basis,
    polyMonomialBasis_apply, map_smul, polyQuotientProj_monomial]
  have hm1 : 1 ≤ m.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hm2 : m.1 + 1 < p := by have := m.isLt; omega
  have hm_ne : ((m.1 + 1 : ℕ) : GaloisField p r) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]; exact Nat.not_dvd_of_pos_of_lt hm1 hm2
  split_ifs with hcond
  · rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    congr 1
  · exact absurd ⟨hm1, hm2⟩ hcond

private lemma polyQuotient_sec_proj (p r : ℕ) [Fact p.Prime] (f : PolySpace p r p) :
    polyQuotientSec p r (polyQuotientProj p r f) - f ∈ polyPowSubmodule p r := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
  have hmon : ∀ k : Fin (p + 1),
      polyQuotientSec p r (polyQuotientProj p r (polyMonomial p r p k)) - polyMonomial p r p k ∈
        polyPowSubmodule p r := by
    intro k; rw [polyQuotientProj_monomial]; split_ifs with hk
    · rw [map_smul, polyQuotientSec, ← polyMonomialBasis_apply, Module.Basis.constr_basis]
      have hk_ne : (k.1 : GaloisField p r) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]
        exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2
      have hidx : (⟨(k.1 - 1) + 1, by omega⟩ : Fin (p + 1)) = k := by ext; dsimp; omega
      have hnat : ((k.1 - 1 + 1 : ℕ) : GaloisField p r) = (k.1 : GaloisField p r) := by
        rw [Nat.sub_add_cancel hk.1]
      rw [smul_smul, hnat, mul_inv_cancel₀ hk_ne, one_smul, hidx, sub_self]
      exact Submodule.zero_mem _
    · rw [map_zero, zero_sub, neg_mem_iff, polyPowSubmodule]
      by_cases h0 : k.1 = 0
      · rw [show k = 0 by ext; exact h0]; exact Submodule.subset_span (by simp)
      · have hp : k.1 = p := by have := k.isLt; omega
        rw [show k = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext hp]
        exact Submodule.subset_span (by simp)
  have hf := polySpace_sum_repr p r p f
  nth_rw 1 [hf]; nth_rw 2 [hf]
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmon k)

/-- Quotient $V_p(p^r) / U$ is isomorphic to $V_{p-2}(p^r)$ over $\mathbb{F}_{p^r}$
(`LiftingRepresentations.tex`, line 314). -/
theorem polyQuotient_iso_polyRep (p r : ℕ) [Fact p.Prime] :
    IsoRep ((polyRep p r p).quotient (polyPowSubmodule p r) (polyPowSubmodule_le_comap p r))
      (polyRep p r (p - 2)) := by
  let Φq := Submodule.liftQ (polyPowSubmodule p r) (polyQuotientProj p r) (polyQuotient_le_ker p r)
  let Ψq := (Submodule.mkQ (polyPowSubmodule p r)).comp (polyQuotientSec p r)
  have hright : Φq.comp Ψq = LinearMap.id :=
    LinearMap.ext fun w ↦ LinearMap.congr_fun (polyQuotient_proj_sec p r) w
  have hleft : Ψq.comp Φq = LinearMap.id := by
    apply LinearMap.ext; intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change Submodule.Quotient.mk (polyQuotientSec p r (polyQuotientProj p r f)) = _
    rw [eq_comm, Submodule.Quotient.eq, ← neg_mem_iff, neg_sub]
    exact polyQuotient_sec_proj p r f
  rw [isoRep_iff]; refine ⟨LinearEquiv.ofLinearMap Φq Ψq hright hleft, fun g x ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  exact LinearMap.congr_fun (polyQuotientProj_equivariant p r g) f

/-- Restriction of $V_p(p^r) / U$ to $\mathbb{F}_p \mathrm{SL}_2(p^r)$ is isomorphic to
$V_{p-2}(p^r)$ (`LiftingRepresentations.tex`, line 314). -/
theorem polyQuotientFp_iso_polyRepFp (p r : ℕ) [Fact p.Prime] :
    IsoRep
      ((polyRepFp p r p).quotient ((polyPowSubmodule p r).restrictScalars (ZMod p))
        (fun g _ hx ↦ by simpa [polyRepFp_apply] using polyPowSubmodule_le_comap p r g hx))
      (polyRepFp p r (p - 2)) := by
  let U := (polyPowSubmodule p r).restrictScalars (ZMod p)
  let Φq := Submodule.liftQ U ((polyQuotientProj p r).restrictScalars (ZMod p))
    (fun _ hx ↦ polyQuotient_le_ker p r hx)
  let Ψq := (Submodule.mkQ U).comp ((polyQuotientSec p r).restrictScalars (ZMod p))
  have hright : Φq.comp Ψq = LinearMap.id :=
    LinearMap.ext fun w ↦ LinearMap.congr_fun (polyQuotient_proj_sec p r) w
  have hleft : Ψq.comp Φq = LinearMap.id := by
    apply LinearMap.ext; intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change Submodule.Quotient.mk (polyQuotientSec p r (polyQuotientProj p r f)) = _
    rw [eq_comm, Submodule.Quotient.eq, ← neg_mem_iff, neg_sub]
    exact polyQuotient_sec_proj p r f
  rw [isoRep_iff]; refine ⟨LinearEquiv.ofLinearMap Φq Ψq hright hleft, fun g x ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change Φq (Submodule.Quotient.mk (polyRepFp p r p g f)) = _
  rw [polyRepFp_apply, polyRepFp_apply]
  exact LinearMap.congr_fun (polyQuotientProj_equivariant p r g) f

end StructureAndDuality

end

end Papers.arxiv_2411_16379
