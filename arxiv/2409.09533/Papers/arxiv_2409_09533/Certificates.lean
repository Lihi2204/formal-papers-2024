module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, "Towards Verified
   Polynomial Factorisation", arXiv:2409.09533, https://arxiv.org/abs/2409.09533. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irreducibility and Factorisation Certificates over `ℤ[X]`

This module formalizes Sections 1 and 3 of James H. Davenport,
*"Towards Verified Polynomial Factorisation"* (`arXiv:2409.09533`, `main.tex:69-154`), including
all four irreducibility certificate formats, Hensel lifting uniqueness, factorisation verification,
and compiling counterexamples illustrating the necessity of monicity and square-freeness modulo `p`
for the Hensel-based certificates.

## Main definitions

* `Papers.arxiv_2409_09533.symModPoly` — symmetric-residue lift of an integer polynomial modulo
  `m` into `(-m / 2, m / 2]` via `ZMod.valMinAbs`.
* `Papers.arxiv_2409_09533.HasSubsetDegreeSum` — degree-subset compatibility predicate for
  Musser modular factorisations.
* `Papers.arxiv_2409_09533.FactorisationCert` — Problem 1 (`prob:fact`, `main.tex:72-74,111-121`).
* `Papers.arxiv_2409_09533.SimpleCert` — Section 3.1 (`C:Simple`, `main.tex:125-127`).
* `Papers.arxiv_2409_09533.PreMusserCert` — Section 3.2 (`C:preM`, `main.tex:128-136`) for monic
  polynomials and monic lifted factors.
* `Papers.arxiv_2409_09533.PreMusserNonMonicCert` — leading-coefficient-normalized pre-Musser
  certificate for arbitrary primitive polynomials in `ℤ[X]`.
* `Papers.arxiv_2409_09533.SimplePostMusserCert` — Section 3.3 (`C:M`, `main.tex:137-147`).
* `Papers.arxiv_2409_09533.ComplexPostMusserCert` — Section 3.4 (`C:Complex`, `main.tex:148-154`).

## Main results

* `Papers.arxiv_2409_09533.squarefree_of_bezout_derivative` — square-free certification via
  `λ f + μ f' = 1` (`main.tex:89`).
* `Papers.arxiv_2409_09533.hensel_unique_monic` — uniqueness of monic Hensel lifts modulo `p ^ n`
  for pairwise coprime factors modulo `p`.
* `Papers.arxiv_2409_09533.SimpleCert.irreducible`,
  `Papers.arxiv_2409_09533.PreMusserCert.irreducible`,
  `Papers.arxiv_2409_09533.PreMusserNonMonicCert.irreducible`,
  `Papers.arxiv_2409_09533.SimplePostMusserCert.irreducible`, and
  `Papers.arxiv_2409_09533.ComplexPostMusserCert.irreducible` — soundness of all certificate
  formats.
* `Papers.arxiv_2409_09533.preMusser_without_monic_counterexample` and
  `Papers.arxiv_2409_09533.preMusser_without_squarefree_counterexample` — compiling
  counterexamples demonstrating why monicity of the lifted factors `f_j` and square-freeness of
  `f mod p` are required for assertions P.1–P.4 (`main.tex:128-136`).
-/

public section

namespace Papers.arxiv_2409_09533

open Polynomial UniqueFactorizationMonoid

/-! ### Square-Free Certification via Bézout Identity (Section 1, `main.tex:89`) -/

/-- Bézout square-free verification (`main.tex:89`): if `λ f + μ f' = 1` in `R[X]`, then `f` is
square-free. -/
theorem squarefree_of_bezout_derivative {R : Type*} [CommRing R] {f lam mu : R[X]}
    (h : lam * f + mu * f.derivative = 1) : Squarefree f :=
  Polynomial.Separable.squarefree ⟨lam, mu, h⟩

/-! ### Factorisation Certificate (Problem 1, `main.tex:72-74,111-121`) -/

/-- A verified factorisation of `f ∈ ℤ[X]` into irreducible elements (`prob:fact`, `eq:1`,
`main.tex:72-74,111-121`). -/
@[ext]
structure FactorisationCert (f : ℤ[X]) where
  /-- List of irreducible factors of `f`. -/
  factors : List ℤ[X]
  /-- Product equality `f = ∏ f_i`. -/
  prod_eq : f = factors.prod
  /-- Each factor `f_i` is irreducible in `ℤ[X]`. -/
  factors_irreducible : ∀ g ∈ factors, Irreducible g

/-- A `FactorisationCert f` solves Problem 1 (`prob:fact`, `main.tex:72-74`). -/
theorem FactorisationCert.exists_irreducible_factorisation {f : ℤ[X]}
    (cert : FactorisationCert f) :
    ∃ l : List ℤ[X], f = l.prod ∧ ∀ g ∈ l, Irreducible g :=
  ⟨cert.factors, cert.prod_eq, cert.factors_irreducible⟩

/-! ### Symmetric Residue Lift Modulo `m` -/

/-- Symmetric-residue representative of `g ∈ ℤ[X]` modulo `m`, mapping each coefficient `c` to
`(c : ZMod m).valMinAbs ∈ (-m / 2, m / 2]` (`main.tex:135,152`). -/
noncomputable def symModPoly (m : ℕ) (g : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ g.support, Polynomial.monomial k ((g.coeff k : ZMod m).valMinAbs)

/-- The `k`-th coefficient of `symModPoly m g` is `(g.coeff k : ZMod m).valMinAbs`. -/
@[simp]
theorem coeff_symModPoly (m : ℕ) (g : ℤ[X]) (k : ℕ) :
    (symModPoly m g).coeff k = (g.coeff k : ZMod m).valMinAbs := by
  classical
  rw [symModPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ g.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · simp only [Polynomial.mem_support_iff, not_not] at hk
      simp [hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk]

/-- `symModPoly m g` has the same reduction modulo `m` as `g`. -/
theorem map_symModPoly (m : ℕ) (g : ℤ[X]) :
    (symModPoly m g).map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m)) := by
  ext k
  simp [Polynomial.coeff_map, coeff_symModPoly]

/-- If `h ≡ g (mod m)` with `m > 0` and every coefficient of `h` satisfies `2 * |h_k| < m`
(i.e. `|h_k| < m / 2`), then `symModPoly m g = h`. -/
theorem symModPoly_eq_of_map_eq_of_two_mul_abs_lt {m : ℕ} (hm : 0 < m) {g h : ℤ[X]}
    (hmap : h.map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m)))
    (hb : ∀ k, 2 * |h.coeff k| < (m : ℤ)) :
    symModPoly m g = h := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  ext k
  rw [coeff_symModPoly]
  have hck : (g.coeff k : ZMod m) = (h.coeff k : ZMod m) := by
    have := congrArg (fun p : (ZMod m)[X] ↦ p.coeff k) hmap
    simpa [Polynomial.coeff_map] using this.symm
  rw [hck, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have hbk := hb k
  have h1 : -(m : ℤ) < 2 * h.coeff k := by
    have := neg_abs_le (h.coeff k)
    linarith
  have h2 : 2 * h.coeff k < (m : ℤ) := by
    have := le_abs_self (h.coeff k)
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Private Algebraic Helpers: Modular Divisibility, Submultisets, Hensel Uniqueness -/

private lemma C_dvd_sub_iff_map_eq (m : ℕ) (a b : ℤ[X]) :
    C (m : ℤ) ∣ a - b ↔
      a.map (Int.castRingHom (ZMod m)) = b.map (Int.castRingHom (ZMod m)) := by
  constructor
  · rintro ⟨q, hq⟩
    have h0 : (a - b).map (Int.castRingHom (ZMod m)) = 0 := by
      rw [hq, Polynomial.map_mul, Polynomial.map_C]
      simp
    rw [Polynomial.map_sub, sub_eq_zero] at h0
    exact h0
  · intro hmap
    refine ⟨∑ k ∈ (a - b).support, Polynomial.monomial k ((a - b).coeff k / (m : ℤ)), ?_⟩
    ext k
    classical
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    have hdvd : (m : ℤ) ∣ (a - b).coeff k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (fun p : (ZMod m)[X] ↦ p.coeff k) hmap
      simpa [Polynomial.coeff_map, sub_eq_zero] using this
    by_cases hk : k ∈ (a - b).support
    · rw [Finset.sum_eq_single k]
      · simpa [Polynomial.coeff_sub] using (Int.mul_ediv_cancel' hdvd).symm
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · simp only [Polynomial.mem_support_iff, not_not] at hk
        simpa [Polynomial.coeff_sub] using hk
      · intro j hj
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp [hjk]

private lemma map_eq_of_dvd_mod {m d : ℕ} (hd : d ∣ m) {a b : ℤ[X]}
    (h : a.map (Int.castRingHom (ZMod m)) = b.map (Int.castRingHom (ZMod m))) :
    a.map (Int.castRingHom (ZMod d)) = b.map (Int.castRingHom (ZMod d)) := by
  rw [← C_dvd_sub_iff_map_eq] at h ⊢
  obtain ⟨k, rfl⟩ := hd
  refine dvd_trans ?_ h
  exact ⟨C (k : ℤ), by simp⟩

/-- Uniqueness of monic Hensel lifts modulo `p ^ n`: if `g, G ∈ ℤ[X]` are monic and
`h, H ∈ ℤ[X]` satisfy `g * h ≡ G * H (mod p^n)`, `g ≡ G (mod p)`, `h ≡ H (mod p)`, and `G, H`
are coprime modulo `p`, then `g ≡ G (mod p^n)` and `h ≡ H (mod p^n)`. -/
theorem hensel_unique_monic {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {g h G H : ℤ[X]} (hg : g.Monic) (hG : G.Monic)
    (hprod : (g * h).map (Int.castRingHom (ZMod (p ^ n))) =
      (G * H).map (Int.castRingHom (ZMod (p ^ n))))
    (hg_mod : g.map (Int.castRingHom (ZMod p)) = G.map (Int.castRingHom (ZMod p)))
    (hh_mod : h.map (Int.castRingHom (ZMod p)) = H.map (Int.castRingHom (ZMod p)))
    (hcop : IsCoprime (G.map (Int.castRingHom (ZMod p))) (H.map (Int.castRingHom (ZMod p)))) :
    g.map (Int.castRingHom (ZMod (p ^ n))) = G.map (Int.castRingHom (ZMod (p ^ n))) ∧
    h.map (Int.castRingHom (ZMod (p ^ n))) = H.map (Int.castRingHom (ZMod (p ^ n))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdegG : g.natDegree = G.natDegree := by
    rw [← hg.natDegree_map (Int.castRingHom (ZMod p)), hg_mod,
      hG.natDegree_map (Int.castRingHom (ZMod p))]
  suffices key : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      g.map (Int.castRingHom (ZMod (p ^ k))) = G.map (Int.castRingHom (ZMod (p ^ k))) ∧
      h.map (Int.castRingHom (ZMod (p ^ k))) = H.map (Int.castRingHom (ZMod (p ^ k))) by
    exact key n hn le_rfl
  intro k hk hkn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero =>
    have hstep : ∀ q : ℕ, q = p →
        g.map (Int.castRingHom (ZMod q)) = G.map (Int.castRingHom (ZMod q)) ∧
        h.map (Int.castRingHom (ZMod q)) = H.map (Int.castRingHom (ZMod q)) := by
      rintro _ rfl
      exact ⟨hg_mod, hh_mod⟩
    exact hstep (p ^ (0 + 1)) (pow_one p)
  | succ r ih =>
    set m : ℕ := r + 1
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    obtain ⟨hgm, hhm⟩ := ih hm1 hmn
    have hgu : C ((p ^ m : ℕ) : ℤ) ∣ g - G := (C_dvd_sub_iff_map_eq (p ^ m) g G).mpr hgm
    have hhv : C ((p ^ m : ℕ) : ℤ) ∣ h - H := (C_dvd_sub_iff_map_eq (p ^ m) h H).mpr hhm
    obtain ⟨u, hu⟩ := hgu
    obtain ⟨v, hv⟩ := hhv
    have hg_eq : g = G + C ((p ^ m : ℕ) : ℤ) * u := eq_add_of_sub_eq' hu
    have hh_eq : h = H + C ((p ^ m : ℕ) : ℤ) * v := eq_add_of_sub_eq' hv
    have hpm_ne : (C ((p ^ m : ℕ) : ℤ) : ℤ[X]) ≠ 0 := by
      simp [hp.ne_zero]
    have hprod_step :
        (g * h).map (Int.castRingHom (ZMod (p ^ (m + 1)))) =
          (G * H).map (Int.castRingHom (ZMod (p ^ (m + 1)))) :=
      map_eq_of_dvd_mod (Nat.pow_dvd_pow p hkn) hprod
    have hprod_dvd : C ((p ^ (m + 1) : ℕ) : ℤ) ∣ g * h - G * H :=
      (C_dvd_sub_iff_map_eq (p ^ (m + 1)) (g * h) (G * H)).mpr hprod_step
    have hexpand :
        g * h - G * H =
          C ((p ^ m : ℕ) : ℤ) * (u * H + G * v) +
            C ((p ^ m : ℕ) : ℤ) * C ((p ^ m : ℕ) : ℤ) * (u * v) := by
      rw [hg_eq, hh_eq]
      ring
    have hC_split : (C ((p ^ (m + 1) : ℕ) : ℤ) : ℤ[X]) =
        C ((p ^ m : ℕ) : ℤ) * C (p : ℤ) := by
      rw [pow_succ, Nat.cast_mul, map_mul]
    have hpm_dvd_sq : C ((p ^ (m + 1) : ℕ) : ℤ) ∣
        C ((p ^ m : ℕ) : ℤ) * C ((p ^ m : ℕ) : ℤ) * (u * v) := by
      rw [hC_split]
      have hp_dvd_pm : (C (p : ℤ) : ℤ[X]) ∣ C ((p ^ m : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := dvd_pow_self p (by omega : m ≠ 0)
        refine ⟨C (t : ℤ), ?_⟩
        rw [← map_mul]
        congr 1
        exact_mod_cast ht
      obtain ⟨w, hw⟩ := hp_dvd_pm
      refine ⟨w * (u * v), ?_⟩
      rw [hw]
      ring
    have hdvd_lin : C ((p ^ m : ℕ) : ℤ) * C (p : ℤ) ∣
        C ((p ^ m : ℕ) : ℤ) * (u * H + G * v) := by
      rw [← hC_split]
      have h1 : g * h - G * H - C ((p ^ m : ℕ) : ℤ) * C ((p ^ m : ℕ) : ℤ) * (u * v) =
          C ((p ^ m : ℕ) : ℤ) * (u * H + G * v) := by
        rw [hexpand]; ring
      rw [← h1]
      exact dvd_sub hprod_dvd hpm_dvd_sq
    have hp_dvd_lin : C (p : ℤ) ∣ u * H + G * v := by
      obtain ⟨q, hq⟩ := hdvd_lin
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hpm_ne
      simpa [mul_assoc] using hq
    have hmod_zero :
        (u * H + G * v).map (Int.castRingHom (ZMod p)) = 0 := by
      have := (C_dvd_sub_iff_map_eq p (u * H + G * v) 0).mp (by simpa using hp_dvd_lin)
      simpa using this
    set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hlin_p : u.map φ * H.map φ + G.map φ * v.map φ = 0 := by
      simpa [Polynomial.map_add, Polynomial.map_mul] using hmod_zero
    have hGdvd : G.map φ ∣ u.map φ * H.map φ := by
      refine ⟨-(v.map φ), ?_⟩
      have hEq : u.map φ * H.map φ = -(G.map φ * v.map φ) := eq_neg_of_add_eq_zero_left hlin_p
      rw [hEq]
      ring
    have hGdvd_u : G.map φ ∣ u.map φ := hcop.dvd_of_dvd_mul_right hGdvd
    have hu_coeff_zero : ∀ j, G.natDegree ≤ j → u.coeff j = 0 := by
      intro j hj
      have hsub0 : (g - G).coeff j = 0 := by
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [← hdegG, Polynomial.coeff_natDegree, hg.leadingCoeff, hdegG,
            Polynomial.coeff_natDegree, hG.leadingCoeff, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegG ▸ hlt),
            Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_self]
      have hcu : (C ((p ^ m : ℕ) : ℤ) * u).coeff j = 0 := hu ▸ hsub0
      rw [Polynomial.coeff_C_mul] at hcu
      have hpm0 : ((p ^ m : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
      exact (mul_eq_zero.mp hcu).resolve_left hpm0
    have hu_map_zero : u.map φ = 0 := by
      by_contra hu0
      have hle : (G.map φ).natDegree ≤ (u.map φ).natDegree :=
        Polynomial.natDegree_le_of_dvd hGdvd_u hu0
      rw [hG.natDegree_map φ] at hle
      have hne_lead : (u.map φ).coeff (u.map φ).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hu0
      rw [Polynomial.coeff_map, hu_coeff_zero _ hle, map_zero] at hne_lead
      exact hne_lead rfl
    have hv_map_zero : v.map φ = 0 := by
      rw [hu_map_zero, zero_mul, zero_add] at hlin_p
      exact (mul_eq_zero.mp hlin_p).resolve_left (hG.map φ).ne_zero
    have hp_dvd_u : C (p : ℤ) ∣ u := by
      rw [← sub_zero u, C_dvd_sub_iff_map_eq]
      simpa using hu_map_zero
    have hp_dvd_v : C (p : ℤ) ∣ v := by
      rw [← sub_zero v, C_dvd_sub_iff_map_eq]
      simpa using hv_map_zero
    constructor
    · rw [← C_dvd_sub_iff_map_eq, hu, hC_split]
      exact mul_dvd_mul_left _ hp_dvd_u
    · rw [← C_dvd_sub_iff_map_eq, hv, hC_split]
      exact mul_dvd_mul_left _ hp_dvd_v

private lemma exists_finset_map_eq_of_le_map {α β : Type*} (φ : α → β) :
    ∀ {s : Multiset β} {T : Finset α}, s ≤ T.val.map φ →
      ∃ S : Finset α, S ⊆ T ∧ s = S.val.map φ := by
  classical
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro T _
    exact ⟨∅, Finset.empty_subset T, by simp⟩
  | cons a s ih =>
    intro T hle
    have ha_mem : a ∈ T.val.map φ :=
      Multiset.mem_of_le hle (Multiset.mem_cons_self a s)
    obtain ⟨x, hxT, rfl⟩ := Multiset.mem_map.mp ha_mem
    have hxT' : x ∈ T := hxT
    have hT_eq : T.val = x ::ₘ (T.erase x).val := by
      simpa [Finset.erase_val] using (Multiset.cons_erase hxT).symm
    have hs_le : s ≤ (T.erase x).val.map φ := by
      rw [hT_eq, Multiset.map_cons] at hle
      exact (Multiset.cons_le_cons_iff (φ x)).mp hle
    obtain ⟨S, hSsub, hSeq⟩ := ih hs_le
    have hx_not : x ∉ S := fun hxS ↦ (Finset.mem_erase.mp (hSsub hxS)).1 rfl
    refine ⟨insert x S,
      Finset.insert_subset_iff.mpr ⟨hxT', hSsub.trans (Finset.erase_subset _ _)⟩, ?_⟩
    rw [Finset.insert_val_of_notMem hx_not, Multiset.map_cons, hSeq]

private lemma exists_subset_normalizedFactors_eq {p m : ℕ} [Fact p.Prime]
    {f g h : ℤ[X]} (hfg : f = g * h)
    (hlc : ¬ ((p : ℤ) ∣ f.leadingCoeff))
    {factors : Fin m → ℤ[X]}
    (hprod : f.map (Int.castRingHom (ZMod p)) =
      (∏ j : Fin m, factors j).map (Int.castRingHom (ZMod p)))
    (hirr : ∀ j : Fin m, Irreducible ((factors j).map (Int.castRingHom (ZMod p)))) :
    ∃ S : Finset (Fin m),
      normalizedFactors (g.map (Int.castRingHom (ZMod p))) =
        S.val.map (fun j ↦ normalize ((factors j).map (Int.castRingHom (ZMod p)))) ∧
      g.natDegree = ∑ j ∈ S, ((factors j).map (Int.castRingHom (ZMod p))).natDegree := by
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hf_lc0 : φ f.leadingCoeff ≠ 0 := by
    intro h0
    exact hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mp h0)
  have hfg_lc : f.leadingCoeff = g.leadingCoeff * h.leadingCoeff := by
    rw [hfg, Polynomial.leadingCoeff_mul]
  have hg_lc0 : φ g.leadingCoeff ≠ 0 := by
    intro h0
    apply hf_lc0
    rw [hfg_lc, map_mul, h0, zero_mul]
  have hh_lc0 : φ h.leadingCoeff ≠ 0 := by
    intro h0
    apply hf_lc0
    rw [hfg_lc, map_mul, h0, mul_zero]
  have hg_deg : (g.map φ).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hg_lc0)
  have hg0 : g.map φ ≠ 0 := by
    intro h0
    apply hg_lc0
    have := congrArg (fun q : (ZMod p)[X] ↦ q.coeff g.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hh0 : h.map φ ≠ 0 := by
    intro h0
    apply hh_lc0
    have := congrArg (fun q : (ZMod p)[X] ↦ q.coeff h.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hf_eq_prod : f.map φ = (Finset.univ.val.map (fun j : Fin m ↦ (factors j).map φ)).prod := by
    rw [hprod, Polynomial.map_prod]
    rfl
  have hnf_f :
      normalizedFactors (f.map φ) =
        Finset.univ.val.map (fun j : Fin m ↦ normalize ((factors j).map φ)) := by
    rw [hf_eq_prod, normalizedFactors_prod_eq]
    · simp [Function.comp_def]
    · intro a ha
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hirr j
  have hnf_le : normalizedFactors (g.map φ) ≤
      Finset.univ.val.map (fun j : Fin m ↦ normalize ((factors j).map φ)) := by
    rw [← hnf_f, hfg, Polynomial.map_mul, normalizedFactors_mul hg0 hh0]
    exact Multiset.le_add_right _ _
  obtain ⟨S, _, hSeq⟩ := exists_finset_map_eq_of_le_map
    (fun j : Fin m ↦ normalize ((factors j).map φ)) hnf_le
  refine ⟨S, hSeq, ?_⟩
  rw [← hg_deg, ← Polynomial.sum_natDegree_normalizedFactors (g.map φ), hSeq,
    Multiset.map_map]
  change ∑ j ∈ S, (normalize ((factors j).map φ)).natDegree = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : (factors j).map φ ≠ 0 := (hirr j).ne_zero
  have hlc_ne : ((factors j).map φ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hnorm_eq : normalize ((factors j).map φ) =
      (factors j).map φ * C ((factors j).map φ).leadingCoeff⁻¹ := by
    simp [normalize_apply, normUnit, hne]
  rw [hnorm_eq, Polynomial.natDegree_mul_C_eq_of_mul_ne_zero (mul_inv_cancel₀ hlc_ne ▸ one_ne_zero)]

private lemma natDegree_pos_of_nonunit_factor {f g : ℤ[X]} (hf_prim : f.IsPrimitive)
    (hg_dvd : g ∣ f) (hgnu : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra h0
  have hgdeg : g.natDegree = 0 := by omega
  have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
  have hcdvd : g.coeff 0 ∣ f.content := Polynomial.dvd_content_iff_C_dvd.mpr (hgC ▸ hg_dvd)
  rw [hf_prim.content_eq_one] at hcdvd
  exact hgnu (hgC ▸ Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hcdvd))

private lemma prime_not_dvd_one_int {p : ℕ} (hp : p.Prime) : ¬ ((p : ℤ) ∣ 1) := by
  intro hd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd
  have h2 := hp.two_le
  omega

/-! ### Section 3.1 (`C:Simple`): The Simple Certificate -/

/-- **The Simple Certificate** (`C:Simple`, `main.tex:125-127`, with Section 2 Step 1 standing
hypothesis `p ∤ lc(f)`): a prime `p` not dividing `f.leadingCoeff` such that `f mod p` is
irreducible in `(ZMod p)[X]`. -/
@[ext]
structure SimpleCert (f : ℤ[X]) where
  /-- The certifying prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : p.Prime
  /-- `p` does not divide the leading coefficient of `f` (`main.tex:95`). -/
  lc_not_dvd : ¬ ((p : ℤ) ∣ f.leadingCoeff)
  /-- `f` reduced modulo `p` is irreducible in `(ZMod p)[X]` (`main.tex:126`). -/
  irreducible_mod : Irreducible (f.map (Int.castRingHom (ZMod p)))

/-- Soundness of the Simple Certificate (`C:Simple`, `main.tex:125-127`): a primitive integer
polynomial admitting a `SimpleCert` is irreducible in `ℤ[X]`. -/
theorem SimpleCert.irreducible {f : ℤ[X]} (hf_prim : f.IsPrimitive) (cert : SimpleCert f) :
    Irreducible f := by
  have : Fact cert.p.Prime := ⟨cert.hp⟩
  set φ : ℤ →+* ZMod cert.p := Int.castRingHom (ZMod cert.p)
  have hf_lc0 : φ f.leadingCoeff ≠ 0 := by
    intro h0
    exact cert.lc_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff cert.p).mp h0)
  have hfu : ¬ IsUnit f := by
    intro hu
    exact cert.irreducible_mod.not_isUnit (hu.map (Polynomial.mapRingHom φ))
  refine ⟨hfu, fun g h hfg ↦ ?_⟩
  have hfg_lc : f.leadingCoeff = g.leadingCoeff * h.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul]
    exact congrArg Polynomial.leadingCoeff hfg
  have hg_lc0 : φ g.leadingCoeff ≠ 0 := by
    intro h0; apply hf_lc0; rw [hfg_lc, map_mul, h0, zero_mul]
  have hh_lc0 : φ h.leadingCoeff ≠ 0 := by
    intro h0; apply hf_lc0; rw [hfg_lc, map_mul, h0, mul_zero]
  have hmap_mul : f.map φ = g.map φ * h.map φ := by
    rw [← Polynomial.map_mul]
    exact congrArg (Polynomial.map φ) hfg
  rcases cert.irreducible_mod.isUnit_or_isUnit hmap_mul with hgu | hhu
  · left
    by_contra hgnu
    have hpos := natDegree_pos_of_nonunit_factor hf_prim ⟨h, hfg⟩ hgnu
    have hdeg_eq : (g.map φ).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_iff.mpr (Or.inl hg_lc0)
    have h0 : (g.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
    omega
  · right
    by_contra hhnu
    have hpos := natDegree_pos_of_nonunit_factor hf_prim ⟨g, mul_comm g h ▸ hfg⟩ hhnu
    have hdeg_eq : (h.map φ).natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_iff.mpr (Or.inl hh_lc0)
    have h0 : (h.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hhu
    omega

/-- Monic specialization of the Simple Certificate directly using Mathlib's
`Polynomial.Monic.irreducible_of_irreducible_map`. -/
theorem SimpleCert.irreducible_of_monic {f : ℤ[X]} (hf : f.Monic) (p : ℕ) (hp : p.Prime)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hf hirr

/-! ### Section 3.3 (`C:M`): The Simple post-Musser Certificate -/

/-- `HasSubsetDegreeSum degs d` holds iff some subset of indices has degree sum equal to `d`.
Its negation expresses incompatibility of a modular factorisation with a degree-`d` factor
(`main.tex:143,152`). -/
def HasSubsetDegreeSum {m : ℕ} (degs : Fin m → ℕ) (d : ℕ) : Prop :=
  ∃ S : Finset (Fin m), ∑ j ∈ S, degs j = d

/-- Characterization of `HasSubsetDegreeSum`. -/
theorem hasSubsetDegreeSum_iff {m : ℕ} {degs : Fin m → ℕ} {d : ℕ} :
    HasSubsetDegreeSum degs d ↔ ∃ S : Finset (Fin m), ∑ j ∈ S, degs j = d :=
  Iff.rfl

/-- **The Simple post-Musser Certificate** (`C:M`, `main.tex:137-147`): `k` primes `p_i` not
dividing `lc(f)`, modular irreducible factorisations `f ≡ ∏ f_{i,j} (mod p_i)` (S.1–S.2), such that
every candidate factor degree `0 < d < deg f` is ruled out by at least one prime `p_i` (S.3). -/
@[ext]
structure SimplePostMusserCert (f : ℤ[X]) where
  /-- Number of primes `k`. -/
  numPrimes : ℕ
  /-- Primes `p_i` (`i = 1 … k`). -/
  primes : Fin numPrimes → ℕ
  /-- Each `p_i` is prime. -/
  primes_prime : ∀ i, (primes i).Prime
  /-- No `p_i` divides `f.leadingCoeff` (`main.tex:95`). -/
  lc_not_dvd : ∀ i, ¬ ((primes i : ℤ) ∣ f.leadingCoeff)
  /-- Number of irreducible factors `n_i` modulo `p_i`. -/
  numFactors : Fin numPrimes → ℕ
  /-- Factors `f_{i,j} ∈ ℤ[X]` modulo `p_i`. -/
  factors : (i : Fin numPrimes) → Fin (numFactors i) → ℤ[X]
  /-- S.1 (`main.tex:141`): `f ≡ ∏_j f_{i,j} (mod p_i)` for every `i`. -/
  prod_mod : ∀ i, f.map (Int.castRingHom (ZMod (primes i))) =
    (∏ j : Fin (numFactors i), factors i j).map (Int.castRingHom (ZMod (primes i)))
  /-- S.2 (`main.tex:142`): each `f_{i,j} mod p_i` is irreducible in `(ZMod p_i)[X]`. -/
  factors_irreducible : ∀ i j,
    Irreducible ((factors i j).map (Int.castRingHom (ZMod (primes i))))
  /-- S.3 (`main.tex:143`): every `0 < d < deg f` is incompatible with some `p_i`'s
  factorisation. -/
  degree_incompatible : ∀ d : ℕ, 0 < d → d < f.natDegree →
    ∃ i : Fin numPrimes,
      ¬ HasSubsetDegreeSum
        (fun j ↦ ((factors i j).map (Int.castRingHom (ZMod (primes i)))).natDegree) d

/-- Soundness of the Simple post-Musser Certificate (`C:M`, `main.tex:137-147`): a primitive
polynomial `f ∈ ℤ[X]` of positive degree admitting a `SimplePostMusserCert` is irreducible in
`ℤ[X]`. -/
theorem SimplePostMusserCert.irreducible {f : ℤ[X]} (hf_prim : f.IsPrimitive)
    (hf_deg : 0 < f.natDegree) (cert : SimplePostMusserCert f) : Irreducible f := by
  have hfu : ¬ IsUnit f := by
    intro hu
    have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hfu, fun g h hfg ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hgnu, hhnu⟩ := hboth
  have hg_pos : 0 < g.natDegree := natDegree_pos_of_nonunit_factor hf_prim ⟨h, hfg⟩ hgnu
  have hh_pos : 0 < h.natDegree :=
    natDegree_pos_of_nonunit_factor hf_prim ⟨g, mul_comm g h ▸ hfg⟩ hhnu
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_pos
  have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_pos
  have hdeg_sum : f.natDegree = g.natDegree + h.natDegree := by
    rw [← Polynomial.natDegree_mul hg0 hh0]
    exact congrArg Polynomial.natDegree hfg
  have hg_lt : g.natDegree < f.natDegree := by omega
  obtain ⟨i, hi_incomp⟩ := cert.degree_incompatible g.natDegree hg_pos hg_lt
  have : Fact (cert.primes i).Prime := ⟨cert.primes_prime i⟩
  obtain ⟨S, _, hSdeg⟩ := exists_subset_normalizedFactors_eq hfg
    (cert.lc_not_dvd i) (cert.prod_mod i) (cert.factors_irreducible i)
  exact hi_incomp ⟨S, hSdeg.symm⟩

/-! ### Section 3.4 (`C:Complex`) and Section 3.2 (`C:preM`): Complex and Pre-Musser Certificates -/

/-- **The Complex post-Musser Certificate** (`C:Complex`, `main.tex:148-154`): combines a Hensel
lifted monic factorisation modulo `p ^ n` (P.1–P.3, with `f mod p` square-free per `main.tex:95`)
and a family of Musser modular factorisations modulo primes `p_i` (S.1–S.2), checking only subset
products of `f_j` whose degree is not already ruled out by any Musser prime `p_i` (C.1). -/
@[ext]
structure ComplexPostMusserCert (f : ℤ[X]) where
  /-- Hensel prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : p.Prime
  /-- Lifting exponent `n` (`n ≥ 1`). -/
  n : ℕ
  /-- `f mod p` is square-free (`main.tex:95`). -/
  squarefree_mod : Squarefree (f.map (Int.castRingHom (ZMod p)))
  /-- Number of lifted factors modulo `p ^ n`. -/
  numLiftFactors : ℕ
  /-- Lifted monic factors `f_j ∈ ℤ[X]`. -/
  liftFactors : Fin numLiftFactors → ℤ[X]
  /-- Each lifted factor `f_j` is monic in `ℤ[X]`. -/
  liftFactors_monic : ∀ j, (liftFactors j).Monic
  /-- P.1 (`main.tex:132`): `f ≡ ∏ f_j (mod p ^ n)`. -/
  prod_mod_pow :
    f.map (Int.castRingHom (ZMod (p ^ n))) =
      (∏ j : Fin numLiftFactors, liftFactors j).map (Int.castRingHom (ZMod (p ^ n)))
  /-- P.2 (`main.tex:133`): each `f_j mod p` is irreducible in `(ZMod p)[X]`. -/
  liftFactors_irreducible_mod : ∀ j,
    Irreducible ((liftFactors j).map (Int.castRingHom (ZMod p)))
  /-- P.3 (`main.tex:134`): every factor `g ∣ f` over `ℤ` has coefficients `< p ^ n / 2` in
  absolute value (`2 * |g_k| < p ^ n`). -/
  factor_coeff_bound : ∀ g : ℤ[X], g ∣ f → ∀ k : ℕ, 2 * |g.coeff k| < ((p ^ n : ℕ) : ℤ)
  /-- Number of auxiliary Musser primes `k`. -/
  numPrimes : ℕ
  /-- Auxiliary Musser primes `p_i`. -/
  primes : Fin numPrimes → ℕ
  /-- Each `p_i` is prime. -/
  primes_prime : ∀ i, (primes i).Prime
  /-- Number of factors modulo `p_i`. -/
  numModFactors : Fin numPrimes → ℕ
  /-- Factors `f_{i,j}` modulo `p_i`. -/
  modFactors : (i : Fin numPrimes) → Fin (numModFactors i) → ℤ[X]
  /-- S.1 (`main.tex:141`): `f ≡ ∏_j f_{i,j} (mod p_i)`. -/
  prod_mod : ∀ i, f.map (Int.castRingHom (ZMod (primes i))) =
    (∏ j : Fin (numModFactors i), modFactors i j).map (Int.castRingHom (ZMod (primes i)))
  /-- S.2 (`main.tex:142`): each `f_{i,j} mod p_i` is irreducible in `(ZMod p_i)[X]`. -/
  modFactors_irreducible : ∀ i j,
    Irreducible ((modFactors i j).map (Int.castRingHom (ZMod (primes i))))
  /-- C.1 (`main.tex:152`): for every degree `0 < d < deg f` not ruled out by any Musser prime
  `p_i`, no proper subset `S` of lifted factors with `∑_{j ∈ S} deg f_j = d` lifts symmetrically
  modulo `p ^ n` to a divisor of `f`. -/
  subset_not_dvd : ∀ d : ℕ, 0 < d → d < f.natDegree →
    (∀ i : Fin numPrimes,
      HasSubsetDegreeSum
        (fun j ↦ ((modFactors i j).map (Int.castRingHom (ZMod (primes i)))).natDegree) d) →
    ∀ S : Finset (Fin numLiftFactors),
      S.Nonempty → S ≠ Finset.univ →
      (∑ j ∈ S, (liftFactors j).natDegree) = d →
      ¬ (symModPoly (p ^ n) (∏ j ∈ S, liftFactors j) ∣ f)

private lemma monic_factor_of_monic_mul {f g h : ℤ[X]} (hf : f.Monic) (hfg : f = g * h) :
    ∃ g' h' : ℤ[X], g'.Monic ∧ h'.Monic ∧ f = g' * h' ∧
      g'.natDegree = g.natDegree ∧ h'.natDegree = h.natDegree := by
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hf.leadingCoeff]
  have hgu : IsUnit g.leadingCoeff :=
    ⟨⟨g.leadingCoeff, h.leadingCoeff, hlc, mul_comm g.leadingCoeff h.leadingCoeff ▸ hlc⟩, rfl⟩
  rcases Int.isUnit_iff.mp hgu with h1 | hm1
  · have hh1 : h.leadingCoeff = 1 := by rw [h1, one_mul] at hlc; exact hlc
    exact ⟨g, h, h1, hh1, hfg, rfl, rfl⟩
  · have hhm1 : h.leadingCoeff = -1 := by
      rw [hm1] at hlc
      omega
    refine ⟨-g, -h, ?_, ?_, by simp [hfg], Polynomial.natDegree_neg g,
      Polynomial.natDegree_neg h⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1, neg_neg]
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hhm1, neg_neg]

private lemma prod_liftFactors_eq_of_subset {p m : ℕ} [Fact p.Prime]
    {g : ℤ[X]} (hg : g.Monic)
    {factors : Fin m → ℤ[X]} (hmon : ∀ j, (factors j).Monic)
    {S : Finset (Fin m)}
    (hS : normalizedFactors (g.map (Int.castRingHom (ZMod p))) =
      S.val.map (fun j ↦ normalize ((factors j).map (Int.castRingHom (ZMod p))))) :
    g.map (Int.castRingHom (ZMod p)) =
      (∏ j ∈ S, factors j).map (Int.castRingHom (ZMod p)) := by
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hnorm : ∀ j, normalize ((factors j).map φ) = (factors j).map φ := fun j ↦
    ((hmon j).map φ).normalize_eq_self
  have hg_prod : (normalizedFactors (g.map φ)).prod = g.map φ := by
    simpa [(hg.map φ).leadingCoeff] using
      Polynomial.leadingCoeff_mul_prod_normalizedFactors (g.map φ)
  calc g.map φ = (normalizedFactors (g.map φ)).prod := hg_prod.symm
    _ = (S.val.map (fun j ↦ normalize ((factors j).map φ))).prod := by rw [hS]
    _ = (S.val.map (fun j ↦ (factors j).map φ)).prod := by simp_rw [hnorm]
    _ = ∏ j ∈ S, (factors j).map φ := rfl
    _ = (∏ j ∈ S, factors j).map φ := (Polynomial.map_prod φ _ _).symm

/-- Soundness of the Complex post-Musser Certificate (`C:Complex`, `main.tex:148-154`): a monic
polynomial `f ∈ ℤ[X]` of positive degree admitting a `ComplexPostMusserCert` is irreducible in
`ℤ[X]`. -/
theorem ComplexPostMusserCert.irreducible {f : ℤ[X]} (hf_monic : f.Monic)
    (hf_deg : 0 < f.natDegree) (cert : ComplexPostMusserCert f) : Irreducible f := by
  have : Fact cert.p.Prime := ⟨cert.hp⟩
  have hf_prim : f.IsPrimitive := hf_monic.isPrimitive
  have hfu : ¬ IsUnit f := by
    intro hu
    have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hpn_gt2 : 2 < cert.p ^ cert.n := by
    have hb := cert.factor_coeff_bound f dvd_rfl f.natDegree
    rw [Polynomial.coeff_natDegree, hf_monic.leadingCoeff, abs_one, mul_one] at hb
    exact_mod_cast hb
  have hn_pos : 1 ≤ cert.n := by
    by_contra h0
    have hn0 : cert.n = 0 := by omega
    rw [hn0, pow_zero] at hpn_gt2
    omega
  refine ⟨hfu, fun g₀ h₀ hfgh₀ ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hg₀nu, hh₀nu⟩ := hboth
  obtain ⟨g, h, hg_monic, hh_monic, hfg, hg_deg_eq, hh_deg_eq⟩ :=
    monic_factor_of_monic_mul hf_monic hfgh₀
  have hg_pos : 0 < g.natDegree := by
    rw [hg_deg_eq]
    exact natDegree_pos_of_nonunit_factor hf_prim ⟨h₀, hfgh₀⟩ hg₀nu
  have hh_pos : 0 < h.natDegree := by
    rw [hh_deg_eq]
    exact natDegree_pos_of_nonunit_factor hf_prim ⟨g₀, mul_comm g₀ h₀ ▸ hfgh₀⟩ hh₀nu
  have hdeg_sum : f.natDegree = g.natDegree + h.natDegree := by
    rw [← Polynomial.natDegree_mul hg_monic.ne_zero hh_monic.ne_zero]
    exact congrArg Polynomial.natDegree hfg
  have hg_lt : g.natDegree < f.natDegree := by omega
  have hall_musser : ∀ i : Fin cert.numPrimes,
      HasSubsetDegreeSum
        (fun j ↦ ((cert.modFactors i j).map (Int.castRingHom (ZMod (cert.primes i)))).natDegree)
        g.natDegree := by
    intro i
    have : Fact (cert.primes i).Prime := ⟨cert.primes_prime i⟩
    have hlc_i : ¬ ((cert.primes i : ℤ) ∣ f.leadingCoeff) :=
      hf_monic.leadingCoeff ▸ prime_not_dvd_one_int (cert.primes_prime i)
    obtain ⟨Si, _, hSideg⟩ := exists_subset_normalizedFactors_eq hfg hlc_i
      (cert.prod_mod i) (cert.modFactors_irreducible i)
    exact ⟨Si, hSideg.symm⟩
  have hprod_p : f.map (Int.castRingHom (ZMod cert.p)) =
      (∏ j : Fin cert.numLiftFactors, cert.liftFactors j).map
        (Int.castRingHom (ZMod cert.p)) :=
    map_eq_of_dvd_mod (dvd_pow_self cert.p (by omega)) cert.prod_mod_pow
  have hlc_p : ¬ ((cert.p : ℤ) ∣ f.leadingCoeff) :=
    hf_monic.leadingCoeff ▸ prime_not_dvd_one_int cert.hp
  obtain ⟨S, hSnf, hSdeg_mod⟩ := exists_subset_normalizedFactors_eq hfg hlc_p
    hprod_p cert.liftFactors_irreducible_mod
  set G : ℤ[X] := ∏ j ∈ S, cert.liftFactors j
  set H : ℤ[X] := ∏ j ∈ Sᶜ, cert.liftFactors j
  have hG_monic : G.Monic :=
    Polynomial.monic_prod_of_monic S _ fun j _ ↦ cert.liftFactors_monic j
  have hH_monic : H.Monic :=
    Polynomial.monic_prod_of_monic Sᶜ _ fun j _ ↦ cert.liftFactors_monic j
  have hGH_eq : G * H = ∏ j : Fin cert.numLiftFactors, cert.liftFactors j := by
    simpa [G, H] using Finset.prod_mul_prod_compl S cert.liftFactors
  have hg_mod_p : g.map (Int.castRingHom (ZMod cert.p)) =
      G.map (Int.castRingHom (ZMod cert.p)) :=
    prod_liftFactors_eq_of_subset hg_monic cert.liftFactors_monic hSnf
  have hh_mod_p : h.map (Int.castRingHom (ZMod cert.p)) =
      H.map (Int.castRingHom (ZMod cert.p)) := by
    set φ : ℤ →+* ZMod cert.p := Int.castRingHom (ZMod cert.p)
    have hmul_eq : g.map φ * h.map φ = G.map φ * H.map φ := by
      rw [← Polynomial.map_mul, ← congrArg (Polynomial.map φ) hfg, hprod_p, ← hGH_eq,
        Polynomial.map_mul]
    rw [hg_mod_p] at hmul_eq
    exact mul_left_cancel₀ (hG_monic.map φ).ne_zero hmul_eq
  have hcop : IsCoprime (G.map (Int.castRingHom (ZMod cert.p)))
      (H.map (Int.castRingHom (ZMod cert.p))) := by
    have hsq_prod : Squarefree (G.map (Int.castRingHom (ZMod cert.p)) *
        H.map (Int.castRingHom (ZMod cert.p))) := by
      rw [← Polynomial.map_mul, hGH_eq, ← hprod_p]
      exact cert.squarefree_mod
    exact (IsRelPrime.of_squarefree_mul hsq_prod).isCoprime
  have hprod_pn : (g * h).map (Int.castRingHom (ZMod (cert.p ^ cert.n))) =
      (G * H).map (Int.castRingHom (ZMod (cert.p ^ cert.n))) := by
    rw [← congrArg (Polynomial.map (Int.castRingHom (ZMod (cert.p ^ cert.n)))) hfg, hGH_eq]
    exact cert.prod_mod_pow
  obtain ⟨hg_mod_pn, _⟩ := hensel_unique_monic cert.hp hn_pos hg_monic hG_monic
    hprod_pn hg_mod_p hh_mod_p hcop
  have hsym_eq : symModPoly (cert.p ^ cert.n) G = g :=
    symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by omega) hg_mod_pn
      (cert.factor_coeff_bound g ⟨h, hfg⟩)
  have hSdeg : ∑ j ∈ S, (cert.liftFactors j).natDegree = g.natDegree := by
    rw [hSdeg_mod]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ((cert.liftFactors_monic j).natDegree_map (Int.castRingHom (ZMod cert.p))).symm
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hSdeg
    omega
  have hS_proper : S ≠ Finset.univ := by
    intro huniv
    have hdeg_all : (∏ j : Fin cert.numLiftFactors, cert.liftFactors j).natDegree =
        ∑ j : Fin cert.numLiftFactors, (cert.liftFactors j).natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ cert.liftFactors_monic j
    have hf_deg_eq : f.natDegree =
        (∏ j : Fin cert.numLiftFactors, cert.liftFactors j).natDegree := by
      have h1 := hf_monic.natDegree_map (Int.castRingHom (ZMod cert.p))
      have h2 := (Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦
        cert.liftFactors_monic j).natDegree_map (Int.castRingHom (ZMod cert.p))
      rw [← h1, hprod_p, h2]
    rw [huniv] at hSdeg
    omega
  exact cert.subset_not_dvd g.natDegree hg_pos hg_lt hall_musser S hS_ne hS_proper hSdeg
    (hsym_eq ▸ ⟨h, hfg⟩)

/-- **The pre-Musser Certificate** (`C:preM`, `main.tex:128-136`): a prime `p` with `f mod p`
square-free (`main.tex:95`), an exponent `n`, and monic lifted factors `f_j ∈ ℤ[X]` satisfying
P.1–P.4. -/
@[ext]
structure PreMusserCert (f : ℤ[X]) where
  /-- Lifting prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : p.Prime
  /-- Lifting exponent `n`. -/
  n : ℕ
  /-- `f mod p` is square-free (`main.tex:95`). -/
  squarefree_mod : Squarefree (f.map (Int.castRingHom (ZMod p)))
  /-- Number of lifted factors. -/
  numFactors : ℕ
  /-- Lifted monic factors `f_j ∈ ℤ[X]`. -/
  factors : Fin numFactors → ℤ[X]
  /-- Each lifted factor `f_j` is monic in `ℤ[X]`. -/
  factors_monic : ∀ j, (factors j).Monic
  /-- P.1 (`main.tex:132`): `f ≡ ∏ f_j (mod p ^ n)`. -/
  prod_mod_pow :
    f.map (Int.castRingHom (ZMod (p ^ n))) =
      (∏ j : Fin numFactors, factors j).map (Int.castRingHom (ZMod (p ^ n)))
  /-- P.2 (`main.tex:133`): each `f_j mod p` is irreducible in `(ZMod p)[X]`. -/
  factors_irreducible_mod : ∀ j, Irreducible ((factors j).map (Int.castRingHom (ZMod p)))
  /-- P.3 (`main.tex:134`): any factor `g ∣ f` over `ℤ` has coefficients `< p ^ n / 2` in absolute
  value (`2 * |g_k| < p ^ n`). -/
  factor_coeff_bound : ∀ g : ℤ[X], g ∣ f → ∀ k : ℕ, 2 * |g.coeff k| < ((p ^ n : ℕ) : ℤ)
  /-- P.4 (`main.tex:135`): no proper nonempty subset of `{f_j}` has its symmetric product modulo
  `p ^ n` dividing `f`. -/
  subset_not_dvd : ∀ S : Finset (Fin numFactors), S.Nonempty → S ≠ Finset.univ →
    ¬ (symModPoly (p ^ n) (∏ j ∈ S, factors j) ∣ f)

/-- Every `PreMusserCert` embeds into `ComplexPostMusserCert` with zero auxiliary Musser primes
(`main.tex:149,154`). -/
def PreMusserCert.toComplexPostMusserCert {f : ℤ[X]} (cert : PreMusserCert f) :
    ComplexPostMusserCert f where
  p := cert.p
  hp := cert.hp
  n := cert.n
  squarefree_mod := cert.squarefree_mod
  numLiftFactors := cert.numFactors
  liftFactors := cert.factors
  liftFactors_monic := cert.factors_monic
  prod_mod_pow := cert.prod_mod_pow
  liftFactors_irreducible_mod := cert.factors_irreducible_mod
  factor_coeff_bound := cert.factor_coeff_bound
  numPrimes := 0
  primes := Fin.elim0
  primes_prime := fun i ↦ i.elim0
  numModFactors := Fin.elim0
  modFactors := fun i ↦ i.elim0
  prod_mod := fun i ↦ i.elim0
  modFactors_irreducible := fun i ↦ i.elim0
  subset_not_dvd := fun _ _ _ _ S hne hpr _ ↦ cert.subset_not_dvd S hne hpr

/-- Soundness of the pre-Musser Certificate (`C:preM`, `main.tex:128-136`): a monic polynomial
`f ∈ ℤ[X]` of positive degree admitting a `PreMusserCert` is irreducible in `ℤ[X]`. -/
theorem PreMusserCert.irreducible {f : ℤ[X]} (hf_monic : f.Monic) (hf_deg : 0 < f.natDegree)
    (cert : PreMusserCert f) : Irreducible f :=
  cert.toComplexPostMusserCert.irreducible hf_monic hf_deg

/-! ### Non-Monic Generalization of the pre-Musser Certificate -/

/-- Leading-coefficient-normalized pre-Musser certificate for arbitrary primitive (possibly
non-monic) polynomials `f ∈ ℤ[X]`: `f ≡ lc(f) · ∏ f_j (mod p ^ n)` with monic lifted factors
`f_j`, testing whether `symModPoly (p ^ n) (lc(f) · ∏_{j ∈ S} f_j)` divides `lc(f) · f`. -/
@[ext]
structure PreMusserNonMonicCert (f : ℤ[X]) where
  /-- Lifting prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : p.Prime
  /-- Lifting exponent `n`. -/
  n : ℕ
  /-- `p` does not divide `f.leadingCoeff` (`main.tex:95`). -/
  lc_not_dvd : ¬ ((p : ℤ) ∣ f.leadingCoeff)
  /-- `f mod p` is square-free (`main.tex:95`). -/
  squarefree_mod : Squarefree (f.map (Int.castRingHom (ZMod p)))
  /-- Number of lifted monic factors. -/
  numFactors : ℕ
  /-- Lifted monic factors `f_j ∈ ℤ[X]`. -/
  factors : Fin numFactors → ℤ[X]
  /-- Each lifted factor `f_j` is monic in `ℤ[X]`. -/
  factors_monic : ∀ j, (factors j).Monic
  /-- `f ≡ lc(f) · ∏ f_j (mod p ^ n)`. -/
  prod_mod_pow :
    f.map (Int.castRingHom (ZMod (p ^ n))) =
      (C f.leadingCoeff * ∏ j : Fin numFactors, factors j).map
        (Int.castRingHom (ZMod (p ^ n)))
  /-- Each `f_j mod p` is irreducible in `(ZMod p)[X]`. -/
  factors_irreducible_mod : ∀ j, Irreducible ((factors j).map (Int.castRingHom (ZMod p)))
  /-- Coefficient bound for scaled factors `lc(f) · g` (`2 * |lc(f) * g_k| < p ^ n`). -/
  factor_coeff_bound : ∀ g : ℤ[X], g ∣ f → ∀ k : ℕ,
    2 * |f.leadingCoeff * g.coeff k| < ((p ^ n : ℕ) : ℤ)
  /-- No proper nonempty subset of `{f_j}` has its `lc(f)`-scaled symmetric lift dividing
  `lc(f) · f`. -/
  subset_not_dvd : ∀ S : Finset (Fin numFactors), S.Nonempty → S ≠ Finset.univ →
    ¬ (symModPoly (p ^ n) (C f.leadingCoeff * ∏ j ∈ S, factors j) ∣ C f.leadingCoeff * f)

private lemma exists_int_mul_mod_eq_one {p n : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) :
    ∃ u : ℤ, ((u * a : ℤ) : ZMod (p ^ n)) = 1 := by
  have hcop_p : Nat.Coprime a.natAbs p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    exact ha (Int.natCast_dvd.mpr hd)
  have hcop : Nat.Coprime a.natAbs (p ^ n) := hcop_p.pow_right n
  have hcop_int : IsCoprime a ((p ^ n : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcop
  obtain ⟨u, v, huv⟩ := hcop_int
  refine ⟨u, ?_⟩
  have h1 : ((u * a + v * ((p ^ n : ℕ) : ℤ) : ℤ) : ZMod (p ^ n)) = 1 := by
    rw [huv, Int.cast_one]
  have hpn0 : ((p : ZMod (p ^ n)) ^ n) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa [Int.cast_add, Int.cast_mul, hpn0] using h1

private lemma monic_of_symModPoly_scaled {m : ℕ} (hm : 2 < m) {g : ℤ[X]} {u : ℤ}
    (hu : ((u * g.leadingCoeff : ℤ) : ZMod m) = 1) :
    (symModPoly m (C u * g)).Monic ∧
      (symModPoly m (C u * g)).natDegree = g.natDegree := by
  have : NeZero m := ⟨by omega⟩
  set s := symModPoly m (C u * g)
  have hs_le : ∀ k, g.natDegree < k → s.coeff k = 0 := by
    intro k hk
    rw [coeff_symModPoly, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
      mul_zero, Int.cast_zero, ZMod.valMinAbs_zero]
  have hs_top : s.coeff g.natDegree = 1 := by
    rw [coeff_symModPoly, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, hu,
      ZMod.valMinAbs_spec]
    refine ⟨by simp, ?_⟩
    exact ⟨by omega, by omega⟩
  have hdeg : s.natDegree = g.natDegree := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hs_le
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hs_top]
      exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hs_top]

/-- Soundness of the non-monic pre-Musser certificate for arbitrary primitive polynomials in
`ℤ[X]`. -/
theorem PreMusserNonMonicCert.irreducible {f : ℤ[X]} (hf_prim : f.IsPrimitive)
    (hf_deg : 0 < f.natDegree) (cert : PreMusserNonMonicCert f) : Irreducible f := by
  have : Fact cert.p.Prime := ⟨cert.hp⟩
  have hfu : ¬ IsUnit f := by
    intro hu
    have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hf_lc_ne : f.leadingCoeff ≠ 0 := by
    intro h0
    exact cert.lc_not_dvd (h0 ▸ dvd_zero _)
  have hpn_gt2 : 2 < cert.p ^ cert.n := by
    have hb := cert.factor_coeff_bound f dvd_rfl f.natDegree
    rw [Polynomial.coeff_natDegree] at hb
    have h1 : (1 : ℤ) ≤ |f.leadingCoeff * f.leadingCoeff| :=
      Int.one_le_abs (mul_ne_zero hf_lc_ne hf_lc_ne)
    omega
  have hn_pos : 1 ≤ cert.n := by
    by_contra h0
    have hn0 : cert.n = 0 := by omega
    rw [hn0, pow_zero] at hpn_gt2
    omega
  refine ⟨hfu, fun g h hfg ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hgnu, hhnu⟩ := hboth
  have hg_pos : 0 < g.natDegree := natDegree_pos_of_nonunit_factor hf_prim ⟨h, hfg⟩ hgnu
  have hh_pos : 0 < h.natDegree :=
    natDegree_pos_of_nonunit_factor hf_prim ⟨g, mul_comm g h ▸ hfg⟩ hhnu
  have hlc_mul : f.leadingCoeff = g.leadingCoeff * h.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul]
    exact congrArg Polynomial.leadingCoeff hfg
  have hg_lc_ndvd : ¬ ((cert.p : ℤ) ∣ g.leadingCoeff) := fun hd ↦
    cert.lc_not_dvd (hlc_mul ▸ dvd_mul_of_dvd_left hd _)
  have hh_lc_ndvd : ¬ ((cert.p : ℤ) ∣ h.leadingCoeff) := fun hd ↦
    cert.lc_not_dvd (hlc_mul ▸ dvd_mul_of_dvd_right hd _)
  obtain ⟨ug, hug⟩ := exists_int_mul_mod_eq_one (n := cert.n) cert.hp hg_lc_ndvd
  obtain ⟨uh, huh⟩ := exists_int_mul_mod_eq_one (n := cert.n) cert.hp hh_lc_ndvd
  set g₁ := symModPoly (cert.p ^ cert.n) (C ug * g)
  set h₁ := symModPoly (cert.p ^ cert.n) (C uh * h)
  obtain ⟨hg₁_monic, hg₁_deg⟩ := monic_of_symModPoly_scaled hpn_gt2 hug
  obtain ⟨hh₁_monic, hh₁_deg⟩ := monic_of_symModPoly_scaled hpn_gt2 huh
  have hugh : ((ug * uh * f.leadingCoeff : ℤ) : ZMod (cert.p ^ cert.n)) = 1 := by
    have : (ug * uh * f.leadingCoeff : ℤ) = (ug * g.leadingCoeff) * (uh * h.leadingCoeff) := by
      rw [hlc_mul]; ring
    rw [this, Int.cast_mul, hug, huh, one_mul]
  have hprod_g1h1_pn :
      (g₁ * h₁).map (Int.castRingHom (ZMod (cert.p ^ cert.n))) =
        (∏ j : Fin cert.numFactors, cert.factors j).map
          (Int.castRingHom (ZMod (cert.p ^ cert.n))) := by
    set ψ : ℤ →+* ZMod (cert.p ^ cert.n) := Int.castRingHom (ZMod (cert.p ^ cert.n))
    have hf_map : f.map ψ = g.map ψ * h.map ψ := by
      rw [← Polynomial.map_mul]
      exact congrArg (Polynomial.map ψ) hfg
    calc (g₁ * h₁).map ψ
        = g₁.map ψ * h₁.map ψ := Polynomial.map_mul ψ
      _ = (C ug * g).map ψ * (C uh * h).map ψ := by
          rw [map_symModPoly, map_symModPoly]
      _ = C (ψ (ug * uh)) * f.map ψ := by
          rw [hf_map]; simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]; ring
      _ = C (ψ (ug * uh)) *
            (C (ψ f.leadingCoeff) * (∏ j, cert.factors j).map ψ) := by
          rw [cert.prod_mod_pow, Polynomial.map_mul, Polynomial.map_C]
      _ = C (ψ (ug * uh * f.leadingCoeff)) * (∏ j, cert.factors j).map ψ := by
          rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul]
      _ = (∏ j, cert.factors j).map ψ := by
          have : ψ (ug * uh * f.leadingCoeff) = 1 := hugh
          rw [this, map_one, one_mul]
  have hprod_g1h1_p :
      (g₁ * h₁).map (Int.castRingHom (ZMod cert.p)) =
        (∏ j : Fin cert.numFactors, cert.factors j).map (Int.castRingHom (ZMod cert.p)) :=
    map_eq_of_dvd_mod (dvd_pow_self cert.p (by omega)) hprod_g1h1_pn
  have hlc_g1h1_p : ¬ ((cert.p : ℤ) ∣ (g₁ * h₁).leadingCoeff) :=
    (hg₁_monic.mul hh₁_monic).leadingCoeff ▸ prime_not_dvd_one_int cert.hp
  obtain ⟨S, hSnf, hSdeg_mod⟩ := exists_subset_normalizedFactors_eq rfl hlc_g1h1_p
    hprod_g1h1_p cert.factors_irreducible_mod
  set G : ℤ[X] := ∏ j ∈ S, cert.factors j
  set H : ℤ[X] := ∏ j ∈ Sᶜ, cert.factors j
  have hG_monic : G.Monic := Polynomial.monic_prod_of_monic S _ fun j _ ↦ cert.factors_monic j
  have hH_monic : H.Monic := Polynomial.monic_prod_of_monic Sᶜ _ fun j _ ↦ cert.factors_monic j
  have hGH_eq : G * H = ∏ j : Fin cert.numFactors, cert.factors j := by
    simpa [G, H] using Finset.prod_mul_prod_compl S cert.factors
  have hg1_mod_p : g₁.map (Int.castRingHom (ZMod cert.p)) =
      G.map (Int.castRingHom (ZMod cert.p)) :=
    prod_liftFactors_eq_of_subset hg₁_monic cert.factors_monic hSnf
  have hh1_mod_p : h₁.map (Int.castRingHom (ZMod cert.p)) =
      H.map (Int.castRingHom (ZMod cert.p)) := by
    set φ : ℤ →+* ZMod cert.p := Int.castRingHom (ZMod cert.p)
    have hmul_eq : g₁.map φ * h₁.map φ = G.map φ * H.map φ := by
      rw [← Polynomial.map_mul, hprod_g1h1_p, ← hGH_eq, Polynomial.map_mul]
    rw [hg1_mod_p] at hmul_eq
    exact mul_left_cancel₀ (hG_monic.map φ).ne_zero hmul_eq
  have hcop : IsCoprime (G.map (Int.castRingHom (ZMod cert.p)))
      (H.map (Int.castRingHom (ZMod cert.p))) := by
    set φ : ℤ →+* ZMod cert.p := Int.castRingHom (ZMod cert.p)
    have hprod_f_p : f.map φ = C (φ f.leadingCoeff) * (G.map φ * H.map φ) := by
      have h1 := map_eq_of_dvd_mod (dvd_pow_self cert.p (by omega)) cert.prod_mod_pow
      rw [h1, ← hGH_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    have hsq_GH : Squarefree (G.map φ * H.map φ) :=
      cert.squarefree_mod.squarefree_of_dvd ⟨C (φ f.leadingCoeff), by rw [mul_comm, hprod_f_p]⟩
    exact (IsRelPrime.of_squarefree_mul hsq_GH).isCoprime
  obtain ⟨hg1_mod_pn, _⟩ := hensel_unique_monic cert.hp hn_pos hg₁_monic hG_monic
    (hGH_eq ▸ hprod_g1h1_pn) hg1_mod_p hh1_mod_p hcop
  have hscaled_mod :
      (C h.leadingCoeff * g).map (Int.castRingHom (ZMod (cert.p ^ cert.n))) =
        (C f.leadingCoeff * G).map (Int.castRingHom (ZMod (cert.p ^ cert.n))) := by
    set ψ : ℤ →+* ZMod (cert.p ^ cert.n) := Int.castRingHom (ZMod (cert.p ^ cert.n))
    calc (C h.leadingCoeff * g).map ψ
        = C (ψ h.leadingCoeff) * (C (ψ (ug * g.leadingCoeff)) * g.map ψ) := by
          have : ψ (ug * g.leadingCoeff) = 1 := hug
          rw [this, map_one, one_mul, Polynomial.map_mul, Polynomial.map_C]
      _ = C (ψ f.leadingCoeff) * (C ug * g).map ψ := by
          rw [hlc_mul]
          simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
          ring
      _ = C (ψ f.leadingCoeff) * g₁.map ψ := by rw [map_symModPoly]
      _ = C (ψ f.leadingCoeff) * G.map ψ := by rw [hg1_mod_pn]
      _ = (C f.leadingCoeff * G).map ψ := by rw [Polynomial.map_mul, Polynomial.map_C]
  have hbound_scaled : ∀ k, 2 * |(C h.leadingCoeff * g).coeff k| < ((cert.p ^ cert.n : ℕ) : ℤ) := by
    intro k
    rw [Polynomial.coeff_C_mul, abs_mul]
    have hg_lc_ge1 : (1 : ℤ) ≤ |g.leadingCoeff| := by
      refine Int.one_le_abs ?_
      intro h0
      exact hg_lc_ndvd (h0 ▸ dvd_zero _)
    have hle : |h.leadingCoeff| * |g.coeff k| ≤ |f.leadingCoeff * g.coeff k| := by
      rw [hlc_mul, abs_mul, abs_mul, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hg_lc_ge1
    have hb := cert.factor_coeff_bound g ⟨h, hfg⟩ k
    linarith
  have hsym_eq : symModPoly (cert.p ^ cert.n) (C f.leadingCoeff * G) = C h.leadingCoeff * g :=
    symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by omega) hscaled_mod hbound_scaled
  have hdvd_cf : C h.leadingCoeff * g ∣ C f.leadingCoeff * f := by
    refine ⟨C g.leadingCoeff * h, ?_⟩
    rw [hlc_mul, map_mul]
    calc C g.leadingCoeff * C h.leadingCoeff * f
        = C g.leadingCoeff * C h.leadingCoeff * (g * h) := by rw [hfg]
      _ = C h.leadingCoeff * g * (C g.leadingCoeff * h) := by ring
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, hg₁_deg] at hSdeg_mod
    omega
  have hS_proper : S ≠ Finset.univ := by
    intro huniv
    have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_pos
    have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_pos
    have hf_deg_eq : f.natDegree = g.natDegree + h.natDegree := by
      rw [← Polynomial.natDegree_mul hg0 hh0]
      exact congrArg Polynomial.natDegree hfg
    have hprod_deg : (∏ j : Fin cert.numFactors, cert.factors j).natDegree =
        ∑ j : Fin cert.numFactors, (cert.factors j).natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ cert.factors_monic j
    have hg1_deg_all : g.natDegree =
        ∑ j : Fin cert.numFactors, (cert.factors j).natDegree := by
      rw [← hg₁_deg, hSdeg_mod, huniv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (cert.factors_monic j).natDegree_map (Int.castRingHom (ZMod cert.p))
    have hprod_deg_eq : f.natDegree =
        (∏ j : Fin cert.numFactors, cert.factors j).natDegree := by
      set φ : ℤ →+* ZMod cert.p := Int.castRingHom (ZMod cert.p)
      have hf_lc0 : φ f.leadingCoeff ≠ 0 := fun h0 ↦
        cert.lc_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff cert.p).mp h0)
      have h1 : (f.map φ).natDegree = f.natDegree :=
        Polynomial.natDegree_map_eq_iff.mpr (Or.inl hf_lc0)
      have h2 := (Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦
        cert.factors_monic j).natDegree_map φ
      have h3 := map_eq_of_dvd_mod (dvd_pow_self cert.p (by omega)) cert.prod_mod_pow
      rw [← h1, h3, Polynomial.map_mul, Polynomial.map_C, Polynomial.natDegree_C_mul hf_lc0, h2]
    omega
  exact cert.subset_not_dvd S hS_ne hS_proper (hsym_eq ▸ hdvd_cf)

/-! ### Compiling Counterexamples for Section 3.2 (`C:preM`, `main.tex:128-136`) -/

private lemma dvd_X_sq_sub_one_coeff_abs_le_one {g : ℤ[X]}
    (hg : g ∣ (X ^ 2 - 1 : ℤ[X])) (k : ℕ) : |g.coeff k| ≤ 1 := by
  have hfac : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
  have hX1_irr : Irreducible (X - 1 : ℤ[X]) :=
    (Polynomial.monic_X_sub_C 1).irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C 1)
  have hX2_irr : Irreducible (X + 1 : ℤ[X]) :=
    (Polynomial.monic_X_add_C 1).irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1)
  have hX1_prime : Prime (X - 1 : ℤ[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hX1_irr
  have hg_cases : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
      (g = C u ∨ g = C u * (X - 1) ∨ g = C u * (X + 1) ∨ g = C u * (X ^ 2 - 1)) := by
    obtain ⟨h, hgh⟩ := hg
    have hdiv_prod : g * h = (X - 1) * (X + 1) := by rw [← hgh, hfac]
    have h1_dvd : (X - 1 : ℤ[X]) ∣ g * h := ⟨X + 1, hdiv_prod⟩
    have hunit_C : ∀ q : ℤ[X], IsUnit q → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ q = C u := by
      intro q hq
      obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.mp hq
      exact ⟨u, Int.isUnit_iff.mp hu.1, hu.2.symm⟩
    rcases hX1_prime.dvd_or_dvd h1_dvd with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have hcancel : a * h = X + 1 :=
        mul_left_cancel₀ hX1_prime.ne_zero (by linear_combination hdiv_prod)
      rcases hX2_irr.isUnit_or_isUnit hcancel.symm with hau | hhu
      · obtain ⟨u, hu, rfl⟩ := hunit_C a hau
        exact ⟨u, hu, Or.inr (Or.inl (mul_comm _ _))⟩
      · obtain ⟨v, hv, rfl⟩ := hunit_C h hhu
        have ha_eq : a = C v * (X + 1) := by
          rcases hv with rfl | rfl
          · simpa using hcancel
          · have : -a = X + 1 := by simpa using hcancel
            have : a = -(X + 1) := by linear_combination -this
            simpa using this
        refine ⟨v, hv, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [ha_eq, hfac]
        ring
    · have hcancel : g * a = X + 1 :=
        mul_left_cancel₀ hX1_prime.ne_zero (by linear_combination hdiv_prod)
      rcases hX2_irr.isUnit_or_isUnit hcancel.symm with hgu | hau
      · obtain ⟨u, hu, rfl⟩ := hunit_C g hgu
        exact ⟨u, hu, Or.inl rfl⟩
      · obtain ⟨v, hv, rfl⟩ := hunit_C a hau
        have hg_eq : g = C v * (X + 1) := by
          rcases hv with rfl | rfl
          · simpa using hcancel
          · have : -g = X + 1 := by simpa using hcancel
            have : g = -(X + 1) := by linear_combination -this
            simpa using this
        exact ⟨v, hv, Or.inr (Or.inr (Or.inl hg_eq))⟩
  obtain ⟨u, hu, hg_eq⟩ := hg_cases
  have habs_u : |u| = 1 := by rcases hu with rfl | rfl <;> decide
  rcases hg_eq with rfl | rfl | rfl | rfl
  · rw [Polynomial.coeff_C]; split_ifs <;> simp [habs_u]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- Counterexample showing that assertions P.1–P.4 (`C:preM`, `main.tex:128-136`) do not imply
irreducibility without requiring the lifted factors `f_j` to be monic (even when `f = X^2 - 1` is
monic, primitive, square-free over `ℤ`, and square-free modulo `p = 5`):
taking `p = 5`, `n = 2`, `f_0 = 2X - 2`, `f_1 = 13X + 13` satisfies P.1–P.4 literally, yet
`X^2 - 1 = (X - 1)(X + 1)` is reducible in `ℤ[X]`. -/
theorem preMusser_without_monic_counterexample :
    let f : ℤ[X] := X ^ 2 - 1
    let p : ℕ := 5
    let n : ℕ := 2
    let factors : Fin 2 → ℤ[X] := fun j ↦ if j = 0 then 2 * X - 2 else 13 * X + 13
    f.Monic ∧ f.IsPrimitive ∧ 0 < f.natDegree ∧
      p.Prime ∧ ¬ ((p : ℤ) ∣ f.leadingCoeff) ∧
      Squarefree (f.map (Int.castRingHom (ZMod p))) ∧
      (f.map (Int.castRingHom (ZMod (p ^ n))) =
        (∏ j : Fin 2, factors j).map (Int.castRingHom (ZMod (p ^ n)))) ∧
      (∀ j : Fin 2, Irreducible ((factors j).map (Int.castRingHom (ZMod p)))) ∧
      (∀ g : ℤ[X], g ∣ f → ∀ k : ℕ, 2 * |g.coeff k| < ((p ^ n : ℕ) : ℤ)) ∧
      (∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ →
        ¬ (symModPoly (p ^ n) (∏ j ∈ S, factors j) ∣ f)) ∧
      ¬ Irreducible f := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hf_monic : (X ^ 2 - 1 : ℤ[X]).Monic :=
    (Polynomial.monic_X_pow 2).sub_of_left (by simp)
  have hf_deg : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
    compute_degree!
  refine ⟨hf_monic, hf_monic.isPrimitive, by omega, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_monic.leadingCoeff]; decide
  · -- `X^2 - 1` is square-free modulo `5` via `λ f + μ f' = 1`
    have hmap : (X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) = (X ^ 2 - 1 : (ZMod 5)[X]) := by
      simp
    rw [hmap]
    refine squarefree_of_bezout_derivative (lam := (-1 : (ZMod 5)[X])) (mu := 3 * X) ?_
    have hd : derivative (X ^ 2 - 1 : (ZMod 5)[X]) = 2 * X := by
      simp; ring
    rw [hd]
    have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) from (map_ofNat C 5).symm,
        show (5 : ZMod 5) = ((5 : ℕ) : ZMod 5) from rfl, ZMod.natCast_self, map_zero]
    calc (-1 : (ZMod 5)[X]) * (X ^ 2 - 1) + 3 * X * (2 * X)
        = 5 * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h5]; ring
  · -- P.1: `(2X - 2)(13X + 13) = 26(X^2 - 1) ≡ X^2 - 1 (mod 25)`
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have h26 : ((26 : ℤ) : ZMod 25) = 1 := by decide
    have hmul : (2 * X - 2 : ℤ[X]) * (13 * X + 13) = C 26 * (X ^ 2 - 1) := by
      simp only [map_ofNat]
      ring
    rw [hmul, Polynomial.map_mul, Polynomial.map_C]
    change (X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 25)) =
      C ((26 : ℤ) : ZMod 25) * (X ^ 2 - 1 : ℤ[X]).map (Int.castRingHom (ZMod 25))
    rw [h26, map_one, one_mul]
  · -- P.2: `2X - 2` and `13X + 13` are degree-1 (hence irreducible) modulo `5`
    intro j
    fin_cases j
    · have h2 : (2 : ZMod 5) ≠ 0 := by
        rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
        decide
      have heq : (2 * X - 2 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
          C (2 : ZMod 5) * (X - 1) := by
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
          show (2 : (ZMod 5)[X]) = C (2 : ZMod 5) from (map_ofNat C 2).symm]
        ring
      change Irreducible ((2 * X - 2 : ℤ[X]).map (Int.castRingHom (ZMod 5)))
      rw [heq]
      refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [Polynomial.degree_C_mul h2]
      simpa only [map_one] using Polynomial.degree_X_sub_C (1 : ZMod 5)
    · have h13 : (13 : ZMod 5) ≠ 0 := by
        rw [show (13 : ZMod 5) = ((13 : ℕ) : ZMod 5) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
        decide
      have heq : (13 * X + 13 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
          C (13 : ZMod 5) * (X + 1) := by
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
          show (13 : (ZMod 5)[X]) = C (13 : ZMod 5) from (map_ofNat C 13).symm]
        ring
      change Irreducible ((13 * X + 13 : ℤ[X]).map (Int.castRingHom (ZMod 5)))
      rw [heq]
      refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [Polynomial.degree_C_mul h13]
      simpa only [map_one] using Polynomial.degree_X_add_C (1 : ZMod 5)
  · -- P.3: every factor of `X^2 - 1` has `|g_k| ≤ 1`, so `2 * |g_k| < 25`
    intro g hg k
    have hle := dvd_X_sq_sub_one_coeff_abs_le_one hg k
    norm_num at hle ⊢
    omega
  · -- P.4: neither `{0}` (`2X - 2`) nor `{1}` (`-12X - 12`) divides `X^2 - 1` in `ℤ[X]`
    intro S hne hpr
    have hS_cases : S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · exfalso; apply hpr; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
    rcases hS_cases with rfl | rfl
    · simp only [Finset.prod_singleton, ↓reduceIte]
      have hlift : symModPoly (5 ^ 2) (2 * X - 2 : ℤ[X]) = 2 * X - 2 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) rfl fun k ↦ ?_
        rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      rw [hlift]
      rintro ⟨q, hq⟩
      have h0 := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, Polynomial.coeff_ofNat_zero,
        mul_zero, zero_sub, ↓reduceIte] at h0
      omega
    · simp only [Finset.prod_singleton, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have hlift : symModPoly (5 ^ 2) (13 * X + 13 : ℤ[X]) = -12 * X - 12 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) ?_ fun k ↦ ?_
        · ext k
          rcases k with _ | _ | k
          · simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_add,
              Polynomial.mul_coeff_zero, Polynomial.coeff_neg, Polynomial.coeff_ofNat_zero,
              Polynomial.coeff_X_zero, mul_zero, zero_sub, zero_add]
            decide
          · simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_add,
              Polynomial.coeff_neg, Polynomial.coeff_mul_X, Polynomial.coeff_ofNat_zero,
              Polynomial.coeff_ofNat_succ, sub_zero, add_zero]
            decide
          · simp [Polynomial.coeff_X]
        · rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      rw [hlift]
      rintro ⟨q, hq⟩
      have h0 := congrArg (fun r : ℤ[X] ↦ r.coeff 0) hq
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        Polynomial.mul_coeff_zero, Polynomial.coeff_neg, Polynomial.coeff_X_zero,
        Polynomial.coeff_ofNat_zero, mul_zero, zero_sub, ↓reduceIte] at h0
      omega
  · -- `X^2 - 1 = (X - 1)(X + 1)` is reducible in `ℤ[X]`
    intro hirr
    have hfac : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X - 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
      omega

private lemma dvd_X_sq_add_sixteen_X_coeff_abs_le {g : ℤ[X]}
    (hg : g ∣ (X ^ 2 + 16 * X : ℤ[X])) (k : ℕ) : |g.coeff k| ≤ 16 := by
  have hfac : (X ^ 2 + 16 * X : ℤ[X]) = X * (X + 16) := by ring
  have hX_irr : Irreducible (X : ℤ[X]) :=
    Polynomial.monic_X.irreducible_of_degree_eq_one Polynomial.degree_X
  have hX16_irr : Irreducible (X + 16 : ℤ[X]) :=
    (Polynomial.monic_X_add_C 16).irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 16)
  have hX_prime : Prime (X : ℤ[X]) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hX_irr
  have hg_cases : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
      (g = C u ∨ g = C u * X ∨ g = C u * (X + 16) ∨ g = C u * (X ^ 2 + 16 * X)) := by
    obtain ⟨h, hgh⟩ := hg
    have hdiv_prod : g * h = X * (X + 16) := by rw [← hgh, hfac]
    have h1_dvd : (X : ℤ[X]) ∣ g * h := ⟨X + 16, hdiv_prod⟩
    have hunit_C : ∀ q : ℤ[X], IsUnit q → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ q = C u := by
      intro q hq
      obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.mp hq
      exact ⟨u, Int.isUnit_iff.mp hu.1, hu.2.symm⟩
    rcases hX_prime.dvd_or_dvd h1_dvd with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have hcancel : a * h = X + 16 :=
        mul_left_cancel₀ hX_prime.ne_zero (by linear_combination hdiv_prod)
      rcases hX16_irr.isUnit_or_isUnit hcancel.symm with hau | hhu
      · obtain ⟨u, hu, rfl⟩ := hunit_C a hau
        exact ⟨u, hu, Or.inr (Or.inl (mul_comm _ _))⟩
      · obtain ⟨v, hv, rfl⟩ := hunit_C h hhu
        have ha_eq : a = C v * (X + 16) := by
          rcases hv with rfl | rfl
          · simpa using hcancel
          · have : -a = X + 16 := by simpa using hcancel
            have : a = -(X + 16) := by linear_combination -this
            simpa using this
        refine ⟨v, hv, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [ha_eq, hfac]
        ring
    · have hcancel : g * a = X + 16 :=
        mul_left_cancel₀ hX_prime.ne_zero (by linear_combination hdiv_prod)
      rcases hX16_irr.isUnit_or_isUnit hcancel.symm with hgu | hau
      · obtain ⟨u, hu, rfl⟩ := hunit_C g hgu
        exact ⟨u, hu, Or.inl rfl⟩
      · obtain ⟨v, hv, rfl⟩ := hunit_C a hau
        have hg_eq : g = C v * (X + 16) := by
          rcases hv with rfl | rfl
          · simpa using hcancel
          · have : -g = X + 16 := by simpa using hcancel
            have : g = -(X + 16) := by linear_combination -this
            simpa using this
        exact ⟨v, hv, Or.inr (Or.inr (Or.inl hg_eq))⟩
  obtain ⟨u, hu, hg_eq⟩ := hg_cases
  have habs_u : |u| = 1 := by rcases hu with rfl | rfl <;> decide
  rcases hg_eq with rfl | rfl | rfl | rfl
  · rw [Polynomial.coeff_C]; split_ifs <;> simp [habs_u]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
  · rw [Polynomial.coeff_C_mul, abs_mul, habs_u, one_mul]
    rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Counterexample demonstrating the necessity of the Section 2 Step 1 hypothesis that `f mod p` is
square-free (`main.tex:95`): taking `f = X^2 + 16X = X(X + 16)`, `p = 2`, `n = 6` (`p^n = 64`),
and monic factors `f_0 = f_1 = X + 8`, assertions P.1–P.4 all hold with monic `f` and monic `f_j`,
yet `f` is reducible in `ℤ[X]`. -/
theorem preMusser_without_squarefree_counterexample :
    let f : ℤ[X] := X ^ 2 + 16 * X
    let p : ℕ := 2
    let n : ℕ := 6
    let factors : Fin 2 → ℤ[X] := fun _ ↦ X + 8
    f.Monic ∧ f.IsPrimitive ∧ 0 < f.natDegree ∧ p.Prime ∧
      (∀ j : Fin 2, (factors j).Monic) ∧
      (f.map (Int.castRingHom (ZMod (p ^ n))) =
        (∏ j : Fin 2, factors j).map (Int.castRingHom (ZMod (p ^ n)))) ∧
      (∀ j : Fin 2, Irreducible ((factors j).map (Int.castRingHom (ZMod p)))) ∧
      (∀ g : ℤ[X], g ∣ f → ∀ k : ℕ, 2 * |g.coeff k| < ((p ^ n : ℕ) : ℤ)) ∧
      (∀ S : Finset (Fin 2), S.Nonempty → S ≠ Finset.univ →
        ¬ (symModPoly (p ^ n) (∏ j ∈ S, factors j) ∣ f)) ∧
      ¬ Irreducible f := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  have hf_monic : (X ^ 2 + 16 * X : ℤ[X]).Monic := by
    refine (Polynomial.monic_X_pow 2).add_of_left ?_
    have : (16 * X : ℤ[X]).degree ≤ 1 := by compute_degree!
    exact this.trans_lt (by simp)
  have hf_deg : (X ^ 2 + 16 * X : ℤ[X]).natDegree = 2 := by compute_degree!
  refine ⟨hf_monic, hf_monic.isPrimitive, by omega, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact Polynomial.monic_X_add_C 8
  · rw [Fin.prod_univ_two]
    have hmul : (X + 8 : ℤ[X]) * (X + 8) = (X ^ 2 + 16 * X) + C 64 := by
      simp only [map_ofNat]; ring
    have h64 : (Int.castRingHom (ZMod (2 ^ 6))) 64 = 0 := by decide
    symm
    rw [hmul, Polynomial.map_add, Polynomial.map_C, h64, map_zero, add_zero]
  · intro _
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
    refine Polynomial.irreducible_of_degree_eq_one ?_
    have heq : (X + 8 : (ZMod 2)[X]) = X + C (8 : ZMod 2) := by
      rw [show (8 : (ZMod 2)[X]) = C (8 : ZMod 2) from (map_ofNat C 8).symm]
    rw [heq]
    exact Polynomial.degree_X_add_C (8 : ZMod 2)
  · intro g hg k
    have hle := dvd_X_sq_add_sixteen_X_coeff_abs_le hg k
    norm_num at hle ⊢
    omega
  · intro S hne hpr
    have hS_cases : S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · exfalso; apply hpr; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
    have hlift : symModPoly (2 ^ 6) (X + 8 : ℤ[X]) = X + 8 := by
      refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) rfl fun k ↦ ?_
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
    have hndvd : ¬ ((X + 8 : ℤ[X]) ∣ X ^ 2 + 16 * X) := by
      rintro ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval (-8)) hq
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat] at hev
      norm_num at hev
    rcases hS_cases with rfl | rfl <;>
    · simp only [Finset.prod_singleton, hlift]
      exact hndvd
  · intro hirr
    have hfac : (X ^ 2 + 16 * X : ℤ[X]) = X * (X + 16) := by ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at h0
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X + 16 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 16
      omega

end Papers.arxiv_2409_09533
