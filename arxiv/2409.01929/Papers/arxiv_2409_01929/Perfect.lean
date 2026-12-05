module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01929.Defs
public import Papers.arxiv_2409_01929.PerfectBasic

import PaperLib.Combinatorics.StructuralDecomposition.Cograph

/-!
# Perfect gcd-Graphs over Polynomial Rings

This module formalizes the polynomial gcd-graph perfection results in Section 7 of Mináč, Nguyen,
and Tân (*On the gcd-graphs over polynomial rings*, arXiv:2409.01929) under standard Lean axioms
(without the Strong Perfect Graph Theorem):

* Corollary 7.2 (`unitary_gcdGraph_isPerfect_iff`, `cor:unitary_perfect`): characterization of
  perfection for unitary Cayley graphs `gcdGraph f {1}` on `K[X] / (f)`.
* Proposition 7.3 (`inducedIdealIso_unitary_of_maximal`,
  `not_isPerfect_of_polyOmega_div_ge_three`, `prop:induced_perfect_p_count`): induced unitary
  Cayley subgraph on a maximal divisor ideal and the `ω(f/g) ≥ 3` non-perfection criterion.
* Proposition 7.4 (`not_isPerfect_of_card_ge_three_coprime`, `prop:perfect_k_3`): non-perfection
  when `D` consists of `k ≥ 3` pairwise coprime divisors of degree `≥ 1` over `|K| ≠ 2`.
* Proposition 7.5 (`not_isPerfect_of_two_coprime_omega`, `prop:perfect_k_2`): non-perfection for
  `D = {f₁, f₂}` coprime with `ω(f₁) ≥ 2`, `ω(f₂) ≥ 1`, and `|K| ≠ 2`.
* Remark 7.7(1) (`gcdGraph_two_irreducible_eq_compl`, `isPerfect_two_irreducible_product`):
  complement identity and perfection of `gcdGraph (p₁ * p₂) {p₁, p₂}` for distinct monic
  irreducible polynomials `p₁, p₂`.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

/-! ### Polynomial Arithmetic Helpers -/

section PolynomialSection

variable {K : Type*} [Field K]

/-- Divisors of coprime elements remain coprime. -/
private lemma isCoprime_of_dvd {R : Type*} [CommRing R] {a b a' b' : R}
    (h : IsCoprime a b) (ha : a' ∣ a) (hb : b' ∣ b) : IsCoprime a' b' := by
  obtain ⟨u, v, huv⟩ := h; obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
  exact ⟨u * r, v * s, by linear_combination huv⟩

/-- Multiplicativity of `polyGcd` in the second argument for coprime monic moduli. -/
private lemma polyGcd_mul_right_of_isCoprime {p a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (hcop : IsCoprime a b) : polyGcd p (a * b) = polyGcd p a * polyGcd p b := by
  refine monic_eq_of_associated (polyGcd_monic_of_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero))
    ((polyGcd_monic_of_ne_zero ha.ne_zero).mul (polyGcd_monic_of_ne_zero hb.ne_zero))
    (associated_of_dvd_dvd ?_ ?_)
  · set d := polyGcd p (a * b); set g₁ := polyGcd d a
    have hg1m : g₁.Monic := polyGcd_monic_of_ne_zero ha.ne_zero
    have ⟨q, hq⟩ : g₁ ∣ d := polyGcd_dvd_left d a
    have ⟨a', ha'⟩ : g₁ ∣ a := polyGcd_dvd_right d a
    have ha'0 : a' ≠ 0 := fun h0 ↦ ha.ne_zero (by rw [ha', h0, mul_zero])
    have hcop_qa' : IsCoprime q a' := by
      rw [← polyGcd_eq_one_iff_isCoprime ha'0]
      have hdiv : g₁ * polyGcd q a' ∣ g₁ := dvd_polyGcd
        (hq ▸ mul_dvd_mul_left g₁ (polyGcd_dvd_left q a'))
        (ha' ▸ mul_dvd_mul_left g₁ (polyGcd_dvd_right q a'))
      exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero ha'0)
        ((mul_dvd_mul_iff_left hg1m.ne_zero).mp (by simpa using hdiv))
    have hq_b : q ∣ b := hcop_qa'.dvd_of_dvd_mul_left <| (mul_dvd_mul_iff_left hg1m.ne_zero).mp <|
      by rw [← hq, ← mul_assoc, ← ha']; exact polyGcd_dvd_right p (a * b)
    have hq_d : q ∣ d := hq ▸ dvd_mul_left q g₁
    rw [hq]
    exact mul_dvd_mul
      (dvd_polyGcd (dvd_trans (polyGcd_dvd_left d a) (polyGcd_dvd_left p (a * b)))
        (polyGcd_dvd_right d a))
      (dvd_polyGcd (dvd_trans hq_d (polyGcd_dvd_left p (a * b))) hq_b)
  · have hcg := isCoprime_of_dvd hcop (polyGcd_dvd_right p a) (polyGcd_dvd_right p b)
    exact dvd_polyGcd (hcg.mul_dvd (polyGcd_dvd_left p a) (polyGcd_dvd_left p b))
      (mul_dvd_mul (polyGcd_dvd_right p a) (polyGcd_dvd_right p b))

/-- A monic polynomial dividing a monic polynomial has monic quotient. -/
private lemma monic_div_of_dvd {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f) :
    (f / g).Monic ∧ g * (f / g) = f := by
  have hmul : g * (f / g) = f := by
    obtain ⟨q, hq⟩ := hgf; rw [hq, mul_div_cancel_left₀ q hg.ne_zero]
  have hlc : g.leadingCoeff * (f / g).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, hmul, hf.leadingCoeff]
  rw [hg.leadingCoeff, one_mul] at hlc; exact ⟨hlc, hmul⟩

/-- An irreducible monic polynomial `p` not dividing `q` is coprime to `q`. -/
private lemma isCoprime_of_irreducible_not_dvd {p q : K[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hq : q ≠ 0) (hndvd : ¬ p ∣ q) : IsCoprime p q := by
  rw [← polyGcd_eq_one_iff_isCoprime hq]
  rcases hirr.dvd_iff.mp (polyGcd_dvd_left p q) with hu | hass
  · exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hq) (isUnit_iff_dvd_one.mp hu)
  · exact absurd (monic_eq_of_associated hp (polyGcd_monic_of_ne_zero hq) hass ▸
      polyGcd_dvd_right p q) hndvd

/-- Every normalized factor of `f` is monic and irreducible. -/
private lemma monic_and_irreducible_of_mem_normalizedFactors [DecidableEq K] {f p : K[X]}
    (hp : p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset) :
    p.Monic ∧ Irreducible p := by
  have hmem := Multiset.mem_toFinset.mp hp
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
  exact ⟨(by rw [← UniqueFactorizationMonoid.normalize_normalized_factor p hmem]
             exact Polynomial.monic_normalize hirr.ne_zero), hirr⟩

/-- A monic polynomial `f` has `polyOmega f = 0` iff `f = 1`. -/
private lemma polyOmega_eq_zero_iff {f : K[X]} (hf : f.Monic) : polyOmega f = 0 ↔ f = 1 := by
  classical
  rw [polyOmega_def, Finset.card_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hms : UniqueFactorizationMonoid.normalizedFactors f = 0 := by
    ext p; by_contra hne
    have hmem : p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      simp only [Multiset.count_zero] at hne; omega
    rw [h] at hmem; exact Finset.notMem_empty p hmem
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
  rw [hms, Multiset.prod_zero] at hprod
  exact monic_eq_of_associated hf Polynomial.monic_one hprod.symm

/-- `polyOmega` is monotone under divisibility of nonzero polynomials. -/
private lemma polyOmega_le_of_dvd {a b : K[X]} (hb : b ≠ 0) (hab : a ∣ b) :
    polyOmega a ≤ polyOmega b := by
  classical
  rw [polyOmega_def, polyOmega_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  have ⟨hpm, hpirr⟩ := monic_and_irreducible_of_mem_normalizedFactors hp
  obtain ⟨q, hqmem, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb hpirr
    (dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hp)) hab)
  have hqm := (monic_and_irreducible_of_mem_normalizedFactors (Multiset.mem_toFinset.mpr hqmem)).1
  exact Multiset.mem_toFinset.mpr ((monic_eq_of_associated hpm hqm hass) ▸ hqmem)

/-- `polyOmega (a * b) = polyOmega a + polyOmega b` for coprime nonzero polynomials. -/
private lemma polyOmega_mul_of_isCoprime {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b) : polyOmega (a * b) = polyOmega a + polyOmega b := by
  classical
  rw [polyOmega_def, polyOmega_def, polyOmega_def,
    UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.toFinset_add]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_)
  obtain ⟨u, v, huv⟩ := hcop
  exact (monic_and_irreducible_of_mem_normalizedFactors hpa).2.not_isUnit (isUnit_of_dvd_one
    (huv ▸ dvd_add (dvd_mul_of_dvd_right (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hpa)) u)
      (dvd_mul_of_dvd_right (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mp hpb)) v)))

/-- Factoring out the `p`-primary part of a monic polynomial `f`. -/
private lemma poly_factor_out_prime_pow [DecidableEq K] {f : K[X]} (p : K[X]) (hf : f.Monic)
    (hp : p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset) :
    ∃ (e : ℕ) (q : K[X]),
      p.Monic ∧ Irreducible p ∧ 1 ≤ e ∧ q.Monic ∧ f = p ^ e * q ∧ IsCoprime (p ^ e) q ∧
      (UniqueFactorizationMonoid.normalizedFactors q).toFinset =
        (UniqueFactorizationMonoid.normalizedFactors f).toFinset.erase p := by
  obtain ⟨hpmon, hpirr⟩ := monic_and_irreducible_of_mem_normalizedFactors hp
  let e := (UniqueFactorizationMonoid.normalizedFactors f).count p
  have he : 1 ≤ e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  have hpe_dvd : p ^ e ∣ f := by
    have hprod_dvd := Multiset.prod_dvd_prod_of_le
      (Multiset.le_count_iff_replicate_le.mp (le_refl e))
    rw [Multiset.prod_replicate] at hprod_dvd
    exact dvd_trans hprod_dvd (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).dvd
  obtain ⟨hq_mon, hmul⟩ := monic_div_of_dvd hf (hpmon.pow e) hpe_dvd
  set q := f / p ^ e
  have hnot_dvd : ¬ p ∣ q := fun hpq ↦ by
    obtain ⟨r, hr⟩ : p ^ (e + 1) ∣ f := by
      rw [← hmul, pow_succ]; exact mul_dvd_mul_left (p ^ e) hpq
    have hr0 : r ≠ 0 := fun h ↦ hf.ne_zero (by rw [hr, h, mul_zero])
    have hnf : UniqueFactorizationMonoid.normalizedFactors f =
        Multiset.replicate (e + 1) p + UniqueFactorizationMonoid.normalizedFactors r := by
      rw [hr, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hpirr.ne_zero) hr0,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hpirr,
        normalize_eq_self_of_monic hpmon, Multiset.nsmul_singleton]
    have hcnt := congrArg (Multiset.count p) hnf
    rw [Multiset.count_add, Multiset.count_replicate_self] at hcnt
    change e = (e + 1) + _ at hcnt; omega
  have hcop : IsCoprime (p ^ e) q :=
    (isCoprime_of_irreducible_not_dvd hpmon hpirr hq_mon.ne_zero hnot_dvd).pow_left
  have hnf_q : (UniqueFactorizationMonoid.normalizedFactors q).toFinset =
      (UniqueFactorizationMonoid.normalizedFactors f).toFinset.erase p := by
    have hnf_f : UniqueFactorizationMonoid.normalizedFactors f =
        Multiset.replicate e p + UniqueFactorizationMonoid.normalizedFactors q := by
      conv_lhs => rw [← hmul]
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hpmon.pow e).ne_zero hq_mon.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hpirr,
        normalize_eq_self_of_monic hpmon, Multiset.nsmul_singleton]
    ext r; simp only [Finset.mem_erase, Multiset.mem_toFinset]
    rw [hnf_f, Multiset.mem_add, Multiset.mem_replicate]
    refine ⟨fun hrq ↦ ⟨fun h ↦ hnot_dvd
      (h ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hrq), Or.inr hrq⟩,
      fun ⟨hne, h⟩ ↦ h.elim (fun ⟨_, h'⟩ ↦ absurd h' hne) id⟩
  exact ⟨e, q, hpmon, hpirr, he, hq_mon, hmul.symm, hcop, hnf_q⟩

/-- Factor a monic polynomial with `normalizedFactors.toFinset = {p₁, p₂}` (`p₁ ≠ p₂`) as
`p₁ ^ e₁ * p₂ ^ e₂`. -/
private lemma poly_factor_pair [DecidableEq K] {f p₁ p₂ : K[X]} (hf : f.Monic) (hp12 : p₁ ≠ p₂)
    (hnf : (UniqueFactorizationMonoid.normalizedFactors f).toFinset = {p₁, p₂}) :
    ∃ e₁ e₂ : ℕ, p₁.Monic ∧ p₂.Monic ∧ Irreducible p₁ ∧ Irreducible p₂ ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ f = p₁ ^ e₁ * p₂ ^ e₂ ∧ IsCoprime (p₁ ^ e₁) (p₂ ^ e₂) := by
  obtain ⟨e₁, q₁, hp1m, hp1i, he1, hq1m, hmul1, hcop1, hnf_q1⟩ :=
    poly_factor_out_prime_pow p₁ hf (by rw [hnf]; simp)
  have hnf_q1' : (UniqueFactorizationMonoid.normalizedFactors q₁).toFinset = {p₂} := by
    rw [hnf_q1, hnf]; ext r; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h ▸ hp12.symm, Or.inr h⟩⟩
  obtain ⟨e₂, q₂, hp2m, hp2i, he2, hq2m, hmul2, _, hnf_q2⟩ :=
    poly_factor_out_prime_pow p₂ hq1m (by rw [hnf_q1']; simp)
  have hq2_1 : q₂ = 1 := by
    rw [← polyOmega_eq_zero_iff hq2m, polyOmega_def, hnf_q2, hnf_q1', Finset.erase_singleton,
      Finset.card_empty]
  rw [hq2_1, mul_one] at hmul2
  exact ⟨e₁, e₂, hp1m, hp2m, hp1i, hp2i, he1, he2, hmul2 ▸ hmul1, hmul2 ▸ hcop1⟩

/-- Prime-power unitary polynomial gcd-graph `G_{p^e}({1})` is a blow-up of `⊤` on `PolyQuot p`. -/
private lemma gcdGraph_prime_pow_adj_iff {p : K[X]} {e : ℕ} (hp : p.Monic) (hirr : Irreducible p)
    (he : 1 ≤ e) (u v : PolyQuot (p ^ e)) :
    (gcdGraph (p ^ e) {1}).Adj u v ↔
      (⊤ : SimpleGraph (PolyQuot p)).Adj
        (projMap (dvd_pow_self p (Nat.pos_iff_ne_zero.mp he)) u)
        (projMap (dvd_pow_self p (Nat.pos_iff_ne_zero.mp he)) v) := by
  obtain ⟨a, rfl⟩ := mkQ_surjective (p ^ e) u; obtain ⟨b, rfl⟩ := mkQ_surjective (p ^ e) v
  rw [gcdGraph_adj, SimpleGraph.top_adj, projMap_mkQ, projMap_mkQ, ← map_sub,
    polyGcdMod_mkQ, Set.mem_singleton_iff, polyGcd_eq_one_iff_isCoprime (hp.pow e).ne_zero]
  have hcop_iff : IsCoprime (a - b) (p ^ e) ↔ ¬ p ∣ (a - b) := by
    refine ⟨fun hcop hdvd ↦ ?_, fun hndvd ↦ ?_⟩
    · obtain ⟨r, s, hrs⟩ := isCoprime_of_dvd hcop dvd_rfl (dvd_pow_self p (by omega))
      exact hirr.not_isUnit (isUnit_of_dvd_one
        (hrs ▸ dvd_add (dvd_mul_of_dvd_right hdvd r) (dvd_mul_of_dvd_right dvd_rfl s)))
    · by_cases hab0 : a - b = 0
      · exact absurd (hab0 ▸ dvd_zero p) hndvd
      · exact (isCoprime_of_irreducible_not_dvd hp hirr hab0 hndvd).symm.pow_right
  rw [hcop_iff, ne_eq, mkQ_eq_iff, ne_eq, mkQ_eq_iff]
  exact ⟨fun h ↦ h.2, fun hndvd ↦ ⟨fun hdvd ↦
    hndvd (dvd_trans (dvd_pow_self p (Nat.pos_iff_ne_zero.mp he)) hdvd), hndvd⟩⟩

/-- `X + 1` has degree `1` and is irreducible over any field `K`. -/
private lemma natDegree_and_irreducible_X_add_one :
    (X + 1 : K[X]).natDegree = 1 ∧ Irreducible (X + 1 : K[X]) := by
  have hdeg : (X + 1 : K[X]).natDegree = 1 := by
    rw [← map_one C]; exact Polynomial.natDegree_X_add_C 1
  exact ⟨hdeg, Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg; omega), hdeg]; rfl)⟩

/-- Existence of `α ∈ K \ {0, 1}` when `|K| ≠ 2`. -/
private lemma exists_ne_zero_ne_one [Fintype K] (hK : Fintype.card K ≠ 2) :
    ∃ α : K, α ≠ 0 ∧ α ≠ 1 := by
  classical
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hlt : ({(0 : K), 1} : Finset K).card < (Finset.univ : Finset K).card := by
    have := Finset.card_le_two (a := (0 : K)) (b := 1); rw [Finset.card_univ]; omega
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨α, by simpa using hα⟩

/-- Constant-polynomial triangle embedding `K₃ ↪g gcdGraph r {1}` when `|K| ≠ 2`. -/
private noncomputable def topFinThreeEmbPolyOfCardNeTwo [Fintype K] (hK : Fintype.card K ≠ 2)
    {r : K[X]} (hr : r.Monic) (hr1 : r ≠ 1) :
    (⊤ : SimpleGraph (Fin 3)) ↪g gcdGraph r {1} := by
  let hα := exists_ne_zero_ne_one (K := K) hK
  let α : K := hα.choose; have hα0 : α ≠ 0 := hα.choose_spec.1; have hα1 : α ≠ 1 := hα.choose_spec.2
  let c : Fin 3 → K | 0 => 0 | 1 => 1 | 2 => α
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [c, hα0, hα0.symm, hα1, hα1.symm] at hij ⊢
  have hr_deg : 1 ≤ r.natDegree := by
    by_contra h0; have hdeg0 : r.natDegree = 0 := by omega
    have hlc : r.coeff 0 = 1 := by rw [← hdeg0]; exact hr.leadingCoeff
    exact hr1 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, map_one])
  have hC_ne : ∀ {x y : K}, x ≠ y → mkQ r (C x) ≠ mkQ r (C y) := fun hxy hmk ↦ by
    rw [mkQ_eq_iff, ← map_sub] at hmk
    have hle := Polynomial.natDegree_le_of_dvd hmk (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hxy))
    rw [Polynomial.natDegree_C] at hle; omega
  refine ⟨⟨fun i ↦ mkQ r (C (c i)), fun i j h ↦ hc_inj (by by_contra hne; exact hC_ne hne h)⟩,
    fun {i j} ↦ ?_⟩
  rw [gcdGraph_adj, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hr.ne_zero,
    SimpleGraph.top_adj]
  refine ⟨fun ⟨hne, _⟩ hij ↦ hne (by rw [hij]), fun hij ↦ ⟨hC_ne (hc_inj.ne hij), ?_⟩⟩
  change IsUnit (mkQ r (C (c i)) - mkQ r (C (c j))); rw [← map_sub, ← map_sub]
  exact IsUnit.map (mkQ r) (Polynomial.isUnit_C.mpr (sub_ne_zero.mpr (hc_inj.ne hij)).isUnit)

/-- Triangle embedding `{0, 1, X} : K₃ ↪g gcdGraph r {1}` over `|K| = 2` when `X, X + 1 ∤ r`. -/
private noncomputable def topFinThreeEmbPolyOfCardTwo [Fintype K] (hK : Fintype.card K = 2)
    {r : K[X]} (hr : r.Monic) (hr1 : r ≠ 1) (hX : ¬ X ∣ r) (hX1 : ¬ (X + 1) ∣ r) :
    (⊤ : SimpleGraph (Fin 3)) ↪g gcdGraph r {1} := by
  have hchar2 : (1 : K) + 1 = 0 := by
    classical
    have huniv : ({(0 : K), 1} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hK])
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ (1 + 1 : K)) with h0 | h1
    · exact h0
    · exact absurd (add_left_cancel ((Finset.mem_singleton.mp h1).trans (add_zero 1).symm))
        one_ne_zero
  have hXsub1 : (X - 1 : K[X]) = X + 1 := by
    have h11 : (1 : K[X]) + 1 = 0 := by rw [← map_one C, ← map_add, hchar2, map_zero]
    linear_combination -h11
  have huX : IsUnit (mkQ r X) := (polyGcdMod_eq_one_iff_isUnit hr.ne_zero _).mp <| by
    rw [polyGcdMod_mkQ, polyGcd_eq_one_iff_isCoprime hr.ne_zero]
    exact isCoprime_of_irreducible_not_dvd Polynomial.monic_X Polynomial.irreducible_X hr.ne_zero hX
  have huX1 : IsUnit (mkQ r (X + 1)) := (polyGcdMod_eq_one_iff_isUnit hr.ne_zero _).mp <| by
    rw [polyGcdMod_mkQ, polyGcd_eq_one_iff_isCoprime hr.ne_zero]
    exact isCoprime_of_irreducible_not_dvd (Polynomial.monic_X_add_C 1)
      natDegree_and_irreducible_X_add_one.2 hr.ne_zero hX1
  have hnt : Nontrivial (PolyQuot r) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    exact fun hdvd ↦ hr1 (monic_eq_one_of_dvd_one hr hdvd)
  let g : Fin 3 → PolyQuot r | 0 => 0 | 1 => 1 | 2 => mkQ r X
  have hdiff_unit : ∀ i j : Fin 3, i ≠ j → IsUnit (g i - g j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [g] at hij ⊢
    all_goals try exact absurd rfl hij
    · rw [zero_sub]; exact (isUnit_one (M := PolyQuot r)).neg
    · rw [zero_sub]; exact huX.neg
    · rw [sub_zero]; exact isUnit_one
    · rw [show (1 : PolyQuot r) - mkQ r X = -(mkQ r (X + 1)) by
        rw [← map_one (mkQ r), ← map_sub, ← neg_sub, map_neg, hXsub1]]; exact huX1.neg
    · rw [sub_zero]; exact huX
    · rw [show mkQ r X - 1 = mkQ r (X + 1) by rw [← map_one (mkQ r), ← map_sub, hXsub1]]
      exact huX1
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne; have hu := hdiff_unit i j hne; rw [hij, sub_self] at hu; exact not_isUnit_zero hu
  refine ⟨⟨g, hg_inj⟩, fun {i j} ↦ ?_⟩
  rw [gcdGraph_adj, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hr.ne_zero,
    SimpleGraph.top_adj]
  exact ⟨fun ⟨hne, _⟩ h ↦ hne (by rw [h]), fun h ↦ ⟨hg_inj.ne h, hdiff_unit i j h⟩⟩

/-! ### Unitary Polynomial gcd-Graphs (Corollary 7.2) -/

/-- Over a finite field `K`, the unitary Cayley graph `gcdGraph f {1}` on `K[X] / (f)` for monic
`f` is perfect if and only if either `|K| = 2` and `gcd(f, X(X + 1)) ≠ 1`, or `ω(f) ≤ 2`. -/
theorem unitary_gcdGraph_isPerfect_iff [Fintype K] {f : K[X]} (hf : f.Monic) :
    (gcdGraph f {1}).IsPerfect ↔
      (Fintype.card K = 2 ∧ polyGcd f (X * (X + 1)) ≠ 1) ∨ polyOmega f ≤ 2 := by
  classical
  constructor
  · intro hperf; by_contra hnot; push Not at hnot; obtain ⟨hK_cond, hω3⟩ := hnot
    rw [polyOmega_def] at hω3; obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hω3
    obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
    have hp1 : p₁ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset :=
      ht_sub (by simp [ht_eq])
    have hp2 : p₂ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset :=
      ht_sub (by simp [ht_eq])
    have hp3 : p₃ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset :=
      ht_sub (by simp [ht_eq])
    obtain ⟨e₂, m₂, hp2_mon, hp2_irr, he2, hm2_mon, hmul2, hcop2, hnf_m2⟩ :=
      poly_factor_out_prime_pow p₂ hf hp2
    have hp3_m2 := hnf_m2 ▸ Finset.mem_erase.mpr ⟨hp23.symm, hp3⟩
    have hp1_m2 := hnf_m2 ▸ Finset.mem_erase.mpr ⟨hp12, hp1⟩
    obtain ⟨e₃, m, hp3_mon, hp3_irr, he3, hm_mon, hmul3, hcop3, hnf_m⟩ :=
      poly_factor_out_prime_pow p₃ hm2_mon hp3_m2
    have hp1_m := hnf_m ▸ Finset.mem_erase.mpr ⟨hp13, hp1_m2⟩
    set a₂ := p₂ ^ e₂; set a₃ := p₃ ^ e₃
    have hp2_dvd : p₂ ∣ a₂ := dvd_pow_self p₂ (by omega)
    have hp3_dvd : p₃ ∣ a₃ := dvd_pow_self p₃ (by omega)
    have ha2_ne1 : a₂ ≠ 1 := fun h1 ↦ hp2_irr.not_isUnit (isUnit_of_dvd_one (h1 ▸ hp2_dvd))
    have ha3_ne1 : a₃ ≠ 1 := fun h1 ↦ hp3_irr.not_isUnit (isUnit_of_dvd_one (h1 ▸ hp3_dvd))
    have hm_ne1 : m ≠ 1 := fun h1 ↦ by simp [h1] at hp1_m
    have hm2_ne1 : m₂ ≠ 1 := fun h1 ↦ by simp [h1] at hp1_m2
    have hiso : gcdGraph f {1} ≃g
        (gcdGraph a₂ {1}).tensorProd ((gcdGraph a₃ {1}).tensorProd (gcdGraph m {1})) := by
      rw [hmul2]
      refine (unitaryCayleyMulIso (hp2_mon.pow e₂) hm2_mon hcop2 ha2_ne1 hm2_ne1).trans
        (SimpleGraph.Iso.tensorProdCongr SimpleGraph.Iso.refl ?_)
      rw [hmul3]
      exact unitaryCayleyMulIso (hp3_mon.pow e₃) hm_mon hcop3 ha3_ne1 hm_ne1
    have hperf' := hiso.isPerfect_iff.mp hperf
    by_cases hK2 : Fintype.card K = 2
    · have hgcd1 := hK_cond hK2
      have hndvd_X : ¬ X ∣ f := fun hXf ↦ Polynomial.irreducible_X.not_isUnit
        (isUnit_of_dvd_one (hgcd1 ▸ dvd_polyGcd hXf (dvd_mul_right X (X + 1))))
      have hndvd_X1 : ¬ (X + 1) ∣ f := fun hX1f ↦ by
        have hle := Polynomial.natDegree_le_of_dvd
          (hgcd1 ▸ dvd_polyGcd hX1f (dvd_mul_left (X + 1) X)) one_ne_zero
        rw [natDegree_and_irreducible_X_add_one.1, Polynomial.natDegree_one] at hle; omega
      have ha2_dvd : a₂ ∣ f := hmul2 ▸ dvd_mul_right a₂ m₂
      have hm2_dvd : m₂ ∣ f := hmul2 ▸ dvd_mul_left m₂ a₂
      exact not_isPerfect_tensorProd_three_of_top_fin3
        (topFinThreeEmbPolyOfCardTwo hK2 (hp2_mon.pow e₂) ha2_ne1
          (fun h ↦ hndvd_X (dvd_trans h ha2_dvd)) (fun h ↦ hndvd_X1 (dvd_trans h ha2_dvd)))
        (topFinThreeEmbPolyOfCardTwo hK2 (hp3_mon.pow e₃) ha3_ne1
          (fun h ↦ hndvd_X (dvd_trans h (dvd_trans (hmul3 ▸ dvd_mul_right a₃ m) hm2_dvd)))
          (fun h ↦ hndvd_X1 (dvd_trans h (dvd_trans (hmul3 ▸ dvd_mul_right a₃ m) hm2_dvd))))
        (topFinThreeEmbPolyOfCardTwo hK2 hm_mon hm_ne1
          (fun h ↦ hndvd_X (dvd_trans h (dvd_trans (hmul3 ▸ dvd_mul_left m a₃) hm2_dvd)))
          (fun h ↦ hndvd_X1 (dvd_trans h (dvd_trans (hmul3 ▸ dvd_mul_left m a₃) hm2_dvd))))
        hperf'
    · exact not_isPerfect_tensorProd_three_of_top_fin3
        (topFinThreeEmbPolyOfCardNeTwo hK2 (hp2_mon.pow e₂) ha2_ne1)
        (topFinThreeEmbPolyOfCardNeTwo hK2 (hp3_mon.pow e₃) ha3_ne1)
        (topFinThreeEmbPolyOfCardNeTwo hK2 hm_mon hm_ne1) hperf'
  · rintro (⟨hK2, hgcd_ne1⟩ | hω_le)
    · have hlin_dvd : ∃ p₀ : K[X], p₀.Monic ∧ p₀.natDegree = 1 ∧ p₀ ∣ f := by
        set d := polyGcd f (X * (X + 1))
        have hd_mon : d.Monic :=
          polyGcd_monic_of_ne_zero (Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)).ne_zero
        obtain ⟨q, hq_irr, hq_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor
          (fun hu ↦ hgcd_ne1 (monic_eq_one_of_dvd_one hd_mon (isUnit_iff_dvd_one.mp hu)))
          hd_mon.ne_zero
        have hq_dvd_f : q ∣ f := dvd_trans hq_dvd_d (polyGcd_dvd_left f _)
        rcases hq_irr.prime.dvd_or_dvd (dvd_trans hq_dvd_d (polyGcd_dvd_right f _)) with hqX | hqX1
        · rcases Polynomial.irreducible_X.dvd_iff.mp hqX with hu | hass
          · exact absurd hu hq_irr.not_isUnit
          · exact ⟨X, Polynomial.monic_X, Polynomial.natDegree_X, dvd_trans hass.dvd hq_dvd_f⟩
        · rcases natDegree_and_irreducible_X_add_one.2.dvd_iff.mp hqX1 with hu | hass
          · exact absurd hu hq_irr.not_isUnit
          · exact ⟨X + 1, Polynomial.monic_X_add_C 1, natDegree_and_irreducible_X_add_one.1,
              dvd_trans hass.dvd hq_dvd_f⟩
      obtain ⟨p₀, hp0_mon, hp0_deg, hp0_dvd⟩ := hlin_dvd
      have : Finite (PolyQuot p₀) := polyQuot_finite hp0_mon.ne_zero
      let e : PolyQuot p₀ ≃ Fin 2 := Finite.equivFinOfCardEq
        (by rw [natCard_polyQuot hp0_mon.ne_zero, hK2, hp0_deg, pow_one])
      have hnt0 : Nontrivial (PolyQuot p₀) := by
        rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        intro h1; have hle := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
        rw [Polynomial.natDegree_one] at hle; omega
      refine isPerfect_of_colorable_two ⟨SimpleGraph.Coloring.mk (fun u ↦ e (projMap hp0_dvd u))
        fun {u v} hadj heq ↦ ?_⟩
      rw [gcdGraph_adj, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf.ne_zero] at hadj
      have hu := hadj.2.map (projMap hp0_dvd)
      rw [map_sub, e.injective heq, sub_self] at hu; exact not_isUnit_zero hu
    · rcases (show polyOmega f = 0 ∨ polyOmega f = 1 ∨ polyOmega f = 2 by omega) with h0 | h1 | h2
      · rw [(polyOmega_eq_zero_iff hf).mp h0]
        have : Subsingleton (PolyQuot (1 : K[X])) := by
          rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]; exact isUnit_one
        rw [show gcdGraph (1 : K[X]) {1} = ⊥ by ext u v; simp [Subsingleton.elim u v]]
        exact SimpleGraph.isCograph_bot.isPerfect
      · rw [polyOmega_def] at h1; obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        obtain ⟨e, q, hpmon, hpirr, he, hqmon, hmul, _, hnf_q⟩ :=
          poly_factor_out_prime_pow p hf (by rw [hp_eq]; simp)
        have hq1 : q = 1 := by
          rw [← polyOmega_eq_zero_iff hqmon, polyOmega_def, hnf_q, hp_eq, Finset.erase_singleton,
            Finset.card_empty]
        rw [hq1, mul_one] at hmul; rw [hmul]
        have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        exact isPerfect_of_map_adj_iff (projMap hdvd)
          (gcdGraph_prime_pow_adj_iff hpmon hpirr he) SimpleGraph.isCograph_top.isPerfect
      · rw [polyOmega_def] at h2; obtain ⟨p₁, p₂, hp12, hp_eq⟩ := Finset.card_eq_two.mp h2
        obtain ⟨e₁, e₂, hp1m, hp2m, hp1i, hp2i, he1, he2, hmul, hcop⟩ :=
          poly_factor_pair hf hp12 hp_eq
        have ha1_ne1 : p₁ ^ e₁ ≠ 1 := fun h ↦
          hp1i.not_isUnit (isUnit_of_dvd_one (h ▸ dvd_pow_self p₁ (by omega)))
        have ha2_ne1 : p₂ ^ e₂ ≠ 1 := fun h ↦
          hp2i.not_isUnit (isUnit_of_dvd_one (h ▸ dvd_pow_self p₂ (by omega)))
        have hiso : gcdGraph f {1} ≃g
            (gcdGraph (p₁ ^ e₁) {1}).tensorProd (gcdGraph (p₂ ^ e₂) {1}) := by
          rw [hmul]
          exact unitaryCayleyMulIso (hp1m.pow e₁) (hp2m.pow e₂) hcop ha1_ne1 ha2_ne1
        rw [hiso.isPerfect_iff]
        have hdvd1 : p₁ ∣ p₁ ^ e₁ := dvd_pow_self p₁ (by omega)
        have hdvd2 : p₂ ∣ p₂ ^ e₂ := dvd_pow_self p₂ (by omega)
        let π₁ := projMap hdvd1; let π₂ := projMap hdvd2
        exact isPerfect_of_map_adj_iff (fun x : PolyQuot (p₁ ^ e₁) × PolyQuot (p₂ ^ e₂) ↦
            (π₁ x.1, π₂ x.2))
          (fun u v ↦ by
            simp only [SimpleGraph.tensorProd_adj]
            exact and_congr (gcdGraph_prime_pow_adj_iff hp1m hp1i he1 u.1 v.1)
              (gcdGraph_prime_pow_adj_iff hp2m hp2i he2 u.2 v.2))
          (isPerfect_top_tensorProd_top (PolyQuot p₁) (PolyQuot p₂))

/-! ### Induced Unitary Subgraph on a Maximal Divisor Ideal (Proposition 7.3) -/

/-- If `g ∈ D` is a monic divisor of `f` dividing no other element of `D`, then the induced
subgraph of `gcdGraph f D` on the principal ideal `(g)` is isomorphic to `gcdGraph (f / g) {1}`. -/
noncomputable def inducedIdealIso_unitary_of_maximal {f g : K[X]} {D : Set K[X]}
    (hf : f.Monic) (hgD : g ∈ D) (hD : ∀ d ∈ D, d ∈ monicDivisors f)
    (hmax : ∀ d ∈ D, d ≠ g → ¬ g ∣ d) :
    (gcdGraph f D).induce (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) ≃g
      gcdGraph (f / g) {1} := by
  obtain ⟨hg, hgf⟩ := mem_monicDivisors.mp (hD g hgD)
  have hideal : idealDivisors g D = {1} := by
    ext q; simp only [mem_idealDivisors, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hgqD⟩ ↦ by
      by_contra hq1
      exact hmax (g * q) hgqD (fun h ↦ hq1 (mul_left_cancel₀ hg.ne_zero (by simpa using h)))
        (dvd_mul_right g q),
      fun h ↦ h ▸ ⟨Polynomial.monic_one, by simpa using hgD⟩⟩
  simpa only [hideal] using inducedIdealIso hf hg hgf D

/-- If `|K| ≠ 2`, `g ∈ D` is maximal under divisibility in `D`, and `ω(f / g) ≥ 3`, then neither
`gcdGraph (f / g) {1}` nor `gcdGraph f D` is perfect. -/
theorem not_isPerfect_of_polyOmega_div_ge_three [Fintype K] (hK : Fintype.card K ≠ 2)
    {f g : K[X]} {D : Set K[X]} (hf : f.Monic) (hgD : g ∈ D)
    (hD : ∀ d ∈ D, d ∈ monicDivisors f) (hmax : ∀ d ∈ D, d ≠ g → ¬ g ∣ d)
    (hω : 3 ≤ polyOmega (f / g)) :
    ¬ (gcdGraph (f / g) {1}).IsPerfect ∧ ¬ (gcdGraph f D).IsPerfect := by
  obtain ⟨hg, hgf⟩ := mem_monicDivisors.mp (hD g hgD)
  have hnot_fg : ¬ (gcdGraph (f / g) {1}).IsPerfect := by
    rw [unitary_gcdGraph_isPerfect_iff (monic_div_of_dvd hf hg hgf).1]
    push Not; exact ⟨fun h ↦ absurd h hK, by omega⟩
  exact ⟨hnot_fg, fun hperf ↦
    hnot_fg ((inducedIdealIso_unitary_of_maximal hf hgD hD hmax).isPerfect_iff.mp (hperf.induce _))⟩

/-! ### Pairwise Coprime Divisor Sets of Size at Least Three (Proposition 7.4) -/

/-- Adjacency characterization in `gcdGraph (f₁ * (f₂ * f₃)) {f₁, f₂, f₃}` via CRT. -/
private lemma adj_triple_crt_iff {f₁ f₂ f₃ : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hf₃ : f₃.Monic) (h1 : f₁ ≠ 1) (h2 : f₂ ≠ 1)
    (hc12 : IsCoprime f₁ f₂) (hc13 : IsCoprime f₁ f₃) (hc23 : IsCoprime f₂ f₃) (p q : K[X]) :
    (gcdGraph (f₁ * (f₂ * f₃)) {f₁, f₂, f₃}).Adj
      (mkQ (f₁ * (f₂ * f₃)) p) (mkQ (f₁ * (f₂ * f₃)) q) ↔
      (mkQ f₁ p = mkQ f₁ q ∧ IsUnit (mkQ f₂ (p - q)) ∧ IsUnit (mkQ f₃ (p - q))) ∨
      (IsUnit (mkQ f₁ (p - q)) ∧ mkQ f₂ p = mkQ f₂ q ∧ IsUnit (mkQ f₃ (p - q))) ∨
      (IsUnit (mkQ f₁ (p - q)) ∧ IsUnit (mkQ f₂ (p - q)) ∧ mkQ f₃ p = mkQ f₃ q) := by
  have hf_not_in : f₁ * (f₂ * f₃) ∉ ({f₁, f₂, f₃} : Set K[X]) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ h2 (monic_eq_one_of_dvd_one hf₂
        ((mul_left_cancel₀ hf₁.ne_zero (by simpa using h) : f₂ * f₃ = 1) ▸ dvd_mul_right _ _)),
      fun h ↦ h1 (monic_eq_one_of_dvd_one hf₁
        ((mul_left_cancel₀ hf₂.ne_zero (by linear_combination h) : f₁ * f₃ = 1) ▸
          dvd_mul_right _ _)),
      fun h ↦ h1 (monic_eq_one_of_dvd_one hf₁
        ((mul_left_cancel₀ hf₃.ne_zero (by linear_combination h) : f₁ * f₂ = 1) ▸
          dvd_mul_right _ _))⟩
  rw [gcdGraph_adj_of_proper (hf₁.mul (hf₂.mul hf₃)) hf_not_in, ← map_sub, polyGcdMod_mkQ,
    polyGcd_mul_right_of_isCoprime hf₁ (hf₂.mul hf₃) (hc12.mul_right hc13),
    polyGcd_mul_right_of_isCoprime hf₂ hf₃ hc23]
  have heq_iff : ∀ {a : K[X]}, a.Monic → (polyGcd (p - q) a = a ↔ mkQ a p = mkQ a q) := fun ha ↦ by
    rw [← polyGcdMod_mkQ, polyGcdMod_eq_self_iff_eq_zero ha, map_sub, sub_eq_zero]
  have hu_iff : ∀ {a : K[X]}, a ≠ 0 → (polyGcd (p - q) a = 1 ↔ IsUnit (mkQ a (p - q))) :=
    fun ha ↦ by rw [← polyGcdMod_mkQ, polyGcdMod_eq_one_iff_isUnit ha]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← heq_iff hf₁, ← heq_iff hf₂, ← heq_iff hf₃, ← hu_iff hf₁.ne_zero, ← hu_iff hf₂.ne_zero,
    ← hu_iff hf₃.ne_zero]
  set g₁ := polyGcd (p - q) f₁; set g₂ := polyGcd (p - q) f₂; set g₃ := polyGcd (p - q) f₃
  have hg1m : g₁.Monic := polyGcd_monic_of_ne_zero hf₁.ne_zero
  have hg2m : g₂.Monic := polyGcd_monic_of_ne_zero hf₂.ne_zero
  have hg3m : g₃.Monic := polyGcd_monic_of_ne_zero hf₃.ne_zero
  have hg1d : g₁ ∣ f₁ := polyGcd_dvd_right _ _
  have hg2d : g₂ ∣ f₂ := polyGcd_dvd_right _ _
  have hg3d : g₃ ∣ f₃ := polyGcd_dvd_right _ _
  have hunit : ∀ {x a b : K[X]}, x.Monic → IsCoprime a b → x ∣ a → x ∣ b → x = 1 :=
    fun hx hcop hxa hxb ↦ monic_eq_one_of_dvd_one hx
      (isUnit_iff_dvd_one.mp ((isCoprime_of_dvd hcop hxa hxb).isUnit_of_dvd dvd_rfl))
  refine or_congr ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ ↦ by simp [a, b, c]⟩
    (or_congr ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ ↦ by simp [a, b, c]⟩
      ⟨fun h ↦ ?_, fun ⟨a, b, c⟩ ↦ by simp [a, b, c]⟩)
  · have h21 := hunit hg2m hc12 (h ▸ dvd_trans (dvd_mul_right g₂ g₃) (dvd_mul_left _ g₁)) hg2d
    have h31 := hunit hg3m hc13 (h ▸ dvd_trans (dvd_mul_left g₃ g₂) (dvd_mul_left _ g₁)) hg3d
    rw [h21, h31, mul_one, mul_one] at h; exact ⟨h, h21, h31⟩
  · have h11 := hunit hg1m hc12 hg1d (h ▸ dvd_mul_right g₁ _)
    have h31 := hunit hg3m hc23 (h ▸ dvd_trans (dvd_mul_left g₃ g₂) (dvd_mul_left _ g₁)) hg3d
    rw [h11, h31, one_mul, mul_one] at h; exact ⟨h11, h, h31⟩
  · have h11 := hunit hg1m hc13 hg1d (h ▸ dvd_mul_right g₁ _)
    have h21 := hunit hg2m hc23 hg2d (h ▸ dvd_trans (dvd_mul_right g₂ g₃) (dvd_mul_left _ g₁))
    rw [h11, h21, one_mul, one_mul] at h; exact ⟨h11, h21, h⟩

/-- If `|K| ≠ 2` and `D` consists of `k ≥ 3` pairwise coprime monic divisors of `f` each of
degree at least `1`, then `gcdGraph f D` is not perfect. -/
theorem not_isPerfect_of_card_ge_three_coprime [Fintype K] (hK : Fintype.card K ≠ 2)
    {f : K[X]} (hf : f.Monic) {D : Finset K[X]}
    (hD : ∀ d ∈ D, d ∈ monicDivisors f) (hdeg : ∀ d ∈ D, 1 ≤ d.natDegree)
    (hcop : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → polyGcd d₁ d₂ = 1) (hk : 3 ≤ D.card) :
    ¬ (gcdGraph f (D : Set K[X])).IsPerfect := by
  classical
  have hD_mon : ∀ d ∈ D, d.Monic := fun d hd ↦ (mem_monicDivisors.mp (hD d hd)).1
  have hD_dvd : ∀ d ∈ D, d ∣ f := fun d hd ↦ (mem_monicDivisors.mp (hD d hd)).2
  have hD_ne1 : ∀ d ∈ D, d ≠ 1 := fun d hd h1 ↦ by
    have := hdeg d hd; rw [h1, Polynomial.natDegree_one] at this; omega
  have hD_cop : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → IsCoprime d₁ d₂ := fun d₁ h1 d₂ h2 hne ↦
    (polyGcd_eq_one_iff_isCoprime (hD_mon d₂ h2).ne_zero).mp (hcop d₁ h1 d₂ h2 hne)
  have hD_max : ∀ g ∈ D, ∀ d ∈ D, d ≠ g → ¬ g ∣ d := fun g hg d hd hne hgd ↦
    hD_ne1 g hg (monic_eq_one_of_dvd_one (hD_mon g hg)
      (hcop g hg d hd hne.symm ▸ dvd_polyGcd dvd_rfl hgd))
  by_cases hex : ∃ g ∈ D, 3 ≤ polyOmega (f / g)
  · obtain ⟨g, hgD, hω⟩ := hex
    exact (not_isPerfect_of_polyOmega_div_ge_three hK hf (Finset.mem_coe.mpr hgD)
      (fun d hd ↦ hD d (Finset.mem_coe.mp hd))
      (fun d hd hne ↦ hD_max g hgD d (Finset.mem_coe.mp hd) hne) hω).2
  · push Not at hex
    have hD_ω_pos : ∀ d ∈ D, 1 ≤ polyOmega d := fun d hd ↦ by
      have := mt (polyOmega_eq_zero_iff (hD_mon d hd)).mp (hD_ne1 d hd); omega
    have hprod_prop : ∀ s : Finset K[X], s ⊆ D →
        s.prod id ∣ f ∧ polyOmega (s.prod id) = ∑ d ∈ s, polyOmega d := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp, (polyOmega_eq_zero_iff Polynomial.monic_one).mpr rfl⟩
      | @insert a s ha ih =>
        have haD := hs (Finset.mem_insert_self a s)
        have hsD : s ⊆ D := fun x hx ↦ hs (Finset.mem_insert_of_mem hx)
        have hcp := IsCoprime.prod_right fun x hx ↦ hD_cop a haD x (hsD hx) (fun h ↦ ha (h ▸ hx))
        have hs0 := (Polynomial.monic_prod_of_monic s id fun x hx ↦ hD_mon x (hsD hx)).ne_zero
        rw [Finset.prod_insert ha, Finset.sum_insert ha, id_eq]
        exact ⟨hcp.mul_dvd (hD_dvd a haD) (ih hsD).1,
          by rw [polyOmega_mul_of_isCoprime (hD_mon a haD).ne_zero hs0 hcp, (ih hsD).2]⟩
    have hD_card3 : D.card = 3 := by
      obtain ⟨g, hgD⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      have hdiv := monic_div_of_dvd hf (hD_mon g hgD) (hD_dvd g hgD)
      have herase_dvd : (D.erase g).prod id ∣ f / g :=
        (mul_dvd_mul_iff_left (hD_mon g hgD).ne_zero).mp <| by
          rw [hdiv.2, show g * (D.erase g).prod id = D.prod id by
            simpa [id_eq] using Finset.mul_prod_erase D id hgD]
          exact (hprod_prop D Finset.Subset.rfl).1
      have hle : (D.erase g).card ≤ polyOmega (f / g) := calc
        (D.erase g).card = ∑ _d ∈ D.erase g, 1 := by simp
        _ ≤ ∑ d ∈ D.erase g, polyOmega d :=
            Finset.sum_le_sum fun d hd ↦ hD_ω_pos d (Finset.mem_of_mem_erase hd)
        _ = polyOmega ((D.erase g).prod id) := (hprod_prop _ (Finset.erase_subset g D)).2.symm
        _ ≤ polyOmega (f / g) := polyOmega_le_of_dvd hdiv.1.ne_zero herase_dvd
      have := hex g hgD; have := Finset.card_erase_of_mem hgD; omega
    obtain ⟨f₁, f₂, f₃, h12, h13, h23, hDeq⟩ := Finset.card_eq_three.mp hD_card3
    have hf1D : f₁ ∈ D := by simp [hDeq]
    have hf2D : f₂ ∈ D := by simp [hDeq]
    have hf3D : f₃ ∈ D := by simp [hDeq]
    have hf1m := hD_mon f₁ hf1D; have hf2m := hD_mon f₂ hf2D; have hf3m := hD_mon f₃ hf3D
    have hc12 := hD_cop f₁ hf1D f₂ hf2D h12; have hc13 := hD_cop f₁ hf1D f₃ hf3D h13
    have hc23 := hD_cop f₂ hf2D f₃ hf3D h23
    have hprod3_dvd : f₁ * (f₂ * f₃) ∣ f := by
      have h := (hprod_prop D Finset.Subset.rfl).1
      rwa [hDeq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23] at h
    have hfeq : f = f₁ * (f₂ * f₃) := by
      obtain ⟨hrmon, hrmul⟩ := monic_div_of_dvd hf (hf1m.mul (hf2m.mul hf3m)) hprod3_dvd
      set r := f / (f₁ * (f₂ * f₃)); by_contra hne
      have hωr_pos : 1 ≤ polyOmega r := by
        have := mt (polyOmega_eq_zero_iff hrmon).mp fun h1 ↦ hne (by rw [← hrmul, h1, mul_one])
        omega
      rw [polyOmega_def] at hωr_pos; obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp hωr_pos
      have ⟨hqm, hqirr⟩ := monic_and_irreducible_of_mem_normalizedFactors hq_mem
      have hqr : q ∣ r :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq_mem)
      have hnot_both : ∀ {b c}, b ∈ D → c ∈ D → b ≠ c → q ∣ b → q ∣ c → False :=
        fun hb hc hbc hqb hqc ↦ by
          obtain ⟨u, v, huv⟩ := hD_cop _ hb _ hc hbc
          exact hqirr.not_isUnit (isUnit_of_dvd_one
            (huv ▸ dvd_add (dvd_mul_of_dvd_right hqb u) (dvd_mul_of_dvd_right hqc v)))
      have hcontra : ∀ {g b c}, g ∈ D → b ∈ D → c ∈ D → b ≠ c →
          f = g * (b * c * r) → ¬ q ∣ b → ¬ q ∣ c → False := by
        intro g b c hg hb hc hbc hfg hqb hqc
        have hdiv := monic_div_of_dvd hf (hD_mon g hg) (hD_dvd g hg)
        have hfg' : f / g = b * c * r :=
          mul_left_cancel₀ (hD_mon g hg).ne_zero (by rw [hdiv.2, hfg])
        have hcop_q := (isCoprime_of_irreducible_not_dvd hqm hqirr (hD_mon b hb).ne_zero
          hqb).mul_right (isCoprime_of_irreducible_not_dvd hqm hqirr (hD_mon c hc).ne_zero hqc)
        have hω_le := polyOmega_le_of_dvd hdiv.1.ne_zero (show q * (b * c) ∣ f / g by
          rw [hfg', mul_comm (b * c) r]; exact mul_dvd_mul_right hqr _)
        rw [polyOmega_mul_of_isCoprime hqm.ne_zero ((hD_mon b hb).mul (hD_mon c hc)).ne_zero hcop_q,
          polyOmega_mul_of_isCoprime (hD_mon b hb).ne_zero (hD_mon c hc).ne_zero
            (hD_cop b hb c hc hbc),
          polyOmega_def, UniqueFactorizationMonoid.normalizedFactors_irreducible hqirr,
          normalize_eq_self_of_monic hqm] at hω_le
        simp only [Multiset.toFinset_singleton, Finset.card_singleton] at hω_le
        have := hD_ω_pos b hb; have := hD_ω_pos c hc; have := hex g hg; omega
      by_cases hq2 : q ∣ f₂
      · exact hcontra hf2D hf1D hf3D h13 (by linear_combination -hrmul)
          (fun h ↦ hnot_both hf1D hf2D h12 h hq2) (fun h ↦ hnot_both hf2D hf3D h23 hq2 h)
      · by_cases hq3 : q ∣ f₃
        · exact hcontra hf3D hf1D hf2D h12 (by linear_combination -hrmul)
            (fun h ↦ hnot_both hf1D hf3D h13 h hq3) hq2
        · exact hcontra hf1D hf2D hf3D h23 (by linear_combination -hrmul) hq2 hq3
    obtain ⟨α, hα0, hα1⟩ := exists_ne_zero_ne_one (K := K) hK
    let valK : Fin 3 → K | 0 => 0 | 1 => 1 | 2 => α
    have hvalK : Function.Injective valK := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [valK, hα0, hα0.symm, hα1, hα1.symm] at hxy ⊢
    let e₁ := crtRingEquiv (hc12.mul_right hc13); let e₂ := crtRingEquiv hc23
    let lift3 : PolyQuot f₁ × PolyQuot f₂ × PolyQuot f₃ → PolyQuot (f₁ * (f₂ * f₃)) :=
      fun x ↦ e₁.symm (x.1, e₂.symm x.2)
    have hiff_eq : ∀ {g}, g ∈ D → ∀ x y : K, mkQ g (C x) = mkQ g (C y) ↔ x = y := fun {g} hg x y ↦
      ⟨fun h ↦ by
        by_contra hne; rw [mkQ_eq_iff, ← map_sub] at h
        have hle := Polynomial.natDegree_le_of_dvd h
          (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hne))
        rw [Polynomial.natDegree_C] at hle; have := hdeg g hg; omega, fun h ↦ by rw [h]⟩
    have hiff_u : ∀ {g}, g ∈ D → ∀ x y : K, IsUnit (mkQ g (C x - C y)) ↔ x ≠ y := by
      intro g hg x y
      have : Nontrivial (PolyQuot g) := by
        rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        exact fun h1 ↦ hD_ne1 g hg (monic_eq_one_of_dvd_one (hD_mon g hg) h1)
      refine ⟨fun hu h ↦ not_isUnit_zero (by rwa [h, sub_self, map_zero] at hu), fun hxy ↦ ?_⟩
      rw [← map_sub]
      exact IsUnit.map (mkQ g) (Polynomial.isUnit_C.mpr (sub_ne_zero.mpr hxy).isUnit)
    let coords : Fin 5 → Fin 3 × Fin 3 × Fin 3
      | 0 => (0, 0, 0) | 1 => (2, 2, 0) | 2 => (1, 2, 1) | 3 => (1, 1, 2) | 4 => (2, 1, 0)
    let v : Fin 5 → PolyQuot (f₁ * (f₂ * f₃)) := fun i ↦
      lift3 (mkQ f₁ (C (valK (coords i).1)), mkQ f₂ (C (valK (coords i).2.1)),
        mkQ f₃ (C (valK (coords i).2.2)))
    have hrep : ∀ i : Fin 5, ∃ p : K[X], mkQ (f₁ * (f₂ * f₃)) p = v i ∧
        mkQ f₁ p = mkQ f₁ (C (valK (coords i).1)) ∧ mkQ f₂ p = mkQ f₂ (C (valK (coords i).2.1)) ∧
        mkQ f₃ p = mkQ f₃ (C (valK (coords i).2.2)) := fun i ↦ by
      obtain ⟨p, hp⟩ := mkQ_surjective (f₁ * (f₂ * f₃)) (v i)
      exact ⟨p, hp, by simpa [v, lift3, e₁] using congrArg (fun z ↦ (e₁ z).1) hp,
        by simpa [v, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).1) hp,
        by simpa [v, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).2) hp⟩
    have hv_adj : ∀ i j : Fin 5,
        (gcdGraph (f₁ * (f₂ * f₃)) {f₁, f₂, f₃}).Adj (v i) (v j) ↔
          (SimpleGraph.cycleGraph 5).Adj i j := fun i j ↦ by
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hrep i; obtain ⟨q, hq, hq1, hq2, hq3⟩ := hrep j
      rw [← hp, ← hq, adj_triple_crt_iff hf1m hf2m hf3m (hD_ne1 f₁ hf1D) (hD_ne1 f₂ hf2D)
        hc12 hc13 hc23, hp1, hp2, hp3, hq1, hq2, hq3,
        show mkQ f₁ (p - q) = mkQ f₁ (C (valK (coords i).1) - C (valK (coords j).1)) by
          rw [map_sub, map_sub, hp1, hq1],
        show mkQ f₂ (p - q) = mkQ f₂ (C (valK (coords i).2.1) - C (valK (coords j).2.1)) by
          rw [map_sub, map_sub, hp2, hq2],
        show mkQ f₃ (p - q) = mkQ f₃ (C (valK (coords i).2.2) - C (valK (coords j).2.2)) by
          rw [map_sub, map_sub, hp3, hq3],
        hiff_eq hf1D, hiff_eq hf2D, hiff_eq hf3D, hiff_u hf1D, hiff_u hf2D, hiff_u hf3D,
        hvalK.eq_iff, hvalK.eq_iff, hvalK.eq_iff, hvalK.ne_iff, hvalK.ne_iff, hvalK.ne_iff]
      fin_cases i <;> fin_cases j <;> decide
    have hv_inj : Function.Injective v := fun i j hij ↦ by
      have hc1 : (coords i).1 = (coords j).1 := hvalK <| (hiff_eq hf1D _ _).mp <| by
        simpa [v, lift3, e₁] using congrArg (fun z ↦ (e₁ z).1) hij
      have hc2 : (coords i).2.1 = (coords j).2.1 := hvalK <| (hiff_eq hf2D _ _).mp <| by
        simpa [v, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).1) hij
      have hc3 : (coords i).2.2 = (coords j).2.2 := hvalK <| (hiff_eq hf3D _ _).mp <| by
        simpa [v, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).2) hij
      have hce : coords i = coords j := Prod.ext hc1 (Prod.ext hc2 hc3)
      exact (show Function.Injective coords by decide) hce
    intro hperf; rw [hfeq, show (D : Set K[X]) = {f₁, f₂, f₃} by rw [hDeq]; simp] at hperf
    exact not_isPerfect_cycleGraph_of_odd_five_le ⟨2, rfl⟩ le_rfl
      (SimpleGraph.Embedding.isPerfect
        (⟨⟨v, hv_inj⟩, fun {i j} ↦ hv_adj i j⟩ : SimpleGraph.cycleGraph 5 ↪g _) hperf)

/-! ### Two Coprime Divisors with `ω(f₁) ≥ 2` and `ω(f₂) ≥ 1` (Proposition 7.5) -/

/-- Evaluating `polyGcd (C c + s * p ^ a) (p ^ b)` for `1 ≤ a ≤ b` and `s ∈ {-1, 0, 1}`. -/
private lemma polyGcd_affine_prime_pow [DecidableEq K] {p : K[X]} {a b : ℕ} (hp : p.Monic)
    (hirr : Irreducible p) (ha : 1 ≤ a) (hab : a ≤ b) (c : K) (s : ℤ)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    polyGcd (C c + (s : K[X]) * p ^ a) (p ^ b) =
      if c ≠ 0 then 1 else if s = 0 then p ^ b else p ^ a := by
  by_cases hc : c = 0
  · subst hc; simp only [map_zero, zero_add, ne_eq, not_true_eq_false, ↓reduceIte]
    rcases hs with rfl | rfl | rfl
    · simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul, polyGcd_neg_left]; exact polyGcd_eq_self_of_dvd (hp.pow a) (pow_dvd_pow p hab)
    · simp only [↓reduceIte, Int.cast_zero, zero_mul]; exact polyGcd_zero_left (hp.pow b)
    · simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_one, one_mul]
      exact polyGcd_eq_self_of_dvd (hp.pow a) (pow_dvd_pow p hab)
  · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hndvd : ¬ p ∣ (C c + (s : K[X]) * p ^ a) := fun hdvd ↦
      hirr.not_isUnit (isUnit_of_dvd_unit
        (by simpa using dvd_sub hdvd (dvd_mul_of_dvd_right hpa (s : K[X])))
        (Polynomial.isUnit_C.mpr (Ne.isUnit hc)))
    rw [polyGcd_eq_one_iff_isCoprime (hp.pow b).ne_zero]
    by_cases h0 : C c + (s : K[X]) * p ^ a = 0
    · exact absurd (h0 ▸ dvd_zero p) hndvd
    · exact (isCoprime_of_irreducible_not_dvd hp hirr h0 hndvd).symm.pow_right

/-- Adjacency characterization in `gcdGraph (H₁ * (H₂ * f₂)) {h₁ * h₂, f₂}`. -/
private lemma adj_two_coprime_crt_iff {h₁ h₂ H₁ H₂ f₂ : K[X]}
    (hh1m : h₁.Monic) (hH1m : H₁.Monic) (hH2m : H₂.Monic) (hf2m : f₂.Monic)
    (hd1 : h₁ ∣ H₁) (hd2 : h₂ ∣ H₂) (hh1_ne1 : h₁ ≠ 1) (hf2_ne1 : f₂ ≠ 1)
    (hc12 : IsCoprime H₁ H₂) (hc1f : IsCoprime H₁ f₂) (hc2f : IsCoprime H₂ f₂) (u v : K[X]) :
    (gcdGraph (H₁ * (H₂ * f₂)) {h₁ * h₂, f₂}).Adj
      (mkQ (H₁ * (H₂ * f₂)) u) (mkQ (H₁ * (H₂ * f₂)) v) ↔
      (polyGcd (u - v) H₁ = h₁ ∧ polyGcd (u - v) H₂ = h₂ ∧ polyGcd (u - v) f₂ = 1) ∨
      (polyGcd (u - v) H₁ = 1 ∧ polyGcd (u - v) H₂ = 1 ∧ polyGcd (u - v) f₂ = f₂) := by
  have hf_not_in : H₁ * (H₂ * f₂) ∉ ({h₁ * h₂, f₂} : Set K[X]) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hf2_ne1 (monic_eq_one_of_dvd_one hf2m (isUnit_iff_dvd_one.mp
        ((isCoprime_of_dvd (hc1f.mul_left hc2f) (mul_dvd_mul hd1 hd2) dvd_rfl).symm.isUnit_of_dvd
          (h ▸ dvd_trans (dvd_mul_left f₂ H₂) (dvd_mul_left _ H₁))))),
      fun h ↦ hh1_ne1 (monic_eq_one_of_dvd_one hh1m (isUnit_iff_dvd_one.mp
        ((isCoprime_of_dvd hc1f hd1 dvd_rfl).isUnit_of_dvd
          (dvd_trans hd1 (h ▸ dvd_mul_right H₁ _)))))⟩
  rw [gcdGraph_adj_of_proper (hH1m.mul (hH2m.mul hf2m)) hf_not_in, ← map_sub, polyGcdMod_mkQ,
    polyGcd_mul_right_of_isCoprime hH1m (hH2m.mul hf2m) (hc12.mul_right hc1f),
    polyGcd_mul_right_of_isCoprime hH2m hf2m hc2f]
  set g₁ := polyGcd (u - v) H₁; set g₂ := polyGcd (u - v) H₂; set g₃ := polyGcd (u - v) f₂
  have hg1m : g₁.Monic := polyGcd_monic_of_ne_zero hH1m.ne_zero
  have hg2m : g₂.Monic := polyGcd_monic_of_ne_zero hH2m.ne_zero
  have hg3m : g₃.Monic := polyGcd_monic_of_ne_zero hf2m.ne_zero
  have hg1d : g₁ ∣ H₁ := polyGcd_dvd_right _ _; have hg2d : g₂ ∣ H₂ := polyGcd_dvd_right _ _
  have hg3d : g₃ ∣ f₂ := polyGcd_dvd_right _ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine or_congr ⟨fun heq ↦ ?_, fun ⟨a, b, c⟩ ↦ by simp [a, b, c]⟩
    ⟨fun heq ↦ ?_, fun ⟨a, b, c⟩ ↦ by simp [a, b, c]⟩
  · have h3 : g₃ = 1 := monic_eq_one_of_dvd_one hg3m <| isUnit_iff_dvd_one.mp <|
      (isCoprime_of_dvd (hc1f.mul_left hc2f) (dvd_trans (heq ▸ dvd_trans (dvd_mul_left g₃ g₂)
        (dvd_mul_left _ g₁)) (mul_dvd_mul hd1 hd2)) hg3d).isUnit_of_dvd dvd_rfl
    rw [h3, mul_one] at heq
    have h1 := monic_eq_of_associated hg1m hh1m (associated_of_dvd_dvd
      ((isCoprime_of_dvd hc12 hg1d hd2).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right g₁ g₂))
      ((isCoprime_of_dvd hc12 hd1 hg2d).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right h₁ h₂)))
    rw [h1] at heq; exact ⟨h1, mul_left_cancel₀ hh1m.ne_zero heq, h3⟩
  · have h1 : g₁ = 1 := monic_eq_one_of_dvd_one hg1m <| isUnit_iff_dvd_one.mp <|
      (isCoprime_of_dvd hc1f hg1d (heq ▸ dvd_mul_right g₁ _)).isUnit_of_dvd dvd_rfl
    have h2 : g₂ = 1 := monic_eq_one_of_dvd_one hg2m <| isUnit_iff_dvd_one.mp <|
      (isCoprime_of_dvd hc2f hg2d
        (heq ▸ dvd_trans (dvd_mul_right g₂ g₃) (dvd_mul_left _ g₁))).isUnit_of_dvd dvd_rfl
    rw [h1, h2, one_mul, one_mul] at heq; exact ⟨h1, h2, heq⟩

/-- If `|K| ≠ 2` and `f₁, f₂` are coprime monic divisors of `f` with `2 ≤ ω(f₁)` and
`1 ≤ ω(f₂)`, then `gcdGraph f {f₁, f₂}` is not perfect. -/
theorem not_isPerfect_of_two_coprime_omega [Fintype K] (hK : Fintype.card K ≠ 2)
    {f f₁ f₂ : K[X]} (hf : f.Monic)
    (hf₁ : f₁ ∈ monicDivisors f) (hf₂ : f₂ ∈ monicDivisors f) (hcop : polyGcd f₁ f₂ = 1)
    (hω₁ : 2 ≤ polyOmega f₁) (hω₂ : 1 ≤ polyOmega f₂) :
    ¬ (gcdGraph f {f₁, f₂}).IsPerfect := by
  classical
  obtain ⟨hf1m, hf1d⟩ := mem_monicDivisors.mp hf₁; obtain ⟨hf2m, hf2d⟩ := mem_monicDivisors.mp hf₂
  have hc12 : IsCoprime f₁ f₂ := (polyGcd_eq_one_iff_isCoprime hf2m.ne_zero).mp hcop
  have hf2_ne1 : f₂ ≠ 1 := fun h ↦ by have := (polyOmega_eq_zero_iff hf2m).mpr h; omega
  have hmax2 : ∀ d ∈ ({f₁, f₂} : Set K[X]), d ≠ f₂ → ¬ f₂ ∣ d := by
    rintro d (rfl | rfl) hne h2d
    · exact hf2_ne1 (monic_eq_one_of_dvd_one hf2m (hcop ▸ dvd_polyGcd h2d dvd_rfl))
    · exact hne rfl
  by_cases hω_div : 3 ≤ polyOmega (f / f₂)
  · exact (not_isPerfect_of_polyOmega_div_ge_three hK hf (Set.mem_insert_of_mem _ rfl)
      (by rintro d (rfl | rfl); exacts [hf₁, hf₂]) hmax2 hω_div).2
  · push Not at hω_div
    have hq2_mon := (monic_div_of_dvd hf hf2m hf2d).1
    have hf1_dvd_q : f₁ ∣ f / f₂ := (mul_dvd_mul_iff_left hf2m.ne_zero).mp <| by
      rw [(monic_div_of_dvd hf hf2m hf2d).2, mul_comm]; exact hc12.mul_dvd hf1d hf2d
    have hω_le := polyOmega_le_of_dvd hq2_mon.ne_zero hf1_dvd_q
    have hω1_eq2 : polyOmega f₁ = 2 := by omega
    have hωq_eq2 : polyOmega (f / f₂) = 2 := by omega
    rw [polyOmega_def] at hω1_eq2
    obtain ⟨p₁, p₂, hp12, hnf_f1⟩ := Finset.card_eq_two.mp hω1_eq2
    obtain ⟨a₁, a₂, hp1m, hp2m, hp1i, hp2i, ha1, ha2, hf1_eq, _⟩ :=
      poly_factor_pair hf1m hp12 hnf_f1
    have hnf_q2 : (UniqueFactorizationMonoid.normalizedFactors (f / f₂)).toFinset = {p₁, p₂} := by
      refine (Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_)
        (by rw [← polyOmega_def, hωq_eq2, Finset.card_pair hp12])).symm
      rw [← hnf_f1] at hr; have ⟨hrm, hri⟩ := monic_and_irreducible_of_mem_normalizedFactors hr
      obtain ⟨q, hqmem, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hq2_mon.ne_zero hri (dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
          (Multiset.mem_toFinset.mp hr)) hf1_dvd_q)
      have hqm := (monic_and_irreducible_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mpr hqmem)).1
      exact Multiset.mem_toFinset.mpr ((monic_eq_of_associated hrm hqm hass) ▸ hqmem)
    obtain ⟨b₁, b₂, _, _, _, _, hb1, hb2, hq2_eq, hc_H1_H2⟩ := poly_factor_pair hq2_mon hp12 hnf_q2
    have hpow_le : ∀ {p : K[X]} {a b : ℕ}, Irreducible p → p ^ a ∣ p ^ b → a ≤ b :=
      fun {p a b} hi hd ↦ by
        by_contra hlt; have hdiv := dvd_trans (pow_dvd_pow p (show b + 1 ≤ a by omega)) hd
        rw [pow_succ] at hdiv
        exact hi.not_isUnit (isUnit_of_dvd_one
          ((mul_dvd_mul_iff_left (pow_ne_zero b hi.ne_zero)).mp (by simpa using hdiv)))
    have hab1 : a₁ ≤ b₁ := hpow_le hp1i <|
      ((isCoprime_of_dvd hc_H1_H2
        (dvd_pow_self p₁ (by omega)) dvd_rfl).pow_left).dvd_of_dvd_mul_right
        (hq2_eq ▸ dvd_trans (hf1_eq ▸ dvd_mul_right _ _) hf1_dvd_q)
    have hab2 : a₂ ≤ b₂ := hpow_le hp2i <|
      ((isCoprime_of_dvd hc_H1_H2.symm
        (dvd_pow_self p₂ (by omega)) dvd_rfl).pow_left).dvd_of_dvd_mul_left
        (hq2_eq ▸ dvd_trans (hf1_eq ▸ dvd_mul_left _ _) hf1_dvd_q)
    set h₁ := p₁ ^ a₁; set h₂ := p₂ ^ a₂; set H₁ := p₁ ^ b₁; set H₂ := p₂ ^ b₂
    have hpow_ne1 : ∀ {p : K[X]} {e : ℕ}, Irreducible p → 1 ≤ e → p ^ e ≠ 1 := fun hi he h ↦
      hi.not_isUnit (isUnit_of_dvd_one (h ▸ dvd_pow_self _ (by omega)))
    have hH1_ne1 := hpow_ne1 hp1i hb1; have hH2_ne1 := hpow_ne1 hp2i hb2
    have hh1_ne1 := hpow_ne1 hp1i ha1; have hh2_ne1 := hpow_ne1 hp2i ha2
    have hfeq : f = H₁ * (H₂ * f₂) := by
      have hmul := (monic_div_of_dvd hf hf2m hf2d).2
      rw [hq2_eq] at hmul; linear_combination hmul.symm
    have hc_H1_f2 : IsCoprime H₁ f₂ := (isCoprime_of_dvd hc12
      (dvd_trans (dvd_pow_self p₁ (by omega)) (hf1_eq ▸ dvd_mul_right _ _)) dvd_rfl).pow_left
    have hc_H2_f2 : IsCoprime H₂ f₂ := (isCoprime_of_dvd hc12
      (dvd_trans (dvd_pow_self p₂ (by omega)) (hf1_eq ▸ dvd_mul_left _ _)) dvd_rfl).pow_left
    intro hperf; rw [hfeq, hf1_eq] at hperf
    obtain ⟨α, hα0, hα1⟩ := exists_ne_zero_ne_one (K := K) hK
    let valK : Fin 3 → K | 0 => 0 | 1 => 1 | 2 => α
    have hvalK : Function.Injective valK := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [valK, hα0, hα0.symm, hα1, hα1.symm] at hxy ⊢
    let valB : Fin 2 → K | 0 => 0 | 1 => 1
    have hvalB : Function.Injective valB := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [valB] at hxy ⊢
    let e₁ := crtRingEquiv (hc_H1_H2.mul_right hc_H1_f2); let e₂ := crtRingEquiv hc_H2_f2
    let lift3 : PolyQuot H₁ × PolyQuot H₂ × PolyQuot f₂ → PolyQuot (H₁ * (H₂ * f₂)) :=
      fun x ↦ e₁.symm (x.1, e₂.symm x.2)
    let coords : Fin 7 → Fin 3 × Fin 3 × Fin 2
      | 0 => (0, 0, 0) | 1 => (1, 1, 0) | 2 => (2, 0, 0) | 3 => (2, 0, 1)
      | 4 => (0, 1, 1) | 5 => (2, 2, 1) | 6 => (0, 0, 1)
    let mkC (h : K[X]) (c : Fin 3) (s : Fin 2) : K[X] := C (valK c) + ((s.val : ℤ) : K[X]) * h
    let mkVert (i : Fin 7) : PolyQuot (H₁ * (H₂ * f₂)) :=
      lift3 (mkQ H₁ (mkC h₁ (coords i).1 (coords i).2.2),
        mkQ H₂ (mkC h₂ (coords i).2.1 (coords i).2.2),
        mkQ f₂ (C (valB (coords i).2.2)))
    have hsub_mkC : ∀ (h : K[X]) (c₁ c₂ : Fin 3) (s₁ s₂ : Fin 2),
        mkC h c₁ s₁ - mkC h c₂ s₂ =
          C (valK c₁ - valK c₂) + (((s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : K[X]) * h :=
      fun h c₁ c₂ s₁ s₂ ↦ by simp only [mkC, map_sub, Int.cast_sub]; ring
    have hgcd_f2 : ∀ s₁ s₂ : Fin 2,
        polyGcd (C (valB s₁) - C (valB s₂)) f₂ = if s₁ ≠ s₂ then 1 else f₂ := fun s₁ s₂ ↦ by
      by_cases h : s₁ = s₂
      · simp [h, polyGcd_zero_left hf2m]
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, ← map_sub,
          polyGcd_eq_one_iff_isCoprime hf2m.ne_zero]
        obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (sub_ne_zero.mpr (hvalB.ne h)).isUnit
        exact ⟨(u⁻¹ : K[X]ˣ), 0, by rw [← hu]; simp⟩
    have hs_tri : ∀ s₁ s₂ : Fin 2, (s₁.val : ℤ) - (s₂.val : ℤ) = -1 ∨
        (s₁.val : ℤ) - (s₂.val : ℤ) = 0 ∨ (s₁.val : ℤ) - (s₂.val : ℤ) = 1 := by
      intro s₁ s₂; fin_cases s₁ <;> fin_cases s₂ <;> decide
    have hrep : ∀ i : Fin 7, ∃ p : K[X], mkQ (H₁ * (H₂ * f₂)) p = mkVert i ∧
        mkQ H₁ p = mkQ H₁ (mkC h₁ (coords i).1 (coords i).2.2) ∧
        mkQ H₂ p = mkQ H₂ (mkC h₂ (coords i).2.1 (coords i).2.2) ∧
        mkQ f₂ p = mkQ f₂ (C (valB (coords i).2.2)) := fun i ↦ by
      obtain ⟨p, hp⟩ := mkQ_surjective (H₁ * (H₂ * f₂)) (mkVert i)
      exact ⟨p, hp, by simpa [mkVert, lift3, e₁] using congrArg (fun z ↦ (e₁ z).1) hp,
        by simpa [mkVert, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).1) hp,
        by simpa [mkVert, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).2) hp⟩
    have haff_eq_one : ∀ {p : K[X]} {a b : ℕ} (hp : p.Monic) (hi : Irreducible p)
        (ha : 1 ≤ a) (hab : a ≤ b) (c₁ c₂ : Fin 3) (s₁ s₂ : Fin 2),
        polyGcd (mkC (p ^ a) c₁ s₁ - mkC (p ^ a) c₂ s₂) (p ^ b) = 1 ↔ c₁ ≠ c₂ := by
      intro p a b hp hi ha hab c₁ c₂ s₁ s₂
      rw [hsub_mkC, polyGcd_affine_prime_pow hp hi ha hab _ _ (hs_tri s₁ s₂)]
      have hne_a : p ^ a ≠ 1 := hpow_ne1 hi ha
      have hne_b : p ^ b ≠ 1 := hpow_ne1 hi (ha.trans hab)
      by_cases hc : c₁ = c₂
      · subst hc; simp only [sub_self, ne_eq, not_true_eq_false, ↓reduceIte, iff_false]
        split_ifs
        · exact hne_b
        · exact hne_a
      · have hsub : valK c₁ - valK c₂ ≠ 0 := sub_ne_zero.mpr (hvalK.ne hc)
        simp only [hsub, ne_eq, not_false_eq_true, ↓reduceIte, hc]
    have haff_eq_pow : ∀ {p : K[X]} {a b : ℕ} (hp : p.Monic) (hi : Irreducible p)
        (ha : 1 ≤ a) (hab : a ≤ b) (c₁ c₂ : Fin 3) {s₁ s₂ : Fin 2}, s₁ ≠ s₂ →
        (polyGcd (mkC (p ^ a) c₁ s₁ - mkC (p ^ a) c₂ s₂) (p ^ b) = p ^ a ↔ c₁ = c₂) := by
      intro p a b hp hi ha hab c₁ c₂ s₁ s₂ hs
      rw [hsub_mkC, polyGcd_affine_prime_pow hp hi ha hab _ _ (hs_tri s₁ s₂)]
      have hne_a : (1 : K[X]) ≠ p ^ a := (hpow_ne1 hi ha).symm
      have hs0 : (s₁.val : ℤ) - (s₂.val : ℤ) ≠ 0 := fun h ↦ hs (Fin.ext (by omega))
      by_cases hc : c₁ = c₂
      · subst hc; simp only [sub_self, ne_eq, not_true_eq_false, ↓reduceIte, hs0]
      · have hsub : valK c₁ - valK c₂ ≠ 0 := sub_ne_zero.mpr (hvalK.ne hc)
        simp only [hsub, ne_eq, not_false_eq_true, ↓reduceIte, hne_a, hc]
    have hv_adj : ∀ i j : Fin 7,
        (gcdGraph (H₁ * (H₂ * f₂)) {h₁ * h₂, f₂}).Adj (mkVert i) (mkVert j) ↔
          (SimpleGraph.cycleGraph 7).Adj i j := fun i j ↦ by
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hrep i; obtain ⟨q, hq, hq1, hq2, hq3⟩ := hrep j
      rw [← hp, ← hq, adj_two_coprime_crt_iff (hp1m.pow a₁) (hp1m.pow b₁) (hp2m.pow b₂) hf2m
        (pow_dvd_pow p₁ hab1) (pow_dvd_pow p₂ hab2) hh1_ne1 hf2_ne1 hc_H1_H2 hc_H1_f2 hc_H2_f2,
        show polyGcd (p - q) H₁ = polyGcd (mkC h₁ (coords i).1 (coords i).2.2 -
            mkC h₁ (coords j).1 (coords j).2.2) H₁ by
          rw [← polyGcdMod_mkQ, map_sub, hp1, hq1, ← map_sub, polyGcdMod_mkQ],
        show polyGcd (p - q) H₂ = polyGcd (mkC h₂ (coords i).2.1 (coords i).2.2 -
            mkC h₂ (coords j).2.1 (coords j).2.2) H₂ by
          rw [← polyGcdMod_mkQ, map_sub, hp2, hq2, ← map_sub, polyGcdMod_mkQ],
        show polyGcd (p - q) f₂ = polyGcd (C (valB (coords i).2.2) -
            C (valB (coords j).2.2)) f₂ by
          rw [← polyGcdMod_mkQ, map_sub, hp3, hq3, ← map_sub, polyGcdMod_mkQ],
        hgcd_f2]
      have hf2_1 : (if (coords i).2.2 ≠ (coords j).2.2 then (1 : K[X]) else f₂) = 1 ↔
          (coords i).2.2 ≠ (coords j).2.2 := by
        split_ifs with h <;> simp [h, hf2_ne1]
      have hf2_eq : (if (coords i).2.2 ≠ (coords j).2.2 then (1 : K[X]) else f₂) = f₂ ↔
          (coords i).2.2 = (coords j).2.2 := by
        by_cases h : (coords i).2.2 = (coords j).2.2 <;> simp [h, hf2_ne1.symm]
      rw [hf2_1, hf2_eq, haff_eq_one hp1m hp1i ha1 hab1, haff_eq_one hp2m hp2i ha2 hab2]
      have hfirst : (polyGcd (mkC h₁ (coords i).1 (coords i).2.2 -
              mkC h₁ (coords j).1 (coords j).2.2) H₁ = h₁ ∧
            polyGcd (mkC h₂ (coords i).2.1 (coords i).2.2 -
              mkC h₂ (coords j).2.1 (coords j).2.2) H₂ = h₂ ∧
            (coords i).2.2 ≠ (coords j).2.2) ↔
          ((coords i).1 = (coords j).1 ∧ (coords i).2.1 = (coords j).2.1 ∧
            (coords i).2.2 ≠ (coords j).2.2) := by
        refine ⟨fun ⟨h1, h2, hs⟩ ↦
            ⟨(haff_eq_pow hp1m hp1i ha1 hab1 _ _ hs).mp h1,
             (haff_eq_pow hp2m hp2i ha2 hab2 _ _ hs).mp h2, hs⟩,
          fun ⟨h1, h2, hs⟩ ↦
            ⟨(haff_eq_pow hp1m hp1i ha1 hab1 _ _ hs).mpr h1,
             (haff_eq_pow hp2m hp2i ha2 hab2 _ _ hs).mpr h2, hs⟩⟩
      rw [hfirst]
      fin_cases i <;> fin_cases j <;> decide
    have hv_inj : Function.Injective mkVert := fun i j hij ↦ by
      have hgcd_of_eq : ∀ {M x y : K[X]}, M.Monic → mkQ M x = mkQ M y → polyGcd (x - y) M = M :=
        fun hM h ↦ by rw [← polyGcdMod_mkQ, map_sub, h, sub_self, polyGcdMod_zero hM]
      have h1 := hgcd_of_eq (hp1m.pow b₁) (by
        simpa [mkVert, lift3, e₁] using congrArg (fun z ↦ (e₁ z).1) hij)
      have h2 := hgcd_of_eq (hp2m.pow b₂) (by
        simpa [mkVert, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).1) hij)
      have h3 := hgcd_of_eq hf2m (by
        simpa [mkVert, lift3, e₁, e₂] using congrArg (fun z ↦ (e₂ (e₁ z).2).2) hij)
      have hc1 : (coords i).1 = (coords j).1 := by
        by_contra hne
        exact hH1_ne1 (h1.symm.trans ((haff_eq_one hp1m hp1i ha1 hab1 _ _ _ _).mpr hne))
      have hc2 : (coords i).2.1 = (coords j).2.1 := by
        by_contra hne
        exact hH2_ne1 (h2.symm.trans ((haff_eq_one hp2m hp2i ha2 hab2 _ _ _ _).mpr hne))
      have hc3 : (coords i).2.2 = (coords j).2.2 := by
        by_contra hne
        simp only [hgcd_f2, hne, ne_eq, not_false_eq_true, ↓reduceIte] at h3
        exact hf2_ne1 h3.symm
      exact (show Function.Injective coords by decide) (Prod.ext hc1 (Prod.ext hc2 hc3))
    exact not_isPerfect_cycleGraph_of_odd_five_le ⟨3, rfl⟩ (by omega)
      (SimpleGraph.Embedding.isPerfect
        (⟨⟨mkVert, hv_inj⟩, fun {i j} ↦ hv_adj i j⟩ : SimpleGraph.cycleGraph 7 ↪g _) hperf)

/-! ### Product of Two Distinct Irreducible Polynomials (Remark 7.7(1)) -/

/-- For monic irreducible polynomials `p₁, p₂`, the gcd-graph `gcdGraph (p₁ * p₂) {p₁, p₂}`
equals the complement `(gcdGraph (p₁ * p₂) {1})ᶜ`. -/
theorem gcdGraph_two_irreducible_eq_compl {p₁ p₂ : K[X]} (hp₁ : p₁.Monic) (hp₂ : p₂.Monic)
    (hi₁ : Irreducible p₁) (hi₂ : Irreducible p₂) :
    gcdGraph (p₁ * p₂) {p₁, p₂} = (gcdGraph (p₁ * p₂) {1})ᶜ := by
  rw [gcdGraph_compl (hp₁.mul hp₂)]; congr 1; ext d
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, mem_properMonicDivisors]
  constructor
  · rintro (hd | hd) <;> subst d
    · exact ⟨⟨hp₁, dvd_mul_right p₁ p₂, fun h ↦ hi₂.not_isUnit
        ((mul_left_cancel₀ hp₁.ne_zero (by simpa using h.symm) : p₂ = 1) ▸ isUnit_one)⟩,
        fun h ↦ hi₁.not_isUnit (h ▸ isUnit_one)⟩
    · exact ⟨⟨hp₂, dvd_mul_left p₂ p₁, fun h ↦ hi₁.not_isUnit
        ((mul_right_cancel₀ hp₂.ne_zero (by simpa using h.symm) : p₁ = 1) ▸ isUnit_one)⟩,
        fun h ↦ hi₂.not_isUnit (h ▸ isUnit_one)⟩
  · rintro ⟨⟨hdmon, hd_dvd, hd_ne⟩, hd1⟩
    obtain ⟨q, hq_irr, hq_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor
      (fun hu ↦ hd1 (monic_eq_one_of_dvd_one hdmon (isUnit_iff_dvd_one.mp hu))) hdmon.ne_zero
    rcases hq_irr.prime.dvd_or_dvd (dvd_trans hq_dvd_d hd_dvd) with hqp1 | hqp2
    · rcases hi₁.dvd_iff.mp hqp1 with hu | hass
      · exact absurd hu hq_irr.not_isUnit
      · obtain ⟨r, hr⟩ := dvd_trans hass.dvd hq_dvd_d
        rcases hi₂.dvd_iff.mp ((mul_dvd_mul_iff_left hp₁.ne_zero).mp (hr ▸ hd_dvd)) with hu | h2
        · exact Or.inl (monic_eq_of_associated hdmon hp₁
            (hr ▸ (associated_mul_unit_right p₁ _ hu).symm))
        · exact absurd (monic_eq_of_associated hdmon (hp₁.mul hp₂)
            (hr ▸ (h2.mul_left p₁).symm)) hd_ne
    · rcases hi₂.dvd_iff.mp hqp2 with hu | hass
      · exact absurd hu hq_irr.not_isUnit
      · obtain ⟨r, hr⟩ := dvd_trans hass.dvd hq_dvd_d
        have hr_dvd : r ∣ p₁ := (mul_dvd_mul_iff_right hp₂.ne_zero).mp
          (by rw [mul_comm r p₂, ← hr]; exact hd_dvd)
        rcases hi₁.dvd_iff.mp hr_dvd with hu | h1
        · exact Or.inr (monic_eq_of_associated hdmon hp₂
            (hr ▸ (associated_mul_unit_right p₂ _ hu).symm))
        · exact absurd (monic_eq_of_associated hdmon (hp₁.mul hp₂)
            (by rw [hr, mul_comm]; exact (h1.mul_right p₂).symm)) hd_ne

/-- For distinct monic irreducible polynomials `p₁, p₂`, the gcd-graph `gcdGraph (p₁ * p₂) {p₁, p₂}`
is perfect (under standard Lean axioms). -/
theorem isPerfect_two_irreducible_product {p₁ p₂ : K[X]} (hp₁ : p₁.Monic) (hp₂ : p₂.Monic)
    (hi₁ : Irreducible p₁) (hi₂ : Irreducible p₂) (hne : p₁ ≠ p₂) :
    (gcdGraph (p₁ * p₂) {p₁, p₂}).IsPerfect := by
  rw [gcdGraph_two_irreducible_eq_compl hp₁ hp₂ hi₁ hi₂]
  have hcop : IsCoprime p₁ p₂ := isCoprime_of_irreducible_not_dvd hp₁ hi₁ hp₂.ne_zero fun h12 ↦
    (hi₂.dvd_iff.mp h12).elim hi₁.not_isUnit fun hass ↦
      hne (monic_eq_of_associated hp₁ hp₂ hass.symm)
  have htop : ∀ {p : K[X]}, p.Monic → Irreducible p → gcdGraph p {1} = ⊤ := fun {p} hp hi ↦ by
    ext u v; obtain ⟨a, rfl⟩ := mkQ_surjective p u; obtain ⟨b, rfl⟩ := mkQ_surjective p v
    rw [gcdGraph_adj, SimpleGraph.top_adj, Set.mem_singleton_iff, ← map_sub, polyGcdMod_mkQ,
      polyGcd_eq_one_iff_isCoprime hp.ne_zero, ne_eq, ← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]
    exact ⟨fun ⟨_, hc⟩ hd ↦ hi.not_isUnit (hc.symm.isUnit_of_dvd hd),
      fun hnd ↦ ⟨fun h ↦ hnd (by simp [h]),
        (isCoprime_of_irreducible_not_dvd hp hi (fun h ↦ hnd (by rw [h]; exact dvd_zero p))
          hnd).symm⟩⟩
  have hiso : gcdGraph (p₁ * p₂) {1} ≃g
      (⊤ : SimpleGraph (PolyQuot p₁)).tensorProd (⊤ : SimpleGraph (PolyQuot p₂)) := by
    rw [← htop hp₁ hi₁, ← htop hp₂ hi₂]
    exact unitaryCayleyMulIso hp₁ hp₂ hcop (fun h ↦ hi₁.not_isUnit (h ▸ isUnit_one))
      (fun h ↦ hi₂.not_isUnit (h ▸ isUnit_one))
  rw [hiso.compl.isPerfect_iff]
  exact isPerfect_compl_top_tensorProd_top (PolyQuot p₁) (PolyQuot p₂)

end PolynomialSection

end Papers.arxiv_2409_01929
