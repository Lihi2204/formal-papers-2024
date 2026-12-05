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

public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Core Definitions for gcd-Graphs over Polynomial Rings

This module defines the quotient ring `PolyQuot f := K[X] ⧸ Ideal.span {f}`, the canonical
monic greatest common divisor `polyGcdMod f`, the generating set `gcdGenSet f D`, and the
gcd-graph `gcdGraph f D` over `K[X]`, together with arithmetic functions (`polyOmega`,
`polyRad`, `polyMoebius`, `polyTotient`) and foundational structural lemmas (Lemma 3.5,
Remark 3.11, Lemma 5.4, CRT decompositions, and Cayley-graph connectedness).
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section PolyQuotBasic

variable {K : Type*} [Field K]

/-- The quotient ring `K[X] / (f)`. -/
abbrev PolyQuot (f : K[X]) : Type _ := K[X] ⧸ Ideal.span ({f} : Set K[X])

/-- The canonical quotient map `K[X] →+* PolyQuot f`. -/
noncomputable def mkQ (f : K[X]) : K[X] →+* PolyQuot f :=
  Ideal.Quotient.mk (Ideal.span ({f} : Set K[X]))

lemma mkQ_def (f : K[X]) : mkQ f = Ideal.Quotient.mk (Ideal.span ({f} : Set K[X])) := by
  unfold mkQ; rfl

@[simp]
lemma mkQ_eq_zero_iff {f p : K[X]} : mkQ f p = 0 ↔ f ∣ p := by
  rw [mkQ_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

@[simp]
lemma mkQ_eq_iff {f p q : K[X]} : mkQ f p = mkQ f q ↔ f ∣ (p - q) := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]

lemma mkQ_surjective (f : K[X]) : Function.Surjective (mkQ f) :=
  Ideal.Quotient.mk_surjective

/-- Helper: two associated monic polynomials are equal. -/
lemma monic_eq_of_associated {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, hq.leadingCoeff] at hlc
  have hdeg : (u : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : K[X]) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hcoeff : (u : K[X]).coeff 0 = 1 := by
      rw [← hdeg]
      exact hlc
    simp [hcoeff]
  simpa [hu1] using hu

/-- Helper: a monic polynomial dividing `1` equals `1`. -/
lemma monic_eq_one_of_dvd_one {p : K[X]} (hp : p.Monic) (h : p ∣ 1) : p = 1 :=
  monic_eq_of_associated hp Polynomial.monic_one
    (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h))

/-- Helper: `normalize p = p` when `p` is monic. -/
lemma normalize_eq_self_of_monic [DecidableEq K] {p : K[X]} (hp : p.Monic) :
    normalize p = p :=
  monic_eq_of_associated (Polynomial.monic_normalize hp.ne_zero) hp (normalize_associated p)

/-- The set of monic divisors of a polynomial `f`. -/
def monicDivisors (f : K[X]) : Set K[X] := {d | d.Monic ∧ d ∣ f}

/-- The set of proper monic divisors of a polynomial `f`. -/
def properMonicDivisors (f : K[X]) : Set K[X] := {d | d.Monic ∧ d ∣ f ∧ d ≠ f}

lemma monicDivisors_def (f : K[X]) : monicDivisors f = {d | d.Monic ∧ d ∣ f} := by
  unfold monicDivisors; rfl

lemma properMonicDivisors_def (f : K[X]) :
    properMonicDivisors f = {d | d.Monic ∧ d ∣ f ∧ d ≠ f} := by
  unfold properMonicDivisors; rfl

@[simp]
lemma mem_monicDivisors {f d : K[X]} : d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  rw [monicDivisors_def]; rfl

@[simp]
lemma mem_properMonicDivisors {f d : K[X]} :
    d ∈ properMonicDivisors f ↔ d.Monic ∧ d ∣ f ∧ d ≠ f := by
  rw [properMonicDivisors_def]; rfl

/-- Canonical monic gcd of two polynomials in `K[X]`. -/
noncomputable def polyGcd (p f : K[X]) : K[X] :=
  let _ := Classical.decEq K
  gcd p f

lemma polyGcd_eq_gcd [DecidableEq K] (p f : K[X]) : polyGcd p f = gcd p f := by
  unfold polyGcd
  congr!

lemma polyGcd_dvd_left (p f : K[X]) : polyGcd p f ∣ p := by
  classical
  rw [polyGcd_eq_gcd]
  exact gcd_dvd_left p f

lemma polyGcd_dvd_right (p f : K[X]) : polyGcd p f ∣ f := by
  classical
  rw [polyGcd_eq_gcd]
  exact gcd_dvd_right p f

lemma dvd_polyGcd {d p f : K[X]} (hp : d ∣ p) (hf : d ∣ f) : d ∣ polyGcd p f := by
  classical
  rw [polyGcd_eq_gcd]
  exact dvd_gcd hp hf

lemma polyGcd_monic_of_ne_zero {p f : K[X]} (hf : f ≠ 0) : (polyGcd p f).Monic := by
  classical
  rw [polyGcd_eq_gcd]
  have hne : gcd p f ≠ 0 := fun h => hf (zero_dvd_iff.mp (h ▸ gcd_dvd_right p f))
  rw [← normalize_gcd p f]
  exact Polynomial.monic_normalize hne

lemma polyGcd_eq_of_associated {p₁ f₁ p₂ f₂ : K[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h : Associated (polyGcd p₁ f₁) (polyGcd p₂ f₂)) :
    polyGcd p₁ f₁ = polyGcd p₂ f₂ :=
  monic_eq_of_associated (polyGcd_monic_of_ne_zero hf₁) (polyGcd_monic_of_ne_zero hf₂) h

lemma polyGcd_comm (p f : K[X]) : polyGcd p f = polyGcd f p := by
  classical
  simp only [polyGcd_eq_gcd, gcd_comm]

lemma polyGcd_neg_left (p f : K[X]) : polyGcd (-p) f = polyGcd p f := by
  classical
  simp only [polyGcd_eq_gcd]
  have h1 : gcd (-p) f ∣ gcd p f :=
    dvd_gcd (by simpa using dvd_neg.mpr (gcd_dvd_left (-p) f)) (gcd_dvd_right (-p) f)
  have h2 : gcd p f ∣ gcd (-p) f := dvd_gcd (dvd_neg.mpr (gcd_dvd_left p f)) (gcd_dvd_right p f)
  rw [← normalize_gcd (-p) f, ← normalize_gcd p f]
  exact normalize_eq_normalize_iff.mpr ⟨h1, h2⟩

lemma polyGcd_zero_left {f : K[X]} (hf : f.Monic) : polyGcd 0 f = f := by
  classical
  rw [polyGcd_eq_gcd, gcd_zero_left, normalize_eq_self_of_monic hf]

lemma polyGcd_one_left (f : K[X]) : polyGcd 1 f = 1 := by
  classical
  simp only [polyGcd_eq_gcd, gcd_one_left]

lemma polyGcd_one_right (p : K[X]) : polyGcd p 1 = 1 := by
  classical
  simp only [polyGcd_eq_gcd, gcd_one_right]

lemma polyGcd_eq_self_of_dvd {p f : K[X]} (hp : p.Monic) (hpf : p ∣ f) : polyGcd p f = p := by
  classical
  rw [polyGcd_eq_gcd]
  have h1 : gcd p f ∣ p := gcd_dvd_left p f
  have h2 : p ∣ gcd p f := dvd_gcd dvd_rfl hpf
  rw [← normalize_gcd p f]
  conv_rhs => rw [← normalize_eq_self_of_monic hp]
  exact normalize_eq_normalize_iff.mpr ⟨h1, h2⟩

lemma polyGcd_add_mul_right (p q f : K[X]) : polyGcd (p + q * f) f = polyGcd p f := by
  classical
  simp only [polyGcd_eq_gcd]
  have h1 : gcd (p + q * f) f ∣ gcd p f := by
    refine dvd_gcd ?_ (gcd_dvd_right _ _)
    have ha : gcd (p + q * f) f ∣ p + q * f := gcd_dvd_left _ _
    have hb : gcd (p + q * f) f ∣ q * f := dvd_mul_of_dvd_right (gcd_dvd_right _ _) q
    simpa using dvd_sub ha hb
  have h2 : gcd p f ∣ gcd (p + q * f) f :=
    dvd_gcd (dvd_add (gcd_dvd_left p f) (dvd_mul_of_dvd_right (gcd_dvd_right p f) q))
      (gcd_dvd_right p f)
  rw [← normalize_gcd (p + q * f) f, ← normalize_gcd p f]
  exact normalize_eq_normalize_iff.mpr ⟨h1, h2⟩

lemma polyGcd_eq_of_dvd_sub {p q f : K[X]} (h : f ∣ p - q) : polyGcd p f = polyGcd q f := by
  obtain ⟨r, hr⟩ := h
  have hp : p = q + r * f := by linear_combination hr
  rw [hp, polyGcd_add_mul_right]

lemma polyGcd_mul_left {g p f : K[X]} (hg : g.Monic) :
    polyGcd (g * p) (g * f) = g * polyGcd p f := by
  classical
  simp only [polyGcd_eq_gcd, gcd_mul_left, normalize_eq_self_of_monic hg]

/-- Lemma 3.5 (`lem:gcd_lem`): If `g ∣ f`, then `gcd(h, g) = gcd(gcd(h, f), g)` for all `h`. -/
lemma polyGcd_polyGcd_of_dvd {f g : K[X]} (hgf : g ∣ f) (h : K[X]) :
    polyGcd (polyGcd h f) g = polyGcd h g := by
  classical
  simp only [polyGcd_eq_gcd]
  have h1 : gcd (gcd h f) g ∣ gcd h g :=
    dvd_gcd (dvd_trans (gcd_dvd_left _ _) (gcd_dvd_left _ _)) (gcd_dvd_right _ _)
  have h2 : gcd h g ∣ gcd (gcd h f) g :=
    dvd_gcd (dvd_gcd (gcd_dvd_left _ _) (dvd_trans (gcd_dvd_right _ _) hgf)) (gcd_dvd_right _ _)
  rw [← normalize_gcd (gcd h f) g, ← normalize_gcd h g]
  exact normalize_eq_normalize_iff.mpr ⟨h1, h2⟩

/-- Canonical monic `gcd(u, f)` well-defined on `PolyQuot f`. -/
noncomputable def polyGcdMod (f : K[X]) (u : PolyQuot f) : K[X] :=
  Quotient.liftOn u (fun p ↦ polyGcd p f) (fun p q hpq ↦ by
    have hsub : f ∣ p - q := by
      have hmem : p - q ∈ Ideal.span ({f} : Set K[X]) := by
        simpa [Submodule.quotientRel_def] using hpq
      exact Ideal.mem_span_singleton.mp hmem
    exact polyGcd_eq_of_dvd_sub hsub)

@[simp]
lemma polyGcdMod_mkQ (f p : K[X]) : polyGcdMod f (mkQ f p) = polyGcd p f := by
  unfold polyGcdMod mkQ; rfl

lemma polyGcdMod_neg (f : K[X]) (u : PolyQuot f) : polyGcdMod f (-u) = polyGcdMod f u := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  rw [← map_neg, polyGcdMod_mkQ, polyGcdMod_mkQ, polyGcd_neg_left]

lemma polyGcdMod_zero {f : K[X]} (hf : f.Monic) : polyGcdMod f 0 = f := by
  rw [← map_zero (mkQ f), polyGcdMod_mkQ, polyGcd_zero_left hf]

lemma polyGcdMod_dvd (f : K[X]) (u : PolyQuot f) : polyGcdMod f u ∣ f := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  exact polyGcd_dvd_right p f

lemma polyGcdMod_monic {f : K[X]} (hf : f ≠ 0) (u : PolyQuot f) : (polyGcdMod f u).Monic := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  exact polyGcd_monic_of_ne_zero hf

lemma polyGcd_eq_one_iff_isCoprime {p f : K[X]} (hf : f ≠ 0) :
    polyGcd p f = 1 ↔ IsCoprime p f := by
  classical
  constructor
  · intro h
    have heuc : IsUnit (EuclideanDomain.gcd p f) := by
      have hdvd : EuclideanDomain.gcd p f ∣ polyGcd p f :=
        dvd_polyGcd (EuclideanDomain.gcd_dvd_left p f) (EuclideanDomain.gcd_dvd_right p f)
      rw [h] at hdvd
      exact isUnit_of_dvd_one hdvd
    obtain ⟨u, hu⟩ := heuc
    have hbez : (u : K[X]) = p * EuclideanDomain.gcdA p f + f * EuclideanDomain.gcdB p f := by
      rw [hu, EuclideanDomain.gcd_eq_gcd_ab p f]
    refine ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA p f,
      (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB p f, ?_⟩
    have hmul : (u⁻¹ : K[X]ˣ) * (u : K[X]) = 1 := by exact_mod_cast u.inv_mul
    calc
      (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA p f * p +
          (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB p f * f
        = (u⁻¹ : K[X]ˣ) * (p * EuclideanDomain.gcdA p f + f * EuclideanDomain.gcdB p f) := by ring
      _ = (u⁻¹ : K[X]ˣ) * (u : K[X]) := by rw [← hbez]
      _ = 1 := hmul
  · rintro ⟨a, b, hab⟩
    have h1 : polyGcd p f ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (polyGcd_dvd_left p f) a)
        (dvd_mul_of_dvd_right (polyGcd_dvd_right p f) b)
    exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hf) h1

lemma polyGcdMod_eq_one_iff_isUnit {f : K[X]} (hf : f ≠ 0) (u : PolyQuot f) :
    polyGcdMod f u = 1 ↔ IsUnit u := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  rw [polyGcdMod_mkQ, polyGcd_eq_one_iff_isCoprime hf]
  constructor
  · rintro ⟨a, b, hab⟩
    refine isUnit_iff_exists_inv.mpr ⟨mkQ f a, ?_⟩
    rw [← map_mul, ← map_one (mkQ f), mkQ_eq_iff]
    refine ⟨-b, ?_⟩
    linear_combination hab
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    obtain ⟨q, hq⟩ := mkQ_surjective f v
    have hdvd : f ∣ p * q - 1 := by
      rw [← mkQ_eq_iff, map_mul, map_one, hq]
      exact huv
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨q, -r, ?_⟩
    linear_combination hr

lemma polyGcdMod_mul_unit {f : K[X]} {a : (PolyQuot f)ˣ} (u : PolyQuot f) :
    polyGcdMod f ((a : PolyQuot f) * u) = polyGcdMod f u := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  obtain ⟨q, hq⟩ := mkQ_surjective f (a : PolyQuot f)
  obtain ⟨r, hr⟩ := mkQ_surjective f ((a⁻¹ : (PolyQuot f)ˣ) : PolyQuot f)
  rw [← hq, ← map_mul, polyGcdMod_mkQ, polyGcdMod_mkQ]
  have hqr : f ∣ q * r - 1 := by
    rw [← mkQ_eq_iff, map_mul, map_one, hq, hr]
    exact a.mul_inv
  obtain ⟨t, ht⟩ := hqr
  classical
  simp only [polyGcd_eq_gcd]
  have h1 : gcd (q * p) f ∣ gcd p f := by
    refine dvd_gcd ?_ (gcd_dvd_right _ _)
    have ha : gcd (q * p) f ∣ q * p * r := dvd_mul_of_dvd_left (gcd_dvd_left _ _) r
    have hb : gcd (q * p) f ∣ f * t * p :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (gcd_dvd_right _ _) t) p
    have hsub := dvd_sub ha hb
    have heq : q * p * r - f * t * p = p := by linear_combination p * ht
    rwa [heq] at hsub
  have h2 : gcd p f ∣ gcd (q * p) f :=
    dvd_gcd (dvd_mul_of_dvd_right (gcd_dvd_left p f) q) (gcd_dvd_right p f)
  rw [← normalize_gcd (q * p) f, ← normalize_gcd p f]
  exact normalize_eq_normalize_iff.mpr ⟨h1, h2⟩

lemma polyGcdMod_eq_self_iff_eq_zero {f : K[X]} (hf : f.Monic) (u : PolyQuot f) :
    polyGcdMod f u = f ↔ u = 0 := by
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  rw [polyGcdMod_mkQ, mkQ_eq_zero_iff]
  constructor
  · intro h
    rw [← h]
    exact polyGcd_dvd_left p f
  · intro hfp
    rw [polyGcd_comm]
    exact polyGcd_eq_self_of_dvd hf hfp

/-- The generating set `S_D = {u ∈ K[X]/(f) : gcd(u, f) ∈ D}` (Definition 1.3). -/
def gcdGenSet (f : K[X]) (D : Set K[X]) : Set (PolyQuot f) :=
  {u | polyGcdMod f u ∈ D}

lemma gcdGenSet_def (f : K[X]) (D : Set K[X]) :
    gcdGenSet f D = {u | polyGcdMod f u ∈ D} := by
  unfold gcdGenSet; rfl

@[simp]
lemma mem_gcdGenSet {f : K[X]} {D : Set K[X]} {u : PolyQuot f} :
    u ∈ gcdGenSet f D ↔ polyGcdMod f u ∈ D := by
  rw [gcdGenSet_def]; rfl

lemma neg_mem_gcdGenSet_iff {f : K[X]} {D : Set K[X]} {u : PolyQuot f} :
    -u ∈ gcdGenSet f D ↔ u ∈ gcdGenSet f D := by
  simp [polyGcdMod_neg]

lemma zero_notMem_gcdGenSet {f : K[X]} {D : Set K[X]} (hf : f.Monic) (hD : f ∉ D) :
    (0 : PolyQuot f) ∉ gcdGenSet f D := by
  simp [polyGcdMod_zero hf, hD]

/-- The gcd-graph `G_f(D) = Γ(K[X]/(f), S_D)` (Definition 1.3). -/
noncomputable def gcdGraph (f : K[X]) (D : Set K[X]) : SimpleGraph (PolyQuot f) :=
  SimpleGraph.circulantGraph (gcdGenSet f D)

lemma gcdGraph_def (f : K[X]) (D : Set K[X]) :
    gcdGraph f D = SimpleGraph.circulantGraph (gcdGenSet f D) := by
  unfold gcdGraph; rfl

@[simp]
lemma gcdGraph_adj {f : K[X]} {D : Set K[X]} {u v : PolyQuot f} :
    (gcdGraph f D).Adj u v ↔ u ≠ v ∧ polyGcdMod f (u - v) ∈ D := by
  rw [gcdGraph_def]
  change u ≠ v ∧ (u - v ∈ gcdGenSet f D ∨ v - u ∈ gcdGenSet f D) ↔ _
  have hsym : v - u ∈ gcdGenSet f D ↔ u - v ∈ gcdGenSet f D := by
    rw [← neg_sub u v, neg_mem_gcdGenSet_iff]
  simp [hsym]

lemma gcdGraph_adj_of_proper {f : K[X]} {D : Set K[X]} (hf : f.Monic) (hD : f ∉ D)
    {u v : PolyQuot f} :
    (gcdGraph f D).Adj u v ↔ polyGcdMod f (u - v) ∈ D := by
  rw [gcdGraph_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro huv
  subst huv
  rw [sub_self, polyGcdMod_zero hf] at h
  exact hD h

/-- The unitary Cayley graph `G_f({1})` coincides with `SimpleGraph.unitaryCayley (PolyQuot f)`. -/
theorem gcdGraph_singleton_one_eq_unitaryCayley {f : K[X]} (hf : f ≠ 0) :
    gcdGraph f {1} = SimpleGraph.unitaryCayley (PolyQuot f) := by
  ext u v
  rw [gcdGraph_adj, SimpleGraph.unitaryCayley_adj]
  simp only [Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf]
  constructor
  · rintro ⟨hne, hu⟩
    refine ⟨hne, v - u, ?_, Or.inl (by abel)⟩
    have : v - u = -(u - v) := by abel
    rw [this]
    exact hu.neg
  · rintro ⟨hne, w, hw, h1 | h2⟩
    · have : u - v = -w := by rw [← h1]; abel
      exact ⟨hne, this ▸ hw.neg⟩
    · have : u - v = w := by rw [← h2]; abel
      exact ⟨hne, this ▸ hw⟩

/-- Remark 3.11 (`rem:anti_connected`): The complement of `G_f(D)` is
`G_f(properMonicDivisors f \ D)`. -/
theorem gcdGraph_compl {f : K[X]} (hf : f.Monic) (D : Set K[X]) :
    (gcdGraph f D)ᶜ = gcdGraph f (properMonicDivisors f \ D) := by
  ext u v
  rw [SimpleGraph.compl_adj, gcdGraph_adj, gcdGraph_adj]
  constructor
  · rintro ⟨huv, hnot⟩
    refine ⟨huv, ⟨polyGcdMod_monic hf.ne_zero _, polyGcdMod_dvd f _, ?_⟩, fun h => hnot ⟨huv, h⟩⟩
    intro heq
    exact huv (sub_eq_zero.mp ((polyGcdMod_eq_self_iff_eq_zero hf _).mp heq))
  · rintro ⟨huv, _, hnot⟩
    exact ⟨huv, fun h => hnot h.2⟩

/-- Projection map `Φ_{f,g} : K[X]/(f) →+* K[X]/(g)` for `g ∣ f`. -/
noncomputable def projMap {f g : K[X]} (hgf : g ∣ f) : PolyQuot f →+* PolyQuot g :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hgf)

@[simp]
lemma projMap_mkQ {f g : K[X]} (hgf : g ∣ f) (p : K[X]) :
    projMap hgf (mkQ f p) = mkQ g p := by
  unfold projMap mkQ; rfl

lemma projMap_surjective {f g : K[X]} (hgf : g ∣ f) : Function.Surjective (projMap hgf) := by
  intro y
  obtain ⟨p, rfl⟩ := mkQ_surjective g y
  exact ⟨mkQ f p, projMap_mkQ hgf p⟩

/-- Projected divisor set `D̄ = {gcd(d, g) : d ∈ D}` (Proposition 3.6). -/
noncomputable def projDivisors (g : K[X]) (D : Set K[X]) : Set K[X] :=
  (fun d ↦ polyGcd d g) '' D

lemma projDivisors_def (g : K[X]) (D : Set K[X]) :
    projDivisors g D = (fun d ↦ polyGcd d g) '' D := by
  unfold projDivisors; rfl

@[simp]
lemma mem_projDivisors {g : K[X]} {D : Set K[X]} {d : K[X]} :
    d ∈ projDivisors g D ↔ ∃ f_i ∈ D, polyGcd f_i g = d := by
  rw [projDivisors_def]; rfl

/-- Divisor set `D_g = {d / g : d ∈ D, g ∣ d}` (Lemma 5.4). -/
def idealDivisors (g : K[X]) (D : Set K[X]) : Set K[X] :=
  {q | q.Monic ∧ g * q ∈ D}

lemma idealDivisors_def (g : K[X]) (D : Set K[X]) :
    idealDivisors g D = {q | q.Monic ∧ g * q ∈ D} := by
  unfold idealDivisors; rfl

@[simp]
lemma mem_idealDivisors {g : K[X]} {D : Set K[X]} {q : K[X]} :
    q ∈ idealDivisors g D ↔ q.Monic ∧ g * q ∈ D := by
  rw [idealDivisors_def]; rfl

/-- `gcd` of a finite set of polynomials (normalized). -/
noncomputable def gcdFinset (D : Finset K[X]) : K[X] :=
  let _ := Classical.decEq K
  D.gcd id

lemma gcdFinset_def [DecidableEq K] (D : Finset K[X]) : gcdFinset D = D.gcd id := by
  unfold gcdFinset
  congr!

lemma gcdFinset_dvd {D : Finset K[X]} {p : K[X]} (hp : p ∈ D) : gcdFinset D ∣ p := by
  classical
  rw [gcdFinset_def]
  exact Finset.gcd_dvd hp

lemma dvd_gcdFinset {D : Finset K[X]} {d : K[X]} (hd : ∀ p ∈ D, d ∣ p) : d ∣ gcdFinset D := by
  classical
  rw [gcdFinset_def]
  exact Finset.dvd_gcd hd

/-- Number of distinct monic irreducible factors `ω(f)` of a polynomial `f`. -/
noncomputable def polyOmega (f : K[X]) : ℕ :=
  let _ := Classical.decEq K
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

lemma polyOmega_def [DecidableEq K] (f : K[X]) :
    polyOmega f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card := by
  unfold polyOmega
  congr!

/-- Radical `rad(f)` of a polynomial `f`: product of its distinct monic irreducible factors. -/
noncomputable def polyRad (f : K[X]) : K[X] :=
  let _ := Classical.decEq K
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.prod id

lemma polyRad_def [DecidableEq K] (f : K[X]) :
    polyRad f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset.prod id := by
  unfold polyRad
  congr!

/-- Möbius function `μ(f)` on `K[X]` (Section 6.2). -/
noncomputable def polyMoebius (f : K[X]) : ℤ :=
  let _ := Classical.dec (Squarefree f)
  if Squarefree f then (-1 : ℤ) ^ polyOmega f else 0

lemma polyMoebius_of_squarefree {f : K[X]} (hf : Squarefree f) :
    polyMoebius f = (-1 : ℤ) ^ polyOmega f := by
  unfold polyMoebius
  simp [hf]

lemma polyMoebius_of_not_squarefree {f : K[X]} (hf : ¬ Squarefree f) :
    polyMoebius f = 0 := by
  unfold polyMoebius
  simp [hf]

lemma polyMoebius_one : polyMoebius (1 : K[X]) = 1 := by
  classical
  rw [polyMoebius_of_squarefree squarefree_one, polyOmega_def]
  simp

lemma polyRad_monic (f : K[X]) : (polyRad f).Monic := by
  classical
  rw [polyRad_def]
  refine Polynomial.monic_prod_of_monic _ _ fun p hp => ?_
  have hmem := Multiset.mem_toFinset.mp hp
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
  have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hmem
  rw [← hnorm]
  exact Polynomial.monic_normalize hirr.ne_zero

private lemma prime_dvd_finset_prod_iff {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (g : ι → R) : p ∣ s.prod g ↔ ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

lemma irreducible_dvd_polyRad_iff {f p : K[X]} (hf : f ≠ 0) (hp : Irreducible p) :
    p ∣ polyRad f ↔ p ∣ f := by
  classical
  rw [polyRad_def, prime_dvd_finset_prod_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqmem := Multiset.mem_toFinset.mp hq
    exact dvd_trans hpq (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqmem)
  · intro hpf
    obtain ⟨q, hqmem, hass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hp hpf
    exact ⟨q, Multiset.mem_toFinset.mpr hqmem, hass.dvd⟩

lemma polyRad_eq_self_of_squarefree {f : K[X]} (hf : f.Monic) (hsq : Squarefree f) :
    polyRad f = f := by
  classical
  rw [polyRad_def]
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    UniqueFactorizationMonoid.normalizedFactors_nodup hsq.isRadical
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
  have heq : (UniqueFactorizationMonoid.normalizedFactors f).toFinset.prod id =
      (UniqueFactorizationMonoid.normalizedFactors f).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id, Multiset.toFinset_val, hnodup.dedup]
  rw [heq]
  have hm : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic := by
    rw [← heq, ← polyRad_def]
    exact polyRad_monic f
  exact monic_eq_of_associated hm hf hprod

end PolyQuotBasic

section FinitePolyQuot

variable {K : Type*} [Field K]

/-- Canonical equivalence `PolyQuot f ≃ (Fin f.natDegree → K)` for `f ≠ 0`. -/
noncomputable def polyQuotEquivFun {f : K[X]} (hf : f ≠ 0) :
    PolyQuot f ≃ (Fin f.natDegree → K) :=
  (AdjoinRoot.powerBasis hf).basis.equivFun.toEquiv

lemma polyQuot_finite [Finite K] {f : K[X]} (hf : f ≠ 0) : Finite (PolyQuot f) :=
  Finite.of_equiv (Fin f.natDegree → K) (polyQuotEquivFun hf).symm

lemma natCard_polyQuot [Fintype K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (PolyQuot f) = (Fintype.card K) ^ f.natDegree := by
  rw [Nat.card_congr (polyQuotEquivFun hf), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- Euler totient function `φ(f) = |(K[X]/(f))ˣ|` (Theorem 6.14). -/
noncomputable def polyTotient (f : K[X]) : ℕ :=
  Nat.card (PolyQuot f)ˣ

lemma polyTotient_def (f : K[X]) : polyTotient f = Nat.card (PolyQuot f)ˣ := by
  unfold polyTotient; rfl

/-- `G_f(D)` is `|S_D|`-regular when `f ∉ D` (Section 1). -/
theorem gcdGraph_isRegularOfDegree {f : K[X]} (hf : f.Monic) {D : Set K[X]}
    (hD : f ∉ D) [Fintype (PolyQuot f)] [DecidableRel (gcdGraph f D).Adj] :
    (gcdGraph f D).IsRegularOfDegree (Nat.card (gcdGenSet f D)) := by
  classical
  intro u
  rw [SimpleGraph.degree, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  refine Finset.card_bij (fun v _ => u - v) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset, gcdGraph_adj_of_proper hf hD] at hv
    exact Set.mem_toFinset.mpr hv
  · intro v₁ _ v₂ _ h
    exact sub_right_injective h
  · intro s hs
    have hs' : s ∈ gcdGenSet f D := Set.mem_toFinset.mp hs
    refine ⟨u - s, ?_, sub_sub_cancel u s⟩
    rw [SimpleGraph.mem_neighborFinset, gcdGraph_adj_of_proper hf hD, sub_sub_cancel]
    exact hs'

end FinitePolyQuot

section StructuralLemmas

variable {K : Type*} [Field K]

/-- A `circulantGraph S` with symmetric `S` is connected iff `AddSubgroup.closure S = ⊤`. -/
theorem circulantGraph_connected_iff {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : ∀ x ∈ S, -x ∈ S) :
    (SimpleGraph.circulantGraph S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro x _
    have hreach : (SimpleGraph.circulantGraph S).Reachable 0 x := hconn.preconnected 0 x
    obtain ⟨w⟩ := hreach
    suffices ∀ {u v : G} (_ : (SimpleGraph.circulantGraph S).Walk u v),
        v - u ∈ AddSubgroup.closure S by
      simpa using this w
    intro u v w
    induction w with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hba : b - a ∈ AddSubgroup.closure S := by
        change a ≠ b ∧ (a - b ∈ S ∨ b - a ∈ S) at hab
        rcases hab.2 with h1 | h2
        · have : -(a - b) ∈ S := hS _ h1
          simpa using AddSubgroup.subset_closure this
        · exact AddSubgroup.subset_closure h2
      have hca : c - a = (c - b) + (b - a) := by abel
      rw [hca]
      exact AddSubgroup.add_mem _ ih hba
  · intro hgen
    refine ⟨fun u v => ?_⟩
    have hmem : v - u ∈ AddSubgroup.closure S := by rw [hgen]; trivial
    suffices ∀ d ∈ AddSubgroup.closure S, ∀ a : G,
        (SimpleGraph.circulantGraph S).Reachable a (a + d) by
      simpa using this (v - u) hmem u
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem s hs =>
      intro a
      by_cases hs0 : s = 0
      · subst hs0; simp
      · refine SimpleGraph.Adj.reachable ?_
        change a ≠ a + s ∧ (a - (a + s) ∈ S ∨ (a + s) - a ∈ S)
        exact ⟨fun h => hs0 (by simpa using h.symm), Or.inr (by simpa using hs)⟩
    | zero => intro a; simp
    | add x y _ _ ihx ihy =>
      intro a
      rw [← add_assoc]
      exact (ihx a).trans (ihy (a + x))
    | neg x _ ihx =>
      intro a
      have h := ihx (a - x)
      rw [sub_add_cancel] at h
      simpa [sub_eq_add_neg] using h.symm

/-- Lemma 5.4 (`lem:induced_graph_ideal`): For `g ∣ f` monic, the induced subgraph of `G_f(D)`
on the ideal `(g) ⊆ K[X]/(f)` is isomorphic to `G_{f/g}(D_g)`. -/
noncomputable def inducedIdealIso {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f)
    (D : Set K[X]) :
    (gcdGraph f D).induce (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) ≃g
      gcdGraph (f / g) (idealDivisors g D) := by
  have hfg : g * (f / g) = f := by
    obtain ⟨q, hq⟩ := hgf
    rw [hq, mul_div_cancel_left₀ q hg.ne_zero]
  have hqmon : (f / g).Monic := by
    have hlc : g.leadingCoeff * (f / g).leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, hfg, hf.leadingCoeff]
    rw [hg.leadingCoeff, one_mul] at hlc
    exact hlc
  let toIdeal : PolyQuot (f / g) → Ideal.span ({mkQ f g} : Set (PolyQuot f)) := fun x =>
    ⟨Quotient.liftOn x (fun m => mkQ f (g * m)) (fun m₁ m₂ hm => by
      have hdvd : (f / g) ∣ m₁ - m₂ := by
        have hmem : m₁ - m₂ ∈ Ideal.span ({f / g} : Set K[X]) := by
          simpa [Submodule.quotientRel_def] using hm
        exact Ideal.mem_span_singleton.mp hmem
      rw [mkQ_eq_iff, ← mul_sub, ← hfg]
      exact mul_dvd_mul_left g hdvd), by
      obtain ⟨m, rfl⟩ := mkQ_surjective (f / g) x
      change mkQ f (g * m) ∈ Ideal.span ({mkQ f g} : Set (PolyQuot f))
      rw [map_mul, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _⟩
  have htoIdeal_mk : ∀ m : K[X], (toIdeal (mkQ (f / g) m) : PolyQuot f) = mkQ f (g * m) :=
    fun _ => rfl
  have hbij : Function.Bijective toIdeal := by
    constructor
    · intro x y hxy
      obtain ⟨m₁, rfl⟩ := mkQ_surjective (f / g) x
      obtain ⟨m₂, rfl⟩ := mkQ_surjective (f / g) y
      have hval : mkQ f (g * m₁) = mkQ f (g * m₂) := congrArg Subtype.val hxy
      rw [mkQ_eq_iff, ← mul_sub, ← hfg] at hval
      rw [mkQ_eq_iff]
      exact (mul_dvd_mul_iff_left hg.ne_zero).mp hval
    · rintro ⟨u, hu⟩
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨v, rfl⟩ := hu
      obtain ⟨m, rfl⟩ := mkQ_surjective f v
      exact ⟨mkQ (f / g) m, Subtype.ext (by simp [htoIdeal_mk, map_mul])⟩
  refine ({ toEquiv := Equiv.ofBijective toIdeal hbij, map_rel_iff' := ?_ } :
      gcdGraph (f / g) (idealDivisors g D) ≃g _).symm
  intro x y
  obtain ⟨m₁, rfl⟩ := mkQ_surjective (f / g) x
  obtain ⟨m₂, rfl⟩ := mkQ_surjective (f / g) y
  change (gcdGraph f D).Adj (mkQ f (g * m₁)) (mkQ f (g * m₂)) ↔
    (gcdGraph (f / g) (idealDivisors g D)).Adj (mkQ (f / g) m₁) (mkQ (f / g) m₂)
  rw [gcdGraph_adj, gcdGraph_adj]
  have hne : mkQ f (g * m₁) ≠ mkQ f (g * m₂) ↔ mkQ (f / g) m₁ ≠ mkQ (f / g) m₂ := by
    rw [not_iff_not, mkQ_eq_iff, mkQ_eq_iff, ← mul_sub]
    conv_lhs => rw [← hfg]
    rw [mul_dvd_mul_iff_left hg.ne_zero]
  rw [← map_sub, ← map_sub, polyGcdMod_mkQ, polyGcdMod_mkQ, ← mul_sub]
  have hgcd : polyGcd (g * (m₁ - m₂)) f = g * polyGcd (m₁ - m₂) (f / g) := by
    conv_lhs => rw [← hfg]
    exact polyGcd_mul_left hg
  rw [hgcd, hne, mem_idealDivisors]
  simp [polyGcd_monic_of_ne_zero hqmon.ne_zero]

private lemma isCoprime_span_singleton {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) :
    IsCoprime (Ideal.span ({f₁} : Set K[X])) (Ideal.span ({f₂} : Set K[X])) := by
  obtain ⟨a, b, hab⟩ := hcop
  rw [Ideal.isCoprime_iff_exists]
  exact ⟨a * f₁, Ideal.mem_span_singleton.mpr (dvd_mul_left f₁ a),
    b * f₂, Ideal.mem_span_singleton.mpr (dvd_mul_left f₂ b), hab⟩

/-- CRT ring isomorphism `PolyQuot (f₁ * f₂) ≃+* PolyQuot f₁ × PolyQuot f₂` for coprime `f₁, f₂`. -/
noncomputable def crtRingEquiv {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) :
    PolyQuot (f₁ * f₂) ≃+* PolyQuot f₁ × PolyQuot f₂ :=
  (Ideal.quotEquivOfEq (by
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.mul_eq_inf_of_isCoprime (isCoprime_span_singleton hcop)])).trans
    (Ideal.quotientInfEquivQuotientProd _ _ (isCoprime_span_singleton hcop))

@[simp]
lemma crtRingEquiv_mkQ {f₁ f₂ : K[X]} (hcop : IsCoprime f₁ f₂) (p : K[X]) :
    crtRingEquiv hcop (mkQ (f₁ * f₂) p) = (mkQ f₁ p, mkQ f₂ p) := by
  unfold crtRingEquiv mkQ; rfl

/-- CRT unitary Cayley graph tensor product isomorphism: for coprime non-unit monic `f₁, f₂`,
`G_{f₁ f₂}({1}) ≃g G_{f₁}({1}) × G_{f₂}({1})`. -/
noncomputable def unitaryCayleyMulIso {f₁ f₂ : K[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hcop : IsCoprime f₁ f₂) (h1 : f₁ ≠ 1) (h2 : f₂ ≠ 1) :
    gcdGraph (f₁ * f₂) {1} ≃g (gcdGraph f₁ {1}).tensorProd (gcdGraph f₂ {1}) := by
  have hne1 : f₁ ≠ 0 := hf₁.ne_zero
  have hne2 : f₂ ≠ 0 := hf₂.ne_zero
  have hne12 : f₁ * f₂ ≠ 0 := mul_ne_zero hne1 hne2
  have hnt1 : Nontrivial (PolyQuot f₁) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    intro hdvd
    exact h1 (monic_eq_one_of_dvd_one hf₁ hdvd)
  have hnt2 : Nontrivial (PolyQuot f₂) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    intro hdvd
    exact h2 (monic_eq_one_of_dvd_one hf₂ hdvd)
  let e := crtRingEquiv hcop
  refine { toEquiv := e.toEquiv, map_rel_iff' := ?_ }
  intro u v
  change ((gcdGraph f₁ {1}).Adj (e u).1 (e v).1 ∧ (gcdGraph f₂ {1}).Adj (e u).2 (e v).2) ↔
    (gcdGraph (f₁ * f₂) {1}).Adj u v
  rw [gcdGraph_adj, gcdGraph_adj, gcdGraph_adj]
  simp only [Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hne1,
    polyGcdMod_eq_one_iff_isUnit hne2, polyGcdMod_eq_one_iff_isUnit hne12]
  have hunit : IsUnit (u - v) ↔ IsUnit ((e u).1 - (e v).1) ∧ IsUnit ((e u).2 - (e v).2) := by
    rw [← isUnit_map_iff e (u - v), map_sub, Prod.isUnit_iff]
    rfl
  constructor
  · rintro ⟨⟨_, hu1⟩, ⟨_, hu2⟩⟩
    refine ⟨?_, hunit.mpr ⟨hu1, hu2⟩⟩
    intro h
    subst h
    rw [sub_self] at hu1
    exact not_isUnit_zero hu1
  · rintro ⟨_, hu⟩
    rw [hunit] at hu
    refine ⟨⟨?_, hu.1⟩, ⟨?_, hu.2⟩⟩
    · intro h; rw [h, sub_self] at hu; exact not_isUnit_zero hu.1
    · intro h; rw [h, sub_self] at hu; exact not_isUnit_zero hu.2

end StructuralLemmas

end Papers.arxiv_2409_01929
