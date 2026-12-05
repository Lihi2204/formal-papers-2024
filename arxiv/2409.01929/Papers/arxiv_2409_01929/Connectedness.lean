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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_01929.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Connectedness of gcd-Graphs over Polynomial Rings

This module formalizes connectedness criteria for polynomial gcd-graphs `gcdGraph f D` over
`K[X] / (f)`: the necessary gcd condition, sufficiency when the unitary Cayley graph is connected,
classification of disconnected unitary Cayley graphs over finite fields, the projection morphism
repair and counterexample, the full connectedness criterion when `|K| = 2` and `X * (X + 1) ∣ f`,
the connected-component correspondence, and concrete examples over `ZMod 3` and `ZMod 2`.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section ConnectivityHelpers

variable {K : Type*} [Field K]

/-- Reachability in a symmetric circulant graph is membership of the difference in the
generated additive subgroup. -/
theorem circulantGraph_reachable_iff {G : Type*} [AddCommGroup G] {S : Set G}
    (hS : ∀ x ∈ S, -x ∈ S) {a b : G} :
    (SimpleGraph.circulantGraph S).Reachable a b ↔ b - a ∈ AddSubgroup.closure S := by
  constructor
  · rintro ⟨w⟩
    suffices ∀ {u v : G} (_ : (SimpleGraph.circulantGraph S).Walk u v),
        v - u ∈ AddSubgroup.closure S from this w
    intro u v w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have hyx : y - x ∈ AddSubgroup.closure S := by
        change x ≠ y ∧ (x - y ∈ S ∨ y - x ∈ S) at hxy
        rcases hxy.2 with h1 | h2
        · simpa using AddSubgroup.subset_closure (hS _ h1)
        · exact AddSubgroup.subset_closure h2
      have hzx : z - x = (z - y) + (y - x) := by abel
      rw [hzx]
      exact AddSubgroup.add_mem _ ih hyx
  · intro hmem
    suffices ∀ d ∈ AddSubgroup.closure S, ∀ u : G,
        (SimpleGraph.circulantGraph S).Reachable u (u + d) by
      simpa using this (b - a) hmem a
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem s hs =>
      intro u
      by_cases hs0 : s = 0
      · subst hs0; simp
      · refine SimpleGraph.Adj.reachable ?_
        change u ≠ u + s ∧ (u - (u + s) ∈ S ∨ (u + s) - u ∈ S)
        exact ⟨fun h => hs0 (by simpa using h.symm), Or.inr (by simpa using hs)⟩
    | zero => intro u; simp
    | add x y _ _ ihx ihy =>
      intro u; rw [← add_assoc]; exact (ihx u).trans (ihy (u + x))
    | neg x _ ihx =>
      intro u
      have h := ihx (u - x)
      rw [sub_add_cancel] at h
      simpa [sub_eq_add_neg] using h.symm

/-- `gcdGraph f D` is connected iff `gcdGenSet f D` generates `PolyQuot f` additively. -/
theorem gcdGraph_connected_iff (f : K[X]) (D : Set K[X]) :
    (gcdGraph f D).Connected ↔ AddSubgroup.closure (gcdGenSet f D) = ⊤ := by
  rw [gcdGraph_def]
  exact circulantGraph_connected_iff (fun _ => neg_mem_gcdGenSet_iff.mpr)

/-- Reachability in `gcdGraph f D` is membership of `b - a` in `AddSubgroup.closure`. -/
theorem gcdGraph_reachable_iff (f : K[X]) (D : Set K[X]) {a b : PolyQuot f} :
    (gcdGraph f D).Reachable a b ↔ b - a ∈ AddSubgroup.closure (gcdGenSet f D) := by
  rw [gcdGraph_def]
  exact circulantGraph_reachable_iff (fun _ => neg_mem_gcdGenSet_iff.mpr)

/-- A monic polynomial of positive degree defines a nontrivial quotient ring. -/
lemma polyQuot_nontrivial_of_natDegree_pos {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    Nontrivial (PolyQuot f) := by
  refine ⟨⟨mkQ f 0, mkQ f 1, ?_⟩⟩
  intro h
  rw [mkQ_eq_iff, zero_sub, dvd_neg] at h
  have hf1 : f = 1 := monic_eq_one_of_dvd_one hf h
  rw [hf1, Polynomial.natDegree_one] at hdeg
  exact lt_irrefl 0 hdeg

/-- If `gcdGraph f D` is connected for a monic polynomial of positive degree, then
`1 ∈ Ideal.span D`. -/
theorem one_mem_span_of_connected {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ monicDivisors f) (hconn : (gcdGraph f D).Connected) :
    (1 : K[X]) ∈ Ideal.span D := by
  have h1mem : (1 : PolyQuot f) ∈ AddSubgroup.closure (gcdGenSet f D) := by
    rw [(gcdGraph_connected_iff f D).mp hconn]; trivial
  have hsub : AddSubgroup.closure (gcdGenSet f D) ≤ (Ideal.span (mkQ f '' D)).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro u hu
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ] at hu
    obtain ⟨q, hq⟩ := polyGcd_dvd_left p f
    change mkQ f p ∈ Ideal.span (mkQ f '' D)
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨polyGcd p f, hu, rfl⟩)
  have h1span : (1 : PolyQuot f) ∈ Ideal.span (mkQ f '' D) := hsub h1mem
  have hne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1span
    let _ : Nontrivial (PolyQuot f) := polyQuot_nontrivial_of_natDegree_pos hf hdeg
    exact one_ne_zero h1span
  obtain ⟨d₀, hd₀⟩ := hne
  have hmap : Ideal.span (mkQ f '' D) = (Ideal.span D).map (mkQ f) := by rw [Ideal.map_span]
  rw [hmap, Ideal.mem_map_iff_of_surjective (mkQ f) (mkQ_surjective f)] at h1span
  obtain ⟨r, hr, hreq⟩ := h1span
  have hfdvd : f ∣ r - 1 := by rw [← mkQ_eq_iff, map_one]; exact hreq
  obtain ⟨q₁, hq₁⟩ := (mem_monicDivisors.mp (hD d₀ hd₀)).2
  have hfmem : f ∈ Ideal.span D := hq₁ ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span hd₀)
  obtain ⟨q₂, hq₂⟩ := hfdvd
  have hsubmem : r - 1 ∈ Ideal.span D := hq₂ ▸ Ideal.mul_mem_right _ _ hfmem
  have h1 : (1 : K[X]) = r - (r - 1) := by ring
  rw [h1]
  exact Ideal.sub_mem _ hr hsubmem

/-- If `gcdFinset D = 1`, then `1` lies in `Ideal.span (D : Set K[X])`. -/
lemma one_mem_span_of_gcdFinset_eq_one {D : Finset K[X]} (hgcd : gcdFinset D = 1) :
    (1 : K[X]) ∈ Ideal.span (D : Set K[X]) := by
  let I : Ideal K[X] := Ideal.span (D : Set K[X])
  have hprin : I = Ideal.span {Submodule.IsPrincipal.generator I} :=
    (Submodule.IsPrincipal.span_singleton_generator I).symm
  set g := Submodule.IsPrincipal.generator I
  have hgdvd : g ∣ gcdFinset D := by
    refine dvd_gcdFinset fun d hd => Ideal.mem_span_singleton.mp ?_
    rw [← hprin]; exact Ideal.subset_span hd
  rw [hgcd] at hgdvd
  have h1 : (1 : K[X]) ∈ Ideal.span {g} := Ideal.mem_span_singleton.mpr hgdvd
  rwa [← hprin] at h1

/-- Necessary condition for connectedness: if `G_f(D)` is connected then `gcd(D) = 1`. -/
theorem gcdFinset_eq_one_of_connected {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ monicDivisors f)
    (hconn : (gcdGraph f (D : Set K[X])).Connected) :
    gcdFinset D = 1 := by
  have h1 : (1 : K[X]) ∈ Ideal.span (D : Set K[X]) :=
    one_mem_span_of_connected hf hdeg hD hconn
  have hle : Ideal.span (D : Set K[X]) ≤ Ideal.span {gcdFinset D} := by
    rw [Ideal.span_le]; intro d hd; exact Ideal.mem_span_singleton.mpr (gcdFinset_dvd hd)
  have hdvd1 : gcdFinset D ∣ 1 := Ideal.mem_span_singleton.mp (hle h1)
  have hne0 : gcdFinset D ≠ 0 := fun h => by
    rw [h, zero_dvd_iff] at hdvd1; exact one_ne_zero hdvd1
  have hmon : (gcdFinset D).Monic := by
    classical
    rw [gcdFinset_def, ← Finset.normalize_gcd]
    exact Polynomial.monic_normalize (by rwa [← gcdFinset_def])
  exact monic_eq_one_of_dvd_one hmon hdvd1

/-- Sufficient condition for connectedness when the unitary Cayley graph is connected. -/
theorem connected_of_gcdFinset_eq_one_of_unitary_connected {f : K[X]} (hf : f.Monic)
    {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ monicDivisors f)
    (hgcd : gcdFinset D = 1) (hunit : (gcdGraph f {1}).Connected) :
    (gcdGraph f (D : Set K[X])).Connected := by
  rw [gcdGraph_connected_iff, eq_top_iff]
  have h1 : (1 : K[X]) ∈ Ideal.span (D : Set K[X]) := one_mem_span_of_gcdFinset_eq_one hgcd
  rw [Ideal.span, Submodule.mem_span_finset] at h1
  obtain ⟨c, _, hc⟩ := h1
  have hgen1 : AddSubgroup.closure (gcdGenSet f {1}) = ⊤ :=
    (gcdGraph_connected_iff f {1}).mp hunit
  have hmul_mem : ∀ (d : K[X]), d ∈ D → ∀ (x : PolyQuot f),
      x ∈ AddSubgroup.closure (gcdGenSet f {1}) →
      x * mkQ f d ∈ AddSubgroup.closure (gcdGenSet f (D : Set K[X])) := by
    intro d hd x hx
    have hdm := mem_monicDivisors.mp (hD d hd)
    induction hx using AddSubgroup.closure_induction with
    | mem u hu =>
      rw [mem_gcdGenSet, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf.ne_zero] at hu
      obtain ⟨v, rfl⟩ := hu
      refine AddSubgroup.subset_closure ?_
      rw [mem_gcdGenSet, polyGcdMod_mul_unit, polyGcdMod_mkQ,
        polyGcd_eq_self_of_dvd hdm.1 hdm.2]
      exact hd
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul]; exact AddSubgroup.add_mem _ ihx ihy
    | neg x _ ihx =>
      have hneg : (-x) * mkQ f d = -(x * mkQ f d) := neg_mul x (mkQ f d)
      rw [hneg]; exact AddSubgroup.neg_mem _ ihx
  intro a _
  have ha : a = ∑ d ∈ D, (a * mkQ f (c d)) * mkQ f d := by
    calc
      a = a * mkQ f 1 := by simp
      _ = a * mkQ f (∑ d ∈ D, c d • d) := by rw [hc]
      _ = a * ∑ d ∈ D, mkQ f (c d) * mkQ f d := by simp [map_sum, smul_eq_mul, map_mul]
      _ = ∑ d ∈ D, (a * mkQ f (c d)) * mkQ f d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [ha]
  refine AddSubgroup.sum_mem _ fun d hd => hmul_mem d hd (a * mkQ f (c d)) ?_
  rw [hgen1]; trivial

end ConnectivityHelpers

section CardTwoAndRadical

variable {K : Type*} [Field K]

private lemma monic_X_add_one : ((X : K[X]) + 1).Monic := by
  rw [← map_one C]; exact Polynomial.monic_X_add_C 1

private lemma natDegree_X_add_one : ((X : K[X]) + 1).natDegree = 1 := by
  rw [← map_one C]; exact Polynomial.natDegree_X_add_C 1

/-- `X + 1` is irreducible in `K[X]`. -/
lemma irreducible_X_add_one : Irreducible ((X : K[X]) + 1) := by
  have heq : (X : K[X]) + 1 = X - C (-1) := by simp [sub_neg_eq_add]
  rw [heq]; exact Polynomial.irreducible_X_sub_C (-1)

/-- `X` divides `p` iff `p.eval 0 = 0`. -/
lemma dvd_X_iff_eval_zero {p : K[X]} : (X : K[X]) ∣ p ↔ p.eval 0 = 0 := by
  have hX : (X : K[X]) = X - C 0 := by simp
  conv_lhs => rw [hX]
  exact Polynomial.dvd_iff_isRoot

/-- `X + 1` divides `p` iff `p.eval (-1) = 0`. -/
lemma dvd_X_add_one_iff_eval_neg_one {p : K[X]} : (X : K[X]) + 1 ∣ p ↔ p.eval (-1) = 0 := by
  have hX1 : (X : K[X]) + 1 = X - C (-1) := by simp [sub_neg_eq_add]
  conv_lhs => rw [hX1]
  exact Polynomial.dvd_iff_isRoot

/-- In a field of cardinality `2`, every element is `0` or `1`. -/
lemma eq_zero_or_one_of_card_two [Fintype K] (hcard : Fintype.card K = 2) (a : K) :
    a = 0 ∨ a = 1 := by
  classical
  have hsub : ({0, 1} : Finset K) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair zero_ne_one, hcard]
  have hmem : a ∈ ({0, 1} : Finset K) := hsub.symm ▸ Finset.mem_univ a
  simpa using hmem

/-- In a field of cardinality `2`, `1 + 1 = 0`. -/
lemma one_add_one_eq_zero_of_card_two [Fintype K] (hcard : Fintype.card K = 2) :
    (1 : K) + 1 = 0 := by
  rcases eq_zero_or_one_of_card_two hcard (1 + 1) with h | h
  · exact h
  · exfalso
    have h10 : (1 : K) = 0 := by
      have := congrArg (fun x => x - 1) h
      simp at this
    exact one_ne_zero h10

/-- In a field of cardinality `2`, `-1 = 1`. -/
lemma neg_one_eq_one_of_card_two [Fintype K] (hcard : Fintype.card K = 2) : (-1 : K) = 1 :=
  (eq_neg_iff_add_eq_zero.mpr (one_add_one_eq_zero_of_card_two hcard)).symm

private lemma dvd_X_add_one_iff_eval_one [Fintype K] (hcard : Fintype.card K = 2) {p : K[X]} :
    (X : K[X]) + 1 ∣ p ↔ p.eval 1 = 0 := by
  rw [dvd_X_add_one_iff_eval_neg_one, neg_one_eq_one_of_card_two hcard]

/-- Over a field of cardinality `2`, every monic polynomial of degree `1` is `X` or `X + 1`. -/
lemma eq_X_or_X_add_one_of_monic_natDegree_one [Fintype K] (hcard : Fintype.card K = 2)
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = 1) :
    q = X ∨ q = X + 1 := by
  have hle : q.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hq.ne_zero, hdeg]; exact le_rfl
  have hform : q = C (q.coeff 1) * X + C (q.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hle
  have hlc : q.coeff 1 = 1 := by rw [← hdeg]; exact hq.leadingCoeff
  rw [hlc, map_one, one_mul] at hform
  rcases eq_zero_or_one_of_card_two hcard (q.coeff 0) with h0 | h1
  · left; simpa [h0] using hform
  · right; simpa [h1] using hform

/-- `X` and `X + 1` are coprime in `K[X]`. -/
lemma isCoprime_X_X_add_one : IsCoprime (X : K[X]) (X + 1) :=
  ⟨-1, 1, by ring⟩

private lemma monic_X_mul_X_add_one : ((X : K[X]) * (X + 1)).Monic :=
  Polynomial.monic_X.mul monic_X_add_one

lemma natDegree_X_mul_X_add_one : ((X : K[X]) * (X + 1)).natDegree = 2 := by
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero monic_X_add_one.ne_zero,
    Polynomial.natDegree_X, natDegree_X_add_one]

/-- The radical `polyRad f` divides `f` for every nonzero polynomial `f`. -/
lemma polyRad_dvd {f : K[X]} (hf : f ≠ 0) : polyRad f ∣ f := by
  classical
  rw [polyRad_def]
  have hdvd : (UniqueFactorizationMonoid.normalizedFactors f).dedup.prod ∣
      (UniqueFactorizationMonoid.normalizedFactors f).prod :=
    Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).toFinset.prod id =
      (UniqueFactorizationMonoid.normalizedFactors f).dedup.prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id, Multiset.toFinset_val]
  rw [hprod]
  exact dvd_trans hdvd (UniqueFactorizationMonoid.prod_normalizedFactors hf).dvd

/-- Semisimplification preserves units: `u` is a unit in `PolyQuot f` iff its projection to
`PolyQuot (polyRad f)` is a unit. -/
lemma isUnit_iff_projMap_polyRad_isUnit {f : K[X]} (hf : f ≠ 0) (u : PolyQuot f) :
    IsUnit u ↔ IsUnit (projMap (polyRad_dvd hf) u) := by
  constructor
  · exact RingHom.isUnit_map (projMap (polyRad_dvd hf))
  · intro hu
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [projMap_mkQ, ← polyGcdMod_eq_one_iff_isUnit (polyRad_monic f).ne_zero,
      polyGcdMod_mkQ] at hu
    rw [← polyGcdMod_eq_one_iff_isUnit hf, polyGcdMod_mkQ]
    by_contra hne1
    have hmon : (polyGcd p f).Monic := polyGcd_monic_of_ne_zero hf
    have hnotu : ¬ IsUnit (polyGcd p f) := fun hunit =>
      hne1 (monic_eq_one_of_dvd_one hmon (isUnit_iff_dvd_one.mp hunit))
    obtain ⟨q, hqirr, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hmon.ne_zero
    have hqr : q ∣ polyRad f :=
      (irreducible_dvd_polyRad_iff hf hqirr).mpr (dvd_trans hqdvd (polyGcd_dvd_right p f))
    have hq1 : q ∣ 1 := hu ▸ dvd_polyGcd (dvd_trans hqdvd (polyGcd_dvd_left p f)) hqr
    exact hqirr.not_isUnit (isUnit_of_dvd_one hq1)

private lemma natDegree_pos_of_monic_irreducible {q : K[X]} (hqm : q.Monic)
    (hqi : Irreducible q) : 1 ≤ q.natDegree := by
  by_contra h0
  push Not at h0
  have hd0 : q.natDegree = 0 := Nat.lt_one_iff.mp h0
  have hqC := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hlc : q.coeff 0 = 1 := by rw [← hd0]; exact hqm.leadingCoeff
  rw [hlc, map_one] at hqC
  exact hqi.not_isUnit (hqC ▸ isUnit_one)

private lemma coprime_prod_of_notMem_monic_irreducibles {q : K[X]} (hqm : q.Monic)
    (hqi : Irreducible q) {S : Finset K[X]} (hS : ∀ r ∈ S, r.Monic ∧ Irreducible r)
    (hqnot : q ∉ S) : IsCoprime q (S.prod id) := by
  classical
  refine hqi.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hex : ∃ r ∈ S, q ∣ r := by
    induction S using Finset.induction_on with
    | empty => exact absurd (by simpa using hdvd) hqi.prime.not_dvd_one
    | @insert a t hat iht =>
      rw [Finset.prod_insert hat, id_eq] at hdvd
      rcases hqi.prime.dvd_or_dvd hdvd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨r, hr, hqr⟩ :=
          iht (fun r hr => hS r (Finset.mem_insert_of_mem hr))
            (fun h => hqnot (Finset.mem_insert_of_mem h)) h2
        exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩
  obtain ⟨r, hr, hqr⟩ := hex
  have hrp := hS r hr
  exact hqnot (monic_eq_of_associated hqm hrp.1 (hqi.associated_of_dvd hrp.2 hqr) ▸ hr)

private lemma exists_add_units_of_field_card_ge_three {L : Type*} [Field L] [Finite L]
    (hcard : 3 ≤ Nat.card L) (x : L) :
    ∃ u₁ u₂ : L, IsUnit u₁ ∧ IsUnit u₂ ∧ x = u₁ + u₂ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hx : x = 0
  · subst hx; exact ⟨1, -1, isUnit_one, isUnit_one.neg, by ring⟩
  · have hlt : ({0, x} : Finset L).card < (Finset.univ : Finset L).card := by
      have hle : ({0, x} : Finset L).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨u₁, _, hu₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₁
    exact ⟨u₁, x - u₁, isUnit_iff_ne_zero.mpr hu₁.1,
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hu₁.2)), by ring⟩

private lemma exists_add_units_polyQuot_irreducible [Fintype K] {q : K[X]} (hq : Irreducible q)
    (hcard : 3 ≤ (Fintype.card K) ^ q.natDegree) (x : PolyQuot q) :
    ∃ u₁ u₂ : PolyQuot q, IsUnit u₁ ∧ IsUnit u₂ ∧ x = u₁ + u₂ := by
  have _ : (Ideal.span ({q} : Set K[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hq
  let _ : Field (PolyQuot q) := Ideal.Quotient.field (Ideal.span ({q} : Set K[X]))
  let _ : Finite (PolyQuot q) := polyQuot_finite hq.ne_zero
  exact exists_add_units_of_field_card_ge_three (by rw [natCard_polyQuot hq.ne_zero]; exact hcard) x

private lemma exists_add_units_prod_irreducibles [Fintype K] (S : Finset K[X])
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q ∧ 3 ≤ (Fintype.card K) ^ q.natDegree) :
    ∀ x : PolyQuot (S.prod id), ∃ u₁ u₂ : PolyQuot (S.prod id),
      IsUnit u₁ ∧ IsUnit u₂ ∧ x = u₁ + u₂ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have hprod : (∅ : Finset K[X]).prod id = 1 := Finset.prod_empty
    have hsub : Subsingleton (PolyQuot ((∅ : Finset K[X]).prod id)) := ⟨fun a b => by
      obtain ⟨p, rfl⟩ := mkQ_surjective _ a
      obtain ⟨q, rfl⟩ := mkQ_surjective _ b
      rw [mkQ_eq_iff, hprod]; exact one_dvd _⟩
    exact ⟨1, 1, isUnit_one, isUnit_one, Subsingleton.elim _ _⟩
  | @insert q S hqnot ih =>
    intro x
    have hqprop := hS q (Finset.mem_insert_self q S)
    have hSprop : ∀ r ∈ S, r.Monic ∧ Irreducible r ∧ 3 ≤ (Fintype.card K) ^ r.natDegree :=
      fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : IsCoprime q (S.prod id) :=
      coprime_prod_of_notMem_monic_irreducibles hqprop.1 hqprop.2.1
        (fun r hr => ⟨(hSprop r hr).1, (hSprop r hr).2.1⟩) hqnot
    let e : PolyQuot ((insert q S).prod id) ≃+* PolyQuot q × PolyQuot (S.prod id) :=
      (Ideal.quotEquivOfEq (by rw [Finset.prod_insert hqnot, id_eq])).trans (crtRingEquiv hcop)
    obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ :=
      exists_add_units_polyQuot_irreducible hqprop.2.1 hqprop.2.2 (e x).1
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := ih hSprop (e x).2
    refine ⟨e.symm (a₁, b₁), e.symm (a₂, b₂),
      (isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨ha₁, hb₁⟩),
      (isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨ha₂, hb₂⟩), ?_⟩
    apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext ha hb

private lemma lift_two_units_from_polyRad {f : K[X]} (hf : f ≠ 0) {a : PolyQuot f}
    {v₁ v₂ : PolyQuot (polyRad f)} (hv₁ : IsUnit v₁) (hv₂ : IsUnit v₂)
    (hsum : projMap (polyRad_dvd hf) a = v₁ + v₂) :
    ∃ u₁ u₂ : PolyQuot f, IsUnit u₁ ∧ IsUnit u₂ ∧ a = u₁ + u₂ := by
  obtain ⟨u₁, hu₁⟩ := projMap_surjective (polyRad_dvd hf) v₁
  refine ⟨u₁, a - u₁, (isUnit_iff_projMap_polyRad_isUnit hf u₁).mpr (hu₁ ▸ hv₁), ?_, by abel⟩
  refine (isUnit_iff_projMap_polyRad_isUnit hf (a - u₁)).mpr ?_
  rw [map_sub, hsum, hu₁, add_sub_cancel_left]; exact hv₂

private lemma unit_mem_closure_unitary {f : K[X]} (hf : f ≠ 0) {u : PolyQuot f} (hu : IsUnit u) :
    u ∈ AddSubgroup.closure (gcdGenSet f {1}) := by
  refine AddSubgroup.subset_closure ?_
  rw [mem_gcdGenSet, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf]
  exact hu

/-- Over a field of cardinality `2`, every unit of `PolyQuot (X * (X + 1))` equals `1`. -/
lemma eq_one_of_isUnit_polyQuot_X_mul_X_add_one [Fintype K] (hcard : Fintype.card K = 2)
    {u : PolyQuot ((X : K[X]) * (X + 1))} (hu : IsUnit u) :
    u = 1 := by
  obtain ⟨p, rfl⟩ := mkQ_surjective _ u
  have hcop : IsCoprime p (X * (X + 1)) := by
    have h1 := (polyGcdMod_eq_one_iff_isUnit monic_X_mul_X_add_one.ne_zero _).mpr hu
    rw [polyGcdMod_mkQ] at h1
    exact (polyGcd_eq_one_iff_isCoprime monic_X_mul_X_add_one.ne_zero).mp h1
  have h1 : p.eval 0 = 1 := by
    rcases eq_zero_or_one_of_card_two hcard (p.eval 0) with h0 | h1
    · exfalso
      obtain ⟨a, b, hab⟩ := hcop
      have hX1 : (X : K[X]) ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_X_iff_eval_zero.mpr h0) a)
          (dvd_mul_of_dvd_right (dvd_mul_right X _) b)
      exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one hX1)
    · exact h1
  have h2 : p.eval 1 = 1 := by
    rcases eq_zero_or_one_of_card_two hcard (p.eval 1) with h0 | h1
    · exfalso
      obtain ⟨a, b, hab⟩ := hcop
      have hX1 : (X : K[X]) + 1 ∣ a * p + b * (X * (X + 1)) :=
        dvd_add (dvd_mul_of_dvd_right ((dvd_X_add_one_iff_eval_one hcard).mpr h0) a)
          (dvd_mul_of_dvd_right (dvd_mul_left _ X) b)
      rw [hab] at hX1
      exact irreducible_X_add_one.not_isUnit (isUnit_of_dvd_one hX1)
    · exact h1
  rw [← map_one (mkQ _), mkQ_eq_iff]
  exact isCoprime_X_X_add_one.mul_dvd
    (dvd_X_iff_eval_zero.mpr (by simp [h1]))
    ((dvd_X_add_one_iff_eval_one hcard).mpr (by simp [h2]))

/-- Over a field of cardinality `2`, `x + x = 0` in `PolyQuot f`. -/
lemma polyQuot_add_self_eq_zero_of_card_two [Fintype K] (hcard : Fintype.card K = 2)
    (f : K[X]) (x : PolyQuot f) : x + x = 0 := by
  have h2 : (1 : PolyQuot f) + 1 = 0 := by
    rw [← map_one (mkQ f), ← map_add, ← map_one C, ← map_add,
      one_add_one_eq_zero_of_card_two hcard, map_zero, map_zero]
  calc x + x = x * (1 + 1) := by ring
    _ = 0 := by rw [h2, mul_zero]

private noncomputable def twoElemAddSubgroup [Fintype K] (hcard : Fintype.card K = 2) (g : K[X])
    (a : PolyQuot g) : AddSubgroup (PolyQuot g) where
  carrier := {0, a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (by rw [hx, hy, add_zero])
    · exact Or.inr (by rw [hx, Set.mem_singleton_iff.mp hy, zero_add]; rfl)
    · exact Or.inr (by rw [Set.mem_singleton_iff.mp hx, hy, add_zero]; rfl)
    · exact Or.inl (by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
        exact polyQuot_add_self_eq_zero_of_card_two hcard g a)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by rw [hx, neg_zero])
    · exact Or.inr (by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff]
        exact (eq_neg_iff_add_eq_zero.mpr
          (polyQuot_add_self_eq_zero_of_card_two hcard g a)).symm)

private lemma mem_closure_unitary_of_all_card_ge_three [Fintype K] [DecidableEq K] {f : K[X]}
    (hf : f.Monic) (hall : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      3 ≤ (Fintype.card K) ^ q.natDegree) :
    (gcdGraph f {1}).Connected := by
  rw [gcdGraph_connected_iff, eq_top_iff]
  let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hrad : polyRad f = S.prod id := polyRad_def f
  have hSprop : ∀ q ∈ S, q.Monic ∧ Irreducible q ∧ 3 ≤ (Fintype.card K) ^ q.natDegree := by
    intro q hq
    have hmem := Multiset.mem_toFinset.mp hq
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hmem
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hmem
    exact ⟨hnorm ▸ Polynomial.monic_normalize hirr.ne_zero, hirr, hall q hq⟩
  let e : PolyQuot (polyRad f) ≃+* PolyQuot (S.prod id) := Ideal.quotEquivOfEq (by rw [hrad])
  intro a _
  let φ := projMap (polyRad_dvd hf.ne_zero)
  obtain ⟨w₁, w₂, hw₁, hw₂, hsumw⟩ := exists_add_units_prod_irreducibles S hSprop (e (φ a))
  have hsum : φ a = e.symm w₁ + e.symm w₂ := by
    apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; exact hsumw
  obtain ⟨u₁, u₂, hu₁, hu₂, ha⟩ := lift_two_units_from_polyRad hf.ne_zero
    ((isUnit_map_iff e.symm _).mpr hw₁) ((isUnit_map_iff e.symm _).mpr hw₂) hsum
  rw [ha]
  exact AddSubgroup.add_mem _ (unit_mem_closure_unitary hf.ne_zero hu₁)
    (unit_mem_closure_unitary hf.ne_zero hu₂)

/-- Classification of disconnected unitary Cayley graphs over finite fields:
`G_f({1})` is not connected iff `|K| = 2` and `X * (X + 1) ∣ f`. -/
theorem not_connected_unitary_iff [Fintype K] {f : K[X]} (hf : f.Monic) :
    ¬ (gcdGraph f {1}).Connected ↔ Fintype.card K = 2 ∧ X * (X + 1) ∣ f := by
  classical
  constructor
  · intro hnot
    by_contra hcond
    apply hnot
    let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    have hrad : polyRad f = S.prod id := polyRad_def f
    have hSbasic : ∀ q ∈ S, q.Monic ∧ Irreducible q := by
      intro q hq
      have hmem := Multiset.mem_toFinset.mp hq
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hmem
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hmem
      exact ⟨hnorm ▸ Polynomial.monic_normalize hirr.ne_zero, hirr⟩
    by_cases hcard : Fintype.card K = 2
    · have hnotdvd : ¬ X * (X + 1) ∣ f := fun hd => hcond ⟨hcard, hd⟩
      have hbad : ∀ q ∈ S, ¬ (3 ≤ (Fintype.card K) ^ q.natDegree) → q = X ∨ q = X + 1 := by
        intro q hq hlt
        rw [hcard] at hlt
        have hd1 : q.natDegree = 1 := by
          have hge1 := natDegree_pos_of_monic_irreducible (hSbasic q hq).1 (hSbasic q hq).2
          by_contra hne1
          have hge2 : 2 ≤ q.natDegree := by omega
          have hpow : 4 ≤ 2 ^ q.natDegree :=
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ q.natDegree := Nat.pow_le_pow_right (by norm_num) hge2
          omega
        exact eq_X_or_X_add_one_of_monic_natDegree_one hcard (hSbasic q hq).1 hd1
      by_cases hall : ∀ q ∈ S, 3 ≤ (Fintype.card K) ^ q.natDegree
      · exact mem_closure_unitary_of_all_card_ge_three hf hall
      · push Not at hall
        obtain ⟨q₀, hq₀S, hq₀lt⟩ := hall
        have hq₀eq : q₀ = X ∨ q₀ = X + 1 := hbad q₀ hq₀S (not_le.mpr hq₀lt)
        have hq₀dvd : q₀ ∣ f :=
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq₀S)
        let S' := S.erase q₀
        have hS'prop : ∀ q ∈ S', q.Monic ∧ Irreducible q ∧ 3 ≤ (Fintype.card K) ^ q.natDegree := by
          intro q hq
          have hqS := Finset.mem_of_mem_erase hq
          have hqne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
          refine ⟨(hSbasic q hqS).1, (hSbasic q hqS).2, ?_⟩
          by_contra hlt
          have hqeq := hbad q hqS hlt
          have hqdvd : q ∣ f :=
            UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hqS)
          rcases hq₀eq with rfl | rfl <;> rcases hqeq with rfl | rfl
          · exact hqne rfl
          · exact hnotdvd (isCoprime_X_X_add_one.mul_dvd hq₀dvd hqdvd)
          · exact hnotdvd (isCoprime_X_X_add_one.mul_dvd hqdvd hq₀dvd)
          · exact hqne rfl
        have hcop : IsCoprime q₀ (S'.prod id) :=
          coprime_prod_of_notMem_monic_irreducibles (hSbasic q₀ hq₀S).1 (hSbasic q₀ hq₀S).2
            (fun r hr => ⟨(hS'prop r hr).1, (hS'prop r hr).2.1⟩) (Finset.notMem_erase q₀ S)
        have hrad' : polyRad f = q₀ * S'.prod id := by
          rw [hrad, ← Finset.mul_prod_erase S id hq₀S, id_eq]
        have hdegq₀ : q₀.natDegree = 1 := by
          rcases hq₀eq with rfl | rfl
          · exact Polynomial.natDegree_X
          · exact natDegree_X_add_one
        have hq₀elem : ∀ y : PolyQuot q₀, y = 0 ∨ y = 1 := by
          intro y
          have _ : (Ideal.span ({q₀} : Set K[X])).IsMaximal :=
            PrincipalIdealRing.isMaximal_of_irreducible (hSbasic q₀ hq₀S).2
          let _ : Field (PolyQuot q₀) := Ideal.Quotient.field _
          have _ : Finite (PolyQuot q₀) := polyQuot_finite (hSbasic q₀ hq₀S).1.ne_zero
          let _ : Fintype (PolyQuot q₀) := Fintype.ofFinite (PolyQuot q₀)
          have hc2 : Fintype.card (PolyQuot q₀) = 2 := by
            rw [← Nat.card_eq_fintype_card, natCard_polyQuot (hSbasic q₀ hq₀S).1.ne_zero,
              hcard, hdegq₀, pow_one]
          exact eq_zero_or_one_of_card_two hc2 y
        rw [gcdGraph_connected_iff, eq_top_iff]
        intro a _
        let φ := projMap (polyRad_dvd hf.ne_zero)
        let e : PolyQuot (polyRad f) ≃+* PolyQuot q₀ × PolyQuot (S'.prod id) :=
          (Ideal.quotEquivOfEq (by rw [hrad'])).trans (crtRingEquiv hcop)
        have hliftsum : ∀ z : PolyQuot f, (e (φ z)).1 = 0 →
            z ∈ AddSubgroup.closure (gcdGenSet f {1}) := by
          intro z hz0
          obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ :=
            exists_add_units_prod_irreducibles S' hS'prop (e (φ z)).2
          have hsum : φ z = e.symm (1, b₁) + e.symm (1, b₂) := by
            apply e.injective
            rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
            exact Prod.ext (by simp [hz0, polyQuot_add_self_eq_zero_of_card_two hcard q₀ 1]) hb
          obtain ⟨u₁, u₂, hu₁, hu₂, hz⟩ := lift_two_units_from_polyRad hf.ne_zero
            ((isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨isUnit_one, hb₁⟩))
            ((isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨isUnit_one, hb₂⟩)) hsum
          rw [hz]
          exact AddSubgroup.add_mem _ (unit_mem_closure_unitary hf.ne_zero hu₁)
            (unit_mem_closure_unitary hf.ne_zero hu₂)
        rcases hq₀elem (e (φ a)).1 with h0 | h1
        · exact hliftsum a h0
        · have hsub0 : (e (φ (a - 1))).1 = 0 := by
            rw [map_sub, map_one, map_sub, map_one]; simp [h1]
          have ha' : a = 1 + (a - 1) := by abel
          rw [ha']
          exact AddSubgroup.add_mem _ (unit_mem_closure_unitary hf.ne_zero isUnit_one)
            (hliftsum (a - 1) hsub0)
    · have hge3 : 3 ≤ Fintype.card K := by
        have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        omega
      refine mem_closure_unitary_of_all_card_ge_three hf fun q hq => ?_
      calc 3 ≤ Fintype.card K := hge3
        _ = (Fintype.card K) ^ 1 := (pow_one _).symm
        _ ≤ (Fintype.card K) ^ q.natDegree :=
          Nat.pow_le_pow_right (by omega)
            (natDegree_pos_of_monic_irreducible (hSbasic q hq).1 (hSbasic q hq).2)
  · rintro ⟨hcard, hdvd⟩ hconn
    rw [gcdGraph_connected_iff] at hconn
    let g := (X : K[X]) * (X + 1)
    let φ := projMap hdvd
    let H := twoElemAddSubgroup hcard g 1
    have hsub : AddSubgroup.closure (gcdGenSet f {1}) ≤ H.comap φ.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      intro u hu
      rw [mem_gcdGenSet, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hf.ne_zero] at hu
      exact Or.inr (eq_one_of_isUnit_polyQuot_X_mul_X_add_one hcard (RingHom.isUnit_map φ hu))
    have hX : mkQ g X ∈ H := by
      have hXmem : mkQ f X ∈ AddSubgroup.closure (gcdGenSet f {1}) := by rw [hconn]; trivial
      simpa [φ, projMap_mkQ] using hsub hXmem
    rcases hX with h0 | h1
    · rw [mkQ_eq_zero_iff] at h0
      have hle := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
      rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
    · have h1' : mkQ g X = mkQ g 1 := by simpa [map_one] using h1
      rw [mkQ_eq_iff] at h1'
      have hne : (X : K[X]) - 1 ≠ 0 := by
        rw [← map_one C]; exact (Polynomial.monic_X_sub_C 1).ne_zero
      have hle := Polynomial.natDegree_le_of_dvd h1' hne
      rw [natDegree_X_mul_X_add_one, ← map_one C, Polynomial.natDegree_X_sub_C] at hle; omega

/-- Equivalence of connectedness and `gcd(D) = 1` when `|K| ≠ 2` or `X * (X + 1) ∤ f`. -/
theorem connected_iff_gcdFinset_eq_one_of_ne_two_or_not_dvd [Fintype K] {f : K[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ monicDivisors f)
    (hcond : Fintype.card K ≠ 2 ∨ ¬ X * (X + 1) ∣ f) :
    (gcdGraph f (D : Set K[X])).Connected ↔ gcdFinset D = 1 := by
  constructor
  · exact gcdFinset_eq_one_of_connected hf hdeg hD
  · intro hgcd
    have hunit : (gcdGraph f {1}).Connected := by
      by_contra hnot
      have ⟨h2, hd⟩ := (not_connected_unitary_iff hf).mp hnot
      rcases hcond with hne | hnd
      · exact hne h2
      · exact hnd hd
    exact connected_of_gcdFinset_eq_one_of_unitary_connected hf hD hgcd hunit

end CardTwoAndRadical

section ProjectionMorphism

variable {K : Type*} [Field K]

/-- Unconditional image inclusion for the canonical projection map on generating sets. -/
theorem projMap_image_gcdGenSet_subset {f g : K[X]} (hgf : g ∣ f) (D : Set K[X]) :
    projMap hgf '' gcdGenSet f D ⊆ gcdGenSet g (projDivisors g D) := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  rw [mem_gcdGenSet, polyGcdMod_mkQ] at hu
  rw [projMap_mkQ, mem_gcdGenSet, polyGcdMod_mkQ, mem_projDivisors]
  exact ⟨polyGcd p f, hu, polyGcd_polyGcd_of_dvd hgf p⟩

/-- Unconditional adjacency preservation up to collapsing edges into vertices. -/
theorem projMap_adj_or_eq {f g : K[X]} (hgf : g ∣ f) {D : Set K[X]} {u v : PolyQuot f}
    (hadj : (gcdGraph f D).Adj u v) :
    projMap hgf u = projMap hgf v ∨
      (gcdGraph g (projDivisors g D)).Adj (projMap hgf u) (projMap hgf v) := by
  by_cases heq : projMap hgf u = projMap hgf v
  · exact Or.inl heq
  · right
    rw [gcdGraph_adj] at hadj ⊢
    refine ⟨heq, ?_⟩
    rw [← map_sub]
    exact mem_gcdGenSet.mp
      (projMap_image_gcdGenSet_subset hgf D ⟨u - v, mem_gcdGenSet.mpr hadj.2, rfl⟩)

/-- The projection map `projMap hgf` is a graph homomorphism iff no `d ∈ D` is divisible by `g`. -/
theorem projMap_hom_iff {f g : K[X]} (hf : f.Monic) (hgf : g ∣ f) {D : Set K[X]}
    (hD : ∀ d ∈ D, d ∈ properMonicDivisors f) :
    (∀ u v, (gcdGraph f D).Adj u v →
      (gcdGraph g (projDivisors g D)).Adj (projMap hgf u) (projMap hgf v)) ↔
      ∀ d ∈ D, ¬ g ∣ d := by
  constructor
  · intro hhom d hd hgd
    have hdprop := mem_properMonicDivisors.mp (hD d hd)
    have hne : (0 : PolyQuot f) ≠ mkQ f d := by
      intro h0
      have hfd : f ∣ d := by rw [← mkQ_eq_zero_iff]; exact h0.symm
      exact hdprop.2.2 (monic_eq_of_associated hdprop.1 hf (associated_of_dvd_dvd hdprop.2.1 hfd))
    have hadj : (gcdGraph f D).Adj 0 (mkQ f d) := by
      rw [gcdGraph_adj]
      refine ⟨hne, ?_⟩
      rw [zero_sub, polyGcdMod_neg, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdprop.1 hdprop.2.1]
      exact hd
    have hadj' := hhom 0 (mkQ f d) hadj
    rw [map_zero, projMap_mkQ, mkQ_eq_zero_iff.mpr hgd] at hadj'
    exact (gcdGraph g (projDivisors g D)).loopless.irrefl 0 hadj'
  · intro hndvd u v hadj
    rcases projMap_adj_or_eq hgf hadj with heq | hadj'
    · exfalso
      rw [gcdGraph_adj] at hadj
      obtain ⟨p, hp⟩ := mkQ_surjective f (u - v)
      have hd : polyGcd p f ∈ D := by rw [← hp, polyGcdMod_mkQ] at hadj; exact hadj.2
      have hgp : g ∣ p := by
        rw [← mkQ_eq_zero_iff, ← projMap_mkQ hgf, hp, map_sub, sub_eq_zero]; exact heq
      exact hndvd _ hd (dvd_polyGcd hgp hgf)
    · exact hadj'

/-- Explicit graph homomorphism induced by `projMap hgf` when `g` divides no element of `D`. -/
noncomputable def projMapHom {f g : K[X]} (hgf : g ∣ f) {D : Set K[X]}
    (hndvd : ∀ d ∈ D, ¬ g ∣ d) :
    gcdGraph f D →g gcdGraph g (projDivisors g D) where
  toFun := projMap hgf
  map_rel' := by
    intro u v hadj
    rcases projMap_adj_or_eq hgf hadj with heq | hadj'
    · exfalso
      rw [gcdGraph_adj] at hadj
      obtain ⟨p, hp⟩ := mkQ_surjective f (u - v)
      have hd : polyGcd p f ∈ D := by rw [← hp, polyGcdMod_mkQ] at hadj; exact hadj.2
      have hgp : g ∣ p := by
        rw [← mkQ_eq_zero_iff, ← projMap_mkQ hgf, hp, map_sub, sub_eq_zero]; exact heq
      exact hndvd _ hd (dvd_polyGcd hgp hgf)
    · exact hadj'

@[simp]
lemma projMapHom_apply {f g : K[X]} (hgf : g ∣ f) {D : Set K[X]}
    (hndvd : ∀ d ∈ D, ¬ g ∣ d) (u : PolyQuot f) :
    projMapHom hgf hndvd u = projMap hgf u := by
  unfold projMapHom; rfl

/-- Counterexample showing `projMap hgf` need not preserve edges when `g ∣ d` for some `d ∈ D`:
over `ZMod 2`, `f = X ^ 2`, `g = X`, `D = {X}`. -/
theorem prop_projection_morphism_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := X ^ 2
    let g : (ZMod 2)[X] := X
    let D : Set (ZMod 2)[X] := {X}
    let hgf : g ∣ f := ⟨X, by ring⟩
    (∀ d ∈ D, d ∈ properMonicDivisors f) ∧
      (gcdGraph f D).Adj (mkQ f 0) (mkQ f X) ∧
      ¬ (gcdGraph g (projDivisors g D)).Adj (projMap hgf (mkQ f 0)) (projMap hgf (mkQ f X)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [Set.mem_singleton_iff] at hd; subst hd
    rw [mem_properMonicDivisors]
    refine ⟨Polynomial.monic_X, ⟨X, by ring⟩, fun heq => ?_⟩
    have hdeg := congrArg Polynomial.natDegree heq; simp at hdeg
  · rw [gcdGraph_adj]
    refine ⟨fun heq => ?_, ?_⟩
    · rw [mkQ_eq_iff, zero_sub, dvd_neg] at heq
      have hle := Polynomial.natDegree_le_of_dvd heq Polynomial.X_ne_zero; simp at hle
    · rw [← map_sub, zero_sub, polyGcdMod_mkQ, polyGcd_neg_left,
        polyGcd_eq_self_of_dvd Polynomial.monic_X ⟨X, by ring⟩]; rfl
  · rw [projMap_mkQ, projMap_mkQ, map_zero, mkQ_eq_zero_iff.mpr (dvd_refl _)]
    exact (gcdGraph X _).loopless.irrefl 0

/-- Projection preserves reachability unconditionally (even when edges collapse). -/
theorem reachable_projMap_of_reachable {f g : K[X]} (hgf : g ∣ f) {D : Set K[X]}
    {u v : PolyQuot f} (h : (gcdGraph f D).Reachable u v) :
    (gcdGraph g (projDivisors g D)).Reachable (projMap hgf u) (projMap hgf v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases projMap_adj_or_eq hgf hab with heq | hab'
    · rwa [heq]
    · exact hab'.reachable.trans ih

/-- Projection preserves connectedness unconditionally. -/
theorem connected_projDivisors_of_connected {f g : K[X]} (hgf : g ∣ f) {D : Set K[X]}
    (hconn : (gcdGraph f D).Connected) :
    (gcdGraph g (projDivisors g D)).Connected := by
  refine ⟨fun a' b' => ?_⟩
  obtain ⟨a, rfl⟩ := projMap_surjective hgf a'
  obtain ⟨b, rfl⟩ := projMap_surjective hgf b'
  exact reachable_projMap_of_reachable hgf (hconn.preconnected a b)

end ProjectionMorphism

section HardConnectedness

variable {K : Type*} [Field K]

/-- Over a field of cardinality `2`, every monic divisor of `X * (X + 1)` is one of
`1`, `X`, `X + 1`, `X * (X + 1)`. -/
lemma eq_of_monic_dvd_X_mul_X_add_one [Fintype K] (hcard : Fintype.card K = 2)
    {d : K[X]} (hd : d.Monic) (hdvd : d ∣ X * (X + 1)) :
    d = 1 ∨ d = X ∨ d = X + 1 ∨ d = X * (X + 1) := by
  have hle : d.natDegree ≤ 2 := by
    have := Polynomial.natDegree_le_of_dvd hdvd monic_X_mul_X_add_one.ne_zero
    rwa [natDegree_X_mul_X_add_one] at this
  have hcases : d.natDegree = 0 ∨ d.natDegree = 1 ∨ d.natDegree = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hlc : d.coeff 0 = 1 := by rw [← h0]; exact hd.leadingCoeff
    simpa [hlc] using hC
  · rcases eq_X_or_X_add_one_of_monic_natDegree_one hcard hd h1 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · right; right; right
    obtain ⟨q, hq⟩ := hdvd
    have hqne : q ≠ 0 := fun h0 => monic_X_mul_X_add_one.ne_zero (by rw [hq, h0, mul_zero])
    have hqdeg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_mul hd.ne_zero hqne, h2] at this; omega
    have hqlc : q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [monic_X_mul_X_add_one.leadingCoeff, Polynomial.leadingCoeff_mul,
        hd.leadingCoeff, one_mul] at this
      exact this.symm
    have hq1 : q = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      have h0 : q.coeff 0 = 1 := by rw [← hqdeg]; exact hqlc
      simpa [h0] using hC
    rw [hq1, mul_one] at hq; exact hq.symm

/-- Over a field of cardinality `2`, `polyGcd h (X * (X + 1)) ≡ h (mod X * (X + 1))` for all `h`. -/
lemma mkQ_polyGcd_X_mul_X_add_one [Fintype K] (hcard : Fintype.card K = 2) (h : K[X]) :
    mkQ ((X : K[X]) * (X + 1)) (polyGcd h (X * (X + 1))) = mkQ (X * (X + 1)) h := by
  let g : K[X] := X * (X + 1)
  have hmon : (polyGcd h g).Monic := polyGcd_monic_of_ne_zero monic_X_mul_X_add_one.ne_zero
  rcases eq_of_monic_dvd_X_mul_X_add_one hcard hmon (polyGcd_dvd_right h g) with
      h1 | hX | hX1 | hfull
  · have hu : IsUnit (mkQ g h) :=
      (polyGcdMod_eq_one_iff_isUnit monic_X_mul_X_add_one.ne_zero (mkQ g h)).mp
        (by rw [polyGcdMod_mkQ]; exact h1)
    rw [h1, map_one, eq_one_of_isUnit_polyQuot_X_mul_X_add_one hcard hu]
  · rw [hX, mkQ_eq_iff]
    have hXdvd : (X : K[X]) ∣ h := hX ▸ polyGcd_dvd_left h g
    have hev1 : h.eval 1 = 1 := by
      rcases eq_zero_or_one_of_card_two hcard (h.eval 1) with h0 | h1
      · exfalso
        have hg : g ∣ polyGcd h g :=
          dvd_polyGcd
            (isCoprime_X_X_add_one.mul_dvd hXdvd ((dvd_X_add_one_iff_eval_one hcard).mpr h0))
            dvd_rfl
        rw [hX] at hg
        have hle := Polynomial.natDegree_le_of_dvd hg Polynomial.X_ne_zero
        rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
      · exact h1
    exact isCoprime_X_X_add_one.mul_dvd (dvd_sub dvd_rfl hXdvd)
      ((dvd_X_add_one_iff_eval_one hcard).mpr (by simp [hev1]))
  · rw [hX1, mkQ_eq_iff]
    have hX1dvd : (X : K[X]) + 1 ∣ h := hX1 ▸ polyGcd_dvd_left h g
    have hev0 : h.eval 0 = 1 := by
      rcases eq_zero_or_one_of_card_two hcard (h.eval 0) with h0 | h1
      · exfalso
        have hg : g ∣ polyGcd h g :=
          dvd_polyGcd (isCoprime_X_X_add_one.mul_dvd (dvd_X_iff_eval_zero.mpr h0) hX1dvd) dvd_rfl
        rw [hX1] at hg
        have hle := Polynomial.natDegree_le_of_dvd hg monic_X_add_one.ne_zero
        rw [natDegree_X_mul_X_add_one, natDegree_X_add_one] at hle; omega
      · exact h1
    exact isCoprime_X_X_add_one.mul_dvd (dvd_X_iff_eval_zero.mpr (by simp [hev0]))
      (dvd_sub dvd_rfl hX1dvd)
  · rw [hfull, mkQ_eq_zero_iff.mpr dvd_rfl, eq_comm, mkQ_eq_zero_iff]
    exact hfull ▸ polyGcd_dvd_left h g

/-- Key unit-sum lemma: if `|K| = 2`, `X * (X + 1) ∣ f`, and `X * (X + 1) ∣ p`, then
`mkQ f p = u₁ + u₂` for two units `u₁, u₂` of `PolyQuot f`. -/
theorem mul_X_mul_X_add_one_mem_closure_units [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic) (hdvd : X * (X + 1) ∣ f) {p : K[X]} (hp : X * (X + 1) ∣ p) :
    ∃ u₁ u₂ : PolyQuot f, IsUnit u₁ ∧ IsUnit u₂ ∧ mkQ f p = u₁ + u₂ := by
  classical
  let g : K[X] := X * (X + 1)
  let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hrad : polyRad f = S.prod id := polyRad_def f
  have hSbasic : ∀ q ∈ S, q.Monic ∧ Irreducible q := by
    intro q hq
    have hmem := Multiset.mem_toFinset.mp hq
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hmem
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hmem
    exact ⟨hnorm ▸ Polynomial.monic_normalize hirr.ne_zero, hirr⟩
  have hmemS : ∀ q : K[X], q.Monic → Irreducible q → q ∣ f → q ∈ S := by
    intro q hqm hqi hqf
    obtain ⟨r, hrmem, hass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf.ne_zero hqi hqf
    have hrmon : r.Monic := (UniqueFactorizationMonoid.normalize_normalized_factor r hrmem) ▸
      Polynomial.monic_normalize
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor r hrmem).ne_zero
    exact Multiset.mem_toFinset.mpr (monic_eq_of_associated hrmon hqm hass.symm ▸ hrmem)
  have hXmem : (X : K[X]) ∈ S :=
    hmemS X Polynomial.monic_X Polynomial.irreducible_X (dvd_trans (dvd_mul_right X _) hdvd)
  have hX1mem : (X + 1 : K[X]) ∈ S :=
    hmemS (X + 1) monic_X_add_one irreducible_X_add_one (dvd_trans (dvd_mul_left _ X) hdvd)
  have hXneX1 : (X + 1 : K[X]) ≠ X := fun h => by
    have := congrArg (fun r => r.eval 0) h; simp at this
  have hX1mem' : (X + 1 : K[X]) ∈ S.erase X := Finset.mem_erase.mpr ⟨hXneX1, hX1mem⟩
  let S' := (S.erase X).erase (X + 1)
  have hrad' : polyRad f = g * S'.prod id := by
    calc polyRad f = S.prod id := hrad
      _ = X * (S.erase X).prod id := by rw [← Finset.mul_prod_erase S id hXmem, id_eq]
      _ = X * ((X + 1) * S'.prod id) := by
        rw [← Finset.mul_prod_erase (S.erase X) id hX1mem', id_eq]
      _ = g * S'.prod id := by ring
  have hS'basic : ∀ q ∈ S', q.Monic ∧ Irreducible q :=
    fun q hq => hSbasic q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
  have hS'prop : ∀ q ∈ S', q.Monic ∧ Irreducible q ∧ 3 ≤ (Fintype.card K) ^ q.natDegree := by
    intro q hq
    have hq1 := Finset.mem_erase.mp hq
    have hq2 := Finset.mem_erase.mp hq1.2
    refine ⟨(hS'basic q hq).1, (hS'basic q hq).2, ?_⟩
    rw [hcard]
    have hdeg2 : 2 ≤ q.natDegree := by
      have hge1 := natDegree_pos_of_monic_irreducible (hS'basic q hq).1 (hS'basic q hq).2
      by_contra hlt
      rcases eq_X_or_X_add_one_of_monic_natDegree_one hcard (hS'basic q hq).1 (by omega) with
        rfl | rfl
      · exact hq2.1 rfl
      · exact hq1.1 rfl
    calc 3 ≤ 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg2
  have hcop : IsCoprime g (S'.prod id) :=
    (coprime_prod_of_notMem_monic_irreducibles Polynomial.monic_X Polynomial.irreducible_X hS'basic
      (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl)).mul_left
      (coprime_prod_of_notMem_monic_irreducibles monic_X_add_one irreducible_X_add_one hS'basic
        (Finset.notMem_erase _ _))
  let e : PolyQuot (polyRad f) ≃+* PolyQuot g × PolyQuot (S'.prod id) :=
    (Ideal.quotEquivOfEq (by rw [hrad'])).trans (crtRingEquiv hcop)
  have he_mkQ : ∀ r : K[X], e (mkQ (polyRad f) r) = (mkQ g r, mkQ (S'.prod id) r) := fun r => by
    change crtRingEquiv hcop (Ideal.quotEquivOfEq _ (mkQ (polyRad f) r)) = _
    have hq : Ideal.quotEquivOfEq (congrArg (fun x => Ideal.span ({x} : Set K[X])) hrad')
        (mkQ (polyRad f) r) = mkQ (g * S'.prod id) r := by rw [mkQ_def, mkQ_def]; rfl
    rw [hq, crtRingEquiv_mkQ]
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ :=
    exists_add_units_prod_irreducibles S' hS'prop (mkQ (S'.prod id) p)
  have hsum : projMap (polyRad_dvd hf.ne_zero) (mkQ f p) = e.symm (1, b₁) + e.symm (1, b₂) := by
    apply e.injective
    rw [projMap_mkQ, he_mkQ, map_add, e.apply_symm_apply, e.apply_symm_apply]
    refine Prod.ext ?_ hb
    simp only [Prod.fst_add, polyQuot_add_self_eq_zero_of_card_two hcard g 1, mkQ_eq_zero_iff]
    exact hp
  exact lift_two_units_from_polyRad hf.ne_zero
    ((isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨isUnit_one, hb₁⟩))
    ((isUnit_map_iff e.symm _).mpr (Prod.isUnit_iff.mpr ⟨isUnit_one, hb₂⟩)) hsum

/-- When `|K| = 2`, `X * (X + 1) ∣ f`, and `1 ∈ Ideal.span D`, every multiple of `X * (X + 1)`
lies in the subgroup generated by sums of pairs of elements of `gcdGenSet f D`. -/
theorem mem_evenSum_of_dvd_X_mul_X_add_one [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic) (hdvd : X * (X + 1) ∣ f) {D : Set K[X]}
    (hD : ∀ d ∈ D, d ∈ monicDivisors f) (h1 : (1 : K[X]) ∈ Ideal.span D)
    {p : K[X]} (hp : X * (X + 1) ∣ p) :
    mkQ f p ∈ AddSubgroup.closure
      {z : PolyQuot f | ∃ x ∈ gcdGenSet f D, ∃ y ∈ gcdGenSet f D, z = x + y} := by
  classical
  rw [Ideal.span, Submodule.mem_span_set] at h1
  obtain ⟨c, hc_supp, hc_sum⟩ := h1
  have hp_eq : mkQ f p = ∑ d ∈ c.support, mkQ f (c d * p) * mkQ f d := by
    calc mkQ f p = mkQ f (p * 1) := by rw [mul_one]
      _ = mkQ f (p * ∑ d ∈ c.support, c d • d) := by rw [← hc_sum]; rfl
      _ = mkQ f (∑ d ∈ c.support, (c d * p) * d) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by simp only [smul_eq_mul]; ring
      _ = ∑ d ∈ c.support, mkQ f (c d * p) * mkQ f d := by simp [map_sum, map_mul]
  rw [hp_eq]
  refine AddSubgroup.sum_mem _ fun d hd => ?_
  have hdD : d ∈ D := hc_supp hd
  have hdm := mem_monicDivisors.mp (hD d hdD)
  obtain ⟨u₁, u₂, hu₁, hu₂, hsum⟩ :=
    mul_X_mul_X_add_one_mem_closure_units hcard hf hdvd (dvd_mul_of_dvd_right hp (c d))
  obtain ⟨v₁, rfl⟩ := hu₁
  obtain ⟨v₂, rfl⟩ := hu₂
  rw [hsum, add_mul]
  refine AddSubgroup.subset_closure
    ⟨(v₁ : PolyQuot f) * mkQ f d, ?_, (v₂ : PolyQuot f) * mkQ f d, ?_, rfl⟩
  · rw [mem_gcdGenSet, polyGcdMod_mul_unit, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdm.1 hdm.2]
    exact hdD
  · rw [mem_gcdGenSet, polyGcdMod_mul_unit, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdm.1 hdm.2]
    exact hdD

/-- Under `|K| = 2`, `X * (X + 1) ∣ f`, and `gcdFinset D = 1`, reachability in `G_f(D)` is
equivalent to reachability after projecting to `PolyQuot (X * (X + 1))`. -/
theorem reachable_iff_projMap_reachable_of_card_two [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic) (hdvd : X * (X + 1) ∣ f) {D : Finset K[X]}
    (hD : ∀ d ∈ D, d ∈ monicDivisors f) (hgcd : gcdFinset D = 1) {a b : PolyQuot f} :
    (gcdGraph f (D : Set K[X])).Reachable a b ↔
      (gcdGraph (X * (X + 1)) (projDivisors (X * (X + 1)) (D : Set K[X]))).Reachable
        (projMap hdvd a) (projMap hdvd b) := by
  constructor
  · exact reachable_projMap_of_reachable hdvd
  · intro hreach
    rw [gcdGraph_reachable_iff] at hreach ⊢
    rw [← map_sub] at hreach
    have hgen_sub : gcdGenSet (X * (X + 1)) (projDivisors (X * (X + 1)) (D : Set K[X])) ⊆
        projMap hdvd '' gcdGenSet f (D : Set K[X]) := by
      intro z hz
      obtain ⟨q, rfl⟩ := mkQ_surjective _ z
      rw [mem_gcdGenSet, polyGcdMod_mkQ, mem_projDivisors] at hz
      obtain ⟨d, hdD, hdeq⟩ := hz
      have hdm := mem_monicDivisors.mp (hD d hdD)
      refine ⟨mkQ f d, ?_, ?_⟩
      · rw [mem_gcdGenSet, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdm.1 hdm.2]; exact hdD
      · rw [projMap_mkQ, ← mkQ_polyGcd_X_mul_X_add_one hcard d, hdeq,
          mkQ_polyGcd_X_mul_X_add_one hcard q]
    have hmap : AddSubgroup.closure
        (gcdGenSet (X * (X + 1)) (projDivisors (X * (X + 1)) (D : Set K[X]))) ≤
        (AddSubgroup.closure (gcdGenSet f (D : Set K[X]))).map (projMap hdvd).toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      intro z hz; obtain ⟨w, hw, rfl⟩ := hgen_sub hz; exact ⟨w, AddSubgroup.subset_closure hw, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hmap hreach
    have hdiff0 : projMap hdvd ((b - a) - w) = 0 := by
      rw [map_sub, show projMap hdvd w = projMap hdvd (b - a) from hweq, sub_self]
    obtain ⟨p, hp⟩ := mkQ_surjective f ((b - a) - w)
    have hpdvd : X * (X + 1) ∣ p := by
      rw [← mkQ_eq_zero_iff, ← projMap_mkQ hdvd, hp]; exact hdiff0
    have heven := mem_evenSum_of_dvd_X_mul_X_add_one hcard hf hdvd hD
      (one_mem_span_of_gcdFinset_eq_one hgcd) hpdvd
    have hle_even : AddSubgroup.closure
        {z : PolyQuot f | ∃ x ∈ gcdGenSet f (D : Set K[X]),
          ∃ y ∈ gcdGenSet f (D : Set K[X]), z = x + y} ≤
        AddSubgroup.closure (gcdGenSet f (D : Set K[X])) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure hx) (AddSubgroup.subset_closure hy)
    have hdiff_mem : (b - a) - w ∈ AddSubgroup.closure (gcdGenSet f (D : Set K[X])) := by
      rw [← hp]; exact hle_even heven
    rw [show b - a = ((b - a) - w) + w by abel]
    exact AddSubgroup.add_mem _ hdiff_mem hw

/-- Connectedness criterion when `|K| = 2` and `X * (X + 1) ∣ f`: `G_f(D)` is connected iff
`gcd(D) = 1` and the projected graph `G_{X(X+1)}(D̄)` is connected. -/
theorem connected_iff_of_card_two_dvd [Fintype K] (hcard : Fintype.card K = 2)
    {f : K[X]} (hf : f.Monic) (hdvd : X * (X + 1) ∣ f) {D : Finset K[X]}
    (hD : ∀ d ∈ D, d ∈ monicDivisors f) :
    (gcdGraph f (D : Set K[X])).Connected ↔
      gcdFinset D = 1 ∧
        (gcdGraph (X * (X + 1)) (projDivisors (X * (X + 1)) (D : Set K[X]))).Connected := by
  have hdeg : 0 < f.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
    rw [natDegree_X_mul_X_add_one] at hle; omega
  constructor
  · intro hconn
    exact ⟨gcdFinset_eq_one_of_connected hf hdeg hD hconn,
      connected_projDivisors_of_connected hdvd hconn⟩
  · rintro ⟨hgcd, hproj⟩
    exact ⟨fun a b =>
      (reachable_iff_projMap_reachable_of_card_two hcard hf hdvd hD hgcd).mpr
        (hproj.preconnected _ _)⟩

/-- Over `|K| = 2`, the four elements of `PolyQuot (X * (X + 1))` are `0`, `1`, `mkQ _ X`,
and `mkQ _ (X + 1)`. -/
lemma polyQuot_X_mul_X_add_one_cases [Fintype K] (hcard : Fintype.card K = 2)
    (u : PolyQuot ((X : K[X]) * (X + 1))) :
    u = 0 ∨ u = 1 ∨ u = mkQ (X * (X + 1)) X ∨ u = mkQ (X * (X + 1)) (X + 1) := by
  obtain ⟨p, rfl⟩ := mkQ_surjective _ u
  rw [← mkQ_polyGcd_X_mul_X_add_one hcard p]
  have hmon := polyGcd_monic_of_ne_zero (p := p) monic_X_mul_X_add_one.ne_zero
  rcases eq_of_monic_dvd_X_mul_X_add_one hcard hmon (polyGcd_dvd_right p _) with
      h1 | hX | hX1 | hfull
  · exact Or.inr (Or.inl (by rw [h1, map_one]))
  · exact Or.inr (Or.inr (Or.inl (by rw [hX])))
  · exact Or.inr (Or.inr (Or.inr (by rw [hX1])))
  · exact Or.inl (by rw [hfull, mkQ_eq_zero_iff])

/-- Connectedness of `G_{X(X+1)}(D̄)` over `|K| = 2` is equivalent to
`|D̄ \ {X(X+1)}| ≥ 2`. -/
theorem connected_projDivisors_X_mul_X_add_one_iff [Fintype K] (hcard : Fintype.card K = 2)
    [DecidableEq K] (D : Finset K[X]) :
    (gcdGraph (X * (X + 1)) (projDivisors (X * (X + 1)) (D : Set K[X]))).Connected ↔
      2 ≤ ((D.image (fun d => polyGcd d (X * (X + 1)))).erase (X * (X + 1))).card := by
  classical
  set g : K[X] := X * (X + 1)
  set T : Finset K[X] := (D.image (fun d => polyGcd d g)).erase g
  have hTsub : T ⊆ ({1, X, X + 1} : Finset K[X]) := by
    intro d hd
    have hmem := Finset.mem_erase.mp hd
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hmem.2
    have hmon := polyGcd_monic_of_ne_zero (p := e) monic_X_mul_X_add_one.ne_zero
    rcases eq_of_monic_dvd_X_mul_X_add_one hcard hmon (polyGcd_dvd_right e g) with
        h1 | hX | hX1 | hfull
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl h1
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl hX)
    · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr hX1)
    · exact absurd hfull hmem.1
  have h1neX : (1 : PolyQuot g) ≠ mkQ g X := by
    intro h
    rw [← map_one (mkQ g), mkQ_eq_iff] at h
    have hne : (1 : K[X]) - X ≠ 0 := fun h0 => by
      have := congrArg (fun r => r.eval 0) h0; simp at this
    have hle := Polynomial.natDegree_le_of_dvd h hne
    have hdeg1 : ((1 : K[X]) - X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    rw [natDegree_X_mul_X_add_one] at hle; omega
  have hgen_eq : gcdGenSet g (projDivisors g (D : Set K[X])) \ {0} =
      (T.image (mkQ g) : Set (PolyQuot g)) := by
    ext u
    rw [Set.mem_sdiff, mem_gcdGenSet, mem_projDivisors, Set.mem_singleton_iff,
      Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨⟨d, hdD, hdeq⟩, hu0⟩
      obtain ⟨p, rfl⟩ := mkQ_surjective g u
      rw [polyGcdMod_mkQ] at hdeq
      refine ⟨polyGcd d g, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_,
        Finset.mem_image_of_mem _ hdD⟩), ?_⟩
      · intro hge; apply hu0; rw [mkQ_eq_zero_iff, ← hge, hdeq]; exact polyGcd_dvd_left p g
      · rw [hdeq, mkQ_polyGcd_X_mul_X_add_one hcard p]
    · rintro ⟨q, hqT, rfl⟩
      have hqmem := Finset.mem_erase.mp (Finset.mem_coe.mp hqT)
      obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hqmem.2
      refine ⟨⟨d, hdD, by rw [polyGcdMod_mkQ, polyGcd_polyGcd_of_dvd dvd_rfl]⟩, fun h0 => ?_⟩
      rw [mkQ_eq_zero_iff] at h0
      exact hqmem.1 (monic_eq_of_associated
        (polyGcd_monic_of_ne_zero monic_X_mul_X_add_one.ne_zero)
        monic_X_mul_X_add_one (associated_of_dvd_dvd (polyGcd_dvd_right d g) h0))
  have hclos_eq : AddSubgroup.closure (gcdGenSet g (projDivisors g (D : Set K[X]))) =
      AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) := by
    rw [← hgen_eq]
    refine le_antisymm ?_ (AddSubgroup.closure_mono Set.sdiff_subset)
    rw [AddSubgroup.closure_le]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨hx, hx0⟩
  rw [gcdGraph_connected_iff, hclos_eq]
  constructor
  · intro htop
    by_contra hlt
    push Not at hlt
    have hcard_le : (T.image (mkQ g)).card ≤ 1 :=
      le_trans Finset.card_image_le (Nat.lt_succ_iff.mp hlt)
    have hnt : Nontrivial (PolyQuot g) :=
      polyQuot_nontrivial_of_natDegree_pos monic_X_mul_X_add_one
        (by rw [natDegree_X_mul_X_add_one]; omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, AddSubgroup.closure_empty] at htop
      exact one_ne_zero (show (1 : PolyQuot g) ∈ (⊥ : AddSubgroup (PolyQuot g)) from
        htop.symm ▸ trivial)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      let H := twoElemAddSubgroup hcard g a
      have hle : AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) ≤ H := by
        rw [ha, Finset.coe_singleton, AddSubgroup.closure_le]
        intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inr hx
      have h1H : (1 : PolyQuot g) ∈ H := hle (htop.symm ▸ trivial)
      have hXH : mkQ g X ∈ H := hle (htop.symm ▸ trivial)
      have hXne0 : mkQ g X ≠ 0 := by
        intro h0; rw [mkQ_eq_zero_iff] at h0
        have hle := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
        rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
      rcases h1H with h0 | h1a
      · exact one_ne_zero h0
      · rcases hXH with h0 | hXa
        · exact hXne0 h0
        · exact h1neX (h1a.trans hXa.symm)
  · intro hge2
    obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hm1 : mkQ g d₁ ∈ AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd₁))
    have hm2 : mkQ g d₂ ∈ AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd₂))
    have hd1c : d₁ = 1 ∨ d₁ = X ∨ d₁ = X + 1 := by simpa using hTsub hd₁
    have hd2c : d₂ = 1 ∨ d₂ = X ∨ d₂ = X + 1 := by simpa using hTsub hd₂
    have hsum1X : (1 : PolyQuot g) + mkQ g X = mkQ g (X + 1) := by
      rw [← map_one (mkQ g), ← map_add, add_comm]
    have hsum1X1 : (1 : PolyQuot g) + mkQ g (X + 1) = mkQ g X := by
      rw [← hsum1X, ← add_assoc, polyQuot_add_self_eq_zero_of_card_two hcard g 1, zero_add]
    have hsumXX1 : mkQ g X + mkQ g (X + 1) = 1 := by
      rw [← hsum1X, add_comm (1 : PolyQuot g), ← add_assoc,
        polyQuot_add_self_eq_zero_of_card_two hcard g (mkQ g X), zero_add]
    have hall : (1 : PolyQuot g) ∈ AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) ∧
        mkQ g X ∈ AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) ∧
        mkQ g (X + 1) ∈ AddSubgroup.closure (T.image (mkQ g) : Set (PolyQuot g)) := by
      rcases hd1c with rfl | rfl | rfl <;> rcases hd2c with rfl | rfl | rfl
      · exact absurd rfl hdne
      · rw [map_one] at hm1; exact ⟨hm1, hm2, hsum1X ▸ AddSubgroup.add_mem _ hm1 hm2⟩
      · rw [map_one] at hm1; exact ⟨hm1, hsum1X1 ▸ AddSubgroup.add_mem _ hm1 hm2, hm2⟩
      · rw [map_one] at hm2; exact ⟨hm2, hm1, hsum1X ▸ AddSubgroup.add_mem _ hm2 hm1⟩
      · exact absurd rfl hdne
      · exact ⟨hsumXX1 ▸ AddSubgroup.add_mem _ hm1 hm2, hm1, hm2⟩
      · rw [map_one] at hm2; exact ⟨hm2, hsum1X1 ▸ AddSubgroup.add_mem _ hm2 hm1, hm1⟩
      · exact ⟨hsumXX1 ▸ AddSubgroup.add_mem _ hm2 hm1, hm2, hm1⟩
      · exact absurd rfl hdne
    rw [eq_top_iff]
    intro u _
    rcases polyQuot_X_mul_X_add_one_cases hcard u with rfl | rfl | rfl | rfl
    · exact AddSubgroup.zero_mem _
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2

end HardConnectedness

section Examples

private lemma gcdFinset_X_X_add_one {K : Type*} [Field K] [DecidableEq K] :
    gcdFinset ({X, X + 1} : Finset K[X]) = 1 := by
  have h1 : gcdFinset ({X, X + 1} : Finset K[X]) ∣ 1 := by
    have hX : gcdFinset ({X, X + 1} : Finset K[X]) ∣ X := gcdFinset_dvd (by simp)
    have hX1 : gcdFinset ({X, X + 1} : Finset K[X]) ∣ X + 1 := gcdFinset_dvd (by simp)
    simpa using dvd_sub hX1 hX
  have hne : gcdFinset ({X, X + 1} : Finset K[X]) ≠ 0 := fun h => by
    rw [h, zero_dvd_iff] at h1; exact one_ne_zero h1
  have hmon : (gcdFinset ({X, X + 1} : Finset K[X])).Monic := by
    rw [gcdFinset_def, ← Finset.normalize_gcd]
    exact Polynomial.monic_normalize (by rwa [← gcdFinset_def])
  exact monic_eq_one_of_dvd_one hmon h1

/-- Over `ZMod 3`, for `f = X * (X + 1)` and `D = {X, X + 1}`, the generating set has
cardinality `4` and `G_f(D)` is connected (and hence 4-regular). -/
theorem example_zmod3_card_and_connected :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let f : (ZMod 3)[X] := X * (X + 1)
    let D : Finset (ZMod 3)[X] := {X, X + 1}
    Nat.card (gcdGenSet f (D : Set (ZMod 3)[X])) = 4 ∧
      (gcdGraph f (D : Set (ZMod 3)[X])).Connected := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  classical
  dsimp only
  let f : (ZMod 3)[X] := X * (X + 1)
  let D : Finset (ZMod 3)[X] := {X, X + 1}
  have hf : f.Monic := monic_X_mul_X_add_one
  have hdeg : 0 < f.natDegree := by rw [natDegree_X_mul_X_add_one]; omega
  have hD : ∀ d ∈ D, d ∈ monicDivisors f := by
    intro d hd; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [mem_monicDivisors]
    rcases hd with rfl | rfl
    · exact ⟨Polynomial.monic_X, dvd_mul_right X _⟩
    · exact ⟨monic_X_add_one, dvd_mul_left _ X⟩
  have hconn : (gcdGraph f (D : Set (ZMod 3)[X])).Connected :=
    (connected_iff_gcdFinset_eq_one_of_ne_two_or_not_dvd hf hdeg hD (Or.inl (by decide))).mpr
      gcdFinset_X_X_add_one
  refine ⟨?_, hconn⟩
  let ev : PolyQuot f → ZMod 3 × ZMod 3 :=
    fun u => Quotient.liftOn u (fun p => (p.eval 0, p.eval (-1))) (fun p q hpq => by
      have hsub : f ∣ p - q :=
        Ideal.mem_span_singleton.mp (by simpa [Submodule.quotientRel_def] using hpq)
      have h0 := dvd_X_iff_eval_zero.mp (dvd_trans (dvd_mul_right X _) hsub)
      have h1 := dvd_X_add_one_iff_eval_neg_one.mp (dvd_trans (dvd_mul_left _ X) hsub)
      exact Prod.ext (sub_eq_zero.mp (by simpa using h0)) (sub_eq_zero.mp (by simpa using h1)))
  have hev_mkQ : ∀ p : (ZMod 3)[X], ev (mkQ f p) = (p.eval 0, p.eval (-1)) :=
    fun _ => by rw [mkQ_def]; rfl
  have hev_bij : Function.Bijective ev := by
    refine ⟨fun u v huv => ?_, fun ⟨a, b⟩ => ⟨mkQ f (C a + C (a - b) * X), ?_⟩⟩
    · obtain ⟨p, rfl⟩ := mkQ_surjective f u
      obtain ⟨q, rfl⟩ := mkQ_surjective f v
      rw [hev_mkQ, hev_mkQ, Prod.mk.injEq] at huv
      rw [mkQ_eq_iff]
      exact isCoprime_X_X_add_one.mul_dvd (dvd_X_iff_eval_zero.mpr (by simp [huv.1]))
        (dvd_X_add_one_iff_eval_neg_one.mpr (by simp [huv.2]))
    · rw [hev_mkQ]; ext <;> simp
  have hev_mem : ∀ u, u ∈ gcdGenSet f (D : Set (ZMod 3)[X]) ↔
      (ev u).1 = 0 ∧ (ev u).2 ≠ 0 ∨ (ev u).1 ≠ 0 ∧ (ev u).2 = 0 := by
    intro u; obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ, hev_mkQ]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, D]
    constructor
    · rintro (hX | hX1)
      · left
        refine ⟨dvd_X_iff_eval_zero.mp (hX ▸ polyGcd_dvd_left p f), fun h0 => ?_⟩
        have hfdvd : f ∣ polyGcd p f := dvd_polyGcd (isCoprime_X_X_add_one.mul_dvd
          (hX ▸ polyGcd_dvd_left p f) (dvd_X_add_one_iff_eval_neg_one.mpr h0)) dvd_rfl
        rw [hX] at hfdvd
        have hle := Polynomial.natDegree_le_of_dvd hfdvd Polynomial.X_ne_zero
        rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
      · right
        refine ⟨fun h0 => ?_, dvd_X_add_one_iff_eval_neg_one.mp (hX1 ▸ polyGcd_dvd_left p f)⟩
        have hfdvd : f ∣ polyGcd p f := dvd_polyGcd (isCoprime_X_X_add_one.mul_dvd
          (dvd_X_iff_eval_zero.mpr h0) (hX1 ▸ polyGcd_dvd_left p f)) dvd_rfl
        rw [hX1] at hfdvd
        have hle := Polynomial.natDegree_le_of_dvd hfdvd monic_X_add_one.ne_zero
        rw [natDegree_X_mul_X_add_one, natDegree_X_add_one] at hle; omega
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · left
        have hcop : IsCoprime (polyGcd p f) (X + 1) :=
          (irreducible_X_add_one.coprime_iff_not_dvd.mpr fun hd =>
            h1 (dvd_X_add_one_iff_eval_neg_one.mp (dvd_trans hd (polyGcd_dvd_left p f)))).symm
        exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) Polynomial.monic_X
          (associated_of_dvd_dvd (hcop.dvd_of_dvd_mul_right (polyGcd_dvd_right p f))
            (dvd_polyGcd (dvd_X_iff_eval_zero.mpr h0) (dvd_mul_right X _)))
      · right
        have hcop : IsCoprime (polyGcd p f) X :=
          (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hd =>
            h0 (dvd_X_iff_eval_zero.mp (dvd_trans hd (polyGcd_dvd_left p f)))).symm
        exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) monic_X_add_one
          (associated_of_dvd_dvd (hcop.dvd_of_dvd_mul_left (polyGcd_dvd_right p f))
            (dvd_polyGcd (dvd_X_add_one_iff_eval_neg_one.mpr h1) (dvd_mul_left _ X)))
  let eqv := Equiv.ofBijective ev hev_bij
  have hcard_eq : Nat.card (gcdGenSet f (D : Set (ZMod 3)[X])) =
      Nat.card ({x : ZMod 3 × ZMod 3 | (x.1 = 0 ∧ x.2 ≠ 0) ∨ (x.1 ≠ 0 ∧ x.2 = 0)} : Set _) :=
    Nat.card_congr
      { toFun := fun u => ⟨eqv u.1, (hev_mem u.1).mp u.2⟩
        invFun := fun x => ⟨eqv.symm x.1, (hev_mem (eqv.symm x.1)).mpr (by
          have h : ev (eqv.symm x.1) = x.1 := eqv.apply_symm_apply x.1
          rw [h]; exact x.2)⟩
        left_inv := fun u => Subtype.ext (eqv.symm_apply_apply u.1)
        right_inv := fun x => Subtype.ext (eqv.apply_symm_apply x.1) }
  rw [hcard_eq, Nat.card_eq_fintype_card]; decide

/-- Over `ZMod 2`, for `f = X ^ 2 * (X + 1)` and `D = {X, X + 1}`, the generating set has
cardinality `3` and `G_f(D)` is connected (and hence 3-regular). -/
theorem example_zmod2_card_and_connected :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := X ^ 2 * (X + 1)
    let D : Finset (ZMod 2)[X] := {X, X + 1}
    Nat.card (gcdGenSet f (D : Set (ZMod 2)[X])) = 3 ∧
      (gcdGraph f (D : Set (ZMod 2)[X])).Connected := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  dsimp only
  let f : (ZMod 2)[X] := X ^ 2 * (X + 1)
  let D : Finset (ZMod 2)[X] := {X, X + 1}
  have hf : f.Monic := (Polynomial.monic_X.pow 2).mul monic_X_add_one
  have hdvd : (X : (ZMod 2)[X]) * (X + 1) ∣ f := ⟨X, by ring⟩
  have hD : ∀ d ∈ D, d ∈ monicDivisors f := by
    intro d hd; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [mem_monicDivisors]
    rcases hd with rfl | rfl
    · exact ⟨Polynomial.monic_X, ⟨X * (X + 1), by ring⟩⟩
    · exact ⟨monic_X_add_one, ⟨X ^ 2, by ring⟩⟩
  have hconn : (gcdGraph f (D : Set (ZMod 2)[X])).Connected := by
    rw [connected_iff_of_card_two_dvd (by decide) hf hdvd hD,
      connected_projDivisors_X_mul_X_add_one_iff (by decide)]
    refine ⟨gcdFinset_X_X_add_one, ?_⟩
    have himg : D.image (fun d => polyGcd d (X * (X + 1))) = {X, X + 1} := by
      ext q
      simp only [D, Finset.image_insert, Finset.image_singleton,
        polyGcd_eq_self_of_dvd Polynomial.monic_X (dvd_mul_right X _),
        polyGcd_eq_self_of_dvd monic_X_add_one (dvd_mul_left _ X)]
    rw [himg]
    have hne1 : (X : (ZMod 2)[X]) ≠ X * (X + 1) := fun h => by
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X, natDegree_X_mul_X_add_one] at this; omega
    have hne2 : (X + 1 : (ZMod 2)[X]) ≠ X * (X + 1) := fun h => by
      have := congrArg Polynomial.natDegree h
      rw [natDegree_X_add_one, natDegree_X_mul_X_add_one] at this; omega
    have hne3 : (X : (ZMod 2)[X]) ≠ X + 1 := fun h => by
      have := congrArg (fun r => r.eval 0) h; simp at this
    rw [Finset.erase_eq_of_notMem (by simp [hne1.symm, hne2.symm]), Finset.card_pair hne3]
  refine ⟨?_, hconn⟩
  let ev : PolyQuot f → ZMod 2 × ZMod 2 × ZMod 2 :=
    fun u => Quotient.liftOn u (fun p => (p.coeff 0, p.coeff 1, p.eval 1)) (fun p q hpq => by
      obtain ⟨r, hr⟩ : f ∣ p - q :=
        Ideal.mem_span_singleton.mp (by simpa [Submodule.quotientRel_def] using hpq)
      have hr' : p - q = X ^ 2 * ((X + 1) * r) := by rw [hr]; ring
      have hc0 : (p - q).coeff 0 = 0 := by rw [hr', Polynomial.coeff_X_pow_mul']; simp
      have hc1 : (p - q).coeff 1 = 0 := by rw [hr', Polynomial.coeff_X_pow_mul']; simp
      have hev1 : (p - q).eval 1 = 0 :=
        (dvd_X_add_one_iff_eval_one (by decide)).mp (dvd_trans ⟨X ^ 2, by ring⟩ ⟨r, hr⟩)
      exact Prod.ext (sub_eq_zero.mp (by simpa using hc0))
        (Prod.ext (sub_eq_zero.mp (by simpa using hc1)) (sub_eq_zero.mp (by simpa using hev1))))
  have hev_mkQ : ∀ p : (ZMod 2)[X], ev (mkQ f p) = (p.coeff 0, p.coeff 1, p.eval 1) :=
    fun _ => by rw [mkQ_def]; rfl
  have hev_bij : Function.Bijective ev := by
    refine ⟨fun u v huv => ?_, fun ⟨a, b, c⟩ =>
      ⟨mkQ f (C a + C b * X + C (a + b + c) * X ^ 2), ?_⟩⟩
    · obtain ⟨p, rfl⟩ := mkQ_surjective f u
      obtain ⟨q, rfl⟩ := mkQ_surjective f v
      rw [hev_mkQ, hev_mkQ, Prod.mk.injEq, Prod.mk.injEq] at huv
      rw [mkQ_eq_iff]
      have hX2 : (X : (ZMod 2)[X]) ^ 2 ∣ p - q := by
        rw [Polynomial.X_pow_dvd_iff]; intro d hd
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [huv.1, huv.2.1]
      exact (isCoprime_X_X_add_one.pow_left (m := 2)).mul_dvd hX2
        ((dvd_X_add_one_iff_eval_one (by decide)).mpr (by simp [huv.2.2]))
    · rw [hev_mkQ]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      refine Prod.ext (by simp)
        (Prod.ext (by simp [Polynomial.coeff_mul_X_pow']) ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, one_pow, mul_one]
      rw [show a + b + (a + b + c) = (a + a) + (b + b) + c by ring, h2 a, h2 b, zero_add, zero_add]
  have hev_mem : ∀ u, u ∈ gcdGenSet f (D : Set (ZMod 2)[X]) ↔
      ((ev u).1 = 0 ∧ (ev u).2.1 ≠ 0 ∧ (ev u).2.2 ≠ 0) ∨ ((ev u).1 ≠ 0 ∧ (ev u).2.2 = 0) := by
    intro u; obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ, hev_mkQ]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, D]
    have hX_iff : (X : (ZMod 2)[X]) ∣ p ↔ p.coeff 0 = 0 := by
      rw [dvd_X_iff_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    have hX2_iff : (X : (ZMod 2)[X]) ^ 2 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
      rw [Polynomial.X_pow_dvd_iff]
      exact ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩,
        fun h d hd => by rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl; exacts [h.1, h.2]⟩
    have hX1_iff : (X : (ZMod 2)[X]) + 1 ∣ p ↔ p.eval 1 = 0 :=
      dvd_X_add_one_iff_eval_one (by decide)
    constructor
    · rintro (hX | hX1)
      · left
        have h0 : p.coeff 0 = 0 := hX_iff.mp (hX ▸ polyGcd_dvd_left p f)
        refine ⟨h0, fun h1 => ?_, fun h2 => ?_⟩
        · have hX2 : X ^ 2 ∣ polyGcd p f := dvd_polyGcd (hX2_iff.mpr ⟨h0, h1⟩) ⟨X + 1, by ring⟩
          rw [hX] at hX2
          have hle := Polynomial.natDegree_le_of_dvd hX2 Polynomial.X_ne_zero; simp at hle
        · have hg : X * (X + 1) ∣ polyGcd p f :=
            dvd_polyGcd (isCoprime_X_X_add_one.mul_dvd (hX_iff.mpr h0) (hX1_iff.mpr h2)) hdvd
          rw [hX] at hg
          have hle := Polynomial.natDegree_le_of_dvd hg Polynomial.X_ne_zero
          rw [natDegree_X_mul_X_add_one, Polynomial.natDegree_X] at hle; omega
      · right
        refine ⟨fun h0 => ?_, hX1_iff.mp (hX1 ▸ polyGcd_dvd_left p f)⟩
        have hg : X * (X + 1) ∣ polyGcd p f := dvd_polyGcd (isCoprime_X_X_add_one.mul_dvd
          (hX_iff.mpr h0) (hX1 ▸ polyGcd_dvd_left p f)) hdvd
        rw [hX1] at hg
        have hle := Polynomial.natDegree_le_of_dvd hg monic_X_add_one.ne_zero
        rw [natDegree_X_mul_X_add_one, natDegree_X_add_one] at hle; omega
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h2⟩)
      · left
        have hXdvd : X ∣ polyGcd p f := dvd_polyGcd (hX_iff.mpr h0) ⟨X * (X + 1), by ring⟩
        have hcop : IsCoprime (polyGcd p f) (X + 1) :=
          (irreducible_X_add_one.coprime_iff_not_dvd.mpr fun hd =>
            h2 (hX1_iff.mp (dvd_trans hd (polyGcd_dvd_left p f)))).symm
        have hdvdX2 : polyGcd p f ∣ X ^ 2 := hcop.dvd_of_dvd_mul_right (polyGcd_dvd_right p f)
        obtain ⟨q, hq⟩ := hXdvd
        have hqX : q ∣ X := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp
          (by simpa [sq, ← hq] using hdvdX2)
        rcases Polynomial.irreducible_X.dvd_iff.mp hqX with hu | hass
        · exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) Polynomial.monic_X
            (hq ▸ (associated_mul_unit_right X q hu).symm)
        · exfalso
          exact h1 (hX2_iff.mp (dvd_trans (hq ▸ sq (X : (ZMod 2)[X]) ▸
            mul_dvd_mul_left X hass.dvd) (polyGcd_dvd_left p f))).2
      · right
        have hcopX : IsCoprime (polyGcd p f) X :=
          (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hd =>
            h0 (hX_iff.mp (dvd_trans hd (polyGcd_dvd_left p f)))).symm
        exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) monic_X_add_one
          (associated_of_dvd_dvd ((hcopX.pow_right (n := 2)).dvd_of_dvd_mul_left
            (polyGcd_dvd_right p f)) (dvd_polyGcd (hX1_iff.mpr h2) ⟨X ^ 2, by ring⟩))
  let eqv := Equiv.ofBijective ev hev_bij
  have hcard_eq : Nat.card (gcdGenSet f (D : Set (ZMod 2)[X])) =
      Nat.card ({x : ZMod 2 × ZMod 2 × ZMod 2 |
        (x.1 = 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0) ∨ (x.1 ≠ 0 ∧ x.2.2 = 0)} : Set _) :=
    Nat.card_congr
      { toFun := fun u => ⟨eqv u.1, (hev_mem u.1).mp u.2⟩
        invFun := fun x => ⟨eqv.symm x.1, (hev_mem (eqv.symm x.1)).mpr (by
          have h : ev (eqv.symm x.1) = x.1 := eqv.apply_symm_apply x.1
          rw [h]; exact x.2)⟩
        left_inv := fun u => Subtype.ext (eqv.symm_apply_apply u.1)
        right_inv := fun x => Subtype.ext (eqv.apply_symm_apply x.1) }
  rw [hcard_eq, Nat.card_eq_fintype_card]; decide

end Examples

end Papers.arxiv_2409_01929
