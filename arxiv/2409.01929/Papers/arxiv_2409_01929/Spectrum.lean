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

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2409_01929.RamanujanSum
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Spectra of Polynomial gcd-Graphs

This module formalizes Section 6.3 and Theorem 1.1 of Mináč, Nguyen, and Tân:

- `charpoly_adjMatrix_circulantGraph` (Proposition 6.15), `sum_polyGcdMod_eq_ramanujanSum`
  (Lemma 6.16), `charpoly_adjMatrix_gcdGraph` and `gcdGraph_isIntegral` (Theorem 6.17).
- Concrete spectral factorizations `charpoly_example_one` and `charpoly_example_two`
  (Example 6.18), `circulantGraph_isIntegral_of_fp_units_smul` (Proposition 6.19),
  `exists_integral_not_gcdGraph` (Remark 6.20), and So's characterization
  `zmod_circulantGraph_isIntegral_iff_icgGraph` (Theorem 1.1).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section CirculantSpectrum

private lemma charpoly_adjMatrix_circulantGraph_of_addChar {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (S : Finset G) (hS_symm : ∀ x ∈ S, -x ∈ S) (hS_zero : (0 : G) ∉ S)
    [DecidableRel (SimpleGraph.circulantGraph (S : Set G)).Adj]
    (χ : G → AddChar G ℂ)
    (hχ_sub : ∀ g₁ g₂ x : G, χ g₁ (-x) * χ g₂ x = χ (g₂ - g₁) x)
    (hχ_zero : χ 0 = 1) (hχ_ne : ∀ g : G, g ≠ 0 → χ g ≠ 1) :
    ((SimpleGraph.circulantGraph (S : Set G)).adjMatrix ℂ).charpoly =
      ∏ g : G, (Polynomial.X - Polynomial.C (∑ s ∈ S, χ g s)) := by
  let A : Matrix G G ℂ := (SimpleGraph.circulantGraph (S : Set G)).adjMatrix ℂ
  let P : Matrix G G ℂ := Matrix.of fun x g => χ g x
  let Q : Matrix G G ℂ := Matrix.of fun g y => (Fintype.card G : ℂ)⁻¹ * χ g (-y)
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQP : Q * P = 1 := by
    ext g₁ g₂
    simp only [Matrix.mul_apply, Q, P, Matrix.of_apply, Matrix.one_apply, mul_assoc,
      ← Finset.mul_sum]
    simp_rw [hχ_sub g₁ g₂]
    split_ifs with h
    · subst h; rw [sub_self, hχ_zero]; simp [hcard_ne]
    · rw [sum_addChar_eq_zero_of_ne_one _ (hχ_ne _ (sub_ne_zero.mpr (Ne.symm h))), mul_zero]
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  let D : Matrix G G ℂ := Matrix.diagonal fun g => ∑ s ∈ S, χ g s
  have hAP : A * P = P * D := by
    ext x g; rw [Matrix.mul_diagonal]; simp only [Matrix.mul_apply, P, Matrix.of_apply, A]
    have hsum : ∑ y : G, (SimpleGraph.circulantGraph (S : Set G)).adjMatrix ℂ x y * χ g y =
        ∑ y ∈ Finset.univ.filter (fun y : G => x - y ∈ S), χ g y := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : G => x - y ∈ S)]
      have h1 : ∑ y ∈ Finset.univ.filter (fun y : G => x - y ∈ S),
          (SimpleGraph.circulantGraph (S : Set G)).adjMatrix ℂ x y * χ g y =
          ∑ y ∈ Finset.univ.filter (fun y : G => x - y ∈ S), χ g y :=
        Finset.sum_congr rfl fun y hy => by
          have hxy : x - y ∈ S := (Finset.mem_filter.mp hy).2
          have hadj : (SimpleGraph.circulantGraph (S : Set G)).Adj x y :=
            ⟨fun heq => hS_zero (by rwa [heq, sub_self] at hxy), Or.inl hxy⟩
          rw [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr (fun h => absurd hadj h), one_mul]
      have h2 : ∑ y ∈ Finset.univ.filter (fun y : G => ¬ x - y ∈ S),
          (SimpleGraph.circulantGraph (S : Set G)).adjMatrix ℂ x y * χ g y = 0 :=
        Finset.sum_eq_zero fun y hy => by
          have hxy : x - y ∉ S := (Finset.mem_filter.mp hy).2
          have hnadj : ¬ (SimpleGraph.circulantGraph (S : Set G)).Adj x y := fun hadj =>
            hadj.2.elim hxy (fun hmem => hxy (by simpa using hS_symm (y - x) hmem))
          rw [SimpleGraph.adjMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h hnadj), zero_mul]
      rw [h1, h2, add_zero]
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_bij (fun y _ => y - x)
      (fun y hy => by simpa using hS_symm (x - y) (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h => sub_left_injective h)
      (fun s hs => ⟨x + s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using hS_symm s hs⟩, by abel⟩)
      (fun y _ => by rw [← AddChar.map_add_eq_mul, add_sub_cancel])
  have hQAP : Q * A * P = D := by
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [show A.charpoly = D.charpoly by
    rw [← hQAP, Matrix.charpoly_mul_comm (Q * A) P, ← Matrix.mul_assoc, hPQ, Matrix.one_mul],
    Matrix.charpoly_diagonal]

private lemma isIntegral_of_charpoly_complex_eq_prod_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℤ)
    (hchar : (G.adjMatrix ℂ).charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (k v : ℂ))) :
    G.IsIntegral := by
  have hmap : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  have hreal : (G.adjMatrix ℝ).charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (k v : ℝ)) :=
    Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective <| by
      rw [← Matrix.charpoly_map, hmap, hchar, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun v _ => by simp
  rw [SimpleGraph.isIntegral_iff]; intro r hr
  have heval := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  rw [Polynomial.IsRoot, hreal, Polynomial.eval_prod] at heval
  obtain ⟨v, _, hv⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv
  exact ⟨k v, hv⟩

/-- Proposition 6.15 (`prop:spectrum_cayley`): For a monic polynomial `f` over a finite field `K`
of characteristic `p`, symmetric `S : Finset (PolyQuot f)` with `0 ∉ S`, non-degenerate
`φ : PolyQuot f →ₗ[K] K`, and primitive `p`-th root of unity `ζ`, the characteristic polynomial of
`(SimpleGraph.circulantGraph (S : Set (PolyQuot f))).adjMatrix ℂ` splits into the linear factors
`X - C (∑ s ∈ S, ζ ^ (Tr(φ(g * s))).val)`. -/
theorem charpoly_adjMatrix_circulantGraph {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {f : K[X]} (hf : f.Monic)
    (S : Finset (PolyQuot f)) (hS_symm : ∀ x ∈ S, -x ∈ S) (hS_zero : (0 : PolyQuot f) ∉ S)
    {φ : PolyQuot f →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (PolyQuot f))).Adj] :
    ((SimpleGraph.circulantGraph (S : Set (PolyQuot f))).adjMatrix ℂ).charpoly =
      ∏ g : PolyQuot f, (Polynomial.X -
        Polynomial.C (∑ s ∈ S, ζ ^ (Algebra.trace (ZMod p) K (φ (g * s))).val)) := by
  let χ := polyQuotAddChar p f φ ζ hζ
  have hsub : ∀ g₁ g₂ x : PolyQuot f, χ g₁ (-x) * χ g₂ x = χ (g₂ - g₁) x := fun g₁ g₂ x => by
    simp only [χ, polyQuotAddChar_apply, ← pow_zmod_add_prim hζ]
    congr 2; rw [← map_add, ← map_add]; congr 2; ring
  have hzero : χ 0 = 1 := by ext x; simp [χ, polyQuotAddChar_apply]
  have hne : ∀ g : PolyQuot f, g ≠ 0 → χ g ≠ 1 := fun g hg h1 => hg <|
    (polyQuotAddCharEquiv p hf hφ ζ hζ).injective <| by
      rw [polyQuotAddCharEquiv_apply, polyQuotAddCharEquiv_apply]; change χ g = χ 0; rw [h1, hzero]
  simpa [χ, polyQuotAddChar_apply] using
    charpoly_adjMatrix_circulantGraph_of_addChar S hS_symm hS_zero χ hsub hzero hne

/-- Canonical polynomial representative of an element of `PolyQuot f`. -/
noncomputable def polyQuotRep {K : Type*} [Field K] (f : K[X]) (g : PolyQuot f) : K[X] :=
  Classical.choose (mkQ_surjective f g)

@[simp]
lemma mkQ_polyQuotRep {K : Type*} [Field K] (f : K[X]) (g : PolyQuot f) :
    mkQ f (polyQuotRep f g) = g :=
  Classical.choose_spec (mkQ_surjective f g)

/-- Lemma 6.16 (`lem:spectrum_for_single_f_i`): For monic `h ∣ f`, non-degenerate `φ`, and
`g : K[X]`, summing the character `a ↦ ζ ^ (Tr(φ(a * g))).val` over `{a | gcd(a, f) = h}` gives
the Ramanujan sum `c_{φ_{f/h}}(g, f / h)`. -/
theorem sum_polyGcdMod_eq_ramanujanSum {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {f h : K[X]} (hf : f.Monic) (hh : h.Monic)
    (hhf : h ∣ f) (φ : PolyQuot f →ₗ[K] K) (ζ : ℂ) (g : K[X])
    [Fintype (PolyQuot f)] [DecidableEq K] :
    ∑ a ∈ Finset.univ.filter (fun a : PolyQuot f => polyGcdMod f a = h),
      ζ ^ (Algebra.trace (ZMod p) K (φ (a * mkQ f g))).val =
      polyRamanujanSum p ζ (f / h)
        (inducedFunctional (⟨h, by rw [mul_comm, mul_div_eq_of_dvd hh.ne_zero hhf]⟩ : f / h ∣ f) φ)
        g := by
  set q : K[X] := f / h
  have hhf_eq : h * q = f := mul_div_eq_of_dvd hh.ne_zero hhf
  have hq_mon : q.Monic := monic_div_of_dvd hf hh hhf
  have hfq_eq : f / q = h := by rw [← hhf_eq, mul_div_cancel_right₀ h hq_mon.ne_zero]
  have _ : Finite (PolyQuot q) := polyQuot_finite hq_mon.ne_zero
  let _ : Fintype (PolyQuot q)ˣ := Fintype.ofFinite _
  rw [polyRamanujanSum_eq_sum]
  let emb : (PolyQuot q)ˣ → PolyQuot f := fun b => mkQ f (h * polyQuotRep q (b : PolyQuot q))
  have hemb_mk : ∀ (b : (PolyQuot q)ˣ) (r : K[X]), mkQ q r = (b : PolyQuot q) →
      emb b = mkQ f (h * r) := fun b r hr => by
    dsimp only [emb]
    have hch : q ∣ polyQuotRep q (b : PolyQuot q) - r :=
      mkQ_eq_iff.mp ((mkQ_polyQuotRep q (b : PolyQuot q)).trans hr.symm)
    rw [mkQ_eq_iff, ← mul_sub, ← hhf_eq]; exact mul_dvd_mul_left h hch
  symm; refine Finset.sum_bij (fun b _ => emb b) ?_ ?_ ?_ ?_
  · intro b _; obtain ⟨r, hr⟩ := mkQ_surjective q (b : PolyQuot q)
    rw [hemb_mk b r hr, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [polyGcdMod_mkQ, ← hhf_eq, polyGcd_mul_left hh]
    have hr1 : polyGcd r q = 1 := by
      rw [← polyGcdMod_mkQ, hr, polyGcdMod_eq_one_iff_isUnit hq_mon.ne_zero]; exact b.isUnit
    rw [hr1, mul_one]
  · intro b₁ _ b₂ _ heq
    obtain ⟨r₁, hr₁⟩ := mkQ_surjective q (b₁ : PolyQuot q)
    obtain ⟨r₂, hr₂⟩ := mkQ_surjective q (b₂ : PolyQuot q)
    rw [hemb_mk b₁ r₁ hr₁, hemb_mk b₂ r₂ hr₂, mkQ_eq_iff, ← mul_sub, ← hhf_eq] at heq
    exact Units.ext (by
      rw [← hr₁, ← hr₂, mkQ_eq_iff]; exact (mul_dvd_mul_iff_left hh.ne_zero).mp heq)
  · intro a ha; rw [Finset.mem_filter] at ha
    obtain ⟨r, rfl⟩ := mkQ_surjective f a; rw [polyGcdMod_mkQ] at ha
    obtain ⟨b, rfl⟩ := (ha.2 ▸ polyGcd_dvd_left r f : h ∣ r)
    have hbu : IsUnit (mkQ q b) := by
      rw [← polyGcdMod_eq_one_iff_isUnit hq_mon.ne_zero, polyGcdMod_mkQ]
      exact mul_left_cancel₀ hh.ne_zero (by rw [← polyGcd_mul_left hh, hhf_eq, ha.2, mul_one])
    exact ⟨hbu.unit, Finset.mem_univ _, hemb_mk hbu.unit b rfl⟩
  · intro b _; obtain ⟨r, hr⟩ := mkQ_surjective q (b : PolyQuot q)
    rw [hemb_mk b r hr, ← hr, ← map_mul, inducedFunctional_mkQ, hfq_eq, ← map_mul]
    congr 5; ring

/-- Theorem 6.17 (`thm:integer_eigens`): Explicit Ramanujan-sum factorization of the characteristic
polynomial of the gcd-graph `gcdGraph f D`. -/
theorem charpoly_adjMatrix_gcdGraph {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {f : K[X]} (hf : f.Monic)
    (D : Finset K[X]) (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    {φ : PolyQuot f →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (gcdGraph f (D : Set K[X])).Adj] :
    ((gcdGraph f (D : Set K[X])).adjMatrix ℂ).charpoly =
      ∏ g : PolyQuot f, (Polynomial.X - Polynomial.C
        (∑ d ∈ D.attach, polyRamanujanSum p ζ (f / d.1)
          (inducedFunctional
            (⟨d.1, by
              have hd := mem_properMonicDivisors.mp (hD d.1 d.2)
              rw [mul_comm, mul_div_eq_of_dvd hd.1.ne_zero hd.2.1]⟩ : f / d.1 ∣ f) φ)
          (polyQuotRep f g))) := by
  classical
  let S : Finset (PolyQuot f) := Finset.univ.filter (fun u : PolyQuot f => polyGcdMod f u ∈ D)
  have hS_set : (S : Set (PolyQuot f)) = gcdGenSet f (D : Set K[X]) := by
    ext u; simp [S, mem_gcdGenSet]
  have hS_symm : ∀ x ∈ S, -x ∈ S := fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, polyGcdMod_neg] at hx ⊢; exact hx
  have hS_zero : (0 : PolyQuot f) ∉ S := fun h0 => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, polyGcdMod_zero hf] at h0
    exact (mem_properMonicDivisors.mp (hD f h0)).2.2 rfl
  have hadj_eq : (gcdGraph f (D : Set K[X])).adjMatrix ℂ =
      (SimpleGraph.circulantGraph (S : Set (PolyQuot f))).adjMatrix ℂ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply, gcdGraph_def, hS_set]
  rw [hadj_eq, charpoly_adjMatrix_circulantGraph p hf S hS_symm hS_zero hφ hζ]
  refine Finset.prod_congr rfl fun g _ => ?_; congr 2
  have hpart : ∑ s ∈ S, ζ ^ (Algebra.trace (ZMod p) K (φ (g * s))).val =
      ∑ d ∈ D, ∑ a ∈ Finset.univ.filter (fun a : PolyQuot f => polyGcdMod f a = d),
        ζ ^ (Algebra.trace (ZMod p) K (φ (a * mkQ f (polyQuotRep f g)))).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := polyGcdMod f) (t := D) (s := S)
      (fun u hu => (Finset.mem_filter.mp hu).2)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [show Finset.filter (fun u => polyGcdMod f u = d) S =
        Finset.filter (fun a => polyGcdMod f a = d) Finset.univ by
      ext a; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩]
    exact Finset.sum_congr rfl fun a _ => by rw [mkQ_polyQuotRep, mul_comm]
  rw [hpart, ← Finset.sum_attach D]
  exact Finset.sum_congr rfl fun d _ =>
    let hd := mem_properMonicDivisors.mp (hD d.1 d.2)
    sum_polyGcdMod_eq_ramanujanSum p hf hd.1 hd.2.1 φ ζ (polyQuotRep f g)

/-- Theorem 6.17 (`thm:integer_eigens`): Every polynomial gcd-graph `gcdGraph f D` over a finite
field has an integral spectrum. -/
theorem gcdGraph_isIntegral {K : Type*} [Field K] [Finite K] {f : K[X]} (hf : f.Monic)
    (D : Set K[X]) (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (gcdGraph f D).Adj] :
    (gcdGraph f D).IsIntegral := by
  classical
  let p : ℕ := ringChar K; have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp_ne⟩
  have _ : CharP K p := ringChar.charP K; let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp_ne
  have hD_fin : D.Finite := (Set.finite_range (polyGcdMod f)).subset fun d hd => by
    have hdm := mem_properMonicDivisors.mp (hD d hd)
    exact ⟨mkQ f d, by rw [polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hdm.1 hdm.2.1]⟩
  let Df : Finset K[X] := hD_fin.toFinset
  have hDf_prop : ∀ d ∈ Df, d ∈ properMonicDivisors f :=
    fun d hd => hD d (hD_fin.mem_toFinset.mp hd)
  let k : PolyQuot f → ℤ := fun g =>
    ∑ d ∈ Df, polyMoebius (f / d / polyGcd (polyQuotRep f g) (f / d)) *
      ((polyTotient (f / d) / polyTotient (f / d / polyGcd (polyQuotRep f g) (f / d)) : ℕ) : ℤ)
  refine isIntegral_of_charpoly_complex_eq_prod_int (gcdGraph f D) k ?_
  rw [show (gcdGraph f D).adjMatrix ℂ = (gcdGraph f (Df : Set K[X])).adjMatrix ℂ by
    ext u v; simp [SimpleGraph.adjMatrix_apply, Df],
    charpoly_adjMatrix_gcdGraph p hf Df hDf_prop (topCoeffFunctional_nonDegenerate hf) hζ]
  refine Finset.prod_congr rfl fun g _ => ?_; congr 2
  simp only [k, Int.cast_sum, Int.cast_mul, Int.cast_natCast]; rw [← Finset.sum_attach Df]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd := mem_properMonicDivisors.mp (hDf_prop d.1 d.2)
  have hq_mon : (f / d.1).Monic := monic_div_of_dvd hf hd.1 hd.2.1
  have hdiv : f / d.1 ∣ f := ⟨d.1, by rw [mul_comm, mul_div_eq_of_dvd hd.1.ne_zero hd.2.1]⟩
  exact polyRamanujanSum_eq_moebius_mul_totient p hq_mon (polyQuotRep f g)
    (inducedFunctional_nonDegenerate hf hq_mon hdiv (topCoeffFunctional_nonDegenerate hf)) hζ

private lemma units_card_dvd_card_of_smul_invariant {p : ℕ} [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module (ZMod p) A] (T : Finset A) (hT0 : (0 : A) ∉ T)
    (hTinv : ∀ k : (ZMod p)ˣ, ∀ s ∈ T, (k : ZMod p) • s ∈ T) :
    (p - 1) ∣ T.card := by
  classical
  suffices ∀ (n : ℕ) (U : Finset A), U.card ≤ n → (0 : A) ∉ U →
      (∀ k : (ZMod p)ˣ, ∀ x ∈ U, (k : ZMod p) • x ∈ U) → (p - 1) ∣ U.card from
    this T.card T le_rfl hT0 hTinv
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hUcard hU0 hUinv
    by_cases hUe : U = ∅
    · simp [hUe]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
      have hx0 : x ≠ 0 := fun h => hU0 (h ▸ hx)
      let orb : Finset A := Finset.univ.image (fun k : (ZMod p)ˣ => (k : ZMod p) • x)
      have horb_sub : orb ⊆ U := fun y hy => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hUinv k x hx
      have horb_card : orb.card = p - 1 := by
        rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_units, ZMod.card]
        intro k₁ k₂ heq; dsimp only at heq
        have hsub : ((k₁ : ZMod p) - (k₂ : ZMod p)) • x = 0 := by rw [sub_smul, heq, sub_self]
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0))
      have hp2 := (Fact.out : p.Prime).two_le
      have hU'_card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hU'_inv : ∀ k : (ZMod p)ˣ, ∀ y ∈ U \ orb, (k : ZMod p) • y ∈ U \ orb := fun k y hy => by
        rw [Finset.mem_sdiff] at hy ⊢; refine ⟨hUinv k y hy.1, fun hmem => hy.2 ?_⟩
        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨k⁻¹ * k', Finset.mem_univ _, ?_⟩
        have hkk : ((k⁻¹ : (ZMod p)ˣ) : ZMod p) * (k : ZMod p) = 1 := by exact_mod_cast k.inv_mul
        have h1 := congrArg (fun z : A => ((k⁻¹ : (ZMod p)ˣ) : ZMod p) • z) hk'
        rw [smul_smul, smul_smul, hkk, one_smul] at h1; rwa [Units.val_mul]
      rw [← hU'_card, horb_card]
      exact dvd_add (ih (U \ orb).card (by omega) (U \ orb) le_rfl
        (fun h => hU0 (Finset.mem_sdiff.mp h).1) hU'_inv) dvd_rfl

/-- Proposition 6.19 (`prop:integral`): If `S ⊆ PolyQuot f` is symmetric, does not contain `0`,
and is invariant under scalar multiplication by `(ZMod p)ˣ`, then `SimpleGraph.circulantGraph S`
is an integral graph. -/
theorem circulantGraph_isIntegral_of_fp_units_smul {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {f : K[X]} (hf : f.Monic)
    (S : Set (PolyQuot f)) (hS_symm : ∀ x ∈ S, -x ∈ S) (hS_zero : (0 : PolyQuot f) ∉ S)
    (hS_units : ∀ k : (ZMod p)ˣ, ∀ s ∈ S, (k : ZMod p) • s ∈ S)
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (SimpleGraph.circulantGraph S).Adj] :
    (SimpleGraph.circulantGraph S).IsIntegral := by
  classical
  let Sf : Finset (PolyQuot f) := S.toFinset
  have hSf_symm : ∀ x ∈ Sf, -x ∈ Sf := fun x hx =>
    Set.mem_toFinset.mpr (hS_symm x (Set.mem_toFinset.mp hx))
  have hSf_zero : (0 : PolyQuot f) ∉ Sf := fun h => hS_zero (Set.mem_toFinset.mp h)
  have hSf_units : ∀ k : (ZMod p)ˣ, ∀ s ∈ Sf, (k : ZMod p) • s ∈ Sf := fun k s hs =>
    Set.mem_toFinset.mpr (hS_units k s (Set.mem_toFinset.mp hs))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  let φ : PolyQuot f →ₗ[K] K := topCoeffFunctional f
  have hφ : IsNonDegenerateLinearFunctional φ := topCoeffFunctional_nonDegenerate hf
  have heig_int : ∀ g : PolyQuot f,
      ∃ z : ℤ, ∑ s ∈ Sf, ζ ^ (Algebra.trace (ZMod p) K (φ (g * s))).val = (z : ℂ) := fun g => by
    let ψ : PolyQuot f → ZMod p := fun s => Algebra.trace (ZMod p) K (φ (g * s))
    have hψ_smul : ∀ (k : (ZMod p)ˣ) (s : PolyQuot f),
        ψ ((k : ZMod p) • s) = (k : ZMod p) * ψ s := fun k s => by
      dsimp only [ψ]
      rw [mul_smul_comm, show φ ((k : ZMod p) • (g * s)) = (k : ZMod p) • φ (g * s) from
        (φ.restrictScalars (ZMod p)).map_smul _ _, map_smul, smul_eq_mul]
    have hunit_sum : ∀ c : ZMod p,
        ∑ k : (ZMod p)ˣ, ζ ^ ((k : ZMod p) * c).val = if c = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
      intro c; split_ifs with hc
      · subst hc; simp [Fintype.card_units, ZMod.card]
      · have htot : ∑ x : ZMod p, ζ ^ (x * c).val = 0 := by
          have hne : zmodAddChar ζ hζ c ≠ 1 := fun h1 => hc <|
            (zmodAddCharEquiv ζ hζ).injective <| by
              rw [zmodAddCharEquiv_apply, zmodAddCharEquiv_apply, h1, zmodAddChar_zero]
          simpa [zmodAddChar_apply, mul_comm] using sum_addChar_eq_zero_of_ne_one _ hne
        have hsplit : ∑ x : ZMod p, ζ ^ (x * c).val =
            (∑ k : (ZMod p)ˣ, ζ ^ ((k : ZMod p) * c).val) + 1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod p => x ≠ 0)]
          congr 1
          · exact Finset.sum_bij
              (fun x h => (isUnit_iff_ne_zero.mpr (Finset.mem_filter.mp h).2).unit)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => congrArg Units.val heq)
              (fun k _ => ⟨(k : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.ne_zero⟩,
                by ext; simp⟩) (fun _ _ => by simp)
          · rw [show Finset.univ.filter (fun x : ZMod p => ¬ x ≠ 0) = {0} by ext x; simp,
              Finset.sum_singleton]; simp
        linear_combination htot - hsplit
    have hmul_sum : ((p - 1 : ℕ) : ℂ) * ∑ s ∈ Sf, ζ ^ (ψ s).val =
        ∑ s ∈ Sf, if ψ s = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
      calc ((p - 1 : ℕ) : ℂ) * ∑ s ∈ Sf, ζ ^ (ψ s).val
          = ∑ k : (ZMod p)ˣ, ∑ s ∈ Sf, ζ ^ (ψ s).val := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, ZMod.card, nsmul_eq_mul]
        _ = ∑ k : (ZMod p)ˣ, ∑ s ∈ Sf, ζ ^ (ψ ((k : ZMod p) • s)).val := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have h1 : (k : ZMod p) * ↑k⁻¹ = 1 := by exact_mod_cast k.mul_inv
              have h2 : (↑k⁻¹ : ZMod p) * k = 1 := by exact_mod_cast k.inv_mul
              exact Finset.sum_bij (fun s _ => ((k⁻¹ : (ZMod p)ˣ) : ZMod p) • s)
                (fun s hs => hSf_units k⁻¹ s hs)
                (fun _ _ _ _ heq => by
                  have h' := congrArg (fun z => (k : ZMod p) • z) heq
                  rwa [smul_smul, smul_smul, h1, one_smul, one_smul] at h')
                (fun s hs => ⟨(k : ZMod p) • s, hSf_units k s hs, by
                  rw [smul_smul, h2, one_smul]⟩)
                (fun _ _ => by congr 2; rw [smul_smul, h1, one_smul])
        _ = ∑ s ∈ Sf, ∑ k : (ZMod p)ˣ, ζ ^ ((k : ZMod p) * ψ s).val := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by rw [hψ_smul]
        _ = ∑ s ∈ Sf, if ψ s = 0 then ((p - 1 : ℕ) : ℂ) else -1 :=
              Finset.sum_congr rfl fun s _ => hunit_sum (ψ s)
    let A := Sf.filter (fun s => ψ s = 0); let B := Sf.filter (fun s => ψ s ≠ 0)
    obtain ⟨m, hm⟩ := units_card_dvd_card_of_smul_invariant B
      (fun h => hSf_zero (Finset.mem_filter.mp h).1) (fun k s hs => by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hSf_units k s hs.1, by rw [hψ_smul]; exact mul_ne_zero k.ne_zero hs.2⟩)
    have hsum_ite : ∑ s ∈ Sf, (if ψ s = 0 then ((p - 1 : ℕ) : ℂ) else -1) =
        ((p - 1 : ℕ) : ℂ) * ((A.card : ℤ) - (m : ℤ) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sf (fun s => ψ s = 0)]
      have h1 : ∑ s ∈ A, (if ψ s = 0 then ((p - 1 : ℕ) : ℂ) else -1) =
          (A.card : ℂ) * ((p - 1 : ℕ) : ℂ) := by
        rw [Finset.sum_congr rfl (fun s hs => ite_eq_left_iff.mpr fun h =>
          absurd (Finset.mem_filter.mp hs).2 h), Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ s ∈ B, (if ψ s = 0 then ((p - 1 : ℕ) : ℂ) else -1) = -(B.card : ℂ) := by
        rw [Finset.sum_congr rfl (fun s hs => ite_eq_right_iff.mpr fun h =>
          absurd h (Finset.mem_filter.mp hs).2), Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      change (∑ s ∈ A, _) + (∑ s ∈ B, _) = _; rw [h1, h2, hm]; push_cast; ring
    have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
      have hp2 := (Fact.out : p.Prime).two_le; exact_mod_cast (show p - 1 ≠ 0 by omega)
    refine ⟨(A.card : ℤ) - (m : ℤ), mul_left_cancel₀ hp1_ne ?_⟩
    rw [hmul_sum, hsum_ite]; push_cast; rfl
  choose k hk using heig_int
  refine isIntegral_of_charpoly_complex_eq_prod_int (SimpleGraph.circulantGraph S) k ?_
  rw [show (SimpleGraph.circulantGraph S).adjMatrix ℂ =
    (SimpleGraph.circulantGraph (Sf : Set (PolyQuot f))).adjMatrix ℂ by
      ext u v; simp [SimpleGraph.adjMatrix_apply, Sf],
    charpoly_adjMatrix_circulantGraph p hf Sf hSf_symm hSf_zero hφ hζ]
  exact Finset.prod_congr rfl fun g _ => by rw [hk g]

/-- Remark 6.20 (general subspace construction): Over any finite field `K` of prime characteristic
`p` and any nontrivial proper `ZMod p`-subspace `V` of `PolyQuot (X : K[X]) ≅ K`, the generating
set `S = (V : Set _) \ {0}` is symmetric with `0 ∉ S`, and `SimpleGraph.circulantGraph S` has an
integral spectrum yet is not equal to `gcdGraph (X : K[X]) D` for any `D`. -/
theorem subspace_circulantGraph_integral_not_gcdGraph {K : Type*} [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (V : Submodule (ZMod p) (PolyQuot (X : K[X]))) (hVbot : V ≠ ⊥) (hVtop : V ≠ ⊤)
    [Fintype (PolyQuot (X : K[X]))] [DecidableEq (PolyQuot (X : K[X]))] :
    let S : Set (PolyQuot (X : K[X])) := (V : Set (PolyQuot (X : K[X]))) \ {0}
    (∀ x ∈ S, -x ∈ S) ∧ (0 : PolyQuot (X : K[X])) ∉ S ∧
      (∀ [DecidableRel (SimpleGraph.circulantGraph S).Adj],
        (SimpleGraph.circulantGraph S).IsIntegral) ∧
      ∀ D : Set K[X], SimpleGraph.circulantGraph S ≠ gcdGraph (X : K[X]) D := by
  dsimp only
  set S : Set (PolyQuot (X : K[X])) := (V : Set (PolyQuot (X : K[X]))) \ {0}
  have hS_symm : ∀ x ∈ S, -x ∈ S := fun x ⟨hxV, hx0⟩ =>
    ⟨V.neg_mem hxV, fun hneg => hx0 (neg_eq_zero.mp hneg)⟩
  have hS_zero : (0 : PolyQuot (X : K[X])) ∉ S := fun h => h.2 rfl
  have hS_units : ∀ k : (ZMod p)ˣ, ∀ s ∈ S, (k : ZMod p) • s ∈ S := fun k s ⟨hsV, hs0⟩ =>
    ⟨V.smul_mem (k : ZMod p) hsV, fun hks => hs0 <| by
      have h1 : ((k⁻¹ : (ZMod p)ˣ) : ZMod p) • ((k : ZMod p) • s) = 0 := by rw [hks, smul_zero]
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1⟩
  have hunit_of_ne_zero : ∀ u : PolyQuot (X : K[X]), u ≠ 0 → IsUnit u := by
    intro u hu0
    obtain ⟨q, rfl⟩ := mkQ_surjective (X : K[X]) u
    have hndvd : ¬ (X : K[X]) ∣ q := fun hd => hu0 (mkQ_eq_zero_iff.mpr hd)
    have heval : q.eval 0 ≠ 0 := fun h0 => hndvd (Polynomial.X_dvd_iff.mpr (by
      rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0))
    have hmod : mkQ (X : K[X]) q = mkQ (X : K[X]) (C (q.eval 0)) := by
      rw [mkQ_eq_iff, Polynomial.X_dvd_iff]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [hmod]
    exact isUnit_iff_exists_inv.mpr ⟨mkQ (X : K[X]) (C (q.eval 0)⁻¹), by
      rw [← map_mul, ← map_mul, ← map_one (mkQ (X : K[X]))]; simp [heval]⟩
  refine ⟨hS_symm, hS_zero, ?_, fun D hEq => ?_⟩
  · intro _
    exact circulantGraph_isIntegral_of_fp_units_smul p Polynomial.monic_X S
      hS_symm hS_zero hS_units
  · obtain ⟨v, hvV, hv0⟩ : ∃ v : PolyQuot (X : K[X]), v ∈ V ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hVbot (eq_bot_iff.mpr fun x hx => by simp [h x hx])
    have hvS : v ∈ S := ⟨hvV, Set.notMem_singleton_iff.mpr hv0⟩
    have hadj_v : (SimpleGraph.circulantGraph S).Adj v 0 :=
      ⟨hv0, Or.inl (by simpa using hvS)⟩
    rw [hEq, gcdGraph_adj, sub_zero] at hadj_v
    have h1D : (1 : K[X]) ∈ D := by
      have hmem := hadj_v.2
      rwa [(polyGcdMod_eq_one_iff_isUnit Polynomial.X_ne_zero v).mpr (hunit_of_ne_zero v hv0)]
        at hmem
    obtain ⟨w, hwV⟩ : ∃ w : PolyQuot (X : K[X]), w ∉ V := by
      by_contra h
      push Not at h
      exact hVtop (eq_top_iff.mpr fun x _ => h x)
    have hw0 : w ≠ 0 := fun h0 => hwV (h0 ▸ V.zero_mem)
    have hadj_w : (gcdGraph (X : K[X]) D).Adj w 0 := by
      rw [gcdGraph_adj, sub_zero,
        (polyGcdMod_eq_one_iff_isUnit Polynomial.X_ne_zero w).mpr (hunit_of_ne_zero w hw0)]
      exact ⟨hw0, h1D⟩
    rw [← hEq] at hadj_w
    rcases hadj_w.2 with hwS | hnegwS
    · exact hwV (by simpa using hwS.1)
    · have hnegV : -w ∈ V := by simpa using hnegwS.1
      exact hwV (neg_neg w ▸ V.neg_mem hnegV)

/-- Remark 6.20: Over any non-prime finite field `K` (`Fintype.card K ≠ ringChar K`) with `f = X`,
there exists a symmetric generating set `S ⊆ PolyQuot X` with `0 ∉ S` whose circulant graph is
integral yet is not a gcd-graph `gcdGraph X D` for any `D`. -/
theorem exists_integral_not_gcdGraph {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K ≠ ringChar K) [Fintype (PolyQuot (X : K[X]))]
    [DecidableEq (PolyQuot (X : K[X]))] :
    ∃ (S : Set (PolyQuot (X : K[X]))), (∀ x ∈ S, -x ∈ S) ∧ (0 : PolyQuot (X : K[X])) ∉ S ∧
      (∀ [DecidableRel (SimpleGraph.circulantGraph S).Adj],
        (SimpleGraph.circulantGraph S).IsIntegral) ∧
      ∀ D : Set K[X], SimpleGraph.circulantGraph S ≠ gcdGraph (X : K[X]) D := by
  classical
  set p := ringChar K
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP K p := ringChar.charP K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let V : Submodule (ZMod p) (PolyQuot (X : K[X])) := Submodule.span (ZMod p) {1}
  have h1_ne_0 : (1 : PolyQuot (X : K[X])) ≠ 0 := fun h0 => by
    rw [← map_one (mkQ (X : K[X])), mkQ_eq_zero_iff] at h0
    have hdeg := Polynomial.natDegree_le_of_dvd h0 one_ne_zero; simp at hdeg
  have hVbot : V ≠ ⊥ := fun hbot => by
    have h1 : (1 : PolyQuot (X : K[X])) ∈ (⊥ : Submodule (ZMod p) (PolyQuot (X : K[X]))) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    exact h1_ne_0 (by simpa using h1)
  have hVtop : V ≠ ⊤ := by
    intro htop
    let φ : ZMod p → PolyQuot (X : K[X]) := fun c => c • (1 : PolyQuot (X : K[X]))
    have hsurj : Function.Surjective φ := fun u => by
      have hu : u ∈ V := htop ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨c, rfl⟩
    have hle : Fintype.card (PolyQuot (X : K[X])) ≤ Fintype.card (ZMod p) :=
      Fintype.card_le_of_surjective φ hsurj
    have hcardQ : Fintype.card (PolyQuot (X : K[X])) = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, natCard_polyQuot Polynomial.X_ne_zero,
        Polynomial.natDegree_X, pow_one]
    have hdiv : p ∣ Fintype.card K := by
      have hord : addOrderOf (1 : K) = p :=
        (addOrderOf_eq_iff (Nat.pos_of_ne_zero hp_ne)).mpr
          ⟨by rw [nsmul_eq_mul, mul_one, CharP.cast_eq_zero_iff K p], fun m hlt hpos h0 =>
            Nat.not_lt.mpr (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff K p m).mp
              (by simpa using h0))) hlt⟩
      rw [← hord]; exact addOrderOf_dvd_card
    have hple : p ≤ Fintype.card K := Nat.le_of_dvd Fintype.card_pos hdiv
    rw [hcardQ, ZMod.card] at hle
    exact hcard (le_antisymm hle hple)
  exact ⟨(V : Set (PolyQuot (X : K[X]))) \ {0},
    subspace_circulantGraph_integral_not_gcdGraph p V hVbot hVtop⟩

end CirculantSpectrum

section Examples

/-- Example 6.18 (first example): Over `ZMod 3`, with `f = X * (X + 1)` and `D = {X, X + 1}`,
the characteristic polynomial of `(gcdGraph f D).adjMatrix ℂ` is
`(X - 4) * (X - 1) ^ 4 * (X + 2) ^ 4`. -/
theorem charpoly_example_one (f : (ZMod 3)[X]) (hf : f = X * (X + 1))
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (gcdGraph f {X, X + 1}).Adj] :
    ((gcdGraph f {X, X + 1}).adjMatrix ℂ).charpoly =
      (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1) ^ 4 *
        (Polynomial.X + Polynomial.C 2) ^ 4 := by
  have hX_mon : (X : (ZMod 3)[X]).Monic := monic_X
  have hX1_mon : (X + 1 : (ZMod 3)[X]).Monic := monic_X_add_C 1
  have hf_mon : f.Monic := hf ▸ hX_mon.mul hX1_mon
  have hcop : IsCoprime (X : (ZMod 3)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hX_dvd : ∀ p : (ZMod 3)[X], X ∣ p ↔ p.eval 0 = 0 := fun p => by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have hX1_dvd : ∀ p : (ZMod 3)[X], (X + 1) ∣ p ↔ p.eval 2 = 0 := fun p => by
    rw [show (X : (ZMod 3)[X]) + 1 = X - C 2 by
      rw [sub_eq_add_neg, ← map_neg, show (-2 : ZMod 3) = 1 by decide, map_one],
      dvd_iff_isRoot, IsRoot]
  have hf_dvd : ∀ p : (ZMod 3)[X], f ∣ p ↔ p.eval 0 = 0 ∧ p.eval 2 = 0 := fun p => by
    rw [hf, ← hX_dvd, ← hX1_dvd]
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
  let evQ : PolyQuot f →+* ZMod 3 × ZMod 3 :=
    Ideal.Quotient.lift (Ideal.span ({f} : Set (ZMod 3)[X]))
      (RingHom.prod (evalRingHom 0) (evalRingHom 2)) fun p hp => by
        rw [Ideal.mem_span_singleton, hf_dvd] at hp; exact Prod.ext hp.1 hp.2
  have hev_mk : ∀ p, evQ (mkQ f p) = (p.eval 0, p.eval 2) := fun _ => by rw [mkQ_def]; rfl
  let ev : PolyQuot f ≃+* ZMod 3 × ZMod 3 := RingEquiv.ofBijective evQ ⟨by
    intro x y h; obtain ⟨p, rfl⟩ := mkQ_surjective f x; obtain ⟨q, rfl⟩ := mkQ_surjective f y
    rw [hev_mk, hev_mk, Prod.mk.injEq] at h; rw [mkQ_eq_iff, hf_dvd]; simp [h.1, h.2], by
    rintro ⟨a, b⟩; refine ⟨mkQ f (C a + C (2 * (b - a)) * X), ?_⟩
    rw [hev_mk]; refine Prod.ext (by simp) ?_
    simp only [eval_add, eval_C, eval_mul, eval_X]
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    linear_combination (b - a) * h22⟩
  have hev_eq : ∀ p, ev (mkQ f p) = (p.eval 0, p.eval 2) := hev_mk
  let φ : PolyQuot f →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun u => (ev u).1 + (ev u).2
      map_add' := fun u v => by simp [map_add]; ring
      map_smul' := fun c u => by
        obtain ⟨p, rfl⟩ := mkQ_surjective f u
        have hsm : c • mkQ f p = mkQ f (C c * p) := by
          rw [mkQ_def, ← Polynomial.smul_eq_C_mul]
          exact (map_smul (Ideal.Quotient.mkₐ (ZMod 3) (Ideal.span ({f} : Set (ZMod 3)[X])))
            c p).symm
        change (ev (c • mkQ f p)).1 + (ev (c • mkQ f p)).2 =
          c * ((ev (mkQ f p)).1 + (ev (mkQ f p)).2)
        rw [hsm, hev_eq, hev_eq]; simp; ring }
  have hφ_nd : IsNonDegenerateLinearFunctional φ := by
    rw [isNonDegenerate_iff_forall_mul]; intro a ha
    refine ev.injective (by
      rw [map_zero]
      exact Prod.ext (by simpa [φ, map_mul] using ha (ev.symm (1, 0)))
        (by simpa [φ, map_mul] using ha (ev.symm (0, 1))))
  have hf_deg : f.natDegree = 2 := by rw [hf, hX_mon.natDegree_mul' hX1_mon.ne_zero]; simp
  have hS_iff : ∀ u : PolyQuot f, u ∈ gcdGenSet f ({X, X + 1} : Set (ZMod 3)[X]) ↔
      ((ev u).1 = 0 ∧ (ev u).2 ≠ 0) ∨ ((ev u).1 ≠ 0 ∧ (ev u).2 = 0) := fun u => by
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ, Set.mem_insert_iff, Set.mem_singleton_iff, hev_eq]
    have hX1_irr : Irreducible (X + 1 : (ZMod 3)[X]) := Polynomial.irreducible_of_degree_eq_one
      (by rw [show (X + 1 : (ZMod 3)[X]) = X + C 1 by simp, Polynomial.degree_X_add_C])
    have hX_eq : polyGcd p f = X ↔ p.eval 0 = 0 ∧ p.eval 2 ≠ 0 := by
      simp only [Ne, ← hX_dvd, ← hX1_dvd]; constructor
      · intro h; refine ⟨h ▸ polyGcd_dvd_left p f, fun h1 => ?_⟩
        have hdeg := Polynomial.natDegree_le_of_dvd (h ▸ dvd_polyGcd
          (hf ▸ hcop.mul_dvd (h ▸ polyGcd_dvd_left p f) h1) dvd_rfl) Polynomial.X_ne_zero
        simp [hf_deg] at hdeg
      · rintro ⟨⟨q, rfl⟩, h2⟩
        rw [hf, polyGcd_mul_left hX_mon, (polyGcd_eq_one_iff_isCoprime hX1_mon.ne_zero).mpr
          (isCoprime_comm.mp (hX1_irr.coprime_iff_not_dvd.mpr
            fun hq => h2 (dvd_mul_of_dvd_right hq X))), mul_one]
    have hX1_eq : polyGcd p f = X + 1 ↔ p.eval 0 ≠ 0 ∧ p.eval 2 = 0 := by
      simp only [Ne, ← hX_dvd, ← hX1_dvd]; constructor
      · intro h; refine ⟨fun h0 => ?_, h ▸ polyGcd_dvd_left p f⟩
        have hdeg := Polynomial.natDegree_le_of_dvd (h ▸ dvd_polyGcd
          (hf ▸ hcop.mul_dvd h0 (h ▸ polyGcd_dvd_left p f)) dvd_rfl) hX1_mon.ne_zero
        simp [hf_deg] at hdeg
      · rintro ⟨h1, ⟨q, rfl⟩⟩
        rw [show f = (X + 1) * X by rw [hf]; ring, polyGcd_mul_left hX1_mon,
          (polyGcd_eq_one_iff_isCoprime hX_mon.ne_zero).mpr
            (isCoprime_comm.mp (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr
              fun hq => h1 (dvd_mul_of_dvd_right hq (X + 1)))), mul_one]
    rw [hX_eq, hX1_eq]
  let Sf : Finset (PolyQuot f) :=
    ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)).map ev.symm.toEquiv.toEmbedding
  have hSf_eq : (Sf : Set (PolyQuot f)) = gcdGenSet f ({X, X + 1} : Set (ZMod 3)[X]) := by
    have hpair : ∀ p : ZMod 3 × ZMod 3,
        p ∈ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)) ↔
          (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.1 ≠ 0 ∧ p.2 = 0) := by decide
    ext u; rw [Finset.mem_coe, Finset.mem_map, hS_iff]
    exact ⟨fun ⟨p, hp, hpu⟩ => hpu ▸ (by
      rw [show ev (ev.symm.toEquiv.toEmbedding p) = p from ev.apply_symm_apply p]
      exact (hpair p).mp hp), fun h => ⟨ev u, (hpair (ev u)).mpr h, ev.symm_apply_apply u⟩⟩
  have hSf_symm : ∀ x ∈ Sf, -x ∈ Sf := fun x hx => by
    rw [← Finset.mem_coe, hSf_eq] at hx ⊢; rwa [neg_mem_gcdGenSet_iff]
  have hSf_zero : (0 : PolyQuot f) ∉ Sf := fun h0 => by
    rw [← Finset.mem_coe, hSf_eq, hS_iff, map_zero] at h0; simp at h0
  have hZ3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := (by decide); have h20 : (2 : ZMod 3) ≠ 0 := (by decide)
  have h21v : (2 * (1 : ZMod 3)).val = 2 := (by decide)
  have h22v : (2 * (2 : ZMod 3)).val = 1 := (by decide)
  classical
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hζ_sum : ζ + ζ ^ 2 = -1 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ.pow_eq_one
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  have hsum3 : ∀ x : ZMod 3, ζ ^ x.val + ζ ^ (2 * x).val = if x = 0 then 2 else -1 := fun x => by
    have hx3 : x ∈ ({0, 1, 2} : Finset (ZMod 3)) := hZ3 ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3; rcases hx3 with rfl | rfl | rfl
    · simp only [ite_true, mul_zero, show (0 : ZMod 3).val = 0 from rfl, pow_zero]; norm_num
    · simp only [h10, ite_false, show (1 : ZMod 3).val = 1 from rfl, h21v, pow_one]; exact hζ_sum
    · simp only [h20, ite_false, show (2 : ZMod 3).val = 2 from rfl, h22v, pow_one]
      linear_combination hζ_sum
  rw [show (gcdGraph f {X, X + 1}).adjMatrix ℂ =
      (SimpleGraph.circulantGraph (Sf : Set (PolyQuot f))).adjMatrix ℂ by
      ext u v; simp [SimpleGraph.adjMatrix_apply, gcdGraph_def, hSf_eq],
    charpoly_adjMatrix_circulantGraph 3 hf_mon Sf hSf_symm hSf_zero hφ_nd hζ,
    Fintype.prod_equiv ev.toEquiv _ (fun p : ZMod 3 × ZMod 3 =>
      Polynomial.X - Polynomial.C ((if p.2 = 0 then (2 : ℂ) else -1) +
        (if p.1 = 0 then (2 : ℂ) else -1))) fun g => by
      congr 2; rw [Finset.sum_map]
      simp only [Algebra.trace_self, LinearMap.id_apply, RingEquiv.toEquiv_eq_coe,
        Equiv.coe_toEmbedding, EquivLike.coe_coe, φ, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
        RingEquiv.apply_symm_apply]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Prod.fst_mul, Prod.snd_mul, mul_zero, mul_one, zero_add, add_zero,
        mul_comm _ (2 : ZMod 3), ← hsum3]; ring, Fintype.prod_prod_type]
  simp_rw [hZ3, Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_singleton]
  simp only [ite_true, h10, h20, ite_false, map_add, map_neg, map_one,
    Polynomial.C_ofNat]; ring

/-- Example 6.18 (second example): Over `ZMod 2`, with `f = X ^ 2 * (X + 1)` and `D = {X, X + 1}`,
the characteristic polynomial of `(gcdGraph f D).adjMatrix ℂ` is
`(X - 3) * (X + 3) * (X - 1) ^ 3 * (X + 1) ^ 3`. -/
theorem charpoly_example_two (f : (ZMod 2)[X]) (hf : f = X ^ 2 * (X + 1))
    [Fintype (PolyQuot f)] [DecidableEq (PolyQuot f)]
    [DecidableRel (gcdGraph f {X, X + 1}).Adj] :
    ((gcdGraph f {X, X + 1}).adjMatrix ℂ).charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 3) *
        (Polynomial.X - Polynomial.C 1) ^ 3 * (Polynomial.X + Polynomial.C 1) ^ 3 := by
  have hX_mon : (X : (ZMod 2)[X]).Monic := Polynomial.monic_X
  have hX1_mon : (X + 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_add_C 1
  have hf_mon : f.Monic := hf ▸ (hX_mon.pow 2).mul hX1_mon
  have hcop1 : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hX_dvd : ∀ p : (ZMod 2)[X], X ∣ p ↔ p.coeff 0 = 0 := fun _ => Polynomial.X_dvd_iff
  have hX2_dvd : ∀ p : (ZMod 2)[X], X ^ 2 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := fun p => by
    rw [Polynomial.X_pow_dvd_iff]
    exact ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩,
      fun ⟨h0, h1⟩ d hd => by interval_cases d <;> assumption⟩
  have hX1_dvd : ∀ p : (ZMod 2)[X], (X + 1) ∣ p ↔ p.eval 1 = 0 := fun p => by
    rw [show (X : (ZMod 2)[X]) + 1 = X - C 1 by
      rw [sub_eq_add_neg, ← map_neg, show (-1 : ZMod 2) = 1 by decide, map_one],
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  have hf_dvd : ∀ p : (ZMod 2)[X],
      f ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.eval 1 = 0 := fun p => by
    rw [hf, ← hX1_dvd]
    exact ⟨fun h => ⟨((hX2_dvd p).mp (dvd_trans (dvd_mul_right _ _) h)).1,
        ((hX2_dvd p).mp (dvd_trans (dvd_mul_right _ _) h)).2, dvd_trans (dvd_mul_left _ _) h⟩,
      fun ⟨h0, h1, h2⟩ => hcop1.pow_left.mul_dvd ((hX2_dvd p).mpr ⟨h0, h1⟩) h2⟩
  let evFun : PolyQuot f → ZMod 2 × ZMod 2 × ZMod 2 := fun u =>
    Quotient.liftOn u (fun p => (p.coeff 0, p.coeff 1, p.eval 1)) fun p q hpq => by
      obtain ⟨h0, h1, h2⟩ := (hf_dvd (p - q)).mp (Ideal.mem_span_singleton.mp
        (by simpa [Submodule.quotientRel_def] using hpq))
      simp only [coeff_sub, eval_sub, sub_eq_zero] at h0 h1 h2; rw [h0, h1, h2]
  have hev_mk : ∀ p : (ZMod 2)[X], evFun (mkQ f p) = (p.coeff 0, p.coeff 1, p.eval 1) := fun p => by
    rw [mkQ_def]; rfl
  let ev : PolyQuot f ≃ ZMod 2 × ZMod 2 × ZMod 2 := Equiv.ofBijective evFun ⟨by
    intro x y h; obtain ⟨p, rfl⟩ := mkQ_surjective f x; obtain ⟨q, rfl⟩ := mkQ_surjective f y
    rw [hev_mk, hev_mk, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [mkQ_eq_iff, hf_dvd]; simp [h.1, h.2.1, h.2.2], by
    rintro ⟨a₀, a₁, b⟩; refine ⟨mkQ f (C a₀ + C a₁ * X + C (b + a₀ + a₁) * X ^ 2), ?_⟩
    rw [hev_mk]; refine Prod.ext (by simp) (Prod.ext (by simp [Polynomial.coeff_mul_X_pow']) ?_)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, mul_one, one_pow]
    linear_combination (show ∀ z : ZMod 2, z + z = 0 by decide) a₀ +
      (show ∀ z : ZMod 2, z + z = 0 by decide) a₁⟩
  have hev_eq : ∀ p : (ZMod 2)[X], ev (mkQ f p) = (p.coeff 0, p.coeff 1, p.eval 1) := hev_mk
  have hev_mul : ∀ u v : PolyQuot f,
      ev (u * v) = ((ev u).1 * (ev v).1, (ev u).1 * (ev v).2.1 + (ev u).2.1 * (ev v).1,
        (ev u).2.2 * (ev v).2.2) := fun u v => by
    obtain ⟨p, rfl⟩ := mkQ_surjective f u; obtain ⟨q, rfl⟩ := mkQ_surjective f v
    rw [← map_mul, hev_eq, hev_eq, hev_eq]
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    refine Prod.ext (by simp [Polynomial.coeff_mul]) (Prod.ext ?_ (by simp))
    dsimp only; rw [Polynomial.coeff_mul, ha1, Finset.sum_pair (by decide)]
  have hz : ev 0 = (0, 0, 0) := by rw [← map_zero (mkQ f), hev_eq]; simp
  let φ : PolyQuot f →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => (ev u).2.1 + (ev u).2.2
      map_add' := fun u v => by
        obtain ⟨p, rfl⟩ := mkQ_surjective f u; obtain ⟨q, rfl⟩ := mkQ_surjective f v
        rw [← map_add, hev_eq, hev_eq, hev_eq]; simp; ring
      map_smul' := fun c u => by
        fin_cases c
        · change (ev ((0 : ZMod 2) • u)).2.1 + (ev ((0 : ZMod 2) • u)).2.2 = 0 * _
          rw [zero_smul, hz]; simp
        · change (ev ((1 : ZMod 2) • u)).2.1 + (ev ((1 : ZMod 2) • u)).2.2 = 1 * _
          rw [one_smul, one_mul] }
  have hφ_nd : IsNonDegenerateLinearFunctional φ := by
    rw [isNonDegenerate_iff_forall_mul]; intro a ha
    refine ev.injective (by
      rw [hz]
      exact Prod.ext (by simpa [φ, hev_mul] using ha (ev.symm (0, 1, 0)))
        (Prod.ext (by simpa [φ, hev_mul] using ha (ev.symm (1, 0, 0)))
          (by simpa [φ, hev_mul] using ha (ev.symm (0, 0, 1)))))
  have hS_iff : ∀ u : PolyQuot f, u ∈ gcdGenSet f ({X, X + 1} : Set (ZMod 2)[X]) ↔
      ev u = (0, 1, 1) ∨ ev u = (1, 0, 0) ∨ ev u = (1, 1, 0) := fun u => by
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ, Set.mem_insert_iff, Set.mem_singleton_iff, hev_eq]
    have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := Polynomial.irreducible_of_degree_eq_one
      (by rw [show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp, Polynomial.degree_X_add_C])
    have hne1 : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
    have hX_eq : polyGcd p f = X ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 1 ∧ p.eval 1 = 1 := by
      simp only [← hX_dvd, ← hne1 (p.coeff 1), ← hne1 (p.eval 1), Ne, ← hX1_dvd]; constructor
      · intro h; have hXp : X ∣ p := h ▸ polyGcd_dvd_left p f
        refine ⟨hXp, fun hc1 => ?_, fun h1 => ?_⟩
        · have hdeg := natDegree_le_of_dvd (h ▸ dvd_polyGcd
            ((hX2_dvd p).mpr ⟨(hX_dvd p).mp hXp, hc1⟩) (hf ▸ dvd_mul_right _ _)) X_ne_zero
          simp at hdeg
        · have hdeg := Polynomial.natDegree_le_of_dvd (h ▸ dvd_polyGcd (hcop1.mul_dvd hXp h1)
            ⟨X, by rw [hf]; ring⟩) Polynomial.X_ne_zero
          rw [hX_mon.natDegree_mul' hX1_mon.ne_zero] at hdeg; simp at hdeg
      · rintro ⟨⟨q, rfl⟩, hc1, h1⟩
        rw [show f = X * (X * (X + 1)) by rw [hf]; ring, polyGcd_mul_left hX_mon]
        have hqX : ¬ X ∣ q := fun hq =>
          hc1 ((hX2_dvd _).mp (by rw [sq]; exact mul_dvd_mul_left X hq)).2
        have hqX1 : ¬ (X + 1) ∣ q := fun hq => h1 (dvd_mul_of_dvd_right hq X)
        rw [(polyGcd_eq_one_iff_isCoprime (hX_mon.mul hX1_mon).ne_zero).mpr
          ((isCoprime_comm.mp (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hqX)).mul_right
            (isCoprime_comm.mp (hX1_irr.coprime_iff_not_dvd.mpr hqX1))), mul_one]
    have hX1_eq : polyGcd p f = X + 1 ↔ p.coeff 0 = 1 ∧ p.eval 1 = 0 := by
      simp only [← hne1 (p.coeff 0), Ne, ← hX_dvd, ← hX1_dvd]; constructor
      · intro h; refine ⟨fun hX => ?_, h ▸ polyGcd_dvd_left p f⟩
        have hdeg := Polynomial.natDegree_le_of_dvd (h ▸ dvd_polyGcd
          (hcop1.mul_dvd hX (h ▸ polyGcd_dvd_left p f)) ⟨X, by rw [hf]; ring⟩) hX1_mon.ne_zero
        rw [hX_mon.natDegree_mul' hX1_mon.ne_zero] at hdeg; simp at hdeg
      · rintro ⟨hX, ⟨q, rfl⟩⟩
        rw [show f = (X + 1) * X ^ 2 by rw [hf]; ring, polyGcd_mul_left hX1_mon,
          (polyGcd_eq_one_iff_isCoprime (hX_mon.pow 2).ne_zero).mpr
            (isCoprime_comm.mp (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr
              fun hq => hX (dvd_mul_of_dvd_right hq (X + 1)))).pow_right, mul_one]
    rw [hX_eq, hX1_eq]
    exact (show ∀ c0 c1 e1 : ZMod 2, (c0 = 0 ∧ c1 = 1 ∧ e1 = 1) ∨ (c0 = 1 ∧ e1 = 0) ↔
      (c0, c1, e1) = (0, 1, 1) ∨ (c0, c1, e1) = (1, 0, 0) ∨ (c0, c1, e1) = (1, 1, 0) by decide)
      (p.coeff 0) (p.coeff 1) (p.eval 1)
  let Sf : Finset (PolyQuot f) :=
    ({(0, 1, 1), (1, 0, 0), (1, 1, 0)} : Finset (ZMod 2 × ZMod 2 × ZMod 2)).map ev.symm.toEmbedding
  have hSf_eq : (Sf : Set (PolyQuot f)) = gcdGenSet f ({X, X + 1} : Set (ZMod 2)[X]) := by
    ext u; rw [Finset.mem_coe, Finset.mem_map, hS_iff]
    exact ⟨fun ⟨p, hp, hpu⟩ => hpu ▸ (by
      rw [show ev (ev.symm.toEmbedding p) = p from ev.apply_symm_apply p]; simpa using hp),
      fun h => ⟨ev u, by simpa using h, ev.symm_apply_apply u⟩⟩
  have hSf_symm : ∀ x ∈ Sf, -x ∈ Sf := fun x hx => by
    rw [← Finset.mem_coe, hSf_eq] at hx ⊢; rwa [neg_mem_gcdGenSet_iff]
  have hSf_zero : (0 : PolyQuot f) ∉ Sf := fun h0 => by
    rw [← Finset.mem_coe, hSf_eq, hS_iff, hz] at h0; simp at h0
  have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := (by decide); have h11 : (1 : ZMod 2) + 1 = 0 := (by decide)
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := ⟨by norm_num, fun l hl => by
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by omega⟩
    · exfalso; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl; norm_num at hl⟩
  rw [show (gcdGraph f {X, X + 1}).adjMatrix ℂ =
      (SimpleGraph.circulantGraph (Sf : Set (PolyQuot f))).adjMatrix ℂ by
      ext u v; simp [SimpleGraph.adjMatrix_apply, gcdGraph_def, hSf_eq],
    charpoly_adjMatrix_circulantGraph 2 hf_mon Sf hSf_symm hSf_zero hφ_nd hζ,
    Fintype.prod_equiv ev _ (fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
      Polynomial.X - Polynomial.C ((-1 : ℂ) ^ (p.1 + p.2.2).val + (-1 : ℂ) ^ p.2.1.val +
        (-1 : ℂ) ^ (p.1 + p.2.1).val)) fun g => by
      congr 2; rw [Finset.sum_map]
      simp only [Algebra.trace_self, LinearMap.id_apply, Equiv.coe_toEmbedding, φ,
        LinearMap.coe_mk, AddHom.coe_mk, hev_mul, Equiv.apply_symm_apply]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [add_assoc]]
  simp_rw [Fintype.prod_prod_type, hZ2, Finset.prod_pair h01]
  simp only [zero_add, add_zero, h11, show (0 : ZMod 2).val = 0 from rfl,
    show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one, map_add, map_neg, map_one,
    Polynomial.C_ofNat]; ring

end Examples

section ZModIntegral

/-- Theorem 1.1 (So 2006, Theorem 7.1): A `ZMod n`-circulant graph with symmetric generating set
`S` (`0 ∉ S`) is integral if and only if it is an integral circulant (gcd) graph
`SimpleGraph.icgGraph n D` for some `D : Set ℕ`. -/
theorem zmod_circulantGraph_isIntegral_iff_icgGraph (n : ℕ) [NeZero n] (S : Set (ZMod n))
    (hS_symm : ∀ x ∈ S, -x ∈ S) (hS_zero : (0 : ZMod n) ∉ S)
    [DecidableRel (SimpleGraph.circulantGraph S).Adj] :
    (SimpleGraph.circulantGraph S).IsIntegral ↔
      ∃ D : Set ℕ, SimpleGraph.circulantGraph S = SimpleGraph.icgGraph n D := by
  classical
  let Sf : Finset (ZMod n) := S.toFinset
  have hSf_symm : ∀ x ∈ Sf, -x ∈ Sf := fun x hx =>
    Set.mem_toFinset.mpr (hS_symm x (Set.mem_toFinset.mp hx))
  have hSf_zero : (0 : ZMod n) ∉ Sf := fun h => hS_zero (Set.mem_toFinset.mp h)
  let ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζC : IsPrimitiveRoot ζC n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hchar : ((SimpleGraph.circulantGraph S).adjMatrix ℂ).charpoly =
      ∏ k : ZMod n, (Polynomial.X - Polynomial.C (∑ s ∈ Sf, ζC ^ (k * s).val)) := by
    rw [show (SimpleGraph.circulantGraph S).adjMatrix ℂ =
      (SimpleGraph.circulantGraph (Sf : Set (ZMod n))).adjMatrix ℂ by
      ext u v; simp [SimpleGraph.adjMatrix_apply, Sf]]
    let χ := zmodAddChar ζC hζC
    have hsub : ∀ g₁ g₂ x : ZMod n, χ g₁ (-x) * χ g₂ x = χ (g₂ - g₁) x := fun g₁ g₂ x => by
      simp only [χ, zmodAddChar_apply, ← pow_zmod_add_prim hζC]; congr 2; ring
    have hne : ∀ g : ZMod n, g ≠ 0 → χ g ≠ 1 := fun g hg h1 => hg <|
      (zmodAddCharEquiv ζC hζC).injective <| by
        rw [zmodAddCharEquiv_apply, zmodAddCharEquiv_apply]
        change χ g = _; rw [h1, zmodAddChar_zero]
    simpa [χ, zmodAddChar_apply] using
      charpoly_adjMatrix_circulantGraph_of_addChar Sf hSf_symm hSf_zero χ hsub
        (zmodAddChar_zero ζC hζC) hne
  let L := CyclotomicField n ℚ; have _ : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  have _ : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension n ℚ
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let ζL : L := IsCyclotomicExtension.zeta n ℚ L
  have hζL : IsPrimitiveRoot ζL n := IsCyclotomicExtension.zeta_spec n ℚ L
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let pb : PowerBasis ℚ L := hζL.powerBasis ℚ; have hpb_gen : pb.gen = ζL := hζL.powerBasis_gen ℚ
  have haeval : Polynomial.aeval ζC (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_gen, ← hζL.minpoly_eq_cyclotomic_of_irreducible hirr, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζC.isRoot_cyclotomic (NeZero.pos n)
  let ι : L →ₐ[ℚ] ℂ := pb.lift ζC haeval
  have hι_ζ : ι ζL = ζC := by rw [← hpb_gen]; exact pb.lift_gen ζC haeval
  let Λ : ZMod n → L := fun k => ∑ s ∈ Sf, ζL ^ (k * s).val
  have hι_Λ : ∀ k : ZMod n, ι (Λ k) = ∑ s ∈ Sf, ζC ^ (k * s).val := fun k => by
    simp [Λ, map_sum, map_pow, hι_ζ]
  have hpowL : ∀ m : ℕ, ζL ^ (m % n) = ζL ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζL.pow_eq_one, one_pow, one_mul]
  let aut : (ZMod n)ˣ ≃* (L ≃ₐ[ℚ] L) := (IsCyclotomicExtension.autEquivPow L hirr).symm
  have haut_Λ : ∀ (a : (ZMod n)ˣ) (k : ZMod n), aut a (Λ k) = Λ ((a : ZMod n) * k) := fun a k => by
    simp only [Λ, map_sum, map_pow]; refine Finset.sum_congr rfl fun s _ => ?_
    have hm : (a : ZMod n).val * (k * s).val ≡ ((a : ZMod n) * (k * s)).val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp
    rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta L hirr a, ← pow_mul, mul_assoc, ← hpowL,
      ← hpowL ((a : ZMod n) * (k * s)).val, hm]
  have hgcd_unit : ∀ (a : (ZMod n)ˣ) (x : ZMod n),
      Nat.gcd ((a : ZMod n) * x).val n = Nat.gcd x.val n := fun a x => by
    have hcop : (a : ZMod n).val.Coprime n := (ZMod.isUnit_iff_coprime _ n).mp (by simp)
    rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel _ hcop]
  have hinv_mul : ∀ a : (ZMod n)ˣ, (↑a⁻¹ : ZMod n) * a = 1 := fun a => by exact_mod_cast a.inv_mul
  have hmul_inv : ∀ a : (ZMod n)ˣ, (a : ZMod n) * ↑a⁻¹ = 1 := fun a => by exact_mod_cast a.mul_inv
  constructor
  · intro hint
    have hreal : ∀ k : ZMod n, (ι (Λ k)).im = 0 := fun k => Complex.conj_eq_iff_im.mp <| by
      rw [hι_Λ, map_sum]
      refine Finset.sum_bij (fun s _ => -s) hSf_symm (fun _ _ _ _ h => neg_injective h)
        (fun s hs => ⟨-s, hSf_symm s hs, neg_neg s⟩) fun s _ => ?_
      have hζ_conj : starRingEnd ℂ ζC = ζC⁻¹ := eq_inv_of_mul_eq_one_right <| by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖ζC‖ = 1 by
          dsimp only [ζC]; rw [Complex.norm_exp,
            show (2 * Real.pi * Complex.I / (n : ℂ)).re = 0 by simp, Real.exp_zero]]; simp
      rw [map_pow, hζ_conj, inv_pow]
      exact (eq_inv_of_mul_eq_one_right <| by
        rw [← pow_zmod_add_prim hζC, mul_neg, add_neg_cancel, ZMod.val_zero, pow_zero]).symm
    have hΛ_int : ∀ k : ZMod n, ∃ m : ℤ, Λ k = algebraMap ℚ L (m : ℚ) := fun k => by
      let r : ℝ := (ι (Λ k)).re
      have hrC : (r : ℂ) = ι (Λ k) := Complex.ext rfl (by simp [hreal k])
      have hevalR : ((SimpleGraph.circulantGraph S).adjMatrix ℝ).charpoly.eval r = 0 := by
        apply Complex.ofReal_injective; change Complex.ofRealHom _ = 0
        rw [← eval_map_apply, ← Matrix.charpoly_map,
          show ((SimpleGraph.circulantGraph S).adjMatrix ℝ).map Complex.ofRealHom =
            (SimpleGraph.circulantGraph S).adjMatrix ℂ by
              ext i j; simp [SimpleGraph.adjMatrix_apply], hchar, eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [eval_sub, eval_X, eval_C, Complex.ofRealHom_eq_coe, hrC, hι_Λ k, sub_self]
      obtain ⟨m, hm⟩ := (SimpleGraph.isIntegral_iff _).mp hint r
        ((mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hevalR)
      exact ⟨m, ι.toRingHom.injective (by
        change ι (Λ k) = ι (algebraMap ℚ L (m : ℚ)); rw [← hrC, hm, AlgHom.commutes]; simp)⟩
    have hS_inv : ∀ (a : (ZMod n)ˣ) (x : ZMod n), x ∈ Sf ↔ (↑a⁻¹ : ZMod n) * x ∈ Sf := fun a x => by
      have horth : ∀ y : ZMod n,
          ∑ k : ZMod n, ζC ^ (k * y).val = if y = 0 then (n : ℂ) else 0 := fun y => by
        split_ifs with hy
        · subst hy; simp
        · have hne : zmodAddChar ζC hζC y ≠ 1 := fun h1 => hy <|
            (zmodAddCharEquiv ζC hζC).injective <| by
              rw [zmodAddCharEquiv_apply, zmodAddCharEquiv_apply, h1, zmodAddChar_zero]
          simpa [zmodAddChar_apply, mul_comm] using sum_addChar_eq_zero_of_ne_one _ hne
      have hinv_eval : ∀ (c : (ZMod n)ˣ),
          ∑ k : ZMod n, ι (Λ ((c : ZMod n) * k)) * ζC ^ (-(k * x)).val =
            if (↑c⁻¹ : ZMod n) * x ∈ Sf then (n : ℂ) else 0 := fun c => by
        simp_rw [hι_Λ, Finset.sum_mul, ← pow_zmod_add_prim hζC]; rw [Finset.sum_comm]
        have hinner : ∀ s ∈ Sf, ∑ k : ZMod n, ζC ^ ((c : ZMod n) * k * s + -(k * x)).val =
            if s = (↑c⁻¹ : ZMod n) * x then (n : ℂ) else 0 := fun s _ => by
          simp_rw [show ∀ k : ZMod n, (c : ZMod n) * k * s + -(k * x) =
              k * ((c : ZMod n) * s - x) from fun k => by ring, horth, sub_eq_zero]
          simp [show (c : ZMod n) * s = x ↔ s = (↑c⁻¹ : ZMod n) * x from
            ⟨fun h => by rw [← h, ← mul_assoc, hinv_mul, one_mul],
             fun h => by rw [h, ← mul_assoc, hmul_inv, one_mul]⟩]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hsum_eq : ∑ k : ZMod n, ι (Λ ((a : ZMod n) * k)) * ζC ^ (-(k * x)).val =
          ∑ k : ZMod n, ι (Λ (((1 : (ZMod n)ˣ) : ZMod n) * k)) * ζC ^ (-(k * x)).val :=
        Finset.sum_congr rfl fun k _ => by
          obtain ⟨m, hm⟩ := hΛ_int k; simp only [Units.val_one, one_mul]
          rw [← haut_Λ a k, hm, AlgEquiv.commutes]
      rw [hinv_eval a, hinv_eval 1, inv_one, Units.val_one, one_mul] at hsum_eq
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
      by_cases hx : x ∈ Sf <;> by_cases hax : (↑a⁻¹ : ZMod n) * x ∈ Sf <;>
        simp [hx, hax, hn0, hn0.symm] at hsum_eq ⊢
    refine ⟨{d : ℕ | ∃ y ∈ S, Nat.gcd y.val n = d}, ?_⟩
    ext u v; rw [SimpleGraph.icgGraph_adj]
    change (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S)) ↔
      u ≠ v ∧ ∃ y ∈ S, Nat.gcd y.val n = Nat.gcd (u - v).val n
    rw [show u - v ∈ S ∨ v - u ∈ S ↔ u - v ∈ S from
      ⟨fun h => h.elim id fun hv => by simpa using hS_symm (v - u) hv, Or.inl⟩]
    refine and_congr_right fun _ => ⟨fun hx => ⟨u - v, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hgcd⟩; set x := u - v; set d := Nat.gcd y.val n; set m := n / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right y.val (NeZero.pos n)
    have hdm : d * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right y.val n)
    have hm_dvd : m ∣ n := ⟨d, by rw [mul_comm, hdm]⟩
    have _ : NeZero m := ⟨fun h0 => NeZero.ne n (by rw [h0, mul_zero] at hdm; exact hdm.symm)⟩
    have hyu : IsUnit ((y.val / d : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime (y.val / d) m).mpr (Nat.coprime_div_gcd_div_gcd hd_pos)
    have hxu : IsUnit ((x.val / d : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime (x.val / d) m).mpr <| by
        simpa [m, hgcd] using Nat.coprime_div_gcd_div_gcd (hgcd ▸ hd_pos)
    obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hm_dvd (hxu.unit * hyu.unit⁻¹)
    have hw_mul : ((w : ZMod n).val : ZMod m) * ((y.val / d : ℕ) : ZMod m) =
        ((x.val / d : ℕ) : ZMod m) := by
      rw [show ((w : ZMod n).val : ZMod m) = ZMod.castHom hm_dvd (ZMod m) (w : ZMod n) by
        rw [← map_natCast (ZMod.castHom hm_dvd (ZMod m)), ZMod.natCast_zmod_val],
        show ZMod.castHom hm_dvd (ZMod m) (w : ZMod n) =
          ((x.val / d : ℕ) : ZMod m) * (hyu.unit⁻¹ : (ZMod m)ˣ) from congrArg Units.val hw,
        mul_assoc, show ((hyu.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * ((y.val / d : ℕ) : ZMod m) = 1 by
          simp, mul_one]
    have hmdvd : (m : ℤ) ∣ (((w : ZMod n).val * (y.val / d) : ℕ) : ℤ) - ((x.val / d : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Nat.cast_mul]; exact sub_eq_zero.mpr hw_mul
    have hndvd : (n : ℤ) ∣ (((w : ZMod n).val * y.val : ℕ) : ℤ) - (x.val : ℤ) := by
      obtain ⟨q, hq⟩ := hmdvd; refine ⟨q, ?_⟩
      have h1 := congrArg ((d : ℤ) * ·) (show ((w : ZMod n).val : ℤ) * ((y.val / d : ℕ) : ℤ) -
        ((x.val / d : ℕ) : ℤ) = (m : ℤ) * q by simpa [Nat.cast_mul] using hq)
      have h2 : (d : ℤ) * m = n := by exact_mod_cast hdm
      have h3 : (d : ℤ) * (y.val / d : ℕ) = y.val :=
        by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left y.val n)
      have h4 : (d : ℤ) * (x.val / d : ℕ) = x.val :=
        by exact_mod_cast Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left x.val n)
      rw [Nat.cast_mul]; linear_combination h1 + q * h2 - ((w : ZMod n).val : ℤ) * h3 + h4
    have hwx : (w : ZMod n) * y = x := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hndvd
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul] at h0
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using sub_eq_zero.mp h0
    exact Set.mem_toFinset.mp <| (hS_inv w x).mpr (by
      rw [← hwx, ← mul_assoc, hinv_mul, one_mul]; exact Set.mem_toFinset.mpr hy)
  · rintro ⟨D, hEq⟩
    have hS_unit : ∀ (a : (ZMod n)ˣ) (s : ZMod n), s ∈ Sf → (a : ZMod n) * s ∈ Sf := fun a s h => by
      have hs' : s ∈ S := Set.mem_toFinset.mp h; have hs0 : s ≠ 0 := fun h0 => hS_zero (h0 ▸ hs')
      have hadj : (SimpleGraph.circulantGraph S).Adj s 0 := ⟨hs0, Or.inl (by simp [hs'])⟩
      rw [hEq, SimpleGraph.icgGraph_adj, sub_zero] at hadj
      have hadj' : (SimpleGraph.icgGraph n D).Adj ((a : ZMod n) * s) 0 := by
        rw [SimpleGraph.icgGraph_adj, sub_zero, hgcd_unit]
        refine ⟨fun h0 => hs0 (by
          have := congrArg ((↑a⁻¹ : ZMod n) * ·) h0
          rwa [← mul_assoc, hinv_mul, one_mul, mul_zero] at this), hadj.2⟩
      rw [← hEq] at hadj'
      exact Set.mem_toFinset.mpr <| hadj'.2.elim (fun h => by simpa using h) fun h => by
        simpa using hS_symm (-(a * s)) (by simpa using h)
    have heig_int : ∀ k : ZMod n, ∃ m : ℤ, ∑ s ∈ Sf, ζC ^ (k * s).val = (m : ℂ) := fun k => by
      have hfix : ∀ τ : L ≃ₐ[ℚ] L, τ (Λ k) = Λ k := fun τ => by
        let a : (ZMod n)ˣ := aut.symm τ; rw [← aut.apply_symm_apply τ, haut_Λ a k]
        exact Finset.sum_bij (fun s _ => (a : ZMod n) * s) (fun s hs => hS_unit a s hs)
          (fun _ _ _ _ h => by simpa [← mul_assoc, hinv_mul] using congrArg ((↑a⁻¹ : ZMod n) * ·) h)
          (fun s hs => ⟨(↑a⁻¹ : ZMod n) * s, hS_unit a⁻¹ s hs, by
            rw [← mul_assoc, hmul_inv, one_mul]⟩) (fun _ _ => by congr 2; ring)
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (show Λ k ∈ (⊥ : IntermediateField ℚ L) by
        rw [← IsGalois.fixedField_top (F := ℚ) (E := L)]; exact fun ⟨τ, _⟩ => hfix τ)
      have hΛ_int : IsIntegral ℤ (Λ k) :=
        IsIntegral.sum (fun s : ZMod n => ζL ^ (k * s).val) fun s _ =>
          (hζL.isIntegral (NeZero.pos n)).pow _
      obtain ⟨m, hm⟩ :=
        IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp (hq ▸ hΛ_int))
      exact ⟨m, by rw [← hι_Λ k, ← hq, ← hm, AlgHom.commutes]; simp⟩
    choose m hm using heig_int
    refine isIntegral_of_charpoly_complex_eq_prod_int (SimpleGraph.circulantGraph S) m ?_
    rw [hchar]; exact Finset.prod_congr rfl fun k _ => by rw [hm k]

end ZModIntegral

end Papers.arxiv_2409_01929
