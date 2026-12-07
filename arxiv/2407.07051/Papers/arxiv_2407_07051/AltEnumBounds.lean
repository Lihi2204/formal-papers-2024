module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.AltEnumMonotone
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Enumerator Bounds: Sparse, Symmetric, Hamming-Weight & Small-Image (Sections 4.1,
4.3–4.5)

This module formalizes Sections 4.1, 4.3, 4.4, and 4.5 of Curticapean and Neuen
(`arXiv:2407.07051v3`):

* **Theorem 4.1 (`thm:alternating-enumerator-small`)**: Moderately sparse invariants.
* **Theorem 4.17 (`thm:alternating-enumerator-symmetric`)**: Fully symmetric properties (plus
  Bertrand Postulate corollary `ℓ ≥ k / 2`).
* **Facts 4.22–4.23 & Theorem 4.21 (`thm:alternating-enumerator-hw`)**: Avoided Hamming weights.
* **Lemma 4.26 & Corollary 4.28 (`cor:alternating-enumerator-monotone-small-image`)**: Small-image
  invariants and monotone invariants with small image.
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

/-! ### Section 4.1: Moderately Sparse Invariants (`thm:alternating-enumerator-small`) -/

section ModeratelySparse

/-- **Theorem 4.1 (`thm:alternating-enumerator-small`)**: Let `R` be a commutative ring (e.g., any
field `𝔽`), `k : ℕ`, `0 ≤ ℓ ≤ k.choose 2`, and `Φ` a graph invariant over `R` with
`1 ≤ |supp_k(Φ)| ≤ 2^(k.choose 2 - ℓ)`. Then there exists a `k`-vertex graph `H` with
`|E(H)| ≥ ℓ` and `Φ↓(H) ≠ 0`. -/
theorem alternating_enumerator_small {R : Type*} [CommRing R] {k ℓ : ℕ}
    (hℓ : ℓ ≤ k.choose 2) (Φ : GraphInvariant R)
    (hpos : 1 ≤ (Φ.supp k).card) (hle : (Φ.supp k).card ≤ 2 ^ (k.choose 2 - ℓ)) :
    ∃ H : SimpleGraph (Fin k),
      ℓ ≤ (by classical exact H.edgeFinset.card) ∧ Φ.altEnum H ≠ 0 := by
  classical
  have hsupp_eq : (Finset.univ.filter fun a : EdgeIdx k → Bool => graphBoolFun Φ k a ≠ 0).card =
      (Φ.supp k).card := by
    refine Finset.card_nbij' graphOfBits (fun G => bitsOfGraph G) ?_ ?_ ?_ ?_
    · intro a ha
      exact GraphInvariant.mem_supp_iff.mpr (by simpa [graphBoolFun_apply] using
        (Finset.mem_filter.mp ha).2)
    · intro G hG
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : Φ.toFun k G ≠ 0 := GraphInvariant.mem_supp_iff.mp hG
      simpa [graphBoolFun_apply, graphOfBits_bitsOfGraph] using hne
    · intro a _
      dsimp only
      funext e
      have h := congrFun (bitsOfGraph_graphOfBits a) e
      rw [bitsOfGraph_apply] at h ⊢
      convert h
    · intro G _; dsimp only; exact graphOfBits_bitsOfGraph G
  have hne_exists : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0 := by
    obtain ⟨G, hG⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    exact ⟨G, GraphInvariant.mem_supp_iff.mp hG⟩
  have hfne : graphBoolFun Φ k ≠ 0 := by
    obtain ⟨G, hG⟩ := hne_exists
    intro h0
    have := congrFun h0 (bitsOfGraph G)
    rw [graphBoolFun_apply, graphOfBits_bitsOfGraph] at this
    exact hG this
  have hsz := card_support_ge_two_pow_sub_totalDegree hfne
  rw [card_edgeIdx, hsupp_eq] at hsz
  have hpow : 2 ^ (k.choose 2 - totalDegree (graphBoolFun Φ k)) ≤ 2 ^ (k.choose 2 - ℓ) :=
    hsz.trans hle
  have hexp : k.choose 2 - totalDegree (graphBoolFun Φ k) ≤ k.choose 2 - ℓ :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hdeg : ℓ ≤ totalDegree (graphBoolFun Φ k) := by omega
  exact (totalDegree_graphBoolFun_ge_iff_of_ne_zero Φ hne_exists).mp hdeg

end ModeratelySparse


/-! ### Section 4.3: Fully Symmetric Properties (`thm:alternating-enumerator-symmetric`) -/

section FullySymmetric

/-- **Theorem 4.17 (`thm:alternating-enumerator-symmetric`)**:
Let `k ≥ 2` and let `Φ` be a fully symmetric, non-`k`-trivial graph property over a
characteristic-`0` commutative ring `R`. For any `ℓ : ℕ` and prime `p` with
`ℓ.choose 2 + 1 ≤ p ≤ k.choose 2 + 1`, there is a `k`-vertex graph `H` such that `Φ↓(H) ≠ 0` and
`K_ℓ` is a subgraph of `H`. -/
theorem alternating_enumerator_symmetric {R : Type*} [CommRing R] [CharZero R] {k ℓ p : ℕ}
    (hk : 2 ≤ k) (hp : p.Prime)
    (hℓp : ℓ.choose 2 + 1 ≤ p) (hpk : p ≤ k.choose 2 + 1)
    (Φ : GraphInvariant R) (hprop : Φ.IsGraphProperty)
    (hsym : Φ.IsFullySymmetricOn k) (hnt : ¬Φ.IsKTrivial k) :
    ∃ H : SimpleGraph (Fin k),
      Φ.altEnum H ≠ 0 ∧ HasSubgraphCopy (⊤ : SimpleGraph (Fin ℓ)) H := by
  classical
  -- Lift `{0, 1}`-valued `Φ` to `ℝ` via `ℤ`.
  have hprop' := GraphInvariant.isGraphProperty_iff.mp hprop
  have hsym' := GraphInvariant.isFullySymmetricOn_iff.mp hsym
  let toInt (r : R) : ℤ := if r = 1 then 1 else 0
  let ΦZ : GraphInvariant ℤ := Φ.relabel toInt
  let ΦR : GraphInvariant ℝ := ΦZ.relabel (Int.castRingHom ℝ)
  have hΦ_eq (G : SimpleGraph (Fin k)) : (ΦZ.toFun k G : R) = Φ.toFun k G := by
    rcases hprop' k G with h0 | h1
    · simp [ΦZ, toInt, h0, zero_ne_one]
    · simp [ΦZ, toInt, h1]
  have hΦR_alt (H : SimpleGraph (Fin k)) : ΦR.altEnum H ≠ 0 ↔ Φ.altEnum H ≠ 0 := by
    have hrelR : ΦZ.relabel (Int.castRingHom R) = Φ := by
      ext n G
      rcases hprop' n G with h0 | h1
      · simp [ΦZ, toInt, h0, zero_ne_one]
      · simp [ΦZ, toInt, h1]
    have hR : (ΦZ.altEnum H : R) = Φ.altEnum H := by
      have := ΦZ.map_altEnum (Int.castRingHom R) H
      rwa [hrelR] at this
    have hReal : (ΦZ.altEnum H : ℝ) = ΦR.altEnum H := ΦZ.map_altEnum (Int.castRingHom ℝ) H
    rw [← hReal, ← hR]
    simp [Int.cast_eq_zero]
  -- Check `ℓ ≤ k` (if `ℓ ≤ 1`, `K_ℓ` embeds trivially into any `k ≥ 2`-vertex graph!).
  have hℓ_le_k : ℓ ≤ k := by
    by_contra hgt
    have hkl : k + 1 ≤ ℓ := by omega
    have hch : k.choose 2 < ℓ.choose 2 := by
      have h1 : k.choose 2 < (k + 1).choose 2 := by
        have hsucc : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
        have hk1 : k.choose 1 = k := Nat.choose_one_right k
        omega
      exact lt_of_lt_of_le h1 (Nat.choose_le_choose 2 hkl)
    omega
  -- Choose `J ⊆ EdgeIdx k` of size `m = p - 1` containing the edges of `K_ℓ` on the first `ℓ`
  -- verts.
  let m : ℕ := p - 1
  have hm_pos : 1 ≤ m := by have := hp.two_le; omega
  let hKℓ_edges : Finset (EdgeIdx k) :=
    Finset.univ.filter fun ed =>
      ∃ u v : Fin ℓ, u ≠ v ∧ ed.1 = s(Fin.castLE hℓ_le_k u, Fin.castLE hℓ_le_k v)
  have hKℓ_card : hKℓ_edges.card = ℓ.choose 2 := by
    rw [← card_edgeIdx ℓ]
    symm
    refine Finset.card_bij
      (fun ed _ =>
        ⟨Sym2.map (Fin.castLEEmb hℓ_le_k) ed.1, by
          rcases ed with ⟨e', he'⟩
          induction e' using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he'
            simpa [Sym2.mk_isDiag_iff] using (Fin.castLE_injective hℓ_le_k).ne huv⟩) ?_ ?_ ?_
    · intro ⟨e', he'⟩ _
      induction e' using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, huv, rfl⟩
    · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ hEq
      exact Subtype.ext (Sym2.map.injective (Fin.castLE_injective hℓ_le_k)
        (congrArg Subtype.val hEq))
    · intro ed hed
      rcases (Finset.mem_filter.mp hed).2 with ⟨u, v, huv, heq⟩
      exact ⟨⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv⟩, Finset.mem_univ _,
        Subtype.ext heq.symm⟩
  have hm_ge : hKℓ_edges.card ≤ m := by rw [hKℓ_card]; omega
  have hm_le : m ≤ (Finset.univ : Finset (EdgeIdx k)).card := by
    rw [Finset.card_univ, card_edgeIdx]; omega
  obtain ⟨Tadd, hTadd_sub, hTadd_card⟩ :=
    Finset.exists_subset_card_eq (s := hKℓ_edgesᶜ) (n := m - hKℓ_edges.card) (by
      rw [Finset.card_compl, card_edgeIdx]; omega)
  let J : Finset (EdgeIdx k) := hKℓ_edges ∪ Tadd
  have hdisj : Disjoint hKℓ_edges Tadd :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_compl.mp (hTadd_sub hx2)) hx1
  have hJ_card : J.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hTadd_card]; omega
  -- `f_ΦR` is fully symmetric and non-constant.
  let fR : (EdgeIdx k → Bool) → ℝ := graphBoolFun ΦR k
  have hfR_01 (a : EdgeIdx k → Bool) : fR a = 0 ∨ fR a = 1 := by
    rcases hprop' k (graphOfBits a) with h0 | h1
    · left; simp [fR, graphBoolFun_apply, ΦR, ΦZ, toInt, h0, zero_ne_one]
    · right; simp [fR, graphBoolFun_apply, ΦR, ΦZ, toInt, h1]
  have hfR_sym : IsFullySymmetricBoolFun fR := by
    rw [isFullySymmetricBoolFun_iff_weight]
    intro a b hab
    have hcard : (graphOfBits a).edgeFinset.card = (graphOfBits b).edgeFinset.card := by
      rw [← weight_bitsOfGraph (graphOfBits a), ← weight_bitsOfGraph (graphOfBits b),
        bitsOfGraph_graphOfBits, bitsOfGraph_graphOfBits, hab]
    have hEq := hsym' (graphOfBits a) (graphOfBits b) hcard
    simp only [fR, graphBoolFun_apply, ΦR, ΦZ, GraphInvariant.relabel_toFun, Int.coe_castRingHom]
    rw [hEq]
  have hfR_nc : ∃ a b : EdgeIdx k → Bool, fR a ≠ fR b := by
    obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
    refine ⟨bitsOfGraph G₁, bitsOfGraph G₂, fun hEq => hne ?_⟩
    have hEq' : ((toInt (Φ.toFun k G₁) : ℤ) : ℝ) = ((toInt (Φ.toFun k G₂) : ℤ) : ℝ) := by
      simpa [fR, graphBoolFun_apply, ΦR, ΦZ, graphOfBits_bitsOfGraph] using hEq
    have hz : toInt (Φ.toFun k G₁) = toInt (Φ.toFun k G₂) := Int.cast_injective hEq'
    rw [← hΦ_eq G₁, ← hΦ_eq G₂, GraphInvariant.relabel_toFun, GraphInvariant.relabel_toFun]
    exact congrArg Int.cast hz
  -- Claim: There exists `z : EdgeIdx k → Bool` such that `g_z = restrictFun fR J z` is
  -- fully symmetric and non-constant.
  have hex_z : ∃ z : EdgeIdx k → Bool,
      IsFullySymmetricBoolFun (restrictFun fR J z) ∧
        ∃ x y, restrictFun fR J z x ≠ restrictFun fR J z y := by
    have hsym_all (z : EdgeIdx k → Bool) :
        IsFullySymmetricBoolFun (restrictFun fR J z) := by
      rw [isFullySymmetricBoolFun_iff_weight]
      intro x y hxy
      rw [restrictFun_apply, restrictFun_apply]
      apply (isFullySymmetricBoolFun_iff_weight.mp hfR_sym)
      have hw (u : {e : EdgeIdx k // e ∈ J} → Bool) :
          weight (fun e : EdgeIdx k => if h : e ∈ J then u ⟨e, h⟩ else z e) =
            weight u + (Finset.univ.filter fun e : EdgeIdx k => e ∉ J ∧ z e = true).card := by
        unfold weight
        have hsplit : (Finset.univ.filter fun e : EdgeIdx k =>
            (if h : e ∈ J then u ⟨e, h⟩ else z e) = true) =
            (Finset.univ.filter fun e : {e : EdgeIdx k // e ∈ J} => u e = true).map
              (Function.Embedding.subtype _) ∪
            (Finset.univ.filter fun e : EdgeIdx k => e ∉ J ∧ z e = true) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coe_subtype]
          by_cases he : e ∈ J
          · simp only [he, ↓reduceDIte, not_true_eq_false, false_and, or_false]
            exact ⟨fun hu => ⟨⟨e, he⟩, hu, rfl⟩, fun ⟨⟨_, _⟩, hu, hEq⟩ => by
              subst hEq; exact hu⟩
          · simp only [he, ↓reduceDIte, not_false_eq_true, true_and]
            exact ⟨fun hz => Or.inr hz,
              fun h => h.elim (fun ⟨⟨_, hmem⟩, _, hEq⟩ => (he (hEq ▸ hmem)).elim) id⟩
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨e₁, hJ1⟩, _, rfl⟩
        exact (Finset.mem_filter.mp h2).2.1 hJ1
      rw [hw x, hw y, hxy]
    by_contra! hall
    have hconst : ∀ z x y, restrictFun fR J z x = restrictFun fR J z y :=
      fun z => hall z (hsym_all z)
    -- Then `fR` is constant on adjacent Hamming weights (since `m ≥ 1`), hence constant everywhere!
    have hstep : ∀ w : ℕ, w < k.choose 2 →
        ∀ a b : EdgeIdx k → Bool, weight a = w → weight b = w + 1 → fR a = fR b := by
      intro w hw a b ha hb
      let wJ : ℕ := min w (m - 1)
      let wJc : ℕ := w - wJ
      have hwJ_lt : wJ + 1 ≤ m := by omega
      have hJc_card : Fintype.card {e : EdgeIdx k // e ∉ J} = k.choose 2 - m := by
        rw [Fintype.card_subtype_compl, card_edgeIdx, Fintype.card_coe, hJ_card]
      have hwJc_le : wJc ≤ Fintype.card {e : EdgeIdx k // e ∉ J} := by omega
      have hJ_card' : Fintype.card {e : EdgeIdx k // e ∈ J} = m := by rw [Fintype.card_coe, hJ_card]
      obtain ⟨S0, _, hS0⟩ := Finset.exists_subset_card_eq (s :=
        (Finset.univ : Finset {e : EdgeIdx k // e ∈ J}))
        (n := wJ) (by rw [Finset.card_univ, hJ_card']; omega)
      obtain ⟨S1, _, hS1⟩ := Finset.exists_subset_card_eq (s :=
        (Finset.univ : Finset {e : EdgeIdx k // e ∈ J}))
        (n := wJ + 1) (by rw [Finset.card_univ, hJ_card']; omega)
      obtain ⟨Z, _, hZ⟩ := Finset.exists_subset_card_eq (s :=
        (Finset.univ : Finset {e : EdgeIdx k // e ∉ J}))
        (n := wJc) (by rw [Finset.card_univ]; exact hwJc_le)
      let z : EdgeIdx k → Bool := fun e => if h : e ∈ J then false else boolIndicator Z ⟨e, h⟩
      let ext0 : EdgeIdx k → Bool :=
        fun e => if h : e ∈ J then boolIndicator S0 ⟨e, h⟩ else z e
      let ext1 : EdgeIdx k → Bool :=
        fun e => if h : e ∈ J then boolIndicator S1 ⟨e, h⟩ else z e
      have hw_ext (U : Finset {e : EdgeIdx k // e ∈ J}) :
          weight (fun e : EdgeIdx k => if h : e ∈ J then boolIndicator U ⟨e, h⟩ else z e) =
            U.card + Z.card := by
        unfold weight
        have hsplit : (Finset.univ.filter fun e : EdgeIdx k =>
            (if h : e ∈ J then boolIndicator U ⟨e, h⟩ else z e) = true) =
            U.map (Function.Embedding.subtype _) ∪ Z.map (Function.Embedding.subtype _) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coe_subtype]
          by_cases he : e ∈ J
          · simp only [he, ↓reduceDIte, boolIndicator_apply, decide_eq_true_eq]
            constructor
            · intro hU; exact Or.inl ⟨⟨e, he⟩, hU, rfl⟩
            · rintro (⟨⟨_, _⟩, hU, hEq⟩ | ⟨⟨_, hnot⟩, _, hEq⟩)
              · subst hEq; exact hU
              · dsimp only at hEq; subst hEq; exact (hnot he).elim
          · simp only [he, ↓reduceDIte, z, boolIndicator_apply, decide_eq_true_eq]
            constructor
            · intro hZ'; exact Or.inr ⟨⟨e, he⟩, hZ', rfl⟩
            · rintro (⟨⟨_, hmem⟩, _, hEq⟩ | ⟨⟨_, _⟩, hZ', hEq⟩)
              · dsimp only at hEq; subst hEq; exact (he hmem).elim
              · subst hEq; exact hZ'
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases Finset.mem_map.mp h1 with ⟨⟨e₁, hJ1⟩, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨⟨e₂, hJ2⟩, _, hEq⟩
        dsimp only [Function.Embedding.coe_subtype] at hEq
        exact hJ2 (hEq ▸ hJ1)
      have ha_eq : fR a = fR ext0 := (isFullySymmetricBoolFun_iff_weight.mp hfR_sym) a ext0
        (by rw [ha, hw_ext S0, hS0, hZ]; omega)
      have hb_eq : fR b = fR ext1 := (isFullySymmetricBoolFun_iff_weight.mp hfR_sym) b ext1
        (by rw [hb, hw_ext S1, hS1, hZ]; omega)
      rw [ha_eq, hb_eq]
      have hres := hconst z (boolIndicator S0) (boolIndicator S1)
      rwa [restrictFun_apply, restrictFun_apply] at hres
    -- Induct on weight to show `fR a = fR (fun _ => false)` for all `a`.
    have hall_eq : ∀ w ≤ k.choose 2, ∀ a : EdgeIdx k → Bool, weight a = w →
        fR a = fR (fun _ => false) := by
      intro w
      induction w with
      | zero =>
        intro _ a ha
        exact (isFullySymmetricBoolFun_iff_weight.mp hfR_sym) a (fun _ => false)
          (by rw [ha]; simp [weight])
      | succ w ih =>
        intro hw a ha
        obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (EdgeIdx k))) (n := w)
          (by rw [Finset.card_univ, card_edgeIdx]; omega)
        have hbw : weight (boolIndicator S) = w := by
          unfold weight; convert hS; ext e; simp [boolIndicator_apply]
        rw [← hstep w (by omega) (boolIndicator S) a hbw ha]
        exact ih (by omega) (boolIndicator S) hbw
    obtain ⟨a, b, hab⟩ := hfR_nc
    have hwa : weight a ≤ k.choose 2 := by
      rw [← card_edgeIdx k]; exact Finset.card_le_univ _
    have hwb : weight b ≤ k.choose 2 := by
      rw [← card_edgeIdx k]; exact Finset.card_le_univ _
    exact hab ((hall_eq _ hwa a rfl).trans (hall_eq _ hwb b rfl).symm)
  obtain ⟨z, hz_sym, x₁, x₂, hxz_ne⟩ := hex_z
  -- Apply Theorem 4.16 (`totalDegree_ge_prime_sub_one_of_fullySymmetric`) on `J` (`|J| = p - 1`).
  have hcardJ : Fintype.card {e : EdgeIdx k // e ∈ J} = m := by rw [Fintype.card_coe, hJ_card]
  have hdeg_ge : p - 1 ≤ totalDegree (restrictFun fR J z) :=
    totalDegree_ge_prime_sub_one_of_fullySymmetric
      (fun x => by rw [restrictFun_apply]; exact hfR_01 _)
      hz_sym ⟨x₁, x₂, hxz_ne⟩ hp (by rw [hcardJ]; omega)
  have hdeg_le : totalDegree (restrictFun fR J z) ≤ m := by
    have := totalDegree_le_card (restrictFun fR J z)
    rwa [hcardJ] at this
  have hdeg_eq : totalDegree (restrictFun fR J z) = m := le_antisymm hdeg_le hdeg_ge
  have hgz_ne : restrictFun fR J z ≠ 0 := by
    intro h0
    have h1 := congrFun h0 x₁
    have h2 := congrFun h0 x₂
    exact hxz_ne (h1.trans h2.symm)
  obtain ⟨U, hUcard, hUmob⟩ := exists_card_eq_totalDegree_mobiusCoeff_ne_zero hgz_ne
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U (by rw [hUcard, hdeg_eq, hcardJ])
  rw [hU_univ] at hUmob
  obtain ⟨T, _, hSmob⟩ := exists_mobiusCoeff_ne_zero_of_restrictFun hUmob
  let S : Finset (EdgeIdx k) :=
    (Finset.univ : Finset {e : EdgeIdx k // e ∈ J}).map (Function.Embedding.subtype _) ∪ T
  refine ⟨graphOfEdgeSet S, ?_, ?_⟩
  · apply (hΦR_alt _).mp
    rwa [← mobiusCoeff_graphBoolFun_eq_altEnum]
  · rw [hasSubgraphCopy_iff_exists_emb]
    refine ⟨Fin.castLEEmb hℓ_le_k, fun u v huv => ?_⟩
    have hne : Fin.castLE hℓ_le_k u ≠ Fin.castLE hℓ_le_k v :=
      (Fin.castLE_injective hℓ_le_k).ne huv
    have hed : ¬s(Fin.castLE hℓ_le_k u, Fin.castLE hℓ_le_k v).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using hne
    have hmemKℓ : ⟨s(Fin.castLE hℓ_le_k u, Fin.castLE hℓ_le_k v), hed⟩ ∈ hKℓ_edges :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, huv, rfl⟩
    have hmemJ : ⟨s(Fin.castLE hℓ_le_k u, Fin.castLE hℓ_le_k v), hed⟩ ∈ J :=
      Finset.mem_union_left Tadd hmemKℓ
    have hmemS : ⟨s(Fin.castLE hℓ_le_k u, Fin.castLE hℓ_le_k v), hed⟩ ∈ S :=
      Finset.mem_union_left T (Finset.mem_map.mpr ⟨⟨_, hmemJ⟩, Finset.mem_univ _, rfl⟩)
    exact (graphOfEdgeSet_adj S).mpr ⟨hne, Finset.mem_map.mpr ⟨_, hmemS, rfl⟩⟩

/-- Bertrand's Postulate corollary of Theorem 4.17: for every `k ≥ 2` and every fully symmetric,
non-`k`-trivial graph property `Φ` over a characteristic-`0` commutative ring, there is a
`k`-vertex graph `H` with `Φ↓(H) ≠ 0` containing a clique `K_ℓ` of size `ℓ ≥ k / 2`. -/
theorem alternating_enumerator_symmetric_bertrand {R : Type*} [CommRing R] [CharZero R] {k : ℕ}
    (hk : 2 ≤ k) (Φ : GraphInvariant R) (hprop : Φ.IsGraphProperty)
    (hsym : Φ.IsFullySymmetricOn k) (hnt : ¬Φ.IsKTrivial k) :
    ∃ (H : SimpleGraph (Fin k)) (ℓ : ℕ),
      (k : ℝ) / 2 ≤ (ℓ : ℝ) ∧ Φ.altEnum H ≠ 0 ∧
        HasSubgraphCopy (⊤ : SimpleGraph (Fin ℓ)) H := by
  let ℓ : ℕ := (k + 1) / 2
  have hℓ_ge : (k : ℝ) / 2 ≤ (ℓ : ℝ) := by
    have : k ≤ 2 * ℓ := by dsimp [ℓ]; omega
    have hR : (k : ℝ) ≤ (2 * ℓ : ℕ) := by exact_mod_cast this
    push_cast at hR
    linarith
  have hex_p : ∃ p : ℕ, p.Prime ∧ ℓ.choose 2 + 1 ≤ p ∧ p ≤ k.choose 2 + 1 := by
    by_cases hk4 : k < 4
    · rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exact ⟨2, Nat.prime_two, by decide, by decide⟩
      · exact ⟨3, Nat.prime_three, by decide, by decide⟩
    · let n : ℕ := (k.choose 2 + 1) / 2
      have hn : n ≠ 0 := by
        have hch : 6 ≤ k.choose 2 := by
          have : (4 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
          exact le_trans (by decide : 6 ≤ (4 : ℕ).choose 2) this
        omega
      obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
      refine ⟨p, hp, ?_, by omega⟩
      -- Show `ℓ.choose 2 ≤ n`, hence `ℓ.choose 2 + 1 ≤ p`.
      have hℓ_le : 2 * ℓ ≤ k + 1 := by dsimp [ℓ]; omega
      have h2k : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h2ℓ : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
      have hineq : 4 * (2 * ℓ.choose 2) ≤ 4 * k.choose 2 := by
        rw [h2ℓ]
        have h1 : 4 * (ℓ * (ℓ - 1)) = (2 * ℓ) * (2 * ℓ - 2) := by
          cases ℓ with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
            rw [hsub]; ring
        rw [h1]
        have h2 : (2 * ℓ) * (2 * ℓ - 2) ≤ (k + 1) * (k - 1) :=
          Nat.mul_le_mul hℓ_le (by omega)
        have h3 : (k + 1) * (k - 1) ≤ 2 * (k * (k - 1)) := by
          calc (k + 1) * (k - 1) ≤ (2 * k) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
            _ = 2 * (k * (k - 1)) := by ring
        linarith
      have hℓ_lt_n : ℓ.choose 2 ≤ n := by omega
      omega
  obtain ⟨p, hp, hℓp, hpk⟩ := hex_p
  obtain ⟨H, hHne, hHsub⟩ :=
    alternating_enumerator_symmetric hk hp hℓp hpk Φ hprop hsym hnt
  exact ⟨H, ℓ, hℓ_ge, hHne, hHsub⟩

end FullySymmetric

/-! ### Section 4.4: Invariants with Few Distinct Hamming Weights -/

section HammingWeights

/-- Negating every edge bit complements the graph `K_k[a]`. -/
private theorem graphOfBits_not {k : ℕ} (a : EdgeIdx k → Bool) :
    graphOfBits (fun e => !a e) = (graphOfBits a)ᶜ := by
  ext u v
  simp only [graphOfBits_adj, SimpleGraph.compl_adj, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, Bool.not_eq_true']
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    constructor
    · rintro ⟨x, hx, hax, hxuv⟩ ⟨y, hy, hay, hyuv⟩
      have hxy : (⟨x, hx⟩ : EdgeIdx k) = ⟨y, hy⟩ := Subtype.ext (hxuv.trans hyuv.symm)
      rw [hxy, hay] at hax
      exact Bool.noConfusion hax
    · intro hnot
      refine ⟨s(u, v), hed, ?_, rfl⟩
      cases ha : a ⟨s(u, v), hed⟩
      · rfl
      · exfalso; exact hnot ⟨s(u, v), hed, ha, rfl⟩

/-- **Fact 4.22 (`fact:deg-complement`)**: For any graph invariant `Φ` over a commutative ring `R`,
`deg(q_Φ) = deg(q_{Φ̄})`. -/
theorem totalDegree_compl {R : Type*} [CommRing R] (Φ : GraphInvariant R) (k : ℕ) :
    totalDegree (graphBoolFun Φ.compl k) = totalDegree (graphBoolFun Φ k) := by
  have hfun : graphBoolFun Φ.compl k = fun a => graphBoolFun Φ k (fun e => !a e) := by
    funext a
    simp [graphBoolFun_apply, GraphInvariant.compl_toFun, graphOfBits_not]
  rw [hfun]
  exact totalDegree_comp_not (graphBoolFun Φ k)

/-- Edge count of the complement graph `Gᶜ` on `Fin k` is `k.choose 2 - |E(G)|`. -/
private theorem card_edgeFinset_compl {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    Gᶜ.edgeFinset.card = k.choose 2 - G.edgeFinset.card := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      have h1' : G.Adj u v := SimpleGraph.mem_edgeFinset.mp h1
      have h2' : Gᶜ.Adj u v := SimpleGraph.mem_edgeFinset.mp h2
      exact h2'.2 h1'
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin k)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv, em]
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = k.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin k)
  omega

/-- Every edge count of a `k`-vertex graph is at most `k.choose 2`. -/
private theorem card_edgeFinset_le_choose_two {k : ℕ} (G : SimpleGraph (Fin k))
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ k.choose 2 := by
  classical
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin k)).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      exact SimpleGraph.mem_edgeFinset.mpr huv.ne
  have hle := Finset.card_le_card hsub
  simpa [Fintype.card_fin] using
    hle.trans_eq (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin k))

/-- Complementing an invariant preserves the avoided Hamming-weight count `β_Φ(k)`. -/
theorem avoidedHW_compl {R : Type*} [Zero R] (Φ : GraphInvariant R) (k : ℕ) :
    Φ.compl.avoidedHW k = Φ.avoidedHW k := by
  classical
  have hcard : (Φ.compl.hwSet k).card = (Φ.hwSet k).card := by
    refine Finset.card_nbij' (fun w => k.choose 2 - w) (fun w => k.choose 2 - w) ?_ ?_ ?_ ?_
    · intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, hGne, rfl⟩
      refine GraphInvariant.mem_hwSet_iff.mpr ⟨Gᶜ, by simpa [GraphInvariant.compl_toFun] using hGne,
        ?_⟩
      convert card_edgeFinset_compl G
    · intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, hGne, rfl⟩
      refine GraphInvariant.mem_hwSet_iff.mpr ⟨Gᶜ, by simpa using hGne, ?_⟩
      convert card_edgeFinset_compl G
    · intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, _, rfl⟩
      have hle : G.edgeFinset.card ≤ k.choose 2 := card_edgeFinset_le_choose_two G
      dsimp only; omega
    · intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, _, rfl⟩
      have hle : G.edgeFinset.card ≤ k.choose 2 := card_edgeFinset_le_choose_two G
      dsimp only; omega
  rw [GraphInvariant.avoidedHW_eq, GraphInvariant.avoidedHW_eq, hcard]

/-- **Fact 4.23 (`fact:beta-phi-complement`)**: If `Φ` is not `k`-trivial, then there is a
`k`-vertex graph `F` with `|E(F)| ≤ β_Φ(k) / 2` such that `Φ(F) ≠ 0` or `Φ̄(F) ≠ 0`. -/
theorem exists_small_edge_of_avoidedHW {R : Type*} [Zero R] {k : ℕ} (Φ : GraphInvariant R)
    (hnt : ¬Φ.IsKTrivial k) :
    ∃ F : SimpleGraph (Fin k),
      2 * (by classical exact F.edgeFinset.card) ≤ Φ.avoidedHW k ∧
        (Φ.toFun k F ≠ 0 ∨ Φ.compl.toFun k F ≠ 0) := by
  classical
  have hne : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0 := by
    by_contra! hall
    exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨0, hall⟩)
  obtain ⟨G₀, hG₀⟩ := hne
  have hhw_ne : (Φ.hwSet k).Nonempty :=
    ⟨G₀.edgeFinset.card, GraphInvariant.mem_hwSet_iff.mpr ⟨G₀, hG₀, rfl⟩⟩
  have hhw_sub : Φ.hwSet k ⊆ Finset.range (k.choose 2 + 1) := by
    intro w hw
    rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G))
  let m : ℕ := k.choose 2
  let b : ℕ := Φ.avoidedHW k
  have hb_eq : b = m + 1 - (Φ.hwSet k).card := by
    dsimp [b]
    rw [GraphInvariant.avoidedHW_eq, ite_eq_right (Finset.card_pos.mpr hhw_ne).ne']
  let t : ℕ := b / 2
  by_cases htm : m ≤ 2 * t
  · -- Then every weight `w ≤ m` has `w ≤ t` or `m - w ≤ t`.
    have hw0_le : G₀.edgeFinset.card ≤ m := card_edgeFinset_le_choose_two G₀
    by_cases h1 : G₀.edgeFinset.card ≤ t
    · exact ⟨G₀, by change 2 * G₀.edgeFinset.card ≤ b; omega, Or.inl hG₀⟩
    · refine ⟨G₀ᶜ, ?_, Or.inr (by simpa using hG₀)⟩
      have hc : G₀ᶜ.edgeFinset.card = m - G₀.edgeFinset.card := card_edgeFinset_compl G₀
      convert (show 2 * G₀ᶜ.edgeFinset.card ≤ b by omega)
  · -- Otherwise `S₁ = {0, ..., t}` and `S₂ = {m - t, ..., m}` are disjoint, size `2(t + 1) > b`.
    let S₁ : Finset ℕ := Finset.range (t + 1)
    let S₂ : Finset ℕ := (Finset.range (t + 1)).image (fun i => m - i)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x < t + 1 := Finset.mem_range.mp hx1
      rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
      have h2 : i < t + 1 := Finset.mem_range.mp hi
      omega
    have hS₂_card : S₂.card = t + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro i hi j hj hEq
        have hi' : i < t + 1 := Finset.mem_range.mp hi
        have hj' : j < t + 1 := Finset.mem_range.mp hj
        dsimp only at hEq
        omega
    have hunion_sub : S₁ ∪ S₂ ⊆ Finset.range (m + 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · have := Finset.mem_range.mp hx1; exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
        exact Finset.mem_range.mpr (by omega)
    have hunion_card : (S₁ ∪ S₂).card = 2 * t + 2 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hS₂_card]; omega
    have hnot_sub : ¬(S₁ ∪ S₂ ⊆ Finset.range (m + 1) \ Φ.hwSet k) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [hunion_card, Finset.card_sdiff_of_subset hhw_sub, Finset.card_range] at hle
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨w, hw_mem, hw_not_sdiff⟩ := hnot_sub
    have hw_hw : w ∈ Φ.hwSet k := by
      by_contra hnot
      exact hw_not_sdiff (Finset.mem_sdiff.mpr ⟨hunion_sub hw_mem, hnot⟩)
    rcases GraphInvariant.mem_hwSet_iff.mp hw_hw with ⟨G, hGne, hGw⟩
    rcases Finset.mem_union.mp hw_mem with hw1 | hw2
    · have := Finset.mem_range.mp hw1
      exact ⟨G, by change 2 * G.edgeFinset.card ≤ b; omega, Or.inl hGne⟩
    · rcases Finset.mem_image.mp hw2 with ⟨i, hi, hiw⟩
      have hi' : i < t + 1 := Finset.mem_range.mp hi
      have hGle : G.edgeFinset.card ≤ m := card_edgeFinset_le_choose_two G
      refine ⟨Gᶜ, ?_, Or.inr (by simpa using hGne)⟩
      have hc : Gᶜ.edgeFinset.card = m - G.edgeFinset.card := card_edgeFinset_compl G
      convert (show 2 * Gᶜ.edgeFinset.card ≤ b by omega)

/-- Helper: product of two low-degree functions lies in the summed low-degree space. -/
private theorem mul_mem_lowDegree {R : Type*} [CommRing R] {ι : Type*}
    {D₁ D₂ : ℕ} {f g : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι D₁) (hg : g ∈ lowDegree R ι D₂) :
    (fun x => f x * g x) ∈ lowDegree R ι (D₁ + D₂) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S₁, hS₁, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S₂, hS₂, rfl⟩ := hg
      have hmul : (fun x => monomial R S₁ x * monomial R S₂ x) = monomial R (S₁ ∪ S₂) := by
        funext x
        simp only [monomial_apply]
        by_cases h1 : ∀ i ∈ S₁, x i = true <;> by_cases h2 : ∀ i ∈ S₂, x i = true
        · rw [ite_eq_left h1, ite_eq_left h2, mul_one,
            ite_eq_left (fun i hi => (Finset.mem_union.mp hi).elim (h1 i) (h2 i))]
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
            ite_eq_right (fun h => h2 (fun i hi => h i (Finset.mem_union_right S₁ hi)))]
        · rw [ite_eq_right h1, ite_eq_left h2, zero_mul,
            ite_eq_right (fun h => h1 (fun i hi => h i (Finset.mem_union_left S₂ hi)))]
        · rw [ite_eq_right h1, ite_eq_right h2, zero_mul,
            ite_eq_right (fun h => h1 (fun i hi => h i (Finset.mem_union_left S₂ hi)))]
      rw [hmul]
      exact Submodule.subset_span
        ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁ hS₂), rfl⟩
    | zero =>
      have : (fun x => monomial R S₁ x * (0 : (ι → Bool) → R) x) = 0 := by funext x; simp
      rw [this]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have : (fun x => monomial R S₁ x * (g₁ + g₂) x) =
          (fun x => monomial R S₁ x * g₁ x) + (fun x => monomial R S₁ x * g₂ x) := by
        funext x; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ ih₁ ih₂
    | smul a g _ ih =>
      have : (fun x => monomial R S₁ x * (a • g) x) = a • (fun x => monomial R S₁ x * g x) := by
        funext x; simp [mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ a ih
  | zero =>
    have : (fun x => (0 : (ι → Bool) → R) x * g x) = 0 := by funext x; simp
    rw [this]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    have : (fun x => (f₁ + f₂) x * g x) =
        (fun x => f₁ x * g x) + (fun x => f₂ x * g x) := by
      funext x; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ ih₁ ih₂
  | smul a f _ ih =>
    have : (fun x => (a • f) x * g x) = a • (fun x => f x * g x) := by
      funext x; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ a ih

/-- Core symmetrization degree lower bound for a graph invariant `Ψ` over a characteristic-`0`
field `F` having a nonzero graph `F₀` with `r = |E(F₀)|`: `β_Ψ(k) ≤ deg(q_Ψ) + r`. -/
private theorem avoidedHW_le_totalDegree_add_edgeCard {F : Type*} [Field F] [CharZero F] {k : ℕ}
    (Ψ : GraphInvariant F) (F₀ : SimpleGraph (Fin k))
    (hF₀ : Ψ.toFun k F₀ ≠ 0) :
    Ψ.avoidedHW k ≤ totalDegree (graphBoolFun Ψ k) + (by classical exact F₀.edgeFinset.card) := by
  classical
  let m : ℕ := k.choose 2
  let r : ℕ := F₀.edgeFinset.card
  let S : Finset (EdgeIdx k) := F₀.edgeFinset.subtype (fun e => ¬e.IsDiag)
  have hFS : graphOfEdgeSet S = F₀ := by
    ext u v
    simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_subtype, S,
      SimpleGraph.mem_edgeFinset, Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨_, e, _, he, heuv⟩; rw [heuv] at he; exact he
    · intro huv; exact ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩
  have hScard : S.card = r := by
    rw [← card_edgeFinset_graphOfEdgeSet S]
    congr 1; ext e; simp [hFS]
  let g : (EdgeIdx k → Bool) → F := fun a => graphBoolFun Ψ k a * monomial F S a
  have hg_low : g ∈ lowDegree F (EdgeIdx k) (totalDegree (graphBoolFun Ψ k) + r) := by
    rw [← hScard]
    exact mul_mem_lowDegree (mem_lowDegree_totalDegree (graphBoolFun Ψ k))
      (Submodule.subset_span ⟨S, Set.mem_ofPred.mpr le_rfl, rfl⟩)
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hg_low
  -- `q(r) ≠ 0`, so `q ≠ 0`.
  have hqr_ne : q.eval (r : F) ≠ 0 := by
    have hr_le : r ≤ Fintype.card (EdgeIdx k) := by
      rw [card_edgeIdx]; exact card_edgeFinset_le_choose_two F₀
    rw [hq_eval r hr_le, layerAverage, Finset.expect_eq_sum_div_card]
    have hsum_eq : ∑ a ∈ Finset.univ.filter (fun a : EdgeIdx k → Bool => weight a = r), g a =
        Ψ.toFun k F₀ := by
      have hind_mem : boolIndicator S ∈
          Finset.univ.filter (fun a : EdgeIdx k → Bool => weight a = r) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold weight
        rw [← hScard]
        congr 1; ext e; simp [boolIndicator_apply]
      rw [Finset.sum_eq_single (boolIndicator S)]
      · simp only [g, graphBoolFun_apply, graphOfBits_boolIndicator, hFS, monomial_apply,
          boolIndicator_apply]
        have hall : ∀ i ∈ S, (decide (i ∈ S) : Bool) = true := fun i hi => by simp [hi]
        rw [ite_eq_left hall, mul_one]
      · intro a ha hne
        have hwa : weight a = r := (Finset.mem_filter.mp ha).2
        simp only [g, monomial_apply]
        have hnot : ¬∀ i ∈ S, a i = true := by
          intro hall
          apply hne
          have hsub : S ⊆ Finset.univ.filter (fun i : EdgeIdx k => a i = true) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
          have heq_set : S = Finset.univ.filter (fun i : EdgeIdx k => a i = true) :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hScard]; exact hwa.le)
          funext i
          rw [boolIndicator_apply]
          cases hai : a i
          · simp [show i ∉ S from by rw [heq_set]; simp [hai]]
          · simp [show i ∈ S from by rw [heq_set]; simp [hai]]
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact (h hind_mem).elim
    rw [hsum_eq]
    have hcard_pos : 0 < (Finset.univ.filter fun a : EdgeIdx k → Bool => weight a = r).card := by
      refine Finset.card_pos.mpr ⟨boolIndicator S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      unfold weight; rw [← hScard]; congr 1; ext e; simp [boolIndicator_apply]
    exact div_ne_zero hF₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hq_ne : q ≠ 0 := fun h0 => hqr_ne (by simp [h0])
  -- Every avoided Hamming weight `w ∈ {0, ..., m} \ hw_k(Ψ)` is a root of `q`.
  let roots : Finset F := (Finset.range (m + 1) \ Ψ.hwSet k).image (Nat.cast : ℕ → F)
  have hroots_card : roots.card = Ψ.avoidedHW k := by
    have hhw_ne : (Ψ.hwSet k).Nonempty :=
      ⟨r, GraphInvariant.mem_hwSet_iff.mpr ⟨F₀, hF₀, rfl⟩⟩
    have hhw_sub : Ψ.hwSet k ⊆ Finset.range (m + 1) := by
      intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G))
    rw [Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_sdiff_of_subset hhw_sub, Finset.card_range, GraphInvariant.avoidedHW_eq,
      ite_eq_right (Finset.card_pos.mpr hhw_ne).ne']
  have hroots_zero : ∀ x ∈ roots, q.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwm, hwnot⟩
    have hw_le : w ≤ Fintype.card (EdgeIdx k) := by
      rw [card_edgeIdx]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hwm)
    rw [hq_eval w hw_le, layerAverage, Finset.expect_eq_sum_div_card]
    have hsum0 : ∑ a ∈ Finset.univ.filter (fun a : EdgeIdx k → Bool => weight a = w), g a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hwa : weight a = w := (Finset.mem_filter.mp ha).2
      have hzero : graphBoolFun Ψ k a = 0 := by
        by_contra hne0
        apply hwnot
        have hne0' : Ψ.toFun k (graphOfBits a) ≠ 0 := by rwa [← graphBoolFun_apply]
        refine GraphInvariant.mem_hwSet_iff.mpr ⟨graphOfBits a, hne0', ?_⟩
        convert (by
          rw [← weight_bitsOfGraph (graphOfBits a), bitsOfGraph_graphOfBits, hwa] :
            (graphOfBits a).edgeFinset.card = w)
      simp only [g, hzero, zero_mul]
    rw [hsum0, zero_div]
  have hle_deg : roots.card ≤ q.natDegree := by
    have hsub : roots ⊆ q.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hroots_zero x hx))
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
  rw [hroots_card] at hle_deg
  exact hle_deg.trans hq_deg

/-- **Theorem 4.21 (`thm:alternating-enumerator-hw`, Part 1)**:
For any graph invariant `Φ` over a characteristic-`0` field `F` that is not `k`-trivial, there is a
`k`-vertex graph `H` with `Φ↓(H) ≠ 0` and `|E(H)| ≥ β_Φ(k) / 2`. -/
theorem alternating_enumerator_hw {F : Type*} [Field F] [CharZero F] {k : ℕ}
    (Φ : GraphInvariant F) (hnt : ¬Φ.IsKTrivial k) :
    ∃ H : SimpleGraph (Fin k),
      (Φ.avoidedHW k : ℝ) / 2 ≤ (by classical exact (H.edgeFinset.card : ℝ)) ∧
        Φ.altEnum H ≠ 0 := by
  classical
  obtain ⟨F₀, hF₀_edge, hF₀_ne⟩ := exists_small_edge_of_avoidedHW Φ hnt
  have hdeg_ge : Φ.avoidedHW k ≤ 2 * totalDegree (graphBoolFun Φ k) := by
    rcases hF₀_ne with h1 | h2
    · have h := avoidedHW_le_totalDegree_add_edgeCard Φ F₀ h1
      omega
    · have h := avoidedHW_le_totalDegree_add_edgeCard Φ.compl F₀ h2
      rw [avoidedHW_compl, totalDegree_compl] at h
      omega
  have hne_exists : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0 := by
    by_contra! hall
    exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨0, hall⟩)
  obtain ⟨H, hHcard, hHne⟩ :=
    (totalDegree_graphBoolFun_ge_iff_of_ne_zero Φ hne_exists).mp
      (show (Φ.avoidedHW k + 1) / 2 ≤ totalDegree (graphBoolFun Φ k) by omega)
  refine ⟨H, ?_, hHne⟩
  have h2 : Φ.avoidedHW k ≤ 2 * H.edgeFinset.card := by omega
  have h2R : (Φ.avoidedHW k : ℝ) ≤ (2 * H.edgeFinset.card : ℕ) := by exact_mod_cast h2
  push_cast at h2R
  linarith

/-- **Theorem 4.21 (`thm:alternating-enumerator-hw`, Part 2)**:
For a non-negative `ℚ`-valued graph invariant `Φ` that is not `k`-trivial, there is a `k`-vertex
graph `H` with `Φ↓(H) ≠ 0` and `|E(H)| ≥ β_Φ(k)`. -/
theorem alternating_enumerator_hw_nonneg {k : ℕ} (Φ : GraphInvariant ℚ)
    (hnn : ∀ G : SimpleGraph (Fin k), 0 ≤ Φ.toFun k G) (hnt : ¬Φ.IsKTrivial k) :
    ∃ H : SimpleGraph (Fin k),
      Φ.avoidedHW k ≤ (by classical exact H.edgeFinset.card) ∧ Φ.altEnum H ≠ 0 := by
  classical
  have hne : ∃ F₀ : SimpleGraph (Fin k), Φ.toFun k F₀ ≠ 0 := by
    by_contra! hall
    exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨0, hall⟩)
  obtain ⟨F₀, hF₀⟩ := hne
  have hF₀_pos : 0 < Φ.toFun k F₀ := lt_of_le_of_ne (hnn F₀) hF₀.symm
  let m : ℕ := k.choose 2
  let r : ℕ := F₀.edgeFinset.card
  obtain ⟨q, hq_deg, hq_eval⟩ :=
    exists_natDegree_le_eval_eq_layerAverage (mem_lowDegree_totalDegree (graphBoolFun Φ k))
  -- `q(r) > 0` since every term in layer `r` is non-negative and `F₀` contributes `> 0`.
  have hqr_ne : q.eval (r : ℚ) ≠ 0 := by
    have hr_le : r ≤ Fintype.card (EdgeIdx k) := by
      rw [card_edgeIdx]; exact card_edgeFinset_le_choose_two F₀
    rw [hq_eval r hr_le, layerAverage, Finset.expect_eq_sum_div_card]
    let L : Finset (EdgeIdx k → Bool) := Finset.univ.filter fun a => weight a = r
    have hmem : bitsOfGraph F₀ ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_bitsOfGraph F₀⟩
    have hsum_pos : 0 < ∑ a ∈ L, graphBoolFun Φ k a := by
      have hterm_le : graphBoolFun Φ k (bitsOfGraph F₀) ≤ ∑ a ∈ L, graphBoolFun Φ k a :=
        Finset.single_le_sum (fun a _ => by rw [graphBoolFun_apply]; exact hnn (graphOfBits a)) hmem
      have hval : graphBoolFun Φ k (bitsOfGraph F₀) = Φ.toFun k F₀ := by
        simp [graphBoolFun_apply, graphOfBits_bitsOfGraph]
      linarith
    have hcard_pos : (0 : ℚ) < (L.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
    exact (div_pos hsum_pos hcard_pos).ne'
  have hq_ne : q ≠ 0 := fun h0 => hqr_ne (by simp [h0])
  let roots : Finset ℚ := (Finset.range (m + 1) \ Φ.hwSet k).image (Nat.cast : ℕ → ℚ)
  have hroots_card : roots.card = Φ.avoidedHW k := by
    have hhw_ne : (Φ.hwSet k).Nonempty :=
      ⟨r, GraphInvariant.mem_hwSet_iff.mpr ⟨F₀, hF₀, rfl⟩⟩
    have hhw_sub : Φ.hwSet k ⊆ Finset.range (m + 1) := by
      intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨G, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G))
    rw [Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_sdiff_of_subset hhw_sub, Finset.card_range, GraphInvariant.avoidedHW_eq,
      ite_eq_right (Finset.card_pos.mpr hhw_ne).ne']
  have hroots_zero : ∀ x ∈ roots, q.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwm, hwnot⟩
    have hw_le : w ≤ Fintype.card (EdgeIdx k) := by
      rw [card_edgeIdx]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hwm)
    rw [hq_eval w hw_le, layerAverage, Finset.expect_eq_sum_div_card]
    have hsum0 : ∑ a ∈ Finset.univ.filter (fun a : EdgeIdx k → Bool => weight a = w),
        graphBoolFun Φ k a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hwa : weight a = w := (Finset.mem_filter.mp ha).2
      by_contra hne0
      apply hwnot
      have hne0' : Φ.toFun k (graphOfBits a) ≠ 0 := by rwa [← graphBoolFun_apply]
      refine GraphInvariant.mem_hwSet_iff.mpr ⟨graphOfBits a, hne0', ?_⟩
      convert (by
        rw [← weight_bitsOfGraph (graphOfBits a), bitsOfGraph_graphOfBits, hwa] :
          (graphOfBits a).edgeFinset.card = w)
    rw [hsum0, zero_div]
  have hle_deg : roots.card ≤ q.natDegree := by
    have hsub : roots ⊆ q.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hroots_zero x hx))
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
  rw [hroots_card] at hle_deg
  exact (totalDegree_graphBoolFun_ge_iff_of_ne_zero Φ ⟨F₀, hF₀⟩).mp (hle_deg.trans hq_deg)

end HammingWeights

/-! ### Section 4.5: Invariants with Small Image -/

section SmallImage

/-- **Lemma 4.26 (`lem:alternating-enumerator-small-image`)**:
Let `Φ` be a non-`k`-trivial graph invariant over a field `F`, `τ : F → F`, `Ψ = Φ.relabel τ`, and
`F₀` a `k`-vertex graph with `Ψ↓(F₀) ≠ 0`. Then there is a `k`-vertex graph `H` with `Φ↓(H) ≠ 0`
and `|E(H)| ≥ |E(F₀)| / ι_Φ(k)` (equivalently `|E(F₀)| ≤ |E(H)| * ι_Φ(k)`). -/
theorem alternating_enumerator_small_image {F : Type*} [Field F] {k : ℕ}
    (Φ : GraphInvariant F) (hnt : ¬Φ.IsKTrivial k) (τ : F → F)
    (F₀ : SimpleGraph (Fin k)) (hF₀ : (Φ.relabel τ).altEnum F₀ ≠ 0) :
    ∃ H : SimpleGraph (Fin k),
      Φ.altEnum H ≠ 0 ∧
        (by classical exact F₀.edgeFinset.card) ≤
          (by classical exact H.edgeFinset.card) * Φ.imageSizeSubOne k ∧
        (by classical exact (F₀.edgeFinset.card : ℝ)) / (Φ.imageSizeSubOne k : ℝ) ≤
          (by classical exact (H.edgeFinset.card : ℝ)) := by
  classical
  have himg_eq : Finset.univ.image (graphBoolFun Φ k) = Φ.imageFinset k := by
    ext a
    rw [Finset.mem_image, GraphInvariant.mem_imageFinset_iff]
    constructor
    · rintro ⟨x, _, rfl⟩; exact ⟨graphOfBits x, (graphBoolFun_apply Φ x).symm⟩
    · rintro ⟨G, rfl⟩
      exact ⟨bitsOfGraph G, Finset.mem_univ _,
        by simp [graphBoolFun_apply, graphOfBits_bitsOfGraph]⟩
  have hcomp : graphBoolFun (Φ.relabel τ) k = fun a => τ (graphBoolFun Φ k a) := by
    funext a; simp [graphBoolFun_apply, GraphInvariant.relabel_toFun]
  have hdeg_le : totalDegree (graphBoolFun (Φ.relabel τ) k) ≤
      totalDegree (graphBoolFun Φ k) * Φ.imageSizeSubOne k := by
    rw [hcomp, GraphInvariant.imageSizeSubOne_eq, ← himg_eq]
    exact totalDegree_comp_le_mul_card_image_sub_one (graphBoolFun Φ k) τ
  have hF₀_le : F₀.edgeFinset.card ≤ totalDegree (graphBoolFun (Φ.relabel τ) k) := by
    have hne : ∃ G : SimpleGraph (Fin k), (Φ.relabel τ).toFun k G ≠ 0 := by
      by_contra! hall
      have h0 : (Φ.relabel τ).altEnum F₀ = 0 := by
        rw [(Φ.relabel τ).altEnum_eq_sum_sub]
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [GraphInvariant.eval_fin, hall, mul_zero]
      exact hF₀ h0
    exact (totalDegree_graphBoolFun_ge_iff_of_ne_zero (Φ.relabel τ) hne).mpr ⟨F₀, le_rfl, hF₀⟩
  have hne_Φ : ∃ G : SimpleGraph (Fin k), Φ.toFun k G ≠ 0 := by
    by_contra! hall
    exact hnt (GraphInvariant.isKTrivial_iff.mpr ⟨0, hall⟩)
  obtain ⟨H, hHcard, hHne⟩ :=
    (totalDegree_graphBoolFun_ge_iff_of_ne_zero Φ hne_Φ).mp le_rfl
  have hiota_pos : 0 < Φ.imageSizeSubOne k :=
    GraphInvariant.imageSizeSubOne_pos_of_not_isKTrivial hnt
  have hmul : F₀.edgeFinset.card ≤ H.edgeFinset.card * Φ.imageSizeSubOne k :=
    (hF₀_le.trans hdeg_le).trans (Nat.mul_le_mul_right _ hHcard)
  refine ⟨H, hHne, hmul, ?_⟩
  have hiotaR : (0 : ℝ) < (Φ.imageSizeSubOne k : ℝ) := Nat.cast_pos.mpr hiota_pos
  rw [div_le_iff₀ hiotaR]
  have hmulR : (F₀.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card * Φ.imageSizeSubOne k : ℕ) := by
    exact_mod_cast hmul
  simpa using hmulR

/-- **Corollary 4.28 (`cor:alternating-enumerator-monotone-small-image`)**:
Let `k ≥ 1` and let `Φ` be a monotone, non-`k`-trivial `ℚ`-valued graph invariant. Then there is a
`k`-vertex graph `H` with `Φ↓(H) ≠ 0` and `|E(H)| ≥ k^2 / (16 · ι_Φ(k))`. -/
theorem alternating_enumerator_monotone_small_image {k : ℕ} (hk : 1 ≤ k)
    (Φ : GraphInvariant ℚ) (hmono : Φ.IsMonotoneInvOn k) (hnt : ¬Φ.IsKTrivial k) :
    ∃ H : SimpleGraph (Fin k),
      Φ.altEnum H ≠ 0 ∧
        (k : ℝ) ^ 2 / (16 * (Φ.imageSizeSubOne k : ℝ)) ≤
          (by classical exact (H.edgeFinset.card : ℝ)) := by
  classical
  have hmono' := GraphInvariant.isMonotoneInvOn_iff.mp hmono
  let a : ℚ := Φ.toFun k ⊥
  let τ : ℚ → ℚ := fun b => if b = a then 1 else 0
  let Ψ : GraphInvariant ℚ := Φ.relabel τ
  have hΨ_prop : Ψ.IsGraphProperty := by
    rw [GraphInvariant.isGraphProperty_iff]
    intro m G
    simp only [Ψ, GraphInvariant.relabel_toFun, τ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hΨ_mono : Ψ.IsMonotonePropOn k := by
    rw [GraphInvariant.isMonotonePropOn_iff]
    intro G₁ G₂ hle h1
    have hG₁a : Φ.toFun k G₁ = a := by
      simp only [Ψ, GraphInvariant.relabel_toFun, τ] at h1
      split_ifs at h1 with h
      · exact h
      · exact (zero_ne_one h1).elim
    have hle1 : Φ.toFun k G₁ ≤ Φ.toFun k G₂ := hmono' G₁ G₂ hle
    have hle2 : Φ.toFun k G₂ ≤ a := hmono' G₂ ⊥ bot_le
    have hG₂a : Φ.toFun k G₂ = a := le_antisymm hle2 (hG₁a ▸ hle1)
    simp [Ψ, τ, hG₂a]
  have hΨ_nt : ¬Ψ.IsKTrivial k := by
    obtain ⟨G₁, G₂, hne⟩ := GraphInvariant.not_isKTrivial_iff.mp hnt
    rw [GraphInvariant.not_isKTrivial_iff]
    by_cases h1 : Φ.toFun k G₁ = a
    · have h2 : Φ.toFun k G₂ ≠ a := fun h => hne (h1.trans h.symm)
      exact ⟨⊥, G₂, by simp [Ψ, τ, a, h2]⟩
    · exact ⟨⊥, G₁, by simp [Ψ, τ, a, h1]⟩
  obtain ⟨F₀, ℓ, hℓ, hF₀_ne, hF₀_sub⟩ :=
    alternating_enumerator_monotone_charZero hk Ψ hΨ_prop hΨ_mono hΨ_nt
  have hF₀_edges : ℓ * ℓ ≤ F₀.edgeFinset.card := by
    have := hF₀_sub.card_edgeFinset_le
    rwa [completeBipartiteGraph_card_edgeFinset] at this
  obtain ⟨H, hHne, _, hHdiv⟩ := alternating_enumerator_small_image Φ hnt τ F₀ hF₀_ne
  refine ⟨H, hHne, ?_⟩
  have hiota_pos : (0 : ℝ) < (Φ.imageSizeSubOne k : ℝ) :=
    Nat.cast_pos.mpr (GraphInvariant.imageSizeSubOne_pos_of_not_isKTrivial hnt)
  have hk16 : (k : ℝ) ^ 2 / 16 ≤ (F₀.edgeFinset.card : ℝ) := by
    have h1 : ((k : ℝ) / 4) ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
      exact pow_le_pow_left₀ hk0 hℓ.le 2
    have h2 : (ℓ : ℝ) ^ 2 ≤ (F₀.edgeFinset.card : ℝ) := by
      have : ((ℓ * ℓ : ℕ) : ℝ) ≤ (F₀.edgeFinset.card : ℝ) := by exact_mod_cast hF₀_edges
      simpa [sq] using this
    linarith [show ((k : ℝ) / 4) ^ 2 = (k : ℝ) ^ 2 / 16 by ring]
  calc (k : ℝ) ^ 2 / (16 * (Φ.imageSizeSubOne k : ℝ))
      = ((k : ℝ) ^ 2 / 16) / (Φ.imageSizeSubOne k : ℝ) := by ring
    _ ≤ (F₀.edgeFinset.card : ℝ) / (Φ.imageSizeSubOne k : ℝ) :=
        div_le_div_of_nonneg_right hk16 hiota_pos.le
    _ ≤ (H.edgeFinset.card : ℝ) := hHdiv

end SmallImage

end Papers.arxiv_2407_07051
