module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2403_10161.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Idempotents
import Papers.arxiv_2403_10161.Neighborhoods

/-!
# Generalized Zero-Divisor Graphs: Product Connectedness and Diameter

Formalization of swap-product connectedness, direct-product diameter bounds (Patil–Waphare's
theorem and its corollaries), and the $M_2(\mathbb{Z}_{21})$ diameter example from Anita Lande
and Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_10161.preconnected_genZeroDivisorGraph_swapProd_iff`
* `Papers.arxiv_2403_10161.connected_genZeroDivisorGraph_swapProd_iff`
* `Papers.arxiv_2403_10161.exists_mul_eq_zero_of_finite`
* `Papers.arxiv_2403_10161.connected_and_ediam_le_four_starZeroDivisorGraph_prod`
* `Papers.arxiv_2403_10161.connected_and_ediam_le_four_genZeroDivisorGraph_prod`
* Central projection corollary:
  `connected_and_ediam_le_four_genZeroDivisorGraph_of_nontrivial_central_projection`
* `Papers.arxiv_2403_10161.connected_starZeroDivisorGraph_mat_two_zmod_twentyone`
* `Papers.arxiv_2403_10161.ediam_starZeroDivisorGraph_mat_two_zmod_twentyone`
* `Papers.arxiv_2403_10161.diam_starZeroDivisorGraph_mat_two_zmod_twentyone`
* `Papers.arxiv_2403_10161.ediam_diam_genZeroDivisorGraph_mat_two_zmod_twentyone`

## Source correspondence

* `\label{prop5.8}` (`lines 377–385`): `preconnected_genZeroDivisorGraph_swapProd_iff`,
  `connected_genZeroDivisorGraph_swapProd_iff`.
* `\label{thm5.9}` (`lines 388–390`, Patil–Waphare Thm. 2.4, repaired) & corollaries
  (`lines 393–402`): `exists_mul_eq_zero_of_finite`,
  `connected_and_ediam_le_four_starZeroDivisorGraph_prod`,
  `connected_and_ediam_le_four_genZeroDivisorGraph_prod`,
  `connected_and_ediam_le_four_genZeroDivisorGraph_of_nontrivial_central_projection`.
* Example (`lines 260–262`): `connected_starZeroDivisorGraph_mat_two_zmod_twentyone`,
  `ediam_starZeroDivisorGraph_mat_two_zmod_twentyone`,
  `diam_starZeroDivisorGraph_mat_two_zmod_twentyone`,
  `ediam_diam_genZeroDivisorGraph_mat_two_zmod_twentyone`.

## Formalization Notes

1. Theorem `\label{thm5.9}` (`line 388`, Patil–Waphare Thm. 2.4): Repaired with left-zero-divisor
   symmetry on both factors to rule out one-sided zero divisors in noncommutative rings.
-/

public section

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 0. Graph Isomorphism and Corner Helpers -/

section Helpers

private lemma ediam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ediam = H.ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← e.edist_eq u v]
    exact edist_le_ediam
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    have h := e.symm.edist_eq u v
    rw [← h]
    exact edist_le_ediam

end Helpers

/-! ### 1. Swap-Product Connectedness -/

section SwapProdConnectedness

/-- For a commutative ring `R`, $\Gamma'(\mathrm{SwapProd}\, R)$ is preconnected iff `R` is not
a domain. -/
theorem preconnected_genZeroDivisorGraph_swapProd_iff {R : Type*} [CommRing R] :
    (genZeroDivisorGraph (SwapProd R)).Preconnected ↔ ¬ IsDomain R := by
  constructor
  · intro hconn hdom
    have : IsDomain R := hdom
    have hx : (⟨(1, 0)⟩ : SwapProd R) ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) := by
      rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
      exact ⟨Or.inl one_ne_zero, 0, 1, Or.inr one_ne_zero, by simp, by simp⟩
    have hy : (⟨(0, 1)⟩ : SwapProd R) ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) := by
      rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
      exact ⟨Or.inr one_ne_zero, 1, 0, Or.inl one_ne_zero, by simp, by simp⟩
    obtain ⟨p⟩ := hconn ⟨⟨(1, 0)⟩, hx⟩ ⟨⟨(0, 1)⟩, hy⟩
    have hstep : ∀ v : nonZeroTwoSidedZeroDivisors (SwapProd R),
        v.1.snd = 0 → ∀ u, (genZeroDivisorGraph (SwapProd R)).Adj v u → u.1.snd = 0 := by
      intro v hv u huv
      rw [genZeroDivisorGraph_adj] at huv
      obtain ⟨n, h | h⟩ := huv.2
      · have h1 : (posPow v.1 n * star u.1).fst = 0 := congrArg SwapProd.fst h
        rw [posPow_eq_pow, SwapProd.fst_mul, SwapProd.fst_pow, SwapProd.fst_star] at h1
        have hv1 : v.1.fst ≠ 0 := fun hf ↦ v.2.1 (SwapProd.ext_coords hf hv)
        exact mul_eq_zero.mp h1 |>.resolve_left (pow_ne_zero _ hv1)
      · have h2 : (posPow u.1 n * star v.1).snd = 0 := congrArg SwapProd.snd h
        rw [posPow_eq_pow, SwapProd.snd_mul, SwapProd.snd_pow, SwapProd.snd_star] at h2
        have hv1 : v.1.fst ≠ 0 := fun hf ↦ v.2.1 (SwapProd.ext_coords hf hv)
        exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp h2 |>.resolve_right hv1)
    have hwalk : ∀ {a b : nonZeroTwoSidedZeroDivisors (SwapProd R)},
        (genZeroDivisorGraph (SwapProd R)).Walk a b → a.1.snd = 0 → b.1.snd = 0 := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hstep _ ha _ hadj)
    exact one_ne_zero (hwalk p rfl)
  · intro hndom
    by_cases hnt : Nontrivial R
    · have : Nontrivial R := hnt
      have hex : ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
        by_contra! h
        have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
          by_contra! hne; exact h a b hne.1 hne.2 hab⟩
        exact hndom (NoZeroDivisors.to_isDomain R)
      obtain ⟨x, y, hx0, hy0, hxy⟩ := hex
      have hmkL : ∀ z : R, z ≠ 0 →
          (⟨(z, 0)⟩ : SwapProd R) ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) := fun z hz ↦ by
        rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
        exact ⟨Or.inl hz, 0, 1, Or.inr one_ne_zero, by simp, by simp⟩
      have hmkR : ∀ z : R, z ≠ 0 →
          (⟨(0, z)⟩ : SwapProd R) ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) := fun z hz ↦ by
        rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
        exact ⟨Or.inr hz, 1, 0, Or.inl one_ne_zero, by simp, by simp⟩
      let vx : nonZeroTwoSidedZeroDivisors (SwapProd R) := ⟨⟨(x, 0)⟩, hmkL x hx0⟩
      let vy : nonZeroTwoSidedZeroDivisors (SwapProd R) := ⟨⟨(0, y)⟩, hmkR y hy0⟩
      have hreach_of : ∀ {p q : nonZeroTwoSidedZeroDivisors (SwapProd R)},
          p.1.fst * q.1.snd = 0 → p.1.snd * q.1.fst = 0 →
            (genZeroDivisorGraph (SwapProd R)).Reachable p q := by
        intro p q hpq1 hpq2
        by_cases heq : p = q
        · rw [heq]
        · refine Adj.reachable ?_; rw [genZeroDivisorGraph_adj]
          exact ⟨heq, 1, Or.inl (by
            rw [posPow_one]
            exact SwapProd.ext_coords
              (by rw [SwapProd.fst_mul, SwapProd.fst_star, SwapProd.fst_zero]; exact hpq1)
              (by rw [SwapProd.snd_mul, SwapProd.snd_star, SwapProd.snd_zero]; exact hpq2))⟩
      have hxy_reach := hreach_of (p := vx) (q := vy) hxy (zero_mul 0)
      have hreach_vx : ∀ a : nonZeroTwoSidedZeroDivisors (SwapProd R),
          (genZeroDivisorGraph (SwapProd R)).Reachable a vx := by
        intro a
        obtain ⟨_, u₁, u₂, hu, ha1, ha2⟩ := SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff.mp a.2
        rcases hu with hu₁ | hu₂
        · let vu : nonZeroTwoSidedZeroDivisors (SwapProd R) := ⟨⟨(0, u₁)⟩, hmkR u₁ hu₁⟩
          exact (hreach_of (p := a) (q := vu) ha1 (mul_zero _)).trans
            ((hreach_of (p := vu) (q := vy) (zero_mul _) (mul_zero _)).trans hxy_reach.symm)
        · let vu : nonZeroTwoSidedZeroDivisors (SwapProd R) := ⟨⟨(u₂, 0)⟩, hmkL u₂ hu₂⟩
          exact (hreach_of (p := a) (q := vu) (mul_zero _) ha2).trans
            (hreach_of (p := vu) (q := vx) (mul_zero _) (zero_mul _))
      exact fun a b ↦ (hreach_vx a).trans (hreach_vx b).symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton (SwapProd R) := ⟨fun _ _ ↦
        SwapProd.ext_coords (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
      have : IsEmpty (nonZeroTwoSidedZeroDivisors (SwapProd R)) :=
        ⟨fun x ↦ x.2.1 (Subsingleton.elim _ _)⟩
      exact fun x ↦ isEmptyElim x

/-- For a nontrivial commutative ring `R`, $\Gamma'(\mathrm{SwapProd}\, R)$ is connected iff `R`
is not an integral domain. -/
theorem connected_genZeroDivisorGraph_swapProd_iff {R : Type*} [CommRing R] [Nontrivial R] :
    (genZeroDivisorGraph (SwapProd R)).Connected ↔ ¬ IsDomain R := by
  have hx : (⟨(1, 0)⟩ : SwapProd R) ∈ nonZeroTwoSidedZeroDivisors (SwapProd R) := by
    rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
    exact ⟨Or.inl one_ne_zero, 0, 1, Or.inr one_ne_zero, by simp, by simp⟩
  have : Nonempty (nonZeroTwoSidedZeroDivisors (SwapProd R)) := ⟨⟨⟨(1, 0)⟩, hx⟩⟩
  rw [connected_iff, and_iff_left ‹_›, preconnected_genZeroDivisorGraph_swapProd_iff]

end SwapProdConnectedness

/-! ### 2. Direct Products and `M_2(ZMod 21)` Diameter Example -/

section ProductDiameterAndCorollaries

/-- In a finite unital ring `R`, every two-sided zero divisor is a left zero divisor. -/
theorem exists_mul_eq_zero_of_finite {R : Type*} [Ring R] [Finite R] {x : R}
    (hx : x ∈ twoSidedZeroDivisors R) : ∃ y : R, y ≠ 0 ∧ x * y = 0 := by
  obtain ⟨y, hy0, hxy | hyx⟩ := hx
  · exact ⟨y, hy0, hxy⟩
  · by_cases hinj : Function.Injective (fun z : R ↦ x * z)
    · obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hinj) 1
      dsimp only at hr
      exfalso; apply hy0
      calc y = y * 1 := (mul_one y).symm
        _ = y * (x * r) := by rw [hr]
        _ = (y * x) * r := (mul_assoc y x r).symm
        _ = 0 := by rw [hyx, zero_mul]
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      exact ⟨a - b, sub_ne_zero.mpr hne, by rw [mul_sub, hab, sub_self]⟩

private lemma connected_and_ediam_le_four_of_prod_bipartite_core
    {R₁ R₂ : Type*} [NonUnitalRing R₁] [StarRing R₁] [NonUnitalRing R₂] [StarRing R₂]
    (G : SimpleGraph (nonZeroTwoSidedZeroDivisors (R₁ × R₂)))
    (hle : starZeroDivisorGraph (R₁ × R₂) ≤ G)
    {a₁ : R₁} (ha₁ : a₁ ≠ 0) {a₂ : R₂} (ha₂ : a₂ ≠ 0)
    (hmemL : ∀ {x : R₁}, x ≠ 0 → (x, (0 : R₂)) ∈ nonZeroTwoSidedZeroDivisors (R₁ × R₂))
    (hmemR : ∀ {y : R₂}, y ≠ 0 → ((0 : R₁), y) ∈ nonZeroTwoSidedZeroDivisors (R₁ × R₂))
    (hnear : ∀ u : nonZeroTwoSidedZeroDivisors (R₁ × R₂),
      ∃ c : nonZeroTwoSidedZeroDivisors (R₁ × R₂),
        (c.1.1 = 0 ∨ c.1.2 = 0) ∧ G.edist u c ≤ 1) :
    G.Connected ∧ G.ediam ≤ 4 := by
  let va₁ : nonZeroTwoSidedZeroDivisors (R₁ × R₂) := ⟨(a₁, 0), hmemL ha₁⟩
  let va₂ : nonZeroTwoSidedZeroDivisors (R₁ × R₂) := ⟨(0, a₂), hmemR ha₂⟩
  have hadjLR : ∀ {x : R₁} (hx : x ≠ 0) {y : R₂} (hy : y ≠ 0),
      G.Adj ⟨(x, 0), hmemL hx⟩ ⟨(0, y), hmemR hy⟩ := fun {x} hx {y} hy ↦
    hle (by
      rw [starZeroDivisorGraph_adj]
      exact ⟨fun h ↦ hx (congrArg (fun p ↦ p.1.1) h), Prod.ext (by simp) (by simp)⟩)
  have hed_core : ∀ u v : nonZeroTwoSidedZeroDivisors (R₁ × R₂),
      (u.1.1 = 0 ∨ u.1.2 = 0) → (v.1.1 = 0 ∨ v.1.2 = 0) → G.edist u v ≤ 2 := by
    rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ (hu0 | hu0) (hv0 | hv0) <;> subst hu0 hv0
    · exact (Walk.cons (hadjLR ha₁ fun h ↦ hu.1 (by rw [h]; rfl)).symm
        (Walk.cons (hadjLR ha₁ fun h ↦ hv.1 (by rw [h]; rfl)) Walk.nil)).edist_le.trans (by simp)
    · exact (hadjLR (fun h ↦ hv.1 (by rw [h]; rfl))
        (fun h ↦ hu.1 (by rw [h]; rfl))).symm.toWalk.edist_le.trans (by simp)
    · exact (hadjLR (fun h ↦ hu.1 (by rw [h]; rfl))
        (fun h ↦ hv.1 (by rw [h]; rfl))).toWalk.edist_le.trans (by simp)
    · exact (Walk.cons (hadjLR (fun h ↦ hu.1 (by rw [h]; rfl)) ha₂)
        (Walk.cons (hadjLR (fun h ↦ hv.1 (by rw [h]; rfl)) ha₂).symm
          Walk.nil)).edist_le.trans (by simp)
  have hediam : G.ediam ≤ 4 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨cu, hcu, hduc⟩ := hnear u; obtain ⟨cv, hcv, hdvc⟩ := hnear v
    calc G.edist u v ≤ G.edist u cu + (G.edist cu cv + G.edist cv v) :=
          G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
      _ ≤ 1 + (2 + 1) := by
          gcongr
          · exact hed_core cu cv hcu hcv
          · rwa [edist_comm]
      _ = 4 := by norm_num
  have : Nonempty (nonZeroTwoSidedZeroDivisors (R₁ × R₂)) := ⟨va₁⟩
  exact ⟨connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hediam), hediam⟩

/-- **Patil–Waphare product theorem** (repaired): For non-unital $*$-rings `R₁, R₂` with
nonempty $Z^*(R_i)$ satisfying left-zero-divisor symmetry, $\Gamma^*(R_1 \times R_2)$ is
connected with extended diameter at most `4`. -/
theorem connected_and_ediam_le_four_starZeroDivisorGraph_prod
    {R₁ R₂ : Type*} [NonUnitalRing R₁] [StarRing R₁] [NonUnitalRing R₂] [StarRing R₂]
    (h₁ : (nonZeroTwoSidedZeroDivisors R₁).Nonempty)
    (h₂ : (nonZeroTwoSidedZeroDivisors R₂).Nonempty)
    (hsym₁ : ∀ x ∈ twoSidedZeroDivisors R₁, ∃ y : R₁, y ≠ 0 ∧ x * y = 0)
    (hsym₂ : ∀ x ∈ twoSidedZeroDivisors R₂, ∃ y : R₂, y ≠ 0 ∧ x * y = 0) :
    (starZeroDivisorGraph (R₁ × R₂)).Connected ∧
      (starZeroDivisorGraph (R₁ × R₂)).ediam ≤ 4 := by
  obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
  have hmemL : ∀ {x : R₁}, x ≠ 0 → (x, (0 : R₂)) ∈ nonZeroTwoSidedZeroDivisors (R₁ × R₂) :=
    fun {x} hx0 ↦ ⟨fun h ↦ hx0 (congrArg Prod.fst h), (0, a₂),
      fun h ↦ ha₂.1 (congrArg Prod.snd h), Or.inl (by simp)⟩
  have hmemR : ∀ {y : R₂}, y ≠ 0 → ((0 : R₁), y) ∈ nonZeroTwoSidedZeroDivisors (R₁ × R₂) :=
    fun {y} hy0 ↦ ⟨fun h ↦ hy0 (congrArg Prod.snd h), (a₁, 0),
      fun h ↦ ha₁.1 (congrArg Prod.fst h), Or.inl (by simp)⟩
  refine connected_and_ediam_le_four_of_prod_bipartite_core (starZeroDivisorGraph (R₁ × R₂))
    le_rfl ha₁.1 ha₂.1 hmemL hmemR fun u ↦ ?_
  by_cases hu1 : u.1.1 = 0
  · exact ⟨u, Or.inl hu1, by simp⟩
  by_cases hu2 : u.1.2 = 0
  · exact ⟨u, Or.inr hu2, by simp⟩
  obtain ⟨_, ⟨w₁, w₂⟩, hw0, hw⟩ := u.2
  rw [Prod.ext_iff, Prod.ext_iff] at hw
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hw
  by_cases hw1 : w₁ = 0
  · have hw2 : w₂ ≠ 0 := fun h ↦ hw0 (Prod.ext hw1 h)
    obtain ⟨y₂, hy20, huy2⟩ :=
      hsym₂ u.1.2 ⟨w₂, hw2, hw.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)⟩
    let c : nonZeroTwoSidedZeroDivisors (R₁ × R₂) := ⟨(0, star y₂), hmemR (star_ne_zero.mpr hy20)⟩
    have hadj : (starZeroDivisorGraph (R₁ × R₂)).Adj u c := by
      rw [starZeroDivisorGraph_adj]
      exact ⟨fun h ↦ hu1 (congrArg (fun p ↦ p.1.1) h), Prod.ext (by simp [c]) (by simp [c, huy2])⟩
    exact ⟨c, Or.inl rfl, hadj.toWalk.edist_le.trans (by simp)⟩
  · obtain ⟨y₁, hy10, huy1⟩ :=
      hsym₁ u.1.1 ⟨w₁, hw1, hw.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
    let c : nonZeroTwoSidedZeroDivisors (R₁ × R₂) := ⟨(star y₁, 0), hmemL (star_ne_zero.mpr hy10)⟩
    have hadj : (starZeroDivisorGraph (R₁ × R₂)).Adj u c := by
      rw [starZeroDivisorGraph_adj]
      exact ⟨fun h ↦ hu2 (congrArg (fun p ↦ p.1.2) h), Prod.ext (by simp [c, huy1]) (by simp [c])⟩
    exact ⟨c, Or.inr rfl, hadj.toWalk.edist_le.trans (by simp)⟩

section ZModTwentyOneExample

open scoped Papers.arxiv_2403_10161.ZModStar

private def matTwoZMod21StarEquiv :
    Matrix (Fin 2) (Fin 2) (ZMod 21) ≃⋆+*
      Matrix (Fin 2) (Fin 2) (ZMod 3) × Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  let crt := ZMod.chineseRemainder (by decide : Nat.Coprime 3 7)
  { toFun := fun M ↦ (M.map fun x ↦ (crt x).1, M.map fun x ↦ (crt x).2)
    invFun := fun p ↦ Matrix.of fun i j ↦ crt.symm (p.1 i j, p.2 i j)
    left_inv := fun M ↦ by ext i j; simp
    right_inv := fun p ↦ Prod.ext (by ext i j; simp) (by ext i j; simp)
    map_mul' := fun M N ↦ Prod.ext (by ext i j; simp [Matrix.mul_apply])
      (by ext i j; simp [Matrix.mul_apply])
    map_add' := fun M N ↦ Prod.ext (by ext i j; simp) (by ext i j; simp)
    map_star' := fun M ↦ Prod.ext (by ext i j; simp [Matrix.star_apply, star_trivial])
      (by ext i j; simp [Matrix.star_apply, star_trivial]) }

private lemma matTwo_single_mem {m : ℕ} [Fact (1 < m)] :
    (Matrix.single 0 0 (1 : ZMod m)) ∈
      nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod m)) := by
  have h00 : Matrix.single 0 0 (1 : ZMod m) 0 0 = 1 := by simp
  have h11 : Matrix.single 1 1 (1 : ZMod m) 1 1 = 1 := by simp
  refine ⟨fun h ↦ one_ne_zero (h00.symm.trans (congrFun (congrFun h 0) 0)),
    Matrix.single 1 1 (1 : ZMod m),
    fun h ↦ one_ne_zero (h11.symm.trans (congrFun (congrFun h 1) 1)), Or.inl ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma starZeroDivisorGraph_mat_two_zmod_21_connected_and_le_four :
    (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).Connected ∧
      (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).ediam ≤ 4 := by
  have : Fact (1 < 3) := ⟨by decide⟩
  have : Fact (1 < 7) := ⟨by decide⟩
  have hprod := connected_and_ediam_le_four_starZeroDivisorGraph_prod
    (R₁ := Matrix (Fin 2) (Fin 2) (ZMod 3)) (R₂ := Matrix (Fin 2) (Fin 2) (ZMod 7))
    ⟨_, matTwo_single_mem⟩ ⟨_, matTwo_single_mem⟩
    (fun _ hx ↦ exists_mul_eq_zero_of_finite hx) (fun _ hx ↦ exists_mul_eq_zero_of_finite hx)
  let φ := starZeroDivisorGraphIso matTwoZMod21StarEquiv
  exact ⟨φ.connected_iff.mpr hprod.1, (ediam_eq_of_iso φ).symm ▸ hprod.2⟩

/-- $\Gamma^*(M_2(\mathbb{Z}_{21}))$ is connected. -/
theorem connected_starZeroDivisorGraph_mat_two_zmod_twentyone :
    (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).Connected :=
  starZeroDivisorGraph_mat_two_zmod_21_connected_and_le_four.1

private def mat21X : Matrix (Fin 2) (Fin 2) (ZMod 21) := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 3)

private def mat21Y : Matrix (Fin 2) (Fin 2) (ZMod 21) := Matrix.of fun i j ↦
  if i = 0 then 1 else (if j = 0 then 0 else 3)

private lemma mat21X_mem :
    mat21X ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) := by
  refine ⟨fun h ↦ absurd (congrFun (congrFun h 0) 0) (by decide),
    Matrix.single 1 1 (7 : ZMod 21),
    fun h ↦ absurd (congrFun (congrFun h 1) 1) (by decide), Or.inl ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mat21X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.single_apply,
      Matrix.zero_apply] <;> decide

private lemma mat21Y_mem :
    mat21Y ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) := by
  refine ⟨fun h ↦ absurd (congrFun (congrFun h 0) 0) (by decide),
    Matrix.single 0 1 (7 : ZMod 21),
    fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide), Or.inr ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mat21Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.single_apply,
      Matrix.zero_apply] <;> decide

private lemma mat21X_ne_mat21Y :
    (⟨mat21X, mat21X_mem⟩ : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21))) ≠
      ⟨mat21Y, mat21Y_mem⟩ := fun h ↦
  absurd (congrFun (congrFun (congrArg Subtype.val h) 0) 1) (by decide)

/-- $\mathrm{ediam}(\Gamma^*(M_2(\mathbb{Z}_{21}))) = 4$. -/
theorem ediam_starZeroDivisorGraph_mat_two_zmod_twentyone :
    (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).ediam = 4 := by
  refine le_antisymm starZeroDivisorGraph_mat_two_zmod_21_connected_and_le_four.2 ?_
  let vX : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) := ⟨mat21X, mat21X_mem⟩
  let vY : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) := ⟨mat21Y, mat21Y_mem⟩
  have x00 : mat21X 0 0 = 1 := rfl; have x01 : mat21X 0 1 = 0 := rfl
  have x10 : mat21X 1 0 = 0 := rfl; have x11 : mat21X 1 1 = 3 := rfl
  have y00 : mat21Y 0 0 = 1 := rfl; have y01 : mat21Y 0 1 = 1 := rfl
  have y10 : mat21Y 1 0 = 0 := rfl; have y11 : mat21Y 1 1 = 3 := rfl
  have hnot1 : ¬ (starZeroDivisorGraph _).Adj vX vY := fun h ↦ by
    rw [starZeroDivisorGraph_adj] at h; have h00 := congrFun (congrFun h.2 0) 0
    simp only [vX, vY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      x00, x01, y00, Matrix.zero_apply] at h00
    exact absurd h00 (by decide)
  have hX_Z : ∀ Z : Matrix (Fin 2) (Fin 2) (ZMod 21), mat21X * star Z = 0 →
      Z 0 0 = 0 ∧ Z 1 0 = 0 ∧ 3 * Z 0 1 = 0 ∧ 3 * Z 1 1 = 0 := fun Z hXZ ↦ by
    have h00 := congrFun (congrFun hXZ 0) 0; have h01 := congrFun (congrFun hXZ 0) 1
    have h10 := congrFun (congrFun hXZ 1) 0; have h11 := congrFun (congrFun hXZ 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      x00, x01, x10, x11, one_mul, zero_mul, add_zero, zero_add,
      Matrix.zero_apply] at h00 h01 h10 h11
    exact ⟨h00, h01, h10, h11⟩
  have hZ_Y_contr : ∀ Z : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)),
      (starZeroDivisorGraph _).Adj vX Z → ¬ (starZeroDivisorGraph _).Adj Z vY := by
    intro Z hXZ hZY; rw [starZeroDivisorGraph_adj] at hXZ hZY
    obtain ⟨h00, h10, _, _⟩ := hX_Z Z.1 hXZ.2
    have hm00 := congrFun (congrFun hZY.2 0) 0; have hm10 := congrFun (congrFun hZY.2 1) 0
    simp only [vY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      h00, h10, y00, y01, zero_add, mul_one, Matrix.zero_apply] at hm00 hm10
    exact Z.2.left (by ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, hm00, hm10])
  have hzmod21_cancel : ∀ b q : ZMod 21,
      3 * b = 0 → b ≠ 0 → b * q = 0 → 3 * q = 0 → q = 0 := by decide
  have hlen_gt_3 : ∀ {u w : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21))}
      (p : (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).Walk u w),
      u = vX → w = vY → 3 < p.length := by
    intro u w p hu hw; by_contra! hle
    rcases p with _ | ⟨hXZ, p₁⟩
    · exact mat21X_ne_mat21Y (hu.symm.trans hw)
    · rename_i Z; rw [hu] at hXZ; simp only [Walk.length_cons] at hle
      rcases p₁ with _ | ⟨hZW, p₂⟩
      · rw [hw] at hXZ; exact hnot1 hXZ
      · rename_i W; simp only [Walk.length_cons] at hle
        rcases p₂ with _ | ⟨hWY, p₃⟩
        · rw [hw] at hZW; exact hZ_Y_contr _ hXZ hZW
        · simp only [Walk.length_cons] at hle
          rcases p₃ with _ | ⟨_, p₄⟩
          · rw [hw] at hWY; rw [starZeroDivisorGraph_adj] at hXZ hZW hWY
            obtain ⟨hz00, hz10, hz01_3, hz11_3⟩ := hX_Z Z.1 hXZ.2
            have hw00 := congrFun (congrFun hWY.2 0) 0
            have hw01 := congrFun (congrFun hWY.2 0) 1
            have hw10 := congrFun (congrFun hWY.2 1) 0
            have hw11 := congrFun (congrFun hWY.2 1) 1
            simp only [vY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
              y00, y01, y10, y11, mul_one, Matrix.zero_apply] at hw00 hw01 hw10 hw11
            have hzw00 := congrFun (congrFun hZW.2 0) 0
            have hzw01 := congrFun (congrFun hZW.2 0) 1
            have hzw10 := congrFun (congrFun hZW.2 1) 0
            have hzw11 := congrFun (congrFun hZW.2 1) 1
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
              hz00, hz10, zero_mul, zero_add, Matrix.zero_apply] at hzw00 hzw01 hzw10 hzw11
            have hbd : Z.1 0 1 ≠ 0 ∨ Z.1 1 1 ≠ 0 := by
              by_contra! hzero
              exact Z.2.left (by
                ext i j; fin_cases i <;> fin_cases j <;> simp [hz00, hz10, hzero])
            have hq : W.1 0 1 = 0 := by
              rcases hbd with hb | hd
              · exact hzmod21_cancel _ _ hz01_3 hb hzw00 (by simpa [mul_comm] using hw01)
              · exact hzmod21_cancel _ _ hz11_3 hd hzw10 (by simpa [mul_comm] using hw01)
            have hs : W.1 1 1 = 0 := by
              rcases hbd with hb | hd
              · exact hzmod21_cancel _ _ hz01_3 hb hzw01 (by simpa [mul_comm] using hw11)
              · exact hzmod21_cancel _ _ hz11_3 hd hzw11 (by simpa [mul_comm] using hw11)
            have hp0 : W.1 0 0 = 0 := by rw [hq, add_zero] at hw00; exact hw00
            have hr0 : W.1 1 0 = 0 := by rw [hs, add_zero] at hw10; exact hw10
            exact W.2.left (by
              ext i j; fin_cases i <;> fin_cases j <;> simp [hp0, hq, hr0, hs])
          · simp only [Walk.length_cons] at hle; omega
  obtain ⟨p, hp⟩ :=
    connected_starZeroDivisorGraph_mat_two_zmod_twentyone.exists_walk_length_eq_edist vX vY
  have h4 : (4 : ℕ∞) ≤ (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).edist vX vY := by
    rw [← hp]; exact_mod_cast hlen_gt_3 p rfl rfl
  exact h4.trans edist_le_ediam

/-- $\mathrm{diam}(\Gamma^*(M_2(\mathbb{Z}_{21}))) = 4$. -/
theorem diam_starZeroDivisorGraph_mat_two_zmod_twentyone :
    (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).diam = 4 := by
  simp [SimpleGraph.diam, ediam_starZeroDivisorGraph_mat_two_zmod_twentyone]

/-- $\Gamma'(M_2(\mathbb{Z}_{21}))$ is connected with $\mathrm{ediam} = 2$ and
$\mathrm{diam} = 2$. -/
theorem ediam_diam_genZeroDivisorGraph_mat_two_zmod_twentyone :
    (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).Connected ∧
      (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).ediam = 2 ∧
      (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).diam = 2 := by
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod 21) := Matrix.single 0 1 1
  have hE12_ne : E12 ≠ 0 := fun h ↦ absurd (congrFun (congrFun h 0) 1) (by decide)
  have hE12_sq : E12 ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12, sq, Matrix.mul_apply]
  have hconn := connected_genZeroDivisorGraph_of_exists_isNilpotent ⟨E12, hE12_ne, 2, hE12_sq⟩
  let vX : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) :=
    ⟨mat21X, mat21X_mem⟩
  let vY : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 21)) :=
    ⟨mat21Y, mat21Y_mem⟩
  have hpow : ∀ n : ℕ, 1 ≤ n →
      ((mat21X ^ n) 0 0 = 1 ∧ (mat21X ^ n) 0 1 = 0) ∧
        ((mat21Y ^ n) 0 0 = 1 ∧ (mat21Y ^ n) 1 0 = 0) := by
    intro n hn; induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp [mat21X, mat21Y]
      · obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := ih (by omega)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          · rw [pow_succ]; simp only [Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1, hy0, hy1]
            simp [mat21X, mat21Y]
  have hnadj : ¬ (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).Adj vX vY := by
    intro hadj; rw [genZeroDivisorGraph_adj_iff_pow] at hadj
    obtain ⟨_, n, hn1, h | h⟩ := hadj
    · obtain ⟨⟨hx0, hx1⟩, _⟩ := hpow n hn1
      have h00 := congrFun (congrFun h 0) 0
      simp only [vX, vY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
        hx0, hx1] at h00
      have hY00 : mat21Y 0 0 = 1 := rfl; rw [hY00] at h00; exact absurd h00 (by decide)
    · obtain ⟨_, ⟨hy0, _⟩⟩ := hpow n hn1
      have h00 := congrFun (congrFun h 0) 0
      simp only [vX, vY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
        hy0] at h00
      have hX00 : mat21X 0 0 = 1 := rfl; have hX01 : mat21X 0 1 = 0 := rfl
      rw [hX00, hX01] at h00; simp only [one_mul, mul_zero, add_zero] at h00
      exact absurd h00 (by decide)
  have h2_le :
      (2 : ℕ∞) ≤ (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).edist vX vY := by
    by_contra! hlt
    have hle1 : (genZeroDivisorGraph _).edist vX vY ≤ 1 := Order.le_of_lt_add_one hlt
    rw [edist_le_one_iff_adj_or_eq] at hle1; exact hle1.elim hnadj mat21X_ne_mat21Y
  have hediam : (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 21))).ediam = 2 :=
    le_antisymm hconn.2 (h2_le.trans edist_le_ediam)
  exact ⟨hconn.1, hediam, by simp [SimpleGraph.diam, hediam]⟩

end ZModTwentyOneExample

private lemma right_annihilator_of_sq_eq_zero_imp_zero {S : Type*} [NonUnitalRing S]
    (hred : ∀ w : S, w * w = 0 → w = 0) {x y : S} (h : x * y = 0 ∨ y * x = 0) :
    x * y = 0 :=
  h.elim id fun hyx ↦ hred (x * y) (by
    calc (x * y) * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
      _ = 0 := by rw [hyx, mul_zero, zero_mul])

/-- **Unconditional product corollary**: For any non-unital $*$-rings `R₁, R₂` with nonempty
$Z^*(R_i)$, $\Gamma'(R_1 \times R_2)$ is connected with extended diameter at most `4`. -/
theorem connected_and_ediam_le_four_genZeroDivisorGraph_prod
    {R₁ R₂ : Type*} [NonUnitalRing R₁] [StarRing R₁] [NonUnitalRing R₂] [StarRing R₂]
    (h₁ : (nonZeroTwoSidedZeroDivisors R₁).Nonempty)
    (h₂ : (nonZeroTwoSidedZeroDivisors R₂).Nonempty) :
    (genZeroDivisorGraph (R₁ × R₂)).Connected ∧
      (genZeroDivisorGraph (R₁ × R₂)).ediam ≤ 4 := by
  by_cases hsq : ∃ z : R₁ × R₂, z ≠ 0 ∧ z * z = 0
  · obtain ⟨z, hz0, hz2⟩ := hsq
    have h2 := connected_genZeroDivisorGraph_of_exists_posPow_eq_zero
      ⟨z, hz0, 2, by simpa [show (2 : ℕ+) = 1 + 1 from rfl, posPow_succ] using hz2⟩
    exact ⟨h2.1, h2.2.trans (by norm_num)⟩
  · push Not at hsq
    have hred₁ : ∀ w : R₁, w * w = 0 → w = 0 := fun w hw ↦ by_contra fun hw0 ↦
      hsq (w, 0) (fun h ↦ hw0 (congrArg Prod.fst h)) (Prod.ext hw (mul_zero 0))
    have hred₂ : ∀ w : R₂, w * w = 0 → w = 0 := fun w hw ↦ by_contra fun hw0 ↦
      hsq (0, w) (fun h ↦ hw0 (congrArg Prod.snd h)) (Prod.ext (mul_zero 0) hw)
    have hstar := connected_and_ediam_le_four_starZeroDivisorGraph_prod h₁ h₂
      (fun _ ⟨y, hy0, h⟩ ↦ ⟨y, hy0, right_annihilator_of_sq_eq_zero_imp_zero hred₁ h⟩)
      (fun _ ⟨y, hy0, h⟩ ↦ ⟨y, hy0, right_annihilator_of_sq_eq_zero_imp_zero hred₂ h⟩)
    exact ⟨hstar.1.mono starZeroDivisorGraph_le_genZeroDivisorGraph,
      (ediam_anti starZeroDivisorGraph_le_genZeroDivisorGraph).trans hstar.2⟩

/-- **Unconditional central-projection corollary**: If a unital $*$-ring `R` admits a nontrivial
central star projection `e`, then $\Gamma'(R)$ is connected with extended diameter at most `4`. -/
theorem connected_and_ediam_le_four_genZeroDivisorGraph_of_nontrivial_central_projection
    {R : Type*} [Ring R] [StarRing R] {e : R} (he : IsStarProjection e)
    (he_center : e ∈ Subring.center R) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    (genZeroDivisorGraph R).Connected ∧ (genZeroDivisorGraph R).ediam ≤ 4 := by
  let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
  let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
  have : Nontrivial he.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ he0 (congrArg Subtype.val h)⟩⟩
  have : Nontrivial he.one_sub.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ (sub_ne_zero.mpr he1.symm) (congrArg Subtype.val h)⟩⟩
  have hprod :
      (genZeroDivisorGraph
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).Connected ∧
        (genZeroDivisorGraph
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).ediam ≤ 4 := by
    by_cases hsq :
        ∃ z : he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner,
          z ≠ 0 ∧ z * z = 0
    · obtain ⟨z, hz0, hz2⟩ := hsq
      have h2 := connected_genZeroDivisorGraph_of_exists_posPow_eq_zero
        ⟨z, hz0, 2, by simpa [show (2 : ℕ+) = 1 + 1 from rfl, posPow_succ] using hz2⟩
      exact ⟨h2.1, h2.2.trans (by norm_num)⟩
    · push Not at hsq
      have hred₁ : ∀ w : he.isIdempotentElem.Corner, w * w = 0 → w = 0 := fun w hw ↦
        by_contra fun hw0 ↦
          hsq (w, 0) (fun h ↦ hw0 (congrArg Prod.fst h)) (Prod.ext hw (mul_zero 0))
      have hred₂ : ∀ w : he.one_sub.isIdempotentElem.Corner, w * w = 0 → w = 0 := fun w hw ↦
        by_contra fun hw0 ↦
          hsq (0, w) (fun h ↦ hw0 (congrArg Prod.snd h)) (Prod.ext (mul_zero 0) hw)
      have hmemL : ∀ {x : he.isIdempotentElem.Corner}, x ≠ 0 →
          (x, (0 : he.one_sub.isIdempotentElem.Corner)) ∈
            nonZeroTwoSidedZeroDivisors
              (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
        fun {x} hx0 ↦ ⟨fun h ↦ hx0 (congrArg Prod.fst h), (0, 1),
          fun h ↦ one_ne_zero (congrArg Prod.snd h), Or.inl (by simp)⟩
      have hmemR : ∀ {y : he.one_sub.isIdempotentElem.Corner}, y ≠ 0 →
          ((0 : he.isIdempotentElem.Corner), y) ∈
            nonZeroTwoSidedZeroDivisors
              (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
        fun {y} hy0 ↦ ⟨fun h ↦ hy0 (congrArg Prod.snd h), (1, 0),
          fun h ↦ one_ne_zero (congrArg Prod.fst h), Or.inl (by simp)⟩
      refine connected_and_ediam_le_four_of_prod_bipartite_core
        (genZeroDivisorGraph (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner))
        starZeroDivisorGraph_le_genZeroDivisorGraph one_ne_zero one_ne_zero hmemL hmemR fun u ↦ ?_
      by_cases hu1 : u.1.1 = 0
      · exact ⟨u, Or.inl hu1, by simp⟩
      by_cases hu2 : u.1.2 = 0
      · exact ⟨u, Or.inr hu2, by simp⟩
      obtain ⟨_, ⟨w₁, w₂⟩, hw0, hw | hw⟩ := u.2 <;>
        · rw [Prod.ext_iff] at hw
          simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hw
          by_cases hw1 : w₁ = 0
          · have hw2 : w₂ ≠ 0 := fun h ↦ hw0 (Prod.ext hw1 h)
            let c :
                nonZeroTwoSidedZeroDivisors
                  (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
              ⟨(0, star w₂), hmemR (star_ne_zero.mpr hw2)⟩
            have hadj :
                (genZeroDivisorGraph
                  (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).Adj u c := by
              rw [genZeroDivisorGraph_adj]
              refine ⟨fun h ↦ hu1 (congrArg (fun p ↦ p.1.1) h), 1, Or.inl (Prod.ext ?_ ?_)⟩
              · simp [c]
              · simp only [c, posPow_one, Prod.snd_mul, Prod.snd_star, star_star]
                first | exact hw.2
                      | exact right_annihilator_of_sq_eq_zero_imp_zero hred₂ (Or.inr hw.2)
            exact ⟨c, Or.inl rfl, hadj.toWalk.edist_le.trans (by simp)⟩
          · let c :
                nonZeroTwoSidedZeroDivisors
                  (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
              ⟨(star w₁, 0), hmemL (star_ne_zero.mpr hw1)⟩
            have hadj :
                (genZeroDivisorGraph
                  (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).Adj u c := by
              rw [genZeroDivisorGraph_adj]
              refine ⟨fun h ↦ hu2 (congrArg (fun p ↦ p.1.2) h), 1, Or.inl (Prod.ext ?_ ?_)⟩
              · simp only [c, posPow_one, Prod.fst_mul, Prod.fst_star, star_star]
                first | exact hw.1
                      | exact right_annihilator_of_sq_eq_zero_imp_zero hred₁ (Or.inr hw.1)
              · simp [c]
            exact ⟨c, Or.inr rfl, hadj.toWalk.edist_le.trans (by simp)⟩
  let φ := genZeroDivisorGraphIso (cornerProdStarRingEquiv he he_center)
  exact ⟨φ.connected_iff.mpr hprod.1, (ediam_eq_of_iso φ).symm ▸ hprod.2⟩

end ProductDiameterAndCorollaries

end Papers.arxiv_2403_10161
