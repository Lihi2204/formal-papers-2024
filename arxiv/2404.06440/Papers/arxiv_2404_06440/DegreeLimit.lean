module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2404_06440.Basic
public import Papers.arxiv_2404_06440.Degree

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_06440.MonomialCounting
import Papers.arxiv_2404_06440.Polyhedron

/-!
# General-Position Perturbation, Supermultiplicativity, and Existence of Tropical Degree

Formalizes the main convergence proof of Section 3 and the Section 4 box-degree remark of Grigoriev
(`arXiv:2404.06440`) in arbitrary dimension `n`: general-position perturbation on 1D polyhedral
covers, strictly convex breakpoints for repaired `f^{(r)}`, unified supermultiplicativity for
monomial families closed under lattice convex combinations, existence of `degT(V)` and `degTBox(V)`,
and the eventual-polynomial leading-coefficient remark.

## Main declarations

* `edge_subpoly_strictlyConvex_breakpoints`, `concave_edge_perturbation_not_minimal`: repaired
  strictly convex edge-perturbation breakpoints and erratum verification for equation `(9)`
  (`\label{92}`).
* `exists_supermult_indep_of_dim_one`: unified supermultiplicativity `S^{(r)}` for 1D prevarieties.
* `exists_tendsto_tropHilbert_div`, `hasTropDegree_tropDegreeReal_of_dim_one`: existence of the
  tropical degree `degT(V)` (Theorem 3.1).
* `exists_tendsto_tropHilbertBox_div`, `hasTropDegreeBox_tropDegreeBoxReal_of_dim_one`,
  `tropDegreeReal_le_tropDegreeBoxReal_of_dim_one`: existence of `degTBox(V)` and `degT ≤ degTBox`.
* `tropDegreeReal_eq_leadingCoeff_of_eventually_linear`,
  `tropDegreeReal_eq_leadingCoeff_of_eventually_linear_rat`: leading coefficient of an eventual
  linear Hilbert polynomial (Section 3 Remark).

## Source correspondence

Compiled `min-plus_Hilbert-2.tex`:
* Theorem 3.1 (`\label{degree}`, lines 397–399): `exists_tendsto_tropHilbert_div`.
* Repaired `f^{(r)}` (lines 472–537): `edge_subpoly_strictlyConvex_breakpoints`,
  `exists_supermult_indep_of_dim_one`.
* Section 3 Remark (lines 539–541): `tropDegreeReal_eq_leadingCoeff_of_eventually_linear`.
* Section 4 box-degree remark (lines 1131–1135): `exists_tendsto_tropHilbertBox_div`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Perturbation, strictly convex breakpoints, supermultiplicativity, and main theorem -/

private structure OneDimPieceData (n : ℕ) (P : Set (Fin n → ℝ)) where
  x₀ : Fin n → ℝ
  w : Fin n → ℤ
  J : Set ℝ
  hw : w ≠ 0
  hJne : J.Nonempty
  hJcl : IsClosed J
  hJconv : Convex ℝ J
  hP_eq : P = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J}

private lemma exists_piece_sum_of_dim_one {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (hPne : ∀ l, (P l).Nonempty)
    (hP : ∀ l, TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) (P l))
    (hPdim : ∀ l, Module.finrank ℝ (vectorSpan ℝ (P l)) ≤ 1) :
    ∀ l : Fin c, Nonempty (Sum {p : Fin n → ℝ // P l = {p}} (OneDimPieceData n (P l))) := fun l ↦ by
  rcases (by have := hPdim l; omega : Module.finrank ℝ (vectorSpan ℝ (P l)) = 0 ∨
      Module.finrank ℝ (vectorSpan ℝ (P l)) = 1) with hl0 | hl1
  · obtain ⟨p, hp⟩ := eq_singleton_of_finrank_vectorSpan_eq_zero (hPne l) hl0
    exact ⟨Sum.inl ⟨p, hp⟩⟩
  · obtain ⟨x₀, w, J, _, hw, hJne, hJcl, hJconv, _, hP_eq⟩ :=
      exists_integral_line_param_of_finrank_eq_one (hPne l) (hP l) hl1
    exact ⟨Sum.inr ⟨x₀, w, J, hw, hJne, hJcl, hJconv, hP_eq⟩⟩

private lemma exists_perturbed_certificate_of_dim_one {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (piece : ∀ l : Fin c, Sum {p : Fin n → ℝ // P l = {p}} (OneDimPieceData n (P l)))
    (S : Finset (Fin n → ℕ)) (a : S → ℝ) (v : S → Fin n → ℝ)
    (hstrict : ∀ s₀ s : S, s ≠ s₀ →
      (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀ < (∑ j, (s.1 j : ℝ) * v s₀ j) + a s) :
    ∃ a' : S → ℝ,
      (∀ s₀ s : S, s ≠ s₀ →
        (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a' s₀ < (∑ j, (s.1 j : ℝ) * v s₀ j) + a' s) ∧
      (∀ l : Fin c, ∀ d : OneDimPieceData n (P l), piece l = Sum.inr d →
        (∀ s₁ s₂ : S, s₁ ≠ s₂ → (∑ j, (s₁.1 j : ℤ) * d.w j) = (∑ j, (s₂.1 j : ℤ) * d.w j) →
          ∀ x ∈ P l, (∑ j, (s₁.1 j : ℝ) * x j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * x j) + a' s₂) ∧
        (∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ → ∀ x ∈ P l,
          ¬ ((∑ j, (s₁.1 j : ℝ) * x j) + a' s₁ = (∑ j, (s₂.1 j : ℝ) * x j) + a' s₂ ∧
             (∑ j, (s₁.1 j : ℝ) * x j) + a' s₁ = (∑ j, (s₃.1 j : ℝ) * x j) + a' s₃)) ∧
        (BddBelow d.J → ∀ s₁ s₂ : S, s₁ ≠ s₂ →
          let p_lo := d.x₀ + (sInf d.J) • (fun j ↦ (d.w j : ℝ))
          (∑ j, (s₁.1 j : ℝ) * p_lo j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * p_lo j) + a' s₂) ∧
        (BddAbove d.J → ∀ s₁ s₂ : S, s₁ ≠ s₂ →
          let p_hi := d.x₀ + (sSup d.J) • (fun j ↦ (d.w j : ℝ))
          (∑ j, (s₁.1 j : ℝ) * p_hi j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * p_hi j) + a' s₂)) ∧
      (∀ l : Fin c, ∀ p : {p : Fin n → ℝ // P l = {p}}, piece l = Sum.inl p →
        ∀ s₁ s₂ : S, s₁ ≠ s₂ →
          (∑ j, (s₁.1 j : ℝ) * p.1 j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * p.1 j) + a' s₂) := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hS0 | _
  · have hEmpty : IsEmpty S := Fintype.card_eq_zero_iff.mp (by simpa [Fintype.card_coe] using hS0)
    refine ⟨a, hstrict, fun l d _ ↦ ⟨fun s₁ ↦ isEmptyElim s₁, fun s₁ ↦ isEmptyElim s₁,
      fun _ s₁ ↦ isEmptyElim s₁, fun _ s₁ ↦ isEmptyElim s₁⟩, fun l p _ s₁ ↦ isEmptyElim s₁⟩
  · let s := S.card; let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let α : Fin s → Fin n → ℕ := fun i ↦ (eS i).1
    let offDiag : Finset (S × S) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let δ : ℝ := if h2 : offDiag.Nonempty then (offDiag.inf' h2 fun p ↦
      ((∑ j, (p.2.1 j : ℝ) * v p.1 j) + a p.2) - ((∑ j, (p.1.1 j : ℝ) * v p.1 j) + a p.1)) / 2
      else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with h2
      · exact half_pos ((Finset.lt_inf'_iff h2).mpr fun p hp ↦
          sub_pos.mpr (hstrict p.1 p.2 (Finset.mem_filter.mp hp).2.symm))
      · exact zero_lt_one
    let pairC : Fin s → Fin s → (Fin s → ℝ) := fun i₁ i₂ ↦ Pi.single i₁ 1 - Pi.single i₂ 1
    have hpairC_ne : ∀ {i₁ i₂ : Fin s}, i₁ ≠ i₂ → pairC i₁ i₂ ≠ 0 := fun {i₁ _} hne h0 ↦ by
      have hval := congrFun h0 i₁
      simp only [pairC, Pi.sub_apply, Pi.single_apply, Pi.zero_apply, hne, ↓reduceIte] at hval
      norm_num at hval
    have hpairC_sum : ∀ (i₁ i₂ : Fin s) (x : Fin s → ℝ), ∑ i, pairC i₁ i₂ i * x i = x i₁ - x i₂ :=
      fun i₁ i₂ x ↦ by simp [pairC, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    let pairEq (i₁ i₂ : Fin s) (pt : Fin n → ℝ) : (Fin s → ℝ) × ℝ :=
      (pairC i₁ i₂, (∑ j, (α i₂ j : ℝ) * pt j) - (∑ j, (α i₁ j : ℝ) * pt j))
    let pairs := (Finset.univ : Finset (Fin s × Fin s)).filter fun q ↦ q.1 ≠ q.2
    let triples := (Finset.univ : Finset (Fin s × Fin s × Fin s)).filter
      fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
    let endPts (x₀ : Fin n → ℝ) (w : Fin n → ℤ) (J : Set ℝ) : Finset (Fin n → ℝ) :=
      (if BddBelow J then {x₀ + (sInf J) • fun j ↦ (w j : ℝ)} else ∅) ∪
        (if BddAbove J then {x₀ + (sSup J) • fun j ↦ (w j : ℝ)} else ∅)
    let pieceHyps : Fin c → Finset ((Fin s → ℝ) × ℝ) := fun l ↦ match piece l with
      | Sum.inl p => pairs.image fun q ↦ pairEq q.1 q.2 p.1
      | Sum.inr d =>
        let m : Fin s → ℤ := fun i ↦ ∑ j, (α i j : ℤ) * d.w j
        let sameSlope := (pairs.filter fun q ↦ m q.1 = m q.2).image fun q ↦ pairEq q.1 q.2 d.x₀
        let triHyps := (triples.filter fun t ↦
            m t.1 ≠ m t.2.1 ∧ m t.2.1 ≠ m t.2.2 ∧ m t.1 ≠ m t.2.2).image fun t ↦
          let m₁ : ℝ := (m t.1 : ℝ); let m₂ : ℝ := (m t.2.1 : ℝ); let m₃ : ℝ := (m t.2.2 : ℝ)
          ((m₃ - m₂) • Pi.single t.1 1 + (m₁ - m₃) • Pi.single t.2.1 1 +
              (m₂ - m₁) • Pi.single t.2.2 1,
            -((m₃ - m₂) * ∑ j, (α t.1 j : ℝ) * d.x₀ j +
              (m₁ - m₃) * ∑ j, (α t.2.1 j : ℝ) * d.x₀ j +
              (m₂ - m₁) * ∑ j, (α t.2.2 j : ℝ) * d.x₀ j))
        let endHyps := (endPts d.x₀ d.w d.J).biUnion fun pt ↦ pairs.image fun q ↦ pairEq q.1 q.2 pt
        sameSlope ∪ triHyps ∪ endHyps
    let H : Finset ((Fin s → ℝ) × ℝ) := Finset.univ.biUnion pieceHyps
    let eH : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
    have hH_ne : ∀ idx : Fin H.card, (eH idx).1.1 ≠ 0 := fun idx ↦ by
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp (eH idx).2; dsimp only [pieceHyps] at hl
      cases hpl : piece l with
      | inl p =>
        rw [hpl] at hl; obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hl
        rw [← hqeq]; exact hpairC_ne (Finset.mem_filter.mp hq).2
      | inr d =>
        rw [hpl] at hl; simp only [Finset.mem_union] at hl
        rcases hl with (hsame | htri) | hend
        · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hsame
          rw [← hqeq]; exact hpairC_ne (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp htri
          obtain ⟨ht_tri, _, hm23, _⟩ := Finset.mem_filter.mp ht
          obtain ⟨h12, _, h13⟩ := (Finset.mem_filter.mp ht_tri).2
          rw [← hteq]; intro h0; have hv := congrFun h0 t.1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            ite_true, mul_one, h12, h13, ite_false, mul_zero, add_zero, Pi.zero_apply] at hv
          exact (by exact_mod_cast hm23 : ((∑ j, (α t.2.1 j : ℤ) * d.w j : ℤ) : ℝ) ≠
              ((∑ j, (α t.2.2 j : ℤ) * d.w j : ℤ) : ℝ)) (by linarith)
        · obtain ⟨_, _, hqmem⟩ := Finset.mem_biUnion.mp hend
          obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hqmem
          rw [← hqeq]; exact hpairC_ne (Finset.mem_filter.mp hq).2
    obtain ⟨bvec, hb_ball, hb_ne⟩ := exists_mem_ball_forall_ne_zero (fun i ↦ a (eS i)) hδ_pos
      (fun k ↦ (eH k).1.1) (fun k ↦ (eH k).1.2) hH_ne
    let a' : S → ℝ := fun u ↦ bvec (eS.symm u)
    have hpair_ne : ∀ (pt : Fin n → ℝ) {i₁ i₂ : Fin s}, pairEq i₁ i₂ pt ∈ H →
        (∑ j, (α i₁ j : ℝ) * pt j) + bvec i₁ ≠ (∑ j, (α i₂ j : ℝ) * pt j) + bvec i₂ :=
      fun pt i₁ i₂ hmem heq ↦ by
        have h := hb_ne (eH.symm ⟨pairEq i₁ i₂ pt, hmem⟩); rw [Equiv.apply_symm_apply] at h
        apply h; dsimp only [pairEq]; rw [hpairC_sum]; linarith
    have hpair_S : ∀ (pt : Fin n → ℝ) {s₁ s₂ : S}, pairEq (eS.symm s₁) (eS.symm s₂) pt ∈ H →
        (∑ j, (s₁.1 j : ℝ) * pt j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * pt j) + a' s₂ :=
      fun pt s₁ s₂ hmem ↦ by simpa only [α, Equiv.apply_symm_apply, a'] using hpair_ne pt hmem
    have hsame_slope_ne : ∀ (l : Fin c) (d : OneDimPieceData n (P l)), piece l = Sum.inr d →
        ∀ (s₁ s₂ : S), s₁ ≠ s₂ → (∑ j, (s₁.1 j : ℤ) * d.w j) = (∑ j, (s₂.1 j : ℤ) * d.w j) →
        (∑ j, (s₁.1 j : ℝ) * d.x₀ j) + a' s₁ ≠ (∑ j, (s₂.1 j : ℝ) * d.x₀ j) + a' s₂ :=
      fun l d hpl s₁ s₂ hne hm ↦ hpair_S d.x₀ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by
        simp only [pieceHyps, hpl, Finset.mem_union]; left; left
        exact Finset.mem_image.mpr ⟨(eS.symm s₁, eS.symm s₂), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, eS.symm.injective.ne hne⟩,
            by simpa [α] using hm⟩, rfl⟩⟩)
    refine ⟨a', fun s₀ s₁ hne ↦ ?_, fun l d hpl ↦ ⟨?_, ?_, ?_, ?_⟩, fun l p hpl s₁ s₂ hne ↦ ?_⟩
    · have hne' : (s₀, s₁) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
      have h2δ : 2 * δ ≤ ((∑ j, (s₁.1 j : ℝ) * v s₀ j) + a s₁) -
          ((∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀) := by
        dsimp only [δ]; split_ifs with hn
        · linarith [Finset.inf'_le (f := fun p : S × S ↦
            ((∑ j, (p.2.1 j : ℝ) * v p.1 j) + a p.2) -
              ((∑ j, (p.1.1 j : ℝ) * v p.1 j) + a p.1)) hne']
        · exact False.elim (hn ⟨(s₀, s₁), hne'⟩)
      have hb0 := abs_lt.mp (by simpa using hb_ball (eS.symm s₀))
      have hb1 := abs_lt.mp (by simpa using hb_ball (eS.symm s₁))
      dsimp only [a'] at *; linarith
    · intro s₁ s₂ hne hm x hxP; rw [d.hP_eq] at hxP; obtain ⟨t, _, rfl⟩ := hxP
      rw [dot_add_smul_int, dot_add_smul_int, (by exact_mod_cast hm :
        ((∑ j, (s₁.1 j : ℤ) * d.w j : ℤ) : ℝ) = ((∑ j, (s₂.1 j : ℤ) * d.w j : ℤ) : ℝ))]
      intro heq; exact hsame_slope_ne l d hpl s₁ s₂ hne hm (by linarith)
    · intro s₁ s₂ s₃ h12 h23 h13 x hxP ⟨heq12, heq13⟩
      rw [d.hP_eq] at hxP; obtain ⟨t, _, rfl⟩ := hxP
      let m₁ : ℤ := ∑ j, (s₁.1 j : ℤ) * d.w j; let m₂ : ℤ := ∑ j, (s₂.1 j : ℤ) * d.w j
      let m₃ : ℤ := ∑ j, (s₃.1 j : ℤ) * d.w j
      rw [dot_add_smul_int, dot_add_smul_int] at heq12 heq13
      have hm12 : m₁ ≠ m₂ := fun hm ↦ hsame_slope_ne l d hpl s₁ s₂ h12 hm
        (by rw [(by exact_mod_cast hm : (m₁ : ℝ) = m₂)] at heq12; linarith)
      have hm23 : m₂ ≠ m₃ := fun hm ↦ hsame_slope_ne l d hpl s₂ s₃ h23 hm
        (by rw [(by exact_mod_cast hm : (m₂ : ℝ) = m₃)] at heq12; linarith)
      have hm13 : m₁ ≠ m₃ := fun hm ↦ hsame_slope_ne l d hpl s₁ s₃ h13 hm
        (by rw [(by exact_mod_cast hm : (m₁ : ℝ) = m₃)] at heq13; linarith)
      let i₁ := eS.symm s₁; let i₂ := eS.symm s₂; let i₃ := eS.symm s₃
      have htri_mem : ((((m₃ : ℝ) - m₂) • Pi.single i₁ 1 + ((m₁ : ℝ) - m₃) • Pi.single i₂ 1 +
            ((m₂ : ℝ) - m₁) • Pi.single i₃ 1),
          -(((m₃ : ℝ) - m₂) * ∑ j, (s₁.1 j : ℝ) * d.x₀ j +
            ((m₁ : ℝ) - m₃) * ∑ j, (s₂.1 j : ℝ) * d.x₀ j +
            ((m₂ : ℝ) - m₁) * ∑ j, (s₃.1 j : ℝ) * d.x₀ j)) ∈ H :=
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by
          simp only [pieceHyps, hpl, Finset.mem_union]; left; right
          refine Finset.mem_image.mpr ⟨(i₁, i₂, i₃), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, eS.symm.injective.ne h12,
              eS.symm.injective.ne h23, eS.symm.injective.ne h13⟩, ?_⟩,
            by simp [α, i₁, i₂, i₃, m₁, m₂, m₃]⟩
          simpa only [α, i₁, i₂, i₃, Equiv.apply_symm_apply] using ⟨hm12, hm23, hm13⟩⟩
      have htri_ne := hb_ne (eH.symm ⟨_, htri_mem⟩); rw [Equiv.apply_symm_apply] at htri_ne
      have hpick : ∀ k : Fin s, ∑ i : Fin s, (Pi.single k (1 : ℝ) : Fin s → ℝ) i * bvec i =
          bvec k := fun k ↦ by simp [Pi.single_apply]
      have hsum_tri : ∑ i : Fin s, (((m₃ : ℝ) - m₂) • (Pi.single i₁ 1 : Fin s → ℝ) +
          ((m₁ : ℝ) - m₃) • (Pi.single i₂ 1 : Fin s → ℝ) +
          ((m₂ : ℝ) - m₁) • (Pi.single i₃ 1 : Fin s → ℝ)) i * bvec i =
          ((m₃ : ℝ) - m₂) * a' s₁ + ((m₁ : ℝ) - m₃) * a' s₂ + ((m₂ : ℝ) - m₁) * a' s₃ := by
        simp only [Pi.add_apply, Pi.smul_apply, add_mul, smul_eq_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum, hpick]; rfl
      dsimp only at htri_ne; rw [hsum_tri] at htri_ne; apply htri_ne
      linear_combination (m₃ - m₁ : ℝ) * heq12 + ((m₁ : ℝ) - m₂) * heq13
    · intro hbb s₁ s₂ hne p_lo
      exact hpair_S p_lo (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by
        simp only [pieceHyps, hpl, Finset.mem_union]; right
        exact Finset.mem_biUnion.mpr ⟨p_lo, by simp [endPts, hbb, p_lo], Finset.mem_image.mpr
          ⟨(eS.symm s₁, eS.symm s₂), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, eS.symm.injective.ne hne⟩, rfl⟩⟩⟩)
    · intro hba s₁ s₂ hne p_hi
      exact hpair_S p_hi (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by
        simp only [pieceHyps, hpl, Finset.mem_union]; right
        exact Finset.mem_biUnion.mpr ⟨p_hi, by simp [endPts, hba, p_hi], Finset.mem_image.mpr
          ⟨(eS.symm s₁, eS.symm s₂), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, eS.symm.injective.ne hne⟩, rfl⟩⟩⟩)
    · exact hpair_S p.1 (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by
        simp only [pieceHyps, hpl]
        exact Finset.mem_image.mpr ⟨(eS.symm s₁, eS.symm s₂), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, eS.symm.injective.ne hne⟩, rfl⟩⟩)

/-- Univariate check for the repaired strictly convex perturbation `a_p = -ε * p * (r - p)`:
all `r + 1` slopes attain strict minima and the `r` breakpoints are strictly ordered. -/
theorem edge_subpoly_strictlyConvex_breakpoints {r : ℕ} (_hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let a : Fin (r + 1) → ℝ := fun p ↦ -ε * (p.1 : ℝ) * ((r - p.1 : ℕ) : ℝ)
    (∀ p : Fin (r + 1), ∃ x : ℝ, ∀ q : Fin (r + 1), q ≠ p →
      a p + (p.1 : ℝ) * x < a q + (q.1 : ℝ) * x) ∧
    (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l ≤ r),
      let x := a ⟨l - 1, by omega⟩ - a ⟨l, by omega⟩
      a ⟨l - 1, by omega⟩ + ((l - 1 : ℕ) : ℝ) * x = a ⟨l, by omega⟩ + (l : ℝ) * x ∧
      ∀ q : Fin (r + 1), q.1 ≠ l - 1 → q.1 ≠ l →
        a ⟨l, by omega⟩ + (l : ℝ) * x < a q + (q.1 : ℝ) * x) ∧
    (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      a ⟨l, by omega⟩ - a ⟨l + 1, by omega⟩ < a ⟨l - 1, by omega⟩ - a ⟨l, by omega⟩) := by
  intro a
  refine strictlyConvex_piecewise_min_breakpoints a fun l hl1 hlr ↦ ?_
  dsimp only [a]
  have hr_ge : l + 1 ≤ r := hlr
  have h1 : ((r - l : ℕ) : ℝ) = (r : ℝ) - l := Nat.cast_sub (by omega)
  have h2 : ((r - (l - 1) : ℕ) : ℝ) = (r : ℝ) - (l - 1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hl1]; push_cast; ring
  have h3 : ((r - (l + 1) : ℕ) : ℝ) = (r : ℝ) - (l + 1 : ℝ) := by
    rw [Nat.cast_sub hr_ge, Nat.cast_add, Nat.cast_one]
  have h4 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1, Nat.cast_one]
  have h5 : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, h3, h4, h5]; nlinarith

/-- With the strictly concave perturbation `+ε * p * (r - p)` (`ε > 0`), every interior term
`1 ≤ p ≤ r - 1` lies strictly above `min (r * L₁ x) (r * L₂ x)` everywhere. -/
theorem concave_edge_perturbation_not_minimal {n r : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r - 1) (α₁ α₂ : Fin n → ℕ) (a₁ a₂ : ℝ) (x : Fin n → ℝ) :
    min ((r : ℝ) * ((∑ j, (α₁ j : ℝ) * x j) + a₁))
        ((r : ℝ) * ((∑ j, (α₂ j : ℝ) * x j) + a₂)) <
      ((r - p : ℕ) : ℝ) * ((∑ j, (α₁ j : ℝ) * x j) + a₁) +
        (p : ℝ) * ((∑ j, (α₂ j : ℝ) * x j) + a₂) + ε * (p : ℝ) * ((r - p : ℕ) : ℝ) := by
  have hpr_pos : (0 : ℝ) < ((r - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrp : ((r - p : ℕ) : ℝ) + (p : ℝ) = (r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega)
  have heps : 0 < ε * (p : ℝ) * ((r - p : ℕ) : ℝ) := by positivity
  set L₁ := (∑ j, (α₁ j : ℝ) * x j) + a₁; set L₂ := (∑ j, (α₂ j : ℝ) * x j) + a₂
  rcases le_total L₁ L₂ with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)),
      show (r : ℝ) * L₁ = ((r - p : ℕ) : ℝ) * L₁ + (p : ℝ) * L₁ by rw [← hrp, add_mul]]; nlinarith
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)),
      show (r : ℝ) * L₂ = ((r - p : ℕ) : ℝ) * L₂ + (p : ℝ) * L₂ by rw [← hrp, add_mul]]; nlinarith

private lemma edge_eval_quadratic_formula {r q p₀ : ℕ} (hq : q ≤ r)
    (ε L₁ L₂ : ℝ) (hdiff : L₁ - L₂ = ε * (2 * (p₀ : ℝ) - r)) :
    ((r - q : ℕ) : ℝ) * L₁ + (q : ℝ) * L₂ - ε * ((q : ℝ) * ((r - q : ℕ) : ℝ)) =
      (r : ℝ) * L₁ + ε * ((q : ℝ) ^ 2 - 2 * (p₀ : ℝ) * q) := by
  rw [Nat.cast_sub hq, show L₂ = L₁ - ε * (2 * (p₀ : ℝ) - r) by linarith]; ring

private lemma supermult_fexp_inj {n r s : ℕ} (hr : 1 ≤ r) (S : Finset (Fin n → ℕ))
    (eS : Fin s ≃ S) (E : Finset (Fin s × Fin s)) (hElt : ∀ e ∈ E, e.1 < e.2)
    (a : S → ℝ) (v : S → Fin n → ℝ)
    (hstrict : ∀ s₀ u : S, u ≠ s₀ →
      (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀ < (∑ j, (u.1 j : ℝ) * v s₀ j) + a u)
    (v_e : E → Fin n → ℝ)
    (htie : ∀ e : E,
      (∑ j, ((eS e.1.1).1 j : ℝ) * v_e e j) + a (eS e.1.1) =
        (∑ j, ((eS e.1.2).1 j : ℝ) * v_e e j) + a (eS e.1.2) ∧
      ∀ u : S, u ≠ eS e.1.1 → u ≠ eS e.1.2 →
        (∑ j, ((eS e.1.1).1 j : ℝ) * v_e e j) + a (eS e.1.1) <
          (∑ j, (u.1 j : ℝ) * v_e e j) + a u) :
    Function.Injective (Sum.elim (fun (u : S) (j : Fin n) ↦ r * u.1 j)
      (fun (ep : E × Fin (r - 1)) (j : Fin n) ↦
        (r - (ep.2.1 + 1)) * (eS ep.1.1.1).1 j + (ep.2.1 + 1) * (eS ep.1.1.2).1 j)) := by
  have hdisj := disjoint_open_combos_of_strict_witnesses hr S a v hstrict
  rintro (s₁ | ⟨e₁, p₁⟩) (s₂ | ⟨e₂, p₂⟩) heq
  · dsimp only [Sum.elim_inl] at heq
    exact congrArg Sum.inl (Subtype.ext (funext fun j ↦
      Nat.eq_of_mul_eq_mul_left hr (congrFun heq j)))
  · dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
    exact False.elim (hdisj.1 (u := s₁) (eS.injective.ne (hElt e₂.1 e₂.2).ne) (v_e e₂) _
      rfl (htie e₂).1.symm (htie e₂).2 (p := p₂.1 + 1) (Nat.succ_pos _) (by omega) heq.symm)
  · dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
    exact False.elim (hdisj.1 (u := s₂) (eS.injective.ne (hElt e₁.1 e₁.2).ne) (v_e e₁) _
      rfl (htie e₁).1.symm (htie e₁).2 (p := p₁.1 + 1) (Nat.succ_pos _) (by omega) heq)
  · dsimp only [Sum.elim_inr] at heq
    have hne1 : eS e₁.1.1 ≠ eS e₁.1.2 := eS.injective.ne (hElt e₁.1 e₁.2).ne
    have hne2 : eS e₂.1.1 ≠ eS e₂.1.2 := eS.injective.ne (hElt e₂.1 e₂.2).ne
    obtain ⟨hset, hsame, _⟩ := hdisj.2 hne1 hne2 (v_e e₁) (v_e e₂) _ _
      rfl (htie e₁).1.symm (htie e₁).2 rfl (htie e₂).1.symm (htie e₂).2
      (p := p₁.1 + 1) (p' := p₂.1 + 1) (Nat.succ_pos _) (by omega) (Nat.succ_pos _) (by omega) heq
    have h1lt := hElt e₁.1 e₁.2; have h2lt := hElt e₂.1 e₂.2
    have hm1 : (eS e₁.1.1).1 ∈ ({(eS e₂.1.1).1, (eS e₂.1.2).1} : Finset _) :=
      hset ▸ Finset.mem_insert_self _ _
    have hm2 : (eS e₁.1.2).1 ∈ ({(eS e₂.1.1).1, (eS e₂.1.2).1} : Finset _) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact False.elim (hne1 (Subtype.ext (h11.trans h21.symm)))
    · have he_eq : e₁ = e₂ :=
        Subtype.ext (Prod.ext (eS.injective (Subtype.ext h11)) (eS.injective (Subtype.ext h22)))
      have hp_eq : p₁ = p₂ :=
        Fin.ext (Nat.succ.inj (hsame (Subtype.ext h11) (Subtype.ext h22)))
      subst he_eq hp_eq; rfl
    · have := eS.injective (Subtype.ext h12); have := eS.injective (Subtype.ext h21); omega
    · exact False.elim (hne1 (Subtype.ext (h12.trans h22.symm)))

private lemma supermult_base_strict_lt {S : Type*} {r : ℕ} (_hr : 1 ≤ r)
    (L : S → ℝ) (s₀ s₁ s₂ : S) (hs12 : s₁ ≠ s₂) (δ_base ε : ℝ)
    (hmin : ∀ u : S, u ≠ s₀ → L s₀ + δ_base ≤ L u)
    (hδ_pos : 0 < δ_base) (hε_pos : 0 < ε) (hε_lt : ε * (r : ℝ) ^ 2 < δ_base)
    {p : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r - 1) :
    (r : ℝ) * L s₀ <
      ((r - p : ℕ) : ℝ) * L s₁ + (p : ℝ) * L s₂ - ε * ((p : ℝ) * ((r - p : ℕ) : ℝ)) := by
  have hp_le : p ≤ r := by omega
  have h1 : (1 : ℝ) ≤ ((r - p : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ r - p by omega
  have h2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hrp : ((r - p : ℕ) : ℝ) + (p : ℝ) = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hp_le
  have hep_le : (p : ℝ) * ((r - p : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
    nlinarith [show (p : ℝ) ≤ r by exact_mod_cast hp_le,
      show ((r - p : ℕ) : ℝ) ≤ r by exact_mod_cast Nat.sub_le r p]
  have hn : ∀ u : S, L s₀ ≤ L u := fun u ↦ by
    by_cases hu : u = s₀
    · subst hu; exact le_rfl
    · linarith [hmin u hu]
  have hgap : δ_base ≤ ((r - p : ℕ) : ℝ) * (L s₁ - L s₀) + (p : ℝ) * (L s₂ - L s₀) := by
    by_cases h10 : s₁ = s₀
    · have := hmin s₂ (fun h ↦ hs12 (h10.trans h.symm)); have := hn s₁; nlinarith
    · have := hmin s₁ h10; have := hn s₂; nlinarith
  have hrs : (r : ℝ) * L s₀ = ((r - p : ℕ) : ℝ) * L s₀ + (p : ℝ) * L s₀ := by rw [← hrp, add_mul]
  nlinarith

private lemma supermult_edge_strict_lt {S : Type*} {r : ℕ} (hr : 1 ≤ r)
    (s₁ s₂ : S) (L L₀ : S → ℝ) (b₀ δ_e stepBound ε : ℝ) {p₀ : ℕ} (hp₀1 : 1 ≤ p₀) (hp₀r : p₀ ≤ r - 1)
    (hdiff : L s₁ - L s₂ = ε * (2 * (p₀ : ℝ) - r))
    (hstep : ∀ u : S, |L u - L₀ u| ≤ stepBound)
    (hL₀1 : L₀ s₁ = b₀) (hL₀2 : L₀ s₂ = b₀)
    (hL₀_other : ∀ u : S, u ≠ s₁ → u ≠ s₂ → b₀ + δ_e ≤ L₀ u)
    (hδ_pos : 0 < δ_e) (hε_pos : 0 < ε) (hbound : 2 * (r : ℝ) * stepBound + ε * (r : ℝ) ^ 2 < δ_e) :
    let lhs := ((r - p₀ : ℕ) : ℝ) * L s₁ + (p₀ : ℝ) * L s₂ -
      ε * ((p₀ : ℝ) * ((r - p₀ : ℕ) : ℝ))
    (∀ u : S, lhs < (r : ℝ) * L u) ∧
    (∀ t₁ t₂ : S, t₁ ≠ t₂ → ∀ {p : ℕ}, 1 ≤ p → p ≤ r - 1 →
      ({t₁, t₂} : Set S) ≠ {s₁, s₂} ∨ (t₁ = s₁ ∧ t₂ = s₂ ∧ p ≠ p₀) →
      lhs < ((r - p : ℕ) : ℝ) * L t₁ + (p : ℝ) * L t₂ - ε * ((p : ℝ) * ((r - p : ℕ) : ℝ))) := by
  intro lhs
  have hp₀_le : p₀ ≤ r := by omega
  have hstep_nn : 0 ≤ stepBound := (abs_nonneg _).trans (hstep s₁)
  have hLHS_le : lhs ≤ (r : ℝ) * b₀ + (r : ℝ) * stepBound := by
    have hb1 : L s₁ ≤ b₀ + stepBound := by linarith [(abs_le.mp (hstep s₁)).2]
    have hb2 : L s₂ ≤ b₀ + stepBound := by linarith [(abs_le.mp (hstep s₂)).2]
    have hsum : ((r - p₀ : ℕ) : ℝ) * L s₁ + (p₀ : ℝ) * L s₂ ≤
        ((r - p₀ : ℕ) : ℝ) * (b₀ + stepBound) + (p₀ : ℝ) * (b₀ + stepBound) := by gcongr
    have hrp : ((r - p₀ : ℕ) : ℝ) + (p₀ : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hp₀_le
    rw [← add_mul, hrp] at hsum
    have hnn : 0 ≤ ε * ((p₀ : ℝ) * ((r - p₀ : ℕ) : ℝ)) := by positivity
    dsimp only [lhs]; linarith
  have hsame_ge : ∀ u : S, b₀ - stepBound ≤ L u := fun u ↦ by
    have hu0 : b₀ ≤ L₀ u := by
      by_cases h1 : u = s₁
      · rw [h1, hL₀1]
      · by_cases h2 : u = s₂
        · rw [h2, hL₀2]
        · linarith [hL₀_other u h1 h2]
    linarith [(abs_le.mp (hstep u)).1]
  have hother_ge : ∀ u : S, u ≠ s₁ → u ≠ s₂ → b₀ + δ_e - stepBound ≤ L u := fun u h1 h2 ↦ by
    linarith [hL₀_other u h1 h2, (abs_le.mp (hstep u)).1]
  have hp₀_eq : lhs = (r : ℝ) * L s₁ + ε * ((p₀ : ℝ) ^ 2 - 2 * (p₀ : ℝ) * p₀) :=
    edge_eval_quadratic_formula hp₀_le ε (L s₁) (L s₂) hdiff
  constructor
  · intro u
    by_cases hu1 : u = s₁
    · subst hu1; have h0 := edge_eval_quadratic_formula (Nat.zero_le r) ε (L u) (L s₂) hdiff
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul] at h0
      have hsq : 0 < ε * (p₀ : ℝ) ^ 2 :=
        mul_pos hε_pos (sq_pos_of_ne_zero (Nat.cast_pos.mpr hp₀1).ne')
      linarith
    · by_cases hu2 : u = s₂
      · subst hu2; have hr0 := edge_eval_quadratic_formula (le_refl r) ε (L s₁) (L u) hdiff
        simp only [Nat.sub_self, Nat.cast_zero, mul_zero] at hr0
        have hsq : 0 < ε * ((r : ℝ) - p₀) ^ 2 :=
          mul_pos hε_pos (sq_pos_of_ne_zero (sub_pos.mpr (Nat.cast_lt.mpr (by omega))).ne')
        linarith
      · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have := hother_ge u hu1 hu2; nlinarith
  · intro t₁ t₂ ht12 p hp1 hpr hcase
    rcases hcase with hdiff_set | ⟨rfl, rfl, hpne⟩
    · have hout : (t₁ ≠ s₁ ∧ t₁ ≠ s₂) ∨ (t₂ ≠ s₁ ∧ t₂ ≠ s₂) := by
        by_cases h1 : t₁ ≠ s₁ ∧ t₁ ≠ s₂
        · exact Or.inl h1
        · by_cases h2 : t₂ ≠ s₁ ∧ t₂ ≠ s₂
          · exact Or.inr h2
          · exfalso; apply hdiff_set; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            by_cases h11 : t₁ = s₁ <;> by_cases h12 : t₁ = s₂ <;>
              by_cases h21 : t₂ = s₁ <;> by_cases h22 : t₂ = s₂ <;> simp_all; tauto
      have hp_le : p ≤ r := by omega
      have hrsum : ((r - p : ℕ) : ℝ) + (p : ℝ) = (r : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp_le
      have hep_le : (p : ℝ) * ((r - p : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
        nlinarith [show (p : ℝ) ≤ r by exact_mod_cast hp_le,
          show ((r - p : ℕ) : ℝ) ≤ r by exact_mod_cast Nat.sub_le r p]
      have hpair_ge : ∀ x y : S, x ≠ s₁ → x ≠ s₂ → ∀ a_w b_w : ℝ, 1 ≤ a_w → 0 ≤ b_w →
          a_w + b_w = r →
          (r : ℝ) * b₀ + δ_e - (r : ℝ) * stepBound ≤ a_w * L x + b_w * L y :=
        fun x y hx1 hx2 aw bw haw hbw hsumw ↦ by
          have hx := hother_ge x hx1 hx2; have hy := hsame_ge y
          have h1 : aw * (b₀ + δ_e - stepBound) + bw * (b₀ - stepBound) ≤ aw * L x + bw * L y := by
            gcongr
          have h2 : δ_e ≤ aw * δ_e := le_mul_of_one_le_left hδ_pos.le haw
          have h3 : aw * (b₀ + δ_e - stepBound) + bw * (b₀ - stepBound) =
              (r : ℝ) * b₀ + aw * δ_e - (r : ℝ) * stepBound := by rw [← hsumw]; ring
          linarith
      have hmain : (r : ℝ) * b₀ + δ_e - (r : ℝ) * stepBound ≤
          ((r - p : ℕ) : ℝ) * L t₁ + (p : ℝ) * L t₂ := by
        rcases hout with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
        · exact hpair_ge t₁ t₂ ha1 ha2 _ _ (by exact_mod_cast show 1 ≤ r - p by omega)
            (Nat.cast_nonneg _) hrsum
        · rw [add_comm (((r - p : ℕ) : ℝ) * L t₁)]
          exact hpair_ge t₂ t₁ hb1 hb2 _ _ (by exact_mod_cast hp1) (Nat.cast_nonneg _)
            (by linarith)
      linarith [mul_le_mul_of_nonneg_left hep_le hε_pos.le]
    · have hq := edge_eval_quadratic_formula (by omega : p ≤ r) ε (L t₁) (L t₂) hdiff
      have hsq : 0 < ε * ((p : ℝ) - p₀) ^ 2 :=
        mul_pos hε_pos (sq_pos_of_ne_zero fun h ↦ hpne (by exact_mod_cast sub_eq_zero.mp h))
      linarith

/-- Unified supermultiplicativity for 1-dimensional min-plus prevarieties, valid for any
monomial family `U : ℕ → Finset (Fin n → ℕ)` closed under lattice convex combinations. -/
theorem exists_supermult_indep_of_dim_one {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1)
    (U : ℕ → Finset (Fin n → ℕ))
    (hU_comb : ∀ k r, 1 ≤ k → 1 ≤ r → ∀ α ∈ U k, ∀ β ∈ U k, ∀ p ≤ r,
      (fun j ↦ (r - p) * α j + p * β j) ∈ U (k * r)) :
    ∃ c : ℝ, ∀ k r, 1 ≤ k → 1 ≤ r →
      ∀ S ⊆ U k, TropMonomialsIndepOn V S →
        ∃ S' ⊆ U (k * r), TropMonomialsIndepOn V S' ∧
          (r : ℝ) * ((S.card : ℝ) - c) ≤ (S'.card : ℝ) := by
  classical
  obtain ⟨c, P, _, hV_eq, hPne, hP, hPdim⟩ := exists_polyhedral_cover_dim_one hV hdim
  have hpiece_ne := exists_piece_sum_of_dim_one P hPne hP hPdim
  let piece' : ∀ l : Fin c, Sum {p : Fin n → ℝ // P l = {p}} (OneDimPieceData n (P l)) :=
    fun l ↦ Classical.choice (hpiece_ne l)
  refine ⟨(c : ℝ), fun k r hk hr S hS_sub hind ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | _
  · refine ⟨∅, Finset.empty_subset _, tropMonomialsIndepOn_empty V, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub]
    have h0 : (0 : ℝ) ≤ (r : ℝ) * (c : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  · change TropIndependentOn V (fun s : S ↦ tropMonomial s.1) at hind
    obtain ⟨a, v, hv, _, hcert⟩ := hind
    have hcert' : ∀ s₀ s : S, s ≠ s₀ →
        (∑ j, (s₀.1 j : ℝ) * v s₀ j) + a s₀ < (∑ j, (s.1 j : ℝ) * v s₀ j) + a s := fun s₀ s hne ↦ by
      have h := hcert s₀ s hne
      simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at h; linarith
    obtain ⟨a', hstrict', h1d', h0d'⟩ :=
      exists_perturbed_certificate_of_dim_one P piece' S a v hcert'
    let G := activeEdgeGraph P S a'
    have hP_cov : ∀ l : Fin c, (∃ p : Fin n → ℝ, P l = {p}) ∨
        ∃ (x₀ : Fin n → ℝ) (w : Fin n → ℤ) (J : Set ℝ),
          IsClosed J ∧ Convex ℝ J ∧ P l = {x₀ + t • (fun j ↦ (w j : ℝ)) | t ∈ J} := fun l ↦ by
      cases hpl : piece' l with
      | inl p => exact Or.inl ⟨p.1, p.2⟩
      | inr d => exact Or.inr ⟨d.x₀, d.w, d.J, d.hJcl, d.hJconv, d.hP_eq⟩
    have hno3 : ∀ l : Fin c, ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ → ∀ x ∈ P l,
        ¬ ((∑ j, (s₁.1 j : ℝ) * x j) + a' s₁ = (∑ j, (s₂.1 j : ℝ) * x j) + a' s₂ ∧
           (∑ j, (s₁.1 j : ℝ) * x j) + a' s₁ = (∑ j, (s₃.1 j : ℝ) * x j) + a' s₃) :=
      fun l s₁ s₂ s₃ h12 h23 h13 x hxP ⟨he12, he13⟩ ↦ by
        cases hpl : piece' l with
        | inl p =>
          rw [p.2, Set.mem_singleton_iff] at hxP; subst hxP; exact h0d' l p hpl s₁ s₂ h12 he12
        | inr d => exact (h1d' l d hpl).2.1 s₁ s₂ s₃ h12 h23 h13 x hxP ⟨he12, he13⟩
    have ⟨_, hcard_graph⟩ := connectedComponents_activeEdgeGraph_le P S a' v
      (fun s ↦ Set.mem_iUnion.mp (hV_eq ▸ hv s)) hstrict' hP_cov hno3
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let E : Finset (Fin S.card × Fin S.card) :=
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ G.Adj (eS p.1) (eS p.2)
    have hE_card : E.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ ↦ s(eS p.1, eS p.2))
        (fun p hp ↦ by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact (Finset.mem_filter.mp hp).2.2)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hp₁).2.1; have h2 := (Finset.mem_filter.mp hp₂).2.1
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext (eS.injective ha) (eS.injective hb)
          · have := eS.injective ha; have := eS.injective hb; omega)
        (fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hne : eS.symm u ≠ eS.symm v := fun h ↦
            G.loopless.irrefl u (by rwa [← eS.symm.injective h] at he)
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact ⟨(eS.symm u, eS.symm v),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa⟩, by simp⟩
          · exact ⟨(eS.symm v, eS.symm u),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using he.symm⟩,
              by simp [Sym2.eq_swap]⟩)
    have hedge_data : ∀ e : E, ∃ (l : Fin c) (d : OneDimPieceData n (P l)) (t_e η_e : ℝ),
        piece' l = Sum.inr d ∧ t_e ∈ d.J ∧ 0 < η_e ∧ Set.Ioo (t_e - η_e) (t_e + η_e) ⊆ d.J ∧
        (let v_e := d.x₀ + t_e • (fun j ↦ (d.w j : ℝ))
         (∑ j, ((eS e.1.1).1 j : ℝ) * v_e j) + a' (eS e.1.1) =
           (∑ j, ((eS e.1.2).1 j : ℝ) * v_e j) + a' (eS e.1.2) ∧
         ∀ s : S, s ≠ eS e.1.1 → s ≠ eS e.1.2 →
           (∑ j, ((eS e.1.1).1 j : ℝ) * v_e j) + a' (eS e.1.1) <
             (∑ j, (s.1 j : ℝ) * v_e j) + a' s) := by
      intro e
      have hne_s : eS e.1.1 ≠ eS e.1.2 := eS.injective.ne (Finset.mem_filter.mp e.2).2.1.ne
      obtain ⟨_, l, v_e, hv_e, heq, hst⟩ :=
        (activeEdgeGraph_adj_iff P S a').mp (Finset.mem_filter.mp e.2).2.2
      cases hpl : piece' l with
      | inl p =>
        exfalso; rw [p.2, Set.mem_singleton_iff] at hv_e; subst hv_e
        exact h0d' l p hpl _ _ hne_s heq
      | inr d =>
        rw [d.hP_eq] at hv_e; obtain ⟨t_e, ht_e, hvt⟩ := hv_e
        have hlo : BddBelow d.J → t_e ≠ sInf d.J := fun hbb hinf ↦
          (h1d' l d hpl).2.2.1 hbb _ _ hne_s (by rw [← hinf, hvt]; exact heq)
        have hhi : BddAbove d.J → t_e ≠ sSup d.J := fun hba hsup ↦
          (h1d' l d hpl).2.2.2 hba _ _ hne_s (by rw [← hsup, hvt]; exact heq)
        obtain ⟨η_e, hη_pos, hIoo⟩ := closed_convex_interior_Ioo d.hJcl d.hJconv ht_e hlo hhi
        exact ⟨l, d, t_e, η_e, hpl, ht_e, hη_pos, hIoo, by simpa only [hvt] using And.intro heq hst⟩
    choose l_e d_e t_e η_e hpl_e ht_e hη_e hIoo_e htie_e using hedge_data
    let L : S → (Fin n → ℝ) → ℝ := fun s x ↦ (∑ j, (s.1 j : ℝ) * x j) + a' s
    let v_e : E → Fin n → ℝ := fun e ↦ (d_e e).x₀ + t_e e • (fun j ↦ ((d_e e).w j : ℝ))
    let d_slope : E → ℝ := fun e ↦
      ((∑ j, ((eS e.1.1).1 j : ℤ) * (d_e e).w j : ℤ) : ℝ) -
        ((∑ j, ((eS e.1.2).1 j : ℤ) * (d_e e).w j : ℤ) : ℝ)
    have hd_slope_ne : ∀ e : E, d_slope e ≠ 0 := fun e h0 ↦
      (h1d' (l_e e) (d_e e) (hpl_e e)).1 _ _ (eS.injective.ne (Finset.mem_filter.mp e.2).2.1.ne)
        (by exact_mod_cast sub_eq_zero.mp h0) (v_e e)
        (by rw [(d_e e).hP_eq]; exact ⟨t_e e, ht_e e, rfl⟩) (htie_e e).1
    let offDiag : Finset (S × S) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let δ_base : ℝ := if h2 : offDiag.Nonempty then
      offDiag.inf' h2 fun p ↦ L p.2 (v p.1) - L p.1 (v p.1) else 1
    have hδ_base_pos : 0 < δ_base := by
      dsimp only [δ_base]; split_ifs with h2
      · exact (Finset.lt_inf'_iff h2).mpr fun p hp ↦
          sub_pos.mpr (hstrict' p.1 p.2 (Finset.mem_filter.mp hp).2.symm)
      · exact zero_lt_one
    let M_of : E → ℝ := fun e ↦ ∑ s : S, |((∑ j, (s.1 j : ℤ) * (d_e e).w j : ℤ) : ℝ)|
    let rem_of : E → Finset S := fun e ↦ Finset.univ.filter fun s ↦ s ≠ eS e.1.1 ∧ s ≠ eS e.1.2
    let δ_of : E → ℝ := fun e ↦ if hrem : (rem_of e).Nonempty then
      (rem_of e).inf' hrem fun s ↦ L s (v_e e) - L (eS e.1.1) (v_e e) else 1
    let edgeBound : E → ℝ := fun e ↦
      min (η_e e * |d_slope e| / (r : ℝ))
        (δ_of e * |d_slope e| / (2 * (r : ℝ) ^ 2 * M_of e + (r : ℝ) ^ 2 * |d_slope e| + 1))
    have hδ_of_pos : ∀ e : E, 0 < δ_of e := fun e ↦ by
      dsimp only [δ_of]; split_ifs with hrem
      · exact (Finset.lt_inf'_iff hrem).mpr fun s hs ↦
          sub_pos.mpr ((htie_e e).2 s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2)
      · exact zero_lt_one
    have hedgeBound_pos : ∀ e : E, 0 < edgeBound e := fun e ↦ by
      have hda := abs_pos.mpr (hd_slope_ne e); have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hden : 0 < 2 * (r : ℝ) ^ 2 * M_of e + (r : ℝ) ^ 2 * |d_slope e| + 1 := by positivity
      exact lt_min (div_pos (mul_pos (hη_e e) hda) hrp) (div_pos (mul_pos (hδ_of_pos e) hda) hden)
    let ε_cap : ℝ := if hEne : (Finset.univ : Finset E).Nonempty then
      min (δ_base / ((r : ℝ) ^ 2 + 1)) ((Finset.univ : Finset E).inf' hEne edgeBound)
      else δ_base / ((r : ℝ) ^ 2 + 1)
    have hε_cap_pos : 0 < ε_cap := by
      dsimp only [ε_cap]; split_ifs with hEne
      · exact lt_min (div_pos hδ_base_pos (by positivity))
          ((Finset.lt_inf'_iff hEne).mpr fun e _ ↦ hedgeBound_pos e)
      · exact div_pos hδ_base_pos (by positivity)
    let ε : ℝ := ε_cap / 2
    have hε_pos : 0 < ε := half_pos hε_cap_pos
    have hε_lt_base : ε * (r : ℝ) ^ 2 < δ_base := by
      have hle : ε_cap ≤ δ_base / ((r : ℝ) ^ 2 + 1) := by
        dsimp only [ε_cap]; split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have h2 : ε < δ_base / ((r : ℝ) ^ 2 + 1) := by dsimp only [ε]; linarith
      have h3 := (lt_div_iff₀ (by positivity)).mp h2
      nlinarith
    have hε_edge : ∀ e : E, ε < edgeBound e := fun e ↦ by
      have hEne : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ _⟩
      have hle : ε_cap ≤ edgeBound e := by
        dsimp only [ε_cap]; split_ifs
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
      dsimp only [ε]; linarith
    let f_exp : Sum S (E × Fin (r - 1)) → (Fin n → ℕ) :=
      Sum.elim (fun (u : S) (j : Fin n) ↦ r * u.1 j)
        (fun (ep : E × Fin (r - 1)) (j : Fin n) ↦
          (r - (ep.2.1 + 1)) * (eS ep.1.1.1).1 j + (ep.2.1 + 1) * (eS ep.1.1.2).1 j)
    have hf_inj : Function.Injective f_exp :=
      supermult_fexp_inj hr S eS E (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1)
        a' v hstrict' v_e htie_e
    let S' : Finset (Fin n → ℕ) := Finset.univ.image f_exp
    have hS'_sub : S' ⊆ U (k * r) := fun γ hγ ↦ by
      obtain ⟨s | ep, _, rfl⟩ := Finset.mem_image.mp hγ
      · simpa [f_exp] using hU_comb k r hk hr s.1 (hS_sub s.2) s.1 (hS_sub s.2) 0 (Nat.zero_le r)
      · exact hU_comb k r hk hr _ (hS_sub (eS ep.1.1.1).2) _ (hS_sub (eS ep.1.1.2).2)
          (ep.2.1 + 1) (by have := ep.2.2; omega)
    have hS'_card : (r : ℝ) * ((S.card : ℝ) - c) ≤ (S'.card : ℝ) := by
      have hcard_eq : S'.card = S.card + E.card * (r - 1) := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
          Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [hcard_eq, hE_card]
      have hsc : (S.card : ℝ) ≤ (G.edgeFinset.card : ℝ) + (c : ℝ) := by exact_mod_cast hcard_graph
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
      push_cast; rw [hr1]
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) - 1 from sub_nonneg.mpr (Nat.one_le_cast.mpr hr),
        show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg _]
    let b_idx : Sum S (E × Fin (r - 1)) → ℝ := Sum.elim (fun s ↦ (r : ℝ) * a' s) fun (e, p_idx) ↦
      let p := p_idx.1 + 1
      ((r - p : ℕ) : ℝ) * a' (eS e.1.1) + (p : ℝ) * a' (eS e.1.2) -
        ε * ((p : ℝ) * ((r - p : ℕ) : ℝ))
    let t_ep : E → Fin (r - 1) → ℝ := fun e p_idx ↦
      ε * (2 * ((p_idx.1 + 1 : ℕ) : ℝ) - (r : ℝ)) / d_slope e
    let v_idx : Sum S (E × Fin (r - 1)) → Fin n → ℝ := Sum.elim v fun (e, p_idx) ↦
      (d_e e).x₀ + (t_e e + t_ep e p_idx) • (fun j ↦ ((d_e e).w j : ℝ))
    have hL_eval : ∀ (y : Sum S (E × Fin (r - 1))) (pt : Fin n → ℝ),
        b_idx y + ∑ j, ((f_exp y j : ℕ) : ℝ) * pt j = match y with
        | Sum.inl s => (r : ℝ) * L s pt
        | Sum.inr (e, p_idx) =>
          let p := p_idx.1 + 1
          ((r - p : ℕ) : ℝ) * L (eS e.1.1) pt + (p : ℝ) * L (eS e.1.2) pt -
            ε * ((p : ℝ) * ((r - p : ℕ) : ℝ)) := by
      rintro (s | ⟨e, p_idx⟩) pt
      · simp only [b_idx, f_exp, Sum.elim_inl, L]; push_cast
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring
      · simp only [b_idx, f_exp, Sum.elim_inr, L]
        push_cast [Nat.cast_sub (by omega : p_idx.1 + 1 ≤ r)]
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hv_idx_mem : ∀ y : Sum S (E × Fin (r - 1)), v_idx y ∈ V := by
      rintro (s | ⟨e, p_idx⟩)
      · exact hv s
      · rw [hV_eq]; refine Set.mem_iUnion.mpr ⟨l_e e, ?_⟩
        rw [(d_e e).hP_eq]; refine ⟨t_e e + t_ep e p_idx, hIoo_e e ?_, rfl⟩
        have hda := abs_pos.mpr (hd_slope_ne e); have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hlt_eta : ε * (r : ℝ) / |d_slope e| < η_e e :=
          (div_lt_iff₀ hda).mpr ((lt_div_iff₀ hrp).mp (lt_min_iff.mp (hε_edge e)).1)
        have hp_le : p_idx.1 + 1 ≤ r := by have := p_idx.2; omega
        have h2pr : |2 * ((p_idx.1 + 1 : ℕ) : ℝ) - (r : ℝ)| ≤ (r : ℝ) := abs_le.mpr ⟨
          by linarith [show (1 : ℝ) ≤ ((p_idx.1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos _],
          by linarith [show ((p_idx.1 + 1 : ℕ) : ℝ) ≤ r by exact_mod_cast hp_le]⟩
        have htep_lt : |t_ep e p_idx| < η_e e := by
          dsimp only [t_ep]; rw [abs_div, abs_mul, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (by gcongr) hlt_eta
        exact ⟨by linarith [(abs_lt.mp htep_lt).1], by linarith [(abs_lt.mp htep_lt).2]⟩
    have hstrict_idx : ∀ y₀ y : Sum S (E × Fin (r - 1)), y ≠ y₀ →
        b_idx y₀ + ∑ j, ((f_exp y₀ j : ℕ) : ℝ) * v_idx y₀ j <
          b_idx y + ∑ j, ((f_exp y j : ℕ) : ℝ) * v_idx y₀ j := fun y₀ y hne ↦ by
      rw [hL_eval y₀, hL_eval y]
      rcases y₀ with s₀ | ⟨e₀, p₀⟩
      · have hmin_base : ∀ u : S, u ≠ s₀ → L s₀ (v s₀) + δ_base ≤ L u (v s₀) := fun u hu ↦ by
          have hmem : (s₀, u) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩
          dsimp only [δ_base]; split_ifs with h
          · linarith [Finset.inf'_le (f := fun p : S × S ↦ L p.2 (v p.1) - L p.1 (v p.1)) hmem]
          · exact False.elim (h ⟨(s₀, u), hmem⟩)
        rcases y with u | ep
        · exact mul_lt_mul_of_pos_left (hstrict' s₀ u (fun h ↦ hne (congrArg Sum.inl h)))
            (Nat.cast_pos.mpr hr)
        · exact supermult_base_strict_lt hr (fun u ↦ L u (v s₀)) s₀ (eS ep.1.1.1) (eS ep.1.1.2)
            (eS.injective.ne (Finset.mem_filter.mp ep.1.2).2.1.ne) δ_base ε hmin_base
            hδ_base_pos hε_pos hε_lt_base (Nat.succ_pos _) (by have := ep.2.2; omega)
      · have hp₀_le : p₀.1 + 1 ≤ r := by have := p₀.2; omega
        have hL_along : ∀ u : S, L u (v_idx (Sum.inr (e₀, p₀))) =
            L u (v_e e₀) + ((∑ j, (u.1 j : ℤ) * (d_e e₀).w j : ℤ) : ℝ) * t_ep e₀ p₀ := fun u ↦ by
          dsimp only [L, v_idx, v_e, Sum.elim_inr]; rw [dot_add_smul_int, dot_add_smul_int]; ring
        have hdiff_L : L (eS e₀.1.1) (v_idx (Sum.inr (e₀, p₀))) -
            L (eS e₀.1.2) (v_idx (Sum.inr (e₀, p₀))) =
            ε * (2 * ((p₀.1 + 1 : ℕ) : ℝ) - (r : ℝ)) := by
          rw [hL_along, hL_along, (by exact (htie_e e₀).1 : L (eS e₀.1.1) (v_e e₀) = _)]
          have : ((∑ j, ((eS e₀.1.1).1 j : ℤ) * (d_e e₀).w j : ℤ) : ℝ) * t_ep e₀ p₀ -
              ((∑ j, ((eS e₀.1.2).1 j : ℤ) * (d_e e₀).w j : ℤ) : ℝ) * t_ep e₀ p₀ =
              d_slope e₀ * t_ep e₀ p₀ := by dsimp only [d_slope]; ring
          linarith [mul_div_cancel₀ (ε * (2 * ((p₀.1 + 1 : ℕ) : ℝ) - (r : ℝ))) (hd_slope_ne e₀)]
        have hstep : ∀ u : S, |L u (v_idx (Sum.inr (e₀, p₀))) - L u (v_e e₀)| ≤
            M_of e₀ * |t_ep e₀ p₀| := fun u ↦ by
          rw [hL_along, add_sub_cancel_left, abs_mul]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun s : S ↦ |((∑ j, (s.1 j : ℤ) * (d_e e₀).w j : ℤ) : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)) (abs_nonneg _)
        have htep_le : |t_ep e₀ p₀| ≤ ε * (r : ℝ) / |d_slope e₀| := by
          have h2pr : |2 * ((p₀.1 + 1 : ℕ) : ℝ) - (r : ℝ)| ≤ (r : ℝ) := abs_le.mpr ⟨
            by linarith [show (1 : ℝ) ≤ ((p₀.1 + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos _],
            by linarith [show ((p₀.1 + 1 : ℕ) : ℝ) ≤ r by exact_mod_cast hp₀_le]⟩
          dsimp only [t_ep]; rw [abs_div, abs_mul, abs_of_pos hε_pos]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2pr hε_pos.le) (abs_nonneg _)
        have hbound : 2 * (r : ℝ) * (M_of e₀ * |t_ep e₀ p₀|) + ε * (r : ℝ) ^ 2 < δ_of e₀ := by
          have hda := abs_pos.mpr (hd_slope_ne e₀)
          have hden : 0 < 2 * (r : ℝ) ^ 2 * M_of e₀ + (r : ℝ) ^ 2 * |d_slope e₀| + 1 := by
            positivity
          have hmul : ε * (2 * (r : ℝ) ^ 2 * M_of e₀ + (r : ℝ) ^ 2 * |d_slope e₀| + 1) <
              δ_of e₀ * |d_slope e₀| := (lt_div_iff₀ hden).mp (lt_min_iff.mp (hε_edge e₀)).2
          have h1 : 2 * (r : ℝ) * (M_of e₀ * |t_ep e₀ p₀|) ≤
              2 * (r : ℝ) * (M_of e₀ * (ε * (r : ℝ) / |d_slope e₀|)) := by gcongr
          have h2 : (2 * (r : ℝ) * (M_of e₀ * (ε * (r : ℝ) / |d_slope e₀|)) + ε * (r : ℝ) ^ 2) *
              |d_slope e₀| = ε * (2 * (r : ℝ) ^ 2 * M_of e₀ + (r : ℝ) ^ 2 * |d_slope e₀|) := by
            field_simp
          exact lt_of_mul_lt_mul_right (by
            have := mul_le_mul_of_nonneg_right (add_le_add_right h1 (ε * (r : ℝ) ^ 2)) hda.le
            linarith) hda.le
        have hother : ∀ u : S, u ≠ eS e₀.1.1 → u ≠ eS e₀.1.2 →
            L (eS e₀.1.1) (v_e e₀) + δ_of e₀ ≤ L u (v_e e₀) := fun u h1 h2 ↦ by
          have hmem : u ∈ rem_of e₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          dsimp only [δ_of]; split_ifs with h
          · linarith [Finset.inf'_le (f := fun s ↦ L s (v_e e₀) - L (eS e₀.1.1) (v_e e₀)) hmem]
          · exact False.elim (h ⟨u, hmem⟩)
        have hmain := supermult_edge_strict_lt hr (eS e₀.1.1) (eS e₀.1.2)
          (fun u ↦ L u (v_idx (Sum.inr (e₀, p₀)))) (fun u ↦ L u (v_e e₀))
          (L (eS e₀.1.1) (v_e e₀)) (δ_of e₀) (M_of e₀ * |t_ep e₀ p₀|) ε
          (Nat.succ_pos _) (by have := p₀.2; omega) hdiff_L hstep rfl (htie_e e₀).1.symm
          hother (hδ_of_pos e₀) hε_pos hbound
        rcases y with u | ⟨e, p_idx⟩
        · exact hmain.1 u
        · refine hmain.2 (eS e.1.1) (eS e.1.2)
            (eS.injective.ne (Finset.mem_filter.mp e.2).2.1.ne)
            (Nat.succ_pos _) (by have := p_idx.2; omega) ?_
          by_cases he : e = e₀
          · subst he; exact Or.inr ⟨rfl, rfl, fun h ↦ hne (congrArg (fun q ↦ Sum.inr (e, q))
              (Fin.ext (Nat.succ.inj h)))⟩
          · refine Or.inl fun hset ↦ ?_
            have hlt1 := (Finset.mem_filter.mp e.2).2.1
            have hlt2 := (Finset.mem_filter.mp e₀.2).2.1
            have hm1 : eS e.1.1 ∈ ({eS e₀.1.1, eS e₀.1.2} : Set S) := hset ▸ by simp
            have hm2 : eS e.1.2 ∈ ({eS e₀.1.1, eS e₀.1.2} : Set S) := hset ▸ by simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
            rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
            · have := eS.injective (h11.trans h21.symm); omega
            · exact he (Subtype.ext (Prod.ext (eS.injective h11) (eS.injective h22)))
            · have := eS.injective h12; have := eS.injective h21; omega
            · have := eS.injective (h12.trans h22.symm); omega
    refine ⟨S', hS'_sub, ?_, hS'_card⟩
    change TropIndependentOn V (fun s : S' ↦ tropMonomial s.1)
    have hmem_ex : ∀ s : S', ∃ y : Sum S (E × Fin (r - 1)), f_exp y = s.1 := fun s ↦
      let ⟨y, _, hy⟩ := Finset.mem_image.mp s.2; ⟨y, hy⟩
    let inv : S' → Sum S (E × Fin (r - 1)) := fun s ↦ Classical.choose (hmem_ex s)
    have hinv : ∀ s : S', f_exp (inv s) = s.1 := fun s ↦ Classical.choose_spec (hmem_ex s)
    refine ⟨fun s ↦ b_idx (inv s), fun s ↦ v_idx (inv s), fun s ↦ hv_idx_mem (inv s),
      fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun s₀ s hne ↦ ?_⟩
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe]
    rw [← hinv s₀, ← hinv s]
    exact hstrict_idx (inv s₀) (inv s) fun h ↦ hne (Subtype.ext (by rw [← hinv s, ← hinv s₀, h]))

private lemma exists_tendsto_of_supermult_family {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1)
    (U : ℕ → Finset (Fin n → ℕ)) (h : ℕ → ℕ)
    (h_mono : ∀ i j, 1 ≤ i → i ≤ j → h i ≤ h j)
    (h_ex : ∀ k, ∃ S ⊆ U k, TropMonomialsIndepOn V S ∧ S.card = h k)
    (h_le : ∀ {k S}, S ⊆ U k → TropMonomialsIndepOn V S → S.card ≤ h k)
    (h_bdd : ∃ C : ℝ, ∀ k ≥ 1, (h k : ℝ) ≤ C * k)
    (hU_comb : ∀ k r, 1 ≤ k → 1 ≤ r → ∀ α ∈ U k, ∀ β ∈ U k, ∀ p ≤ r,
      (fun j ↦ (r - p) * α j + p * β j) ∈ U (k * r)) :
    ∃ d : ℝ, Filter.Tendsto (fun k : ℕ ↦ (h k : ℝ) / k) Filter.atTop (𝓝 d) := by
  obtain ⟨c, hc⟩ := exists_supermult_indep_of_dim_one hV hdim U hU_comb
  refine exists_tendsto_div_of_supermult_nat h h_mono c (fun k r hk hr ↦ ?_) h_bdd
  obtain ⟨S, hS_sub, hind, hcard⟩ := h_ex k
  obtain ⟨S', hS'_sub, hS'_ind, hS'_card⟩ := hc k r hk hr S hS_sub hind
  rw [← hcard]; exact hS'_card.trans (Nat.cast_le.mpr (h_le hS'_sub hS'_ind))

/-- **Existence of tropical degree.** For every 1-dimensional min-plus prevariety `V ⊆ ℝ^n`, the
limit `lim_{k → ∞} tropHilbert V k / k` exists. -/
theorem exists_tendsto_tropHilbert_div {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    ∃ d : ℝ, Filter.Tendsto (fun k : ℕ ↦ (tropHilbert V k : ℝ) / k) Filter.atTop (𝓝 d) :=
  exists_tendsto_of_supermult_family hV hdim (monomialDeclsLe n) (tropHilbert V)
    (fun _ _ _ hij ↦ tropHilbert_mono_right V hij) (exists_finset_indep_card_eq_tropHilbert V)
    (fun hsub hind ↦ card_le_tropHilbert hsub hind) (exists_linear_upper_bound_tropHilbert hV hdim)
    fun k r _ _ α hα β hβ p hp ↦ by
      rw [mem_monomialDeclsLe] at hα hβ ⊢
      calc ∑ j : Fin n, ((r - p) * α j + p * β j)
          = (r - p) * ∑ j, α j + p * ∑ j, β j := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (r - p) * k + p * k := by gcongr
        _ = k * r := by rw [← Nat.add_mul, Nat.sub_add_cancel hp, mul_comm]

/-- **Existence of box tropical degree.** For every 1-dimensional min-plus prevariety `V ⊆ ℝ^n`,
the limit `lim_{k → ∞} tropHilbertBox V k / k` exists. -/
theorem exists_tendsto_tropHilbertBox_div {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    ∃ d : ℝ, Filter.Tendsto (fun k : ℕ ↦ (tropHilbertBox V k : ℝ) / k) Filter.atTop (𝓝 d) :=
  exists_tendsto_of_supermult_family hV hdim (monomialBoxDecls n) (tropHilbertBox V)
    (fun _ _ _ hij ↦ tropHilbertBox_mono_right V hij)
    (exists_finset_indep_card_eq_tropHilbertBox V)
    (fun hsub hind ↦ card_le_tropHilbertBox hsub hind)
    (exists_linear_upper_bound_tropHilbertBox hV hdim)
    fun k r _ _ α hα β hβ p hp ↦ by
      rw [mem_monomialBoxDecls] at hα hβ ⊢; intro j
      calc (r - p) * α j + p * β j ≤ (r - p) * k + p * k := by gcongr; exacts [hα j, hβ j]
        _ = k * r := by rw [← Nat.add_mul, Nat.sub_add_cancel hp, mul_comm]

/-- Every 1-dimensional min-plus prevariety satisfies `HasTropDegree V (tropDegreeReal V)`. -/
theorem hasTropDegree_tropDegreeReal_of_dim_one {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    HasTropDegree V (tropDegreeReal V) :=
  hasTropDegree_tropDegreeReal (exists_tendsto_tropHilbert_div V hV hdim)

/-- Every 1-dimensional min-plus prevariety satisfies
`HasTropDegreeBox V (tropDegreeBoxReal V)`. -/
theorem hasTropDegreeBox_tropDegreeBoxReal_of_dim_one {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    HasTropDegreeBox V (tropDegreeBoxReal V) :=
  hasTropDegreeBox_tropDegreeBoxReal (exists_tendsto_tropHilbertBox_div V hV hdim)

/-- For every 1-dimensional min-plus prevariety, `tropDegreeReal V ≤ tropDegreeBoxReal V`. -/
theorem tropDegreeReal_le_tropDegreeBoxReal_of_dim_one {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : IsMinPlusPrevariety V) (hdim : tropPrevarietyDim V = 1) :
    tropDegreeReal V ≤ tropDegreeBoxReal V :=
  le_of_tendsto_of_tendsto (hasTropDegree_tropDegreeReal_of_dim_one V hV hdim)
    (hasTropDegreeBox_tropDegreeBoxReal_of_dim_one V hV hdim)
    (Filter.Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (tropHilbert_le_tropHilbertBox V k)) (Nat.cast_nonneg k))

/-- If `tropHilbert V k` eventually coincides with a polynomial `P : Polynomial ℝ` of degree at
most `1`, then `V` has tropical degree `P.coeff 1` and `tropDegreeReal V = P.coeff 1`. -/
theorem tropDegreeReal_eq_leadingCoeff_of_eventually_linear {n : ℕ} {V : Set (Fin n → ℝ)}
    {P : Polynomial ℝ} (hP_deg : P.natDegree ≤ 1)
    (hP_ev : ∀ᶠ k : ℕ in Filter.atTop, (tropHilbert V k : ℝ) = P.eval (k : ℝ)) :
    HasTropDegree V (P.coeff 1) ∧ tropDegreeReal V = P.coeff 1 := by
  have hP_eval : ∀ x : ℝ, P.eval x = P.coeff 1 * x + P.coeff 0 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg),
      Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hdiv0 : Filter.Tendsto (fun k : ℕ ↦ P.coeff 0 / (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun k : ℕ ↦ P.coeff 1 + P.coeff 0 / (k : ℝ))
      Filter.atTop (𝓝 (P.coeff 1)) := by
    simpa using tendsto_const_nhds.add hdiv0
  have hdeg : HasTropDegree V (P.coeff 1) := by
    refine hlim.congr' ?_
    filter_upwards [hP_ev, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hk, hP_eval (k : ℝ)]
    field_simp [hk_ne]
  exact ⟨hdeg, tropDegreeReal_eq_of_tendsto hdeg⟩

/-- If `tropHilbert V k` eventually equals a rational polynomial `P` of degree `1`, then
`HasTropDegree V (P.leadingCoeff : ℝ)` and `tropDegreeReal V = (P.leadingCoeff : ℝ)`. -/
theorem tropDegreeReal_eq_leadingCoeff_of_eventually_linear_rat {n : ℕ} {V : Set (Fin n → ℝ)}
    {P : Polynomial ℚ} (hP_deg : P.natDegree = 1)
    (hP_ev : ∀ᶠ k : ℕ in Filter.atTop, (tropHilbert V k : ℚ) = P.eval (k : ℚ)) :
    HasTropDegree V (P.leadingCoeff : ℝ) ∧ tropDegreeReal V = (P.leadingCoeff : ℝ) := by
  let Pℝ : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hdeg_le : Pℝ.natDegree ≤ 1 := (Polynomial.natDegree_map_le).trans hP_deg.le
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (tropHilbert V k : ℝ) = Pℝ.eval (k : ℝ) := by
    filter_upwards [hP_ev] with k hk
    have h1 := congrArg (Rat.cast (K := ℝ)) hk
    simpa [Pℝ, Polynomial.eval_map, Polynomial.eval₂_at_apply] using h1
  have hc : Pℝ.coeff 1 = (P.leadingCoeff : ℝ) := by
    simp [Pℝ, Polynomial.coeff_map, ← hP_deg, Polynomial.coeff_natDegree]
  simpa [hc] using tropDegreeReal_eq_leadingCoeff_of_eventually_linear hdeg_le hev

end Papers.arxiv_2404_06440
