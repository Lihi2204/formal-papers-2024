module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2403_17028.GroupoidEquiv

import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Line Intersection and Finite Generation of Dyadic Polytopes

This file proves Lemma 3.3 (`L:lines`) and the first main theorem of the paper, Theorem 3.4
(`P:fingen`, Section 3): every dyadic polytope $P \subseteq \mathbb{D}^p$ is finitely generated as
a `DyadicGroupoid`.

## Main declarations

- `mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top`
- `dyadicClosure_collinear_mem_of_unit_step`: 3-generator collinear generation step into an
  $n$-dimensional geometric polytope interior.
- `exists_mem_facet_and_interior_between` (`L:lines`): for an $n$-dimensional dyadic polytope
  $P$, an $n$-dimensional dyadic polytope $K \subseteq P$, and $A \in \mathrm{int}(P)$, there
  exist a facet $F$ of $\mathrm{conv}_{\mathbb{R}}(P)$, $B \in (\text{dyadicToRealVec } n)^{-1}(F)$,
  and $C \in \mathrm{int}(K)$ with $A$ strictly between $B$ and $C$.
- `isDyadicPolytope_pullback_affine`: pullback of any dyadic polytope to full dimension.
- `IsDyadicPolytope.finite_generating` (`P:fingen`): every dyadic polytope is finitely generated.

## Source correspondence

Formalizes Section 3 (`L:lines`, `P:fingen`) of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-- In `Fin n → ℝ`, if `affineSpan ℝ s = ⊤`, then `intrinsicInterior ℝ s` coincides with
`interior s`. -/
theorem mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : affineSpan ℝ s = ⊤) {x : Fin n → ℝ} :
    x ∈ intrinsicInterior ℝ s ↔ x ∈ interior s := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, hs, mem_interior_iff_mem_nhds]
  simp

/-! ### Collinear three-generator step and Lemma `L:lines` -/

/-- If `A, B, C ∈ Fin n → DyadicRat` are collinear in `ℝ^n` with `A` strictly between `B` and `C`,
and `C ∈ dyadicInterior K` for a geometric dyadic convex set `K` of full dimension, then there
exists `D ∈ K` such that `A ∈ dyadicClosure {B, D, C}`. -/
theorem dyadicClosure_collinear_mem_of_unit_step {n : ℕ}
    {K : Set (Fin n → DyadicRat)} (hKgeom : IsGeometricDyadic K)
    {A B C : Fin n → DyadicRat}
    (hseg : dyadicToRealVec n A ∈ openSegment ℝ (dyadicToRealVec n B) (dyadicToRealVec n C))
    (hCint : C ∈ dyadicInterior K)
    (hKspan : affineSpan ℝ (realConvHull K) = ⊤) :
    ∃ D ∈ K, A ∈ dyadicClosure ({B, D, C} : Set (Fin n → DyadicRat)) := by
  classical
  by_cases hBC : B = C
  · subst hBC
    have hAeq : A = B := by
      obtain ⟨a, b, _, _, hab, hcomb⟩ := hseg
      apply dyadicToRealVec_injective n
      rw [← hcomb, ← add_smul, hab, one_smul]
    subst hAeq
    exact ⟨A, dyadicInterior_subset_of_isGeometric hKgeom hCint,
      subset_dyadicClosure _ (Or.inl rfl)⟩
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hne_i : ∃ i₀ : Fin n, B i₀ ≠ C i₀ := by
      by_contra hall
      push Not at hall
      exact hBC (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne_i
    have hdiff_ne : (C i₀ : ℚ) - (B i₀ : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hi₀ (Subtype.ext h.symm))
    let lam : ℚ := ((A i₀ : ℚ) - (B i₀ : ℚ)) / ((C i₀ : ℚ) - (B i₀ : ℚ))
    have hlam_eq : (lam : ℝ) = b := by
      have hci := congrFun hcomb i₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply] at hci
      have ha1 : a = 1 - b := by linarith
      rw [ha1] at hci
      have hdiffr : dyadicToReal (C i₀) - dyadicToReal (B i₀) ≠ 0 := by
        intro h0
        apply hdiff_ne
        have hq : dyadicToReal (C i₀) = dyadicToReal (B i₀) := sub_eq_zero.mp h0
        have hcb : C i₀ = B i₀ := dyadicToReal_injective hq
        exact sub_eq_zero.mpr (congrArg (fun d : DyadicRat ↦ (d : ℚ)) hcb)
      have hlamr : (lam : ℝ) =
          (dyadicToReal (A i₀) - dyadicToReal (B i₀)) /
            (dyadicToReal (C i₀) - dyadicToReal (B i₀)) := by
        simp [lam, dyadicToReal_apply]
      rw [hlamr, ← hci]
      field_simp
      ring
    have hlam0 : 0 < lam := by exact_mod_cast hlam_eq.symm ▸ hb
    let p : ℕ := lam.num.natAbs
    let q : ℕ := lam.den
    have hq_pos : 0 < q := lam.pos
    have hp_eq : (p : ℤ) = lam.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hlam0.le)
    have hlam_pq : (lam : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [← Rat.num_div_den lam]
      push_cast
      rw [← hp_eq]
      rfl
    have hpb_eq : b = (p : ℝ) / (q : ℝ) := hlam_eq.symm.trans hlam_pq
    have hp_pos : 0 < p := by
      have : (0 : ℝ) < (p : ℝ) / (q : ℝ) := hpb_eq ▸ hb
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      exact_mod_cast (div_pos_iff_of_pos_right hqR).mp this
    have hp_lt_q : p < q := by
      have : (p : ℝ) / (q : ℝ) < 1 := hpb_eq ▸ (by linarith : b < 1)
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      exact_mod_cast (div_lt_one hqR).mp this
    have hcop : Nat.gcd p q = 1 := lam.reduced
    let r : ℤ := Nat.gcdA p q
    let s : ℤ := Nat.gcdB p q
    have hbez : (p : ℤ) * r + (q : ℤ) * s = 1 := by
      have h := Nat.gcd_eq_gcd_ab p q
      rw [hcop, Nat.cast_one] at h
      exact h.symm
    let u₀ : Fin n → DyadicRat := r • (A - B) + s • (C - B)
    have hu₀_real : dyadicToRealVec n u₀ = ((1 : ℝ) / (q : ℝ)) •
        (dyadicToRealVec n C - dyadicToRealVec n B) := by
      have hAB : dyadicToRealVec n A - dyadicToRealVec n B =
          ((p : ℝ) / (q : ℝ)) • (dyadicToRealVec n C - dyadicToRealVec n B) := by
        rw [← hpb_eq, ← hcomb]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show a = 1 - b by linarith]
        ring
      ext i
      have hABi : dyadicToReal (A i) - dyadicToReal (B i) =
          (p : ℝ) / (q : ℝ) * (dyadicToReal (C i) - dyadicToReal (B i)) := by
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply] using congrFun hAB i
      have hu0i : dyadicToReal (u₀ i) =
          (r : ℝ) * (dyadicToReal (A i) - dyadicToReal (B i)) +
            (s : ℝ) * (dyadicToReal (C i) - dyadicToReal (B i)) := by
        simp only [u₀, Pi.add_apply, zsmul_eq_mul]
        change dyadicToReal ((r : DyadicRat) * (A i - B i) + (s : DyadicRat) * (C i - B i)) = _
        rw [map_add, map_mul, map_mul, map_intCast, map_intCast, map_sub, map_sub]
      change dyadicToReal (u₀ i) = 1 / (q : ℝ) * (dyadicToReal (C i) - dyadicToReal (B i))
      rw [hu0i, hABi]
      have hbezR : (p : ℝ) * (r : ℝ) + (q : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hbez
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp
      rw [show (r : ℝ) * (p : ℝ) + (q : ℝ) * (s : ℝ) = (p : ℝ) * (r : ℝ) + (q : ℝ) * (s : ℝ) by
        ring, hbezR, mul_one]
    let ψ : DyadicRat →ᵃ[DyadicRat] (Fin n → DyadicRat) :=
      { toFun := fun t ↦ B + t • u₀
        linear :=
          { toFun := fun t ↦ t • u₀
            map_add' := fun t₁ t₂ ↦ add_smul t₁ t₂ u₀
            map_smul' := fun c t ↦ by simp [smul_smul] }
        map_vadd' := fun c t ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, add_smul]
          abel }
    have hψ0 : ψ 0 = B := by simp [ψ]
    have hψp : ψ (p : DyadicRat) = A := by
      apply dyadicToRealVec_injective n
      ext i
      simp only [ψ, AffineMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_mul, map_natCast]
      have hu₀i := congrFun hu₀_real i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dyadicToRealVec_apply] at hu₀i
      rw [hu₀i]
      have hci := congrFun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply] at hci
      rw [← hci]
      have ha1 : a = 1 - b := by linarith
      rw [ha1, hpb_eq]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp
      ring
    have hψq : ψ (q : DyadicRat) = C := by
      apply dyadicToRealVec_injective n
      ext i
      simp only [ψ, AffineMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_mul, map_natCast]
      have hu₀i := congrFun hu₀_real i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dyadicToRealVec_apply] at hu₀i
      rw [hu₀i]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      field_simp
      ring
    rw [mem_dyadicInterior_iff, TauCeti.mem_intrinsicInterior_iff_eventually] at hCint
    have hnhds : ∀ᶠ y : Fin n → ℝ in nhds (dyadicToRealVec n C), y ∈ realConvHull K := by
      filter_upwards [hCint.2.2] with y hy
      exact hy (hKspan ▸ trivial)
    obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hnhds
    let M : ℝ := 1 + ‖dyadicToRealVec n u₀‖
    have hMpos : 0 < M := by positivity
    let δ : ℝ := min ((q : ℝ) - (p : ℝ)) (ε / M)
    have hδpos : 0 < δ := by
      refine lt_min ?_ (by positivity)
      have hsub : (0 : ℝ) < ((q - p : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp_lt_q
      have hcast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := by
        rw [Nat.cast_sub hp_lt_q.le]
      linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
    have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (m + 1) < δ := by
      have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
      have h2 : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      exact lt_of_le_of_lt h2 hm
    let tD : DyadicRat := (q : DyadicRat) - dyadicHalf ^ (m + 1)
    let D : Fin n → DyadicRat := ψ tD
    have hD_in : D ∈ K := by
      rw [hKgeom, mem_dyadicConvHull_iff]
      refine hεball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : dyadicToRealVec n D - dyadicToRealVec n C =
          (-(1 / (2 : ℝ) ^ (m + 1))) • dyadicToRealVec n u₀ := by
        have hDq : D = C - dyadicHalf ^ (m + 1) • u₀ := by
          rw [← hψq]
          refine funext fun i ↦ Subtype.ext ?_
          change ((B i + ((q : DyadicRat) - dyadicHalf ^ (m + 1)) * u₀ i : DyadicRat) : ℚ) =
            (((B i + (q : DyadicRat) * u₀ i) - dyadicHalf ^ (m + 1) * u₀ i : DyadicRat) : ℚ)
          push_cast
          ring
        rw [hDq]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply, map_sub,
          map_mul, map_pow, dyadicToReal_dyadicHalf]
        rw [div_pow, one_pow]
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ (m + 1) < ε / M := hpow_lt.trans_le (min_le_right _ _)
      calc (1 / (2 : ℝ) ^ (m + 1)) * ‖dyadicToRealVec n u₀‖
          ≤ (1 / (2 : ℝ) ^ (m + 1)) * M := by gcongr; simp [M]
        _ < (ε / M) * M := mul_lt_mul_of_pos_right h1 hMpos
        _ = ε := by field_simp
    have hlt_ptD : (p : DyadicRat) < tD := by
      rw [← dyadicToReal_lt_iff]
      simp only [tD, map_sub, map_natCast, map_pow, dyadicToReal_dyadicHalf]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ (m + 1) < (q : ℝ) - (p : ℝ) :=
        hpow_lt.trans_le (min_le_left _ _)
      rw [div_pow, one_pow]
      linarith
    have hlt_tDq : tD < (q : DyadicRat) := by
      rw [← dyadicToReal_lt_iff]
      simp only [tD, map_sub, map_natCast, map_pow, dyadicToReal_dyadicHalf]
      have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
      rw [div_pow, one_pow]
      linarith
    have hlt_0p : (0 : DyadicRat) < (p : DyadicRat) := by
      rw [← dyadicToReal_lt_iff]; simp only [map_zero, map_natCast]; exact_mod_cast hp_pos
    have h0_lt_tD : (0 : DyadicRat) < tD := hlt_0p.trans hlt_ptD
    have hunit : IsUnit ((q : DyadicRat) - tD) := by
      have heq : (q : DyadicRat) - tD = dyadicHalf ^ (m + 1) := by simp [tD]
      rw [heq]
      have hhalfu : IsUnit dyadicHalf :=
        ⟨⟨dyadicHalf, 2, dyadicHalf_mul_two, two_mul_dyadicHalf⟩, rfl⟩
      exact hhalfu.pow (m + 1)
    have hcl_tDq := (dyadicClosure_pair_eq_interval_iff hlt_tDq).mpr hunit
    have h3gen := dyadicInterval_three_gen h0_lt_tD hlt_tDq (Or.inr hcl_tDq)
    have hp_in_int : (p : DyadicRat) ∈ (dyadicClosedInterval 0 (q : DyadicRat) : Set DyadicRat) :=
      ⟨hlt_0p.le, (hlt_ptD.trans hlt_tDq).le⟩
    have hp_cl : (p : DyadicRat) ∈ dyadicClosure ({0, tD, (q : DyadicRat)} : Set DyadicRat) := by
      change (p : DyadicRat) ∈ (dyadicClosure ({0, tD, (q : DyadicRat)} : Set DyadicRat) :
        Set DyadicRat)
      rw [h3gen]
      exact hp_in_int
    refine ⟨D, hD_in, ?_⟩
    rw [← hψp]
    refine dyadicClosure_induction (S := ({0, tD, (q : DyadicRat)} : Set DyadicRat))
      (p := fun t ↦ ψ t ∈ dyadicClosure ({B, D, C} : Set (Fin n → DyadicRat)))
      (fun t ht ↦ ?_)
      (fun u v hu hv ↦ by
        rw [affineMap_dyadicMid ψ]
        exact (dyadicClosure _).mid_mem hu hv) hp_cl
    rcases ht with rfl | rfl | rfl
    · rw [hψ0]; exact subset_dyadicClosure _ (Or.inl rfl)
    · exact subset_dyadicClosure _ (Or.inr (Or.inl rfl))
    · rw [hψq]; exact subset_dyadicClosure _ (Or.inr (Or.inr rfl))

/-- **Lemma 3.3 (`L:lines`)**: Let $P \subseteq \mathbb{D}^n$ be a full-dimensional dyadic
polytope ($n > 0$), let $K \subseteq P$ be an $n$-dimensional dyadic polytope (for instance a
geometric $n$-dimensional simplex $\mathbf{S}$), and let $A \in \mathrm{int}(P)$. Then there
exist a facet $F$ of $\mathrm{conv}_{\mathbb{R}}(P)$ (whose preimage $W$ is a maximal proper wall
of $P$), a point $B \in W$, and a point $C \in \mathrm{int}(K)$ such that $A$ lies strictly
between $B$ and $C$ (and in particular $A \in l(B, C) \cap P$). -/
theorem exists_mem_facet_and_interior_between {n : ℕ} (hn : 0 < n)
    {P K : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) (hPdim : dyadicDim P = n)
    (hK : IsDyadicPolytope K) (hKdim : dyadicDim K = n) (hKP : K ⊆ P)
    {A : Fin n → DyadicRat} (hA : A ∈ dyadicInterior P) :
    ∃ (F : Set (Fin n → ℝ)), Convex.IsFacet (realConvHull P) F ∧
      ∃ B ∈ (dyadicToRealVec n) ⁻¹' F, ∃ C ∈ dyadicInterior K,
        dyadicToRealVec n A ∈ openSegment ℝ (dyadicToRealVec n B) (dyadicToRealVec n C) := by
  classical
  let Q : Set (Fin n → ℝ) := realConvHull P
  have hQpoly : Convex.IsPolytope Q := hP.isPolytope_realConvHull
  have hQcp : Convex.IsCompactPolyhedron Q := hP.isCompactPolyhedron_realConvHull
  have hQconv : Convex ℝ Q := hQpoly.convex
  obtain ⟨p₀, hp₀⟩ := hP.1
  have hrcP_ne : Q.Nonempty := ⟨dyadicToRealVec n p₀, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩⟩
  have hQspan : affineSpan ℝ Q = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) hrcP_ne, ← direction_affineSpan, show Q = realConvHull P from rfl,
      realConvHull_def, affineSpan_convexHull, direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    rw [← dyadicDim_def, hPdim, Module.finrank_fin_fun]
  have hQdim : Convex.affineDim Q = n := by
    rw [Convex.affineDim_def, show vectorSpan ℝ Q = ⊤ from by
      rw [← direction_affineSpan, hQspan]; simp, finrank_top, Module.finrank_fin_fun]
  obtain ⟨k₀, hk₀⟩ := hK.1
  have hrcK_ne : (realConvHull K).Nonempty :=
    ⟨dyadicToRealVec n k₀, subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩⟩
  have hKspan : affineSpan ℝ (realConvHull K) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) hrcK_ne, ← direction_affineSpan, realConvHull_def, affineSpan_convexHull,
      direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    rw [← dyadicDim_def, hKdim, Module.finrank_fin_fun]
  obtain ⟨pK, hpKint⟩ := hrcK_ne.intrinsicInterior (convex_convexHull ℝ _)
  have hpK_open : IsOpen (interior (realConvHull K)) := isOpen_interior
  have hpK_in_int : pK ∈ interior (realConvHull K) :=
    (mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hKspan).mp hpKint
  have hopen_diff : (interior (realConvHull K) \ {dyadicToRealVec n A}).Nonempty := by
    by_cases hne : pK = dyadicToRealVec n A
    · obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hpK_open pK hpK_in_int
      let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
      let y : Fin n → ℝ := pK + (ε / 2) • e0
      have hnorm_e0 : ‖e0‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by
        by_cases hi : i = ⟨0, hn⟩ <;> simp [e0, hi]
      have hy_dist : dist y pK < ε := by
        rw [dist_eq_norm, show y - pK = (ε / 2) • e0 by simp [y], norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        calc (ε / 2) * ‖e0‖ ≤ (ε / 2) * 1 := by gcongr
          _ < ε := by linarith
      have hy_ne : y ≠ dyadicToRealVec n A := by
        intro heq
        rw [← hne] at heq
        have h0 := congrFun (sub_eq_zero.mpr heq) ⟨0, hn⟩
        simp [y, e0] at h0
        linarith
      exact ⟨y, hεball hy_dist, hy_ne⟩
    · exact ⟨pK, hpK_in_int, hne⟩
  obtain ⟨pK', hpK'_int, hpK'_ne⟩ := hopen_diff
  have hpK'_diff_open : IsOpen (interior (realConvHull K) \ {dyadicToRealVec n A}) :=
    hpK_open.sdiff isClosed_singleton
  obtain ⟨δK, hδKpos, hδKball⟩ := Metric.isOpen_iff.mp hpK'_diff_open pK' ⟨hpK'_int, hpK'_ne⟩
  let K_grp : DyadicGroupoid (Fin n → DyadicRat) := hK.toDyadicGroupoid
  have hpK'_in_K : pK' ∈ realConvHull K := interior_subset hpK'_int
  obtain ⟨C₁, hC₁K, hC₁dist⟩ := exists_mem_dyadicGroupoid_near_convexHull (W := K_grp)
    hpK'_in_K hδKpos
  have hC₁_mem : dyadicToRealVec n C₁ ∈ interior (realConvHull K) \ {dyadicToRealVec n A} :=
    hδKball hC₁dist
  have hC₁_intK : C₁ ∈ dyadicInterior K := by
    rw [mem_dyadicInterior_iff, mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hKspan]
    exact ⟨subset_affineSpan DyadicRat K hC₁K, hC₁_mem.1⟩
  have hC₁_ne_A : C₁ ≠ A := fun heq ↦ hC₁_mem.2 (congrArg (dyadicToRealVec n) heq)
  have hC₁_intQ : dyadicToRealVec n C₁ ∈ interior Q := by
    have hKsubQ : realConvHull K ⊆ Q := by
      rw [realConvHull_def, show Q = realConvHull P from rfl, realConvHull_def]
      exact convexHull_mono (Set.image_mono hKP)
    exact interior_mono hKsubQ hC₁_mem.1
  have hA_intQ : dyadicToRealVec n A ∈ interior Q := by
    rw [← mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hQspan]
    exact (mem_dyadicInterior_iff.mp hA).2
  let dir : Fin n → ℝ := dyadicToRealVec n A - dyadicToRealVec n C₁
  have hdir_ne : dir ≠ 0 := fun h0 ↦ hC₁_ne_A (dyadicToRealVec_injective n (sub_eq_zero.mp h0).symm)
  let S_t : Set ℝ := {t : ℝ | 1 ≤ t ∧ dyadicToRealVec n C₁ + t • dir ∈ Q}
  have hS_ne : S_t.Nonempty := ⟨1, le_rfl, by
    have heq : dyadicToRealVec n C₁ + (1 : ℝ) • dir = dyadicToRealVec n A := by
      simp [dir]
    rw [heq]
    exact interior_subset hA_intQ⟩
  have hS_closed : IsClosed S_t := isClosed_Ici.inter
    (hQcp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨R_bd, hR_bd⟩ := hQcp.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  have hS_bdd : BddAbove S_t := by
    refine ⟨(R_bd + ‖dyadicToRealVec n C₁‖) / ‖dir‖, fun t ⟨ht1, htQ⟩ ↦ ?_⟩
    have hnormQ : ‖dyadicToRealVec n C₁ + t • dir‖ ≤ R_bd := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR_bd htQ
    have hnorm_t : ‖t • dir‖ ≤ R_bd + ‖dyadicToRealVec n C₁‖ := by
      calc ‖t • dir‖ = ‖(dyadicToRealVec n C₁ + t • dir) - dyadicToRealVec n C₁‖ := by
              congr 1; abel
        _ ≤ ‖dyadicToRealVec n C₁ + t • dir‖ + ‖dyadicToRealVec n C₁‖ := norm_sub_le _ _
        _ ≤ R_bd + ‖dyadicToRealVec n C₁‖ := by gcongr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hnorm_t
    exact (le_div_iff₀ (norm_pos_iff.mpr hdir_ne)).mpr hnorm_t
  let tstar : ℝ := sSup S_t
  have htstar_mem : tstar ∈ S_t := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_gt1 : 1 < tstar := by
    obtain ⟨εA, hεApos, hεAball⟩ := Metric.isOpen_iff.mp isOpen_interior (dyadicToRealVec n A)
      hA_intQ
    let dt : ℝ := εA / (2 * ‖dir‖)
    have hdt_pos : 0 < dt := by positivity
    have hmem : 1 + dt ∈ S_t := by
      refine ⟨by linarith, interior_subset (hεAball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (dyadicToRealVec n C₁ + (1 + dt) • dir) - dyadicToRealVec n A = dt • dir := by
        simp [dir, add_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hdt_pos]
      have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
      calc dt * ‖dir‖ = εA / 2 := by dsimp [dt]; field_simp
        _ < εA := half_lt_self hεApos
    exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd hmem)
  let R₁ : Fin n → ℝ := dyadicToRealVec n C₁ + tstar • dir
  have hR₁_Q : R₁ ∈ Q := htstar_mem.2
  have hR₁_not_int : R₁ ∉ interior Q := by
    intro hR₁int
    obtain ⟨εR, hεRpos, hεRball⟩ := Metric.isOpen_iff.mp isOpen_interior R₁ hR₁int
    let dt : ℝ := εR / (2 * ‖dir‖)
    have hdt_pos : 0 < dt := by positivity
    have hmem : tstar + dt ∈ S_t := by
      refine ⟨by linarith, interior_subset (hεRball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (dyadicToRealVec n C₁ + (tstar + dt) • dir) - R₁ = dt • dir := by
        simp [R₁, add_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hdt_pos]
      have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
      calc dt * ‖dir‖ = εR / 2 := by dsimp [dt]; field_simp
        _ < εR := half_lt_self hεRpos
    have hle := le_csSup hS_bdd hmem
    linarith
  have hM_ne_Q : Convex.minimalFace Q R₁ ≠ Q := by
    intro heq
    have h1 : R₁ ∈ intrinsicInterior ℝ (Convex.minimalFace Q R₁) :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hQpoly
        (Convex.isFace_minimalFace hQpoly hR₁_Q) hR₁_Q).mp rfl
    rw [heq, mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hQspan] at h1
    exact hR₁_not_int h1
  obtain ⟨F, hF, hMF⟩ := Convex.exists_isFacet_superset hQpoly
    (Convex.isFace_minimalFace hQpoly hR₁_Q) (Convex.minimalFace_nonempty Q R₁) hM_ne_Q
  have hR₁_F : R₁ ∈ F := hMF (Convex.mem_minimalFace Q R₁)
  have hF_verts : F.extremePoints ℝ ⊆ Set.range (dyadicToRealVec n) := by
    intro y hy
    rw [hF.1.extremePoints_eq] at hy
    obtain ⟨x, _, rfl⟩ := hP.extremePoints_subset_dyadic hy.1
    exact ⟨x, rfl⟩
  have hF_poly : Convex.IsPolytope F := hQpoly.of_isFace hF.1
  obtain ⟨hW_dp, hW_rc⟩ := isDyadicPolytope_of_realPolytope hF.2.1 hF_poly hF_verts
  let W : Set (Fin n → DyadicRat) := (dyadicToRealVec n) ⁻¹' F
  obtain ⟨hW_ne, _, S_F, hSF_W, hSF_rc⟩ := hW_dp
  obtain ⟨v₀, hv₀W⟩ := hW_ne
  have hF_eq_SF : F = convexHull ℝ (dyadicToRealVec n '' (S_F : Set (Fin n → DyadicRat))) := by
    rw [← hW_rc, hSF_rc]
  let ratVec : (Fin n → DyadicRat) → (Fin n → ℚ) := fun x i ↦ (x i : ℚ)
  let V_Q : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ ((fun s ↦ ratVec s - ratVec v₀) '' (S_F : Set (Fin n → DyadicRat)))
  have hVQ_lt : V_Q < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hspR : vectorSpan ℝ F = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_sum : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      rw [hx_sum]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hej : Pi.single j (1 : ℚ) ∈ V_Q := htop ▸ Submodule.mem_top
      dsimp only [V_Q] at hej
      rw [Submodule.mem_span_set] at hej
      obtain ⟨c, hc_supp, hcsum⟩ := hej
      have hpair_SF : ∀ w ∈ c.support, ∃ s ∈ S_F, ratVec s - ratVec v₀ = w := by
        intro w hw
        obtain ⟨s, hs, rfl⟩ := hc_supp hw
        exact ⟨s, hs, rfl⟩
      choose s_of hs_SF hs_eq using hpair_SF
      have hspan_v0 : ∀ s ∈ S_F, dyadicToRealVec n s - dyadicToRealVec n v₀ ∈ vectorSpan ℝ F :=
        fun s hs ↦ vsub_mem_vectorSpan ℝ (hSF_W hs) hv₀W
      have hreal_eq : Pi.single j (1 : ℝ) =
          ∑ w ∈ c.support.attach, (c w.1 : ℝ) •
            (dyadicToRealVec n (s_of w.1 w.2) - dyadicToRealVec n v₀) := by
        ext k
        have hsum_q : (∑ w ∈ c.support.attach, c w.1 • (ratVec (s_of w.1 w.2) - ratVec v₀)) =
            Pi.single j (1 : ℚ) := by
          have heq1 : (∑ w ∈ c.support.attach, c w.1 • (ratVec (s_of w.1 w.2) - ratVec v₀)) =
              ∑ w ∈ c.support.attach, c w.1 • w.1 :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hs_eq w.1 w.2]
          rw [heq1, Finset.sum_attach c.support (fun w ↦ c w • w)]
          rw [Finsupp.sum] at hcsum
          exact hcsum
        have hk := congrFun hsum_q k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ratVec,
          dyadicToRealVec_apply] at hk ⊢
        have hcast : ((∑ w ∈ c.support.attach,
              c w.1 * ((s_of w.1 w.2 k : ℚ) - (v₀ k : ℚ)) : ℚ) : ℝ) =
            ∑ w ∈ c.support.attach, (c w.1 : ℝ) *
              (dyadicToReal (s_of w.1 w.2 k) - dyadicToReal (v₀ k)) := by
          push_cast
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [dyadicToReal_apply]
        rw [← hcast, hk]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
      rw [hreal_eq]
      refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (hspan_v0 _ (hs_SF w.1 w.2))
    have hdimF : Convex.affineDim F = n := by
      rw [Convex.affineDim_def, hspR, finrank_top, Module.finrank_fin_fun]
    have hFdim := hF.2.2.2
    rw [hQdim, hdimF] at hFdim
    omega
  obtain ⟨φ, hφ_ne, hVQ_ker⟩ := V_Q.exists_le_ker_of_lt_top hVQ_lt
  let φ_R : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ j : Fin n, x j * ((φ (Pi.single j 1) : ℚ) : ℝ)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hφR_rat : ∀ q : Fin n → ℚ,
      φ_R (fun i ↦ (q i : ℝ)) = ((φ q : ℚ) : ℝ) := fun q ↦ by
    have hq_sum : q = ∑ j : Fin n, q j • Pi.single j (1 : ℚ) := by
      ext i; simp [Pi.single_apply]
    have hφq : φ q = ∑ j : Fin n, q j * φ (Pi.single j 1) := by
      conv_lhs => rw [hq_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    simp only [φ_R, LinearMap.coe_mk, AddHom.coe_mk, hφq]
    push_cast
    rfl
  have hφR_ne : φ_R ≠ 0 := by
    intro h0
    apply hφ_ne
    apply LinearMap.ext
    intro q
    have hq_sum : q = ∑ j : Fin n, q j • Pi.single j (1 : ℚ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hq_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hev := LinearMap.congr_fun h0 (Pi.single j (1 : ℝ))
    have hval : φ_R (Pi.single j (1 : ℝ)) = ((φ (Pi.single j 1) : ℚ) : ℝ) := by
      have hsum : ∑ k : Fin n, ((Pi.single j (1 : ℝ) : Fin n → ℝ) k) *
          ((φ (Pi.single k 1) : ℚ) : ℝ) = ((φ (Pi.single j 1) : ℚ) : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
        · simp
      exact hsum
    rw [hval, LinearMap.zero_apply] at hev
    have hj0 : φ (Pi.single j 1) = 0 := by exact_mod_cast hev
    rw [hj0, mul_zero]
  have hVR_le_ker : vectorSpan ℝ F ≤ LinearMap.ker φ_R := by
    rw [hF_eq_SF, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, rfl⟩
    change dyadicToRealVec n s₁ -ᵥ dyadicToRealVec n s₂ ∈ LinearMap.ker φ_R
    rw [LinearMap.mem_ker]
    have h1 : (dyadicToRealVec n s₁ - dyadicToRealVec n v₀) =
        fun i ↦ (((ratVec s₁ - ratVec v₀) i : ℚ) : ℝ) := by
      ext i; simp [ratVec, dyadicToReal_apply]
    have h2 : (dyadicToRealVec n s₂ - dyadicToRealVec n v₀) =
        fun i ↦ (((ratVec s₂ - ratVec v₀) i : ℚ) : ℝ) := by
      ext i; simp [ratVec, dyadicToReal_apply]
    have hsub : dyadicToRealVec n s₁ -ᵥ dyadicToRealVec n s₂ =
        (dyadicToRealVec n s₁ - dyadicToRealVec n v₀) -
          (dyadicToRealVec n s₂ - dyadicToRealVec n v₀) := by
      simp [vsub_eq_sub]
    rw [hsub, map_sub, h1, h2, hφR_rat, hφR_rat]
    have hk₁ : φ (ratVec s₁ - ratVec v₀) = 0 :=
      LinearMap.mem_ker.mp (hVQ_ker (Submodule.subset_span ⟨s₁, hs₁, rfl⟩))
    have hk₂ : φ (ratVec s₂ - ratVec v₀) = 0 :=
      LinearMap.mem_ker.mp (hVQ_ker (Submodule.subset_span ⟨s₂, hs₂, rfl⟩))
    rw [hk₁, hk₂, sub_self]
  have hVR_eq_ker : vectorSpan ℝ F = LinearMap.ker φ_R := by
    apply Submodule.eq_of_le_of_finrank_eq hVR_le_ker
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφR_ne
    rw [Module.finrank_fin_fun] at hker
    have hFdim := hF.2.2.2
    rw [hQdim, Convex.affineDim_def] at hFdim
    omega
  have hdir_not_VR : dir ∉ vectorSpan ℝ F := by
    intro hdir_mem
    have hC₁_aff : dyadicToRealVec n C₁ ∈ affineSpan ℝ F := by
      have hdiff_aff : (-tstar) • dir ∈ (affineSpan ℝ F).direction := by
        rw [direction_affineSpan]
        exact Submodule.smul_mem _ (-tstar) hdir_mem
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdiff_aff (subset_affineSpan ℝ F hR₁_F)
      simpa [R₁, vadd_eq_add, neg_smul, add_assoc] using hmem
    obtain ⟨l, hl⟩ := hF.1 hF.2.1
    have hFneQ : ∃ z ∈ Q, z ∉ F := by
      by_contra hall
      push Not at hall
      exact hF.2.2.1 (Set.Subset.antisymm hF.1.subset hall)
    obtain ⟨z, hzQ, hznotF⟩ := hFneQ
    have hlt_z : l z < l R₁ := by
      have hle : l z ≤ l R₁ := by
        have := hR₁_F
        rw [hl] at this
        exact this.2 z hzQ
      refine lt_of_le_of_ne hle fun heq ↦ hznotF ?_
      rw [hl]
      refine ⟨hzQ, fun y hy ↦ ?_⟩
      rw [heq]
      have := hR₁_F
      rw [hl] at this
      exact this.2 y hy
    have hl_aff : l (dyadicToRealVec n C₁) = l R₁ := by
      have hconst : F.EqOn l.toAffineMap (AffineMap.const ℝ (Fin n → ℝ) (l R₁)) := by
        intro y hy
        have hy' := hy
        rw [hl] at hy'
        have hR' := hR₁_F
        rw [hl] at hR'
        exact le_antisymm (hR'.2 y hy'.1) (hy'.2 R₁ hR'.1)
      exact AffineMap.eqOn_affineSpan hconst hC₁_aff
    obtain ⟨εC, hεCpos, hεCball⟩ := Metric.isOpen_iff.mp isOpen_interior (dyadicToRealVec n C₁)
      hC₁_intQ
    let δC : ℝ := εC / (2 * (1 + ‖dyadicToRealVec n C₁ - z‖))
    have hδCpos : 0 < δC := by positivity
    let w : Fin n → ℝ := dyadicToRealVec n C₁ + δC • (dyadicToRealVec n C₁ - z)
    have hwQ : w ∈ Q := by
      refine interior_subset (hεCball ?_)
      rw [Metric.mem_ball, dist_eq_norm, show w - dyadicToRealVec n C₁ =
        δC • (dyadicToRealVec n C₁ - z) by simp [w], norm_smul, Real.norm_eq_abs,
        abs_of_pos hδCpos]
      have hM : 0 < 1 + ‖dyadicToRealVec n C₁ - z‖ := by positivity
      calc δC * ‖dyadicToRealVec n C₁ - z‖ ≤ δC * (1 + ‖dyadicToRealVec n C₁ - z‖) := by
              gcongr; linarith
        _ = εC / 2 := by dsimp [δC]; field_simp
        _ < εC := half_lt_self hεCpos
    have hlw : l w ≤ l R₁ := by
      have := hR₁_F
      rw [hl] at this
      exact this.2 w hwQ
    have hlw_eq : l w = l (dyadicToRealVec n C₁) + δC * (l (dyadicToRealVec n C₁) - l z) := by
      simp only [w, map_add, map_smul, map_sub, smul_eq_mul]
    rw [hlw_eq, hl_aff] at hlw
    have hprod_le : δC * (l R₁ - l z) ≤ 0 := by linarith
    have hprod_pos : 0 < δC * (l R₁ - l z) := mul_pos hδCpos (sub_pos.mpr hlt_z)
    linarith
  have hφR_dir_ne : φ_R dir ≠ 0 := by
    intro h0
    exact hdir_not_VR (hVR_eq_ker ▸ LinearMap.mem_ker.mpr h0)
  have hR₁_ker : φ_R (R₁ - dyadicToRealVec n v₀) = 0 := by
    rw [← LinearMap.mem_ker, ← hVR_eq_ker]
    exact vsub_mem_vectorSpan ℝ hR₁_F hv₀W
  have hR₁_split : R₁ - dyadicToRealVec n v₀ =
      (dyadicToRealVec n C₁ - dyadicToRealVec n v₀) + tstar • dir := by
    simp [R₁]; abel
  rw [hR₁_split, map_add, map_smul, smul_eq_mul] at hR₁_ker
  let t_q : ℚ := -φ (ratVec C₁ - ratVec v₀) / φ (ratVec A - ratVec C₁)
  have hC₁v₀_real : dyadicToRealVec n C₁ - dyadicToRealVec n v₀ =
      fun i ↦ (((ratVec C₁ - ratVec v₀) i : ℚ) : ℝ) := by
    ext i; simp [ratVec, dyadicToReal_apply]
  have hdir_real : dir = fun i ↦ (((ratVec A - ratVec C₁) i : ℚ) : ℝ) := by
    ext i; simp [dir, ratVec, dyadicToReal_apply]
  have hφ_dir_ne : φ (ratVec A - ratVec C₁) ≠ 0 := by
    intro h0
    apply hφR_dir_ne
    rw [hdir_real, hφR_rat, h0, Rat.cast_zero]
  have htstar_eq : tstar = (t_q : ℝ) := by
    have hnum : φ_R (dyadicToRealVec n C₁ - dyadicToRealVec n v₀) =
        ((φ (ratVec C₁ - ratVec v₀) : ℚ) : ℝ) := by
      rw [hC₁v₀_real, hφR_rat]
    have hden : φ_R dir = ((φ (ratVec A - ratVec C₁) : ℚ) : ℝ) := by
      rw [hdir_real, hφR_rat]
    rw [hnum, hden] at hR₁_ker
    have hdenR : ((φ (ratVec A - ratVec C₁) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hφ_dir_ne
    have h1 : tstar = -((φ (ratVec C₁ - ratVec v₀) : ℚ) : ℝ) /
        ((φ (ratVec A - ratVec C₁) : ℚ) : ℝ) := eq_div_of_mul_eq hdenR (by linarith)
    rw [h1]
    simp only [t_q, Rat.cast_div, Rat.cast_neg]
  let r₁ : Fin n → ℚ := ratVec C₁ + t_q • (ratVec A - ratVec C₁)
  have hr₁_real : R₁ = fun i ↦ (r₁ i : ℝ) := by
    ext i
    simp only [R₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, dyadicToRealVec_apply,
      r₁, ratVec, Pi.sub_apply, htstar_eq]
    push_cast
    simp [dyadicToReal_apply]
  by_cases hR₁_v₀ : R₁ = dyadicToRealVec n v₀
  · refine ⟨F, hF, v₀, hv₀W, C₁, hC₁_intK, ?_⟩
    have ht_pos : 0 < 1 / tstar := by positivity
    have ht_lt1 : 1 / tstar < 1 := (div_lt_one (by linarith)).mpr htstar_gt1
    refine ⟨1 / tstar, 1 - 1 / tstar, ht_pos, sub_pos.mpr ht_lt1, by ring, ?_⟩
    rw [← hR₁_v₀]
    ext i
    simp only [R₁, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have ht0 : tstar ≠ 0 := by linarith
    field_simp
    ring
  · let M : ℕ := Finset.univ.prod (fun i : Fin n ↦ (r₁ i - (v₀ i : ℚ)).den)
    have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ (r₁ i - (v₀ i : ℚ)).pos
    let z : Fin n → ℤ := fun i ↦
      (r₁ i - (v₀ i : ℚ)).num * ((M / (r₁ i - (v₀ i : ℚ)).den : ℕ) : ℤ)
    have hz_eq : ∀ i : Fin n, (z i : ℚ) = (M : ℚ) * (r₁ i - (v₀ i : ℚ)) := by
      intro i
      have hdvd : (r₁ i - (v₀ i : ℚ)).den ∣ M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_pos : (0 : ℚ) < ((r₁ i - (v₀ i : ℚ)).den : ℚ) :=
        by exact_mod_cast (r₁ i - (v₀ i : ℚ)).pos
      have hM_eq : (M : ℚ) =
          ((r₁ i - (v₀ i : ℚ)).den : ℚ) * ((M / (r₁ i - (v₀ i : ℚ)).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      simp only [z, Int.cast_mul, Int.cast_natCast]
      have hnum_mul : ((r₁ i - (v₀ i : ℚ)).num : ℚ) =
          (r₁ i - (v₀ i : ℚ)) * ((r₁ i - (v₀ i : ℚ)).den : ℚ) :=
        (div_eq_iff hden_pos.ne').mp (Rat.num_div_den _)
      rw [hM_eq, hnum_mul]
      ring
    let D : Fin n → DyadicRat := fun i ↦ v₀ i + (z i : DyadicRat)
    have hD_real : dyadicToRealVec n D =
        dyadicToRealVec n v₀ + (M : ℝ) • (R₁ - dyadicToRealVec n v₀) := by
      ext i
      simp only [D, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_intCast, hr₁_real]
      have hzi : ((z i : ℚ) : ℝ) = ((M : ℚ) : ℝ) * ((r₁ i : ℝ) - ((v₀ i : ℚ) : ℝ)) := by
        exact_mod_cast hz_eq i
      simp only [Rat.cast_natCast] at hzi
      change dyadicToReal (v₀ i) + ((z i : ℚ) : ℝ) =
        dyadicToReal (v₀ i) + (M : ℝ) * ((r₁ i : ℝ) - dyadicToReal (v₀ i))
      rw [hzi, dyadicToReal_apply]
    obtain ⟨δC₁, hδC₁pos, hδC₁ball⟩ := Metric.isOpen_iff.mp isOpen_interior
      (dyadicToRealVec n C₁) hC₁_mem.1
    let lam : ℝ := 1 / tstar
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt1 : lam < 1 := (div_lt_one (by linarith)).mpr htstar_gt1
    let N_rv : ℝ := 1 + ‖R₁ - dyadicToRealVec n v₀‖
    have hN_pos : 0 < N_rv := by positivity
    let c_fac : ℝ := (lam / (1 - lam)) * N_rv
    have hc_fac_pos : 0 < c_fac := by positivity
    let s₀ : ℝ := max (1 / 2) (1 - δC₁ / (4 * c_fac))
    have hs₀_lt1 : s₀ < 1 :=
      max_lt (by norm_num) (by linarith [div_pos hδC₁pos (by positivity : 0 < 4 * c_fac)])
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have ht_lt : s₀ / (M : ℝ) < 1 / (M : ℝ) := div_lt_div_of_pos_right hs₀_lt1 hMR_pos
    obtain ⟨t, ht1, ht2⟩ := exists_dyadicRat_between ht_lt
    let s : ℝ := (M : ℝ) * dyadicToReal t
    have hs_gt : s₀ < s := by
      dsimp [s]; rwa [div_lt_iff₀ hMR_pos, mul_comm] at ht1
    have hs_lt1 : s < 1 := by
      dsimp [s]; rwa [lt_div_iff₀ hMR_pos, mul_comm] at ht2
    have hs_pos : 0 < s := hs₀_pos.trans hs_gt
    let B : Fin n → DyadicRat := (1 - t) • v₀ + t • D
    have hB_real : dyadicToRealVec n B = (1 - s) • dyadicToRealVec n v₀ + s • R₁ := by
      have hlin : dyadicToRealVec n B =
          (1 - dyadicToReal t) • dyadicToRealVec n v₀ + dyadicToReal t • dyadicToRealVec n D := by
        ext i
        simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
          map_add, map_mul, map_sub, map_one]
      rw [hlin, hD_real]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s]
      ring
    have hB_F : dyadicToRealVec n B ∈ F := by
      rw [hB_real]
      exact (hF.1.convex hQconv) hv₀W hR₁_F (sub_nonneg.mpr hs_lt1.le) hs_pos.le (by ring)
    let C' : Fin n → ℝ := dyadicToRealVec n C₁ + (lam / (1 - lam)) • (R₁ - dyadicToRealVec n B)
    have hC'_dist : dist C' (dyadicToRealVec n C₁) < δC₁ / 2 := by
      rw [dist_eq_norm, show C' - dyadicToRealVec n C₁ =
        (lam / (1 - lam)) • (R₁ - dyadicToRealVec n B) by simp [C']]
      have hRB : R₁ - dyadicToRealVec n B = (1 - s) • (R₁ - dyadicToRealVec n v₀) := by
        rw [hB_real]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hRB, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (div_pos hlam_pos (sub_pos.mpr hlam_lt1)) (sub_pos.mpr hs_lt1))]
      have h1ms : 1 - s < δC₁ / (4 * c_fac) := by
        have hle : 1 - δC₁ / (4 * c_fac) ≤ s₀ := le_max_right _ _
        linarith
      calc (lam / (1 - lam) * (1 - s)) * ‖R₁ - dyadicToRealVec n v₀‖
          ≤ (lam / (1 - lam) * (1 - s)) * N_rv := by gcongr; simp [N_rv]
        _ = c_fac * (1 - s) := by dsimp [c_fac]; ring
        _ < c_fac * (δC₁ / (4 * c_fac)) := mul_lt_mul_of_pos_left h1ms hc_fac_pos
        _ = δC₁ / 4 := by field_simp
        _ < δC₁ / 2 := by linarith
    have hA_comb : dyadicToRealVec n A = (1 - lam) • C' + lam • dyadicToRealVec n B := by
      have hA_lam : dyadicToRealVec n A = (1 - lam) • dyadicToRealVec n C₁ + lam • R₁ := by
        ext i
        simp only [R₁, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, lam]
        have ht0 : tstar ≠ 0 := by linarith
        field_simp
        ring
      rw [hA_lam]
      ext i
      simp only [C', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h1m : 1 - lam ≠ 0 := (sub_pos.mpr hlam_lt1).ne'
      field_simp
      ring
    have hC'_expr : C' = dyadicToRealVec n B +
        (1 / (1 - lam)) • (dyadicToRealVec n A - dyadicToRealVec n B) := by
      rw [hA_comb]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1m : 1 - lam ≠ 0 := (sub_pos.mpr hlam_lt1).ne'
      field_simp
      ring
    let u₀ : ℝ := 1 / (1 - lam)
    have hu₀_gt1 : 1 < u₀ := by
      dsimp [u₀]
      rw [one_lt_div (sub_pos.mpr hlam_lt1)]
      linarith
    let N_AB : ℝ := 1 + ‖dyadicToRealVec n A - dyadicToRealVec n B‖
    have hNAB_pos : 0 < N_AB := by positivity
    let η : ℝ := min ((u₀ - 1) / 2) (δC₁ / (4 * N_AB))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    obtain ⟨u_d, hu1, hu2⟩ := exists_dyadicRat_between (show u₀ - η < u₀ + η by linarith)
    have hud_gt1 : 1 < dyadicToReal u_d := by
      have h1 : 1 < u₀ - η := by
        have hle : η ≤ (u₀ - 1) / 2 := min_le_left _ _
        linarith
      exact h1.trans hu1
    let C : Fin n → DyadicRat := B + u_d • (A - B)
    have hC_real : dyadicToRealVec n C = dyadicToRealVec n B +
        (dyadicToReal u_d) • (dyadicToRealVec n A - dyadicToRealVec n B) := by
      ext i
      simp only [C, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_mul, map_sub]
    have hC_dist : dist (dyadicToRealVec n C) (dyadicToRealVec n C₁) < δC₁ := by
      have hC_C' : dist (dyadicToRealVec n C) C' < δC₁ / 2 := by
        rw [dist_eq_norm, hC_real, hC'_expr, show (dyadicToRealVec n B +
          dyadicToReal u_d • (dyadicToRealVec n A - dyadicToRealVec n B)) -
          (dyadicToRealVec n B + u₀ • (dyadicToRealVec n A - dyadicToRealVec n B)) =
          (dyadicToReal u_d - u₀) • (dyadicToRealVec n A - dyadicToRealVec n B) by
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          norm_smul, Real.norm_eq_abs]
        have habs : |dyadicToReal u_d - u₀| < η := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        calc |dyadicToReal u_d - u₀| * ‖dyadicToRealVec n A - dyadicToRealVec n B‖
            ≤ |dyadicToReal u_d - u₀| * N_AB := by gcongr; simp [N_AB]
          _ < η * N_AB := mul_lt_mul_of_pos_right habs hNAB_pos
          _ ≤ (δC₁ / (4 * N_AB)) * N_AB := by gcongr; exact min_le_right _ _
          _ = δC₁ / 4 := by field_simp
          _ < δC₁ / 2 := by linarith
      exact (dist_triangle _ C' _).trans_lt (by linarith)
    have hC_intK : C ∈ dyadicInterior K := by
      rw [mem_dyadicInterior_iff,
        mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hKspan]
      have hCK_real : dyadicToRealVec n C ∈ interior (realConvHull K) := hδC₁ball hC_dist
      refine ⟨subset_affineSpan DyadicRat K ?_, hCK_real⟩
      rw [hK.2.1, mem_dyadicConvHull_iff]
      exact interior_subset hCK_real
    refine ⟨F, hF, B, hB_F, C, hC_intK, ?_⟩
    have hud_pos : 0 < dyadicToReal u_d := by linarith
    refine ⟨1 - 1 / dyadicToReal u_d, 1 / dyadicToReal u_d, ?_, by positivity, by ring, ?_⟩
    · rw [sub_pos, div_lt_one hud_pos]
      exact hud_gt1
    · rw [hC_real]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hud0 : dyadicToReal u_d ≠ 0 := hud_pos.ne'
      field_simp
      ring

/-! ### Theorem 3.4 (`P:fingen`): Every dyadic polytope is finitely generated -/

/-- Pull back a dyadic polytope `P ⊆ Fin p → DyadicRat` along an affine embedding from
`Fin d → DyadicRat` (`d = dyadicDim P`) so that the preimage is a full-dimensional dyadic polytope
in `Fin d → DyadicRat`. -/
theorem isDyadicPolytope_pullback_affine {p : ℕ} {P : Set (Fin p → DyadicRat)}
    (hP : IsDyadicPolytope P) :
    ∃ (d : ℕ) (f : (Fin d → DyadicRat) →ᵃ[DyadicRat] (Fin p → DyadicRat))
      (Q : Set (Fin d → DyadicRat)),
      d = dyadicDim P ∧ Function.Injective f ∧ f '' Q = P ∧
        IsDyadicPolytope Q ∧ dyadicDim Q = d := by
  classical
  let A := dyadicAffineHull P
  have hAne : (A : Set (Fin p → DyadicRat)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hP.1
    exact ⟨x₀, subset_affineSpan DyadicRat P hx₀⟩
  obtain ⟨d, f, _, hf_inj, hf_range⟩ := exists_affineEquiv_dyadicSubspace A hAne
  let Q : Set (Fin d → DyadicRat) := f ⁻¹' P
  have hPsubA : P ⊆ Set.range f := fun x hx ↦ hf_range ▸ subset_affineSpan DyadicRat P hx
  have hfQ : f '' Q = P := Set.image_preimage_eq_iff.mpr hPsubA
  have hQne : Q.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hP.1
    obtain ⟨u₀, hu₀⟩ := hPsubA hx₀
    exact ⟨u₀, show f u₀ ∈ P from hu₀ ▸ hx₀⟩
  have hrc_img : (dyadicAffineMapToReal f) '' realConvHull Q = realConvHull P := by
    rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
      show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
        (dyadicToRealVec p) ∘ f from funext (fun u ↦ dyadicAffineMapToReal_comp_vec f u),
      Set.image_comp, hfQ]
  have hQgeom : IsGeometricDyadic Q := by
    refine Set.Subset.antisymm (fun u huQ ↦ ?_) fun u huQ ↦ ?_
    · rw [mem_dyadicConvHull_iff, realConvHull_def]
      exact subset_convexHull ℝ _ ⟨u, huQ, rfl⟩
    · rw [mem_dyadicConvHull_iff] at huQ
      change f u ∈ P
      rw [hP.2.1, mem_dyadicConvHull_iff, ← hrc_img]
      exact ⟨dyadicToRealVec d u, huQ, dyadicAffineMapToReal_comp_vec f u⟩
  have hQverts : ∃ S : Finset (Fin d → DyadicRat), (S : Set (Fin d → DyadicRat)) ⊆ Q ∧
      realConvHull Q = convexHull ℝ (dyadicToRealVec d '' (S : Set (Fin d → DyadicRat))) := by
    obtain ⟨SP, hSPsub, hSPrc⟩ := hP.2.2
    have hSP_range : ∀ x : SP, ∃ u : Fin d → DyadicRat, f u = x.1 := fun x ↦ hPsubA (hSPsub x.2)
    let SQ : Finset (Fin d → DyadicRat) := SP.attach.image (fun x ↦ (hSP_range x).choose)
    have hSQ_sub : (SQ : Set (Fin d → DyadicRat)) ⊆ Q := by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨x, _, rfl⟩ := hu
      change f (hSP_range x).choose ∈ P
      rw [(hSP_range x).choose_spec]
      exact hSPsub x.2
    have hfSQ : f '' (SQ : Set (Fin d → DyadicRat)) = (SP : Set (Fin p → DyadicRat)) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hu
        obtain ⟨x, _, rfl⟩ := hu
        rw [(hSP_range x).choose_spec]
        exact x.2
      · intro hy
        refine ⟨(hSP_range ⟨y, hy⟩).choose, ?_, (hSP_range ⟨y, hy⟩).choose_spec⟩
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨SQ, hSQ_sub, ?_⟩
    apply (dyadicAffineMapToReal_injective hf_inj).image_injective
    rw [hrc_img, hSPrc, AffineMap.image_convexHull, ← Set.image_comp,
      show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
        (dyadicToRealVec p) ∘ f from funext (fun u ↦ dyadicAffineMapToReal_comp_vec f u),
      Set.image_comp, hfSQ]
  have hQdp : IsDyadicPolytope Q := ⟨hQne, hQgeom, hQverts⟩
  have hQdim : dyadicDim Q = d := by
    have hsp_top : vectorSpan ℝ (dyadicToRealVec d '' Q) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨q₀, hq₀Q⟩ := hQne
      have hmem_A : f (q₀ + Pi.single j 1) ∈ A := by
        change f (q₀ + Pi.single j 1) ∈ (A : Set (Fin p → DyadicRat))
        rw [← hf_range]; exact ⟨q₀ + Pi.single j 1, rfl⟩
      have hq₀_A : f q₀ ∈ A := by
        change f q₀ ∈ (A : Set (Fin p → DyadicRat))
        rw [← hf_range]; exact ⟨q₀, rfl⟩
      have hvsub_A : f (q₀ + Pi.single j 1) -ᵥ f q₀ ∈ A.direction :=
        AffineSubspace.vsub_mem_direction hmem_A hq₀_A
      have hf_eq : f (q₀ + Pi.single j 1) -ᵥ f q₀ = f.linear (Pi.single j 1) := by
        have hv := f.linear_apply_vsub (q₀ + Pi.single j 1) q₀
        rw [vsub_eq_sub, add_sub_cancel_left] at hv
        exact hv.symm
      rw [hf_eq, show A.direction = vectorSpan DyadicRat P from direction_affineSpan DyadicRat P,
        vectorSpan_def, Submodule.mem_span_set] at hvsub_A
      obtain ⟨c, hc_supp, hcsum⟩ := hvsub_A
      have hlin_inj : Function.Injective f.linear := by
        intro u₁ u₂ hu
        have h1 := f.linear_apply_vsub u₁ u₂
        rw [vsub_eq_sub, map_sub, hu, sub_self, vsub_eq_sub] at h1
        exact hf_inj (sub_eq_zero.mp h1.symm)
      have hpair_Q : ∀ w ∈ c.support, ∃ u₁ ∈ Q, ∃ u₂ ∈ Q, f u₁ - f u₂ = w := by
        intro w hw
        have hw_mem := hc_supp hw
        rw [Set.mem_vsub] at hw_mem
        obtain ⟨p₁, hp₁P, p₂, hp₂P, rfl⟩ := hw_mem
        obtain ⟨u₁, hu₁Q, rfl⟩ := hfQ.symm ▸ hp₁P
        obtain ⟨u₂, hu₂Q, rfl⟩ := hfQ.symm ▸ hp₂P
        exact ⟨u₁, hu₁Q, u₂, hu₂Q, rfl⟩
      choose u₁ hu₁Q u₂ hu₂Q hu_eq using hpair_Q
      have hsum_lin : f.linear (∑ w ∈ c.support.attach,
          c w.1 • (u₁ w.1 w.2 - u₂ w.1 w.2)) = f.linear (Pi.single j 1) := by
        rw [map_sum]
        have heq1 : ∑ w ∈ c.support.attach, f.linear (c w.1 • (u₁ w.1 w.2 - u₂ w.1 w.2)) =
            ∑ w ∈ c.support.attach, c w.1 • w.1 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_smul]
          congr 1
          have hfv := f.linear_apply_vsub (u₁ w.1 w.2) (u₂ w.1 w.2)
          rw [vsub_eq_sub, vsub_eq_sub] at hfv
          rw [hfv, hu_eq w.1 w.2]
        rw [heq1, Finset.sum_attach c.support (fun w ↦ c w • w)]
        rw [Finsupp.sum] at hcsum
        exact hcsum
      have hsingle_eq : Pi.single j (1 : DyadicRat) =
          ∑ w ∈ c.support.attach, c w.1 • (u₁ w.1 w.2 - u₂ w.1 w.2) :=
        (hlin_inj hsum_lin).symm
      have hreal_eq : Pi.single j (1 : ℝ) =
          ∑ w ∈ c.support.attach, (dyadicToReal (c w.1)) •
            (dyadicToRealVec d (u₁ w.1 w.2) - dyadicToRealVec d (u₂ w.1 w.2)) := by
        ext k
        have hk := congrFun hsingle_eq k
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          dyadicToRealVec_apply] at hk ⊢
        have hcast : dyadicToReal ((Pi.single j (1 : DyadicRat) : Fin d → DyadicRat) k) =
            ∑ w ∈ c.support.attach, dyadicToReal (c w.1) *
              (dyadicToReal (u₁ w.1 w.2 k) - dyadicToReal (u₂ w.1 w.2 k)) := by
          rw [hk, map_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_mul, map_sub]
        rw [← hcast]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
      rw [hreal_eq]
      refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ ?_
      exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ (hu₁Q w.1 w.2))
        (Set.mem_image_of_mem _ (hu₂Q w.1 w.2))
    rw [dyadicDim_def, hsp_top, finrank_top, Module.finrank_fin_fun]
  have hdim_eq : d = dyadicDim P := by
    rw [← hQdim, dyadicDim_def, dyadicDim_def]
    have himg : dyadicToRealVec p '' P =
        (dyadicAffineMapToReal f) '' (dyadicToRealVec d '' Q) := by
      rw [← Set.image_comp,
        show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
          (dyadicToRealVec p) ∘ f from funext (fun u ↦ dyadicAffineMapToReal_comp_vec f u),
        Set.image_comp, hfQ]
    rw [himg, ← AffineMap.map_vectorSpan]
    have hlin_inj : Function.Injective (dyadicAffineMapToReal f).linear :=
      dyadicLinearMapToReal_injective hf_inj
    have hcomp : (dyadicAffineMapToReal f).linear =
        (dyadicAffineMapToReal f).linear.range.subtype.comp
          (LinearEquiv.ofInjective (dyadicAffineMapToReal f).linear hlin_inj).toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    rw [hcomp, Submodule.map_comp, Submodule.finrank_map_subtype_eq,
      (LinearEquiv.ofInjective (dyadicAffineMapToReal f).linear hlin_inj).finrank_map_eq]
  exact ⟨d, f, Q, hdim_eq, hf_inj, hfQ, hQdp, hQdim⟩

/-- Full-dimensional induction helper for `IsDyadicPolytope.finite_generating`. -/
private theorem isDyadicPolytope_finite_generating_fullDim :
    ∀ n : ℕ, ∀ (P : Set (Fin n → DyadicRat)),
      IsDyadicPolytope P → dyadicDim P = n →
      ∃ S : Finset (Fin n → DyadicRat),
        (dyadicClosure (S : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = P := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP hPdim
    by_cases hn0 : n = 0
    · have hsub_vec : Subsingleton (Fin n → DyadicRat) :=
        ⟨fun u v ↦ funext fun i ↦ absurd i.isLt (by omega)⟩
      refine ⟨{0}, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        refine dyadicClosure_induction
          (S := (({0} : Finset (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)))
          (p := fun w ↦ w ∈ P) ?_ (fun a b ha hb ↦ hP.2.1.mid_mem ha hb) hz
        intro w _
        obtain ⟨p₀, hp₀⟩ := hP.1
        rw [Subsingleton.elim w p₀]
        exact hp₀
      · intro z _
        rw [Subsingleton.elim z 0]
        exact subset_dyadicClosure _ (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))
    · by_cases hn1 : n = 1
      · let j₀ : Fin n := ⟨0, by omega⟩
        have hj₀ : ∀ i : Fin n, i = j₀ := fun i ↦ Fin.ext (by omega)
        obtain ⟨S_v, hSv_sub, hSv_rc⟩ := hP.2.2
        have hSv_ne : S_v.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem, Finset.coe_empty, Set.image_empty, convexHull_empty] at hSv_rc
          obtain ⟨p₀, hp₀⟩ := hP.1
          have hmem : dyadicToRealVec n p₀ ∈ (∅ : Set (Fin n → ℝ)) := by
            rw [← hSv_rc]; exact subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩
          exact hmem.elim
        let T : Finset DyadicRat := S_v.image (fun x ↦ x j₀)
        have hT_ne : T.Nonempty := hSv_ne.image _
        let a : DyadicRat := T.min' hT_ne
        let b : DyadicRat := T.max' hT_ne
        have hab_lt : a < b := by
          have hab_le : a ≤ b := Finset.min'_le T b (Finset.max'_mem T hT_ne)
          refine lt_of_le_of_ne hab_le fun heq ↦ ?_
          have hT_sub : T.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
            have h1 : a ≤ x := Finset.min'_le T x hx
            have h2 : x ≤ b := Finset.le_max' T x hx
            have h3 : a ≤ y := Finset.min'_le T y hy
            have h4 : y ≤ b := Finset.le_max' T y hy
            linarith
          have hSv_sub1 : S_v.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
            have hxy : x j₀ = y j₀ := Finset.card_le_one.mp hT_sub
              (x j₀) (Finset.mem_image_of_mem _ hx) (y j₀) (Finset.mem_image_of_mem _ hy)
            exact funext fun i ↦ (hj₀ i).symm ▸ hxy
          have hdim0 : dyadicDim P = 0 := by
            rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull,
              ← realConvHull_def, hSv_rc, direction_affineSpan]
            obtain ⟨x₀, hx₀⟩ := hSv_ne
            have hS_eq : (S_v : Set (Fin n → DyadicRat)) = {x₀} := by
              ext y
              simp only [Finset.mem_coe, Set.mem_singleton_iff]
              exact ⟨fun hy ↦ Finset.card_le_one.mp hSv_sub1 y hy x₀ hx₀, fun hy ↦ hy ▸ hx₀⟩
            rw [hS_eq, Set.image_singleton, convexHull_singleton, vectorSpan_singleton, finrank_bot]
          omega
        let pa : Fin n → DyadicRat := fun _ ↦ a
        let pb : Fin n → DyadicRat := fun _ ↦ b
        have ha_P : pa ∈ P := by
          have hmemT : a ∈ T := Finset.min'_mem T hT_ne
          rw [Finset.mem_image] at hmemT
          obtain ⟨x, hxSv, hxa⟩ := hmemT
          have hxpa : x = pa := funext fun i ↦ (hj₀ i).symm ▸ hxa
          exact hxpa ▸ hSv_sub hxSv
        have hb_P : pb ∈ P := by
          have hmemT : b ∈ T := Finset.max'_mem T hT_ne
          rw [Finset.mem_image] at hmemT
          obtain ⟨x, hxSv, hxb⟩ := hmemT
          have hxpb : x = pb := funext fun i ↦ (hj₀ i).symm ▸ hxb
          exact hxpb ▸ hSv_sub hxSv
        have hP_eq_I : P = (fun t : DyadicRat ↦ (fun _ : Fin n ↦ t)) ''
            (dyadicClosedInterval a b : Set DyadicRat) := by
          ext x
          have hconv_Icc : ∀ y : Fin n → ℝ, y ∈ realConvHull P ↔
              dyadicToReal a ≤ y j₀ ∧ y j₀ ≤ dyadicToReal b := by
            intro y
            rw [hSv_rc]
            constructor
            · intro hy
              refine convexHull_min ?_ ((convex_Icc (dyadicToReal a)
                (dyadicToReal b)).affine_preimage (AffineMap.proj j₀)) hy
              rintro _ ⟨s, hs, rfl⟩
              have hsT : s j₀ ∈ T := Finset.mem_image_of_mem _ hs
              exact ⟨dyadicToReal_le_iff.mpr (Finset.min'_le T _ hsT),
                dyadicToReal_le_iff.mpr (Finset.le_max' T _ hsT)⟩
            · rintro ⟨hy1, hy2⟩
              have hseg : y ∈ segment ℝ (dyadicToRealVec n pa) (dyadicToRealVec n pb) := by
                have hdiff : 0 < dyadicToReal b - dyadicToReal a := by
                  rw [sub_pos, dyadicToReal_lt_iff]; exact hab_lt
                let lam : ℝ := (y j₀ - dyadicToReal a) / (dyadicToReal b - dyadicToReal a)
                refine ⟨1 - lam, lam, ?_, ?_, by ring, ?_⟩
                · rw [sub_nonneg]
                  exact (div_le_one hdiff).mpr (by linarith)
                · exact div_nonneg (by linarith) hdiff.le
                · ext i
                  rw [hj₀ i]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
                    pa, pb]
                  have hdn : (b.1 : ℝ) - (a.1 : ℝ) ≠ 0 := hdiff.ne'
                  calc (1 - lam) * (a.1 : ℝ) + lam * (b.1 : ℝ)
                      = (a.1 : ℝ) + lam * ((b.1 : ℝ) - (a.1 : ℝ)) := by ring
                    _ = (a.1 : ℝ) + (y j₀ - (a.1 : ℝ)) := by
                          dsimp [lam]; rw [div_mul_cancel₀ _ hdn]
                    _ = y j₀ := by ring
              rw [segment_eq_image_lineMap] at hseg
              obtain ⟨t, ht, rfl⟩ := hseg
              have hpa_conv : dyadicToRealVec n pa ∈
                  convexHull ℝ (dyadicToRealVec n '' (S_v : Set (Fin n → DyadicRat))) :=
                hSv_rc ▸ subset_convexHull ℝ _ ⟨pa, ha_P, rfl⟩
              have hpb_conv : dyadicToRealVec n pb ∈
                  convexHull ℝ (dyadicToRealVec n '' (S_v : Set (Fin n → DyadicRat))) :=
                hSv_rc ▸ subset_convexHull ℝ _ ⟨pb, hb_P, rfl⟩
              refine (convex_convexHull ℝ _).segment_subset hpa_conv hpb_conv ?_
              rw [segment_eq_image_lineMap]
              exact ⟨t, ht, rfl⟩
          constructor
          · intro hxP
            refine ⟨x j₀, ?_, funext fun i ↦ congrArg x (hj₀ i).symm⟩
            have hrx : dyadicToRealVec n x ∈ realConvHull P :=
              subset_convexHull ℝ _ ⟨x, hxP, rfl⟩
            have hle := (hconv_Icc (dyadicToRealVec n x)).mp hrx
            exact ⟨dyadicToReal_le_iff.mp hle.1, dyadicToReal_le_iff.mp hle.2⟩
          · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
            rw [hP.2.1, mem_dyadicConvHull_iff, hconv_Icc]
            exact ⟨dyadicToReal_le_iff.mpr hta, dyadicToReal_le_iff.mpr htb⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < dyadicToReal b - dyadicToReal a by
          rw [sub_pos, dyadicToReal_lt_iff]; exact hab_lt)
        let c : DyadicRat := a + dyadicHalf ^ (m + 1)
        have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (m + 1) < dyadicToReal b - dyadicToReal a := by
          have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
          exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h1) hm
        have hac : a < c := by
          rw [← dyadicToReal_lt_iff, map_add, map_pow, dyadicToReal_dyadicHalf]
          have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
          linarith
        have hcb : c < b := by
          rw [← dyadicToReal_lt_iff, map_add, map_pow, dyadicToReal_dyadicHalf]
          rw [div_pow, one_pow]
          linarith
        have hunit : IsUnit (c - a) := by
          have heq : c - a = dyadicHalf ^ (m + 1) := by simp [c]
          rw [heq]
          have hhalfu : IsUnit dyadicHalf :=
            ⟨⟨dyadicHalf, 2, dyadicHalf_mul_two, two_mul_dyadicHalf⟩, rfl⟩
          exact hhalfu.pow (m + 1)
        have h3gen := dyadicInterval_three_gen hac hcb
          (Or.inl ((dyadicClosure_pair_eq_interval_iff hac).mpr hunit))
        let pc : Fin n → DyadicRat := fun _ ↦ c
        let φ₁ : DyadicRat →ᵃ[DyadicRat] (Fin n → DyadicRat) :=
          { toFun := fun t _ ↦ t
            linear :=
              { toFun := fun t _ ↦ t
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_vadd' := fun _ _ ↦ rfl }
        refine ⟨{pa, pc, pb}, ?_⟩
        have himg_eq : φ₁ '' ({a, c, b} : Set DyadicRat) =
            ({pa, pc, pb} : Set (Fin n → DyadicRat)) := by
          ext y
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, φ₁,
            AffineMap.coe_mk]
          constructor
          · rintro ⟨t, rfl | rfl | rfl, rfl⟩ <;> simp [pa, pc, pb]
          · rintro (rfl | rfl | rfl)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨c, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨b, Or.inr (Or.inr rfl), rfl⟩
        have himg_cl : (dyadicClosure (φ₁ '' ({a, c, b} : Set DyadicRat)) :
              Set (Fin n → DyadicRat)) =
            φ₁ '' (dyadicClosure ({a, c, b} : Set DyadicRat) : Set DyadicRat) := by
          apply Set.Subset.antisymm
          · intro y hy
            refine dyadicClosure_induction (S := φ₁ '' ({a, c, b} : Set DyadicRat))
              (p := fun z ↦ z ∈ φ₁ '' (dyadicClosure ({a, c, b} : Set DyadicRat) :
                Set DyadicRat))
              (fun z ⟨t, ht, htz⟩ ↦ ⟨t, subset_dyadicClosure _ ht, htz⟩)
              (fun x₁ x₂ ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩ ↦ ⟨dyadicMid u v,
                (dyadicClosure _).mid_mem hu hv, by
                  rw [affineMap_dyadicMid φ₁, hux, hvx]⟩) hy
          · rintro _ ⟨t, ht, rfl⟩
            refine dyadicClosure_induction (S := ({a, c, b} : Set DyadicRat))
              (p := fun z ↦ φ₁ z ∈ dyadicClosure (φ₁ '' ({a, c, b} : Set DyadicRat)))
              (fun z hz ↦ subset_dyadicClosure _ ⟨z, hz, rfl⟩)
              (fun x₁ x₂ hx₁ hx₂ ↦ by
                rw [affineMap_dyadicMid φ₁]
                exact (dyadicClosure _).mid_mem hx₁ hx₂) ht
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, ← himg_eq,
          himg_cl, h3gen, hP_eq_I]
        rfl
      · have hn : 0 < n := by omega
        obtain ⟨p₀, hp₀⟩ := hP.1
        have hrcP_ne : (realConvHull P).Nonempty :=
          ⟨dyadicToRealVec n p₀, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩⟩
        obtain ⟨q₀, hq₀int⟩ := hrcP_ne.intrinsicInterior (convex_convexHull ℝ _)
        have hPspan : affineSpan ℝ (realConvHull P) = ⊤ := by
          rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
            (Fin n → ℝ) hrcP_ne, ← direction_affineSpan, realConvHull_def,
            affineSpan_convexHull, direction_affineSpan]
          apply Submodule.eq_top_of_finrank_eq
          rw [← dyadicDim_def, hPdim, Module.finrank_fin_fun]
        have hnhds : ∀ᶠ y : Fin n → ℝ in nhds q₀, y ∈ realConvHull P := by
          rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hq₀int
          filter_upwards [hq₀int.2] with y hy
          exact hy (hPspan ▸ trivial)
        obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hnhds
        obtain ⟨A₀, hA₀P, hA₀dist⟩ := exists_mem_dyadicGroupoid_near_convexHull
          (W := hP.toDyadicGroupoid) (intrinsicInterior_subset hq₀int) hεpos
        have hA₀int : A₀ ∈ dyadicInterior P := by
          rw [mem_dyadicInterior_iff,
            mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hPspan]
          refine ⟨subset_affineSpan DyadicRat P hA₀P, ?_⟩
          obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hA₀dist)
          exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ, hδpos,
            fun y hy ↦ hεball (hδball hy)⟩)
        obtain ⟨m₀, hm₀⟩ := exists_geometric_subsimplex_of_mem_interior hn hP.2.1 hPdim hA₀int
        obtain ⟨hKind, hKgeom, hKP⟩ := hm₀ m₀ le_rfl
        let verts : Fin (n + 1) → Fin n → DyadicRat :=
          fun j ↦ A₀ + dyadicHalf ^ m₀ • stdDyadicSimplexVerts n j
        let K : Set (Fin n → DyadicRat) := (dyadicClosure (Set.range verts) : Set _)
        have hKdp : IsDyadicPolytope K := by
          refine ⟨⟨verts 0, subset_dyadicClosure _ ⟨0, rfl⟩⟩, hKgeom, ?_⟩
          refine ⟨Finset.univ.image verts, fun x hx ↦ ?_, ?_⟩
          · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
            exact subset_dyadicClosure _ hx
          · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
              realConvHull_dyadicClosure, realConvHull_def]
        have hKdim : dyadicDim K = n := by
          rw [dyadicDim_dyadicClosure, dyadicDim_def]
          have himg : dyadicToRealVec n '' Set.range verts =
              Set.range (fun j ↦ dyadicToRealVec n (verts j)) := by
            ext y; simp
          rw [himg]
          have hindR : AffineIndependent ℝ (fun j ↦ dyadicToRealVec n (verts j)) :=
            (affineIndependent_dyadicToRealVec_iff verts).mpr hKind
          simpa using hindR.finrank_vectorSpan (Fintype.card_fin (n + 1))
        let Facets : Finset (Set (Fin n → ℝ)) :=
          hP.isPolytope_realConvHull.finite_faces.toFinset.filter
            (fun F ↦ Convex.IsFacet (realConvHull P) F)
        have hfacet_gen : ∀ F ∈ Facets,
            ∃ S_F : Finset (Fin n → DyadicRat),
              (dyadicClosure (S_F : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) =
                (dyadicToRealVec n) ⁻¹' F := by
          intro F hFmem
          have hF : Convex.IsFacet (realConvHull P) F := (Finset.mem_filter.mp hFmem).2
          have hFverts : F.extremePoints ℝ ⊆ Set.range (dyadicToRealVec n) := by
            intro y hy
            rw [hF.1.extremePoints_eq] at hy
            obtain ⟨x, _, rfl⟩ := hP.extremePoints_subset_dyadic hy.1
            exact ⟨x, rfl⟩
          obtain ⟨hWdp, hWrc⟩ := isDyadicPolytope_of_realPolytope hF.2.1
            (hP.isPolytope_realConvHull.of_isFace hF.1) hFverts
          obtain ⟨d, f, Q, _, hf_inj, hfQ, hQdp, hQdim⟩ :=
            isDyadicPolytope_pullback_affine hWdp
          have hQ_aff_dim : Convex.affineDim (realConvHull P) = n := by
            rw [Convex.affineDim_def, show vectorSpan ℝ (realConvHull P) = ⊤ from by
              rw [← direction_affineSpan, hPspan]; simp, finrank_top, Module.finrank_fin_fun]
          have hFdim : Convex.affineDim F + 1 = n := hF.2.2.2.trans hQ_aff_dim
          have hWdim : dyadicDim ((dyadicToRealVec n) ⁻¹' F) = n - 1 := by
            rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull,
              ← realConvHull_def, hWrc, direction_affineSpan, ← Convex.affineDim_def]
            omega
          have hd_lt : d < n := by omega
          obtain ⟨SQ, hSQ⟩ := ih d hd_lt Q hQdp hQdim
          refine ⟨SQ.image f, ?_⟩
          rw [Finset.coe_image, image_dyadicClosure_of_affineMap, hSQ, hfQ]
        choose gen hgen using hfacet_gen
        let S_all : Finset (Fin n → DyadicRat) :=
          (Finset.univ.image verts) ∪
            (Facets.attach.biUnion fun F ↦ gen F.1 F.2)
        refine ⟨S_all, Set.Subset.antisymm ?_ ?_⟩
        · intro x hx
          refine dyadicClosure_induction (S := (S_all : Set (Fin n → DyadicRat)))
            (p := fun z ↦ z ∈ P) ?_ (fun a b ha hb ↦ hP.2.1.mid_mem ha hb) hx
          intro z hz
          rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hz
          rcases hz with ⟨j, _, rfl⟩ | hzF
          · exact hKP (subset_dyadicClosure _ ⟨j, rfl⟩)
          · rw [Finset.mem_coe, Finset.mem_biUnion] at hzF
            obtain ⟨⟨F, hFmem⟩, _, hzgen⟩ := hzF
            have hzW : z ∈ (dyadicToRealVec n) ⁻¹' F := by
              rw [← hgen F hFmem]
              exact subset_dyadicClosure _ hzgen
            have hF : Convex.IsFacet (realConvHull P) F := (Finset.mem_filter.mp hFmem).2
            rw [hP.2.1, mem_dyadicConvHull_iff]
            exact hF.1.subset hzW
        · intro x hxP
          by_cases hxint : x ∈ dyadicInterior P
          · obtain ⟨F, hF, B, hBF, C, hCint, hseg⟩ :=
              exists_mem_facet_and_interior_between hn hP hPdim hKdp hKdim hKP hxint
            obtain ⟨D, hDK, hx_cl⟩ := dyadicClosure_collinear_mem_of_unit_step hKgeom hseg hCint
              (by
                obtain ⟨v, hv⟩ := hKdp.1
                have hrcK_ne : (realConvHull K).Nonempty :=
                  ⟨dyadicToRealVec n v, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
                rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
                  (Fin n → ℝ) (Fin n → ℝ) hrcK_ne, ← direction_affineSpan, realConvHull_def,
                  affineSpan_convexHull, direction_affineSpan]
                apply Submodule.eq_top_of_finrank_eq
                rw [← dyadicDim_def, hKdim, Module.finrank_fin_fun])
            have hFmem : F ∈ Facets := Finset.mem_filter.mpr
              ⟨hP.isPolytope_realConvHull.finite_faces.mem_toFinset.mpr hF.1, hF⟩
            have hB_cl : B ∈ dyadicClosure (S_all : Set (Fin n → DyadicRat)) := by
              have hBW : B ∈ (dyadicClosure (gen F hFmem : Set (Fin n → DyadicRat)) :
                  Set (Fin n → DyadicRat)) := (hgen F hFmem).symm ▸ hBF
              refine (dyadicClosure_mono ?_) hBW
              intro y hy
              exact Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨⟨F, hFmem⟩, Finset.mem_attach _ _, hy⟩))
            have hK_sub : K ⊆ (dyadicClosure (S_all : Set (Fin n → DyadicRat)) :
                Set (Fin n → DyadicRat)) := by
              change (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ⊆ _
              refine dyadicClosure_mono ?_
              rintro y ⟨j, rfl⟩
              exact Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            have hD_cl : D ∈ dyadicClosure (S_all : Set (Fin n → DyadicRat)) := hK_sub hDK
            have hC_cl : C ∈ dyadicClosure (S_all : Set (Fin n → DyadicRat)) :=
              hK_sub (dyadicInterior_subset_of_isGeometric hKgeom hCint)
            refine (dyadicClosure_le.mpr ?_) hx_cl
            rintro y (rfl | rfl | rfl)
            · exact hB_cl
            · exact hD_cl
            · exact hC_cl
          · have hnot_intR : dyadicToRealVec n x ∉ intrinsicInterior ℝ (realConvHull P) := by
              intro hmem
              exact hxint ((mem_dyadicInterior_iff).mpr ⟨subset_affineSpan DyadicRat P hxP, hmem⟩)
            have hrxP : dyadicToRealVec n x ∈ realConvHull P :=
              subset_convexHull ℝ _ ⟨x, hxP, rfl⟩
            have hM_ne : Convex.minimalFace (realConvHull P) (dyadicToRealVec n x) ≠
                realConvHull P := by
              intro heq
              have h1 : dyadicToRealVec n x ∈
                  intrinsicInterior ℝ (Convex.minimalFace (realConvHull P) (dyadicToRealVec n x)) :=
                (Convex.eq_minimalFace_iff_mem_intrinsicInterior
                  hP.isPolytope_realConvHull
                  (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP) hrxP).mp rfl
              rw [heq] at h1
              exact hnot_intR h1
            obtain ⟨F, hF, hMF⟩ := Convex.exists_isFacet_superset hP.isPolytope_realConvHull
              (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP)
              (Convex.minimalFace_nonempty (realConvHull P) (dyadicToRealVec n x)) hM_ne
            have hxF : dyadicToRealVec n x ∈ F :=
              hMF (Convex.mem_minimalFace (realConvHull P) (dyadicToRealVec n x))
            have hFmem : F ∈ Facets := Finset.mem_filter.mpr
              ⟨hP.isPolytope_realConvHull.finite_faces.mem_toFinset.mpr hF.1, hF⟩
            have hxW : x ∈ (dyadicClosure (gen F hFmem : Set (Fin n → DyadicRat)) :
                Set (Fin n → DyadicRat)) := (hgen F hFmem).symm ▸ hxF
            refine (dyadicClosure_mono ?_) hxW
            intro y hy
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨F, hFmem⟩, Finset.mem_attach _ _, hy⟩))

/-- **Theorem 3.4 (`P:fingen`)**: Every dyadic polytope $P \subseteq \mathbb{D}^p$ is finitely
generated as a `DyadicGroupoid`. -/
theorem IsDyadicPolytope.finite_generating {p : ℕ} {P : Set (Fin p → DyadicRat)}
    (hP : IsDyadicPolytope P) :
    ∃ S : Finset (Fin p → DyadicRat),
      (dyadicClosure (S : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) = P := by
  obtain ⟨d, f, Q, _, _, hfQ, hQdp, hQdim⟩ := isDyadicPolytope_pullback_affine hP
  obtain ⟨SQ, hSQ⟩ := isDyadicPolytope_finite_generating_fullDim d Q hQdp hQdim
  refine ⟨SQ.image f, ?_⟩
  rw [Finset.coe_image, image_dyadicClosure_of_affineMap, hSQ, hfQ]

end Papers.arxiv_2403_17028
