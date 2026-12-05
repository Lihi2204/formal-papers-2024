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

public import Papers.arxiv_2403_17028.PolytopeGen

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Relative Interiors of Arbitrary Dyadic Subgroupoids

This file establishes the fundamental interior inclusion theorem needed for dyadic semipolytopes
and walls (`arXiv:2403.17028v1`, Section 4):

- `dyadicDim_eq_of_dyadicAffineHull_top`: any subset of $\mathbb{D}^d$ whose affine
  $\mathbb{D}$-hull is $\top$ has dyadic dimension $d$.
- `dyadicGroupoid_exists_cube_of_dyadicAffineHull_top`: any `DyadicGroupoid` $H \le \mathbb{D}^d$
  ($d > 0$) whose affine $\mathbb{D}$-hull is $\mathbb{D}^d$ contains a full-dimensional dyadic
  cube centered at an interior point $c_0 \in H$.
- `dyadicInterior_subset_of_dyadicGroupoid`: every `DyadicGroupoid` $G \le \mathbb{D}^p$ contains
  its own relative interior $\mathrm{int}(G)$.
- `exists_dyadicInterior_simplex`: every positive-dimensional full-dimensional dyadic polytope
  contains a full-dimensional geometric dyadic simplex inside its relative interior.

## Main declarations

- `dyadicDim_eq_of_dyadicAffineHull_top`
- `dyadicGroupoid_exists_cube_of_dyadicAffineHull_top`
- `dyadicInterior_subset_of_dyadicGroupoid`
- `exists_dyadicInterior_simplex`

## Source correspondence

Supporting relative-interior infrastructure for Section 4 (`P:wallsepol`, `L:fingenalg`) of
K. Matczak, A. Mućka, and A. B. Romanowska, *Finitely generated dyadic convex sets*
(`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

private theorem dyadicHalf_nonneg : (0 : DyadicRat) ≤ dyadicHalf :=
  dyadicToReal_le_iff.mp (by rw [map_zero, dyadicToReal_dyadicHalf]; norm_num)

private theorem dyadicHalf_le_one : dyadicHalf ≤ (1 : DyadicRat) :=
  dyadicToReal_le_iff.mp (by rw [map_one, dyadicToReal_dyadicHalf]; norm_num)

private theorem center_mem_stdDyadicSimplex (d : ℕ) :
    (fun _ : Fin d ↦ dyadicHalf ^ (d + 1)) ∈ stdDyadicSimplex d := by
  rw [mem_stdDyadicSimplex_iff]
  refine ⟨fun _ ↦ pow_nonneg dyadicHalf_nonneg _, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← dyadicToReal_le_iff, map_mul, map_natCast, map_pow, dyadicToReal_dyadicHalf, map_one]
  have hle : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
  have hpow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by ring
  linarith

private theorem affineSpan_realConvHull_stdDyadicSimplex_eq_top (d : ℕ) :
    affineSpan ℝ (realConvHull (stdDyadicSimplex d : Set (Fin d → DyadicRat))) = ⊤ := by
  have hne : (realConvHull (stdDyadicSimplex d : Set (Fin d → DyadicRat))).Nonempty :=
    ⟨dyadicToRealVec d 0, subset_convexHull ℝ _ ⟨0, subset_dyadicClosure _ ⟨0, rfl⟩, rfl⟩⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin d → ℝ)
    (Fin d → ℝ) hne, ← direction_affineSpan, realConvHull_def,
    affineSpan_convexHull, direction_affineSpan, eq_top_iff]
  intro v _
  have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  have h0 : (0 : Fin d → DyadicRat) ∈ stdDyadicSimplex d := subset_dyadicClosure _ ⟨0, rfl⟩
  have hj : Pi.single j (1 : DyadicRat) ∈ stdDyadicSimplex d :=
    subset_dyadicClosure _ ⟨j.succ, (stdDyadicSimplexVerts_succ d j).symm⟩
  have hsing : Pi.single j (1 : ℝ) = dyadicToRealVec d (Pi.single j 1) - dyadicToRealVec d 0 := by
    ext i; by_cases hij : i = j <;> simp [hij]
  rw [hsing]
  exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hj) (Set.mem_image_of_mem _ h0)

/-- Any subset of $\mathbb{D}^d$ whose affine $\mathbb{D}$-hull is $\top$ has full real
dyadic dimension $d$. -/
theorem dyadicDim_eq_of_dyadicAffineHull_top {d : ℕ} (S : Set (Fin d → DyadicRat))
    (hStop : dyadicAffineHull S = ⊤) : dyadicDim S = d := by
  classical
  have hSne : S.Nonempty := by
    by_contra hem
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp hem
    have hbot : dyadicAffineHull (∅ : Set (Fin d → DyadicRat)) = ⊥ := by simp
    rw [hbot] at hStop
    exact bot_ne_top hStop
  rw [dyadicDim_def]
  apply le_antisymm
  · exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  · have hsp : vectorSpan ℝ (dyadicToRealVec d '' S) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨h₀, hh₀⟩ := hSne
      have hj_aff : h₀ + Pi.single j (1 : DyadicRat) ∈ dyadicAffineHull S := by
        rw [hStop]; exact AffineSubspace.mem_top _ _ _
      have hsub_dir : (h₀ + Pi.single j (1 : DyadicRat)) -ᵥ h₀ ∈
          (dyadicAffineHull S).direction :=
        AffineSubspace.vsub_mem_direction hj_aff (subset_affineSpan DyadicRat _ hh₀)
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub_dir
      change Pi.single j (1 : DyadicRat) ∈ (affineSpan DyadicRat S).direction at hsub_dir
      rw [direction_affineSpan, vectorSpan_def, Submodule.mem_span_set] at hsub_dir
      obtain ⟨c, hc_supp, hcsum⟩ := hsub_dir
      have hpair : ∀ w ∈ c.support, ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ - p₂ = w := by
        intro w hw
        obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hc_supp hw
        exact ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      choose p₁ hp₁ p₂ hp₂ hp_eq using hpair
      have hreal : Pi.single j (1 : ℝ) =
          ∑ w ∈ c.support.attach, dyadicToReal (c w.1) •
            (dyadicToRealVec d (p₁ w.1 w.2) - dyadicToRealVec d (p₂ w.1 w.2)) := by
        have hD : (∑ w ∈ c.support.attach, c w.1 • (p₁ w.1 w.2 - p₂ w.1 w.2)) =
            Pi.single j (1 : DyadicRat) := by
          have heq1 : (∑ w ∈ c.support.attach, c w.1 • (p₁ w.1 w.2 - p₂ w.1 w.2)) =
              ∑ w ∈ c.support.attach, c w.1 • w.1 :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hp_eq w.1 w.2]
          rw [heq1, Finset.sum_attach c.support (fun w ↦ c w • w)]
          rw [Finsupp.sum] at hcsum
          exact hcsum
        ext k
        have hk := congrFun hD k
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          dyadicToRealVec_apply] at hk ⊢
        have hcast : dyadicToReal ((Pi.single j (1 : DyadicRat) : Fin d → DyadicRat) k) =
            ∑ w ∈ c.support.attach, dyadicToReal (c w.1) *
              (dyadicToReal (p₁ w.1 w.2 k) - dyadicToReal (p₂ w.1 w.2 k)) := by
          rw [← hk, map_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_mul, map_sub]
        rw [← hcast]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
      rw [hreal]
      refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ ?_
      exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ (hp₁ w.1 w.2))
        (Set.mem_image_of_mem _ (hp₂ w.1 w.2))
    rw [hsp, finrank_top, Module.finrank_fin_fun]

/-- If `H` is a `DyadicGroupoid` in `Fin d → DyadicRat` (`0 < d`) whose affine `DyadicRat`-hull
is all of `Fin d → DyadicRat`, then `H` contains an entire full-dimensional dyadic cube centered
at some point `c₀ ∈ H`. -/
theorem dyadicGroupoid_exists_cube_of_dyadicAffineHull_top {d : ℕ} (hd : 0 < d)
    (H : DyadicGroupoid (Fin d → DyadicRat))
    (hHtop : dyadicAffineHull (H : Set (Fin d → DyadicRat)) = ⊤) :
    ∃ (c₀ : Fin d → DyadicRat) (K : ℕ), c₀ ∈ H ∧
      ∀ y : Fin d → DyadicRat,
        (∀ j : Fin d, |dyadicToReal (y j - c₀ j)| ≤ (1 / 2 : ℝ) ^ K) → y ∈ H := by
  classical
  have hHne : (H : Set (Fin d → DyadicRat)).Nonempty := by
    by_contra hem
    have hem' : (H : Set (Fin d → DyadicRat)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
    have hbot : dyadicAffineHull (∅ : Set (Fin d → DyadicRat)) = ⊥ := by simp
    rw [hem', hbot] at hHtop
    exact bot_ne_top hHtop
  have hHdim : dyadicDim (H : Set (Fin d → DyadicRat)) = d :=
    dyadicDim_eq_of_dyadicAffineHull_top (H : Set (Fin d → DyadicRat)) hHtop
  obtain ⟨x, hx_ind, hx_sub, hx_img⟩ := exists_subsimplex_of_dyadicDim_eq hd H hHdim
  let T := algebraicSimplexMap x
  have hT_inj : Function.Injective T := algebraicSimplexMap_injective hx_ind
  have hT_lin_inj : Function.Injective T.linear := by
    intro u₁ u₂ hu
    have h1 := T.linear_apply_vsub u₁ u₂
    rw [vsub_eq_sub, map_sub, hu, sub_self, vsub_eq_sub] at h1
    exact hT_inj (sub_eq_zero.mp h1.symm)
  let c_std : Fin d → DyadicRat := fun _ ↦ dyadicHalf ^ (d + 1)
  have hc_std_mem : c_std ∈ stdDyadicSimplex d := center_mem_stdDyadicSimplex d
  let c₀ : Fin d → DyadicRat := T c_std
  have hc₀_H : c₀ ∈ H := hx_sub (hx_img ▸ ⟨c_std, hc_std_mem, rfl⟩)
  let gQ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun v i ↦ ∑ j : Fin d, v j * (T.linear (Pi.single j 1) i : ℚ)
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hgQ_inj : Function.Injective gQ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let N : ℕ := Finset.univ.prod (fun j : Fin d ↦ (v j).den)
    have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ (v j).pos
    let n_den : Fin d → ℕ := fun j ↦ N / (v j).den
    let w : Fin d → DyadicRat := fun j ↦
      (((v j).num * ((n_den j : ℕ) : ℤ) : ℤ) : DyadicRat)
    have hw_eq : ∀ j : Fin d, (w j : ℚ) = (N : ℚ) * v j := fun j ↦ by
      have hdvd : (v j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden_pos : (0 : ℚ) < ((v j).den : ℚ) := by exact_mod_cast (v j).pos
      have hN_eq : (N : ℚ) = ((v j).den : ℚ) * (n_den j : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hwj : (w j : ℚ) = ((v j).num : ℚ) * (n_den j : ℚ) := by
        change (((v j).num * ((n_den j : ℕ) : ℤ) : ℤ) : ℚ) =
          ((v j).num : ℚ) * (n_den j : ℚ)
        push_cast; rfl
      have hq_mul : ((v j).num : ℚ) = v j * ((v j).den : ℚ) :=
        (div_eq_iff hden_pos.ne').mp (Rat.num_div_den (v j))
      rw [hwj, hq_mul, hN_eq]
      ring
    have hfl_w : T.linear w = 0 := by
      ext i
      have hfw : T.linear w = ∑ j : Fin d, w j • T.linear (Pi.single j 1) := by
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : DyadicRat) := by
          ext k; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
      rw [hfw]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change ((∑ j : Fin d, w j * T.linear (Pi.single j 1) i : DyadicRat) : ℚ) =
        ((0 : DyadicRat) : ℚ)
      have hsum_q : ((∑ j : Fin d, w j * T.linear (Pi.single j 1) i : DyadicRat) : ℚ) =
          (N : ℚ) * gQ v i := by
        push_cast
        simp only [gQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hw_eq j, mul_assoc]
      rw [hsum_q, congrFun hv i, Pi.zero_apply, mul_zero]
      rfl
    have hw0 : w = 0 := hT_lin_inj (by simpa using hfl_w)
    ext j
    have h0 := congrArg (fun d₀ : DyadicRat ↦ (d₀ : ℚ)) (congrFun hw0 j)
    change (w j : ℚ) = ((0 : DyadicRat) : ℚ) at h0
    rw [hw_eq j, show ((0 : DyadicRat) : ℚ) = 0 from rfl] at h0
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hN0
  have hgQ_bij : Function.Bijective gQ :=
    ⟨hgQ_inj, LinearMap.injective_iff_surjective.mp hgQ_inj⟩
  let rQ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := (LinearEquiv.ofBijective gQ hgQ_bij).symm.toLinearMap
  have hgrQ : ∀ z : Fin d → ℚ, gQ (rQ z) = z := fun z ↦
    (LinearEquiv.ofBijective gQ hgQ_bij).apply_symm_apply z
  let M : ℕ := Finset.univ.prod fun i : Fin d ↦ Finset.univ.prod fun j : Fin d ↦
    (rQ (Pi.single i 1) j).den
  have hM_pos : 0 < M := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
    (rQ _ _).pos
  let k_den : Fin d → Fin d → ℕ := fun i j ↦ M / (rQ (Pi.single i 1) j).den
  let L_inv_int : (Fin d → DyadicRat) →ₗ[DyadicRat] (Fin d → DyadicRat) :=
    { toFun := fun z j ↦ ∑ i : Fin d, z i *
        (((rQ (Pi.single i 1) j).num * ((k_den i j : ℕ) : ℤ) : ℤ) : DyadicRat)
      map_add' := fun u v ↦ by
        funext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r z ↦ by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hL_inv_eq : ∀ z : Fin d → DyadicRat, T.linear (L_inv_int z) = (M : DyadicRat) • z := by
    intro z
    funext k
    apply Subtype.ext
    have h1 : T.linear (L_inv_int z) = ∑ j : Fin d, (L_inv_int z j) • T.linear (Pi.single j 1) := by
      have hsum : L_inv_int z = ∑ j : Fin d, (L_inv_int z j) • Pi.single j (1 : DyadicRat) := by
        funext l; simp [Pi.single_apply]
      conv_lhs => rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ((∑ j : Fin d, L_inv_int z j * T.linear (Pi.single j 1) k : DyadicRat) : ℚ) =
      ((M : DyadicRat) : ℚ) * (z k : ℚ)
    have hcoeff : ∀ i j : Fin d,
        ((rQ (Pi.single i 1) j).num : ℚ) * (k_den i j : ℚ) =
          (M : ℚ) * (rQ (Pi.single i 1) j) := fun i j ↦ by
      have h1_dvd : (rQ (Pi.single i 1) j).den ∣
          Finset.univ.prod (fun j' : Fin d ↦ (rQ (Pi.single i 1) j').den) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h2_dvd : Finset.univ.prod (fun j' : Fin d ↦ (rQ (Pi.single i 1) j').den) ∣ M :=
        Finset.dvd_prod_of_mem (fun i' : Fin d ↦
          Finset.univ.prod (fun j' : Fin d ↦ (rQ (Pi.single i' 1) j').den)) (Finset.mem_univ i)
      have hdvd : (rQ (Pi.single i 1) j).den ∣ M := dvd_trans h1_dvd h2_dvd
      have hden_pos : (0 : ℚ) < ((rQ (Pi.single i 1) j).den : ℚ) := by
        exact_mod_cast (rQ (Pi.single i 1) j).pos
      have hM_eq : (M : ℚ) = ((rQ (Pi.single i 1) j).den : ℚ) * (k_den i j : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hq_mul : ((rQ (Pi.single i 1) j).num : ℚ) =
          (rQ (Pi.single i 1) j) * ((rQ (Pi.single i 1) j).den : ℚ) :=
        (div_eq_iff hden_pos.ne').mp (Rat.num_div_den _)
      rw [hq_mul, hM_eq]
      ring
    have hL_q : ∀ j : Fin d, (L_inv_int z j : ℚ) =
        (M : ℚ) * ∑ i : Fin d, (z i : ℚ) * rQ (Pi.single i 1) j := fun j ↦ by
      change ((∑ i : Fin d, z i * (((rQ (Pi.single i 1) j).num *
        ((k_den i j : ℕ) : ℤ) : ℤ) : DyadicRat) : DyadicRat) : ℚ) = _
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff i j]; ring
    push_cast
    simp_rw [hL_q]
    calc ∑ j : Fin d, ((M : ℚ) * ∑ i : Fin d, (z i : ℚ) * rQ (Pi.single i 1) j) *
            (T.linear (Pi.single j 1) k : ℚ)
        = (M : ℚ) * ∑ i : Fin d, (z i : ℚ) *
            (∑ j : Fin d, rQ (Pi.single i 1) j * (T.linear (Pi.single j 1) k : ℚ)) := by
          simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = (M : ℚ) * ∑ i : Fin d, (z i : ℚ) * (Pi.single i (1 : ℚ) : Fin d → ℚ) k := by
          refine congrArg ((M : ℚ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          have hg := congrFun (hgrQ (Pi.single i 1)) k
          exact congrArg ((z i : ℚ) * ·) (by simpa [gQ] using hg)
      _ = ((M : DyadicRat) : ℚ) * (z k : ℚ) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
          · simp
  let C_mat : ℝ := 1 + ∑ j : Fin d, ∑ i : Fin d,
    |((rQ (Pi.single i 1) j).num * ((k_den i j : ℕ) : ℤ) : ℝ)|
  have hC_mat_pos : 0 < C_mat := by positivity
  obtain ⟨m_b, hm_b⟩ := exists_nat_one_div_lt
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 2) / C_mat by positivity)
  have hL_small : ∀ z : Fin d → DyadicRat,
      (∀ i : Fin d, |dyadicToReal (z i)| ≤ (1 / 2 : ℝ) ^ (m_b + 1)) →
      c₀ + (M : DyadicRat) • z ∈ H := by
    intro z hz
    have hstd : c_std + L_inv_int z ∈ stdDyadicSimplex d := by
      rw [mem_stdDyadicSimplex_iff]
      have hbd : ∀ j : Fin d, |dyadicToReal (L_inv_int z j)| ≤ (1 / 2 : ℝ) ^ (d + 2) := by
        intro j
        have hsum_bd : |dyadicToReal (L_inv_int z j)| ≤
            ((1 / 2 : ℝ) ^ (m_b + 1)) * C_mat := by
          have heq_real : dyadicToReal (L_inv_int z j) = ∑ x : Fin d, dyadicToReal (z x) *
              ((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ) := by
            simp only [L_inv_int, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_intCast]
            push_cast; rfl
          rw [heq_real]
          calc |∑ x : Fin d, dyadicToReal (z x) *
                ((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ)|
              ≤ ∑ x : Fin d, |dyadicToReal (z x)| *
                  |((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
            _ ≤ ∑ x : Fin d, ((1 / 2 : ℝ) ^ (m_b + 1)) *
                  |((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
            _ = ((1 / 2 : ℝ) ^ (m_b + 1)) * ∑ x : Fin d,
                  |((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ)| := by
                rw [← Finset.mul_sum]
            _ ≤ ((1 / 2 : ℝ) ^ (m_b + 1)) * C_mat := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hle_sum :
                    (∑ x : Fin d, |((rQ (Pi.single x 1) j).num * ((k_den x j : ℕ) : ℤ) : ℝ)|) ≤
                    ∑ j' : Fin d, ∑ x : Fin d,
                      |((rQ (Pi.single x 1) j').num * ((k_den x j' : ℕ) : ℤ) : ℝ)| :=
                  Finset.single_le_sum (f := fun j' : Fin d ↦ ∑ x : Fin d,
                    |((rQ (Pi.single x 1) j').num * ((k_den x j' : ℕ) : ℤ) : ℝ)|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
                linarith
        have hpow_le : (1 / 2 : ℝ) ^ (m_b + 1) ≤ 1 / ((m_b : ℝ) + 1) := by
          have h1 : (m_b : ℝ) + 1 ≤ (2 : ℝ) ^ (m_b + 1) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := m_b + 1)).le
          have hinv : (1 / 2 : ℝ) ^ (m_b + 1) = (2 ^ (m_b + 1) : ℝ)⁻¹ := by
            rw [one_div, inv_pow]
          rw [hinv]
          simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
        have h2 : ((1 / 2 : ℝ) ^ (m_b + 1)) * C_mat < (1 / 2 : ℝ) ^ (d + 2) := by
          calc ((1 / 2 : ℝ) ^ (m_b + 1)) * C_mat
              ≤ (1 / ((m_b : ℝ) + 1)) * C_mat :=
                mul_le_mul_of_nonneg_right hpow_le hC_mat_pos.le
            _ < ((1 / 2 : ℝ) ^ (d + 2) / C_mat) * C_mat :=
                mul_lt_mul_of_pos_right hm_b hC_mat_pos
            _ = (1 / 2 : ℝ) ^ (d + 2) := div_mul_cancel₀ _ hC_mat_pos.ne'
        exact hsum_bd.trans h2.le
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [← dyadicToReal_le_iff, map_zero, Pi.add_apply, map_add]
        have hcj : dyadicToReal (c_std j) = (1 / 2 : ℝ) ^ (d + 1) := by
          simp [c_std]
        have hle := (abs_le.mp (hbd j)).1
        have hpow : (1 / 2 : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
          have : (1 / 2 : ℝ) ^ (d + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d + 1) := by ring
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 1) by positivity]
        linarith
      · rw [← dyadicToReal_le_iff, map_sum, map_one]
        have hterm : ∀ j : Fin d, dyadicToReal ((c_std + L_inv_int z) j) ≤
            (1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 2) := fun j ↦ by
          rw [Pi.add_apply, map_add]
          have hcj : dyadicToReal (c_std j) = (1 / 2 : ℝ) ^ (d + 1) := by
            simp [c_std]
          linarith [(abs_le.mp (hbd j)).2]
        calc ∑ j : Fin d, dyadicToReal ((c_std + L_inv_int z) j)
            ≤ ∑ _j : Fin d, ((1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 2)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (d : ℝ) * ((1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 2)) := by
              gcongr; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
          _ = 1 / 2 + 1 / 4 := by
              have hinv : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ (d + 1) + (1 / 2 : ℝ) ^ (d + 2))
                  = ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) * (1 / 2 + 1 / 4) := by
                    rw [pow_succ, pow_add]; ring
                _ = 1 / 2 + 1 / 4 := by rw [hinv, one_mul]
          _ ≤ 1 := by norm_num
    have hTeq : T (c_std + L_inv_int z) = c₀ + (M : DyadicRat) • z := by
      have hv := T.map_vadd c_std (L_inv_int z)
      simp only [vadd_eq_add] at hv
      rw [add_comm c_std, hv, add_comm, hL_inv_eq]
    rw [← hTeq]
    exact hx_sub (hx_img ▸ ⟨c_std + L_inv_int z, hstd, rfl⟩)
  have hneg_ray : ∀ w ∈ H, ∃ r : ℕ, c₀ - dyadicHalf ^ r • (w - c₀) ∈ H := by
    intro w hw
    let B_w : ℝ := 1 + ∑ i : Fin d, |dyadicToReal (w i - c₀ i)|
    have hB_pos : 0 < B_w := by positivity
    obtain ⟨r₀, hr₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (1 / 2 : ℝ) ^ (m_b + 1) / B_w by
      positivity)
    have hpow_lt : (1 / 2 : ℝ) ^ (r₀ + 1) < (1 / 2 : ℝ) ^ (m_b + 1) / B_w := by
      have h1 : (r₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (r₀ + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := r₀ + 1)).le
      have h2 : (1 / 2 : ℝ) ^ (r₀ + 1) ≤ 1 / ((r₀ : ℝ) + 1) := by
        have hinv : (1 / 2 : ℝ) ^ (r₀ + 1) = (2 ^ (r₀ + 1) : ℝ)⁻¹ := by
          rw [one_div, inv_pow]
        rw [hinv]
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
      exact lt_of_le_of_lt h2 hr₀
    let z_neg : Fin d → DyadicRat := -(dyadicHalf ^ (r₀ + 1)) • (w - c₀)
    have hz_small : ∀ i : Fin d, |dyadicToReal (z_neg i)| ≤ (1 / 2 : ℝ) ^ (m_b + 1) := fun i ↦ by
      have hi : |dyadicToReal (z_neg i)| =
          (1 / 2 : ℝ) ^ (r₀ + 1) * |dyadicToReal (w i - c₀ i)| := by
        have h_eq : dyadicToReal (z_neg i) =
            -((1 / 2 : ℝ) ^ (r₀ + 1)) * dyadicToReal (w i - c₀ i) := by
          have hz0 : z_neg i = -(dyadicHalf ^ (r₀ + 1)) * (w i - c₀ i) := rfl
          rw [hz0, map_mul, map_neg, map_pow, dyadicToReal_dyadicHalf]
        rw [h_eq, abs_mul, abs_neg, abs_of_pos (by positivity)]
      rw [hi]
      have hwi : |dyadicToReal (w i - c₀ i)| ≤ B_w := by
        have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (dyadicToReal (w j - c₀ j)))
          (Finset.mem_univ i)
        linarith
      exact (calc (1 / 2 : ℝ) ^ (r₀ + 1) * |dyadicToReal (w i - c₀ i)|
          ≤ (1 / 2 : ℝ) ^ (r₀ + 1) * B_w := mul_le_mul_of_nonneg_left hwi (by positivity)
        _ < ((1 / 2 : ℝ) ^ (m_b + 1) / B_w) * B_w := mul_lt_mul_of_pos_right hpow_lt hB_pos
        _ = (1 / 2 : ℝ) ^ (m_b + 1) := div_mul_cancel₀ _ hB_pos.ne').le
    have hA_in : c₀ + (M : DyadicRat) • z_neg ∈ H := hL_small z_neg hz_small
    let w_pos : Fin d → DyadicRat :=
      ((2 ^ (r₀ + 1) - 1 : ℕ) • dyadicHalf ^ (r₀ + 1)) • c₀ +
        dyadicHalf ^ (r₀ + 1) • w
    have hw_pos_in : w_pos ∈ H := by
      let m : Fin 2 → ℕ := ![2 ^ (r₀ + 1) - 1, 1]
      let p : Fin 2 → (Fin d → DyadicRat) := ![c₀, w]
      have hm_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), m i = 2 ^ (r₀ + 1) := by
        rw [Fin.sum_univ_two]
        dsimp [m]
        have hp1 : 1 ≤ 2 ^ (r₀ + 1) := Nat.one_le_two_pow
        omega
      have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 2)), p i ∈ H := fun i _ ↦ by
        fin_cases i <;> [exact hc₀_H; exact hw]
      have hsum := H.sum_div_two_pow_mem Finset.univ (r₀ + 1) m p hm_sum hp_mem
      simpa [w_pos, Fin.sum_univ_two, m, p] using hsum
    have hw_pos_eq : w_pos = c₀ + dyadicHalf ^ (r₀ + 1) • (w - c₀) := by
      funext i
      simp only [w_pos, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul]
      have hp1 : 1 ≤ 2 ^ (r₀ + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hinv : (2 : DyadicRat) ^ (r₀ + 1) * dyadicHalf ^ (r₀ + 1) = 1 := by
        rw [← mul_pow, two_mul_dyadicHalf, one_pow]
      calc ((2 : DyadicRat) ^ (r₀ + 1) - 1) * dyadicHalf ^ (r₀ + 1) * c₀ i +
              dyadicHalf ^ (r₀ + 1) * w i
          = (2 : DyadicRat) ^ (r₀ + 1) * dyadicHalf ^ (r₀ + 1) * c₀ i +
              dyadicHalf ^ (r₀ + 1) * (w i - c₀ i) := by ring
        _ = c₀ i + dyadicHalf ^ (r₀ + 1) * (w i - c₀ i) := by rw [hinv, one_mul]
    have hM_le : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
    let m3 : Fin 3 → ℕ := ![1, M - 1, 2 ^ M - M]
    let p3 : Fin 3 → (Fin d → DyadicRat) := ![c₀ + (M : DyadicRat) • z_neg, w_pos, c₀]
    have hm3_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), m3 i = 2 ^ M := by
      rw [Fin.sum_univ_three]
      dsimp [m3]
      omega
    have hp3_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p3 i ∈ H := fun i _ ↦ by
      fin_cases i <;> [exact hA_in; exact hw_pos_in; exact hc₀_H]
    have hneg_in := H.sum_div_two_pow_mem Finset.univ M m3 p3 hm3_sum hp3_mem
    refine ⟨M + (r₀ + 1), ?_⟩
    have hneg_eq : ∑ i : Fin 3, ((m3 i : DyadicRat) * dyadicHalf ^ M) • p3 i =
        c₀ - dyadicHalf ^ (M + (r₀ + 1)) • (w - c₀) := by
      rw [Fin.sum_univ_three]
      dsimp [m3, p3]
      simp only [Nat.cast_one, one_mul]
      rw [hw_pos_eq]
      funext i
      simp only [z_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Nat.cast_sub hM_pos, Nat.cast_sub hM_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hinv : (2 : DyadicRat) ^ M * dyadicHalf ^ M = 1 := by
        rw [← mul_pow, two_mul_dyadicHalf, one_pow]
      have hpow_add : dyadicHalf ^ (M + (r₀ + 1)) = dyadicHalf ^ M * dyadicHalf ^ (r₀ + 1) :=
        pow_add _ _ _
      calc dyadicHalf ^ M * (c₀ i + (M : DyadicRat) * (-(dyadicHalf ^ (r₀ + 1)) * (w i - c₀ i))) +
              ((M : DyadicRat) - 1) * dyadicHalf ^ M *
                (c₀ i + dyadicHalf ^ (r₀ + 1) * (w i - c₀ i)) +
              ((2 : DyadicRat) ^ M - (M : DyadicRat)) * dyadicHalf ^ M * c₀ i
          = (2 : DyadicRat) ^ M * dyadicHalf ^ M * c₀ i -
              (dyadicHalf ^ M * dyadicHalf ^ (r₀ + 1)) * (w i - c₀ i) := by ring
        _ = c₀ i - dyadicHalf ^ (M + (r₀ + 1)) * (w i - c₀ i) := by
              rw [hinv, one_mul, hpow_add]
    exact hneg_eq ▸ hneg_in
  have hunit_step : ∀ j : Fin d, ∃ K_j : ℕ,
      c₀ + dyadicHalf ^ K_j • Pi.single j (1 : DyadicRat) ∈ H ∧
      c₀ - dyadicHalf ^ K_j • Pi.single j (1 : DyadicRat) ∈ H := by
    intro j
    have hdir_gen : ∀ s_sign : DyadicRat,
        ∃ K_s : ℕ, c₀ + (s_sign * dyadicHalf ^ K_s) • Pi.single j (1 : DyadicRat) ∈ H := by
      intro s_sign
      have hj_aff : c₀ + s_sign • Pi.single j (1 : DyadicRat) ∈
          dyadicAffineHull (H : Set (Fin d → DyadicRat)) := by
        rw [hHtop]; exact AffineSubspace.mem_top _ _ _
      have hj_dir : s_sign • Pi.single j (1 : DyadicRat) ∈
          (dyadicAffineHull (H : Set (Fin d → DyadicRat))).direction := by
        have hv := AffineSubspace.vsub_mem_direction hj_aff (subset_affineSpan DyadicRat _ hc₀_H)
        simpa [vsub_eq_sub] using hv
      change s_sign • Pi.single j (1 : DyadicRat) ∈
        (affineSpan DyadicRat (H : Set (Fin d → DyadicRat))).direction at hj_dir
      rw [direction_affineSpan, vectorSpan_def, Submodule.mem_span_set] at hj_dir
      obtain ⟨c, hc_supp, hcsum⟩ := hj_dir
      have hpair : ∀ w ∈ c.support, ∃ p₁ ∈ H, ∃ p₂ ∈ H, p₁ - p₂ = w := by
        intro w hw
        obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hc_supp hw
        exact ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      choose p₁ hp₁ p₂ hp₂ hp_eq using hpair
      have hterm : ∀ w : c.support, ∃ (q_pt₁ q_pt₂ : Fin d → DyadicRat) (lam₁ lam₂ : DyadicRat),
          q_pt₁ ∈ H ∧ q_pt₂ ∈ H ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
          lam₁ • (q_pt₁ - c₀) + lam₂ • (q_pt₂ - c₀) = c w.1 • w.1 := by
        intro w
        obtain ⟨r₁, hr₁⟩ := hneg_ray (p₁ w.1 w.2) (hp₁ w.1 w.2)
        obtain ⟨r₂, hr₂⟩ := hneg_ray (p₂ w.1 w.2) (hp₂ w.1 w.2)
        by_cases hcw : 0 ≤ c w.1
        · refine ⟨p₁ w.1 w.2, c₀ - dyadicHalf ^ r₂ • (p₂ w.1 w.2 - c₀), c w.1,
            c w.1 * (2 : DyadicRat) ^ r₂, hp₁ w.1 w.2, hr₂, hcw,
            mul_nonneg hcw (by positivity), ?_⟩
          have hinv2 : (2 : DyadicRat) ^ r₂ * dyadicHalf ^ r₂ = 1 := by
            rw [← mul_pow, two_mul_dyadicHalf, one_pow]
          calc c w.1 • (p₁ w.1 w.2 - c₀) +
                (c w.1 * (2 : DyadicRat) ^ r₂) •
                  (c₀ - dyadicHalf ^ r₂ • (p₂ w.1 w.2 - c₀) - c₀)
              = c w.1 • (p₁ w.1 w.2 - p₂ w.1 w.2) := by
                funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                calc c w.1 * (p₁ w.1 w.2 i - c₀ i) +
                      c w.1 * (2 : DyadicRat) ^ r₂ *
                        (c₀ i - dyadicHalf ^ r₂ * (p₂ w.1 w.2 i - c₀ i) - c₀ i)
                    = c w.1 * (p₁ w.1 w.2 i - c₀ i) -
                        c w.1 * ((2 : DyadicRat) ^ r₂ * dyadicHalf ^ r₂) *
                          (p₂ w.1 w.2 i - c₀ i) := by ring
                  _ = c w.1 * (p₁ w.1 w.2 i - p₂ w.1 w.2 i) := by rw [hinv2, mul_one]; ring
            _ = c w.1 • w.1 := by rw [hp_eq w.1 w.2]
        · have hnegc : 0 ≤ -c w.1 := neg_nonneg.mpr (le_of_not_ge hcw)
          refine ⟨c₀ - dyadicHalf ^ r₁ • (p₁ w.1 w.2 - c₀), p₂ w.1 w.2,
            (-c w.1) * (2 : DyadicRat) ^ r₁, -c w.1, hr₁, hp₂ w.1 w.2,
            mul_nonneg hnegc (by positivity), hnegc, ?_⟩
          have hinv1 : (2 : DyadicRat) ^ r₁ * dyadicHalf ^ r₁ = 1 := by
            rw [← mul_pow, two_mul_dyadicHalf, one_pow]
          calc ((-c w.1) * (2 : DyadicRat) ^ r₁) •
                  (c₀ - dyadicHalf ^ r₁ • (p₁ w.1 w.2 - c₀) - c₀) +
                (-c w.1) • (p₂ w.1 w.2 - c₀)
              = c w.1 • (p₁ w.1 w.2 - p₂ w.1 w.2) := by
                funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                calc (-c w.1) * (2 : DyadicRat) ^ r₁ *
                        (c₀ i - dyadicHalf ^ r₁ * (p₁ w.1 w.2 i - c₀ i) - c₀ i) +
                      (-c w.1) * (p₂ w.1 w.2 i - c₀ i)
                    = (-c w.1) * (p₂ w.1 w.2 i - c₀ i) -
                        (-c w.1) * ((2 : DyadicRat) ^ r₁ * dyadicHalf ^ r₁) *
                          (p₁ w.1 w.2 i - c₀ i) := by ring
                  _ = c w.1 * (p₁ w.1 w.2 i - p₂ w.1 w.2 i) := by rw [hinv1, mul_one]; ring
            _ = c w.1 • w.1 := by rw [hp_eq w.1 w.2]
      choose q₁ q₂ lam₁ lam₂ hq₁ hq₂ hlam₁ hlam₂ hw_eq using hterm
      let sum_lam : DyadicRat := ∑ w ∈ c.support.attach, (lam₁ w + lam₂ w)
      let K_s : ℕ := Nat.ceil (dyadicToReal sum_lam)
      have hKs_le : sum_lam ≤ (2 : DyadicRat) ^ K_s := by
        rw [← dyadicToReal_le_iff, map_pow, map_ofNat]
        have h1 : dyadicToReal sum_lam ≤ (K_s : ℝ) := Nat.le_ceil _
        have h2 : (K_s : ℝ) ≤ (2 : ℝ) ^ K_s := by
          exact_mod_cast (Nat.lt_two_pow_self (n := K_s)).le
        exact h1.trans h2
      let ι_all := Option (Fin 2 × c.support)
      let w_fin : ι_all → DyadicRat := fun idx ↦
        match idx with
        | none => 1 - dyadicHalf ^ K_s * sum_lam
        | some (b, w) => dyadicHalf ^ K_s * (if b = 0 then lam₁ w else lam₂ w)
      let z_fin : ι_all → (Fin d → DyadicRat) := fun idx ↦
        match idx with
        | none => c₀
        | some (b, w) => if b = 0 then q₁ w else q₂ w
      have hw0 : ∀ idx ∈ (Finset.univ : Finset ι_all), 0 ≤ w_fin idx := fun idx _ ↦ by
        rcases idx with _ | ⟨b, w⟩
        · dsimp [w_fin]
          rw [sub_nonneg, ← dyadicToReal_le_iff, map_one, map_mul, map_pow, dyadicToReal_dyadicHalf]
          have hKsR : dyadicToReal sum_lam ≤ (2 : ℝ) ^ K_s := by
            simpa [map_pow, map_ofNat] using dyadicToReal_le_iff.mpr hKs_le
          rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv]
          exact (div_le_one (by positivity)).mpr hKsR
        · dsimp [w_fin]
          refine mul_nonneg (pow_nonneg dyadicHalf_nonneg _) ?_
          fin_cases b <;> [exact hlam₁ w; exact hlam₂ w]
      have hsum_some : (∑ p : Fin 2 × c.support, w_fin (some p)) =
          dyadicHalf ^ K_s * sum_lam := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [w_fin, ↓reduceIte, hne, ← Finset.mul_sum, sum_lam]
        rw [← mul_add, ← Finset.sum_add_distrib]
        rfl
      have hw1 : ∑ idx ∈ (Finset.univ : Finset ι_all), w_fin idx = 1 := by
        rw [Fintype.sum_option]
        dsimp [w_fin]
        rw [hsum_some]
        ring
      have hz_mem : ∀ idx ∈ (Finset.univ : Finset ι_all), z_fin idx ∈ H := fun idx _ ↦ by
        rcases idx with _ | ⟨b, w⟩
        · exact hc₀_H
        · dsimp [z_fin]; fin_cases b <;> [exact hq₁ w; exact hq₂ w]
      have hcombo := H.sum_mem hw0 hw1 hz_mem
      refine ⟨K_s, ?_⟩
      have hsum_eq : ∑ idx : ι_all, w_fin idx • z_fin idx =
          c₀ + (s_sign * dyadicHalf ^ K_s) • Pi.single j (1 : DyadicRat) := by
        rw [Fintype.sum_option]
        have hsum_diff : (∑ p : Fin 2 × c.support, w_fin (some p) • (z_fin (some p) - c₀)) =
            dyadicHalf ^ K_s • (s_sign • Pi.single j (1 : DyadicRat)) := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          have h1 : (∑ w : c.support,
                (dyadicHalf ^ K_s * lam₁ w) • (q₁ w - c₀) +
              ∑ w : c.support,
                (dyadicHalf ^ K_s * lam₂ w) • (q₂ w - c₀)) =
              dyadicHalf ^ K_s • ∑ w ∈ c.support.attach,
                (lam₁ w • (q₁ w - c₀) + lam₂ w • (q₂ w - c₀)) := by
            rw [← Finset.sum_add_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [smul_add, smul_smul]
          have h2 : ∑ w ∈ c.support.attach, (lam₁ w • (q₁ w - c₀) + lam₂ w • (q₂ w - c₀)) =
              s_sign • Pi.single j (1 : DyadicRat) := by
            calc ∑ w ∈ c.support.attach, (lam₁ w • (q₁ w - c₀) + lam₂ w • (q₂ w - c₀))
                = ∑ w ∈ c.support.attach, c w.1 • w.1 :=
                  Finset.sum_congr rfl fun w _ ↦ hw_eq w
              _ = ∑ w ∈ c.support, c w • w := Finset.sum_attach c.support (fun w ↦ c w • w)
              _ = s_sign • Pi.single j (1 : DyadicRat) := by rw [Finsupp.sum] at hcsum; exact hcsum
          simpa [w_fin, z_fin, hne] using h1.trans (congrArg (dyadicHalf ^ K_s • ·) h2)
        have hsum_split : (∑ p : Fin 2 × c.support, w_fin (some p) • z_fin (some p)) =
            (∑ p : Fin 2 × c.support, w_fin (some p)) • c₀ +
              ∑ p : Fin 2 × c.support, w_fin (some p) • (z_fin (some p) - c₀) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [smul_sub, add_sub_cancel]
        rw [hsum_split, hsum_diff]
        dsimp [w_fin, z_fin]
        rw [hsum_some, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          mul_comm (dyadicHalf ^ K_s) s_sign]
      exact hsum_eq ▸ hcombo
    obtain ⟨Kp, hKp⟩ := hdir_gen 1
    obtain ⟨Kn, hKn⟩ := hdir_gen (-1)
    let K_j : ℕ := max Kp Kn
    refine ⟨K_j, ?_, ?_⟩
    · have hp : c₀ + dyadicHalf ^ Kp • Pi.single j (1 : DyadicRat) ∈ H := by
        simpa using hKp
      have hle : Kp ≤ K_j := le_max_left _ _
      have heq : c₀ + dyadicHalf ^ K_j • Pi.single j (1 : DyadicRat) =
          (1 - dyadicHalf ^ (K_j - Kp)) • c₀ +
            dyadicHalf ^ (K_j - Kp) • (c₀ + dyadicHalf ^ Kp • Pi.single j (1 : DyadicRat)) := by
        have hpow : dyadicHalf ^ K_j = dyadicHalf ^ (K_j - Kp) * dyadicHalf ^ Kp := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      rw [heq]
      exact H.combo_mem hc₀_H hp (pow_nonneg dyadicHalf_nonneg _)
        (pow_le_one₀ dyadicHalf_nonneg dyadicHalf_le_one)
    · have hn : c₀ - dyadicHalf ^ Kn • Pi.single j (1 : DyadicRat) ∈ H := by
        simpa [sub_eq_add_neg, neg_smul] using hKn
      have hle : Kn ≤ K_j := le_max_right _ _
      have heq : c₀ - dyadicHalf ^ K_j • Pi.single j (1 : DyadicRat) =
          (1 - dyadicHalf ^ (K_j - Kn)) • c₀ +
            dyadicHalf ^ (K_j - Kn) • (c₀ - dyadicHalf ^ Kn • Pi.single j (1 : DyadicRat)) := by
        have hpow : dyadicHalf ^ K_j = dyadicHalf ^ (K_j - Kn) * dyadicHalf ^ Kn := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, smul_sub, smul_smul, add_sub_assoc', ← add_smul, sub_add_cancel, one_smul]
      rw [heq]
      exact H.combo_mem hc₀_H hn (pow_nonneg dyadicHalf_nonneg _)
        (pow_le_one₀ dyadicHalf_nonneg dyadicHalf_le_one)
  choose K_of hK_pos hK_neg using hunit_step
  let K_u : ℕ := Finset.univ.sup K_of
  have hKu_mem : ∀ j : Fin d,
      c₀ + dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat) ∈ H ∧
      c₀ - dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat) ∈ H := fun j ↦ by
    have hle : K_of j ≤ K_u := Finset.le_sup (Finset.mem_univ j)
    have hpow : dyadicHalf ^ K_u = dyadicHalf ^ (K_u - K_of j) * dyadicHalf ^ K_of j := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine ⟨?_, ?_⟩
    · have heq : c₀ + dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat) =
          (1 - dyadicHalf ^ (K_u - K_of j)) • c₀ +
            dyadicHalf ^ (K_u - K_of j) •
              (c₀ + dyadicHalf ^ K_of j • Pi.single j (1 : DyadicRat)) := by
        rw [hpow, smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      rw [heq]
      exact H.combo_mem hc₀_H (hK_pos j) (pow_nonneg dyadicHalf_nonneg _)
        (pow_le_one₀ dyadicHalf_nonneg dyadicHalf_le_one)
    · have heq : c₀ - dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat) =
          (1 - dyadicHalf ^ (K_u - K_of j)) • c₀ +
            dyadicHalf ^ (K_u - K_of j) •
              (c₀ - dyadicHalf ^ K_of j • Pi.single j (1 : DyadicRat)) := by
        rw [hpow, smul_sub, smul_smul, add_sub_assoc', ← add_smul, sub_add_cancel, one_smul]
      rw [heq]
      exact H.combo_mem hc₀_H (hK_neg j) (pow_nonneg dyadicHalf_nonneg _)
        (pow_le_one₀ dyadicHalf_nonneg dyadicHalf_le_one)
  refine ⟨c₀, K_u + d, hc₀_H, fun y hy ↦ ?_⟩
  let w : Option (Fin d) → DyadicRat := fun idx ↦
    match idx with
    | none => 1 - ∑ j : Fin d, (2 : DyadicRat) ^ K_u * |y j - c₀ j|
    | some j => (2 : DyadicRat) ^ K_u * |y j - c₀ j|
  let z : Option (Fin d) → (Fin d → DyadicRat) := fun idx ↦
    match idx with
    | none => c₀
    | some j => if 0 ≤ y j - c₀ j
        then c₀ + dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat)
        else c₀ - dyadicHalf ^ K_u • Pi.single j (1 : DyadicRat)
  have hw0 : ∀ idx ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w idx := fun idx _ ↦ by
    rcases idx with _ | j
    · dsimp [w]
      rw [sub_nonneg, ← dyadicToReal_le_iff, map_one, map_sum]
      have hterm : ∀ j : Fin d, dyadicToReal ((2 : DyadicRat) ^ K_u * |y j - c₀ j|) ≤
          (1 / 2 : ℝ) ^ d := fun j ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ K_u := by positivity
        have habs : dyadicToReal |y j - c₀ j| = |dyadicToReal (y j - c₀ j)| := by
          rcases le_total 0 (y j - c₀ j) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using dyadicToReal_le_iff.mpr h)]
          · rw [abs_of_nonpos h, map_neg, abs_of_nonpos
              (by simpa using dyadicToReal_le_iff.mpr h)]
        rw [map_mul, map_pow, map_ofNat, habs]
        have hpow_split : (1 / 2 : ℝ) ^ (K_u + d) = (1 / 2 : ℝ) ^ K_u * (1 / 2 : ℝ) ^ d := by
          rw [pow_add]
        calc (2 : ℝ) ^ K_u * |dyadicToReal (y j - c₀ j)|
            ≤ (2 : ℝ) ^ K_u * (1 / 2 : ℝ) ^ (K_u + d) :=
              mul_le_mul_of_nonneg_left (hy j) hpos.le
          _ = ((2 : ℝ) ^ K_u * (1 / 2 : ℝ) ^ K_u) * (1 / 2 : ℝ) ^ d := by
              rw [hpow_split]; ring
          _ = (1 / 2 : ℝ) ^ d := by
              have hinv : (2 : ℝ) ^ K_u * (1 / 2 : ℝ) ^ K_u = 1 := by
                rw [← mul_pow]; norm_num
              rw [hinv, one_mul]
      calc ∑ j : Fin d, dyadicToReal ((2 : DyadicRat) ^ K_u * |y j - c₀ j|)
          ≤ ∑ _j : Fin d, (1 / 2 : ℝ) ^ d := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (d : ℝ) * (1 / 2 : ℝ) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by
            gcongr; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
        _ = 1 := by rw [← mul_pow]; norm_num
    · exact mul_nonneg (by positivity) (abs_nonneg _)
  have hw1 : ∑ idx ∈ (Finset.univ : Finset (Option (Fin d))), w idx = 1 := by
    rw [Fintype.sum_option]
    dsimp [w]
    ring
  have hz_mem : ∀ idx ∈ (Finset.univ : Finset (Option (Fin d))), z idx ∈ H := fun idx _ ↦ by
    rcases idx with _ | j
    · exact hc₀_H
    · dsimp [z]
      split_ifs
      · exact (hKu_mem j).1
      · exact (hKu_mem j).2
  have hcombo := H.sum_mem hw0 hw1 hz_mem
  have hy_eq : ∑ idx : Option (Fin d), w idx • z idx = y := by
    rw [Fintype.sum_option]
    have hsum_j : ∑ j : Fin d, w (some j) • (z (some j) - c₀) = y - c₀ := by
      have hterm : ∀ j : Fin d,
          w (some j) • (z (some j) - c₀) = (y j - c₀ j) • Pi.single j (1 : DyadicRat) := fun j ↦ by
        dsimp [w, z]
        have hinv : (2 : DyadicRat) ^ K_u * dyadicHalf ^ K_u = 1 := by
          rw [← mul_pow, two_mul_dyadicHalf, one_pow]
        split_ifs with h
        · rw [abs_of_nonneg h, add_sub_cancel_left, smul_smul]
          calc ((2 : DyadicRat) ^ K_u * (y j - c₀ j) * dyadicHalf ^ K_u) •
                  Pi.single j (1 : DyadicRat)
              = (((2 : DyadicRat) ^ K_u * dyadicHalf ^ K_u) * (y j - c₀ j)) •
                  Pi.single j (1 : DyadicRat) := by ring_nf
            _ = (y j - c₀ j) • Pi.single j (1 : DyadicRat) := by rw [hinv, one_mul]
        · have hlt : y j - c₀ j < 0 := lt_of_not_ge h
          rw [abs_of_neg hlt, sub_sub_cancel_left, smul_neg, smul_smul, ← neg_smul]
          calc (-((2 : DyadicRat) ^ K_u * -(y j - c₀ j) * dyadicHalf ^ K_u)) •
                  Pi.single j (1 : DyadicRat)
              = (((2 : DyadicRat) ^ K_u * dyadicHalf ^ K_u) * (y j - c₀ j)) •
                  Pi.single j (1 : DyadicRat) :=
                congrArg (fun r : DyadicRat ↦ r • Pi.single j (1 : DyadicRat)) (by ring)
            _ = (y j - c₀ j) • Pi.single j (1 : DyadicRat) := by rw [hinv, one_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
      · simp
    have hsplit : ∑ j : Fin d, w (some j) • z (some j) =
        (∑ j : Fin d, w (some j)) • c₀ + ∑ j : Fin d, w (some j) • (z (some j) - c₀) := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_sub, add_sub_cancel]
    rw [hsplit, hsum_j]
    dsimp [w, z]
    rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
  exact hy_eq ▸ hcombo

/-- **Universal subgroupoid interior inclusion**: every `DyadicGroupoid` $G \le \mathbb{D}^p$
contains its own relative interior $\mathrm{int}(G)$. -/
theorem dyadicInterior_subset_of_dyadicGroupoid {p : ℕ} (G : DyadicGroupoid (Fin p → DyadicRat)) :
    dyadicInterior (G : Set (Fin p → DyadicRat)) ⊆ (G : Set (Fin p → DyadicRat)) := by
  classical
  intro x hx
  rw [mem_dyadicInterior_iff] at hx
  have hGne : (G : Set (Fin p → DyadicRat)).Nonempty := by
    by_contra hem
    have hem' : (G : Set (Fin p → DyadicRat)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
    have hbot : dyadicAffineHull (∅ : Set (Fin p → DyadicRat)) = ⊥ := by simp
    rw [hem', hbot] at hx
    exact hx.1
  have hAne : (dyadicAffineHull (G : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)).Nonempty :=
    ⟨hGne.some, subset_affineSpan DyadicRat _ hGne.some_mem⟩
  obtain ⟨d, f, _, hf_inj, hf_range⟩ :=
    exists_affineEquiv_dyadicSubspace (dyadicAffineHull (G : Set (Fin p → DyadicRat))) hAne
  have hGsub_range : (G : Set (Fin p → DyadicRat)) ⊆ Set.range f := fun y hy ↦
    hf_range ▸ subset_affineSpan DyadicRat _ hy
  let H : DyadicGroupoid (Fin d → DyadicRat) :=
    { carrier := f ⁻¹' (G : Set (Fin p → DyadicRat))
      mid_mem' := fun {a b} ha hb ↦ by
        change f (dyadicMid a b) ∈ G
        rw [affineMap_dyadicMid f]
        exact G.mid_mem ha hb }
  have hfH : f '' (H : Set (Fin d → DyadicRat)) = (G : Set (Fin p → DyadicRat)) :=
    Set.image_preimage_eq_iff.mpr hGsub_range
  obtain ⟨u, hu⟩ : ∃ u : Fin d → DyadicRat, f u = x := by
    rw [← Set.mem_range, hf_range]
    exact hx.1
  rw [← hu]
  suffices huH : u ∈ H from huH
  by_cases hd0 : d = 0
  · have hsub_vec : Subsingleton (Fin d → DyadicRat) :=
      ⟨fun a b ↦ funext fun i ↦ absurd i.isLt (by omega)⟩
    obtain ⟨g₀, hg₀⟩ := hGne
    obtain ⟨v₀, hv₀⟩ := hGsub_range hg₀
    have hv₀H : v₀ ∈ H := by change f v₀ ∈ G; rwa [hv₀]
    rwa [Subsingleton.elim u v₀]
  · have hd_pos : 0 < d := by omega
    have hHtop : dyadicAffineHull (H : Set (Fin d → DyadicRat)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hfw : f w ∈ (affineSpan DyadicRat (G : Set (Fin p → DyadicRat)) :
          Set (Fin p → DyadicRat)) := by
        rw [← hf_range]; exact ⟨w, rfl⟩
      rw [← hfH, ← AffineSubspace.map_span, AffineSubspace.coe_map] at hfw
      obtain ⟨w', hw', hww'⟩ := hfw
      have heq := hf_inj hww'
      rwa [← heq]
    obtain ⟨c₀, K_cube, hc₀H, hcube⟩ :=
      dyadicGroupoid_exists_cube_of_dyadicAffineHull_top hd_pos H hHtop
    by_cases huc : u = c₀
    · rwa [huc]
    · have hrc_img : (dyadicAffineMapToReal f) '' realConvHull (H : Set (Fin d → DyadicRat)) =
          realConvHull (G : Set (Fin p → DyadicRat)) := by
        rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
          show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
            (dyadicToRealVec p) ∘ f from funext fun a ↦ dyadicAffineMapToReal_comp_vec f a,
          Set.image_comp, hfH]
      have hinj_R := dyadicAffineMapToReal_injective hf_inj
      have hH_int : u ∈ dyadicInterior (H : Set (Fin d → DyadicRat)) := by
        refine (mem_dyadicInterior_iff).mpr ⟨hHtop ▸ AffineSubspace.mem_top _ _ _, ?_⟩
        have hfx_int : dyadicAffineMapToReal f (dyadicToRealVec d u) ∈
            intrinsicInterior ℝ (realConvHull (G : Set (Fin p → DyadicRat))) := by
          rw [dyadicAffineMapToReal_comp_vec f u, hu]; exact hx.2
        rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hfx_int
        obtain ⟨εG, hεG_pos, hεG_ball⟩ := Metric.mem_nhds_iff.mp hfx_int.2
        have hcont : ContinuousAt (dyadicAffineMapToReal f) (dyadicToRealVec d u) :=
          (dyadicAffineMapToReal f).continuous_of_finiteDimensional.continuousAt
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨εH, hεH_pos, hεH_map⟩ := hcont εG hεG_pos
        rw [TauCeti.mem_intrinsicInterior_iff_eventually]
        refine ⟨?_, Metric.mem_nhds_iff.mpr ⟨εH, hεH_pos, fun z hz ↦ ?_⟩⟩
        · have hf_span : (dyadicAffineMapToReal f) ''
              (affineSpan ℝ (realConvHull (H : Set (Fin d → DyadicRat))) : Set (Fin d → ℝ)) =
              (affineSpan ℝ (realConvHull (G : Set (Fin p → DyadicRat))) : Set (Fin p → ℝ)) := by
            rw [← AffineSubspace.coe_map, AffineSubspace.map_span, hrc_img]
          have hfx_span : dyadicAffineMapToReal f (dyadicToRealVec d u) ∈
              (dyadicAffineMapToReal f) ''
                (affineSpan ℝ (realConvHull (H : Set (Fin d → DyadicRat))) : Set (Fin d → ℝ)) := by
            rw [hf_span]; exact hfx_int.1
          obtain ⟨y, hy, hyeq⟩ := hfx_span
          rwa [← hinj_R hyeq]
        · intro hz_span
          have hz_map_span : dyadicAffineMapToReal f z ∈
              affineSpan ℝ (realConvHull (G : Set (Fin p → DyadicRat))) := by
            rw [← hrc_img, ← AffineSubspace.map_span]
            exact ⟨z, hz_span, rfl⟩
          have hz_map_dist : dist (dyadicAffineMapToReal f z)
              (dyadicAffineMapToReal f (dyadicToRealVec d u)) < εG :=
            hεH_map (Metric.mem_ball.mp hz)
          have hz_in_G : dyadicAffineMapToReal f z ∈ realConvHull (G : Set (Fin p → DyadicRat)) :=
            hεG_ball (Metric.mem_ball.mpr hz_map_dist) hz_map_span
          rw [← hrc_img] at hz_in_G
          obtain ⟨y, hy, hyeq⟩ := hz_in_G
          rwa [← hinj_R hyeq]
      have hHspan : affineSpan ℝ (realConvHull (H : Set (Fin d → DyadicRat))) = ⊤ := by
        have hHne : (realConvHull (H : Set (Fin d → DyadicRat))).Nonempty :=
          ⟨dyadicToRealVec d c₀, subset_convexHull ℝ _ ⟨c₀, hc₀H, rfl⟩⟩
        rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin d → ℝ)
          (Fin d → ℝ) hHne, ← direction_affineSpan, realConvHull_def,
          affineSpan_convexHull, direction_affineSpan]
        have hsp : vectorSpan ℝ (dyadicToRealVec d '' (H : Set (Fin d → DyadicRat))) = ⊤ := by
          rw [eq_top_iff]
          intro v _
          have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
            ext i; simp [Pi.single_apply]
          rw [hv_sum]
          refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
          have hp : c₀ + dyadicHalf ^ K_cube • Pi.single j (1 : DyadicRat) ∈ H := by
            apply hcube
            intro i
            simp only [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij
              simp only [Pi.single_eq_same, mul_one, map_pow, dyadicToReal_dyadicHalf,
                abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ K_cube)]
              exact le_rfl
            · simp [Pi.single_eq_of_ne hij]
          have hreal : Pi.single j (1 : ℝ) = ((2 : ℝ) ^ K_cube) •
              (dyadicToRealVec d (c₀ + dyadicHalf ^ K_cube • Pi.single j 1) -
                dyadicToRealVec d c₀) := by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply, Pi.sub_apply,
              Pi.add_apply, map_add, map_mul, map_pow, dyadicToReal_dyadicHalf]
            by_cases hij : i = j
            · subst hij
              simp only [Pi.single_eq_same, mul_one, map_one]
              have hinv : (2 : ℝ) ^ K_cube * (1 / 2 : ℝ) ^ K_cube = 1 := by
                rw [← mul_pow]; norm_num
              calc (1 : ℝ) = (2 : ℝ) ^ K_cube * (1 / 2 : ℝ) ^ K_cube := hinv.symm
                _ = (2 : ℝ) ^ K_cube * ((dyadicToReal (c₀ i) + (1 / 2 : ℝ) ^ K_cube) -
                      dyadicToReal (c₀ i)) := by ring
            · simp [Pi.single_eq_of_ne hij]
          rw [hreal]
          exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ
            (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hc₀H))
        exact hsp
      have hu_int :
          dyadicToRealVec d u ∈ interior (realConvHull (H : Set (Fin d → DyadicRat))) := by
        rw [← mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hHspan]
        exact ((mem_dyadicInterior_iff).mp hH_int).2
      obtain ⟨εu, hεu_pos, hεu_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hu_int
      let N_uc : ℝ := 1 + ‖dyadicToRealVec d (u - c₀)‖
      have hNuc_pos : 0 < N_uc := by positivity
      obtain ⟨p_exp, hp_exp⟩ := exists_nat_one_div_lt (show 0 < εu / N_uc by positivity)
      have hp_lt : (1 / 2 : ℝ) ^ (p_exp + 1) * N_uc < εu := by
        have h1 : (p_exp : ℝ) + 1 ≤ (2 : ℝ) ^ (p_exp + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := p_exp + 1)).le
        have h2 : (1 / 2 : ℝ) ^ (p_exp + 1) ≤ 1 / ((p_exp : ℝ) + 1) := by
          have hinv : (1 / 2 : ℝ) ^ (p_exp + 1) = (2 ^ (p_exp + 1) : ℝ)⁻¹ := by
            rw [one_div, inv_pow]
          rw [hinv]
          simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
        calc (1 / 2 : ℝ) ^ (p_exp + 1) * N_uc
            < (εu / N_uc) * N_uc := mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 hp_exp) hNuc_pos
          _ = εu := div_mul_cancel₀ _ hNuc_pos.ne'
      let y_d : Fin d → DyadicRat := u + dyadicHalf ^ (p_exp + 1) • (u - c₀)
      have hy_d_in : dyadicToRealVec d y_d ∈ realConvHull (H : Set (Fin d → DyadicRat)) := by
        apply interior_subset
        apply hεu_ball
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : dyadicToRealVec d y_d - dyadicToRealVec d u =
            ((1 / 2 : ℝ) ^ (p_exp + 1)) • dyadicToRealVec d (u - c₀) := by
          ext i
          simp only [y_d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow, dyadicToReal_dyadicHalf]
          ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hle : ‖dyadicToRealVec d (u - c₀)‖ ≤ N_uc := by
          dsimp [N_uc]; linarith [norm_nonneg (dyadicToRealVec d (u - c₀))]
        calc (1 / 2 : ℝ) ^ (p_exp + 1) * ‖dyadicToRealVec d (u - c₀)‖
            ≤ (1 / 2 : ℝ) ^ (p_exp + 1) * N_uc := by gcongr
          _ < εu := hp_lt
      let rad : ℝ := (1 / 2 : ℝ) ^ K_cube
      let δ_B : ℝ := rad / (2 ^ (p_exp + 2))
      obtain ⟨B_pt, hB_pt, hB_dist⟩ := exists_mem_dyadicGroupoid_near_convexHull
        (W := H) hy_d_in (by positivity : 0 < δ_B)
      let c_mid : Fin d → DyadicRat :=
        ((1 + (2 : ℤ) ^ (p_exp + 1) : ℤ) : DyadicRat) • u -
          (((2 : ℤ) ^ (p_exp + 1) : ℤ) : DyadicRat) • B_pt
      have hcmid_strict : ∀ j : Fin d, |dyadicToReal (c_mid j - c₀ j)| ≤ rad / 2 := by
        intro j
        have hcc_eq : dyadicToReal (c_mid j - c₀ j) =
            (2 : ℝ) ^ (p_exp + 1) * (dyadicToReal (y_d j) - dyadicToReal (B_pt j)) := by
          simp only [c_mid, y_d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            map_sub, map_add, map_mul, map_intCast, map_pow, dyadicToReal_dyadicHalf]
          have hinv : (2 : ℝ) ^ (p_exp + 1) * (1 / 2 : ℝ) ^ (p_exp + 1) = 1 := by
            rw [← mul_pow]; norm_num
          push_cast
          calc (1 + (2 : ℝ) ^ (p_exp + 1)) * dyadicToReal (u j) -
                  (2 : ℝ) ^ (p_exp + 1) * dyadicToReal (B_pt j) - dyadicToReal (c₀ j)
              = (2 : ℝ) ^ (p_exp + 1) * (dyadicToReal (u j) - dyadicToReal (B_pt j)) +
                  (2 : ℝ) ^ (p_exp + 1) * (1 / 2 : ℝ) ^ (p_exp + 1) *
                    (dyadicToReal (u j) - dyadicToReal (c₀ j)) := by rw [hinv]; ring
            _ = (2 : ℝ) ^ (p_exp + 1) *
                  (dyadicToReal (u j) + (1 / 2 : ℝ) ^ (p_exp + 1) *
                    (dyadicToReal (u j) - dyadicToReal (c₀ j)) - dyadicToReal (B_pt j)) := by ring
        rw [hcc_eq, abs_mul, abs_of_pos (by positivity)]
        have hcoord : |dyadicToReal (y_d j) - dyadicToReal (B_pt j)| ≤
            dist (dyadicToRealVec d B_pt) (dyadicToRealVec d y_d) := by
          rw [dist_eq_norm, abs_sub_comm]
          simpa [dyadicToRealVec_apply] using
            norm_le_pi_norm (dyadicToRealVec d B_pt - dyadicToRealVec d y_d) j
        calc (2 : ℝ) ^ (p_exp + 1) * |dyadicToReal (y_d j) - dyadicToReal (B_pt j)|
            ≤ (2 : ℝ) ^ (p_exp + 1) * δ_B :=
              mul_le_mul_of_nonneg_left (hcoord.trans hB_dist.le) (by positivity)
          _ = rad / 2 := by
              dsimp [δ_B]
              have h2 : (2 : ℝ) ^ (p_exp + 2) = 2 * (2 : ℝ) ^ (p_exp + 1) := by ring
              rw [h2]; field_simp
      let c_std : Fin d → DyadicRat := fun _ ↦ dyadicHalf ^ (d + 1)
      let scale_s : DyadicRat := dyadicHalf ^ (K_cube + 2)
      let e_simp : (Fin d → DyadicRat) ≃ᵃ[DyadicRat] (Fin d → DyadicRat) :=
        { toFun := fun w ↦ c_mid + scale_s • (w - c_std)
          invFun := fun z ↦ c_std + (2 : DyadicRat) ^ (K_cube + 2) • (z - c_mid)
          left_inv := fun w ↦ by
            have hinv : (2 : DyadicRat) ^ (K_cube + 2) * scale_s = 1 := by
              dsimp [scale_s]; rw [← mul_pow, two_mul_dyadicHalf, one_pow]
            funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            calc c_std i + (2 : DyadicRat) ^ (K_cube + 2) *
                    (c_mid i + scale_s * (w i - c_std i) - c_mid i)
                = c_std i + ((2 : DyadicRat) ^ (K_cube + 2) * scale_s) * (w i - c_std i) := by
                  ring
              _ = w i := by rw [hinv, one_mul]; ring
          right_inv := fun z ↦ by
            have hinv : scale_s * (2 : DyadicRat) ^ (K_cube + 2) = 1 := by
              dsimp [scale_s]; rw [← mul_pow, dyadicHalf_mul_two, one_pow]
            funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            calc c_mid i + scale_s * (c_std i + (2 : DyadicRat) ^ (K_cube + 2) *
                    (z i - c_mid i) - c_std i)
                = c_mid i + (scale_s * (2 : DyadicRat) ^ (K_cube + 2)) * (z i - c_mid i) := by
                  ring
              _ = z i := by rw [hinv, one_mul]; ring
          linear :=
            { toFun := fun w ↦ scale_s • w
              invFun := fun z ↦ (2 : DyadicRat) ^ (K_cube + 2) • z
              left_inv := fun w ↦ by
                have hinv : (2 : DyadicRat) ^ (K_cube + 2) * scale_s = 1 := by
                  dsimp [scale_s]; rw [← mul_pow, two_mul_dyadicHalf, one_pow]
                dsimp; rw [smul_smul, hinv, one_smul]
              right_inv := fun z ↦ by
                have hinv : scale_s * (2 : DyadicRat) ^ (K_cube + 2) = 1 := by
                  dsimp [scale_s]; rw [← mul_pow, dyadicHalf_mul_two, one_pow]
                dsimp; rw [smul_smul, hinv, one_smul]
              map_add' := fun _ _ ↦ smul_add _ _ _
              map_smul' := fun r w ↦ by rw [RingHom.id_apply, smul_comm] }
          map_vadd' := fun p v ↦ by
            funext i
            change c_mid i + scale_s * (v i + p i - c_std i) =
              scale_s * v i + (c_mid i + scale_s * (p i - c_std i))
            ring }
      let K_simp : Set (Fin d → DyadicRat) := e_simp '' (stdDyadicSimplex d : Set _)
      have hKgeom : IsGeometricDyadic K_simp :=
        (isGeometricDyadic_stdDyadicSimplex d).image_affineEquiv e_simp
      have hK_sub_H : K_simp ⊆ (H : Set (Fin d → DyadicRat)) := by
        rintro _ ⟨w, hw, rfl⟩
        apply hcube
        intro j
        have hw_mem := mem_stdDyadicSimplex_iff.mp hw
        have hw_01 : |dyadicToReal (w j - c_std j)| ≤ 1 := by
          have hwj0 : 0 ≤ dyadicToReal (w j) := by
            simpa using dyadicToReal_le_iff.mpr (hw_mem.1 j)
          have hwj1 : dyadicToReal (w j) ≤ 1 := by
            have hle : w j ≤ ∑ i : Fin d, w i :=
              Finset.single_le_sum (fun i _ ↦ hw_mem.1 i) (Finset.mem_univ j)
            simpa using dyadicToReal_le_iff.mpr (hle.trans hw_mem.2)
          have hc0 : 0 ≤ dyadicToReal (c_std j) := by
            simp only [c_std, map_pow, dyadicToReal_dyadicHalf]; positivity
          have hc1 : dyadicToReal (c_std j) ≤ 1 := by
            simp only [c_std, map_pow, dyadicToReal_dyadicHalf]
            exact pow_le_one₀ (by norm_num) (by norm_num)
          rw [map_sub, abs_le]
          exact ⟨by linarith, by linarith⟩
        have hstep : |dyadicToReal ((e_simp w) j - c_mid j)| ≤ rad / 4 := by
          have heq : (e_simp w) j - c_mid j = scale_s * (w j - c_std j) := by
            change (c_mid j + scale_s * (w j - c_std j)) - c_mid j = _; ring
          rw [heq, map_mul, abs_mul]
          have hs_pos : dyadicToReal scale_s = rad / 4 := by
            rw [show scale_s = dyadicHalf ^ (K_cube + 2) from rfl,
              show rad = (1 / 2 : ℝ) ^ K_cube from rfl, map_pow, dyadicToReal_dyadicHalf]
            ring
          rw [abs_of_pos (by rw [hs_pos]; positivity), hs_pos]
          have hmul := mul_le_mul_of_nonneg_left hw_01 (by positivity : 0 ≤ rad / 4)
          linarith
        have htri : |dyadicToReal ((e_simp w) j - c₀ j)| ≤
            |dyadicToReal ((e_simp w) j - c_mid j)| + |dyadicToReal (c_mid j - c₀ j)| := by
          rw [map_sub, map_sub, map_sub]
          simpa [sub_add_sub_cancel] using abs_add_le
            (dyadicToReal ((e_simp w) j) - dyadicToReal (c_mid j))
            (dyadicToReal (c_mid j) - dyadicToReal (c₀ j))
        have hrad4 : rad / 4 + rad / 2 ≤ (1 / 2 : ℝ) ^ K_cube := by
          dsimp [rad]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ K_cube by positivity]
        exact (htri.trans (add_le_add hstep (hcmid_strict j))).trans hrad4
      have hrc_k : realConvHull K_simp =
          (dyadicAffineMapToReal e_simp.toAffineMap) ''
            realConvHull (stdDyadicSimplex d : Set _) := by
        rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull]
        congr 1
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨dyadicToRealVec d w, ⟨w, hw, rfl⟩,
            dyadicAffineMapToReal_comp_vec e_simp.toAffineMap w⟩
        · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨e_simp w, ⟨w, hw, rfl⟩,
            (dyadicAffineMapToReal_comp_vec e_simp.toAffineMap w).symm⟩
      have hK_span : affineSpan ℝ (realConvHull K_simp) = ⊤ := by
        have heR : Function.Surjective (dyadicAffineMapToReal e_simp.toAffineMap) :=
          (dyadicAffineEquivToReal e_simp).surjective
        rw [hrc_k, ← AffineSubspace.map_span,
          affineSpan_realConvHull_stdDyadicSimplex_eq_top d]
        exact AffineSubspace.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
          obtain ⟨v, rfl⟩ := heR y; exact ⟨v, trivial, rfl⟩⟩
      have hcmid_int : c_mid ∈ dyadicInterior K_simp := by
        let η_s : ℝ := (1 / 2 : ℝ) ^ (d + 2) / (d + 1 : ℝ)
        have hηs_pos : 0 < η_s := by positivity
        have hcstd_ball : Metric.ball (dyadicToRealVec d c_std) η_s ⊆
            realConvHull (stdDyadicSimplex d : Set _) := by
          intro w hw
          have hw_coord : ∀ j : Fin d, |w j - (1 / 2 : ℝ) ^ (d + 1)| < η_s := fun j ↦ by
            have := norm_le_pi_norm (w - dyadicToRealVec d c_std) j
            have hnorm : ‖w - dyadicToRealVec d c_std‖ < η_s := by
              simpa [Metric.mem_ball, dist_eq_norm] using hw
            have hci : dyadicToRealVec d c_std j = (1 / 2 : ℝ) ^ (d + 1) := by
              simp [c_std, dyadicToRealVec_apply]
            rw [← hci]
            exact lt_of_le_of_lt (by simpa [Pi.sub_apply] using this) hnorm
          let α : Fin (d + 1) → ℝ := fun k ↦
            if hk0 : (k : ℕ) = 0 then 1 - ∑ j : Fin d, w j
            else w ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩
          have hw_nn : ∀ j : Fin d, 0 ≤ w j := fun j ↦ by
            have h1 := (abs_lt.mp (hw_coord j)).1
            have hη_le : η_s ≤ (1 / 2 : ℝ) ^ (d + 1) := by
              dsimp [η_s]
              rw [div_le_iff₀ (by positivity)]
              have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ d by positivity]
              have hpow : (1 / 2 : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
                have : (1 / 2 : ℝ) ^ (d + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d + 1) := by ring
                linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 1) by positivity]
              exact hpow.trans (le_mul_of_one_le_right (by positivity) hd1)
            linarith
          have hw_sum_le : ∑ j : Fin d, w j ≤ 1 := by
            have hterm : ∀ j : Fin d, w j < (1 / 2 : ℝ) ^ (d + 1) + η_s := fun j ↦ by
              linarith [(abs_lt.mp (hw_coord j)).2]
            calc ∑ j : Fin d, w j
                ≤ ∑ _j : Fin d, ((1 / 2 : ℝ) ^ (d + 1) + η_s) :=
                  Finset.sum_le_sum fun j _ ↦ (hterm j).le
              _ = (d : ℝ) * (1 / 2 : ℝ) ^ (d + 1) + (d : ℝ) * η_s := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              _ ≤ 1 / 2 + (1 / 2 : ℝ) ^ (d + 2) := by
                  have h1 : (d : ℝ) * (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := by
                    have hle : (d : ℝ) ≤ (2 : ℝ) ^ d := by
                      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
                    have hinv : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
                      rw [← mul_pow]; norm_num
                    calc (d : ℝ) * (1 / 2 : ℝ) ^ (d + 1)
                        ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + 1) := by gcongr
                      _ = ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) * (1 / 2) := by rw [pow_succ]; ring
                      _ = 1 / 2 := by rw [hinv, one_mul]
                  have h2 : (d : ℝ) * η_s ≤ (1 / 2 : ℝ) ^ (d + 2) := by
                    dsimp [η_s]
                    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                    have : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
                    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 2) by positivity]
                  linarith
              _ ≤ 1 := by
                  have hpow2 : (1 / 2 : ℝ) ^ (d + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                  linarith [show (1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]
          have hα_nn : ∀ k ∈ Finset.univ, 0 ≤ α k := fun k _ ↦ by
            dsimp [α]; split_ifs with hk0
            · linarith
            · exact hw_nn _
          have hα_sum : ∑ k : Fin (d + 1), α k = 1 := by
            rw [Fin.sum_univ_succ]
            have htail : ∑ i : Fin d, α i.succ = ∑ j : Fin d, w j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [α]
            simp only [α, Fin.val_zero, ↓reduceDIte, htail]; ring
          have hcomb : ∑ k : Fin (d + 1),
              α k • dyadicToRealVec d (stdDyadicSimplexVerts d k) = w := by
            rw [Fin.sum_univ_succ, stdDyadicSimplexVerts_zero, map_zero, smul_zero, zero_add]
            ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply]
            rw [Finset.sum_eq_single j]
            · simp [α, stdDyadicSimplexVerts_succ]
            · intro i _ hij
              have hne : stdDyadicSimplexVerts d i.succ j = 0 := by
                rw [stdDyadicSimplexVerts_succ, Pi.single_eq_of_ne hij.symm]
              simp [hne]
            · simp
          rw [← hcomb, realConvHull_def]
          exact (convex_convexHull ℝ _).sum_mem hα_nn hα_sum fun k _ ↦
            subset_convexHull ℝ _ ⟨stdDyadicSimplexVerts d k, subset_dyadicClosure _ ⟨k, rfl⟩, rfl⟩
        have hecmid : e_simp c_std = c_mid := by simp [e_simp]
        rw [mem_dyadicInterior_iff,
          mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hK_span]
        refine ⟨subset_affineSpan DyadicRat K_simp
          ⟨c_std, center_mem_stdDyadicSimplex d, hecmid⟩, ?_⟩
        refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
          ⟨(1 / 2 : ℝ) ^ (K_cube + 2) * η_s, by positivity, fun z hz ↦ ?_⟩)
        let pre_z : Fin d → ℝ := dyadicToRealVec d c_std +
          ((2 : ℝ) ^ (K_cube + 2)) • (z - dyadicToRealVec d c_mid)
        have hpre_ball : pre_z ∈ Metric.ball (dyadicToRealVec d c_std) η_s := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : pre_z - dyadicToRealVec d c_std =
              ((2 : ℝ) ^ (K_cube + 2)) • (z - dyadicToRealVec d c_mid) := by
            dsimp [pre_z]; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hnorm : ‖z - dyadicToRealVec d c_mid‖ < (1 / 2 : ℝ) ^ (K_cube + 2) * η_s := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz
          have hinv : (2 : ℝ) ^ (K_cube + 2) * (1 / 2 : ℝ) ^ (K_cube + 2) = 1 := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ (K_cube + 2) * ‖z - dyadicToRealVec d c_mid‖
              < (2 : ℝ) ^ (K_cube + 2) * ((1 / 2 : ℝ) ^ (K_cube + 2) * η_s) :=
                mul_lt_mul_of_pos_left hnorm (by positivity)
            _ = η_s := by rw [← mul_assoc, hinv, one_mul]
        have hmap_pre : dyadicAffineMapToReal e_simp.toAffineMap pre_z = z := by
          have he_lin : ∀ v : Fin d → ℝ,
              (dyadicAffineMapToReal e_simp.toAffineMap).linear v =
                ((1 / 2 : ℝ) ^ (K_cube + 2)) • v := by
            intro v
            have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
              ext i; simp [Pi.single_apply]
            conv_lhs => rw [hv_sum, map_sum]
            have hsing : ∀ j : Fin d,
                (dyadicAffineMapToReal e_simp.toAffineMap).linear (Pi.single j (1 : ℝ)) =
                  ((1 / 2 : ℝ) ^ (K_cube + 2)) • Pi.single j (1 : ℝ) := by
              intro j
              have hsub : dyadicToRealVec d (Pi.single j 1) -ᵥ dyadicToRealVec d 0 =
                  Pi.single j (1 : ℝ) := by
                ext i; by_cases hij : i = j <;> simp [hij]
              rw [← hsub, AffineMap.linear_apply_vsub,
                dyadicAffineMapToReal_comp_vec, dyadicAffineMapToReal_comp_vec, vsub_eq_sub]
              ext i
              have he_val : ∀ w : Fin d → DyadicRat, (e_simp.toAffineMap w) i =
                  c_mid i + dyadicHalf ^ (K_cube + 2) * (w i - c_std i) := fun _ ↦ rfl
              change dyadicToReal ((e_simp.toAffineMap (Pi.single j 1)) i) -
                  dyadicToReal ((e_simp.toAffineMap 0) i) =
                (1 / 2 : ℝ) ^ (K_cube + 2) *
                  (dyadicToRealVec d (Pi.single j 1) - dyadicToRealVec d 0) i
              rw [he_val, he_val]
              simp only [Pi.zero_apply, map_add, map_sub, map_mul, map_pow,
                dyadicToReal_dyadicHalf, Pi.sub_apply, dyadicToRealVec_apply]
              ring
            calc ∑ j : Fin d, (dyadicAffineMapToReal e_simp.toAffineMap).linear
                    (v j • Pi.single j (1 : ℝ))
                = ∑ j : Fin d, v j • ((1 / 2 : ℝ) ^ (K_cube + 2) • Pi.single j (1 : ℝ)) := by
                    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hsing j]
              _ = (1 / 2 : ℝ) ^ (K_cube + 2) • ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
                    rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
              _ = (1 / 2 : ℝ) ^ (K_cube + 2) • v := by rw [← hv_sum]
          have hvadd := (dyadicAffineMapToReal e_simp.toAffineMap).map_vadd
            (dyadicToRealVec d c_std) (pre_z - dyadicToRealVec d c_std)
          simp only [vadd_eq_add] at hvadd
          have hsub_add : pre_z - dyadicToRealVec d c_std + dyadicToRealVec d c_std = pre_z := by
            abel
          rw [hsub_add] at hvadd
          have hecmid' : (e_simp.toAffineMap : (Fin d → DyadicRat) →ᵃ[DyadicRat] _) c_std =
              c_mid := hecmid
          rw [hvadd, he_lin, dyadicAffineMapToReal_comp_vec, hecmid']
          have hdiff : pre_z - dyadicToRealVec d c_std =
              ((2 : ℝ) ^ (K_cube + 2)) • (z - dyadicToRealVec d c_mid) := by
            dsimp [pre_z]; abel
          rw [hdiff, smul_smul]
          have hinv : (1 / 2 : ℝ) ^ (K_cube + 2) * (2 : ℝ) ^ (K_cube + 2) = 1 := by
            rw [← mul_pow]; norm_num
          rw [hinv, one_smul]
          abel
        rw [hrc_k]
        exact ⟨pre_z, hcstd_ball hpre_ball, hmap_pre⟩
      have hseg : dyadicToRealVec d u ∈
          openSegment ℝ (dyadicToRealVec d B_pt) (dyadicToRealVec d c_mid) := by
        let d2 : ℝ := 1 + (2 : ℝ) ^ (p_exp + 1)
        have hd2_pos : 0 < d2 := by positivity
        refine ⟨(2 : ℝ) ^ (p_exp + 1) / d2, 1 / d2, by positivity, by positivity, ?_, ?_⟩
        · dsimp [d2]; field_simp; ring
        · ext i
          simp only [c_mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, dyadicToRealVec_apply, map_sub, map_mul, map_intCast]
          push_cast
          dsimp [d2]
          field_simp
          ring
      obtain ⟨D_pt, hD_simp, hu_cl⟩ :=
        dyadicClosure_collinear_mem_of_unit_step hKgeom hseg hcmid_int hK_span
      refine (dyadicClosure_le (S := {B_pt, D_pt, c_mid}) (G := H)).mpr ?_ hu_cl
      rintro y (rfl | rfl | rfl)
      · exact hB_pt
      · exact hK_sub_H hD_simp
      · exact hK_sub_H ⟨c_std, center_mem_stdDyadicSimplex d, by simp [e_simp]⟩

/-- For any positive-dimensional full-dimensional dyadic polytope $P \subseteq \mathbb{D}^n$,
there exists a full-dimensional geometric dyadic simplex generated by `verts` whose closure $K$
lies inside $\mathrm{int}(P)$ and satisfies $\mathrm{aff}_{\mathbb{D}}(K) = \top$. -/
theorem exists_dyadicInterior_simplex {n : ℕ} (hn : 0 < n)
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) (hPdim : dyadicDim P = n) :
    ∃ verts : Fin (n + 1) → Fin n → DyadicRat,
      let K : Set (Fin n → DyadicRat) := (dyadicClosure (Set.range verts) : Set _)
      AffineIndependent DyadicRat verts ∧
      IsGeometricDyadic K ∧
      dyadicAffineHull K = ⊤ ∧
      dyadicAffineHull P = ⊤ ∧
      IsDyadicPolytope K ∧
      dyadicDim K = n ∧
      K ⊆ dyadicInterior P ∧
      realConvHull K ⊆ interior (realConvHull P) := by
  classical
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
  have hA₀_intR : dyadicToRealVec n A₀ ∈ interior (realConvHull P) := by
    rw [← mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hPspan]
    exact (mem_dyadicInterior_iff.mp hA₀int).2
  obtain ⟨ε₀, hε₀pos, hε₀ball⟩ := Metric.isOpen_iff.mp isOpen_interior
    (dyadicToRealVec n A₀) hA₀_intR
  obtain ⟨m₀, hm₀⟩ := exists_geometric_subsimplex_of_mem_interior hn hP.2.1 hPdim hA₀int
  obtain ⟨m_e, hm_e⟩ := exists_nat_one_div_lt hε₀pos
  let m : ℕ := max m₀ (m_e + 1)
  obtain ⟨hKind, hKgeom, hKP⟩ := hm₀ m (le_max_left _ _)
  let verts : Fin (n + 1) → Fin n → DyadicRat :=
    fun j ↦ A₀ + dyadicHalf ^ m • stdDyadicSimplexVerts n j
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
        Set.range (fun j ↦ dyadicToRealVec n (verts j)) := by ext y; simp
    rw [himg]
    have hindR : AffineIndependent ℝ (fun j ↦ dyadicToRealVec n (verts j)) :=
      (affineIndependent_dyadicToRealVec_iff verts).mpr hKind
    simpa using hindR.finrank_vectorSpan (Fintype.card_fin (n + 1))
  have hK_aff : dyadicAffineHull K = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hv0 : verts 0 ∈ K := subset_dyadicClosure _ ⟨0, rfl⟩
    have hvs : ∀ j : Fin n, verts j.succ ∈ K := fun j ↦
      subset_dyadicClosure _ ⟨j.succ, rfl⟩
    have hdir_ej : ∀ j : Fin n,
        Pi.single j (1 : DyadicRat) ∈ (dyadicAffineHull K).direction := fun j ↦ by
      have hsub : verts j.succ -ᵥ verts 0 ∈ (dyadicAffineHull K).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan DyadicRat K (hvs j))
          (subset_affineSpan DyadicRat K hv0)
      have heq : verts j.succ -ᵥ verts 0 = dyadicHalf ^ m • Pi.single j (1 : DyadicRat) := by
        rw [vsub_eq_sub]; simp [verts, stdDyadicSimplexVerts_zero, stdDyadicSimplexVerts_succ]
      rw [heq] at hsub
      have hmul := Submodule.smul_mem _ ((2 : DyadicRat) ^ m) hsub
      have hinv : (2 : DyadicRat) ^ m * dyadicHalf ^ m = 1 := by
        rw [← mul_pow, two_mul_dyadicHalf, one_pow]
      rwa [smul_smul, hinv, one_smul] at hmul
    have hw_sum : w -ᵥ verts 0 = ∑ j : Fin n, (w j - (verts 0) j) •
        Pi.single j (1 : DyadicRat) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hw_dir : w -ᵥ verts 0 ∈ (dyadicAffineHull K).direction := by
      rw [hw_sum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hdir_ej j)
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hw_dir
      (subset_affineSpan DyadicRat K hv0)
  have hP_aff : dyadicAffineHull P = ⊤ :=
    eq_top_iff.mpr fun w _ ↦ affineSpan_mono DyadicRat hKP (by
      change w ∈ dyadicAffineHull K; rw [hK_aff]; exact AffineSubspace.mem_top _ _ _)
  have hverts_int : ∀ j : Fin (n + 1),
      dyadicToRealVec n (verts j) ∈ interior (realConvHull P) := fun j ↦ by
    refine hε₀ball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hpow_lt : (1 / 2 : ℝ) ^ m < ε₀ := by
      have h1 : (m_e : ℝ) + 1 ≤ (2 : ℝ) ^ (m_e + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m_e + 1)).le
      have h2 : (1 / 2 : ℝ) ^ (m_e + 1) ≤ 1 / ((m_e : ℝ) + 1) := by
        rw [one_div, inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h1
      have h3 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (m_e + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
      exact lt_of_le_of_lt (h3.trans h2) hm_e
    have hdiff : dyadicToRealVec n (verts j) - dyadicToRealVec n A₀ =
        ((1 / 2 : ℝ) ^ m) • dyadicToRealVec n (stdDyadicSimplexVerts n j) := by
      ext i
      simp only [verts, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_mul, map_pow, dyadicToReal_dyadicHalf]
      ring
    have hnorm_v : ‖dyadicToRealVec n (stdDyadicSimplexVerts n j)‖ ≤ 1 := by
      refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_
      induction j using Fin.cases with
      | zero => simp [stdDyadicSimplexVerts_zero]
      | succ k =>
        rw [stdDyadicSimplexVerts_succ]
        by_cases hik : i = k
        · subst hik; simp
        · simp [Pi.single_eq_of_ne hik]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) ^ m * ‖dyadicToRealVec n (stdDyadicSimplexVerts n j)‖
        ≤ (1 / 2 : ℝ) ^ m * 1 := by gcongr
      _ < ε₀ := by linarith
  have hK_real_int : realConvHull K ⊆ interior (realConvHull P) := by
    rw [show K = (dyadicClosure (Set.range verts) : Set _) from rfl,
      realConvHull_dyadicClosure, realConvHull_def]
    refine convexHull_min ?_ (hP.isPolytope_realConvHull.convex.interior)
    rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩
    exact hverts_int j
  have hK_intP : K ⊆ dyadicInterior P := by
    intro y hyK
    rw [mem_dyadicInterior_iff, mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hPspan]
    exact ⟨hP_aff ▸ AffineSubspace.mem_top _ _ _, hK_real_int (subset_convexHull ℝ _ ⟨y, hyK, rfl⟩)⟩
  exact ⟨verts, hKind, hKgeom, hK_aff, hP_aff, hKdp, hKdim, hK_intP, hK_real_int⟩

end Papers.arxiv_2403_17028
