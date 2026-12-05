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

public import Papers.arxiv_2403_17028.Examples

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Section 4 Semipolytope Examples (`Ex:notdpol`, `Ex:qpol`, and $5\mathbb{D} \times 3\mathbb{D}$)

Formalizes the concrete Section 4 examples of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`), under standard Lean axioms:

1. **Examples 4.1 (`Ex:notdpol`) and 4.4**: the 4-generated groupoid
   `exNotDPolG = dyadicClosure {(0,0), (1,3), (3,0), (1,1)}`, triple subsimplex analysis via
   $M_1, M_2$, exact union decomposition, semipolytope structure, and non-isomorphism to any
   dyadic polytope in any $\mathbb{D}^m$ (`exNotDPolA₀_def`, `exNotDPolA₁_def`, `exNotDPolA₂_def`,
   `exNotDPolA₃_def`, `exNotDPolG_def`, `exNotDPolM₁_def`, `exNotDPolM₂_def`).
2. **Example 4.5 (`Ex:qpol`)**: the 5-generated semipolytope `exQPolS` and its bottom wall
   `exQPolBottomWall`, which is a polytope in its own affine hull $3\mathbb{D} \times \{0\}$
   but not in $\mathbb{D}^2$, the $x$-axis, or `dyadicAffineHull {A₀, A₂}`
   (`exQPolA₀_def`, `exQPolA₁_def`, `exQPolA₂_def`, `exQPolD_def`, `exQPolE_def`).
3. **Example 4.6**: the linear map `exKappa : (x, y) ↦ (5x, 3y)` mapping the triangle and
   `exQPolS` to isomorphic objects in $5\mathbb{D} \times 3\mathbb{D}$ that fail to be a
   polytope or semipolytope in $\mathbb{D}^2$.

## Source correspondence

Section 4 (`Ex:notdpol`, lines 576–657; Ex. 4.4, lines 671–673; `Ex:qpol`, lines 675–725;
Ex. 4.6, lines 728–738) of `arXiv:2403.17028v1`.

## Formalization Notes

None.
-/

public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Shared arithmetic, convex-hull, and affine-hull helpers -/

private lemma dyadicToReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    dyadicToReal ofNat(n) = OfNat.ofNat n := map_ofNat dyadicToReal n
private lemma dyadic_le {a b : DyadicRat} (h : dyadicToReal a ≤ dyadicToReal b) : a ≤ b :=
  dyadicToReal_le_iff.mp h
private lemma dyadic_lt {a b : DyadicRat} (h : dyadicToReal a < dyadicToReal b) : a < b :=
  dyadicToReal_lt_iff.mp h
private lemma vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by funext i; fin_cases i <;> assumption
private lemma vec2_eq_of_real {u v : Fin 2 → DyadicRat}
    (h0 : dyadicToReal (u 0) = dyadicToReal (v 0))
    (h1 : dyadicToReal (u 1) = dyadicToReal (v 1)) : u = v :=
  vec2_ext (dyadicToReal_injective h0) (dyadicToReal_injective h1)
private lemma det2_eq (u v : Fin 2 → DyadicRat) : det2 u v = u 0 * v 1 - v 0 * u 1 := by rfl
private lemma affineEquivOfMat2_apply (a b c d : DyadicRat) (h : IsUnit (a * d - b * c))
    (v : Fin 2 → DyadicRat) :
    affineEquivOfMat2 a b c d h v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by rfl
private lemma translateEquiv2_apply (t p : Fin 2 → DyadicRat) :
    translateEquiv2 t p = p + t := by rfl
private lemma translateEquiv2_symm_apply (t p : Fin 2 → DyadicRat) :
    (translateEquiv2 t).symm p = p - t :=
  eq_sub_iff_add_eq.mpr ((translateEquiv2 t).apply_symm_apply p)
private lemma det2_ne_zero_of_real {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (h : dyadicToReal (v₁ 0 - v₀ 0) * dyadicToReal (v₂ 1 - v₀ 1) -
      dyadicToReal (v₂ 0 - v₀ 0) * dyadicToReal (v₁ 1 - v₀ 1) ≠ 0) :
    det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 := fun hz ↦ h (by
  have h0 : dyadicToReal (det2 (v₁ - v₀) (v₂ - v₀)) = 0 := by rw [hz, map_zero]
  rwa [det2_eq, map_sub, map_mul, map_mul] at h0)
private lemma dyadicMid_nonneg {a b : DyadicRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ dyadicMid a b :=
  dyadicMid_def a b ▸ smul_eq_mul (dyadicHalf : DyadicRat) (a + b) ▸
    mul_nonneg (dyadic_le (by rw [map_zero, dyadicToReal_dyadicHalf]; norm_num))
      (add_nonneg ha hb)
private lemma dyadicMid_eq_zero_of_nonneg {a b : DyadicRat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : dyadicMid a b = 0) : a = 0 ∧ b = 0 := by
  have h := congrArg dyadicToReal hm
  rw [dyadicMid_def, smul_eq_mul, map_mul, map_add, map_zero, dyadicToReal_dyadicHalf] at h
  have := dyadicToReal_le_iff.mpr ha; have := dyadicToReal_le_iff.mpr hb
  have := map_zero dyadicToReal
  exact ⟨dyadicToReal_injective (by linarith), dyadicToReal_injective (by linarith)⟩
private lemma subset_dyadicConvHull {S : Set (Fin 2 → DyadicRat)} : S ⊆ dyadicConvHull S :=
  fun _ hx ↦ dyadicClosure_subset_dyadicConvHull S (subset_dyadicClosure S hx)
private lemma dyadicConvHull_mono {S T : Set (Fin 2 → DyadicRat)} (h : S ⊆ T) :
    dyadicConvHull S ⊆ dyadicConvHull T := fun _ hx ↦ by
  rw [mem_dyadicConvHull_iff, realConvHull_def] at hx ⊢
  exact convexHull_mono (Set.image_mono h) hx
private lemma realConvHull_eq_of_subset_dyadicConvHull {A B : Set (Fin 2 → DyadicRat)}
    (hAB : A ⊆ dyadicConvHull B) (hBA : B ⊆ A) :
    realConvHull A = realConvHull (dyadicConvHull B) := by
  rw [realConvHull_dyadicConvHull, realConvHull_def, realConvHull_def]
  exact Set.Subset.antisymm (convexHull_min (fun _ ⟨_, hz, h⟩ ↦ h ▸ mem_dyadicConvHull_iff.mp
    (hAB hz)) (convex_convexHull ℝ _)) (convexHull_mono (Set.image_mono hBA))
private lemma not_odd_mul_eq_one {m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m) {d : DyadicRat}
    (hd : (m : DyadicRat) * d = 1) : False := by
  obtain ⟨z, k, hz⟩ := exists_int_div_two_pow d
  have hq : (1 : ℚ) = (m : ℚ) * ((z : ℚ) / 2 ^ k) := by
    simpa [hz] using congrArg (fun x : DyadicRat ↦ (x : ℚ)) hd.symm
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hint : (2 : ℤ) ^ k = (m : ℤ) * z := by
    exact_mod_cast (by field_simp [h2k] at hq; linarith : (2 : ℚ) ^ k = (m : ℚ) * z)
  have hnat : 2 ^ k = m * z.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
  have hcop : Nat.Coprime m (2 ^ k) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
    fun _ ↦ by have := Nat.odd_iff.mp hm_odd; omega).symm.pow_right k
  exact absurd (Nat.le_of_dvd one_pos (hcop.dvd_of_dvd_mul_left ⟨z.natAbs, by omega⟩)) (by omega)

private lemma dyadicAffineHull_eq_top_of_basis_mem {S : Set (Fin 2 → DyadicRat)}
    {x₀ : Fin 2 → DyadicRat} (hx₀ : x₀ ∈ dyadicAffineHull S)
    (hv1 : (![1, 0] : Fin 2 → DyadicRat) ∈ (dyadicAffineHull S).direction)
    (hv2 : (![0, 1] : Fin 2 → DyadicRat) ∈ (dyadicAffineHull S).direction) :
    dyadicAffineHull S = ⊤ := by
  rw [eq_top_iff]; intro p _
  have hp : p -ᵥ x₀ = (p 0 - x₀ 0) • ![1, 0] + (p 1 - x₀ 1) • ![0, 1] := by
    ext i; fin_cases i <;> simp [vsub_eq_sub]
  exact vsub_vadd p x₀ ▸ AffineSubspace.vadd_mem_of_mem_direction
    (hp ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hx₀
private lemma dyadicAffineHull_eq_top_of_unit_steps {S : Set (Fin 2 → DyadicRat)}
    {a b c : Fin 2 → DyadicRat} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hba : b - a = ![1, 0]) (hca : c - a = ![0, 1]) : dyadicAffineHull S = ⊤ :=
  dyadicAffineHull_eq_top_of_basis_mem (subset_affineSpan _ _ ha)
    (hba ▸ by simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ hb) (subset_affineSpan _ _ ha))
    (hca ▸ by simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ hc) (subset_affineSpan _ _ ha))
private lemma dyadicAffineHull_eq_top_of_std_mem {S : Set (Fin 2 → DyadicRat)}
    (h0 : (0 : Fin 2 → DyadicRat) ∈ S) (h1 : (![1, 0] : Fin 2 → DyadicRat) ∈ S)
    (h2 : (![0, 1] : Fin 2 → DyadicRat) ∈ S) : dyadicAffineHull S = ⊤ :=
  dyadicAffineHull_eq_top_of_unit_steps h0 h1 h2 (sub_zero _) (sub_zero _)
private lemma affineSpan_realConvHull_tri_eq_top {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    affineSpan ℝ (realConvHull (dyadicConvHull {v₀, v₁, v₂})) = ⊤ := by
  have hne : (realConvHull (dyadicConvHull {v₀, v₁, v₂})).Nonempty := ⟨dyadicToRealVec 2 v₀, by
    rw [realConvHull_dyadicConvHull, realConvHull_def]; exact subset_convexHull ℝ _ ⟨v₀, by simp⟩⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne,
    ← direction_affineSpan, realConvHull_def, affineSpan_convexHull, direction_affineSpan]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [← dyadicDim_def, dyadicDim_triangle hdet, Module.finrank_fin_fun])
private lemma mem_dyadicInterior_affineEquiv_iff (e : DyadicAffineEquiv 2)
    (S : Set (Fin 2 → DyadicRat)) (p : Fin 2 → DyadicRat) :
    e p ∈ dyadicInterior (e '' S) ↔ p ∈ dyadicInterior S := by
  have hsp : dyadicAffineHull (e '' S) = AffineSubspace.map e.toAffineMap (dyadicAffineHull S) :=
    (AffineSubspace.map_span e.toAffineMap S).symm
  rw [mem_dyadicInterior_iff, mem_dyadicInterior_iff, hsp, AffineSubspace.mem_map,
    ← dyadicAffineEquivToReal_image_realConvHull, ← dyadicAffineEquivToReal_comp_vec,
    AffineEquiv.intrinsicInterior_image]
  exact and_congr ⟨fun ⟨q, hq, hqe⟩ ↦ e.injective (by simpa using hqe) ▸ hq,
    fun h ↦ ⟨p, h, rfl⟩⟩ (dyadicAffineEquivToReal e).injective.mem_set_image
private def scaleXMap (c : DyadicRat) : DyadicRat →ᵃ[DyadicRat] (Fin 2 → DyadicRat) where
  toFun t := ![c * t, 0]
  linear := { toFun t := ![c * t, 0]
              map_add' _ _ := by ext i; fin_cases i <;> simp; ring
              map_smul' _ _ := by ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  map_vadd' _ _ := by ext i; fin_cases i <;> simp [vadd_eq_add]; ring
@[simp] private lemma scaleXMap_apply (c t : DyadicRat) : scaleXMap c t = ![c * t, 0] := rfl
private lemma image_dyadicClosure_lineMap2 (f : DyadicRat →ᵃ[DyadicRat] (Fin 2 → DyadicRat))
    (S : Set DyadicRat) : f '' (dyadicClosure S : Set DyadicRat) =
      (dyadicClosure (f '' S) : Set (Fin 2 → DyadicRat)) :=
  Set.Subset.antisymm (fun _ ⟨_, ht, h⟩ ↦ h ▸ dyadicClosure_induction (S := S)
      (p := fun z ↦ f z ∈ dyadicClosure (f '' S)) (fun z hz ↦ subset_dyadicClosure _ ⟨z, hz, rfl⟩)
      (fun a b ha hb ↦ by rw [affineMap_dyadicMid f]; exact (dyadicClosure _).mid_mem ha hb) ht)
    (fun _ hy ↦ dyadicClosure_induction (S := f '' S)
      (p := fun z ↦ z ∈ f '' (dyadicClosure S : Set DyadicRat))
      (fun _ ⟨t, ht, htz⟩ ↦ ⟨t, subset_dyadicClosure S ht, htz⟩) (fun _ _ ⟨a, ha, hua⟩
        ⟨b, hb, hvb⟩ ↦ ⟨dyadicMid a b, (dyadicClosure S).mid_mem ha hb,
        by rw [affineMap_dyadicMid f, hua, hvb]⟩) hy)
private lemma scaleX_closure_interval {b : DyadicRat} {S : Set DyadicRat}
    (hcl : (dyadicClosure S : Set DyadicRat) = {d : DyadicRat | 0 ≤ d ∧ d ≤ b}) :
    (dyadicClosure (scaleXMap 3 '' S) : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ b ∧ p 0 = 3 * d} := by
  rw [← image_dyadicClosure_lineMap2, hcl]; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, ⟨hd0, hdb⟩, hd⟩ ↦ ⟨by rw [← hd]; simp, d, hd0, hdb, by rw [← hd]; simp⟩,
    fun ⟨hp1, d, hd0, hdb, hp0⟩ ↦ ⟨d, ⟨hd0, hdb⟩, vec2_ext hp0.symm hp1.symm⟩⟩
private noncomputable def triRealLinearEquiv {v₁ v₂ : Fin 2 → ℝ}
    (hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![(z 0 * v₂ 1 - v₂ 0 * z 1) / (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1),
    (v₁ 0 * z 1 - z 0 * v₁ 1) / (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)]
  invFun c := c 0 • v₁ + c 1 • v₂
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  left_inv z := vec2_ext
    (by dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring)
    (by dsimp; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring)
  right_inv c :=
    vec2_ext (by dsimp; rw [div_eq_iff hdet]; ring) (by dsimp; rw [div_eq_iff hdet]; ring)
@[simp] private lemma triRealLinearEquiv_apply {v₁ v₂ : Fin 2 → ℝ}
    (hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0) (z : Fin 2 → ℝ) : triRealLinearEquiv hdet z =
      ![(z 0 * v₂ 1 - v₂ 0 * z 1) / (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1),
        (v₁ 0 * z 1 - z 0 * v₁ 1) / (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)] := rfl
private lemma triRealLinearEquiv_image_vertices {v₁ v₂ : Fin 2 → ℝ}
    (hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0) :
    triRealLinearEquiv hdet '' ({0, v₁, v₂} : Set (Fin 2 → ℝ)) = {0, ![1, 0], ![0, 1]} := by
  let e := triRealLinearEquiv hdet
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    show e 0 = 0 from vec2_ext (by simp [e]) (by simp [e]),
    show e v₁ = ![1, 0] from vec2_ext (by simp [e, hdet]) (by simp [e]),
    show e v₂ = ![0, 1] from vec2_ext (by simp [e]) (by simp [e, hdet])]
private lemma mem_convexHull_std2_iff (z : Fin 2 → ℝ) :
    z ∈ convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ↔
      0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 := by
  constructor
  · intro hz
    have hK : Convex ℝ {w : Fin 2 → ℝ | 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1} :=
      fun x hx y hy a b ha hb _ ↦ ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩
    exact convexHull_min (by rintro w (rfl | rfl | rfl) <;> simp) hK hz
  · rintro ⟨hz0, hz1, hz01⟩; rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, ![1 - z 0 - z 1, z 0, z 1],
      ![(0 : Fin 2 → ℝ), ![1, 0], ![0, 1]],
      fun i ↦ by fin_cases i <;> dsimp <;> linarith, by simp [Fin.sum_univ_three]; ring,
      fun i ↦ by fin_cases i <;> simp, by
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_zero, zero_add]; exact vec2_ext (by simp) (by simp)⟩
private lemma mem_interior_convexHull_std2_iff (z : Fin 2 → ℝ) :
    z ∈ interior (convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) ↔
      0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1 := by
  constructor
  · intro hz; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
    have hpt : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → 0 ≤ (z + (ε / 2) • ![a, b]) 0 ∧
        0 ≤ (z + (ε / 2) • ![a, b]) 1 ∧
        (z + (ε / 2) • ![a, b]) 0 + (z + (ε / 2) • ![a, b]) 1 ≤ 1 := fun a b ha hb ↦
      (mem_convexHull_std2_iff _).mp (interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        have hn : ‖(![a, b] : Fin 2 → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simpa
        linarith [mul_le_of_le_one_right (half_pos hε).le hn])))
    have h1 := hpt (-1) 0 (by norm_num) (by norm_num)
    have h2 := hpt 0 (-1) (by norm_num) (by norm_num)
    have h3 := hpt 1 0 (by norm_num) (by norm_num)
    simp at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hz0, hz1, hz01⟩
    have hU : IsOpen {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1} :=
      (isOpen_Ioi.preimage (continuous_apply 0)).inter
        ((isOpen_Ioi.preimage (continuous_apply 1)).inter
          (isOpen_Iio.preimage ((continuous_apply 0).add (continuous_apply 1))))
    exact interior_mono (s := {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1})
      (fun _ hw ↦ (mem_convexHull_std2_iff _).mpr ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩)
      (by rw [hU.interior_eq]; exact ⟨hz0, hz1, hz01⟩)
private lemma dyadicToRealVec_det_pos {v₁ v₂ : Fin 2 → DyadicRat}
    (hD : 0 < v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) :
    0 < dyadicToRealVec 2 v₁ 0 * dyadicToRealVec 2 v₂ 1 -
      dyadicToRealVec 2 v₂ 0 * dyadicToRealVec 2 v₁ 1 := by
  simpa only [dyadicToRealVec_apply, map_zero, map_sub, map_mul] using dyadicToReal_lt_iff.mpr hD
private lemma mem_dyadicConvHull_tri_zero_iff {v₁ v₂ : Fin 2 → DyadicRat}
    (hD : 0 < v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) (p : Fin 2 → DyadicRat) :
    p ∈ dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat)) ↔
      0 ≤ p 0 * v₂ 1 - v₂ 0 * p 1 ∧ 0 ≤ v₁ 0 * p 1 - p 0 * v₁ 1 ∧
      (p 0 * v₂ 1 - v₂ 0 * p 1) + (v₁ 0 * p 1 - p 0 * v₁ 1) ≤ v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 := by
  have hDR := dyadicToRealVec_det_pos hD; let e := triRealLinearEquiv hDR.ne'
  rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, map_zero, ← e.injective.mem_set_image,
    show (e '' convexHull ℝ _) = e.toAffineMap '' convexHull ℝ _ from rfl,
    AffineMap.image_convexHull, show (e.toAffineMap '' _) = e '' _ from rfl,
    triRealLinearEquiv_image_vertices hDR.ne', mem_convexHull_std2_iff]
  simp only [e, triRealLinearEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    le_div_iff₀ hDR, zero_mul, ← add_div, div_le_one hDR]
  simp only [← dyadicToReal_le_iff, dyadicToRealVec_apply, map_zero, map_add, map_sub, map_mul]
private lemma mem_dyadicInterior_tri_zero_iff {v₁ v₂ : Fin 2 → DyadicRat}
    (hD : 0 < v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)
    (haff : dyadicAffineHull (dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat))) = ⊤)
    (p : Fin 2 → DyadicRat) :
    p ∈ dyadicInterior (dyadicConvHull ({0, v₁, v₂} : Set (Fin 2 → DyadicRat))) ↔
      0 < p 0 * v₂ 1 - v₂ 0 * p 1 ∧ 0 < v₁ 0 * p 1 - p 0 * v₁ 1 ∧
      (p 0 * v₂ 1 - v₂ 0 * p 1) + (v₁ 0 * p 1 - p 0 * v₁ 1) < v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 := by
  have hDR := dyadicToRealVec_det_pos hD; let e := triRealLinearEquiv hDR.ne'
  let h : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    { toEquiv := e.toEquiv, continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  rw [mem_dyadicInterior_iff, haff, mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top
      (affineSpan_realConvHull_tri_eq_top (by rw [det2_eq]; simpa using hD.ne')),
    realConvHull_dyadicConvHull, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, map_zero]
  simp only [AffineSubspace.mem_top, true_and]
  rw [← h.injective.mem_set_image, h.image_interior,
    show (h '' convexHull ℝ _) = e.toAffineMap '' convexHull ℝ _ from rfl,
    AffineMap.image_convexHull, show (e.toAffineMap '' _) = e '' _ from rfl,
    triRealLinearEquiv_image_vertices hDR.ne', mem_interior_convexHull_std2_iff]
  change 0 < e (dyadicToRealVec 2 p) 0 ∧ 0 < e (dyadicToRealVec 2 p) 1 ∧
    e (dyadicToRealVec 2 p) 0 + e (dyadicToRealVec 2 p) 1 < 1 ↔ _
  simp only [e, triRealLinearEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    lt_div_iff₀ hDR, zero_mul, ← add_div, div_lt_one hDR]
  simp only [← dyadicToReal_lt_iff, dyadicToRealVec_apply, map_zero, map_add, map_sub, map_mul]

private lemma mem_dyadicConvHull_pair_iff (u v p : Fin 2 → DyadicRat) :
    p ∈ dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat)) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      dyadicToRealVec 2 p = (1 - t) • dyadicToRealVec 2 u + t • dyadicToRealVec 2 v := by
  rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_singleton,
    convexHull_pair, segment_eq_image]
  exact exists_congr fun _ ↦
    ⟨fun ⟨⟨h0, h1⟩, h⟩ ↦ ⟨h0, h1, h.symm⟩, fun ⟨h0, h1, h⟩ ↦ ⟨⟨h0, h1⟩, h.symm⟩⟩
private lemma mem_dyadicConvHull_pair_of_y_lt {u v p : Fin 2 → DyadicRat} (hy : u 1 < v 1) :
    p ∈ dyadicConvHull {u, v} ↔
      u 1 ≤ p 1 ∧ p 1 ≤ v 1 ∧ (p 0 - u 0) * (v 1 - u 1) = (p 1 - u 1) * (v 0 - u 0) := by
  have hyR : dyadicToReal (u 1) < dyadicToReal (v 1) := dyadicToReal_lt_iff.mpr hy
  have hden : dyadicToReal (v 1) - dyadicToReal (u 1) ≠ 0 := sub_ne_zero.mpr hyR.ne'
  rw [mem_dyadicConvHull_pair_iff]; constructor
  · rintro ⟨t, ht0, ht1, hteq⟩; have hx := congrFun hteq 0; have hy' := congrFun hteq 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply] at hx hy'
    refine ⟨dyadic_le (by nlinarith), dyadic_le (by nlinarith), dyadicToReal_injective ?_⟩
    simp only [map_mul, map_sub]; rw [hx, hy']; ring
  · rintro ⟨hp1_lo, hp1_hi, hcol⟩
    have hcolR : (dyadicToReal (p 0) - dyadicToReal (u 0)) *
        (dyadicToReal (v 1) - dyadicToReal (u 1)) =
        (dyadicToReal (p 1) - dyadicToReal (u 1)) * (dyadicToReal (v 0) - dyadicToReal (u 0)) :=
      by simpa only [map_mul, map_sub] using congrArg dyadicToReal hcol
    refine ⟨(dyadicToReal (p 1) - dyadicToReal (u 1)) / (dyadicToReal (v 1) - dyadicToReal (u 1)),
      div_nonneg (sub_nonneg.mpr (dyadicToReal_le_iff.mpr hp1_lo)) (sub_pos.mpr hyR).le,
      (div_le_one (sub_pos.mpr hyR)).mpr (sub_le_sub_right (dyadicToReal_le_iff.mpr hp1_hi) _),
      vec2_ext ?_ ?_⟩ <;>
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply]
        field_simp [hden]; linarith
private lemma mem_dyadicConvHull_segment_zero_iff (v p : Fin 2 → DyadicRat) :
    p ∈ dyadicConvHull ({0, v} : Set (Fin 2 → DyadicRat)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ dyadicToRealVec 2 p = t • dyadicToRealVec 2 v := by
  rw [mem_dyadicConvHull_pair_iff]; simp only [map_zero, smul_zero, zero_add]
private lemma mem_dyadicClosure_of_ray_into_interior {G : DyadicGroupoid (Fin 2 → DyadicRat)}
    {base : Fin 2 → DyadicRat} (hbase : base ∈ G) {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0)
    (hK : dyadicConvHull {v₀, v₁, v₂} ⊆ (G : Set (Fin 2 → DyadicRat)))
    {p : Fin 2 → DyadicRat} {t : DyadicRat} (ht1 : 1 < dyadicToReal t)
    (hC_int : base + t • (p - base) ∈ dyadicInterior (dyadicConvHull {v₀, v₁, v₂})) : p ∈ G := by
  have ht_pos : 0 < dyadicToReal t := lt_trans zero_lt_one ht1
  have hseg : dyadicToRealVec 2 p ∈
      openSegment ℝ (dyadicToRealVec 2 base) (dyadicToRealVec 2 (base + t • (p - base))) := by
    refine ⟨1 - 1 / dyadicToReal t, 1 / dyadicToReal t, sub_pos.mpr ((div_lt_one ht_pos).mpr ht1),
      by positivity, by ring, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      dyadicToRealVec_apply, map_add, map_mul, map_sub]; field_simp [ht_pos.ne']; ring
  obtain ⟨D, hDK, hpcl⟩ := dyadicClosure_collinear_mem_of_unit_step
    (isGeometricDyadic_dyadicConvHull _) hseg hC_int (affineSpan_realConvHull_tri_eq_top hdet)
  refine (dyadicClosure_le (G := G)).mpr ?_ hpcl
  rintro z (rfl | rfl | rfl)
  exacts [hbase, hK hDK,
    hK (dyadicInterior_subset_of_isGeometric (isGeometricDyadic_dyadicConvHull _) hC_int)]
private lemma dyadicGroupoidEquiv_std2_of_det2_ne {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    Nonempty (DyadicGroupoidEquiv (dyadicClosure {v₀, v₁, v₂}) (stdDyadicSimplex 2)) := by
  have hrange : Set.range ![v₀, v₁, v₂] = {v₀, v₁, v₂} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ by fin_cases j <;> simp,
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  exact ⟨(DyadicGroupoidEquiv.ofInjectiveAffineMap (algebraicSimplexMap ![v₀, v₁, v₂])
    (algebraicSimplexMap_injective ((affineIndependent_iff_det2_ne_zero v₀ v₁ v₂).mpr hdet))
    (by rw [algebraicSimplexMap_image_stdDyadicSimplex, hrange])).symm⟩
private lemma isGeometricDyadic_tri_of_affineEquiv {a b c : Fin 2 → DyadicRat}
    (e : DyadicAffineEquiv 2) (ha : e a = 0) (hb : e b = ![1, 0]) (hc : e c = ![0, 1]) :
    IsGeometricDyadic (dyadicClosure {a, b, c} : Set (Fin 2 → DyadicRat)) := by
  have hrange : e '' ({a, b, c} : Set (Fin 2 → DyadicRat)) =
      Set.range (stdDyadicSimplexVerts 2) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, ha, hb, hc]
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, vec2_ext rfl rfl⟩,
        ⟨2, vec2_ext rfl rfl⟩], fun ⟨j, hj⟩ ↦ hj ▸ by
      fin_cases j; exacts [Or.inl rfl, Or.inr (Or.inl (vec2_ext rfl rfl)),
        Or.inr (Or.inr (vec2_ext rfl rfl))]⟩
  rw [show (dyadicClosure {a, b, c} : Set (Fin 2 → DyadicRat)) =
      e.symm '' (e '' (dyadicClosure {a, b, c} : Set (Fin 2 → DyadicRat))) from by ext x; simp,
    image_dyadicClosure_of_affineEquiv e, hrange, ← stdDyadicSimplex_def]
  exact (isGeometricDyadic_stdDyadicSimplex 2).image_affineEquiv e.symm
private lemma not_equiv_polytope_of_contains_full_simplex
    {G : DyadicGroupoid (Fin 2 → DyadicRat)}
    (hGdim : dyadicDim (G : Set (Fin 2 → DyadicRat)) = 2)
    (hnot_geom : ¬ IsGeometricDyadic (G : Set (Fin 2 → DyadicRat)))
    (hS : ∃ (a : Fin 2 → DyadicRat) (k : ℕ), (dyadicClosure (Set.range fun j ↦
      a + dyadicHalf ^ k • stdDyadicSimplexVerts 2 j) : Set (Fin 2 → DyadicRat)) ⊆
      (G : Set (Fin 2 → DyadicRat))) {m : ℕ} {P : Set (Fin m → DyadicRat)}
    (hP : IsDyadicPolytope P) (φ : DyadicGroupoidEquiv G hP.toDyadicGroupoid) : False := by
  have hPdim : dyadicDim P = 2 := (DyadicGroupoidEquiv.dyadicDim_eq φ).symm.trans hGdim
  obtain ⟨d, f, Q, hd_eq, hf_inj, hfQ, hQdp, hQdim⟩ := isDyadicPolytope_pullback_affine hP
  have hd2 : d = 2 := hd_eq.trans hPdim; subst hd2
  let ψ : DyadicGroupoidEquiv hQdp.toDyadicGroupoid hP.toDyadicGroupoid :=
    DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj hfQ
  have hS₂ : ∃ (a₂ : Fin 2 → DyadicRat) (k₂ : ℕ), (dyadicClosure (Set.range fun j ↦
      a₂ + dyadicHalf ^ k₂ • stdDyadicSimplexVerts 2 j) : Set (Fin 2 → DyadicRat)) ⊆
      (hQdp.toDyadicGroupoid : Set (Fin 2 → DyadicRat)) :=
    exists_subsimplex_of_isGeometric_dyadicDim two_pos hQdp.1 hQdp.2.1 hQdim
  obtain ⟨e, _, heQ⟩ := DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex
    two_pos hS hS₂ (φ.trans ψ.symm)
  have hesymm : e.symm '' (Q : Set (Fin 2 → DyadicRat)) = (G : Set (Fin 2 → DyadicRat)) := by
    change e.symm '' (hQdp.toDyadicGroupoid : Set (Fin 2 → DyadicRat)) = _
    rw [← heQ, ← Set.image_comp]; ext x; simp
  exact hnot_geom (hesymm ▸ hQdp.2.1.image_affineEquiv e.symm)

/-! ### Example `Ex:notdpol` and Example 4.4 (`arXiv:2403.17028v1`, lines 576–673) -/

/-- Vertex $A_0 = (0, 0)$ of Example `Ex:notdpol`. -/
def exNotDPolA₀ : Fin 2 → DyadicRat := ![0, 0]
theorem exNotDPolA₀_def : exNotDPolA₀ = ![0, 0] := by rfl
@[simp] theorem exNotDPolA₀_zero : exNotDPolA₀ 0 = 0 := by rfl
@[simp] theorem exNotDPolA₀_one : exNotDPolA₀ 1 = 0 := by rfl
private lemma exNotDPolA₀_eq_zero : exNotDPolA₀ = 0 := vec2_ext rfl rfl

/-- Vertex $A_1 = (1, 3)$ of Example `Ex:notdpol`. -/
def exNotDPolA₁ : Fin 2 → DyadicRat := ![1, 3]
theorem exNotDPolA₁_def : exNotDPolA₁ = ![1, 3] := by rfl
@[simp] theorem exNotDPolA₁_zero : exNotDPolA₁ 0 = 1 := by rfl
@[simp] theorem exNotDPolA₁_one : exNotDPolA₁ 1 = 3 := by rfl

/-- Vertex $A_2 = (3, 0)$ of Example `Ex:notdpol`. -/
def exNotDPolA₂ : Fin 2 → DyadicRat := ![3, 0]
theorem exNotDPolA₂_def : exNotDPolA₂ = ![3, 0] := by rfl
@[simp] theorem exNotDPolA₂_zero : exNotDPolA₂ 0 = 3 := by rfl
@[simp] theorem exNotDPolA₂_one : exNotDPolA₂ 1 = 0 := by rfl

/-- Vertex $A_3 = (1, 1)$ of Example `Ex:notdpol`. -/
def exNotDPolA₃ : Fin 2 → DyadicRat := ![1, 1]
theorem exNotDPolA₃_def : exNotDPolA₃ = ![1, 1] := by rfl
@[simp] theorem exNotDPolA₃_zero : exNotDPolA₃ 0 = 1 := by rfl
@[simp] theorem exNotDPolA₃_one : exNotDPolA₃ 1 = 1 := by rfl

/-- The 4-generated dyadic groupoid $G = \langle (0,0), (1,3), (3,0), (1,1) \rangle \le
\mathbb{D}^2$ of Example `Ex:notdpol`. -/
def exNotDPolG : DyadicGroupoid (Fin 2 → DyadicRat) :=
  dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂, exNotDPolA₃}
theorem exNotDPolG_def :
    exNotDPolG = dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} := by rfl

/-- The dyadic matrix $M_1 = \begin{bmatrix} -1/2 & 3/2 \\ 1/2 & -1/2 \end{bmatrix}$ from
Example `Ex:notdpol`. -/
def exNotDPolM₁ : Matrix (Fin 2) (Fin 2) DyadicRat :=
  ![![-dyadicHalf, 3 * dyadicHalf], ![dyadicHalf, -dyadicHalf]]
theorem exNotDPolM₁_def :
    exNotDPolM₁ = ![![-dyadicHalf, 3 * dyadicHalf], ![dyadicHalf, -dyadicHalf]] := by rfl

/-- The dyadic matrix $M_2 = \begin{bmatrix} 1/4 & 1/2 \\ 1/2 & 0 \end{bmatrix}$ from
Example `Ex:notdpol`. -/
def exNotDPolM₂ : Matrix (Fin 2) (Fin 2) DyadicRat :=
  ![![dyadicHalf ^ 2, dyadicHalf], ![dyadicHalf, 0]]
theorem exNotDPolM₂_def :
    exNotDPolM₂ = ![![dyadicHalf ^ 2, dyadicHalf], ![dyadicHalf, 0]] := by rfl

private lemma isUnit_det_exNotDPolM₁ :
    IsUnit ((-dyadicHalf) * (-dyadicHalf) - dyadicHalf * (3 * dyadicHalf)) :=
  ⟨⟨-dyadicHalf, -2, by simp, by simp⟩,
    dyadicToReal_injective (by
      simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩

private lemma isUnit_det_exNotDPolM₂ :
    IsUnit (dyadicHalf ^ 2 * 0 - dyadicHalf * dyadicHalf) :=
  ⟨⟨-dyadicHalf ^ 2, -4,
    dyadicToReal_injective (by
      simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num),
    dyadicToReal_injective (by
      simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩,
    dyadicToReal_injective (by simp [dyadicToReal_dyadicHalf, -dyadicToReal_apply]; norm_num)⟩

/-- The affine automorphism of $\mathbb{D}^2$ given by right multiplication by $M_1$, mapping
$A_0 \mapsto (0,0)$, $A_1 \mapsto (1,0)$, and $A_3 \mapsto (0,1)$. -/
noncomputable def exNotDPolAuto₁ : DyadicAffineEquiv 2 :=
  affineEquivOfMat2 (-dyadicHalf) dyadicHalf (3 * dyadicHalf) (-dyadicHalf)
    isUnit_det_exNotDPolM₁

/-- Right-multiplication formula and vertex images of `exNotDPolAuto₁`. -/
theorem exNotDPolAuto₁_spec :
    (∀ v : Fin 2 → DyadicRat,
      exNotDPolAuto₁ v = ![v 0 * exNotDPolM₁ 0 0 + v 1 * exNotDPolM₁ 1 0,
        v 0 * exNotDPolM₁ 0 1 + v 1 * exNotDPolM₁ 1 1]) ∧
    exNotDPolAuto₁ exNotDPolA₀ = 0 ∧
    exNotDPolAuto₁ exNotDPolA₁ = ![1, 0] ∧
    exNotDPolAuto₁ exNotDPolA₃ = ![0, 1] := by
  have hform : ∀ v : Fin 2 → DyadicRat,
      exNotDPolAuto₁ v = ![v 0 * exNotDPolM₁ 0 0 + v 1 * exNotDPolM₁ 1 0,
        v 0 * exNotDPolM₁ 0 1 + v 1 * exNotDPolM₁ 1 1] := fun v ↦ by
    rw [exNotDPolAuto₁, affineEquivOfMat2_apply, exNotDPolM₁_def]
    exact vec2_ext (by simp [mul_comm]) (by simp [mul_comm])
  refine ⟨hform, ?_, ?_, ?_⟩
  · rw [hform, exNotDPolM₁_def, exNotDPolA₀_def]
    exact vec2_eq_of_real (by simp [-dyadicToReal_apply]) (by simp [-dyadicToReal_apply])
  · rw [hform, exNotDPolM₁_def, exNotDPolA₁_def]
    exact vec2_eq_of_real
      (by simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)
      (by simp [-dyadicToReal_apply])
  · rw [hform, exNotDPolM₁_def, exNotDPolA₃_def]
    exact vec2_eq_of_real
      (by simp [-dyadicToReal_apply])
      (by simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)

/-- The affine automorphism of $\mathbb{D}^2$ given by translation by $(-1, -1)$ followed by right
multiplication by $M_2$, mapping $A_3 \mapsto (0,0)$, $A_1 \mapsto (1,0)$, and
$A_2 \mapsto (0,1)$. -/
noncomputable def exNotDPolAuto₂ : DyadicAffineEquiv 2 :=
  (translateEquiv2 ![-1, -1]).trans
    (affineEquivOfMat2 (dyadicHalf ^ 2) dyadicHalf dyadicHalf 0 isUnit_det_exNotDPolM₂)

/-- Right-multiplication formula and vertex images of `exNotDPolAuto₂`. -/
theorem exNotDPolAuto₂_spec :
    (∀ v : Fin 2 → DyadicRat,
      let w := v + ![-1, -1]
      exNotDPolAuto₂ v = ![w 0 * exNotDPolM₂ 0 0 + w 1 * exNotDPolM₂ 1 0,
        w 0 * exNotDPolM₂ 0 1 + w 1 * exNotDPolM₂ 1 1]) ∧
    exNotDPolAuto₂ exNotDPolA₃ = 0 ∧
    exNotDPolAuto₂ exNotDPolA₁ = ![1, 0] ∧
    exNotDPolAuto₂ exNotDPolA₂ = ![0, 1] := by
  have hform : ∀ v : Fin 2 → DyadicRat,
      let w := v + ![-1, -1]
      exNotDPolAuto₂ v = ![w 0 * exNotDPolM₂ 0 0 + w 1 * exNotDPolM₂ 1 0,
        w 0 * exNotDPolM₂ 0 1 + w 1 * exNotDPolM₂ 1 1] := fun v ↦ by
    rw [exNotDPolAuto₂, AffineEquiv.trans_apply, translateEquiv2_apply, affineEquivOfMat2_apply,
      exNotDPolM₂_def]
    exact vec2_ext (by simp [mul_comm]) (by simp [mul_comm])
  refine ⟨hform, ?_, ?_, ?_⟩
  · rw [hform, exNotDPolM₂_def, exNotDPolA₃_def]
    exact vec2_eq_of_real (by simp [-dyadicToReal_apply]) (by simp [-dyadicToReal_apply])
  · rw [hform, exNotDPolM₂_def, exNotDPolA₁_def]
    exact vec2_eq_of_real
      (by simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)
      (by simp [-dyadicToReal_apply])
  · rw [hform, exNotDPolM₂_def, exNotDPolA₂_def]
    exact vec2_eq_of_real
      (by simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)
      (by simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)

private lemma exNotDPolG_edge_invariant {p : Fin 2 → DyadicRat} (hp : p ∈ exNotDPolG) :
    0 ≤ p 1 ∧ (p 1 = 0 → ∃ d : DyadicRat, p 0 = 3 * d) := by
  refine dyadicClosure_induction (S := {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂, exNotDPolA₃})
    (p := fun z ↦ 0 ≤ z 1 ∧ (z 1 = 0 → ∃ d : DyadicRat, z 0 = 3 * d)) (fun z hz ↦ ?_)
    (fun a b ⟨ha1, ha0⟩ ⟨hb1, hb0⟩ ↦ ⟨dyadicMid_nonneg ha1 hb1, fun hm ↦ by
      obtain ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := (dyadicMid_eq_zero_of_nonneg ha1 hb1 hm).imp ha0 hb0
      exact ⟨dyadicHalf * (d₁ + d₂),
        by rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd₁, hd₂]; ring⟩⟩) hp
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨le_rfl, fun _ ↦ ⟨0, by simp⟩⟩,
    ⟨dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
      fun h ↦ absurd (congrArg dyadicToReal h)
        (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩,
    ⟨le_rfl, fun _ ↦ ⟨1, by simp⟩⟩,
    ⟨zero_le_one, fun h ↦ absurd (congrArg dyadicToReal h) (by simp [-dyadicToReal_apply])⟩]

private lemma exNotDPol_one_two_notMem_G :
    (![1, 0] : Fin 2 → DyadicRat) ∉ exNotDPolG ∧
    (![2, 0] : Fin 2 → DyadicRat) ∉ exNotDPolG :=
  ⟨fun h ↦ let ⟨d, hd⟩ := (exNotDPolG_edge_invariant h).2 rfl
    not_odd_mul_eq_one (m := 3) (by decide) (by omega) (d := d) (by simpa using hd.symm),
   fun h ↦ let ⟨d, hd⟩ := (exNotDPolG_edge_invariant h).2 rfl
    not_odd_mul_eq_one (m := 3) (by decide) (by omega) (d := dyadicHalf * d) (by
      have h1 := congrArg (dyadicHalf * ·) (by simpa using hd : (2 : DyadicRat) = 3 * d)
      rw [dyadicHalf_mul_two] at h1; linear_combination h1.symm)⟩

/-- Every triple from $\{A_0, A_1, A_2, A_3\}$ generates an algebraic dyadic simplex;
$\{A_0, A_1, A_2\}$ and $\{A_0, A_2, A_3\}$ are non-geometric (missing $(1, 0)$ and $(2, 0)$),
whereas $\{A_0, A_1, A_3\}$ and $\{A_1, A_2, A_3\}$ are geometric. -/
theorem exNotDPol_triples :
    Nonempty (DyadicGroupoidEquiv
        (dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}) (stdDyadicSimplex 2)) ∧
    Nonempty (DyadicGroupoidEquiv
        (dyadicClosure {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃}) (stdDyadicSimplex 2)) ∧
    Nonempty (DyadicGroupoidEquiv
        (dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃}) (stdDyadicSimplex 2)) ∧
    Nonempty (DyadicGroupoidEquiv
        (dyadicClosure {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃}) (stdDyadicSimplex 2)) ∧
    (![1, 0] ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ∧
      ![2, 0] ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ∧
      ![1, 0] ∉ dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ∧
      ![2, 0] ∉ dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ∧
      ¬ IsGeometricDyadic
        (dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} : Set (Fin 2 → DyadicRat))) ∧
    (![1, 0] ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃} ∧
      ![2, 0] ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃} ∧
      ![1, 0] ∉ dyadicClosure {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃} ∧
      ![2, 0] ∉ dyadicClosure {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃} ∧
      ¬ IsGeometricDyadic
        (dyadicClosure {exNotDPolA₀, exNotDPolA₂, exNotDPolA₃} : Set (Fin 2 → DyadicRat))) ∧
    IsGeometricDyadic
      (dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃} : Set (Fin 2 → DyadicRat)) ∧
    IsGeometricDyadic
      (dyadicClosure {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} : Set (Fin 2 → DyadicRat)) := by
  have h10 : (![1, 0] : Fin 2 → DyadicRat) ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₂} := by
    rw [exNotDPolA₀_eq_zero, mem_dyadicConvHull_segment_zero_iff]
    exact ⟨1 / 3, by norm_num, by norm_num,
      by ext i; fin_cases i <;> simp [dyadicToReal_ofNat, -dyadicToReal_apply]⟩
  have h20 : (![2, 0] : Fin 2 → DyadicRat) ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₂} := by
    rw [exNotDPolA₀_eq_zero, mem_dyadicConvHull_segment_zero_iff]
    exact ⟨2 / 3, by norm_num, by norm_num,
      by ext i; fin_cases i <;> simp [dyadicToReal_ofNat, -dyadicToReal_apply]⟩
  have mkNGeom : ∀ {S : Set (Fin 2 → DyadicRat)},
      {exNotDPolA₀, exNotDPolA₂} ⊆ S → dyadicClosure S ≤ exNotDPolG →
      ![1, 0] ∈ dyadicConvHull S ∧ ![2, 0] ∈ dyadicConvHull S ∧
        ![1, 0] ∉ dyadicClosure S ∧ ![2, 0] ∉ dyadicClosure S ∧
        ¬ IsGeometricDyadic (dyadicClosure S : Set (Fin 2 → DyadicRat)) :=
    fun {S} hS hle ↦ ⟨dyadicConvHull_mono hS h10, dyadicConvHull_mono hS h20,
      fun h ↦ exNotDPol_one_two_notMem_G.1 (hle h), fun h ↦ exNotDPol_one_two_notMem_G.2 (hle h),
      fun hg ↦ exNotDPol_one_two_notMem_G.1 (hle (by
        change (![1, 0] : Fin 2 → DyadicRat) ∈ (dyadicClosure S : Set _)
        rw [hg, dyadicConvHull_dyadicClosure]; exact dyadicConvHull_mono hS h10))⟩
  have hdet0 : ∀ {a b c : Fin 2 → DyadicRat},
      dyadicToReal (b 0 - a 0) * dyadicToReal (c 1 - a 1) -
        dyadicToReal (c 0 - a 0) * dyadicToReal (b 1 - a 1) ≠ 0 →
      Nonempty (DyadicGroupoidEquiv (dyadicClosure {a, b, c}) (stdDyadicSimplex 2)) :=
    fun h ↦ dyadicGroupoidEquiv_std2_of_det2_ne (det2_ne_zero_of_real h)
  refine ⟨hdet0 (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
    hdet0 (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
    hdet0 (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num),
    hdet0 (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num),
    mkNGeom (by rintro z (rfl | rfl) <;> simp)
      (dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)),
    mkNGeom (by rintro z (rfl | rfl) <;> simp)
      (dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)),
    isGeometricDyadic_tri_of_affineEquiv exNotDPolAuto₁
      exNotDPolAuto₁_spec.2.1 exNotDPolAuto₁_spec.2.2.1 exNotDPolAuto₁_spec.2.2.2,
    by rw [show ({exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} : Set _) =
        {exNotDPolA₃, exNotDPolA₁, exNotDPolA₂} by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
       exact isGeometricDyadic_tri_of_affineEquiv exNotDPolAuto₂
         exNotDPolAuto₂_spec.2.1 exNotDPolAuto₂_spec.2.2.1 exNotDPolAuto₂_spec.2.2.2⟩

private lemma mem_convHull_exNotDPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ↔
      0 ≤ p 1 ∧ p 1 ≤ 3 * p 0 ∧ 3 * p 0 + 2 * p 1 ≤ 9 := by
  rw [exNotDPolA₀_eq_zero, Set.pair_comm exNotDPolA₁ exNotDPolA₂,
    mem_dyadicConvHull_tri_zero_iff (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [exNotDPolA₂_zero, exNotDPolA₂_one, exNotDPolA₁_zero, exNotDPolA₁_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_convHull_aff_top :
    dyadicAffineHull (dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}) = ⊤ :=
  dyadicAffineHull_eq_top_of_unit_steps (a := ![1, 0]) (b := ![2, 0]) (c := ![1, 1])
    (mem_convHull_exNotDPol_iff.mpr ⟨le_rfl,
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
    (mem_convHull_exNotDPol_iff.mpr ⟨le_rfl,
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
    (mem_convHull_exNotDPol_iff.mpr ⟨zero_le_one,
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
    (vec2_ext (by simp; ring) (by simp)) (vec2_ext (by simp) (by simp))
private lemma mem_interior_convHull_exNotDPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicInterior (dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}) ↔
      0 < p 1 ∧ p 1 < 3 * p 0 ∧ 3 * p 0 + 2 * p 1 < 9 := by
  have hset : ({exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} : Set (Fin 2 → DyadicRat)) =
      {0, exNotDPolA₂, exNotDPolA₁} := by rw [exNotDPolA₀_eq_zero, Set.pair_comm]
  rw [hset, mem_dyadicInterior_tri_zero_iff
    (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))
    (hset ▸ exNotDPol_convHull_aff_top)]
  simp only [exNotDPolA₂_zero, exNotDPolA₂_one, exNotDPolA₁_zero, exNotDPolA₁_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_T₁_eq :
    (dyadicClosure {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃} : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃} :=
  dyadicConvHull_dyadicClosure _ ▸ exNotDPol_triples.2.2.2.2.2.2.1
private lemma exNotDPol_T₂_eq :
    (dyadicClosure {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} :=
  dyadicConvHull_dyadicClosure _ ▸ exNotDPol_triples.2.2.2.2.2.2.2
private lemma mem_T₁_exNotDPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃} ↔
      p 1 ≤ 3 * p 0 ∧ p 0 ≤ p 1 ∧ p 0 ≤ 1 := by
  rw [exNotDPolA₀_eq_zero, Set.pair_comm exNotDPolA₁ exNotDPolA₃,
    mem_dyadicConvHull_tri_zero_iff (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [exNotDPolA₃_zero, exNotDPolA₃_one, exNotDPolA₁_zero, exNotDPolA₁_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_T₂_translate_eq :
    (translateEquiv2 exNotDPolA₃) '' ({0, ![2, -1], ![0, 2]} : Set (Fin 2 → DyadicRat)) =
      {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} := by
  let tr := translateEquiv2 exNotDPolA₃
  have htr : ∀ q, tr q = q + exNotDPolA₃ := fun q ↦ translateEquiv2_apply _ q
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    show tr 0 = exNotDPolA₃ from htr 0 ▸ vec2_ext (by simp) (by simp),
    show tr ![2, -1] = exNotDPolA₂ from htr _ ▸ vec2_eq_of_real
      (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num) (by simp [-dyadicToReal_apply]),
    show tr ![0, 2] = exNotDPolA₁ from htr _ ▸ vec2_eq_of_real
      (by simp [-dyadicToReal_apply]) (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)]
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
private lemma mem_T₂_exNotDPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} ↔
      1 ≤ p 0 ∧ 3 ≤ p 0 + 2 * p 1 ∧ 3 * p 0 + 2 * p 1 ≤ 9 := by
  let tr := translateEquiv2 exNotDPolA₃
  have hiff : p ∈ dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} ↔
      tr.symm p ∈ dyadicConvHull ({0, ![2, -1], ![0, 2]} : Set (Fin 2 → DyadicRat)) := by
    rw [← exNotDPol_T₂_translate_eq, ← image_dyadicConvHull_of_affineEquiv tr]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ (tr.symm_apply_apply q).symm ▸ hq,
      fun h ↦ ⟨tr.symm p, h, tr.apply_symm_apply p⟩⟩
  rw [hiff, mem_dyadicConvHull_tri_zero_iff
    (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [show tr.symm p 0 = p 0 - 1 by simp [tr, translateEquiv2_symm_apply],
    show tr.symm p 1 = p 1 - 1 by simp [tr, translateEquiv2_symm_apply],
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_T₂_interior_of_strict {p : Fin 2 → DyadicRat}
    (hp1 : 1 < p 0) (hp2 : 3 < p 0 + 2 * p 1) (hp3 : 3 * p 0 + 2 * p 1 < 9) :
    p ∈ dyadicInterior (dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃}) := by
  let S₀ : Set (Fin 2 → DyadicRat) := {0, ![2, -1], ![0, 2]}
  have hD : (0 : DyadicRat) < (![2, -1] : Fin 2 → DyadicRat) 0 * ![0, 2] 1 -
      ![0, 2] 0 * ![2, -1] 1 := dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])
  have haff₀ : dyadicAffineHull (dyadicConvHull S₀) = ⊤ :=
    dyadicAffineHull_eq_top_of_std_mem (subset_dyadicConvHull (by simp [S₀]))
      ((mem_dyadicConvHull_tri_zero_iff hD _).mpr ⟨by simp, by simp,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
      ((mem_dyadicConvHull_tri_zero_iff hD _).mpr ⟨by simp, by simp,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩)
  let tr := translateEquiv2 exNotDPolA₃
  rw [← tr.apply_symm_apply p, ← show tr '' dyadicConvHull S₀ =
      dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} by
    rw [image_dyadicConvHull_of_affineEquiv tr, exNotDPol_T₂_translate_eq],
    mem_dyadicInterior_affineEquiv_iff, mem_dyadicInterior_tri_zero_iff hD haff₀]
  simp only [show tr.symm p 0 = p 0 - 1 by simp [tr, translateEquiv2_symm_apply],
    show tr.symm p 1 = p 1 - 1 by simp [tr, translateEquiv2_symm_apply],
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_bottom_closure_eq :
    (dyadicClosure {exNotDPolA₀, exNotDPolA₂} : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ 1 ∧ p 0 = 3 * d} := by
  have himg : scaleXMap 3 '' ({0, 1} : Set DyadicRat) = {exNotDPolA₀, exNotDPolA₂} := by
    rw [Set.image_insert_eq, Set.image_singleton,
      show scaleXMap 3 0 = exNotDPolA₀ by ext i; fin_cases i <;> simp,
      show scaleXMap 3 1 = exNotDPolA₂ by ext i; fin_cases i <;> simp]
  exact himg ▸ scaleX_closure_interval
    ((dyadicClosure_pair_eq_interval_iff (a := (0 : DyadicRat)) (b := 1) zero_lt_one).mpr
      (by simp))
private lemma exNotDPol_edge01_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exNotDPolA₀, exNotDPolA₁} ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 3 * p 0 := by
  rw [mem_dyadicConvHull_pair_of_y_lt
    (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [exNotDPolA₀_zero, exNotDPolA₀_one, exNotDPolA₁_zero, exNotDPolA₁_one,
    sub_zero, mul_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
private lemma exNotDPol_edge12_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exNotDPolA₁, exNotDPolA₂} ↔
      0 ≤ p 1 ∧ p 1 ≤ 3 ∧ 3 * p 0 + 2 * p 1 = 9 := by
  rw [Set.pair_comm, mem_dyadicConvHull_pair_of_y_lt
    (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [exNotDPolA₂_zero, exNotDPolA₂_one, exNotDPolA₁_zero, exNotDPolA₁_one, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩
private lemma exNotDPolG_subset_convHull :
    (exNotDPolG : Set (Fin 2 → DyadicRat)) ⊆
      dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} := fun _ hp ↦ by
  have h := dyadicClosure_subset_dyadicConvHull _ hp
  rw [mem_dyadicConvHull_iff, realConvHull_def] at h ⊢
  refine convexHull_min ?_ (convex_convexHull ℝ _) h
  rintro _ ⟨z, rfl | rfl | rfl | rfl, rfl⟩
  exacts [subset_convexHull ℝ _ ⟨_, by simp, rfl⟩, subset_convexHull ℝ _ ⟨_, by simp, rfl⟩,
    subset_convexHull ℝ _ ⟨_, by simp, rfl⟩, mem_convHull_exNotDPol_iff.mpr ⟨zero_le_one,
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩]

/-- Exact set characterization of `exNotDPolG` (`Ex:notdpol`, line 652). -/
theorem exNotDPolG_eq_union :
    (exNotDPolG : Set (Fin 2 → DyadicRat)) =
      dyadicInterior (dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}) ∪
        dyadicConvHull {exNotDPolA₀, exNotDPolA₁} ∪
        dyadicConvHull {exNotDPolA₁, exNotDPolA₂} ∪
        (dyadicClosure {exNotDPolA₀, exNotDPolA₂} : Set (Fin 2 → DyadicRat)) ∧
    (dyadicClosure {exNotDPolA₀, exNotDPolA₂} : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat |
        p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ 1 ∧ p 0 = 3 * d} := by
  refine ⟨Set.Subset.antisymm ?_ ?_, exNotDPol_bottom_closure_eq⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_convHull_exNotDPol_iff.mp (exNotDPolG_subset_convHull hp)
    rcases eq_or_lt_of_le h1 with h1_eq | h1_lt
    · right; rw [exNotDPol_bottom_closure_eq]
      obtain ⟨d, hd⟩ := (exNotDPolG_edge_invariant hp).2 h1_eq.symm
      exact ⟨h1_eq.symm, d, by linarith [h2, h1_eq], by linarith [h3, h1_eq], hd⟩
    · rcases eq_or_lt_of_le h2 with h2_eq | h2_lt
      · exact Or.inl (Or.inl (Or.inr
          (exNotDPol_edge01_iff.mpr ⟨by linarith, by linarith, h2_eq⟩)))
      · rcases eq_or_lt_of_le h3 with h3_eq | h3_lt
        · exact Or.inl (Or.inr (exNotDPol_edge12_iff.mpr ⟨h1, by linarith, h3_eq⟩))
        · exact Or.inl (Or.inl (Or.inl
            (mem_interior_convHull_exNotDPol_iff.mpr ⟨h1_lt, h2_lt, h3_lt⟩)))
  · have hT₁_sub : dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₃} ⊆
        (exNotDPolG : Set (Fin 2 → DyadicRat)) :=
      exNotDPol_T₁_eq ▸ dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)
    have hT₂_sub : dyadicConvHull {exNotDPolA₁, exNotDPolA₂, exNotDPolA₃} ⊆
        (exNotDPolG : Set (Fin 2 → DyadicRat)) :=
      exNotDPol_T₂_eq ▸ dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)
    rintro p (((hp_int | hp01) | hp12) | hp02)
    · obtain ⟨hp1, hp2, hp3⟩ := mem_interior_convHull_exNotDPol_iff.mp hp_int
      by_cases hA : p 0 ≤ p 1 ∧ p 0 ≤ 1
      · exact hT₁_sub (mem_T₁_exNotDPol_iff.mpr ⟨hp2.le, hA.1, hA.2⟩)
      · by_cases hB : 1 ≤ p 0 ∧ 3 ≤ p 0 + 2 * p 1
        · exact hT₂_sub (mem_T₂_exNotDPol_iff.mpr ⟨hB.1, hB.2, hp3.le⟩)
        · have hyx : p 1 < p 0 :=
            not_le.mp fun hxy ↦ hA ⟨hxy, le_of_not_gt fun hx1 ↦ hB ⟨hx1.le, by linarith⟩⟩
          have hxy3 : p 0 + 2 * p 1 < 3 :=
            not_le.mp fun hge ↦ hB ⟨le_of_not_gt fun hx1 ↦ hA ⟨by linarith, hx1.le⟩, hge⟩
          let xR := dyadicToReal (p 0); let yR := dyadicToReal (p 1)
          have hyR : 0 < yR := map_zero dyadicToReal ▸ dyadicToReal_lt_iff.mpr hp1
          have hyxR : yR < xR := dyadicToReal_lt_iff.mpr hyx
          have hxy3R : xR + 2 * yR < 3 := by
            have h := dyadicToReal_lt_iff.mpr hxy3
            simp only [map_add, map_mul, dyadicToReal_ofNat] at h; exact h
          have hd1 : 0 < xR + 2 * yR := by linarith
          have hd2 : 0 < 3 * xR + 2 * yR := by linarith
          obtain ⟨t, ht1, ht2⟩ := exists_dyadicRat_between (show 3 / (xR + 2 * yR) <
            9 / (3 * xR + 2 * yR) by rw [div_lt_div_iff₀ hd1 hd2]; nlinarith)
          have ha := (div_lt_iff₀ hd1).mp ht1; have hb := (lt_div_iff₀ hd2).mp ht2
          have hC0 : dyadicToReal (exNotDPolA₀ 0 + (t • (p - exNotDPolA₀)) 0) =
              dyadicToReal t * xR := by simp [xR]
          have hC1 : dyadicToReal ((exNotDPolA₀ + t • (p - exNotDPolA₀)) 1) =
              dyadicToReal t * yR := by simp [yR]
          exact mem_dyadicClosure_of_ray_into_interior (base := exNotDPolA₀)
            (subset_dyadicClosure _ (by simp))
            (det2_ne_zero_of_real (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num))
            hT₂_sub (lt_trans ((one_lt_div hd1).mpr hxy3R) ht1)
            (exNotDPol_T₂_interior_of_strict
              (dyadic_lt (by rw [map_one, Pi.add_apply, hC0]; nlinarith))
              (dyadic_lt (by
                rw [Pi.add_apply, map_add, map_mul, hC0, hC1]
                simp only [dyadicToReal_ofNat]; linarith))
              (dyadic_lt (by
                rw [Pi.add_apply, map_add, map_mul, map_mul, hC0, hC1]
                simp only [dyadicToReal_ofNat]; linarith)))
    exacts [hT₁_sub (dyadicConvHull_mono (by rintro z (rfl | rfl) <;> simp) hp01),
      hT₂_sub (dyadicConvHull_mono (by rintro z (rfl | rfl) <;> simp) hp12),
      dyadicClosure_mono (by rintro z (rfl | rfl) <;> simp) hp02]

/-- Affine, convex, interior, and extreme-point hulls of `exNotDPolG` (`Ex:notdpol` & Ex. 4.4). -/
theorem exNotDPolG_hulls :
    dyadicAffineHull (exNotDPolG : Set (Fin 2 → DyadicRat)) = ⊤ ∧
    dyadicConvHull (exNotDPolG : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂} ∧
    dyadicInterior (exNotDPolG : Set (Fin 2 → DyadicRat)) =
      dyadicInterior (dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}) ∧
    (realConvHull (exNotDPolG : Set (Fin 2 → DyadicRat))).extremePoints ℝ =
      {dyadicToRealVec 2 exNotDPolA₀, dyadicToRealVec 2 exNotDPolA₁,
        dyadicToRealVec 2 exNotDPolA₂} ∧
    dyadicDim (exNotDPolG : Set (Fin 2 → DyadicRat)) = 2 := by
  have memInt : ∀ a b : DyadicRat, 0 < b → b < 3 * a → 3 * a + 2 * b < 9 →
      (![a, b] : Fin 2 → DyadicRat) ∈ (exNotDPolG : Set (Fin 2 → DyadicRat)) := fun a b h1 h2 h3 ↦
    exNotDPolG_eq_union.1.symm ▸ Or.inl (Or.inl (Or.inl
      (mem_interior_convHull_exNotDPol_iff.mpr ⟨h1, h2, h3⟩)))
  have haff : dyadicAffineHull (exNotDPolG : Set (Fin 2 → DyadicRat)) = ⊤ :=
    dyadicAffineHull_eq_top_of_unit_steps (a := exNotDPolA₃) (subset_dyadicClosure _ (by simp))
      (memInt 2 1 zero_lt_one
        (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num))
        (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)))
      (memInt 1 2 (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))
        (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num))
        (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)))
      (vec2_ext (by simp [exNotDPolA₃_zero]; ring) (by simp [exNotDPolA₃_one]))
      (vec2_ext (by simp [exNotDPolA₃_zero]) (by simp [exNotDPolA₃_one]; ring))
  have hrc := realConvHull_eq_of_subset_dyadicConvHull exNotDPolG_subset_convHull
    fun _ hz ↦ subset_dyadicClosure _ (by rcases hz with rfl | rfl | rfl <;> simp)
  have hdet12 : det2 (exNotDPolA₁ - exNotDPolA₀) (exNotDPolA₂ - exNotDPolA₀) ≠ 0 :=
    det2_ne_zero_of_real (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])
  have hdim : dyadicDim (exNotDPolG : Set (Fin 2 → DyadicRat)) = 2 := by
    rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← realConvHull_def,
      hrc, realConvHull_def, affineSpan_convexHull, direction_affineSpan, ← dyadicDim_def]
    exact dyadicDim_triangle hdet12
  exact ⟨haff, by ext p; rw [mem_dyadicConvHull_iff, mem_dyadicConvHull_iff, hrc,
      realConvHull_dyadicConvHull],
    by ext p; simp only [mem_dyadicInterior_iff, haff, exNotDPol_convHull_aff_top, hrc,
      AffineSubspace.mem_top, true_and], hrc ▸ extremePoints_triangle hdet12, hdim⟩

/-- **Example 4.4**: `exNotDPolG` is a dyadic semipolytope sharing the interior and vertices of
`dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}`. -/
theorem exNotDPolG_isDyadicSemipolytope :
    IsDyadicSemipolytope (exNotDPolG : Set (Fin 2 → DyadicRat)) := by
  refine ⟨fun a b ha hb ↦ exNotDPolG.mid_mem ha hb,
    dyadicConvHull {exNotDPolA₀, exNotDPolA₁, exNotDPolA₂}, isDyadicPolytope_triangle,
    exNotDPolG_subset_convHull, ?_, exNotDPolG_hulls.2.2.1⟩
  rw [← exNotDPolG_hulls.2.1, realConvHull_dyadicConvHull, exNotDPolG_hulls.2.2.2.1]
  rintro _ (rfl | rfl | rfl) <;> exact ⟨_, subset_dyadicClosure _ (by simp), rfl⟩

/-- `exNotDPolG` is not a dyadic polytope, and is not isomorphic as a `DyadicGroupoid` to any
dyadic polytope in any $\mathbb{D}^m$ (`Ex:notdpol`, lines 652–657). -/
theorem exNotDPolG_not_isDyadicPolytope_and_not_equiv :
    ¬ IsDyadicPolytope (exNotDPolG : Set (Fin 2 → DyadicRat)) ∧
    ∀ (m : ℕ) (P : Set (Fin m → DyadicRat)) (hP : IsDyadicPolytope P),
      IsEmpty (DyadicGroupoidEquiv exNotDPolG hP.toDyadicGroupoid) := by
  have hnot_geom : ¬ IsGeometricDyadic (exNotDPolG : Set (Fin 2 → DyadicRat)) := fun hg ↦
    exNotDPol_one_two_notMem_G.1 (by
      change (![1, 0] : Fin 2 → DyadicRat) ∈ (exNotDPolG : Set (Fin 2 → DyadicRat))
      rw [hg, exNotDPolG_hulls.2.1]
      exact mem_convHull_exNotDPol_iff.mpr ⟨le_rfl,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]),
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
  obtain ⟨a₁, k₁, hS₁⟩ := exists_subsimplex_of_isGeometric_dyadicDim two_pos
    ⟨exNotDPolA₀, subset_dyadicClosure _ (by simp)⟩ exNotDPol_triples.2.2.2.2.2.2.1
    (exNotDPol_T₁_eq ▸ dyadicDim_triangle
      (det2_ne_zero_of_real (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)))
  exact ⟨fun hP ↦ hnot_geom hP.2.1, fun m P hP ↦ ⟨fun φ ↦
    not_equiv_polytope_of_contains_full_simplex exNotDPolG_hulls.2.2.2.2 hnot_geom
      ⟨a₁, k₁, hS₁.trans (dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp))⟩ hP φ⟩⟩

/-! ### Example `Ex:qpol` (`arXiv:2403.17028v1`, lines 675–725) -/

/-- Vertex $A_0 = (0, 0)$ of Example `Ex:qpol`. -/
def exQPolA₀ : Fin 2 → DyadicRat := ![0, 0]
theorem exQPolA₀_def : exQPolA₀ = ![0, 0] := by rfl
@[simp] theorem exQPolA₀_zero : exQPolA₀ 0 = 0 := by rfl
@[simp] theorem exQPolA₀_one : exQPolA₀ 1 = 0 := by rfl
private lemma exQPolA₀_eq_zero : exQPolA₀ = 0 := vec2_ext rfl rfl

/-- Vertex $A_1 = (0, 1)$ of Example `Ex:qpol`. -/
def exQPolA₁ : Fin 2 → DyadicRat := ![0, 1]
theorem exQPolA₁_def : exQPolA₁ = ![0, 1] := by rfl
@[simp] theorem exQPolA₁_zero : exQPolA₁ 0 = 0 := by rfl
@[simp] theorem exQPolA₁_one : exQPolA₁ 1 = 1 := by rfl

/-- Vertex $A_2 = (9, 0)$ of Example `Ex:qpol`. -/
def exQPolA₂ : Fin 2 → DyadicRat := ![9, 0]
theorem exQPolA₂_def : exQPolA₂ = ![9, 0] := by rfl
@[simp] theorem exQPolA₂_zero : exQPolA₂ 0 = 9 := by rfl
@[simp] theorem exQPolA₂_one : exQPolA₂ 1 = 0 := by rfl

/-- Bottom-wall generator $D = (3, 0)$ of Example `Ex:qpol`. -/
def exQPolD : Fin 2 → DyadicRat := ![3, 0]
theorem exQPolD_def : exQPolD = ![3, 0] := by rfl
@[simp] theorem exQPolD_zero : exQPolD 0 = 3 := by rfl
@[simp] theorem exQPolD_one : exQPolD 1 = 0 := by rfl

/-- Interior generator $E = (1, 1/2)$ of Example `Ex:qpol`. -/
def exQPolE : Fin 2 → DyadicRat := ![1, dyadicHalf]
theorem exQPolE_def : exQPolE = ![1, dyadicHalf] := by rfl
@[simp] theorem exQPolE_zero : exQPolE 0 = 1 := by rfl
@[simp] theorem exQPolE_one : exQPolE 1 = dyadicHalf := by rfl

/-- The bottom wall $G = \{(3d, 0) \mid 0 \le d \le 3,\ d \in \mathbb{D}\}$ of `exQPolS`. -/
def exQPolBottomWall : Set (Fin 2 → DyadicRat) :=
  {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ 3 ∧ p 0 = 3 * d}
theorem exQPolBottomWall_def :
    exQPolBottomWall =
      {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ 3 ∧ p 0 = 3 * d} := by rfl
@[simp] theorem mem_exQPolBottomWall_iff {p : Fin 2 → DyadicRat} :
    p ∈ exQPolBottomWall ↔ p 1 = 0 ∧ ∃ d : DyadicRat, 0 ≤ d ∧ d ≤ 3 ∧ p 0 = 3 * d := by rfl

private lemma exQPolA₀_mem_bottomWall : exQPolA₀ ∈ exQPolBottomWall :=
  ⟨rfl, 0, le_rfl, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), by simp⟩
private lemma exQPolA₂_mem_bottomWall : exQPolA₂ ∈ exQPolBottomWall :=
  ⟨rfl, 3, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), le_rfl,
    dyadicToReal_injective (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩

/-- The semipolytope $S$ of Example `Ex:qpol`. -/
noncomputable def exQPolS : Set (Fin 2 → DyadicRat) :=
  dyadicInterior (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) ∪
    dyadicConvHull {exQPolA₀, exQPolA₁} ∪
    dyadicConvHull {exQPolA₁, exQPolA₂} ∪ exQPolBottomWall
theorem exQPolS_def :
    exQPolS = dyadicInterior (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) ∪
      dyadicConvHull {exQPolA₀, exQPolA₁} ∪ dyadicConvHull {exQPolA₁, exQPolA₂} ∪
      exQPolBottomWall := by rfl
@[simp] theorem mem_exQPolS_iff {p : Fin 2 → DyadicRat} :
    p ∈ exQPolS ↔ p ∈ dyadicInterior (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) ∨
      p ∈ dyadicConvHull {exQPolA₀, exQPolA₁} ∨ p ∈ dyadicConvHull {exQPolA₁, exQPolA₂} ∨
      p ∈ exQPolBottomWall := by simp only [exQPolS_def, Set.mem_union]; tauto

/-- The $x$-axis as an affine $\mathbb{D}$-subspace of $\mathbb{D}^2$. -/
def exQPolXAxis : AffineSubspace DyadicRat (Fin 2 → DyadicRat) :=
  dyadicAffineHull {exQPolA₀, ![1, 0]}
theorem exQPolXAxis_def : exQPolXAxis = dyadicAffineHull {exQPolA₀, ![1, 0]} := by rfl

private lemma mem_convHull_exQPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂} ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + 9 * p 1 ≤ 9 := by
  rw [exQPolA₀_eq_zero, Set.pair_comm exQPolA₁ exQPolA₂,
    mem_dyadicConvHull_tri_zero_iff (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  simp only [exQPolA₂_zero, exQPolA₂_one, exQPolA₁_zero, exQPolA₁_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma exQPol_convHull_aff_top :
    dyadicAffineHull (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) = ⊤ :=
  dyadicAffineHull_eq_top_of_std_mem
    (mem_convHull_exQPol_iff.mpr
      ⟨le_rfl, le_rfl, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩)
    (mem_convHull_exQPol_iff.mpr
      ⟨zero_le_one, le_rfl, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩)
    (mem_convHull_exQPol_iff.mpr ⟨le_rfl, zero_le_one, by simp⟩)

private lemma mem_interior_convHull_exQPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicInterior (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) ↔
      0 < p 0 ∧ 0 < p 1 ∧ p 0 + 9 * p 1 < 9 := by
  have hset : ({exQPolA₀, exQPolA₁, exQPolA₂} : Set (Fin 2 → DyadicRat)) =
      {0, exQPolA₂, exQPolA₁} := by rw [exQPolA₀_eq_zero, Set.pair_comm]
  rw [hset, mem_dyadicInterior_tri_zero_iff
    (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))
    (hset ▸ exQPol_convHull_aff_top)]
  simp only [exQPolA₂_zero, exQPolA₂_one, exQPolA₁_zero, exQPolA₁_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma exQPol_edge01_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exQPolA₀, exQPolA₁} ↔ p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  rw [mem_dyadicConvHull_pair_of_y_lt zero_lt_one]
  simp only [exQPolA₀_zero, exQPolA₀_one, exQPolA₁_zero, exQPolA₁_one,
    sub_zero, mul_one, mul_zero]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩⟩

private lemma exQPol_edge12_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicConvHull {exQPolA₁, exQPolA₂} ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p 0 + 9 * p 1 = 9 := by
  rw [Set.pair_comm, mem_dyadicConvHull_pair_of_y_lt zero_lt_one]
  simp only [exQPolA₂_zero, exQPolA₂_one, exQPolA₁_zero, exQPolA₁_one, sub_zero, mul_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

private lemma exQPolS_subset_convHull :
    exQPolS ⊆ dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂} := fun z hz ↦ by
  rcases mem_exQPolS_iff.mp hz with h | h | h | ⟨hz1, d, hd0, _, hz0⟩
  · obtain ⟨h1, h2, h3⟩ := mem_interior_convHull_exQPol_iff.mp h
    exact mem_convHull_exQPol_iff.mpr ⟨h1.le, h2.le, h3.le⟩
  · obtain ⟨h1, h2, _⟩ := exQPol_edge01_iff.mp h
    exact mem_convHull_exQPol_iff.mpr ⟨h1.ge, h2, by linarith⟩
  · obtain ⟨h1, _, h3⟩ := exQPol_edge12_iff.mp h
    exact mem_convHull_exQPol_iff.mpr ⟨by linarith, h1, h3.le⟩
  · exact mem_convHull_exQPol_iff.mpr ⟨by linarith, hz1.ge, by linarith⟩

private lemma exQPolS_y_nonneg_and_zero_iff {z : Fin 2 → DyadicRat} (hz : z ∈ exQPolS) :
    0 ≤ z 1 ∧ (z ∈ exQPolBottomWall ↔ z 1 = 0) := by
  rcases mem_exQPolS_iff.mp hz with h | h | h | h
  · have h' := (mem_interior_convHull_exQPol_iff.mp h).2.1
    exact ⟨h'.le, fun hb ↦ absurd hb.1 h'.ne', fun hz1 ↦ absurd hz1 h'.ne'⟩
  · obtain ⟨hz0, hz1_0, _⟩ := exQPol_edge01_iff.mp h
    exact ⟨hz1_0, (·.1), fun hz1 ↦ ⟨hz1, 0, le_rfl,
      dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), by simp [hz0]⟩⟩
  · obtain ⟨hz1_0, _, hline⟩ := exQPol_edge12_iff.mp h
    exact ⟨hz1_0, (·.1), fun hz1 ↦
      ⟨hz1, 3, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), le_rfl, by linarith⟩⟩
  · exact ⟨h.1.ge, (·.1), fun _ ↦ h⟩

private lemma exQPolS_mid_mem {a b : Fin 2 → DyadicRat} (ha : a ∈ exQPolS) (hb : b ∈ exQPolS) :
    dyadicMid a b ∈ exQPolS := by
  obtain ⟨hm0, hm1, hm9⟩ := mem_convHull_exQPol_iff.mp
    ((dyadicConvHullGroupoid _).mid_mem (exQPolS_subset_convHull ha) (exQPolS_subset_convHull hb))
  rcases eq_or_lt_of_le hm1 with hm1_eq | hm1_lt
  · obtain ⟨⟨_, da, hda0, hda3, hda⟩, ⟨_, db, hdb0, hdb3, hdb⟩⟩ :=
      (dyadicMid_eq_zero_of_nonneg (exQPolS_y_nonneg_and_zero_iff ha).1
        (exQPolS_y_nonneg_and_zero_iff hb).1 hm1_eq.symm).imp
        (exQPolS_y_nonneg_and_zero_iff ha).2.mpr (exQPolS_y_nonneg_and_zero_iff hb).2.mpr
    have hhalf0 : (0 : DyadicRat) ≤ dyadicHalf :=
      dyadic_le (by rw [map_zero, dyadicToReal_dyadicHalf]; norm_num)
    exact mem_exQPolS_iff.mpr (Or.inr (Or.inr (Or.inr ⟨hm1_eq.symm, dyadicHalf * (da + db),
      mul_nonneg hhalf0 (add_nonneg hda0 hdb0),
      (dyadicToReal_injective (by
          simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num) :
        dyadicHalf * (3 + 3 : DyadicRat) = 3) ▸
        mul_le_mul_of_nonneg_left (add_le_add hda3 hdb3) hhalf0,
      by rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hda, hdb]; ring⟩)))
  · rcases eq_or_lt_of_le hm0 with hm0_eq | hm0_lt
    · exact mem_exQPolS_iff.mpr
        (Or.inr (Or.inl (exQPol_edge01_iff.mpr ⟨hm0_eq.symm, hm1, by linarith⟩)))
    · rcases eq_or_lt_of_le hm9 with hm9_eq | hm9_lt
      · exact mem_exQPolS_iff.mpr
          (Or.inr (Or.inr (Or.inl (exQPol_edge12_iff.mpr ⟨hm1, by linarith, hm9_eq⟩))))
      · exact mem_exQPolS_iff.mpr
          (Or.inl (mem_interior_convHull_exQPol_iff.mpr ⟨hm0_lt, hm1_lt, hm9_lt⟩))

/-- The `DyadicGroupoid` structure on `exQPolS`. -/
noncomputable def exQPolSGroupoid : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := exQPolS
  mid_mem' {_ _} ha hb := exQPolS_mid_mem ha hb
@[simp] theorem coe_exQPolSGroupoid :
    (exQPolSGroupoid : Set (Fin 2 → DyadicRat)) = exQPolS := by rfl

/-- The subtriangle $\{A_0, E, A_1\}$ of `exQPolS` has determinant $1$ and generates a geometric
dyadic simplex (`Ex:qpol`, line 676). -/
theorem exQPol_subsimplex_isGeometric :
    det2 (exQPolE - exQPolA₀) (exQPolA₁ - exQPolA₀) = 1 ∧
    IsGeometricDyadic
      (dyadicClosure {exQPolA₀, exQPolE, exQPolA₁} : Set (Fin 2 → DyadicRat)) := by
  refine ⟨dyadicToReal_injective (by
    rw [exQPolA₀_def, exQPolE_def, exQPolA₁_def, det2_eq]; simp [-dyadicToReal_apply]), ?_⟩
  let e : DyadicAffineEquiv 2 := affineEquivOfMat2 1 0 (-dyadicHalf) 1 (by simp)
  refine isGeometricDyadic_tri_of_affineEquiv e ?_ ?_ ?_ <;>
    · rw [show e = affineEquivOfMat2 1 0 (-dyadicHalf) 1 (by simp) from rfl,
        affineEquivOfMat2_apply]
      exact vec2_eq_of_real (by simp [-dyadicToReal_apply]) (by simp [-dyadicToReal_apply])

private lemma exQPol_subsimplex_aff_top :
    dyadicAffineHull (dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁}) = ⊤ := by
  have hm : ∀ x ∈ ({exQPolA₀, exQPolE, exQPolA₁} : Set (Fin 2 → DyadicRat)),
      x ∈ dyadicAffineHull (dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁}) :=
    fun _ hx ↦ subset_affineSpan _ _ (subset_dyadicConvHull hx)
  have h01 : (![0, 1] : Fin 2 → DyadicRat) ∈
      (dyadicAffineHull (dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁})).direction :=
    (vec2_ext (by simp [vsub_eq_sub]) (by simp [vsub_eq_sub]) : exQPolA₁ -ᵥ exQPolA₀ = ![0, 1]) ▸
      AffineSubspace.vsub_mem_direction (hm exQPolA₁ (by simp)) (hm exQPolA₀ (by simp))
  refine dyadicAffineHull_eq_top_of_basis_mem (hm exQPolA₀ (by simp)) ?_ h01
  rw [show (![1, 0] : Fin 2 → DyadicRat) = (exQPolE -ᵥ exQPolA₀) - dyadicHalf • ![0, 1] by
    ext i; fin_cases i <;> simp [vsub_eq_sub]]
  exact Submodule.sub_mem _ (AffineSubspace.vsub_mem_direction (hm exQPolE (by simp))
    (hm exQPolA₀ (by simp))) (Submodule.smul_mem _ _ h01)

private lemma mem_interior_subsimplex_exQPol_iff {p : Fin 2 → DyadicRat} :
    p ∈ dyadicInterior (dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁}) ↔
      0 < p 0 ∧ p 0 < 2 * p 1 ∧ p 0 + 2 * p 1 < 2 := by
  rw [exQPolA₀_eq_zero, mem_dyadicInterior_tri_zero_iff
    (dyadic_lt (by simp [-dyadicToReal_apply])) (exQPolA₀_eq_zero ▸ exQPol_subsimplex_aff_top)]
  simp only [exQPolE_zero, exQPolE_one, exQPolA₁_zero, exQPolA₁_one, ← dyadicToReal_lt_iff,
    map_zero, map_one, map_add, map_sub, map_mul, dyadicToReal_ofNat, dyadicToReal_dyadicHalf]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem exQPol_bottom_closure_eq :
    (dyadicClosure {exQPolA₀, exQPolA₂, exQPolD} : Set (Fin 2 → DyadicRat)) =
      exQPolBottomWall := by
  have himg : scaleXMap 3 '' ({0, 1, 3} : Set DyadicRat) = {exQPolA₀, exQPolA₂, exQPolD} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      show scaleXMap 3 0 = exQPolA₀ by ext i; fin_cases i <;> simp,
      show scaleXMap 3 1 = exQPolD by ext i; fin_cases i <;> simp,
      show scaleXMap 3 3 = exQPolA₂ from vec2_eq_of_real
        (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)
        (by simp [-dyadicToReal_apply])]
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  simpa [exQPolBottomWall_def, ← himg] using scaleX_closure_interval
    (dyadicInterval_three_gen zero_lt_one
      (dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))
      (Or.inl ((dyadicClosure_pair_eq_interval_iff zero_lt_one).mpr (by simp))))

private lemma exQPol_subsimplex_closure_eq :
    (dyadicClosure {exQPolA₀, exQPolE, exQPolA₁} : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁} :=
  dyadicConvHull_dyadicClosure _ ▸ exQPol_subsimplex_isGeometric.2

/-- The semipolytope `exQPolS` is generated as a `DyadicGroupoid` by the five points
$A_0, A_1, A_2, D, E$ (`Ex:qpol`, line 676). -/
theorem exQPolS_eq_dyadicClosure :
    (dyadicClosure {exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE} :
      Set (Fin 2 → DyadicRat)) = exQPolS := by
  let G := dyadicClosure {exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE}
  refine Set.Subset.antisymm ?_ ?_
  · rw [show (exQPolS : Set _) = (exQPolSGroupoid : Set _) from rfl, SetLike.coe_subset_coe,
      dyadicClosure_le]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> refine mem_exQPolS_iff.mpr ?_
    exacts [Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
      Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
      Or.inr (Or.inr (Or.inl (subset_dyadicConvHull (by simp)))),
      Or.inr (Or.inr (Or.inr ⟨rfl, 1, zero_le_one,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), by simp⟩)),
      Or.inl (mem_interior_convHull_exQPol_iff.mpr (by
        simp only [exQPolE_zero, exQPolE_one, ← dyadicToReal_lt_iff]
        simp [dyadicToReal_dyadicHalf, dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num))]
  · have hK_sub : dyadicConvHull {exQPolA₀, exQPolE, exQPolA₁} ⊆ (G : Set _) :=
      exQPol_subsimplex_closure_eq ▸ dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)
    have h01_sub : dyadicConvHull {exQPolA₀, exQPolA₁} ⊆ (G : Set _) := by
      rw [← dyadicClosure_pair_eq_segment_of_unit (m := 1) one_pos oddPart_one
        (p := 0) (q := 1) (r := 0) (s := 1) (by omega) (by ext i; fin_cases i <;> simp)]
      exact dyadicClosure_mono (by rintro z (rfl | rfl) <;> simp)
    have h12_sub : dyadicConvHull {exQPolA₁, exQPolA₂} ⊆ (G : Set _) := by
      rw [← dyadicClosure_pair_eq_segment_of_unit (m := 1) one_pos oddPart_one
        (p := 9) (q := -1) (r := 0) (s := -1) (by omega)
        (vec2_eq_of_real (by simp [-dyadicToReal_apply]) (by simp [-dyadicToReal_apply]))]
      exact dyadicClosure_mono (by rintro z (rfl | rfl) <;> simp)
    have hbot_sub : exQPolBottomWall ⊆ (G : Set _) :=
      exQPol_bottom_closure_eq ▸ dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)
    intro p hp
    rcases mem_exQPolS_iff.mp hp with hp_int | hp01 | hp12 | hpbot
    · obtain ⟨hp0, hp1, hp9⟩ := mem_interior_convHull_exQPol_iff.mp hp_int
      let xR := dyadicToReal (p 0); let yR := dyadicToReal (p 1)
      have hxR : 0 < xR := map_zero dyadicToReal ▸ dyadicToReal_lt_iff.mpr hp0
      have hyR : 0 < yR := map_zero dyadicToReal ▸ dyadicToReal_lt_iff.mpr hp1
      have h9R : xR + 9 * yR < 9 := by
        have h := dyadicToReal_lt_iff.mpr hp9
        simp only [map_add, map_mul, dyadicToReal_ofNat] at h; exact h
      have hd0 : 0 < 9 - xR := by linarith
      have hd1 : 0 < 9 - xR + 2 * yR := by linarith
      have hd2 : 0 < 9 - xR - 2 * yR := by linarith
      obtain ⟨t, ht1, ht2⟩ := exists_dyadicRat_between (max_lt
        ((one_lt_div hd0).mpr (by linarith)) (max_lt
          (by rw [div_lt_div_iff₀ hd1 hd0]; nlinarith : 9 / (9 - xR + 2 * yR) < 9 / (9 - xR))
          (by rw [div_lt_div_iff₀ hd2 hd0]; nlinarith : 7 / (9 - xR - 2 * yR) < 9 / (9 - xR))))
      have h2 := (div_lt_iff₀ hd1).mp
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht1)
      have h3 := (div_lt_iff₀ hd2).mp
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht1)
      have h4 := (lt_div_iff₀ hd0).mp ht2
      have hCR0 : dyadicToReal ((exQPolA₂ + t • (p - exQPolA₂)) 0) =
          9 - dyadicToReal t * (9 - xR) := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, exQPolA₂_zero,
          map_add, map_mul, map_sub, dyadicToReal_ofNat]
        change 9 + dyadicToReal t * (xR - 9) = _; ring
      have hCR1 : dyadicToReal ((exQPolA₂ + t • (p - exQPolA₂)) 1) = dyadicToReal t * yR := by
        simp [yR]
      exact mem_dyadicClosure_of_ray_into_interior (base := exQPolA₂)
        (subset_dyadicClosure _ (by simp))
        (det2_ne_zero_of_real (by simp [-dyadicToReal_apply])) hK_sub
        (lt_of_le_of_lt (le_max_left _ _) ht1)
        (mem_interior_subsimplex_exQPol_iff.mpr
          ⟨dyadic_lt (by rw [map_zero, hCR0]; linarith),
           dyadic_lt (by rw [map_mul, dyadicToReal_ofNat, hCR0, hCR1]; linarith),
           dyadic_lt (by rw [map_add, map_mul, dyadicToReal_ofNat, hCR0, hCR1]; linarith)⟩)
    exacts [h01_sub hp01, h12_sub hp12, hbot_sub hpbot]

private lemma exQPolS_aff_top : dyadicAffineHull exQPolS = ⊤ :=
  eq_top_iff.mpr (exQPol_subsimplex_aff_top ▸ affineSpan_mono DyadicRat (by
    rw [← exQPol_subsimplex_closure_eq, ← exQPolS_eq_dyadicClosure]
    exact dyadicClosure_mono (by rintro z (rfl | rfl | rfl) <;> simp)))

private lemma exQPolS_realConvHull_eq :
    realConvHull exQPolS = realConvHull (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) :=
  realConvHull_eq_of_subset_dyadicConvHull exQPolS_subset_convHull fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> refine mem_exQPolS_iff.mpr ?_
    exacts [Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
      Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
      Or.inr (Or.inr (Or.inl (subset_dyadicConvHull (by simp))))]

/-- **Example `Ex:qpol`**: `exQPolS` is a dyadic semipolytope whose convex $\mathbb{D}$-hull is
the closed dyadic triangle $\mathrm{conv}_{\mathbb{D}}\{A_0, A_1, A_2\}$. -/
theorem exQPolS_isDyadicSemipolytope :
    IsDyadicSemipolytope exQPolS ∧
    dyadicConvHull exQPolS = dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂} := by
  have hconv : dyadicConvHull exQPolS = dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂} := by
    ext p; rw [mem_dyadicConvHull_iff, mem_dyadicConvHull_iff, exQPolS_realConvHull_eq,
      realConvHull_dyadicConvHull]
  have hint : dyadicInterior exQPolS =
      dyadicInterior (dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}) := by
    ext p; simp only [mem_dyadicInterior_iff, exQPolS_aff_top, exQPol_convHull_aff_top,
      exQPolS_realConvHull_eq, AffineSubspace.mem_top, true_and]
  refine ⟨⟨fun _ _ ha hb ↦ exQPolS_mid_mem ha hb, dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂},
    isDyadicPolytope_triangle, fun _ hp ↦ hconv ▸ subset_dyadicConvHull hp, ?_, hint⟩, hconv⟩
  rw [extremePoints_triangle
    (det2_ne_zero_of_real (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]))]
  rintro _ (rfl | rfl | rfl) <;> refine ⟨_, mem_exQPolS_iff.mpr ?_, rfl⟩
  exacts [Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
    Or.inr (Or.inl (subset_dyadicConvHull (by simp))),
    Or.inr (Or.inr (Or.inl (subset_dyadicConvHull (by simp))))]

/-- **Example `Ex:qpol`**: `exQPolBottomWall` is a wall of `exQPolS`, is not a dyadic polytope in
$\mathbb{D}^2$, in `exQPolXAxis`, or in `dyadicAffineHull {exQPolA₀, exQPolA₂}`, yet has affine
$\mathbb{D}$-hull `3𝔻 × {0}` and is a dyadic polytope in `dyadicAffineHull exQPolBottomWall`. -/
theorem exQPolBottomWall_properties :
    IsDyadicWall exQPolSGroupoid exQPolBottomWall ∧ ¬ IsDyadicPolytope exQPolBottomWall ∧
    ¬ IsDyadicPolytopeIn exQPolXAxis exQPolBottomWall ∧
    ¬ IsDyadicPolytopeIn (dyadicAffineHull {exQPolA₀, exQPolA₂}) exQPolBottomWall ∧
    (dyadicAffineHull exQPolBottomWall : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, p 0 = 3 * d} ∧
    IsDyadicPolytopeIn (dyadicAffineHull exQPolBottomWall) exQPolBottomWall := by
  have h10_conv : (![1, 0] : Fin 2 → DyadicRat) ∈ dyadicConvHull exQPolBottomWall :=
    dyadicConvHull_mono (S := {exQPolA₀, exQPolA₂}) (by
      rintro z (rfl | rfl); exacts [exQPolA₀_mem_bottomWall, exQPolA₂_mem_bottomWall]) (by
      rw [exQPolA₀_eq_zero, mem_dyadicConvHull_segment_zero_iff]
      exact ⟨1 / 9, by norm_num, by norm_num,
        by ext i; fin_cases i <;> simp [dyadicToReal_ofNat, -dyadicToReal_apply]⟩)
  have h10_not : (![1, 0] : Fin 2 → DyadicRat) ∉ exQPolBottomWall := fun ⟨_, d, _, _, hd⟩ ↦
    not_odd_mul_eq_one (m := 3) (by decide) (by omega) (d := d) (by simpa using hd.symm)
  have hwall : IsDyadicWall exQPolSGroupoid exQPolBottomWall := by
    refine ⟨fun _ hp ↦ mem_exQPolS_iff.mpr (Or.inr (Or.inr (Or.inr hp))), fun a ha b hb ↦ ?_⟩
    have ha' := exQPolS_y_nonneg_and_zero_iff ha; have hb' := exQPolS_y_nonneg_and_zero_iff hb
    rw [(exQPolS_y_nonneg_and_zero_iff (exQPolS_mid_mem ha hb)).2, ha'.2, hb'.2]
    exact ⟨fun hm ↦ dyadicMid_eq_zero_of_nonneg ha'.1 hb'.1 hm, fun ⟨ha1, hb1⟩ ↦ by
      rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha1, hb1, add_zero, mul_zero]⟩
  have hnot_02 :
      ¬ IsDyadicPolytopeIn (dyadicAffineHull {exQPolA₀, exQPolA₂}) exQPolBottomWall := fun hP ↦ by
    have hD : exQPolD ∈ subspaceConvHull (dyadicAffineHull {exQPolA₀, exQPolA₂})
        exQPolBottomWall :=
      hP.2.1 ▸ ⟨rfl, 1, zero_le_one,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), by simp⟩
    obtain ⟨d, _, hd⟩ := (affineSpan_le.mpr (by
      rintro z (rfl | rfl)
      exacts [⟨0, AffineSubspace.mem_top _ _ _, by ext i; fin_cases i <;> simp⟩,
        ⟨1, AffineSubspace.mem_top _ _ _, by ext i; fin_cases i <;> simp⟩]) :
      dyadicAffineHull {exQPolA₀, exQPolA₂} ≤ AffineSubspace.map (scaleXMap 9) ⊤) hD.2
    exact not_odd_mul_eq_one (m := 3) (by decide) (by omega) (d := d) (dyadicToReal_injective (by
      have := congrArg dyadicToReal (congrFun hd 0)
      simp [dyadicToReal_ofNat, -dyadicToReal_apply] at this ⊢; linarith))
  let f := scaleXMap 3
  have haff_eq : (dyadicAffineHull exQPolBottomWall : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, p 0 = 3 * d} :=
    Set.Subset.antisymm (fun z hz ↦
      let ⟨d, _, h⟩ := (affineSpan_le.mpr fun _ ⟨hz1, d, _, _, hz0⟩ ↦
        ⟨d, AffineSubspace.mem_top _ _ _, vec2_ext (by simp [f, hz0]) (by simp [f, hz1])⟩ :
        dyadicAffineHull exQPolBottomWall ≤ AffineSubspace.map f ⊤) hz
      h ▸ ⟨rfl, d, rfl⟩)
      (fun p ⟨hp1, d, hp0⟩ ↦ by
        rw [show p = AffineMap.lineMap (f 0) (f 1) d from vec2_ext
          (by simp [f, AffineMap.lineMap_apply_module, hp0]; ring)
          (by simp [f, AffineMap.lineMap_apply_module, hp1])]
        exact AffineMap.lineMap_mem d (subset_affineSpan _ _ (by simp [f])) (subset_affineSpan _ _
          ⟨rfl, 1, zero_le_one,
            dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]), by simp [f]⟩))
  have hbot_sub : exQPolBottomWall ⊆ dyadicConvHull ({exQPolA₀, exQPolA₂} : Set _) := by
    rintro p ⟨hp1, d, hd0, hd3, hp0⟩
    rw [exQPolA₀_eq_zero, mem_dyadicConvHull_segment_zero_iff]
    exact ⟨dyadicToReal d / 3,
      div_nonneg (map_zero dyadicToReal ▸ dyadicToReal_le_iff.mpr hd0) (by norm_num),
      (div_le_one (by norm_num)).mpr (dyadicToReal_ofNat 3 ▸ dyadicToReal_le_iff.mpr hd3),
      vec2_ext (by simp [dyadicToReal_ofNat, -dyadicToReal_apply, hp0]; ring)
        (by simp [-dyadicToReal_apply, hp1])⟩
  have hrc_eq : realConvHull exQPolBottomWall =
      realConvHull (({exQPolA₀, exQPolA₂} : Finset (Fin 2 → DyadicRat)) : Set _) := by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact (realConvHull_eq_of_subset_dyadicConvHull hbot_sub fun z hz ↦ by
      rcases hz with rfl | rfl; exacts [exQPolA₀_mem_bottomWall, exQPolA₂_mem_bottomWall]).trans
      (realConvHull_dyadicConvHull _)
  have hpol_in : IsDyadicPolytopeIn (dyadicAffineHull exQPolBottomWall) exQPolBottomWall := by
    refine ⟨⟨exQPolA₀, exQPolA₀_mem_bottomWall⟩, ?_, {exQPolA₀, exQPolA₂}, by
      rintro z hz; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl; exacts [exQPolA₀_mem_bottomWall, exQPolA₂_mem_bottomWall], hrc_eq⟩
    ext p; rw [mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, hrc_eq, ← mem_dyadicConvHull_iff,
      Finset.coe_insert, Finset.coe_singleton]
    refine ⟨fun hp ↦ ⟨hbot_sub hp, subset_affineSpan _ _ hp⟩, fun ⟨hpconv, hpaff⟩ ↦ ?_⟩
    have hmem : p ∈ (dyadicAffineHull exQPolBottomWall : Set (Fin 2 → DyadicRat)) := hpaff
    rw [haff_eq] at hmem; obtain ⟨hp1, d, hp0⟩ := hmem
    rw [exQPolA₀_eq_zero, mem_dyadicConvHull_segment_zero_iff] at hpconv
    obtain ⟨t, _, _, hteq⟩ := hpconv; have h0R := congrFun hteq 0
    simp only [Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply, exQPolA₂_zero,
      dyadicToReal_ofNat, hp0, map_mul] at h0R
    exact ⟨hp1, d, dyadic_le (by rw [map_zero]; nlinarith),
      dyadic_le (by rw [dyadicToReal_ofNat]; nlinarith), hp0⟩
  exact ⟨hwall, fun hP ↦ h10_not (hP.2.1.symm ▸ h10_conv),
    fun hP ↦ h10_not (hP.2.1 ▸ ⟨h10_conv, subset_affineSpan _ _ (by simp)⟩),
    hnot_02, haff_eq, hpol_in⟩

/-! ### Example 4.6 (`arXiv:2403.17028v1`, lines 728–738) -/

/-- The injective $\mathbb{D}$-linear map $\kappa(x, y) = (5x, 3y)$ of Example 4.6. -/
def exKappa : (Fin 2 → DyadicRat) →ₗ[DyadicRat] (Fin 2 → DyadicRat) where
  toFun v := ![5 * v 0, 3 * v 1]
  map_add' _ _ := vec2_ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := vec2_ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring)
theorem exKappa_def :
    (exKappa : (Fin 2 → DyadicRat) → (Fin 2 → DyadicRat)) = fun v ↦ ![5 * v 0, 3 * v 1] := by rfl
@[simp] theorem exKappa_apply (v : Fin 2 → DyadicRat) : exKappa v = ![5 * v 0, 3 * v 1] := by rfl

/-- `exKappa` is injective. -/
theorem exKappa_injective : Function.Injective exKappa := fun _ _ huv ↦ vec2_ext
  (dyadicToReal_injective (by
    have h := congrArg dyadicToReal (congrFun huv 0)
    simp [dyadicToReal_ofNat, -dyadicToReal_apply] at h; linarith))
  (dyadicToReal_injective (by
    have h := congrArg dyadicToReal (congrFun huv 1)
    simp [dyadicToReal_ofNat, -dyadicToReal_apply] at h; linarith))

/-- The range of `exKappa` is $5\mathbb{D} \times 3\mathbb{D}$. -/
theorem exKappa_range_eq :
    Set.range exKappa =
      {p : Fin 2 → DyadicRat | (∃ d : DyadicRat, p 0 = 5 * d) ∧ (∃ d : DyadicRat, p 1 = 3 * d)} :=
  Set.ext fun _ ↦ ⟨by rintro ⟨v, rfl⟩; exact ⟨⟨v 0, rfl⟩, ⟨v 1, rfl⟩⟩,
    fun ⟨⟨d₀, hd₀⟩, ⟨d₁, hd₁⟩⟩ ↦ ⟨![d₀, d₁], vec2_ext hd₀.symm hd₁.symm⟩⟩

private lemma dyadicAffineHull_exKappa_image {S : Set (Fin 2 → DyadicRat)}
    (hS : dyadicAffineHull S = ⊤) :
    (dyadicAffineHull (exKappa '' S) : Set (Fin 2 → DyadicRat)) = Set.range exKappa := by
  let f := exKappa.toAffineMap; have hS' : affineSpan DyadicRat S = ⊤ := hS
  change (affineSpan DyadicRat (f '' S) : Set (Fin 2 → DyadicRat)) = Set.range f
  rw [← AffineSubspace.map_span f S, hS', AffineSubspace.coe_map]; ext y; simp

private lemma realConvHull_exKappa_image (S : Set (Fin 2 → DyadicRat)) :
    realConvHull (exKappa '' S) =
      dyadicAffineMapToReal exKappa.toAffineMap '' realConvHull S := by
  let f := exKappa.toAffineMap
  change realConvHull (f '' S) = dyadicAffineMapToReal f '' realConvHull S
  rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
    show (dyadicToRealVec 2 ∘ f) = dyadicAffineMapToReal f ∘ dyadicToRealVec 2 from
      funext fun u ↦ (dyadicAffineMapToReal_comp_vec f u).symm, Set.image_comp]

/-- The image of the triangle $\mathrm{conv}_{\mathbb{D}}\{A_0, A_1, A_2\}$ under `exKappa` as a
`DyadicGroupoid`. -/
noncomputable def exKappaTriGroupoid : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := exKappa '' dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}
  mid_mem' {_ _} := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨dyadicMid a b, (dyadicConvHullGroupoid _).mid_mem ha hb,
      affineMap_dyadicMid exKappa.toAffineMap a b⟩
@[simp] theorem coe_exKappaTriGroupoid :
    (exKappaTriGroupoid : Set (Fin 2 → DyadicRat)) =
      exKappa '' dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂} := by rfl

/-- **Example 4.6 (triangle)**: the image $\kappa(T)$ of $T = \mathrm{conv}_{\mathbb{D}}\{A_0,
A_1, A_2\}$ is isomorphic as a `DyadicGroupoid` to $T$, has affine $\mathbb{D}$-hull
$5\mathbb{D} \times 3\mathbb{D}$ (`Set.range exKappa`), is a dyadic polytope in its affine
$\mathbb{D}$-hull, and is not a dyadic polytope in $\mathbb{D}^2$. -/
theorem exKappa_triangle_properties :
    let T := dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}
    Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid {exQPolA₀, exQPolA₁, exQPolA₂})
      exKappaTriGroupoid) ∧
    (dyadicAffineHull (exKappa '' T) : Set (Fin 2 → DyadicRat)) = Set.range exKappa ∧
    IsDyadicPolytopeIn (dyadicAffineHull (exKappa '' T)) (exKappa '' T) ∧
    ¬ IsDyadicPolytope (exKappa '' T) := by
  intro T; let f := exKappa.toAffineMap
  have haff := dyadicAffineHull_exKappa_image exQPol_convHull_aff_top
  have hrc := realConvHull_exKappa_image T
  have hpol_in : IsDyadicPolytopeIn (dyadicAffineHull (exKappa '' T)) (exKappa '' T) := by
    refine ⟨⟨exKappa exQPolA₀, exQPolA₀, subset_dyadicConvHull (by simp), rfl⟩, ?_,
      ({exQPolA₀, exQPolA₁, exQPolA₂} : Finset _).image exKappa, ?_, ?_⟩
    · ext y; rw [mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, ← SetLike.mem_coe, haff]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨subset_convexHull ℝ _ ⟨_, ⟨x, hx, rfl⟩, congrArg _ hxy⟩,
          ⟨x, hxy⟩⟩, fun ⟨hy_rc, ⟨x, hx_eq⟩⟩ ↦ ?_⟩
      subst hx_eq; rw [show dyadicToRealVec 2 (exKappa x) = dyadicAffineMapToReal f
        (dyadicToRealVec 2 x) from (dyadicAffineMapToReal_comp_vec f x).symm, hrc] at hy_rc
      obtain ⟨z, hz, hzx⟩ := hy_rc
      exact ⟨x, mem_dyadicConvHull_iff.mpr (dyadicAffineMapToReal_injective exKappa_injective
        hzx ▸ realConvHull_dyadicConvHull _ ▸ hz), rfl⟩
    · rintro y hy; rw [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨v, hv, rfl⟩ := hy; exact ⟨v, subset_dyadicConvHull (by simpa using hv), rfl⟩
    · rw [Finset.coe_image, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, hrc,
        ← realConvHull_def, realConvHull_exKappa_image]
      dsimp only [T]; rw [realConvHull_dyadicConvHull]
  have hnot_pol : ¬ IsDyadicPolytope (exKappa '' T) := fun hP ↦ by
    have h50 : (![5, 0] : Fin 2 → DyadicRat) ∈ exKappa '' T :=
      ⟨![1, 0], mem_convHull_exQPol_iff.mpr ⟨zero_le_one, le_rfl,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩,
        vec2_ext (by simp) (by simp)⟩
    have h00 : (0 : Fin 2 → DyadicRat) ∈ exKappa '' T :=
      ⟨exQPolA₀, subset_dyadicConvHull (by simp), vec2_ext (by simp) (by simp)⟩
    have hseg : (![1, 0] : Fin 2 → DyadicRat) ∈ dyadicConvHull ({0, ![5, 0]} : Set _) :=
      (mem_dyadicConvHull_segment_zero_iff _ _).mpr ⟨1 / 5, by norm_num, by norm_num,
        by ext i; fin_cases i <;> simp [dyadicToReal_ofNat, -dyadicToReal_apply]⟩
    obtain ⟨v, _, hv⟩ :=
      hP.2.1.symm ▸ dyadicConvHull_mono (by rintro z (rfl | rfl) <;> assumption) hseg
    exact not_odd_mul_eq_one (m := 5) (by decide) (by omega) (d := v 0)
      (by simpa using congrFun hv 0)
  exact ⟨⟨DyadicGroupoidEquiv.ofInjectiveAffineMap f exKappa_injective rfl⟩,
    haff, hpol_in, hnot_pol⟩

/-- The image $\kappa(S)$ of the semipolytope `exQPolS` under `exKappa` as a `DyadicGroupoid`. -/
noncomputable def exKappaSGroupoid : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := exKappa '' exQPolS
  mid_mem' {_ _} := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨dyadicMid a b, exQPolS_mid_mem ha hb, affineMap_dyadicMid exKappa.toAffineMap a b⟩
@[simp] theorem coe_exKappaSGroupoid :
    (exKappaSGroupoid : Set (Fin 2 → DyadicRat)) = exKappa '' exQPolS := by rfl

/-- **Example 4.6 (semipolytope)**: $\kappa(S)$ is a finitely generated algebraic dyadic convex
subset of $\mathbb{D}^2$, isomorphic as a `DyadicGroupoid` to `exQPolS`, with affine
$\mathbb{D}$-hull $5\mathbb{D} \times 3\mathbb{D}$ (`Set.range exKappa`), is an $A$-semipolytope
in its affine $\mathbb{D}$-hull, and is not a dyadic semipolytope in $\mathbb{D}^2$. -/
theorem exKappa_semipolytope_properties :
    (∀ a b, a ∈ exKappa '' exQPolS → b ∈ exKappa '' exQPolS →
      dyadicMid a b ∈ exKappa '' exQPolS) ∧
    (dyadicClosure (exKappa '' {exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE}) :
      Set (Fin 2 → DyadicRat)) = exKappa '' exQPolS ∧
    Nonempty (DyadicGroupoidEquiv exQPolSGroupoid exKappaSGroupoid) ∧
    (dyadicAffineHull (exKappa '' exQPolS) : Set (Fin 2 → DyadicRat)) = Set.range exKappa ∧
    IsDyadicSemipolytopeIn (dyadicAffineHull (exKappa '' exQPolS)) (exKappa '' exQPolS) ∧
    ¬ IsDyadicSemipolytope (exKappa '' exQPolS) := by
  let f := exKappa.toAffineMap
  have hcl : (dyadicClosure (exKappa '' {exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE}) :
      Set (Fin 2 → DyadicRat)) = exKappa '' exQPolS := by
    change (dyadicClosure (f '' {exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE}) : Set _) =
      f '' exQPolS
    rw [image_dyadicClosure_of_affineMap f, exQPolS_eq_dyadicClosure]
  have hnot_semi : ¬ IsDyadicSemipolytope (exKappa '' exQPolS) := fun hsemi ↦ by
    have himg : f '' ({exQPolA₀, exQPolA₁, exQPolA₂} : Set (Fin 2 → DyadicRat)) =
        {0, ![45, 0], ![0, 3]} := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        show f exQPolA₀ = 0 from vec2_ext (by simp [f]) (by simp [f]),
        show f exQPolA₁ = ![0, 3] from vec2_eq_of_real
          (by simp [-dyadicToReal_apply, f]) (by simp [-dyadicToReal_apply, f]),
        show f exQPolA₂ = ![45, 0] from vec2_eq_of_real
          (by simp [dyadicToReal_ofNat, -dyadicToReal_apply, f]; norm_num)
          (by simp [-dyadicToReal_apply, f])]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hC_eq : dyadicConvHull (exKappa '' exQPolS) =
        dyadicConvHull ({0, ![45, 0], ![0, 3]} : Set (Fin 2 → DyadicRat)) := by
      ext p; simp only [mem_dyadicConvHull_iff]
      rw [realConvHull_exKappa_image, exQPolS_realConvHull_eq, realConvHull_dyadicConvHull,
        ← realConvHull_exKappa_image, show (exKappa '' _) = f '' _ from rfl, himg]
    have hD : (0 : DyadicRat) < (![45, 0] : Fin 2 → DyadicRat) 0 * ![0, 3] 1 -
        ![0, 3] 0 * ![45, 0] 1 := dyadic_lt (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])
    have hmemC : ∀ p, p ∈ dyadicConvHull ({0, ![45, 0], ![0, 3]} : Set _) ↔
        0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + 15 * p 1 ≤ 45 := fun p ↦ by
      rw [mem_dyadicConvHull_tri_zero_iff hD]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    have hC_aff := dyadicAffineHull_eq_top_of_std_mem
      ((hmemC 0).mpr
        ⟨le_rfl, le_rfl, dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩)
      ((hmemC ![1, 0]).mpr ⟨zero_le_one, le_rfl,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply])⟩)
      ((hmemC ![0, 1]).mpr ⟨le_rfl, zero_le_one,
        dyadic_le (by simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num)⟩)
    obtain ⟨v, _, hv⟩ := hsemi.dyadicInterior_subset (hsemi.dyadicInterior_eq.symm ▸ hC_eq.symm ▸
      (mem_dyadicInterior_tri_zero_iff hD hC_aff (![1, 1] : Fin 2 → DyadicRat)).mpr (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← dyadicToReal_lt_iff]
        simp [dyadicToReal_ofNat, -dyadicToReal_apply]; norm_num))
    exact not_odd_mul_eq_one (m := 5) (by decide) (by omega) (d := v 0)
      (by simpa using congrFun hv 0)
  exact ⟨fun _ _ ha hb ↦ exKappaSGroupoid.mid_mem ha hb, hcl,
    ⟨DyadicGroupoidEquiv.ofInjectiveAffineMap f exKappa_injective rfl⟩,
    dyadicAffineHull_exKappa_image exQPolS_aff_top, by
      let X := ({exQPolA₀, exQPolA₁, exQPolA₂, exQPolD, exQPolE} : Finset _).image exKappa
      have hXeq : (dyadicClosure (X : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
          exKappa '' exQPolS := by simpa [X, Finset.coe_image] using hcl
      simpa [hXeq] using isDyadicSemipolytopeIn_of_finset_dyadicClosure X
        ⟨exKappa exQPolA₀, Finset.mem_image_of_mem _ (by simp)⟩, hnot_semi⟩

end Papers.arxiv_2403_17028
