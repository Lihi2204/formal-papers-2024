module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2403_02843.Multihomogeneity

import PaperLib.Topology.Homeomorph.Support
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Connected

/-!
# Property (P) in Dimension at Least 2 and Uniform-Space Topological Stability

This module completes the uniform-space foundations of Section 3 of Nilson C. Bernardes,
Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`)
under standard Lean axioms on top of `Papers.arxiv_2403_02843.Multihomogeneity`: property (P) for
open convex sets in Hausdorff locally convex spaces of real dimension at least `2` (together with
the unconditional complex-scalar corollary and the `1`-dimensional real counterexample),
uniform-space chains, cycles, shadowing properties, Walters topological stability, and the
implication from topological stability and property (P) to finite shadowing and strict periodic
shadowing.

## Main declarations

* `Papers.arxiv_2403_02843.hasPropertyP_open_convex`: every open convex subset of a Hausdorff
  locally convex space of real dimension at least `2` has property (P).
* `Papers.arxiv_2403_02843.hasPropertyP_open_convex_complex`,
  `Papers.arxiv_2403_02843.not_hasPropertyP_real`, and
  `Papers.arxiv_2403_02843.not_hasPropertyP_univ_real`: complex-scalar unconditional corollary
  and `1`-dimensional real counterexample.
* `Papers.arxiv_2403_02843.IsUniformChain`, `Papers.arxiv_2403_02843.IsUniformCycle`,
  `Papers.arxiv_2403_02843.HasFiniteShadowingUniform`,
  `Papers.arxiv_2403_02843.HasStrictPeriodicShadowingUniform`, and
  `Papers.arxiv_2403_02843.IsTopologicallyStableUniform`: uniform-space pseudo-orbits, shadowing
  properties, and Walters topological stability.
* `Papers.arxiv_2403_02843.IsTopologicallyStableUniform.shadowing_of_hasPropertyP`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableUniform.shadowing_open_convex`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableUniform.shadowing_open_convex_of_rank_imp`, and
  `Papers.arxiv_2403_02843.IsTopologicallyStableUniform.shadowing_open_convex_complex`: finite
  shadowing and strict periodic shadowing for topologically stable homeomorphisms on perfect
  Hausdorff uniform spaces with property (P), and on open convex subsets in real dimension at least
  `2` (and unconditionally over `ℂ`).

## Source correspondence

* Section 3 (`Manuscript.tex`, lines 1236–1388):
  - Corollary 20 (`\label{LCS-P}`, lines 1236–1278): `hasPropertyP_open_convex`.
  - Remark 21 (lines 1280–1283): `hasPropertyP_open_convex_complex`, `not_hasPropertyP_real`,
    `not_hasPropertyP_univ_real`.
  - Uniform chains, cycles, and shadowing (lines 1285–1297): `IsUniformChain`, `IsUniformCycle`,
    `HasFiniteShadowingUniform`, `HasStrictPeriodicShadowingUniform`.
  - Definition 22 (`\label{TS-US}`, lines 1301–1311): `IsTopologicallyStableUniform`.
  - Theorem 23 (`\label{P-FSP}`, lines 1324–1376):
    `IsTopologicallyStableUniform.shadowing_of_hasPropertyP`.
  - Corollary 24 (lines 1380–1383): `IsTopologicallyStableUniform.shadowing_open_convex`,
    `IsTopologicallyStableUniform.shadowing_open_convex_of_rank_imp`,
    `IsTopologicallyStableUniform.shadowing_open_convex_complex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped Cardinal Pointwise SetRel Uniformity

namespace Papers.arxiv_2403_02843

/-! ### 1. Property (P) in real dimension at least 2, complex spaces, and 1D counterexample -/

section PropertyPOpenConvex

/-- Every continuous linear equivalence between uniform additive groups is a uniform equivalence. -/
private def continuousLinearEquivToUniformEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] (e : E ≃L[ℝ] F) : E ≃ᵤ F where
  toEquiv := e.toLinearEquiv.toEquiv
  uniformContinuous_toFun :=
    uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
  uniformContinuous_invFun :=
    uniformContinuous_of_continuousAt_zero e.symm.toLinearMap.toAddMonoidHom
      e.symm.continuous.continuousAt

/-- Finite composition of self-homeomorphisms supported in pairwise disjoint sets `S j`. -/
private lemma compose_disjoint_homeomorphs_plane {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) (S : Fin k → Set X) (g : Fin k → (X ≃ₜ X)),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ j, ∀ x, x ∉ S j → g j x = x) →
      ∃ G : X ≃ₜ X,
        (∀ j, ∀ x ∈ S j, G x = g j x) ∧
        (∀ x, x ∉ ⋃ j, S j → G x = x) := by
  intro k
  induction k with
  | zero =>
    intro S g _ _
    exact ⟨Homeomorph.refl X, fun j ↦ Fin.elim0 j, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro S g hdisj hfix
    obtain ⟨G₀, hG₀_in, hG₀_out⟩ := ih (fun i ↦ S i.castSucc) (fun i ↦ g i.castSucc)
      (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.castSucc_injective n h)))
      (fun i x hx ↦ hfix i.castSucc x hx)
    have hmem_in : ∀ j : Fin (n + 1), ∀ x ∈ S j, g j x ∈ S j := by
      intro j x hx; by_contra hgx
      have hmov : g j (g j x) = g j x := hfix j (g j x) hgx
      have heq : g j x = x := (g j).injective hmov
      exact hgx (heq.symm ▸ hx)
    refine ⟨G₀.trans (g (Fin.last n)), fun j x hx ↦ ?_, fun x hx ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        change g (Fin.last n) (G₀ x) = g (Fin.last n) x
        have hx_out : x ∉ ⋃ i : Fin n, S i.castSucc := fun hmem ↦ by
          rcases mem_iUnion.mp hmem with ⟨i, hi⟩
          exact disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) hi hx
        rw [hG₀_out x hx_out]
      | cast i =>
        change g (Fin.last n) (G₀ x) = g i.castSucc x
        rw [hG₀_in i x hx]
        exact hfix (Fin.last n) _
          (disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) (hmem_in i.castSucc x hx))
    · change g (Fin.last n) (G₀ x) = x
      rw [hG₀_out x (fun hmem ↦ by
            rcases mem_iUnion.mp hmem with ⟨i, hi⟩; exact hx (mem_iUnion.mpr ⟨i.castSucc, hi⟩)),
          hfix (Fin.last n) x (fun hmem ↦ hx (mem_iUnion.mpr ⟨Fin.last n, hmem⟩))]

/-- Open box `(2nδ + s₁δ, (2n+2)δ + s₁δ) × (2mδ + s₂δ, (2m+2)δ + s₂δ)` intersected with `C`. -/
private def planeCell (C : Set (ℝ × ℝ)) (δ s₁ s₂ : ℝ) (nm : ℤ × ℤ) : Set (ℝ × ℝ) :=
  (Ioo ((2 * (nm.1 : ℝ) + s₁) * δ) ((2 * (nm.1 : ℝ) + s₁ + 2) * δ) ×ˢ
   Ioo ((2 * (nm.2 : ℝ) + s₂) * δ) ((2 * (nm.2 : ℝ) + s₂ + 2) * δ)) ∩ C

private lemma isOpen_planeCell {C : Set (ℝ × ℝ)} (hCo : IsOpen C) (δ s₁ s₂ : ℝ) (nm : ℤ × ℤ) :
    IsOpen (planeCell C δ s₁ s₂ nm) :=
  (isOpen_Ioo.prod isOpen_Ioo).inter hCo

private lemma convex_planeCell {C : Set (ℝ × ℝ)} (hCc : Convex ℝ C) (δ s₁ s₂ : ℝ) (nm : ℤ × ℤ) :
    Convex ℝ (planeCell C δ s₁ s₂ nm) :=
  ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter hCc

private lemma diam_planeCell_le {C : Set (ℝ × ℝ)} {δ : ℝ} (s₁ s₂ : ℝ) (nm : ℤ × ℤ)
    {p q : ℝ × ℝ} (hp : p ∈ planeCell C δ s₁ s₂ nm) (hq : q ∈ planeCell C δ s₁ s₂ nm) :
    dist p q < 2 * δ := by
  rw [Prod.dist_eq, max_lt_iff]
  rcases hp with ⟨⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩, _⟩
  rcases hq with ⟨⟨⟨hq1l, hq1u⟩, ⟨hq2l, hq2u⟩⟩, _⟩
  refine ⟨?_, ?_⟩
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma disjoint_planeCell (C : Set (ℝ × ℝ)) {δ : ℝ} (hδ : 0 < δ) (s₁ s₂ : ℝ) :
    Pairwise (fun nm₁ nm₂ : ℤ × ℤ ↦
      Disjoint (planeCell C δ s₁ s₂ nm₁) (planeCell C δ s₁ s₂ nm₂)) := by
  rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ hne
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨⟨hx1l, hx1u⟩, ⟨hy1l, hy1u⟩⟩, _⟩ ⟨⟨⟨hx2l, hx2u⟩, ⟨hy2l, hy2u⟩⟩, _⟩
  apply hne
  ext <;> dsimp
  · have hlt1 : (2 * (n₁ : ℝ) + s₁) * δ < (2 * (n₂ : ℝ) + s₁ + 2) * δ := hx1l.trans hx2u
    have hlt2 : (2 * (n₂ : ℝ) + s₁) * δ < (2 * (n₁ : ℝ) + s₁ + 2) * δ := hx2l.trans hx1u
    have h1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by nlinarith
    have h2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by nlinarith
    have h1z : n₁ < n₂ + 1 := by exact_mod_cast h1
    have h2z : n₂ < n₁ + 1 := by exact_mod_cast h2
    omega
  · have hlt1 : (2 * (m₁ : ℝ) + s₂) * δ < (2 * (m₂ : ℝ) + s₂ + 2) * δ := hy1l.trans hy2u
    have hlt2 : (2 * (m₂ : ℝ) + s₂) * δ < (2 * (m₁ : ℝ) + s₂ + 2) * δ := hy2l.trans hy1u
    have h1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by nlinarith
    have h2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by nlinarith
    have h1z : m₁ < m₂ + 1 := by exact_mod_cast h1
    have h2z : m₂ < m₁ + 1 := by exact_mod_cast h2
    omega

/-- For any `u, v ∈ ℝ` with `|u - v| < δ`, either both lie in `(2nδ, (2n+2)δ)` for some `n : ℤ`
or both lie in `((2n+1)δ, (2n+3)δ)` for some `n : ℤ`. -/
private lemma exists_interval_shift_1d {δ u v : ℝ} (hδ : 0 < δ) (huv : |u - v| < δ) :
    ∃ s ∈ ({(0 : ℝ), 1} : Set ℝ), ∃ n : ℤ,
      u ∈ Ioo ((2 * (n : ℝ) + s) * δ) ((2 * (n : ℝ) + s + 2) * δ) ∧
      v ∈ Ioo ((2 * (n : ℝ) + s) * δ) ((2 * (n : ℝ) + s + 2) * δ) := by
  let a : ℝ := min u v / δ
  let b : ℝ := max u v / δ
  have hab_diff : b - a < 1 := by
    dsimp [a, b]
    rw [← sub_div, div_lt_one hδ]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have h1 : -δ < u - v := (abs_lt.mp huv).1
      linarith
    · rw [min_eq_right hle, max_eq_left hle]; exact (abs_lt.mp huv).2
  let k : ℤ := ⌊b⌋ - 1
  have hka : (k : ℝ) < a := by
    have hle : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    dsimp [k]; push_cast; linarith
  have hbk : b < (k : ℝ) + 2 := by
    have hlt : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
    dsimp [k]; push_cast; linarith
  have hu_in : u ∈ Ioo ((k : ℝ) * δ) (((k : ℝ) + 2) * δ) := by
    have hmin : min u v ≤ u := min_le_left u v
    have hmax : u ≤ max u v := le_max_left u v
    have ha_u : (k : ℝ) * δ < min u v := (lt_div_iff₀ hδ).mp hka
    have hb_u : max u v < ((k : ℝ) + 2) * δ := (div_lt_iff₀ hδ).mp hbk
    exact ⟨ha_u.trans_le hmin, hmax.trans_lt hb_u⟩
  have hv_in : v ∈ Ioo ((k : ℝ) * δ) (((k : ℝ) + 2) * δ) := by
    have hmin : min u v ≤ v := min_le_right u v
    have hmax : v ≤ max u v := le_max_right u v
    have ha_v : (k : ℝ) * δ < min u v := (lt_div_iff₀ hδ).mp hka
    have hb_v : max u v < ((k : ℝ) + 2) * δ := (div_lt_iff₀ hδ).mp hbk
    exact ⟨ha_v.trans_le hmin, hmax.trans_lt hb_v⟩
  rcases Int.even_or_odd k with ⟨n, hk⟩ | ⟨n, hk⟩
  · refine ⟨0, by simp, n, ?_, ?_⟩
    · convert hu_in using 2 <;> [rw [hk]; rw [hk]] <;> push_cast <;> ring
    · convert hv_in using 2 <;> [rw [hk]; rw [hk]] <;> push_cast <;> ring
  · refine ⟨1, by simp, n, ?_, ?_⟩
    · convert hu_in using 2 <;> [rw [hk]; rw [hk]] <;> push_cast <;> ring
    · convert hv_in using 2 <;> [rw [hk]; rw [hk]] <;> push_cast <;> ring

/-- Multi-point permutation inside a single open connected subset `A ⊆ ℝ × ℝ` avoiding a finite
point set. -/
private lemma multi_push_in_open_connected_plane :
    ∀ (m : ℕ) (A : Set (ℝ × ℝ)), IsOpen A → IsPreconnected A →
      ∀ (p q : Fin m → ℝ × ℝ) (F : Set (ℝ × ℝ)), F.Finite →
        (∀ r, p r ∈ A) → (∀ r, q r ∈ A) →
        Injective p → Injective q → (∀ r s, p r ≠ q s) →
        (∀ r, p r ∉ F) → (∀ r, q r ∉ F) →
        ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
          (∀ r, g (p r) = q r) ∧ (∀ x, x ∉ A → g x = x) ∧ (∀ z ∈ F, g z = z) := by
  intro m
  induction m with
  | zero =>
    intro A _ _ p q F _ _ _ _ _ _ _ _
    exact ⟨Homeomorph.refl _, fun r ↦ Fin.elim0 r, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro A hAo hApc p q F hF_fin hpA hqA hp_inj hq_inj hpq_ne hpF hqF
    have hrank2 : 1 < Module.rank ℝ (ℝ × ℝ) := by
      rw [rank_prod', Module.rank_self]; norm_num
    let F₁ : Set (ℝ × ℝ) := insert (p (Fin.last n)) (insert (q (Fin.last n)) F)
    have hF₁_fin : F₁.Finite := (hF_fin.insert _).insert _
    obtain ⟨g₀, hg₀_pq, hg₀_outA, hg₀_F₁⟩ := ih A hAo hApc
      (fun i ↦ p i.castSucc) (fun i ↦ q i.castSucc) F₁ hF₁_fin
      (fun i ↦ hpA i.castSucc) (fun i ↦ hqA i.castSucc)
      (hp_inj.comp (Fin.castSucc_injective n)) (hq_inj.comp (Fin.castSucc_injective n))
      (fun i j ↦ hpq_ne i.castSucc j.castSucc)
      (fun i hmem ↦ by
        rcases hmem with heq | heq | hmemF
        · exact Fin.castSucc_ne_last i (hp_inj heq)
        · exact hpq_ne i.castSucc (Fin.last n) heq
        · exact hpF i.castSucc hmemF)
      (fun i hmem ↦ by
        rcases hmem with heq | heq | hmemF
        · exact hpq_ne (Fin.last n) i.castSucc heq.symm
        · exact Fin.castSucc_ne_last i (hq_inj heq)
        · exact hqF i.castSucc hmemF)
    let S_avoid : Set (ℝ × ℝ) := F ∪ Set.range (fun i : Fin n ↦ q i.castSucc)
    have hS_fin : S_avoid.Finite := hF_fin.union (Set.finite_range _)
    have hA'_open : IsOpen (A \ S_avoid) := hAo.sdiff hS_fin.isClosed
    have hA'_preconn : IsPreconnected (A \ S_avoid) :=
      TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
        hrank2 hAo hApc hS_fin.isClosed hS_fin.isDiscrete
    have hp_last_A' : p (Fin.last n) ∈ A \ S_avoid := by
      refine ⟨hpA (Fin.last n), ?_⟩
      rintro (hmemF | ⟨i, heq⟩)
      · exact hpF (Fin.last n) hmemF
      · exact hpq_ne (Fin.last n) i.castSucc heq.symm
    have hq_last_A' : q (Fin.last n) ∈ A \ S_avoid := by
      refine ⟨hqA (Fin.last n), ?_⟩
      rintro (hmemF | ⟨i, heq⟩)
      · exact hqF (Fin.last n) hmemF
      · exact Fin.castSucc_ne_last i (hq_inj heq)
    have hA'_conn : IsConnected (A \ S_avoid) := ⟨⟨p (Fin.last n), hp_last_A'⟩, hA'_preconn⟩
    obtain ⟨g_last, hg_last_pq, hg_last_fix⟩ :=
      exists_homeomorph_apply_eq_compl_fixed hA'_open hA'_conn hp_last_A' hq_last_A'
    refine ⟨g₀.trans g_last, fun r ↦ ?_, fun x hxA ↦ ?_, fun z hzF ↦ ?_⟩
    · induction r using Fin.lastCases with
      | last =>
        change g_last (g₀ (p (Fin.last n))) = q (Fin.last n)
        rw [hg₀_F₁ _ (Or.inl rfl), hg_last_pq]
      | cast i =>
        change g_last (g₀ (p i.castSucc)) = q i.castSucc
        rw [hg₀_pq i]
        exact hg_last_fix _ fun hmem ↦ hmem.2 (Or.inr ⟨i, rfl⟩)
    · change g_last (g₀ x) = x
      rw [hg₀_outA x hxA, hg_last_fix x fun hmem ↦ hxA hmem.1]
    · change g_last (g₀ z) = z
      rw [hg₀_F₁ z (Or.inr (Or.inr hzF)), hg_last_fix z fun hmem ↦ hmem.2 (Or.inl hzF)]

/-- Single shifted-grid pass permuting pairs `(a j, b' j)` sharing a cell of
`planeCell C δ s₁ s₂`. -/
private lemma grid_pass_plane {C : Set (ℝ × ℝ)} (hCo : IsOpen C) (hCc : Convex ℝ C)
    {δ : ℝ} (hδ : 0 < δ) (s₁ s₂ : ℝ) {k : ℕ} (a b' : Fin k → C)
    (ha_inj : Injective a) (hb'_inj : Injective b') (hab'_ne : ∀ i j, a i ≠ b' j)
    (I_pass : Finset (Fin k))
    (h_same_cell : ∀ j ∈ I_pass, ∃ nm : ℤ × ℤ,
      (a j : ℝ × ℝ) ∈ planeCell C δ s₁ s₂ nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ s₁ s₂ nm) :
    ∃ h_pass : C ≃ₜ C,
      (∀ j ∈ I_pass, h_pass (a j) = b' j) ∧
      (∀ j ∉ I_pass, h_pass (a j) = a j ∧ h_pass (b' j) = b' j) ∧
      (∀ x : C, dist (x : ℝ × ℝ) (h_pass x : ℝ × ℝ) < 2 * δ) := by
  classical
  let cellOf : {j : Fin k // j ∈ I_pass} → ℤ × ℤ := fun j ↦ (h_same_cell j.1 j.2).choose
  have hcell_mem : ∀ j : {j : Fin k // j ∈ I_pass},
      (a j.1 : ℝ × ℝ) ∈ planeCell C δ s₁ s₂ (cellOf j) ∧
      (b' j.1 : ℝ × ℝ) ∈ planeCell C δ s₁ s₂ (cellOf j) :=
    fun j ↦ (h_same_cell j.1 j.2).choose_spec
  let activeCells : Finset (ℤ × ℤ) := Finset.univ.image cellOf
  let m_c : ℕ := activeCells.card
  let nm_enum : Fin m_c ≃ {nm : ℤ × ℤ // nm ∈ activeCells} := activeCells.equivFin.symm
  let F_rest : Set (ℝ × ℝ) :=
    {z | ∃ i : Fin k, i ∉ I_pass ∧ (z = (a i : ℝ × ℝ) ∨ z = (b' i : ℝ × ℝ))}
  have hF_rest_fin : F_rest.Finite := by
    have hsub : F_rest ⊆ Set.range (fun i : Fin k ↦ (a i : ℝ × ℝ)) ∪
        Set.range (fun i : Fin k ↦ (b' i : ℝ × ℝ)) := by
      rintro z ⟨i, _, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub
  have hcell_homeo : ∀ c_idx : Fin m_c,
      ∃ gc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        (∀ j : {j : Fin k // j ∈ I_pass}, cellOf j = (nm_enum c_idx).1 →
          gc (a j.1 : ℝ × ℝ) = (b' j.1 : ℝ × ℝ)) ∧
        (∀ x : ℝ × ℝ, x ∉ planeCell C δ s₁ s₂ (nm_enum c_idx).1 → gc x = x) ∧
        (∀ z ∈ F_rest, gc z = z) := by
    intro c_idx
    let nm := (nm_enum c_idx).1
    let J_nm : Finset {j : Fin k // j ∈ I_pass} := Finset.univ.filter (fun j ↦ cellOf j = nm)
    let eJ : Fin J_nm.card ≃ {j : {j : Fin k // j ∈ I_pass} // j ∈ J_nm} := J_nm.equivFin.symm
    let p_loc : Fin J_nm.card → ℝ × ℝ := fun r ↦ (a (eJ r).1.1 : ℝ × ℝ)
    let q_loc : Fin J_nm.card → ℝ × ℝ := fun r ↦ (b' (eJ r).1.1 : ℝ × ℝ)
    have hp_in : ∀ r, p_loc r ∈ planeCell C δ s₁ s₂ nm := fun r ↦ by
      have heq : cellOf (eJ r).1 = nm := (Finset.mem_filter.mp (eJ r).2).2
      exact heq ▸ (hcell_mem (eJ r).1).1
    have hq_in : ∀ r, q_loc r ∈ planeCell C δ s₁ s₂ nm := fun r ↦ by
      have heq : cellOf (eJ r).1 = nm := (Finset.mem_filter.mp (eJ r).2).2
      exact heq ▸ (hcell_mem (eJ r).1).2
    have hp_inj : Injective p_loc := fun r₁ r₂ h ↦
      eJ.injective (Subtype.ext (Subtype.ext (ha_inj (Subtype.ext h))))
    have hq_inj : Injective q_loc := fun r₁ r₂ h ↦
      eJ.injective (Subtype.ext (Subtype.ext (hb'_inj (Subtype.ext h))))
    have hpq_ne : ∀ r₁ r₂, p_loc r₁ ≠ q_loc r₂ := fun r₁ r₂ h ↦
      hab'_ne _ _ (Subtype.ext h)
    have hp_F : ∀ r, p_loc r ∉ F_rest := by
      rintro r ⟨i, hi_not, heq | heq⟩
      · exact hi_not (ha_inj (Subtype.ext heq.symm) ▸ (eJ r).1.2)
      · exact hab'_ne _ _ (Subtype.ext heq)
    have hq_F : ∀ r, q_loc r ∉ F_rest := by
      rintro r ⟨i, hi_not, heq | heq⟩
      · exact hab'_ne _ _ (Subtype.ext heq.symm)
      · exact hi_not (hb'_inj (Subtype.ext heq.symm) ▸ (eJ r).1.2)
    obtain ⟨gc, hgc_pq, hgc_out, hgc_F⟩ := multi_push_in_open_connected_plane
      J_nm.card (planeCell C δ s₁ s₂ nm) (isOpen_planeCell hCo δ s₁ s₂ nm)
      (convex_planeCell hCc δ s₁ s₂ nm).isPreconnected p_loc q_loc F_rest hF_rest_fin
      hp_in hq_in hp_inj hq_inj hpq_ne hp_F hq_F
    refine ⟨gc, fun j hj_eq ↦ ?_, hgc_out, hgc_F⟩
    have hj_mem : j ∈ J_nm := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq⟩
    let r : Fin J_nm.card := eJ.symm ⟨j, hj_mem⟩
    have hr : (eJ r).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj_mem⟩)
    simpa [p_loc, q_loc, hr] using hgc_pq r
  choose g_cell hg_cell_pq hg_cell_out hg_cell_F using hcell_homeo
  let S_cell : Fin m_c → Set (ℝ × ℝ) := fun c_idx ↦ planeCell C δ s₁ s₂ (nm_enum c_idx).1
  have hS_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (S_cell c₁) (S_cell c₂)) := fun c₁ c₂ hne ↦
    disjoint_planeCell C hδ s₁ s₂ fun h ↦ hne (nm_enum.injective (Subtype.ext h))
  obtain ⟨G_tot, hG_in, hG_out⟩ :=
    compose_disjoint_homeomorphs_plane m_c S_cell g_cell hS_disj hg_cell_out
  have hS_sub_C : ∀ c_idx, S_cell c_idx ⊆ C := fun _ _ hx ↦ hx.2
  have hG_rist : G_tot ∈ Homeomorph.rigidStabilizer C := by
    rw [Homeomorph.mem_rigidStabilizer_iff]
    intro x hxC
    exact hG_out x fun hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨c_idx, hxc⟩
      exact hxC (hS_sub_C c_idx hxc)
  let h_pass : C ≃ₜ C := Homeomorph.rigidStabilizerRestrictMonoidHom C ⟨G_tot, hG_rist⟩
  have hh_coe : ∀ z : C, (h_pass z : ℝ × ℝ) = G_tot z.1 := fun z ↦
    Homeomorph.coe_rigidStabilizerRestrictMonoidHom_apply C ⟨G_tot, hG_rist⟩ z
  refine ⟨h_pass, fun j hj ↦ ?_, fun j hj_not ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · apply Subtype.ext; rw [hh_coe]
    let j_sub : {j : Fin k // j ∈ I_pass} := ⟨j, hj⟩
    have hc_mem : cellOf j_sub ∈ activeCells := Finset.mem_image_of_mem cellOf (Finset.mem_univ _)
    let c_idx : Fin m_c := nm_enum.symm ⟨cellOf j_sub, hc_mem⟩
    have hc_eq : (nm_enum c_idx).1 = cellOf j_sub :=
      congrArg Subtype.val (nm_enum.apply_symm_apply ⟨cellOf j_sub, hc_mem⟩)
    have ha_in_S : (a j : ℝ × ℝ) ∈ S_cell c_idx := by
      change (a j : ℝ × ℝ) ∈ planeCell C δ s₁ s₂ (nm_enum c_idx).1
      rw [hc_eq]; exact (hcell_mem j_sub).1
    rw [hG_in c_idx (a j : ℝ × ℝ) ha_in_S]
    exact hg_cell_pq c_idx j_sub hc_eq.symm
  · apply Subtype.ext; rw [hh_coe]
    by_cases hx : (a j : ℝ × ℝ) ∈ ⋃ c_idx, S_cell c_idx
    · rcases mem_iUnion.mp hx with ⟨c_idx, hxc⟩
      rw [hG_in c_idx _ hxc]
      exact hg_cell_F c_idx _ ⟨j, hj_not, Or.inl rfl⟩
    · exact hG_out _ hx
  · apply Subtype.ext; rw [hh_coe]
    by_cases hx : (b' j : ℝ × ℝ) ∈ ⋃ c_idx, S_cell c_idx
    · rcases mem_iUnion.mp hx with ⟨c_idx, hxc⟩
      rw [hG_in c_idx _ hxc]
      exact hg_cell_F c_idx _ ⟨j, hj_not, Or.inr rfl⟩
    · exact hG_out _ hx
  · rw [hh_coe]
    by_cases hx : (x : ℝ × ℝ) ∈ ⋃ c_idx, S_cell c_idx
    · rcases mem_iUnion.mp hx with ⟨c_idx, hxc⟩
      rw [hG_in c_idx _ hxc]
      have hgx_in : g_cell c_idx x.1 ∈ S_cell c_idx := by
        by_contra hnot
        have hmov := hg_cell_out c_idx _ hnot
        have heq := (g_cell c_idx).injective hmov
        exact hnot (heq.symm ▸ hxc)
      exact diam_planeCell_le s₁ s₂ (nm_enum c_idx).1 hxc hgx_in
    · rw [hG_out _ hx, dist_self]; positivity

/-- Every open convex subset `C` of `ℝ × ℝ` satisfies property (P). -/
private theorem hasPropertyP_open_convex_plane {C : Set (ℝ × ℝ)} (hCo : IsOpen C)
    (hCc : Convex ℝ C) : HasPropertyP C := by
  classical
  intro V hV
  rw [uniformity_setCoe, mem_comap] at hV
  rcases hV with ⟨V_ent, hV_ent, hV_sub⟩
  obtain ⟨ε, hε, hε_ent⟩ := Metric.mem_uniformity_dist.mp hV_ent
  let δ : ℝ := ε / 9
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U : Set (C × C) := {p | dist (p.1 : ℝ × ℝ) (p.2 : ℝ × ℝ) < δ / 2}
  have hU_mem : U ∈ 𝓤 C := by
    rw [uniformity_setCoe, mem_comap]
    refine ⟨{p | dist p.1 p.2 < δ / 2}, Metric.mem_uniformity_dist.mpr ⟨δ / 2, half_pos hδ, ?_⟩,
      Subset.rfl⟩
    intro p₁ p₂ hp; exact hp
  refine ⟨U, hU_mem, fun k _hk a b ha hb hab ↦ ?_⟩
  have hb_rad : ∀ j : Fin k, ∃ r > 0, Metric.ball (b j : ℝ × ℝ) r ⊆ C ∧
      ∀ i : Fin k, i ≠ j → r ≤ dist (b j : ℝ × ℝ) (b i : ℝ × ℝ) / 2 := by
    intro j
    obtain ⟨r₀, hr₀, hr₀C⟩ := Metric.isOpen_iff.mp hCo (b j : ℝ × ℝ) (b j).2
    let S_other : Finset (Fin k) := Finset.univ.erase j
    by_cases hne : S_other.Nonempty
    · let r_sep : ℝ := S_other.inf' hne (fun i ↦ dist (b j : ℝ × ℝ) (b i : ℝ × ℝ) / 2)
      have hr_sep_pos : 0 < r_sep := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hne_val : (b j : ℝ × ℝ) ≠ (b i : ℝ × ℝ) := fun h ↦ hij (hb (Subtype.ext h)).symm
        exact half_pos (dist_pos.mpr hne_val)
      refine ⟨min r₀ r_sep, lt_min hr₀ hr_sep_pos,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀C, fun i hij ↦ ?_⟩
      exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    · refine ⟨r₀, hr₀, hr₀C, fun i hij ↦ ?_⟩
      exact absurd ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩ hne
  choose r_b hr_b_pos hr_b_C hr_b_sep using hb_rad
  let r_j : Fin k → ℝ := fun j ↦ min (δ / 2) (r_b j)
  have hr_j_pos : ∀ j, 0 < r_j j := fun j ↦ lt_min (half_pos hδ) (hr_b_pos j)
  have hball_sub_C : ∀ j, Metric.ball (b j : ℝ × ℝ) (r_j j) ⊆ C := fun j ↦
    (Metric.ball_subset_ball (min_le_right _ _)).trans (hr_b_C j)
  have hball_disj : Pairwise (fun i j : Fin k ↦
      Disjoint (Metric.ball (b i : ℝ × ℝ) (r_j i)) (Metric.ball (b j : ℝ × ℝ) (r_j j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have htri := dist_triangle_left (b i : ℝ × ℝ) (b j : ℝ × ℝ) z
    have hri : r_j i ≤ dist (b i : ℝ × ℝ) (b j : ℝ × ℝ) / 2 :=
      (min_le_right _ _).trans (hr_b_sep i j hij.symm)
    have hrj : r_j j ≤ dist (b j : ℝ × ℝ) (b i : ℝ × ℝ) / 2 :=
      (min_le_right _ _).trans (hr_b_sep j i hij)
    rw [dist_comm (b j : ℝ × ℝ)] at hrj
    linarith
  have hb'_ex : ∀ j : Fin k, ∃ y ∈ Metric.ball (b j : ℝ × ℝ) (r_j j),
      ∀ i : Fin k, y ≠ (a i : ℝ × ℝ) := by
    intro j
    have hbad_fin : (⋃ i : Fin k,
        {t : ℝ | ((b j : ℝ × ℝ).1 + t, (b j : ℝ × ℝ).2) = (a i : ℝ × ℝ)}).Finite := by
      refine Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have := congrArg Prod.fst (ht₁.trans ht₂.symm)
      dsimp only at this; linarith
    have hIoo_inf : (Ioo (0 : ℝ) (r_j j)).Infinite :=
      Set.infinite_coe_iff.mp (Ioo.infinite (hr_j_pos j))
    obtain ⟨t, ⟨ht0, htr⟩, ht_good⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
    refine ⟨((b j : ℝ × ℝ).1 + t, (b j : ℝ × ℝ).2), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      simp [abs_of_pos ht0, htr, hr_j_pos j]
    · exact fun i heq ↦ ht_good (mem_iUnion.mpr ⟨i, heq⟩)
  choose b'_val hb'_ball hb'_ne_a using hb'_ex
  let b' : Fin k → C := fun j ↦ ⟨b'_val j, hball_sub_C j (hb'_ball j)⟩
  have hb'_inj : Injective b' := fun i j hij ↦ by
    by_contra hne
    have hij' : b'_val i = b'_val j := congrArg Subtype.val hij
    exact disjoint_left.mp (hball_disj hne) (hb'_ball i) (hij' ▸ hb'_ball j)
  have hab'_ne : ∀ i j, a i ≠ b' j := fun i j h ↦ hb'_ne_a j i (congrArg Subtype.val h).symm
  have hab'_dist : ∀ j, dist (a j : ℝ × ℝ) (b' j : ℝ × ℝ) < δ := by
    intro j
    have h1 : dist (a j : ℝ × ℝ) (b j : ℝ × ℝ) < δ / 2 := hab j
    have h2 : dist (b' j : ℝ × ℝ) (b j : ℝ × ℝ) < r_j j := hb'_ball j
    have h3 : r_j j ≤ δ / 2 := min_le_left _ _
    have htri := dist_triangle_right (a j : ℝ × ℝ) (b' j : ℝ × ℝ) (b j : ℝ × ℝ)
    linarith
  have hex_cell_4 : ∀ j : Fin k,
      (∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 0 0 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 0 0 nm) ∨
      (∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 1 0 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 1 0 nm) ∨
      (∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 0 1 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 0 1 nm) ∨
      (∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 1 1 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 1 1 nm) := by
    intro j
    have hd := hab'_dist j
    rw [Prod.dist_eq, max_lt_iff] at hd
    obtain ⟨s₁, hs₁, n, ha1, hb1⟩ := exists_interval_shift_1d hδ (Real.dist_eq _ _ ▸ hd.1)
    obtain ⟨s₂, hs₂, m, ha2, hb2⟩ := exists_interval_shift_1d hδ (Real.dist_eq _ _ ▸ hd.2)
    rcases hs₁ with rfl | h1
    · rcases hs₂ with rfl | h2
      · exact Or.inl ⟨(n, m), ⟨⟨ha1, ha2⟩, (a j).2⟩, ⟨⟨hb1, hb2⟩, (b' j).2⟩⟩
      · rw [mem_singleton_iff.mp h2] at ha2 hb2
        exact Or.inr (Or.inr (Or.inl ⟨(n, m), ⟨⟨ha1, ha2⟩, (a j).2⟩, ⟨⟨hb1, hb2⟩, (b' j).2⟩⟩))
    · rw [mem_singleton_iff.mp h1] at ha1 hb1
      rcases hs₂ with rfl | h2
      · exact Or.inr (Or.inl ⟨(n, m), ⟨⟨ha1, ha2⟩, (a j).2⟩, ⟨⟨hb1, hb2⟩, (b' j).2⟩⟩)
      · rw [mem_singleton_iff.mp h2] at ha2 hb2
        exact Or.inr (Or.inr (Or.inr ⟨(n, m), ⟨⟨ha1, ha2⟩, (a j).2⟩, ⟨⟨hb1, hb2⟩, (b' j).2⟩⟩))
  let P₁ : Fin k → Prop := fun j ↦
    ∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 0 0 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 0 0 nm
  let P₂ : Fin k → Prop := fun j ↦
    ∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 1 0 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 1 0 nm
  let P₃ : Fin k → Prop := fun j ↦
    ∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 0 1 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 0 1 nm
  let P₄ : Fin k → Prop := fun j ↦
    ∃ nm, (a j : ℝ × ℝ) ∈ planeCell C δ 1 1 nm ∧ (b' j : ℝ × ℝ) ∈ planeCell C δ 1 1 nm
  let I₁ : Finset (Fin k) := Finset.univ.filter P₁
  let I₂ : Finset (Fin k) := (Finset.univ \ I₁).filter P₂
  let I₃ : Finset (Fin k) := ((Finset.univ \ I₁) \ I₂).filter P₃
  let I₄ : Finset (Fin k) := (((Finset.univ \ I₁) \ I₂) \ I₃).filter P₄
  obtain ⟨h₁, hh₁_in, hh₁_out, hh₁_dist⟩ :=
    grid_pass_plane hCo hCc hδ 0 0 a b' ha hb'_inj hab'_ne I₁
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  obtain ⟨h₂, hh₂_in, hh₂_out, hh₂_dist⟩ :=
    grid_pass_plane hCo hCc hδ 1 0 a b' ha hb'_inj hab'_ne I₂
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  obtain ⟨h₃, hh₃_in, hh₃_out, hh₃_dist⟩ :=
    grid_pass_plane hCo hCc hδ 0 1 a b' ha hb'_inj hab'_ne I₃
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  obtain ⟨h₄, hh₄_in, hh₄_out, hh₄_dist⟩ :=
    grid_pass_plane hCo hCc hδ 1 1 a b' ha hb'_inj hab'_ne I₄
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  have hf_ex : ∀ j : Fin k, ∃ fj : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      fj (b' j : ℝ × ℝ) = (b j : ℝ × ℝ) ∧
      ∀ x : ℝ × ℝ, x ∉ Metric.ball (b j : ℝ × ℝ) (r_j j) → fj x = x := fun j ↦
    exists_homeomorph_apply_eq_compl_fixed Metric.isOpen_ball
      ((convex_ball (b j : ℝ × ℝ) (r_j j)).isConnected
        ⟨(b j : ℝ × ℝ), Metric.mem_ball_self (hr_j_pos j)⟩)
      (hb'_ball j) (Metric.mem_ball_self (hr_j_pos j))
  choose f_corr hf_b'b hf_fix using hf_ex
  obtain ⟨F_corr, hF_in, hF_out⟩ := compose_disjoint_homeomorphs_plane k
    (fun j ↦ Metric.ball (b j : ℝ × ℝ) (r_j j)) f_corr hball_disj hf_fix
  have hF_rist : F_corr ∈ Homeomorph.rigidStabilizer C := by
    rw [Homeomorph.mem_rigidStabilizer_iff]
    intro x hxC
    exact hF_out x fun hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
      exact hxC (hball_sub_C j hxj)
  let h_corr : C ≃ₜ C := Homeomorph.rigidStabilizerRestrictMonoidHom C ⟨F_corr, hF_rist⟩
  have hh_corr_coe : ∀ z : C, (h_corr z : ℝ × ℝ) = F_corr z.1 := fun z ↦
    Homeomorph.coe_rigidStabilizerRestrictMonoidHom_apply C ⟨F_corr, hF_rist⟩ z
  have hh_corr_b' : ∀ j : Fin k, h_corr (b' j) = b j := fun j ↦ by
    apply Subtype.ext; rw [hh_corr_coe, hF_in j _ (hb'_ball j), hf_b'b j]
  have hh_corr_dist : ∀ z : C, dist (z : ℝ × ℝ) (h_corr z : ℝ × ℝ) < δ := by
    intro z; rw [hh_corr_coe]
    by_cases hz : (z : ℝ × ℝ) ∈ ⋃ j, Metric.ball (b j : ℝ × ℝ) (r_j j)
    · rcases mem_iUnion.mp hz with ⟨j, hzj⟩
      rw [hF_in j _ hzj]
      have hfj_in : f_corr j z.1 ∈ Metric.ball (b j : ℝ × ℝ) (r_j j) := by
        by_contra hnot
        have hmov := hf_fix j _ hnot
        exact hnot (((f_corr j).injective hmov).symm ▸ hzj)
      have h1 : dist z.1 (b j : ℝ × ℝ) < r_j j := hzj
      have h2 : dist (f_corr j z.1) (b j : ℝ × ℝ) < r_j j := hfj_in
      have h3 : r_j j ≤ δ / 2 := min_le_left _ _
      have htri := dist_triangle_right z.1 (f_corr j z.1) (b j : ℝ × ℝ)
      linarith
    · rw [hF_out _ hz, dist_self]; exact hδ
  let h_grid : C ≃ₜ C := ((h₁.trans h₂).trans h₃).trans h₄
  let h_tot : C ≃ₜ C := h_grid.trans h_corr
  refine ⟨h_tot, fun j ↦ ?_, fun x ↦ ?_⟩
  · change h_corr (h₄ (h₃ (h₂ (h₁ (a j))))) = b j
    suffices hgrid_eq : h₄ (h₃ (h₂ (h₁ (a j)))) = b' j by rw [hgrid_eq, hh_corr_b']
    by_cases hj1 : j ∈ I₁
    · have hj2 : j ∉ I₂ := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hj1
      have hj3 : j ∉ I₃ := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hj1
      have hj4 : j ∉ I₄ := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp h).1).1).1).2 hj1
      rw [hh₁_in j hj1, (hh₂_out j hj2).2, (hh₃_out j hj3).2, (hh₄_out j hj4).2]
    · by_cases hj2 : j ∈ I₂
      · have hj3 : j ∉ I₃ := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hj2
        have hj4 : j ∉ I₄ := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hj2
        rw [(hh₁_out j hj1).1, hh₂_in j hj2, (hh₃_out j hj3).2, (hh₄_out j hj4).2]
      · by_cases hj3 : j ∈ I₃
        · have hj4 : j ∉ I₄ := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hj3
          rw [(hh₁_out j hj1).1, (hh₂_out j hj2).1, hh₃_in j hj3, (hh₄_out j hj4).2]
        · have hj4 : j ∈ I₄ := by
            have hp1 : ¬ P₁ j := fun h ↦ hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            have hs1 : j ∈ Finset.univ \ I₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj1⟩
            have hp2 : ¬ P₂ j := fun h ↦ hj2 (Finset.mem_filter.mpr ⟨hs1, h⟩)
            have hs2 : j ∈ (Finset.univ \ I₁) \ I₂ := Finset.mem_sdiff.mpr ⟨hs1, hj2⟩
            have hp3 : ¬ P₃ j := fun h ↦ hj3 (Finset.mem_filter.mpr ⟨hs2, h⟩)
            have hs3 : j ∈ ((Finset.univ \ I₁) \ I₂) \ I₃ := Finset.mem_sdiff.mpr ⟨hs2, hj3⟩
            have hp4 : P₄ j := by
              rcases hex_cell_4 j with h | h | h | h
              · exact absurd h hp1
              · exact absurd h hp2
              · exact absurd h hp3
              · exact h
            exact Finset.mem_filter.mpr ⟨hs3, hp4⟩
          rw [(hh₁_out j hj1).1, (hh₂_out j hj2).1, (hh₃_out j hj3).1, hh₄_in j hj4]
  · apply hV_sub; apply hε_ent
    change dist (x : ℝ × ℝ) (h_corr (h₄ (h₃ (h₂ (h₁ x)))) : ℝ × ℝ) < ε
    let x₁ := h₁ x; let x₂ := h₂ x₁; let x₃ := h₃ x₂; let x₄ := h₄ x₃
    have d1 := hh₁_dist x
    have d2 := hh₂_dist x₁
    have d3 := hh₃_dist x₂
    have d4 := hh₄_dist x₃
    have d5 := hh_corr_dist x₄
    have t1 := dist_triangle (x : ℝ × ℝ) (x₁ : ℝ × ℝ) (h_corr x₄ : ℝ × ℝ)
    have t2 := dist_triangle (x₁ : ℝ × ℝ) (x₂ : ℝ × ℝ) (h_corr x₄ : ℝ × ℝ)
    have t3 := dist_triangle (x₂ : ℝ × ℝ) (x₃ : ℝ × ℝ) (h_corr x₄ : ℝ × ℝ)
    have t4 := dist_triangle (x₃ : ℝ × ℝ) (x₄ : ℝ × ℝ) (h_corr x₄ : ℝ × ℝ)
    dsimp [δ] at *; linarith

/-- **Property (P) for open convex sets in dimension at least `2`**: every open convex subset `C`
of a Hausdorff real locally convex space `X` of real dimension at least `2` satisfies
property (P). -/
theorem hasPropertyP_open_convex {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [PolynormableSpace ℝ X] [T2Space X] (hrank : 2 ≤ Module.rank ℝ X)
    {C : Set X} (hCo : IsOpen C) (hCc : Convex ℝ C) : HasPropertyP C := by
  by_cases hrank3 : 3 ≤ Module.rank ℝ X
  · exact (isStronglyLocallyMultihomogeneous_open_convex hrank3 hCo hCc).hasPropertyP
  · push Not at hrank3
    have h_lt_aleph0 : Module.rank ℝ X < ℵ₀ :=
      hrank3.trans Cardinal.ofNat_lt_aleph0
    have : Module.Finite ℝ X := Module.rank_lt_aleph0_iff.mp h_lt_aleph0
    have hfinrank : Module.finrank ℝ X = 2 := by
      have hcast := Module.finrank_eq_rank ℝ X
      have hle2 : ((2 : ℕ) : Cardinal) ≤ (Module.finrank ℝ X : Cardinal) := hcast ▸ hrank
      have hlt3 : (Module.finrank ℝ X : Cardinal) < ((3 : ℕ) : Cardinal) := hcast ▸ hrank3
      have h1 : 2 ≤ Module.finrank ℝ X := Nat.cast_le.mp hle2
      have h2 : Module.finrank ℝ X < 3 := Nat.cast_lt.mp hlt3
      omega
    have hfinrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    obtain ⟨e_lin⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq (R := ℝ) (M := X)
      (M' := ℝ × ℝ).mpr (by
        rw [← Module.finrank_eq_rank ℝ X, ← Module.finrank_eq_rank ℝ (ℝ × ℝ),
          hfinrank, hfinrank_plane, Cardinal.lift_natCast, Cardinal.lift_natCast])
    let e_cle : X ≃L[ℝ] (ℝ × ℝ) := e_lin.toContinuousLinearEquiv
    let e_u : X ≃ᵤ (ℝ × ℝ) := continuousLinearEquivToUniformEquiv e_cle
    let C' : Set (ℝ × ℝ) := e_cle '' C
    have hC'_open : IsOpen C' := e_cle.toHomeomorph.isOpenMap C hCo
    have hC'_conv : Convex ℝ C' := hCc.linear_image e_cle.toLinearMap
    have hinv_mem : ∀ y : C', e_u.symm y.1 ∈ C := fun y ↦ by
      rcases y.2 with ⟨x, hx, heqx⟩
      have heq : (y : ℝ × ℝ) = e_u x := heqx.symm
      rw [heq, e_u.symm_apply_apply]; exact hx
    let e_sub : C ≃ᵤ C' :=
      { toFun := fun x ↦ ⟨e_u x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨e_u.symm y.1, hinv_mem y⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e_u.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e_u.apply_symm_apply y)
        uniformContinuous_toFun :=
          (e_u.uniformContinuous.comp uniformContinuous_subtype_val).subtype_mk _
        uniformContinuous_invFun :=
          (e_u.symm.uniformContinuous.comp uniformContinuous_subtype_val).subtype_mk hinv_mem }
    exact (hasPropertyP_iff_of_uniformEquiv e_sub).mpr
      (hasPropertyP_open_convex_plane hC'_open hC'_conv)

private lemma two_le_rank_real_of_nontrivial_complex {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [Nontrivial X] : 2 ≤ Module.rank ℝ X := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let f : Fin 2 → X := ![v, (Complex.I : ℂ) • v]
  have hf : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • v + c 1 • ((Complex.I : ℂ) • v) = 0 := by
      simpa [Fin.sum_univ_two, f] using hc
    have hcomplex : ((c 0 : ℂ) + (c 1 : ℂ) * Complex.I) • v = 0 := by
      rw [add_smul, mul_smul]
      change (algebraMap ℝ ℂ (c 0)) • v + (algebraMap ℝ ℂ (c 1)) • ((Complex.I : ℂ) • v) = 0
      rw [algebraMap_smul, algebraMap_smul]; exact hsum
    have hzero_c : (c 0 : ℂ) + (c 1 : ℂ) * Complex.I = 0 :=
      (smul_eq_zero.mp hcomplex).resolve_right hv
    fin_cases i
    · simpa using congrArg Complex.re hzero_c
    · simpa using congrArg Complex.im hzero_c
  simpa using hf.cardinal_lift_le_rank

/-- **Unconditional complex-scalar property (P)**: in any Hausdorff complex locally convex space
`X`, every open convex subset `C` satisfies property (P) without any restriction on the dimension of
`X`. -/
theorem hasPropertyP_open_convex_complex {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℂ X]
    [T2Space X] {C : Set X} (hCo : IsOpen C) (hCc : Convex ℝ C) :
    HasPropertyP C := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have : Subsingleton C := ⟨fun _ _ ↦ Subtype.ext (hsub.elim _ _)⟩
    exact hasPropertyP_of_subsingleton C
  · have : PolynormableSpace ℝ X := polynormableSpace_real_of_rcLike ℂ X
    exact hasPropertyP_open_convex two_le_rank_real_of_nontrivial_complex hCo hCc

/-- Every continuous injective function `f : ℝ → ℝ` is either strictly increasing or strictly
decreasing. -/
private lemma strictMono_or_strictAnti_of_continuous_injective {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_inj : Injective f) : StrictMono f ∨ StrictAnti f := by
  have hpos_lemma : ∀ {g : ℝ → ℝ}, Continuous g → Injective g → g 0 < g 1 → StrictMono g := by
    intro g hg_cont hg_inj hg01
    let U_lt : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU_conv : Convex ℝ U_lt := by
      intro p hp q hq a b ha hb hab
      change a * p.1 + b * q.1 < a * p.2 + b * q.2
      have hp' : p.1 < p.2 := hp
      have hq' : q.1 < q.2 := hq
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1 : a * p.1 < a * p.2 := mul_lt_mul_of_pos_left hp' ha_pos
        have h2 : b * q.1 ≤ b * q.2 := mul_le_mul_of_nonneg_left hq'.le hb
        linarith
    let O_pos : Set (ℝ × ℝ) := {p | g p.1 < g p.2}
    let O_neg : Set (ℝ × ℝ) := {p | g p.2 < g p.1}
    have hO_pos : IsOpen O_pos :=
      isOpen_lt (hg_cont.comp continuous_fst) (hg_cont.comp continuous_snd)
    have hO_neg : IsOpen O_neg :=
      isOpen_lt (hg_cont.comp continuous_snd) (hg_cont.comp continuous_fst)
    have hcov : U_lt ⊆ O_pos ∪ O_neg := fun p (hp : p.1 < p.2) ↦ by
      have hne : g p.1 ≠ g p.2 := fun h ↦ hp.ne (hg_inj h)
      exact hne.lt_or_gt
    intro x y hxy
    by_contra hnot
    have hneg : (x, y) ∈ O_neg := (hcov hxy).resolve_left hnot
    obtain ⟨z, _, hz1, hz2⟩ := hU_conv.isPreconnected O_pos O_neg hO_pos hO_neg hcov
      ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one, hg01⟩ ⟨(x, y), hxy, hneg⟩
    have hz1' : g z.1 < g z.2 := hz1
    have hz2' : g z.2 < g z.1 := hz2
    exact lt_asymm hz1' hz2'
  have h01 : f 0 ≠ f 1 := fun h ↦ zero_ne_one (hf_inj h)
  rcases h01.lt_or_gt with hinc | hdec
  · exact Or.inl (hpos_lemma hf_cont hf_inj hinc)
  · right
    have hmono := hpos_lemma hf_cont.neg (fun x y h ↦ hf_inj (neg_inj.mp h)) (neg_lt_neg hdec)
    intro x y hxy; exact neg_lt_neg_iff.mp (hmono hxy)

/-- **One-dimensional real counterexample**: the real line `ℝ` (a 1-dimensional Hausdorff real
locally convex space) does **not** satisfy property (P). -/
theorem not_hasPropertyP_real : ¬ HasPropertyP ℝ := by
  intro hP
  have hV : {p : ℝ × ℝ | dist p.1 p.2 < 1} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨1, zero_lt_one, fun _ _ h ↦ h⟩
  obtain ⟨U, hU, hmult⟩ := hP _ hV
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
  let r : ℝ := min (δ / 3) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  let a : Fin 2 → ℝ := ![0, r]
  let b : Fin 2 → ℝ := ![r, 0]
  have ha_inj : Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢ <;> linarith
  have hb_inj : Injective b := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢ <;> linarith
  have hab : ∀ j : Fin 2, (a j, b j) ∈ U := by
    intro j; apply hδU
    fin_cases j
    · change dist (0 : ℝ) r < δ
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr]
      exact (min_le_left _ _).trans_lt (by linarith)
    · change dist r (0 : ℝ) < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨h, hmap, hclose⟩ := hmult 2 (by omega) a b ha_inj hb_inj hab
  have hh0 : h 0 = r := by simpa [a, b] using hmap 0
  have hhr : h r = 0 := by simpa [a, b] using hmap 1
  rcases strictMono_or_strictAnti_of_continuous_injective h.continuous h.injective with
    hmono | hanti
  · have hlt := hmono hr; rw [hh0, hhr] at hlt; linarith
  · have hlt := hanti (by norm_num : (0 : ℝ) < 2)
    rw [hh0] at hlt
    have hr_half : r ≤ 1 / 2 := min_le_right _ _
    have hc2 : dist (2 : ℝ) (h 2) < 1 := hclose 2
    rw [Real.dist_eq, abs_lt] at hc2
    linarith

/-- Consequently, `Set.univ : Set ℝ` (an open convex subset of the 1-dimensional real locally
convex space `ℝ`) does **not** satisfy property (P). -/
theorem not_hasPropertyP_univ_real : ¬ HasPropertyP (Set.univ : Set ℝ) := by
  let e : (Set.univ : Set ℝ) ≃ᵤ ℝ :=
    { toEquiv := Equiv.Set.univ ℝ
      uniformContinuous_toFun := uniformContinuous_subtype_val
      uniformContinuous_invFun := uniformContinuous_id.subtype_mk _ }
  rw [hasPropertyP_iff_of_uniformEquiv e]
  exact not_hasPropertyP_real

end PropertyPOpenConvex

/-! ### 2. Uniform-space chains, cycles, shadowing, and Walters topological stability -/

section UniformTopologicalStability

/-- A finite sequence `x : ℕ → X` of length `k ≥ 1` is a **`U`-chain** for `f : X → X` on a
uniform space `X` if `(f (x j), x (j + 1)) ∈ U` for all `0 ≤ j < k`. -/
def IsUniformChain {X : Type*} (f : X → X) (U : Set (X × X)) (k : ℕ) (x : ℕ → X) : Prop :=
  1 ≤ k ∧ ∀ j < k, (f (x j), x (j + 1)) ∈ U

/-- Definitional unfolding of `IsUniformChain`. -/
theorem isUniformChain_def {X : Type*} (f : X → X) (U : Set (X × X)) (k : ℕ) (x : ℕ → X) :
    IsUniformChain f U k x = (1 ≤ k ∧ ∀ j < k, (f (x j), x (j + 1)) ∈ U) := rfl

/-- Logical characterization of `IsUniformChain`. -/
@[simp, grind =] theorem isUniformChain_iff {X : Type*} {f : X → X} {U : Set (X × X)} {k : ℕ}
    {x : ℕ → X} :
    IsUniformChain f U k x ↔ 1 ≤ k ∧ ∀ j < k, (f (x j), x (j + 1)) ∈ U := Iff.rfl

/-- A finite sequence `x : ℕ → X` of length `k ≥ 1` is a **`U`-cycle** for `f : X → X` if it is a
`U`-chain with `x k = x 0`. -/
def IsUniformCycle {X : Type*} (f : X → X) (U : Set (X × X)) (k : ℕ) (x : ℕ → X) : Prop :=
  IsUniformChain f U k x ∧ x k = x 0

/-- Definitional unfolding of `IsUniformCycle`. -/
theorem isUniformCycle_def {X : Type*} (f : X → X) (U : Set (X × X)) (k : ℕ) (x : ℕ → X) :
    IsUniformCycle f U k x = (IsUniformChain f U k x ∧ x k = x 0) := rfl

/-- Logical characterization of `IsUniformCycle`. -/
@[simp, grind =] theorem isUniformCycle_iff {X : Type*} {f : X → X} {U : Set (X × X)} {k : ℕ}
    {x : ℕ → X} :
    IsUniformCycle f U k x ↔ IsUniformChain f U k x ∧ x k = x 0 := Iff.rfl

/-- A map `f : X → X` on a uniform space `X` has the **finite shadowing property** if for every
`V ∈ 𝓤 X`, there exists `U ∈ 𝓤 X` such that every `U`-chain `(x_j)_{j=0}^k` is `V`-shadowed by an
orbit `(f^[j] a)_{j=0}^k`. -/
def HasFiniteShadowingUniform {X : Type*} [UniformSpace X] (f : X → X) : Prop :=
  ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
    IsUniformChain f U k x → ∃ a : X, ∀ j ≤ k, (x j, f^[j] a) ∈ V

/-- Definitional unfolding of `HasFiniteShadowingUniform`. -/
theorem hasFiniteShadowingUniform_def {X : Type*} [UniformSpace X] (f : X → X) :
    HasFiniteShadowingUniform f =
      (∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
        IsUniformChain f U k x → ∃ a : X, ∀ j ≤ k, (x j, f^[j] a) ∈ V) := rfl

/-- Logical characterization of `HasFiniteShadowingUniform`. -/
@[simp, grind =] theorem hasFiniteShadowingUniform_iff {X : Type*} [UniformSpace X] {f : X → X} :
    HasFiniteShadowingUniform f ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
        IsUniformChain f U k x → ∃ a : X, ∀ j ≤ k, (x j, f^[j] a) ∈ V := Iff.rfl

/-- A map `f : X → X` on a uniform space `X` has the **strict periodic shadowing property** if for
every `V ∈ 𝓤 X`, there exists `U ∈ 𝓤 X` such that every `U`-cycle `(x_j)_{j=0}^k` is `V`-shadowed
by a `k`-periodic point `a : X` (`f^[k] a = a`). -/
def HasStrictPeriodicShadowingUniform {X : Type*} [UniformSpace X] (f : X → X) : Prop :=
  ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
    IsUniformCycle f U k x → ∃ a : X, f^[k] a = a ∧ ∀ j ≤ k, (x j, f^[j] a) ∈ V

/-- Definitional unfolding of `HasStrictPeriodicShadowingUniform`. -/
theorem hasStrictPeriodicShadowingUniform_def {X : Type*} [UniformSpace X] (f : X → X) :
    HasStrictPeriodicShadowingUniform f =
      (∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
        IsUniformCycle f U k x → ∃ a : X, f^[k] a = a ∧ ∀ j ≤ k, (x j, f^[j] a) ∈ V) := rfl

/-- Logical characterization of `HasStrictPeriodicShadowingUniform`. -/
@[simp, grind =] theorem hasStrictPeriodicShadowingUniform_iff {X : Type*} [UniformSpace X]
    {f : X → X} :
    HasStrictPeriodicShadowingUniform f ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
        IsUniformCycle f U k x → ∃ a : X, f^[k] a = a ∧ ∀ j ≤ k, (x j, f^[j] a) ∈ V := Iff.rfl

/-- A homeomorphism `f : X ≃ₜ X` of a uniform space `X` is **topologically stable** if for every
`V ∈ 𝓤 X`, there exists `U ∈ 𝓤 X` such that for every homeomorphism `g : X ≃ₜ X` satisfying
`(f x, g x) ∈ U` for all `x : X`, there exists a continuous map `h : C(X, X)` with `h ∘ g = f ∘ h`
and `(x, h x) ∈ V` for all `x : X`. -/
def IsTopologicallyStableUniform {X : Type*} [UniformSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ g : X ≃ₜ X, (∀ x : X, (f x, g x) ∈ U) →
    ∃ h : C(X, X), (∀ x : X, h (g x) = f (h x)) ∧ (∀ x : X, (x, h x) ∈ V)

/-- Definitional unfolding of `IsTopologicallyStableUniform`. -/
theorem isTopologicallyStableUniform_def {X : Type*} [UniformSpace X] (f : X ≃ₜ X) :
    IsTopologicallyStableUniform f =
      (∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ g : X ≃ₜ X, (∀ x : X, (f x, g x) ∈ U) →
        ∃ h : C(X, X), (∀ x : X, h (g x) = f (h x)) ∧ (∀ x : X, (x, h x) ∈ V)) := rfl

/-- Logical characterization of `IsTopologicallyStableUniform`. -/
@[simp, grind =] theorem isTopologicallyStableUniform_iff {X : Type*} [UniformSpace X]
    {f : X ≃ₜ X} :
    IsTopologicallyStableUniform f ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ g : X ≃ₜ X, (∀ x : X, (f x, g x) ∈ U) →
        ∃ h : C(X, X), (∀ x : X, h (g x) = f (h x)) ∧ (∀ x : X, (x, h x) ∈ V) := Iff.rfl

/-- Semiconjugacy `h ∘ g = f ∘ h` intertwines all iterates `g^[j]` and `f^[j]`. -/
private lemma semiconj_iterate {X : Type*} {f g h : X → X} (hcomm : ∀ x, h (g x) = f (h x))
    (j : ℕ) (x : X) : h (g^[j] x) = f^[j] (h x) :=
  Function.Semiconj.iterate_right hcomm j x

/-- In a perfect `T1Space` (in particular, any perfect Hausdorff uniform space), every neighborhood
of any point contains a point avoiding any given finite set. -/
private lemma exists_mem_nhds_notMem_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] (x : X) {N : Set X} (hN : N ∈ 𝓝 x) {F : Set X} (hF : F.Finite) :
    ∃ y ∈ N, y ∉ F := by
  have hne : (𝓝[≠] x).NeBot := PerfectSpace.not_isolated x
  have hopen : IsOpen (F \ {x})ᶜ := (hF.subset sdiff_subset).isClosed.isOpen_compl
  have hx_mem : x ∈ (F \ {x})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨y, hy⟩ := hne.nonempty_of_mem
    (inter_mem_nhdsWithin _ (inter_mem hN (hopen.mem_nhds hx_mem)))
  have hy_ne : y ≠ x := hy.1
  have hyN : y ∈ N := hy.2.1
  have hyF : y ∉ F \ {x} := hy.2.2
  exact ⟨y, hyN, fun h ↦ hyF ⟨h, hy_ne⟩⟩

/-- Inductive perturbation of a `W`-chain `(x_j)_{j=0}^k` in a perfect Hausdorff uniform space into
a chain `(y_j)_{j=0}^k` whose first `k` points `y_0, ..., y_{k-1}` are pairwise distinct, whose
targets `y_1, ..., y_k` are pairwise distinct, with `(x_j, y_j) ∈ W` for all `j ≤ k` and
`(f (y_j), y_{j+1}) ∈ W ○ (W ○ W)` for all `j < k` (and `y_k = y_0` when `x_k = x_0`). -/
private lemma perturb_chain_injective {X : Type*} [UniformSpace X] [T2Space X] [PerfectSpace X]
    (f : X ≃ₜ X) {W : Set (X × X)} (hW : W ∈ 𝓤 X) (hWs : SetRel.IsSymm W) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ → X) (hchain : IsUniformChain f W k x) :
    ∃ y : ℕ → X,
      (∀ j ≤ k, (x j, y j) ∈ W) ∧
      (∀ j < k, (f (y j), y (j + 1)) ∈ W ○ (W ○ W)) ∧
      Injective (fun j : Fin k ↦ y j.1) ∧
      Injective (fun j : Fin k ↦ y (j.1 + 1)) ∧
      (x k = x 0 → y k = y 0) := by
  classical
  have hN_mem : ∀ j : ℕ, {z : X | (x j, z) ∈ W ∧ (f (x j), f z) ∈ W} ∈ 𝓝 (x j) := by
    intro j
    have h1 : {z : X | (x j, z) ∈ W} ∈ 𝓝 (x j) := by
      rw [nhds_eq_comap_uniformity]; exact preimage_mem_comap hW
    have h2 : {z : X | (f (x j), f z) ∈ W} ∈ 𝓝 (x j) := by
      have hfW : {w : X | (f (x j), w) ∈ W} ∈ 𝓝 (f (x j)) := by
        rw [nhds_eq_comap_uniformity]; exact preimage_mem_comap hW
      exact f.continuous.continuousAt.preimage_mem_nhds hfW
    exact inter_mem h1 h2
  have hex_prefix : ∀ m : ℕ, m ≤ k → ∃ ym : ℕ → X,
      (∀ j < m, ym j ∈ {z : X | (x j, z) ∈ W ∧ (f (x j), f z) ∈ W}) ∧
      (∀ i < m, ∀ j < m, ym i = ym j → i = j) := by
    intro m _
    induction m with
    | zero =>
      exact ⟨x, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨yn, hyn_mem, hyn_inj⟩ := ih (by omega)
      obtain ⟨z_new, hz_mem, hz_notF⟩ :=
        exists_mem_nhds_notMem_finite (x n) (hN_mem n)
          (Finset.finite_toSet ((Finset.range n).image yn))
      let ym : ℕ → X := fun j ↦ if j = n then z_new else yn j
      refine ⟨ym, fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simp only [ym, ite_eq_right hlt.ne]; exact hyn_mem j hlt
        · simp only [ym, ite_eq_left rfl]; exact hz_mem
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_i | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_j | rfl
          · simp only [ym, ite_eq_right hlt_i.ne, ite_eq_right hlt_j.ne] at hij
            exact hyn_inj i hlt_i j hlt_j hij
          · simp only [ym, ite_eq_right hlt_i.ne, ite_eq_left rfl] at hij
            exact absurd (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt_i, hij⟩)) hz_notF
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_j | rfl
          · simp only [ym, ite_eq_left rfl, ite_eq_right hlt_j.ne] at hij
            exact absurd (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt_j, hij.symm⟩)) hz_notF
          · rfl
  obtain ⟨y_pre, hy_pre_mem, hy_pre_inj⟩ := hex_prefix k le_rfl
  by_cases hcycle : x k = x 0
  · let y : ℕ → X := fun j ↦ if j = k then y_pre 0 else y_pre j
    refine ⟨y, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · rcases hj.lt_or_eq with hlt | rfl
      · simp only [y, ite_eq_right hlt.ne]; exact (hy_pre_mem j hlt).1
      · simp only [y, ite_eq_left rfl]; rw [hcycle]; exact (hy_pre_mem 0 (by omega)).1
    · have hyj : y j = y_pre j := ite_eq_right hj.ne
      rw [hyj]
      have h1 : (f (y_pre j), f (x j)) ∈ W := hWs.symm _ _ (hy_pre_mem j hj).2
      have h2 : (f (x j), x (j + 1)) ∈ W := hchain.2 j hj
      have h3 : (x (j + 1), y (j + 1)) ∈ W := by
        by_cases hj1 : j + 1 = k
        · simp only [y, hj1, ite_eq_left rfl]; rw [hcycle]; exact (hy_pre_mem 0 (by omega)).1
        · have hlt1 : j + 1 < k := by omega
          simp only [y, ite_eq_right hj1]; exact (hy_pre_mem (j + 1) hlt1).1
      exact ⟨f (x j), h1, ⟨x (j + 1), h2, h3⟩⟩
    · simp only [y, ite_eq_right i.2.ne, ite_eq_right j.2.ne] at hij
      exact Fin.ext (hy_pre_inj i.1 i.2 j.1 j.2 hij)
    · by_cases hi1 : i.1 + 1 = k
      · by_cases hj1 : j.1 + 1 = k
        · exact Fin.ext (by omega)
        · have hlt_j : j.1 + 1 < k := by omega
          simp only [y, hi1, ite_eq_left rfl, ite_eq_right hj1] at hij
          have h0_eq := hy_pre_inj 0 (by omega) (j.1 + 1) hlt_j hij
          omega
      · have hlt_i : i.1 + 1 < k := by omega
        by_cases hj1 : j.1 + 1 = k
        · simp only [y, ite_eq_right hi1, hj1, ite_eq_left rfl] at hij
          have h0_eq := hy_pre_inj (i.1 + 1) hlt_i 0 (by omega) hij
          omega
        · have hlt_j : j.1 + 1 < k := by omega
          simp only [y, ite_eq_right hi1, ite_eq_right hj1] at hij
          have heq := hy_pre_inj (i.1 + 1) hlt_i (j.1 + 1) hlt_j hij
          exact Fin.ext (by omega)
    · simp [y]
  · obtain ⟨z_k, hzk_mem, hzk_notF⟩ :=
      exists_mem_nhds_notMem_finite (x k) (hN_mem k)
        (Finset.finite_toSet ((Finset.range k).image y_pre))
    let y : ℕ → X := fun j ↦ if j = k then z_k else y_pre j
    refine ⟨y, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
      fun h ↦ absurd h hcycle⟩
    · rcases hj.lt_or_eq with hlt | rfl
      · simp only [y, ite_eq_right hlt.ne]; exact (hy_pre_mem j hlt).1
      · simp only [y, ite_eq_left rfl]; exact hzk_mem.1
    · have hyj : y j = y_pre j := ite_eq_right hj.ne
      rw [hyj]
      have h1 : (f (y_pre j), f (x j)) ∈ W := hWs.symm _ _ (hy_pre_mem j hj).2
      have h2 : (f (x j), x (j + 1)) ∈ W := hchain.2 j hj
      have h3 : (x (j + 1), y (j + 1)) ∈ W := by
        by_cases hj1 : j + 1 = k
        · simp only [y, hj1, ite_eq_left rfl]; exact hzk_mem.1
        · have hlt1 : j + 1 < k := by omega
          simp only [y, ite_eq_right hj1]; exact (hy_pre_mem (j + 1) hlt1).1
      exact ⟨f (x j), h1, ⟨x (j + 1), h2, h3⟩⟩
    · simp only [y, ite_eq_right i.2.ne, ite_eq_right j.2.ne] at hij
      exact Fin.ext (hy_pre_inj i.1 i.2 j.1 j.2 hij)
    · by_cases hi1 : i.1 + 1 = k
      · by_cases hj1 : j.1 + 1 = k
        · exact Fin.ext (by omega)
        · have hlt_j : j.1 + 1 < k := by omega
          simp only [y, hi1, ite_eq_left rfl, ite_eq_right hj1] at hij
          exact absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨j.1 + 1, Finset.mem_range.mpr hlt_j, hij.symm⟩)) hzk_notF
      · have hlt_i : i.1 + 1 < k := by omega
        by_cases hj1 : j.1 + 1 = k
        · simp only [y, ite_eq_right hi1, hj1, ite_eq_left rfl] at hij
          exact absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨i.1 + 1, Finset.mem_range.mpr hlt_i, hij⟩)) hzk_notF
        · have hlt_j : j.1 + 1 < k := by omega
          simp only [y, ite_eq_right hi1, ite_eq_right hj1] at hij
          have heq := hy_pre_inj (i.1 + 1) hlt_i (j.1 + 1) hlt_j hij
          exact Fin.ext (by omega)

/-- **Shadowing for topologically stable homeomorphisms under property (P)**: on any perfect
Hausdorff uniform space `X` satisfying property (P), every topologically stable homeomorphism
`f : X ≃ₜ X` has both the finite shadowing property and the strict periodic shadowing property. -/
theorem IsTopologicallyStableUniform.shadowing_of_hasPropertyP {X : Type*} [UniformSpace X]
    [T2Space X] [PerfectSpace X] {f : X ≃ₜ X} (hf_stab : IsTopologicallyStableUniform f)
    (hP : HasPropertyP X) :
    HasFiniteShadowingUniform f ∧ HasStrictPeriodicShadowingUniform f := by
  have hcore : ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ (k : ℕ) (x : ℕ → X),
      IsUniformChain f U k x → ∃ a : X, (x k = x 0 → f^[k] a = a) ∧
        ∀ j ≤ k, (x j, f^[j] a) ∈ V := by
    intro V hV
    obtain ⟨V₁, hV₁, hV₁s, hV₁V⟩ := comp_symm_of_uniformity hV
    obtain ⟨U₁, hU₁, hstab⟩ := hf_stab V₁ hV₁
    obtain ⟨U₂, hU₂, hpropP⟩ := hP U₁ hU₁
    obtain ⟨W₁, hW₁, _, hW₁_U₂⟩ := comp_symm_of_uniformity hU₂
    obtain ⟨W₂, hW₂, hW₂s, hW₂_W₁⟩ := comp_symm_of_uniformity hW₁
    let U : Set (X × X) := W₂ ∩ V₁
    have hU_mem : U ∈ 𝓤 X := inter_mem hW₂ hV₁
    have hUs : SetRel.IsSymm U := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨hW₂s h1, hV₁s h2⟩⟩
    refine ⟨U, hU_mem, fun k x hchain ↦ ?_⟩
    obtain ⟨y, hxy_U, hfy_U3, hy_inj0, hy_inj1, hy_cyc⟩ :=
      perturb_chain_injective f hU_mem hUs hchain.1 x hchain
    let a_P : Fin k → X := fun j ↦ f (y j.1)
    let b_P : Fin k → X := fun j ↦ y (j.1 + 1)
    have ha_P_inj : Injective a_P := f.injective.comp hy_inj0
    have hab_P_U₂ : ∀ j : Fin k, (a_P j, b_P j) ∈ U₂ := by
      intro j
      rcases hfy_U3 j.1 j.2 with ⟨z₁, hz₁, z₂, hz₂, hz₃⟩
      exact hW₁_U₂ ⟨z₁, hW₂_W₁ ⟨z₁, hz₁.1, refl_mem_uniformity hW₂⟩,
        hW₂_W₁ ⟨z₂, hz₂.1, hz₃.1⟩⟩
    obtain ⟨φ, hφ_map, hφ_U₁⟩ := hpropP k hchain.1 a_P b_P ha_P_inj hy_inj1 hab_P_U₂
    let g : X ≃ₜ X := f.trans φ
    have hfg_U₁ : ∀ z : X, (f z, g z) ∈ U₁ := fun z ↦ hφ_U₁ (f z)
    obtain ⟨h_semi, hh_comm, hh_V₁⟩ := hstab g hfg_U₁
    have hg_iter : ∀ j ≤ k, (g : X → X)^[j] (y 0) = y j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        exact hφ_map ⟨m, by omega⟩
    let a : X := h_semi (y 0)
    refine ⟨a, fun hxk0 ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp [a]
      rw [← semiconj_iterate hh_comm k (y 0), hg_iter k le_rfl, hy_cyc hxk0]
    · dsimp [a]
      rw [← semiconj_iterate hh_comm j (y 0), hg_iter j hj]
      exact hV₁V ⟨y j, (hxy_U j hj).2, hh_V₁ (y j)⟩
  refine ⟨fun V hV ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨U, hU, h⟩ := hcore V hV
    exact ⟨U, hU, fun k x hc ↦ let ⟨a, _, ha⟩ := h k x hc; ⟨a, ha⟩⟩
  · obtain ⟨U, hU, h⟩ := hcore V hV
    exact ⟨U, hU, fun k x ⟨hc, hcyc⟩ ↦ let ⟨a, hper, ha⟩ := h k x hc; ⟨a, hper hcyc, ha⟩⟩

/-- **Shadowing for topologically stable homeomorphisms on open convex sets**: for any open convex
subset `C` of a Hausdorff locally convex space `X` over `𝕜` (`ℝ` or `ℂ`) of real dimension at
least `2`, every topologically stable homeomorphism `f : C ≃ₜ C` has both the finite shadowing
property and the strict periodic shadowing property. -/
theorem IsTopologicallyStableUniform.shadowing_open_convex {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [UniformSpace X]
    [IsUniformAddGroup X] [PolynormableSpace 𝕜 X] [T2Space X]
    (hrank : 2 ≤ Module.rank ℝ X) {C : Set X} (hCo : IsOpen C) (hCc : Convex ℝ C)
    {f : C ≃ₜ C} (hf_stab : IsTopologicallyStableUniform f) :
    HasFiniteShadowingUniform f ∧ HasStrictPeriodicShadowingUniform f := by
  have : PolynormableSpace ℝ X := polynormableSpace_real_of_rcLike 𝕜 X
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · refine ⟨fun _ _ ↦ ⟨univ, Filter.univ_mem, fun _ x _ ↦ (x 0).2.elim⟩,
      fun _ _ ↦ ⟨univ, Filter.univ_mem, fun _ x _ ↦ (x 0).2.elim⟩⟩
  · have : Nonempty C := hCne.to_subtype
    have : ConnectedSpace C := Subtype.connectedSpace ⟨hCne, hCc.isPreconnected⟩
    have : Nontrivial C := by
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (n := 2) (by exact_mod_cast hrank)
      obtain ⟨x₀, hx₀⟩ := hCne
      have hnhds : (fun t : ℝ ↦ x₀ + t • e 0) ⁻¹' C ∈ 𝓝 (0 : ℝ) := by
        have hmem : C ∈ 𝓝 (x₀ + (0 : ℝ) • e 0) := by
          rw [zero_smul, add_zero]; exact hCo.mem_nhds hx₀
        have hcont : Continuous (fun t : ℝ ↦ x₀ + t • e 0) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hcont.continuousAt.preimage_mem_nhds hmem
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hx₁ : x₀ + (δ / 2) • e 0 ∈ C := hball (by
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      refine ⟨⟨x₀, hx₀⟩, ⟨x₀ + (δ / 2) • e 0, hx₁⟩, fun heq ↦ ?_⟩
      have hsmul : (δ / 2) • e 0 = 0 := by
        have hval := congrArg Subtype.val heq.symm
        simpa using congrArg (fun z : X ↦ z - x₀) hval
      exact (smul_eq_zero.mp hsmul).elim (ne_of_gt (half_pos hδ)) (he.ne_zero 0)
    exact hf_stab.shadowing_of_hasPropertyP (hasPropertyP_open_convex hrank hCo hCc)

/-- **Shadowing for topologically stable homeomorphisms on open convex sets (rank-implication
form)**: for any open convex subset `C` of a Hausdorff locally convex space `X` over `𝕜` (`ℝ` or
`ℂ`) satisfying `1 ≤ Module.rank 𝕜 X → 2 ≤ Module.rank ℝ X`, every topologically stable
homeomorphism `f : C ≃ₜ C` has both the finite shadowing property and the strict periodic shadowing
property. -/
theorem IsTopologicallyStableUniform.shadowing_open_convex_of_rank_imp {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [UniformSpace X]
    [IsUniformAddGroup X] [PolynormableSpace 𝕜 X] [T2Space X]
    (hrank : 1 ≤ Module.rank 𝕜 X → 2 ≤ Module.rank ℝ X) {C : Set X} (hCo : IsOpen C)
    (hCc : Convex ℝ C) {f : C ≃ₜ C} (hf_stab : IsTopologicallyStableUniform f) :
    HasFiniteShadowingUniform f ∧ HasStrictPeriodicShadowingUniform f := by
  by_cases h1 : 1 ≤ Module.rank 𝕜 X
  · exact hf_stab.shadowing_open_convex (𝕜 := 𝕜) (hrank h1) hCo hCc
  · have h0 : Module.rank 𝕜 X = 0 := Cardinal.lt_one_iff.mp (not_le.mp h1)
    have hsub : Subsingleton X := Module.subsingleton_of_rank_zero h0
    have : Subsingleton C := ⟨fun _ _ ↦ Subtype.ext (hsub.elim _ _)⟩
    exact ⟨fun V hV ↦ ⟨univ, Filter.univ_mem, fun _ x _ ↦
        ⟨x 0, fun j _ ↦ Subsingleton.elim (x j) (f^[j] (x 0)) ▸ refl_mem_uniformity hV⟩⟩,
      fun V hV ↦ ⟨univ, Filter.univ_mem, fun _ x _ ↦
        ⟨x 0, Subsingleton.elim _ _, fun j _ ↦
          Subsingleton.elim (x j) (f^[j] (x 0)) ▸ refl_mem_uniformity hV⟩⟩⟩

/-- **Unconditional complex-scalar shadowing on open convex sets**: in any Hausdorff complex locally
convex space `X`, for every open convex subset `C` of `X`, every topologically stable homeomorphism
`f : C ≃ₜ C` has both the finite shadowing property and the strict periodic shadowing property
without any restriction on the dimension of `X`. -/
theorem IsTopologicallyStableUniform.shadowing_open_convex_complex {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace ℂ X] [T2Space X] {C : Set X} (hCo : IsOpen C) (hCc : Convex ℝ C)
    {f : C ≃ₜ C} (hf_stab : IsTopologicallyStableUniform f) :
    HasFiniteShadowingUniform f ∧ HasStrictPeriodicShadowingUniform f :=
  hf_stab.shadowing_open_convex_of_rank_imp (𝕜 := ℂ)
    (fun h1 ↦ by
      have : Nontrivial X := rank_pos_iff_nontrivial.mp (zero_lt_one.trans_le h1)
      exact two_le_rank_real_of_nontrivial_complex)
    hCo hCc

end UniformTopologicalStability

end Papers.arxiv_2403_02843
