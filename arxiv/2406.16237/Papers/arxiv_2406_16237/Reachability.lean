module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16237.DiscreteControl
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.Basic

/-!
# Reachability, Controllability, and Baire Category Accessibility Criteria

Formalization of the opening of Section 3 (`\label{access}`, lines 262–306) of Cavalheiro,
Santana, and Viscovini, *An accessibility condition for discrete-time linear systems on Lie groups*
(`arXiv:2406.16237v1`): basic properties of reachable sets for discrete-time linear systems
(`Proposition \ref{reachablesetprop}` items 1–6), duality between nonempty interiors of time-`k`
reachable and controllable sets (`Proposition \ref{openess}`), Baire-category stabilization of
nonempty interiors on compact control ranges (`Remark \ref{openess1}`), and equivalence of
accessibility with nonempty interior of the reachable set from the identity
(`Lemma \ref{lemmaaccessibility}`).

## Main declarations

* `Papers.arxiv_2406_16237.one_mem_reachableSetAt_linearStep`,
  `Papers.arxiv_2406_16237.reachableSetAt_linearStep_eq_reachableSetLe`,
  `Papers.arxiv_2406_16237.reachableSetAt_linearStep_mono`,
  `Papers.arxiv_2406_16237.reachableSetAt_linearStep_eq_image`,
  `Papers.arxiv_2406_16237.reachableSetAt_linearStep_add`,
  `Papers.arxiv_2406_16237.image_forwardTrajectory_linearStep_subset_reachableSet`,
  `Papers.arxiv_2406_16237.one_mem_interior_reachableSet_iff_isOpen`:
  items (1)–(6) of `Proposition \ref{reachablesetprop}`.
* `Papers.arxiv_2406_16237.controllableSetAt_linearStep_one_eq_preimage`,
  `Papers.arxiv_2406_16237.nonempty_interior_reachableSetAt_iff_controllableSetAt`,
  `Papers.arxiv_2406_16237.one_mem_interior_reachableSetAt_iff_controllableSetAt`:
  `Proposition \ref{openess}` and its identity-interior specialization.
* `Papers.arxiv_2406_16237.nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet`,
  `Papers.arxiv_2406_16237.nonempty_interior_reachableSet_iff_controllableSet`,
  `Papers.arxiv_2406_16237.one_mem_interior_controllableSet_of_mem_interior_reachableSetAt`,
  `Papers.arxiv_2406_16237.one_mem_interior_controllableSet_of_inter_nonempty`:
  Baire-category stabilization and `Remark \ref{openess1}` criteria.
* `Papers.arxiv_2406_16237.isAccessible_linearStep_iff_nonempty_interior_reachableSet`,
  `Papers.arxiv_2406_16237.isAccessible_linearStep_lieGroup_iff`:
  `Lemma \ref{lemmaaccessibility}` for Baire topological groups and finite-dimensional Lie groups.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3, `e ∈ R_k(e)` (line 262): `one_mem_reachableSetAt_linearStep`.
* Section 3, `\label{reachablesetprop}` (1)–(6) (lines 264–274):
  `reachableSetAt_linearStep_eq_reachableSetLe`, `reachableSetAt_linearStep_mono`,
  `reachableSetAt_linearStep_eq_image`, `reachableSetAt_linearStep_add`,
  `reachableSetAt_linearStep_add_comm`,
  `image_forwardTrajectory_linearStep_subset_reachableSet`,
  `one_mem_interior_reachableSet_iff_isOpen`.
* Section 3, `\label{openess}` (lines 278–292):
  `nonempty_interior_reachableSetAt_iff_controllableSetAt`.
* Section 3, `\label{openess1}` (lines 294–295):
  `nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet`,
  `nonempty_interior_reachableSet_iff_controllableSet`,
  `one_mem_interior_controllableSet_of_mem_interior_reachableSetAt`,
  `isOpen_controllableSet_iff_one_mem_interior`.
* Section 3, `\label{lemmaaccessibility}` (lines 297–306):
  `isAccessible_linearStep_iff_nonempty_interior_reachableSet`,
  `isAccessible_linearStep_lieGroup_iff`.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2406_16237

section ReachableProperties

variable {V : Type*} {G : Type*} [Group G]

/-- Under `F 0 = 1` and `0 ∈ U`, the constant-zero control keeps the linear system at `1`, so
`1 ∈ R_k(1)` for every `k : ℕ`. -/
theorem one_mem_reachableSetAt_linearStep [Zero V] (F : V → G) (ψ : G ≃* G) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (k : ℕ) :
    (1 : G) ∈ reachableSetAt (linearStep F ψ) U k 1 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ h0, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => simp [forwardTrajectory_succ, linearStep_apply, ih, hF0]

/-- Hence `1 ∈ R(1)` whenever `F 0 = 1` and `0 ∈ U`. -/
theorem one_mem_reachableSet_linearStep [Zero V] (F : V → G) (ψ : G ≃* G) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) :
    (1 : G) ∈ reachableSet (linearStep F ψ) U 1 :=
  (mem_reachableSet_iff _ _ _ _).mpr
    ⟨1, le_rfl, one_mem_reachableSetAt_linearStep F ψ h0 hF0 1⟩

/-- Padding any `t`-step control sequence on the left with `d` zeros leaves `1` fixed for `d`
steps and then executes the `t`-step trajectory. -/
private theorem mem_reachableSetAt_add_left_zero [Zero V] (F : V → G) (ψ : G ≃* G) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (d t : ℕ) {y : G}
    (hy : y ∈ reachableSetAt (linearStep F ψ) U t 1) :
    y ∈ reachableSetAt (linearStep F ψ) U (t + d) 1 := by
  rcases hy with ⟨u, huU, huy⟩
  let w : ℤ → V := fun i ↦ if i < d then 0 else u (i - d)
  refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [h0, huU _], ?_⟩
  rw [forwardTrajectory_add]
  have hd : forwardTrajectory (linearStep F ψ) d 1 w = 1 := by
    have hcon : forwardTrajectory (linearStep F ψ) d 1 w =
        forwardTrajectory (linearStep F ψ) d 1 (fun _ ↦ 0) :=
      forwardTrajectory_congr _ 1 fun j hj ↦ by simp [w, Int.ofNat_lt.mpr hj]
    rw [hcon]
    clear hcon w
    induction d with
    | zero => rfl
    | succ d ih => simp [forwardTrajectory_succ, linearStep_apply, ih, hF0]
  have hrest : forwardTrajectory (linearStep F ψ) t (forwardTrajectory (linearStep F ψ) d 1 w)
      (shiftControl d w) = forwardTrajectory (linearStep F ψ) t 1 u := by
    rw [hd]
    refine forwardTrajectory_congr _ 1 fun j _ ↦ ?_
    simp [w]
  exact hrest.trans huy

/-- **Proposition (`\ref{reachablesetprop}`, item 1)**: for every `τ : ℕ` (and in particular
`τ ≥ 1`), `R_τ(1) = R_{≤ τ}(1)`. -/
theorem reachableSetAt_linearStep_eq_reachableSetLe [Zero V] (F : V → G) (ψ : G ≃* G) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (τ : ℕ) :
    reachableSetAt (linearStep F ψ) U τ 1 = reachableSetLe (linearStep F ψ) U τ 1 := by
  ext y
  rw [mem_reachableSetLe_iff]
  constructor
  · intro hy
    exact ⟨τ, le_rfl, hy⟩
  · rintro ⟨t, ht, hy⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact mem_reachableSetAt_add_left_zero F ψ h0 hF0 d t hy

/-- **Proposition (`\ref{reachablesetprop}`, item 2)**: `R_{τ₁}(1) ⊆ R_{τ₂}(1)` for `τ₁ ≤ τ₂`. -/
theorem reachableSetAt_linearStep_mono [Zero V] (F : V → G) (ψ : G ≃* G) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    reachableSetAt (linearStep F ψ) U τ₁ 1 ⊆ reachableSetAt (linearStep F ψ) U τ₂ 1 := by
  intro y hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hτ
  exact mem_reachableSetAt_add_left_zero F ψ h0 hF0 d τ₁ hy

/-- **Proposition (`\ref{reachablesetprop}`, item 3)**: `R_τ(g) = R_τ(1) * ψ^[τ](g)`. -/
theorem reachableSetAt_linearStep_eq_image (F : V → G) (ψ : G ≃* G) (U : Set V) (τ : ℕ) (g : G) :
    reachableSetAt (linearStep F ψ) U τ g =
      (· * ψ^[τ] g) '' reachableSetAt (linearStep F ψ) U τ 1 := by
  ext y
  constructor
  · rintro ⟨u, huU, rfl⟩
    refine ⟨forwardTrajectory (linearStep F ψ) τ 1 u, ⟨u, huU, rfl⟩, ?_⟩
    exact (forwardTrajectory_linearStep F ψ τ g u).symm
  · rintro ⟨z, ⟨u, huU, rfl⟩, rfl⟩
    exact ⟨u, huU, forwardTrajectory_linearStep F ψ τ g u⟩

/-- Product decomposition of `R_{τ₁ + τ₂}(1)` as `R_{τ₁}(1) * ψ^[τ₁](R_{τ₂}(1))`. -/
theorem reachableSetAt_linearStep_add_right (F : V → G) (ψ : G ≃* G) (U : Set V)
    (τ₁ τ₂ : ℕ) :
    reachableSetAt (linearStep F ψ) U (τ₁ + τ₂) 1 =
      Set.image2 (· * ·) (reachableSetAt (linearStep F ψ) U τ₁ 1)
        ((ψ^[τ₁]) '' reachableSetAt (linearStep F ψ) U τ₂ 1) := by
  ext y
  constructor
  · rintro ⟨u, huU, rfl⟩
    have hsplit : forwardTrajectory (linearStep F ψ) (τ₁ + τ₂) 1 u =
        forwardTrajectory (linearStep F ψ) τ₁ 1 (shiftControl τ₂ u) *
          ψ^[τ₁] (forwardTrajectory (linearStep F ψ) τ₂ 1 u) := by
      rw [forwardTrajectory_add, forwardTrajectory_linearStep]
    rw [hsplit]
    exact ⟨_, ⟨shiftControl τ₂ u, fun i ↦ huU _, rfl⟩, _, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨u₁, hu₁, rfl⟩, z, ⟨w, ⟨u₂, hu₂, rfl⟩, rfl⟩, rfl⟩
    let u : ℤ → V := fun i ↦ if i < τ₂ then u₂ i else u₁ (i - τ₂)
    refine ⟨u, fun i ↦ by dsimp [u]; split_ifs; exacts [hu₂ _, hu₁ _], ?_⟩
    rw [forwardTrajectory_add]
    have hfirst : forwardTrajectory (linearStep F ψ) τ₂ 1 u =
        forwardTrajectory (linearStep F ψ) τ₂ 1 u₂ :=
      forwardTrajectory_congr _ 1 fun j hj ↦ by simp [u, Int.ofNat_lt.mpr hj]
    have hsecond : ∀ g₀ : G,
        forwardTrajectory (linearStep F ψ) τ₁ g₀ (shiftControl τ₂ u) =
          forwardTrajectory (linearStep F ψ) τ₁ g₀ u₁ := fun g₀ ↦
      forwardTrajectory_congr _ g₀ fun j _ ↦ by simp [u]
    rw [hfirst, hsecond, forwardTrajectory_linearStep]

/-- **Proposition (`\ref{reachablesetprop}`, item 4)**:
`R_{τ₁ + τ₂}(1) = R_{τ₁}(1) * ψ^[τ₁](R_{τ₂}(1)) = R_{τ₂}(1) * ψ^[τ₂](R_{τ₁}(1))`. -/
theorem reachableSetAt_linearStep_add (F : V → G) (ψ : G ≃* G) (U : Set V) (τ₁ τ₂ : ℕ) :
    reachableSetAt (linearStep F ψ) U (τ₁ + τ₂) 1 =
        Set.image2 (· * ·) (reachableSetAt (linearStep F ψ) U τ₁ 1)
          ((ψ^[τ₁]) '' reachableSetAt (linearStep F ψ) U τ₂ 1) ∧
      reachableSetAt (linearStep F ψ) U (τ₁ + τ₂) 1 =
        Set.image2 (· * ·) (reachableSetAt (linearStep F ψ) U τ₂ 1)
          ((ψ^[τ₂]) '' reachableSetAt (linearStep F ψ) U τ₁ 1) := by
  refine ⟨reachableSetAt_linearStep_add_right F ψ U τ₁ τ₂, ?_⟩
  rw [Nat.add_comm]
  exact reachableSetAt_linearStep_add_right F ψ U τ₂ τ₁

/-- **Proposition (`\ref{reachablesetprop}`, item 5)**: for every `u : ℤ → V` in `U`, `g : G`,
and `k : ℕ`, `φ(k, R(g), u) ⊆ R(g)`. -/
theorem image_forwardTrajectory_linearStep_subset_reachableSet (F : V → G) (ψ : G ≃* G)
    {U : Set V} {u : ℤ → V} (hu : ∀ i, u i ∈ U) (g : G) (k : ℕ) :
    (fun x ↦ forwardTrajectory (linearStep F ψ) k x u) '' reachableSet (linearStep F ψ) U g ⊆
      reachableSet (linearStep F ψ) U g := by
  rintro y ⟨x, hx, rfl⟩
  rw [mem_reachableSet_iff] at hx ⊢
  rcases hx with ⟨m, hm, v, hv, rfl⟩
  let w : ℤ → V := fun i ↦ if i < m then v i else u (i - m)
  refine ⟨k + m, by omega, w, fun i ↦ by dsimp [w]; split_ifs; exacts [hv _, hu _], ?_⟩
  rw [forwardTrajectory_add]
  have hfirst : forwardTrajectory (linearStep F ψ) m g w =
      forwardTrajectory (linearStep F ψ) m g v :=
    forwardTrajectory_congr _ g fun j hj ↦ by simp [w, Int.ofNat_lt.mpr hj]
  have hsecond : ∀ g₀ : G,
      forwardTrajectory (linearStep F ψ) k g₀ (shiftControl m w) =
        forwardTrajectory (linearStep F ψ) k g₀ u := fun g₀ ↦
    forwardTrajectory_congr _ g₀ fun j _ ↦ by simp [w]
  rw [hfirst, hsecond]

/-- Left multiplication by `y` composed with `ψ^[k]` is a homeomorphism on a topological group. -/
private def mulLeftIterateHomeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (y : G) (k : ℕ) : G ≃ₜ G where
  toFun z := y * ψ^[k] z
  invFun z := ψ.symm^[k] (y⁻¹ * z)
  left_inv z := by
    dsimp only
    rw [inv_mul_cancel_left]
    exact Function.LeftInverse.iterate (fun x ↦ ψ.symm_apply_apply x) k z
  right_inv z := by
    dsimp only
    rw [Function.RightInverse.iterate (fun x ↦ ψ.apply_symm_apply x) k (y⁻¹ * z),
      mul_inv_cancel_left]
  continuous_toFun := continuous_const.mul (hψ.iterate k)
  continuous_invFun := (hψ_inv.iterate k).comp (continuous_const.mul continuous_id)

/-- **Proposition (`\ref{reachablesetprop}`, item 6)**: `1 ∈ int R(1)` if and only if `R(1)` is
open in `G`. -/
theorem one_mem_interior_reachableSet_iff_isOpen [Zero V] [TopologicalSpace G]
    [IsTopologicalGroup G] (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ)
    (hψ_inv : Continuous ψ.symm) {U : Set V} (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) :
    (1 : G) ∈ interior (reachableSet (linearStep F ψ) U 1) ↔
      IsOpen (reachableSet (linearStep F ψ) U 1) := by
  constructor
  · intro h1
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rw [mem_reachableSet_iff] at hy
    rcases hy with ⟨k, hk, hyk⟩
    let e := mulLeftIterateHomeomorph ψ hψ hψ_inv y k
    have he_open : IsOpen (e '' interior (reachableSet (linearStep F ψ) U 1)) :=
      e.isOpenMap _ isOpen_interior
    have hy_in : y ∈ e '' interior (reachableSet (linearStep F ψ) U 1) := by
      refine ⟨1, h1, ?_⟩
      simp [e, mulLeftIterateHomeomorph]
    refine Filter.mem_of_superset (he_open.mem_nhds hy_in) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzR : z ∈ reachableSet (linearStep F ψ) U 1 := interior_subset hz
    rw [mem_reachableSet_iff] at hzR ⊢
    rcases hzR with ⟨m, hm, hzm⟩
    refine ⟨k + m, by omega, ?_⟩
    rw [reachableSetAt_linearStep_add_right]
    exact ⟨y, hyk, ψ^[k] z, ⟨z, hzm, rfl⟩, rfl⟩
  · intro hopen
    rw [hopen.interior_eq]
    exact one_mem_reachableSet_linearStep F ψ h0 hF0

end ReachableProperties

section OpenessAndBaire

variable {V : Type*} {G : Type*} [Group G]

/-- Homeomorphism `y ↦ (ψ^[k] y)⁻¹` identifying `C_k(1)` as the preimage of `R_k(1)`. -/
private def invIterateHomeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (k : ℕ) : G ≃ₜ G where
  toFun y := (ψ^[k] y)⁻¹
  invFun z := ψ.symm^[k] z⁻¹
  left_inv y := by
    dsimp only
    rw [inv_inv]
    exact Function.LeftInverse.iterate (fun x ↦ ψ.symm_apply_apply x) k y
  right_inv z := by
    dsimp only
    rw [Function.RightInverse.iterate (fun x ↦ ψ.apply_symm_apply x) k z⁻¹, inv_inv]
  continuous_toFun := (hψ.iterate k).inv
  continuous_invFun := (hψ_inv.iterate k).comp continuous_inv

/-- Exact preimage identity `C_k(1) = {y | (ψ^[k] y)⁻¹ ∈ R_k(1)}`. -/
theorem controllableSetAt_linearStep_one_eq_preimage (F : V → G) (ψ : G ≃* G)
    (U : Set V) (k : ℕ) :
    controllableSetAt (linearStep F ψ) U k 1 =
      (fun y : G ↦ (ψ^[k] y)⁻¹) ⁻¹' reachableSetAt (linearStep F ψ) U k 1 := by
  ext y
  rw [mem_preimage, mem_controllableSetAt_iff, mem_reachableSetAt_iff]
  constructor <;> rintro ⟨u, huU, hu⟩ <;> refine ⟨u, huU, ?_⟩
  · rw [forwardTrajectory_linearStep] at hu
    exact eq_inv_of_mul_eq_one_left hu
  · rw [forwardTrajectory_linearStep, hu, inv_mul_cancel]

/-- Exact right-coset identity `C_k(g) = (· * ψ⁻¹^[k] g⁻¹)⁻¹' C_k(1)` (equivalently
`C_k(g) = C_k(1) * ψ⁻¹^[k] g`). -/
theorem controllableSetAt_linearStep_eq_preimage (F : V → G) (ψ : G ≃* G) (U : Set V) (k : ℕ)
    (g : G) :
    controllableSetAt (linearStep F ψ) U k g =
      (fun y ↦ y * ψ.symm^[k] g⁻¹) ⁻¹' controllableSetAt (linearStep F ψ) U k 1 := by
  ext y
  rw [mem_preimage, mem_controllableSetAt_iff, mem_controllableSetAt_iff]
  have hiter_mul : ∀ a b : G, ψ^[k] (a * b) = ψ^[k] a * ψ^[k] b := by
    intro a b
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih, map_mul]
  have hcancel : ψ^[k] (ψ.symm^[k] g⁻¹) = g⁻¹ :=
    Function.RightInverse.iterate (fun x ↦ ψ.apply_symm_apply x) k g⁻¹
  constructor <;> rintro ⟨u, huU, hu⟩ <;> refine ⟨u, huU, ?_⟩
  · rw [forwardTrajectory_linearStep] at hu ⊢
    rw [hiter_mul, hcancel, ← mul_assoc, hu, mul_inv_cancel]
  · rw [forwardTrajectory_linearStep] at hu ⊢
    rw [hiter_mul, hcancel, ← mul_assoc] at hu
    exact eq_of_mul_inv_eq_one hu

section CompactAndBaire

variable [TopologicalSpace G]

/-- Continuity of finite-horizon linear trajectories on `U^k`. -/
private theorem continuousOn_trajFin_linearStep [ContinuousMul G] [TopologicalSpace V] (F : V → G)
    (ψ : G ≃* G) (hψ : Continuous ψ) {U : Set V} (hF : ContinuousOn F U) (k : ℕ) :
    ContinuousOn (trajFin (linearStep F ψ) k 1) (Set.pi Set.univ fun _ : Fin k ↦ U) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    intro u hu
    have hF_at : ContinuousWithinAt (fun w : Fin (k + 1) → V ↦ F (w (Fin.last k)))
        (Set.pi Set.univ fun _ ↦ U) u :=
      (hF _ (hu (Fin.last k) (Set.mem_univ _))).comp
        (f := fun w : Fin (k + 1) → V ↦ w (Fin.last k))
        (continuous_apply (Fin.last k)).continuousWithinAt
        fun w hw ↦ hw (Fin.last k) (Set.mem_univ _)
    have hcast_cont : ContinuousOn (fun w : Fin (k + 1) → V ↦ fun i : Fin k ↦ w i.castSucc)
        (Set.pi Set.univ fun _ ↦ U) :=
      (continuous_pi fun i ↦ continuous_apply i.castSucc).continuousOn
    have hmaps : Set.MapsTo (fun w : Fin (k + 1) → V ↦ fun i : Fin k ↦ w i.castSucc)
        (Set.pi Set.univ fun _ ↦ U) (Set.pi Set.univ fun _ ↦ U) :=
      fun w hw i _ ↦ hw i.castSucc (Set.mem_univ _)
    have htail := (ih.comp hcast_cont hmaps) u hu
    exact hF_at.mul (hψ.continuousAt.comp_continuousWithinAt htail)

/-- When `U` is compact and nonempty and `F` is continuous on `U`, every finite-horizon reachable
set `R_k(1)` is compact in `G`. -/
theorem isCompact_reachableSetAt_linearStep [ContinuousMul G] [TopologicalSpace V] (F : V → G)
    (ψ : G ≃* G) (hψ : Continuous ψ) {U : Set V} (hU : IsCompact U) (hUne : U.Nonempty)
    (hF : ContinuousOn F U) (k : ℕ) :
    IsCompact (reachableSetAt (linearStep F ψ) U k 1) := by
  have heq : reachableSetAt (linearStep F ψ) U k 1 =
      trajFin (linearStep F ψ) k 1 '' (Set.pi Set.univ fun _ : Fin k ↦ U) := by
    ext y
    obtain ⟨u₀, hu₀⟩ := hUne
    constructor
    · rintro ⟨u, huU, rfl⟩
      refine ⟨fun i : Fin k ↦ u i, fun i _ ↦ huU i, ?_⟩
      exact trajFin_eq_forwardTrajectory _ 1 _ u fun _ ↦ rfl
    · rintro ⟨u, huU, rfl⟩
      let u' : ℤ → V := fun i ↦ if h : 0 ≤ i ∧ i < k then u ⟨i.toNat, by omega⟩ else u₀
      refine ⟨u', fun i ↦ ?_, ?_⟩
      · dsimp [u']
        split_ifs
        · exact huU _ (Set.mem_univ _)
        · exact hu₀
      · symm
        refine trajFin_eq_forwardTrajectory _ 1 u u' fun i ↦ ?_
        dsimp [u']
        split_ifs with h
        · simp
        · exact absurd ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩ h
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ hU).image_of_continuousOn
    (continuousOn_trajFin_linearStep F ψ hψ hF k)

/-- **Baire-category stabilization (`Remark \ref{openess1}`, part 1)**: on a Baire topological
Hausdorff group with compact `U ∋ 0`, `F 0 = 1`, and continuous `F|_U, ψ`, if `int R(1) ≠ ∅`, then
there exists `k₀ ≥ 1` such that `int R_k(1) ≠ ∅` for all `k ≥ k₀`. -/
theorem nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet
    [TopologicalSpace V] [Zero V] [ContinuousMul G] [T2Space G] [BaireSpace G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (hU : IsCompact U) (hF : ContinuousOn F U)
    (hne : (interior (reachableSet (linearStep F ψ) U 1)).Nonempty) :
    ∃ k₀ ≥ 1, ∀ k ≥ k₀, (interior (reachableSetAt (linearStep F ψ) U k 1)).Nonempty := by
  have hunion : reachableSet (linearStep F ψ) U 1 =
      ⋃ k : ℕ, reachableSetAt (linearStep F ψ) U (k + 1) 1 := by
    ext y
    rw [mem_reachableSet_iff, mem_iUnion]
    constructor
    · rintro ⟨k, hk, hy⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact ⟨m, by simpa [Nat.add_comm] using hy⟩
    · rintro ⟨k, hy⟩
      exact ⟨k + 1, by omega, hy⟩
  have hclosed : ∀ k : ℕ, IsClosed (reachableSetAt (linearStep F ψ) U (k + 1) 1) := fun k ↦
    (isCompact_reachableSetAt_linearStep F ψ hψ hU ⟨0, h0⟩ hF (k + 1)).isClosed
  by_contra hnone
  push Not at hnone
  have hnowhere : ∀ k : ℕ, IsNowhereDense (reachableSetAt (linearStep F ψ) U (k + 1) 1) := by
    intro k
    rw [(hclosed k).isNowhereDense_iff]
    by_contra hkne
    obtain ⟨m, hm, hm_empty⟩ := hnone (k + 1) (by omega)
    have hsub := reachableSetAt_linearStep_mono F ψ h0 hF0 hm
    have hm_ne : (interior (reachableSetAt (linearStep F ψ) U m 1)).Nonempty :=
      (Set.nonempty_iff_ne_empty.mpr hkne).mono (interior_mono hsub)
    exact hm_ne.ne_empty hm_empty
  have hempty : interior (reachableSet (linearStep F ψ) U 1) = ∅ := by
    rw [hunion]
    exact interior_iUnion_of_isClosed hclosed hnowhere
  exact hne.ne_empty hempty

end CompactAndBaire

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Proposition (`\ref{openess}`)**: for every `k : ℕ`, `int R_k(1) ≠ ∅ ↔ int C_k(1) ≠ ∅`. -/
theorem nonempty_interior_reachableSetAt_iff_controllableSetAt (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (U : Set V) (k : ℕ) :
    (interior (reachableSetAt (linearStep F ψ) U k 1)).Nonempty ↔
      (interior (controllableSetAt (linearStep F ψ) U k 1)).Nonempty := by
  let e := invIterateHomeomorph ψ hψ hψ_inv k
  have hpre : controllableSetAt (linearStep F ψ) U k 1 =
      e ⁻¹' reachableSetAt (linearStep F ψ) U k 1 :=
    controllableSetAt_linearStep_one_eq_preimage F ψ U k
  rw [hpre, ← e.preimage_interior]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, by simpa using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, hx⟩

/-- Pointwise identity-interior version of `Proposition \ref{openess}`:
`1 ∈ int R_k(1) ↔ 1 ∈ int C_k(1)`. -/
theorem one_mem_interior_reachableSetAt_iff_controllableSetAt (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (U : Set V) (k : ℕ) :
    (1 : G) ∈ interior (reachableSetAt (linearStep F ψ) U k 1) ↔
      (1 : G) ∈ interior (controllableSetAt (linearStep F ψ) U k 1) := by
  let e := invIterateHomeomorph ψ hψ hψ_inv k
  have h1 : e 1 = 1 := by
    simp [e, invIterateHomeomorph]
  have hpre : controllableSetAt (linearStep F ψ) U k 1 =
      e ⁻¹' reachableSetAt (linearStep F ψ) U k 1 :=
    controllableSetAt_linearStep_one_eq_preimage F ψ U k
  rw [hpre, ← e.preimage_interior, mem_preimage, h1]

/-- **`Remark \ref{openess1}`, part 2**: `int R(1) ≠ ∅ ↔ int C(1) ≠ ∅`. -/
theorem nonempty_interior_reachableSet_iff_controllableSet
    [TopologicalSpace V] [Zero V] [T2Space G] [BaireSpace G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (hU : IsCompact U) (hF : ContinuousOn F U) :
    (interior (reachableSet (linearStep F ψ) U 1)).Nonempty ↔
      (interior (controllableSet (linearStep F ψ) U 1)).Nonempty := by
  constructor
  · intro hR
    obtain ⟨k₀, hk₀, hRk₀⟩ :=
      nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet F ψ hψ h0 hF0 hU hF hR
    have hCk₀ := (nonempty_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k₀).mp
      (hRk₀ k₀ le_rfl)
    have hsub : controllableSetAt (linearStep F ψ) U k₀ 1 ⊆ controllableSet (linearStep F ψ) U 1 :=
      fun y hy ↦ (mem_controllableSet_iff _ _ _ _).mpr ⟨k₀, hk₀, hy⟩
    exact hCk₀.mono (interior_mono hsub)
  · intro hC
    have heq_R : controllableSet (linearStep F ψ) U 1 =
        reachableSet (reversedLinearStep F ψ) U 1 := by
      ext y
      simp only [mem_controllableSet_iff, mem_reachableSet_iff,
        reachableSetAt_reversedLinearStep_eq_controllableSetAt F ψ ⟨0, h0⟩]
    rw [heq_R] at hC
    have hF_rev_0 : ψ.symm (F 0)⁻¹ = 1 := by simp [hF0]
    have hF_rev_cont : ContinuousOn (fun u ↦ ψ.symm (F u)⁻¹) U :=
      hψ_inv.continuousOn.comp (continuous_inv.comp_continuousOn hF) fun _ _ ↦ Set.mem_univ _
    obtain ⟨k₀, hk₀, hCk₀⟩ :=
      nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet
        (fun u ↦ ψ.symm (F u)⁻¹) ψ.symm hψ_inv h0 hF_rev_0 hU hF_rev_cont hC
    have hCk₀' := hCk₀ k₀ le_rfl
    change (interior (reachableSetAt (reversedLinearStep F ψ) U k₀ 1)).Nonempty at hCk₀'
    rw [reachableSetAt_reversedLinearStep_eq_controllableSetAt F ψ ⟨0, h0⟩] at hCk₀'
    have hRk₀ := (nonempty_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k₀).mpr
      hCk₀'
    have hsub : reachableSetAt (linearStep F ψ) U k₀ 1 ⊆ reachableSet (linearStep F ψ) U 1 :=
      fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k₀, hk₀, hy⟩
    exact hRk₀.mono (interior_mono hsub)

/-- **`Remark \ref{openess1}`, part 3 (controllability openness criterion)**: `1 ∈ int C(1)`
if and only if `C(1)` is open in `G`. -/
theorem isOpen_controllableSet_iff_one_mem_interior (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V} [Zero V]
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) :
    (1 : G) ∈ interior (controllableSet (linearStep F ψ) U 1) ↔
      IsOpen (controllableSet (linearStep F ψ) U 1) := by
  have heq : controllableSet (linearStep F ψ) U 1 =
      reachableSet (reversedLinearStep F ψ) U 1 := by
    ext y
    simp only [mem_controllableSet_iff, mem_reachableSet_iff,
      reachableSetAt_reversedLinearStep_eq_controllableSetAt F ψ ⟨0, h0⟩]
  rw [heq]
  exact one_mem_interior_reachableSet_iff_isOpen (fun u ↦ ψ.symm (F u)⁻¹) ψ.symm hψ_inv hψ
    h0 (by simp [hF0])

/-- If `R(1)` meets `int C(1)`, then `1 ∈ int C(1)` (and `C(1)` is open). -/
theorem one_mem_interior_controllableSet_of_inter_nonempty (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) {U : Set V}
    (hinter : (reachableSet (linearStep F ψ) U 1 ∩
      interior (controllableSet (linearStep F ψ) U 1)).Nonempty) :
    (1 : G) ∈ interior (controllableSet (linearStep F ψ) U 1) := by
  rcases hinter with ⟨h, hhR, hhC⟩
  rw [mem_reachableSet_iff] at hhR
  rcases hhR with ⟨m, hm, u, huU, rfl⟩
  let Φ : G → G := fun y ↦ forwardTrajectory (linearStep F ψ) m 1 u * ψ^[m] y
  have hΦ_cont : Continuous Φ := continuous_const.mul (hψ.iterate m)
  have hΦ_one : Φ 1 = forwardTrajectory (linearStep F ψ) m 1 u := by
    simp [Φ]
  have hpre_open : IsOpen (Φ ⁻¹' interior (controllableSet (linearStep F ψ) U 1)) :=
    isOpen_interior.preimage hΦ_cont
  have h1_mem : (1 : G) ∈ Φ ⁻¹' interior (controllableSet (linearStep F ψ) U 1) := by
    rw [mem_preimage, hΦ_one]
    exact hhC
  refine mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hpre_open.mem_nhds h1_mem) fun y hy ↦ ?_)
  have hyC : Φ y ∈ controllableSet (linearStep F ψ) U 1 := interior_subset hy
  rw [mem_controllableSet_iff] at hyC ⊢
  rcases hyC with ⟨k, hk, v, hvU, hvy⟩
  let w : ℤ → V := fun i ↦ if i < m then u i else v (i - m)
  refine ⟨k + m, by omega, w, fun i ↦ by dsimp [w]; split_ifs; exacts [huU _, hvU _], ?_⟩
  rw [forwardTrajectory_add]
  have hfirst : forwardTrajectory (linearStep F ψ) m y w =
      forwardTrajectory (linearStep F ψ) m y u :=
    forwardTrajectory_congr _ y fun j hj ↦ by simp [w, Int.ofNat_lt.mpr hj]
  have hsecond : ∀ g₀ : G,
      forwardTrajectory (linearStep F ψ) k g₀ (shiftControl m w) =
        forwardTrajectory (linearStep F ψ) k g₀ v := fun g₀ ↦
    forwardTrajectory_congr _ g₀ fun j _ ↦ by simp [w]
  rw [hfirst, hsecond, forwardTrajectory_linearStep F ψ m y u]
  exact hvy

/-- Whenever `1 ∈ int R_k(1)` for some `k ≥ 1`, both `1 ∈ int R(1)` and `1 ∈ int C(1)` (and both
`R(1)` and `C(1)` are open). -/
theorem one_mem_interior_controllableSet_of_mem_interior_reachableSetAt (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V} {k : ℕ} (hk : 1 ≤ k)
    (h1 : (1 : G) ∈ interior (reachableSetAt (linearStep F ψ) U k 1)) :
    (1 : G) ∈ interior (controllableSet (linearStep F ψ) U 1) := by
  have hCk : (1 : G) ∈ interior (controllableSetAt (linearStep F ψ) U k 1) :=
    (one_mem_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k).mp h1
  have hsub : controllableSetAt (linearStep F ψ) U k 1 ⊆ controllableSet (linearStep F ψ) U 1 :=
    fun y hy ↦ (mem_controllableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩
  exact interior_mono hsub hCk

/-- **Lemma (`\ref{lemmaaccessibility}`)**: on a Baire topological Hausdorff group with compact
`U ∋ 0`, `F 0 = 1`, and continuous `F|_U, ψ, ψ⁻¹`, the discrete-time linear system is accessible
(forward and backward accessible from every `g ∈ G`) if and only if `int R(1) ≠ ∅`. -/
theorem isAccessible_linearStep_iff_nonempty_interior_reachableSet
    [TopologicalSpace V] [Zero V] [T2Space G] [BaireSpace G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (hU : IsCompact U) (hF : ContinuousOn F U) :
    IsAccessible (linearStep F ψ) U ↔
      (interior (reachableSet (linearStep F ψ) U 1)).Nonempty := by
  constructor
  · rintro ⟨hfwd, _⟩
    exact hfwd 1
  · intro hR
    obtain ⟨k₀, hk₀, hRk₀⟩ :=
      nonempty_interior_reachableSetAt_of_nonempty_interior_reachableSet F ψ hψ h0 hF0 hU hF hR
    have hRk₀' := hRk₀ k₀ le_rfl
    have hCk₀' :=
      (nonempty_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k₀).mp hRk₀'
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · let eR : G ≃ₜ G :=
        { toFun := (· * ψ^[k₀] g)
          invFun := (· * (ψ^[k₀] g)⁻¹)
          left_inv := fun y ↦ by simp
          right_inv := fun y ↦ by simp
          continuous_toFun := continuous_id.mul continuous_const
          continuous_invFun := continuous_id.mul continuous_const }
      have himg : reachableSetAt (linearStep F ψ) U k₀ g =
          eR '' reachableSetAt (linearStep F ψ) U k₀ 1 :=
        reachableSetAt_linearStep_eq_image F ψ U k₀ g
      have hne_g : (interior (reachableSetAt (linearStep F ψ) U k₀ g)).Nonempty := by
        rw [himg, ← eR.image_interior]
        rcases hRk₀' with ⟨z, hz⟩
        exact ⟨eR z, z, hz, rfl⟩
      have hsub : reachableSetAt (linearStep F ψ) U k₀ g ⊆ reachableSet (linearStep F ψ) U g :=
        fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k₀, hk₀, hy⟩
      exact hne_g.mono (interior_mono hsub)
    · let eC : G ≃ₜ G :=
        { toFun := (· * ψ.symm^[k₀] g⁻¹)
          invFun := (· * (ψ.symm^[k₀] g⁻¹)⁻¹)
          left_inv := fun y ↦ by simp
          right_inv := fun y ↦ by simp
          continuous_toFun := continuous_id.mul continuous_const
          continuous_invFun := continuous_id.mul continuous_const }
      have hpre : controllableSetAt (linearStep F ψ) U k₀ g =
          eC ⁻¹' controllableSetAt (linearStep F ψ) U k₀ 1 :=
        controllableSetAt_linearStep_eq_preimage F ψ U k₀ g
      have hne_g : (interior (controllableSetAt (linearStep F ψ) U k₀ g)).Nonempty := by
        rw [hpre, ← eC.preimage_interior]
        rcases hCk₀' with ⟨z, hz⟩
        exact ⟨eC.symm z, by simpa using hz⟩
      have hsub : controllableSetAt (linearStep F ψ) U k₀ g ⊆
          controllableSet (linearStep F ψ) U g :=
        fun y hy ↦ (mem_controllableSet_iff _ _ _ _).mpr ⟨k₀, hk₀, hy⟩
      exact hne_g.mono (interior_mono hsub)

/-- Lie-group specialization of `Lemma \ref{lemmaaccessibility}`: every finite-dimensional smooth
real Lie group is Hausdorff and locally compact, hence a Baire space. -/
theorem isAccessible_linearStep_lieGroup_iff
    [TopologicalSpace V] [Zero V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H G] [LieGroup I ∞ G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (hU : IsCompact U) (hF : ContinuousOn F U) :
    IsAccessible (linearStep F ψ) U ↔
      (interior (reachableSet (linearStep F ψ) U 1)).Nonempty := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : LocallyCompactSpace E := inferInstance
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  exact isAccessible_linearStep_iff_nonempty_interior_reachableSet F ψ hψ hψ_inv h0 hF0 hU hF

end OpenessAndBaire

end Papers.arxiv_2406_16237
