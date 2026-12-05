module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16220.Dillon

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# $\mathcal{M}$-Subspaces and Bentness for Concatenations of Two Functions

This module formalizes the second-order derivative formulas for the concatenation
$f = f_1 \Vert f_2$, the complete characterization of $(k + 1)$-dimensional $\mathcal{M}$-subspaces
of $f_1 \Vert f_2$ in terms of $\mathcal{M}$-subspaces of $f_1$ and $f_2$, the resulting
criterion for $f_1 \Vert f_2 \notin \mathcal{M}^\#$ when $f_1 \Vert f_2$ is bent in $2k + 2$
variables, and the bentness and $\mathcal{M}^\#$-membership analysis of Maiorana–McFarland-type
semi-bent pairs $f_i(x, y) = x \cdot \pi_i(y) + h_i(y)$.

## Main declarations

- `firstDeriv_snoc_zero_concat2`, `firstDeriv_snoc_one_concat2`: first-order derivatives of
  `concat2 f₁ f₂`.
- `secondDeriv_snoc_zero_snoc_zero_concat2`, `secondDeriv_snoc_zero_snoc_one_concat2`,
  `secondDeriv_snoc_one_snoc_zero_concat2`, `secondDeriv_snoc_one_snoc_one_concat2`:
  second-order derivatives of `concat2 f₁ f₂`.
- `exists_isMSubspace_concat2_iff`, `not_exists_isMSubspace_concat2_iff`: necessary and
  sufficient conditions for the existence / nonexistence of a $(k + 1)$-dimensional
  $\mathcal{M}$-subspace of `concat2 f₁ f₂`.
- `not_inCompletedMM_concat2_iff`, `not_inCompletedMM_concat2_odd_iff`: characterization of
  `concat2 f₁ f₂ ∉ ℳ#` for bent functions in $2k + 2$ variables.
- `halfMMFun`, `isBent_concat2_iff_of_halfMM`, `isBent_concat2_halfMMFun_iff`: bentness
  criterion for $f_i(x, y) = x \cdot \pi_i(y) + h_i(y)$.
- `canonicalHalfSubspace`, `isMSubspace_canonicalHalfSubspace_of_halfMM`,
  `inCompletedMM_concat2_of_isBent_of_halfMM`: shared $(k + 1)$-dimensional $\mathcal{M}$-subspace
  and consequent $\mathcal{M}^\#$-membership whenever $f_1 \Vert f_2$ is bent.

## Source correspondence

Section 2 of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_16220

open Finset
open scoped Matrix

/-! ### First- and Second-Order Derivatives of `concat2` -/

section Concat2Derivatives

variable {n : ℕ}

@[simp]
lemma concat2_eq_zero_iff (g₁ g₂ : (Fin n → ZMod 2) → ZMod 2) :
    concat2 g₁ g₂ = 0 ↔ g₁ = 0 ∧ g₂ = 0 := by
  constructor
  · intro h
    constructor <;> ext z
    · simpa using congrFun h (Fin.snoc z 0)
    · simpa using congrFun h (Fin.snoc z 1)
  · rintro ⟨rfl, rfl⟩
    ext w
    obtain ⟨z, b, rfl⟩ : ∃ z b, Fin.snoc z b = w :=
      ⟨Fin.init w, w (Fin.last n), Fin.snoc_init_self w⟩
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- First-order derivative of $f_1 \Vert f_2$ in direction $(a, 0)$. -/
@[simp]
lemma firstDeriv_snoc_zero_concat2 (a : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (Fin.snoc a 0) (concat2 f₁ f₂) =
      concat2 (firstDeriv a f₁) (firstDeriv a f₂) := by
  ext w
  obtain ⟨z, c, rfl⟩ : ∃ z c, Fin.snoc z c = w :=
    ⟨Fin.init w, w (Fin.last n), Fin.snoc_init_self w⟩
  rw [firstDeriv_apply, snoc_add_snoc, add_zero]
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- First-order derivative of $f_1 \Vert f_2$ in direction $(b, 1)$. -/
lemma firstDeriv_snoc_one_concat2 (b : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (Fin.snoc b 1) (concat2 f₁ f₂) =
      concat2 (fun z ↦ f₁ z + f₂ (z + b)) (fun z ↦ f₂ z + f₁ (z + b)) := by
  ext w
  obtain ⟨z, c, rfl⟩ : ∃ z c, Fin.snoc z c = w :=
    ⟨Fin.init w, w (Fin.last n), Fin.snoc_init_self w⟩
  rw [firstDeriv_apply, snoc_add_snoc]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp
  · simp [zmod2_add_self]

/-- Over $\mathbb{F}_2^m$, $D_{x + y} D_y f = D_x D_y f$. -/
lemma secondDeriv_add_right_self {m : ℕ} (x y : Fin m → ZMod 2)
    (f : (Fin m → ZMod 2) → ZMod 2) :
    secondDeriv (x + y) y f = secondDeriv x y f := by
  ext w
  have h : firstDeriv y f (w + (x + y)) = firstDeriv y f (w + x) := by
    rw [← add_assoc]
    exact firstDeriv_add_self y f (w + x)
  rw [secondDeriv_def (x + y) y f, secondDeriv_def x y f,
    firstDeriv_apply (x + y), firstDeriv_apply x, h]

/-- Second-order derivative of $f_1 \Vert f_2$ in directions $(a, 0)$ and $(b, 0)$:
$D_{(a,0)} D_{(b,0)} (f_1 \Vert f_2) = D_a D_b f_1 \Vert D_a D_b f_2$. -/
@[simp]
theorem secondDeriv_snoc_zero_snoc_zero_concat2 (a b : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (Fin.snoc a 0) (Fin.snoc b 0) (concat2 f₁ f₂) =
      concat2 (secondDeriv a b f₁) (secondDeriv a b f₂) := by
  rw [secondDeriv_def, firstDeriv_snoc_zero_concat2, firstDeriv_snoc_zero_concat2]
  rfl

/-- Second-order derivative of $f_1 \Vert f_2$ in directions $(a, 0)$ and $(b, 1)$:
$D_{(a,0)} D_{(b,1)} (f_1 \Vert f_2) = g_1 \Vert g_2$ where
$g_1(z) = D_a f_1(z) + D_a f_2(z + b)$ and $g_2(z) = D_a f_2(z) + D_a f_1(z + b)$. -/
theorem secondDeriv_snoc_zero_snoc_one_concat2 (a b : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (Fin.snoc a 0) (Fin.snoc b 1) (concat2 f₁ f₂) =
      concat2 (fun z ↦ firstDeriv a f₁ z + firstDeriv a f₂ (z + b))
        (fun z ↦ firstDeriv a f₂ z + firstDeriv a f₁ (z + b)) := by
  rw [secondDeriv_comm, secondDeriv_def, firstDeriv_snoc_zero_concat2,
    firstDeriv_snoc_one_concat2]

/-- Second-order derivative of $f_1 \Vert f_2$ in directions $(a, 1)$ and $(b, 0)$. -/
theorem secondDeriv_snoc_one_snoc_zero_concat2 (a b : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (Fin.snoc a 1) (Fin.snoc b 0) (concat2 f₁ f₂) =
      concat2 (fun z ↦ firstDeriv b f₁ z + firstDeriv b f₂ (z + a))
        (fun z ↦ firstDeriv b f₂ z + firstDeriv b f₁ (z + a)) := by
  rw [secondDeriv_comm, secondDeriv_snoc_zero_snoc_one_concat2]

/-- Second-order derivative of $f_1 \Vert f_2$ in directions $(a, 1)$ and $(b, 1)$, reduced via
$D_{(a,1)} D_{(b,1)} = D_{(a+b,0)} D_{(b,1)}$. -/
theorem secondDeriv_snoc_one_snoc_one_concat2 (a b : Fin n → ZMod 2)
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (Fin.snoc a 1) (Fin.snoc b 1) (concat2 f₁ f₂) =
      concat2 (fun z ↦ firstDeriv (a + b) f₁ z + firstDeriv (a + b) f₂ (z + b))
        (fun z ↦ firstDeriv (a + b) f₂ z + firstDeriv (a + b) f₁ (z + b)) := by
  have hsum : (Fin.snoc (a + b) 0 : Fin (n + 1) → ZMod 2) + Fin.snoc b 1 = Fin.snoc a 1 := by
    rw [snoc_add_snoc, add_assoc, vec_add_self, add_zero, zero_add]
  rw [← hsum, secondDeriv_add_right_self, secondDeriv_snoc_zero_snoc_one_concat2]

end Concat2Derivatives

/-! ### $\mathcal{M}$-Subspaces of Two-Function Concatenations -/

section MSubspacesOfConcat2

private def snocZeroLin (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun v := Fin.snoc v 0
  map_add' u v := by simp
  map_smul' c v := by ext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

private lemma snocZeroLin_injective (n : ℕ) : Function.Injective (snocZeroLin n) := fun _ _ h ↦
  funext fun i ↦ by simpa [snocZeroLin] using congrFun h i.castSucc

private def initLin (n : ℕ) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w := Fin.init w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_map_of_injOn {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (f : V₁ →ₗ[ZMod 2] V₂) (K : Submodule (ZMod 2) V₁) (hinj : Set.InjOn f K) :
    Module.finrank (ZMod 2) (K.map f) = Module.finrank (ZMod 2) K := by
  let φ : K →ₗ[ZMod 2] K.map f :=
    { toFun := fun x ↦ ⟨f x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (f.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (f.map_smul c x.1) }
  exact (LinearEquiv.ofBijective φ
    ⟨fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)),
     fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).finrank_eq.symm

private lemma isMSubspace_map_snocZero {n : ℕ}
    {f₁ f₂ : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hVf₁ : IsMSubspace f₁ V) (hVf₂ : IsMSubspace f₂ V) :
    IsMSubspace (concat2 f₁ f₂) (V.map (snocZeroLin n)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  change secondDeriv (Fin.snoc a 0) (Fin.snoc b 0) (concat2 f₁ f₂) = 0
  rw [secondDeriv_snoc_zero_snoc_zero_concat2, hVf₁ a ha b hb, hVf₂ a ha b hb]; simp

private lemma isMSubspace_pair_of_snocZero_subset {n : ℕ}
    {f₁ f₂ : (Fin n → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)}
    (hW : IsMSubspace (concat2 f₁ f₂) W)
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hVW : ∀ a ∈ V, Fin.snoc a 0 ∈ W) :
    IsMSubspace f₁ V ∧ IsMSubspace f₂ V := by
  constructor <;>
  · intro a ha b hb
    have h0 := hW (Fin.snoc a 0) (hVW a ha) (Fin.snoc b 0) (hVW b hb)
    rw [secondDeriv_snoc_zero_snoc_zero_concat2, concat2_eq_zero_iff] at h0
    first | exact h0.1 | exact h0.2

private lemma exists_subspace_of_ker_lastProj {n : ℕ}
    {W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)}
    (P : W →ₗ[ZMod 2] ZMod 2) (hP : ∀ w : W, P w = w.1 (Fin.last n)) :
    ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (LinearMap.ker P) ∧
      ∀ a ∈ V, Fin.snoc a 0 ∈ W := by
  let K : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) := (LinearMap.ker P).map W.subtype
  have hK_last : ∀ w ∈ K, w (Fin.last n) = 0 := fun w ⟨x, hx, hxw⟩ ↦ by
    subst hxw; change x.1 (Fin.last n) = 0; rw [← hP x]; exact hx
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := K.map (initLin n)
  have hinit_inj : Set.InjOn (initLin n) K := fun w₁ hw₁ w₂ hw₂ hinit ↦ by
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hK_last w₁ hw₁, hK_last w₂ hw₂]
    exact congrArg (Fin.snoc · 0) hinit
  refine ⟨V, (finrank_map_of_injOn (initLin n) K hinit_inj).trans
    (Submodule.finrank_map_subtype_eq W (LinearMap.ker P)), ?_⟩
  rintro a ⟨w, hwK, rfl⟩
  have hsnoc : Fin.snoc (initLin n w) 0 = w := by
    conv_rhs => rw [← Fin.snoc_init_self w, hK_last w hwK]
    rfl
  rw [hsnoc]; rcases hwK with ⟨x, _, rfl⟩; exact x.2

/-- Existence of a $(k + 1)$-dimensional $\mathcal{M}$-subspace of `concat2 f₁ f₂` in terms of
common $(k + 1)$-dimensional and $k$-dimensional $\mathcal{M}$-subspaces of `f₁` and `f₂`. -/
theorem exists_isMSubspace_concat2_iff {n k : ℕ}
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    (∃ W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2),
        IsMSubspace (concat2 f₁ f₂) W ∧ Module.finrank (ZMod 2) W = k + 1) ↔
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
          IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ Module.finrank (ZMod 2) V = k + 1) ∨
      (∃ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
          IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ Module.finrank (ZMod 2) V = k ∧
          ∀ a ∈ V, ∀ z : Fin n → ZMod 2, firstDeriv a f₁ z + firstDeriv a f₂ (z + u) = 0) := by
  constructor
  · rintro ⟨W, hW, hWdim⟩
    let P : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w ↦ w.1 (Fin.last n)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker P
    rw [hWdim] at hrn
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range P) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range P)
    obtain ⟨V, hVdim, hVW⟩ := exists_subspace_of_ker_lastProj P (fun _ ↦ rfl)
    obtain ⟨hVf₁, hVf₂⟩ := isMSubspace_pair_of_snocZero_subset hW hVW
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrange_le with h0 | h1
    · exact Or.inl ⟨V, hVf₁, hVf₂, by omega⟩
    · refine Or.inr ?_
      have hne : LinearMap.range P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h1; omega
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rcases hy with ⟨⟨w₀, hw₀⟩, hw₀_eq⟩
      have hlast : w₀ (Fin.last n) = 1 :=
        zmod2_eq_one_of_ne_zero <| by change P ⟨w₀, hw₀⟩ ≠ 0; rw [hw₀_eq]; exact hy0
      let u : Fin n → ZMod 2 := Fin.init w₀
      have huW : Fin.snoc u 1 ∈ W := by
        have hsnoc : Fin.snoc u 1 = w₀ := by conv_rhs => rw [← Fin.snoc_init_self w₀, hlast]
        rw [hsnoc]; exact hw₀
      refine ⟨u, V, hVf₁, hVf₂, by omega, fun a ha z ↦ ?_⟩
      have hsec := hW (Fin.snoc a 0) (hVW a ha) (Fin.snoc u 1) huW
      rw [secondDeriv_snoc_zero_snoc_one_concat2, concat2_eq_zero_iff] at hsec
      exact congrFun hsec.1 z
  · rintro (⟨V, hVf₁, hVf₂, hVdim⟩ | ⟨u, V, hVf₁, hVf₂, hVdim, hcond⟩)
    · exact ⟨V.map (snocZeroLin n), isMSubspace_map_snocZero hVf₁ hVf₂,
        by rw [finrank_map_of_injOn (snocZeroLin n) V (snocZeroLin_injective n).injOn, hVdim]⟩
    · let V₀ : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) := V.map (snocZeroLin n)
      have hV₀_dim : Module.finrank (ZMod 2) V₀ = k :=
        (finrank_map_of_injOn (snocZeroLin n) V (snocZeroLin_injective n).injOn).trans hVdim
      let u₁ : Fin (n + 1) → ZMod 2 := Fin.snoc u 1
      have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
        have hlast := congrFun h0 (Fin.last n); simp [u₁] at hlast
      have hu₁_not_mem : u₁ ∉ V₀ := fun ⟨a, _, ha⟩ ↦ by
        have hlast := congrFun ha (Fin.last n); simp [snocZeroLin, u₁] at hlast
      have hcond_sec : ∀ w ∈ V₀, secondDeriv u₁ w (concat2 f₁ f₂) = 0 := by
        rintro _ ⟨a, ha, rfl⟩
        change secondDeriv (Fin.snoc u 1) (Fin.snoc a 0) (concat2 f₁ f₂) = 0
        rw [secondDeriv_snoc_one_snoc_zero_concat2, concat2_eq_zero_iff]
        refine ⟨funext fun z ↦ hcond a ha z, funext fun z ↦ ?_⟩
        have h := hcond a ha (z + u)
        rwa [add_assoc, vec_add_self, add_zero, add_comm] at h
      let L : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) := Submodule.span (ZMod 2) {u₁}
      refine ⟨V₀ ⊔ L, isMSubspace_sup_span_singleton (isMSubspace_map_snocZero hVf₁ hVf₂) hcond_sec,
        ?_⟩
      have hinf : V₀ ⊓ L = ⊥ := eq_bot_iff.mpr fun w ⟨hwV₀, hwL⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hwL with ⟨c, rfl⟩
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · rw [one_smul] at hwV₀; exact absurd hwV₀ hu₁_not_mem
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₀ L
      rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hu₁_ne, hV₀_dim] at hsup

/-- Characterization of when the two-function concatenation $f_1 \Vert f_2$ has no
$(k + 1)$-dimensional $\mathcal{M}$-subspaces. -/
theorem not_exists_isMSubspace_concat2_iff {n k : ℕ}
    (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) :
    (¬ ∃ W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2),
        IsMSubspace (concat2 f₁ f₂) W ∧ Module.finrank (ZMod 2) W = k + 1) ↔
      (¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
          IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ Module.finrank (ZMod 2) V = k + 1) ∧
      (∀ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
        IsMSubspace f₁ V → IsMSubspace f₂ V → Module.finrank (ZMod 2) V = k →
        ∃ a ∈ V, ∃ z : Fin n → ZMod 2,
          firstDeriv a f₁ z + firstDeriv a f₂ (z + u) ≠ 0) := by
  rw [exists_isMSubspace_concat2_iff]
  push Not
  rfl

/-- Characterization of when a bent two-function concatenation $f_1 \Vert f_2$ in $2k + 2$
variables lies outside the completed Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem not_inCompletedMM_concat2_iff {n k : ℕ} (hn : n = 2 * k + 1)
    {f₁ f₂ : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent (concat2 f₁ f₂)) :
    ¬ InCompletedMM (concat2 f₁ f₂) ↔
      (¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
          IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ Module.finrank (ZMod 2) V = k + 1) ∧
      (∀ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
        IsMSubspace f₁ V → IsMSubspace f₂ V → Module.finrank (ZMod 2) V = k →
        ∃ a ∈ V, ∃ z : Fin n → ZMod 2,
          firstDeriv a f₁ z + firstDeriv a f₂ (z + u) ≠ 0) := by
  have hdiv : (n + 1) / 2 = k + 1 := by omega
  rw [inCompletedMM_iff_exists_isMSubspace hf, hdiv]
  exact not_exists_isMSubspace_concat2_iff f₁ f₂

/-- Specialization of `not_inCompletedMM_concat2_iff` for `n = 2 * k + 1`. -/
theorem not_inCompletedMM_concat2_odd_iff {k : ℕ}
    {f₁ f₂ : (Fin (2 * k + 1) → ZMod 2) → ZMod 2} (hf : IsBent (concat2 f₁ f₂)) :
    ¬ InCompletedMM (concat2 f₁ f₂) ↔
      (¬ ∃ V : Submodule (ZMod 2) (Fin (2 * k + 1) → ZMod 2),
          IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ Module.finrank (ZMod 2) V = k + 1) ∧
      (∀ (u : Fin (2 * k + 1) → ZMod 2) (V : Submodule (ZMod 2) (Fin (2 * k + 1) → ZMod 2)),
        IsMSubspace f₁ V → IsMSubspace f₂ V → Module.finrank (ZMod 2) V = k →
        ∃ a ∈ V, ∃ z : Fin (2 * k + 1) → ZMod 2,
          firstDeriv a f₁ z + firstDeriv a f₂ (z + u) ≠ 0) :=
  not_inCompletedMM_concat2_iff rfl hf

end MSubspacesOfConcat2

/-! ### Bentness and $\mathcal{M}^\#$-Membership for Maiorana–McFarland-Type Pairs -/

section HalfMMConcat2

private def splitEquiv (m₁ m₂ n : ℕ) (h : n = m₁ + m₂) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) where
  toFun w :=
    (fun i ↦ w ((Fin.castAdd m₂ i).cast h.symm),
     fun j ↦ w ((Fin.natAdd m₁ j).cast h.symm))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := Fin.addCases p.1 p.2 (i.cast h)
  left_inv w := by
    ext k
    obtain ⟨k', rfl⟩ : ∃ k' : Fin (m₁ + m₂), k'.cast h.symm = k := ⟨k.cast h, by ext; simp⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k'
    · have h1 : ((Fin.castAdd m₂ i).cast h.symm).cast h = Fin.castAdd m₂ i := by ext; simp
      dsimp only; rw [h1, Fin.addCases_left]
    · have h1 : ((Fin.natAdd m₁ j).cast h.symm).cast h = Fin.natAdd m₁ j := by ext; simp
      dsimp only; rw [h1, Fin.addCases_right]
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · have h1 : ((Fin.castAdd m₂ i).cast h.symm).cast h = Fin.castAdd m₂ i := by ext; simp
      dsimp only; rw [h1, Fin.addCases_left]
    · have h1 : ((Fin.natAdd m₁ i).cast h.symm).cast h = Fin.natAdd m₁ i := by ext; simp
      dsimp only; rw [h1, Fin.addCases_right]

/-- Maiorana–McFarland-type function $f(x, y) = x \cdot \pi(y) + h(y)$ on $\mathbb{F}_2^{2k+1}$
with $x \in \mathbb{F}_2^{k+1}$ and $y \in \mathbb{F}_2^k$. -/
def halfMMFun {k : ℕ} (π : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2))
    (h : (Fin k → ZMod 2) → ZMod 2) (w : Fin (2 * k + 1) → ZMod 2) : ZMod 2 :=
  let hm : 2 * k + 1 = (k + 1) + k := by omega
  dotProduct (fun i : Fin (k + 1) ↦ w ((Fin.castAdd k i).cast hm.symm))
    (π (fun j : Fin k ↦ w ((Fin.natAdd (k + 1) j).cast hm.symm))) +
    h (fun j : Fin k ↦ w ((Fin.natAdd (k + 1) j).cast hm.symm))

/-- Definitional unfolding of `halfMMFun`. -/
lemma halfMMFun_def {k : ℕ} (π : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2))
    (h : (Fin k → ZMod 2) → ZMod 2) (w : Fin (2 * k + 1) → ZMod 2) :
    halfMMFun π h w =
      dotProduct (fun i : Fin (k + 1) ↦
          w ((Fin.castAdd k i).cast (by omega : 2 * k + 1 = (k + 1) + k).symm))
        (π (fun j : Fin k ↦
          w ((Fin.natAdd (k + 1) j).cast (by omega : 2 * k + 1 = (k + 1) + k).symm))) +
        h (fun j : Fin k ↦
          w ((Fin.natAdd (k + 1) j).cast (by omega : 2 * k + 1 = (k + 1) + k).symm)) := by
  unfold halfMMFun; rfl

/-- Evaluation of `halfMMFun` on concatenated inputs $(x, y) \in \mathbb{F}_2^{k+1} \times
\mathbb{F}_2^k$. -/
@[simp]
lemma halfMMFun_addCases {k : ℕ} (π : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2))
    (h : (Fin k → ZMod 2) → ZMod 2) (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2) :
    halfMMFun π h (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
      dotProduct x (π y) + h y := by
  rw [halfMMFun_def]
  have hinv := (splitEquiv (k + 1) k (2 * k + 1) (by omega)).right_inv (x, y)
  have hx := congrArg Prod.fst hinv
  have hy := congrArg Prod.snd hinv
  dsimp only [splitEquiv] at hx hy
  rw [hx, hy]

private lemma isBent_mm_iff_bijective {m : ℕ}
    {f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    {h : (Fin m → ZMod 2) → ZMod 2}
    (hf₀ : ∀ x y : Fin m → ZMod 2,
      f₀ (fun i ↦ Fin.addCases x y (i.cast (by ring : 2 * m = m + m))) =
        dotProduct x (π y) + h y) :
    IsBent f₀ ↔ Function.Bijective π := by
  constructor
  · intro hbent
    have hsurj : Function.Surjective π := by
      intro α
      have hm_eq : 2 * m = m + m := by ring
      let e := (splitEquiv m m (2 * m) hm_eq).symm
      let vω : Fin (m + m) → ZMod 2 := Fin.addCases α 0
      let ω : Fin (2 * m) → ZMod 2 := fun i ↦ vω (i.cast hm_eq)
      have hdot : ∀ x y : Fin m → ZMod 2, dotProduct ω (e (x, y)) = dotProduct x α := fun x y ↦ by
        let vxy : Fin (m + m) → ZMod 2 := Fin.addCases x y
        have hsplit : (∑ i : Fin (2 * m), ω i * e (x, y) i) =
            ∑ i : Fin (m + m), vω i * vxy i :=
          Fintype.sum_equiv (finCongr hm_eq)
            (fun i ↦ ω i * e (x, y) i) (fun j ↦ vω j * vxy j) fun _ ↦ rfl
        change (∑ i : Fin (2 * m), ω i * e (x, y) i) = dotProduct x α
        rw [hsplit, Fin.sum_univ_add,
          show (∑ j : Fin m, vω (Fin.natAdd m j) * vxy (Fin.natAdd m j)) = 0 by
            simp only [vω, Fin.addCases_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero],
          add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [vω, vxy, mul_comm]
      have hwalsh : walshTransform f₀ ω =
          ∑ y : Fin m → ZMod 2, (-1 : ℤ) ^ (h y).val *
            if π y + α = 0 then (2 : ℤ) ^ m else 0 := by
        rw [walshTransform_def, ← Equiv.sum_comp e.toEquiv, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← sum_neg_one_pow_dotProduct (π y + α), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfxy : f₀ (e (x, y)) = dotProduct x (π y) + h y := hf₀ x y
        rw [LinearEquiv.coe_toEquiv, hfxy, hdot x y,
          show dotProduct x (π y) + h y + dotProduct x α = h y + dotProduct x (π y + α) by
            rw [dotProduct_add]; ring,
          neg_one_pow_add_zmod2]
      by_contra hnone; push Not at hnone
      have hzero : walshTransform f₀ ω = 0 := by
        rw [hwalsh]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : π y + α ≠ 0 := fun h0 ↦ hnone y <| by
          simpa [add_assoc] using congrArg (· + α) h0
        simp [hne]
      have habs := hbent.2 ω
      rw [hzero, abs_zero, show (2 * m) / 2 = m by omega] at habs
      have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
      omega
    exact (Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, rfl⟩
  · intro hbij
    exact isBent_of_isMaioranaMcFarland ⟨Equiv.ofBijective π hbij, h, hf₀⟩

private lemma concat2_halfMM_eq {k : ℕ}
    {f₁ f₂ : (Fin (2 * k + 1) → ZMod 2) → ZMod 2}
    {π₁ π₂ : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2)}
    {h₁ h₂ : (Fin k → ZMod 2) → ZMod 2}
    (hf₁ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₁ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₁ y) + h₁ y)
    (hf₂ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₂ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₂ y) + h₂ y)
    (x y' : Fin (k + 1) → ZMod 2) :
    concat2 f₁ f₂ (fun i ↦ Fin.addCases x y'
        (i.cast (by omega : (2 * k + 1) + 1 = (k + 1) + (k + 1)))) =
      dotProduct x (if y' (Fin.last k) = 0 then π₁ (Fin.init y') else π₂ (Fin.init y')) +
        (if y' (Fin.last k) = 0 then h₁ (Fin.init y') else h₂ (Fin.init y')) := by
  let hm : (2 * k + 1) + 1 = (k + 1) + (k + 1) := by omega
  let w : Fin ((2 * k + 1) + 1) → ZMod 2 := fun i ↦ Fin.addCases x y' (i.cast hm)
  have hlast : w (Fin.last (2 * k + 1)) = y' (Fin.last k) := by
    have hidx : (Fin.last (2 * k + 1)).cast hm = Fin.natAdd (k + 1) (Fin.last k) := by ext; simp
    change Fin.addCases x y' ((Fin.last (2 * k + 1)).cast hm) = y' (Fin.last k)
    rw [hidx, Fin.addCases_right]
  have hinit : Fin.init w =
      fun i ↦ Fin.addCases x (Fin.init y') (i.cast (by omega : 2 * k + 1 = (k + 1) + k)) := by
    ext i; dsimp only [w, Fin.init]
    rcases lt_or_ge i.val (k + 1) with hlt | hge
    · let j : Fin (k + 1) := ⟨i.val, hlt⟩
      have h1 : i.castSucc.cast hm = Fin.castAdd (k + 1) j := by ext; simp [j]
      have h2 : i.cast (by omega : 2 * k + 1 = (k + 1) + k) = Fin.castAdd k j := by ext; simp [j]
      rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
    · let j : Fin k := ⟨i.val - (k + 1), by omega⟩
      have h1 : i.castSucc.cast hm = Fin.natAdd (k + 1) j.castSucc := by ext; simp [j]; omega
      have h2 : i.cast (by omega : 2 * k + 1 = (k + 1) + k) = Fin.natAdd (k + 1) j := by
        ext; simp [j]; omega
      rw [h1, h2, Fin.addCases_right, Fin.addCases_right]; rfl
  change concat2 f₁ f₂ w = _
  rw [← Fin.snoc_init_self w, hinit, hlast]
  rcases zmod2_eq_zero_or_one (y' (Fin.last k)) with hb | hb <;> rw [hb]
  · simp [hf₁]
  · simp [hf₂]

/-- Bentness characterization for the concatenation of two Maiorana–McFarland-type functions
$f_i(x, y) = x \cdot \pi_i(y) + h_i(y)$ on $\mathbb{F}_2^{2k+1}$: $f_1 \Vert f_2$ is bent if and
only if $\mathrm{im}(\pi_1) \cap \mathrm{im}(\pi_2) = \varnothing$ and both $\pi_1$
and $\pi_2$ are injective. -/
theorem isBent_concat2_iff_of_halfMM {k : ℕ}
    {f₁ f₂ : (Fin (2 * k + 1) → ZMod 2) → ZMod 2}
    {π₁ π₂ : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2)}
    {h₁ h₂ : (Fin k → ZMod 2) → ZMod 2}
    (hf₁ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₁ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₁ y) + h₁ y)
    (hf₂ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₂ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₂ y) + h₂ y) :
    IsBent (concat2 f₁ f₂) ↔
      Disjoint (Set.range π₁) (Set.range π₂) ∧
        Function.Injective π₁ ∧ Function.Injective π₂ := by
  let hdim : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
  let A : (Fin (2 * (k + 1)) → ZMod 2) ≃ₗ[ZMod 2] (Fin ((2 * k + 1) + 1) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim.symm)
  let f₀ : (Fin (2 * (k + 1)) → ZMod 2) → ZMod 2 := fun w ↦ concat2 f₁ f₂ (A w)
  have hea₁ : IsEAEquiv (concat2 f₁ f₂) f₀ :=
    ⟨A.toAffineEquiv, AffineMap.const (ZMod 2) _ 0, fun w ↦ by simp [f₀]⟩
  have hbent_eq : IsBent (concat2 f₁ f₂) ↔ IsBent f₀ :=
    ⟨fun h ↦ isBent_of_isEAEquiv h hea₁, fun h ↦ isBent_of_isEAEquiv h (isEAEquiv_symm hea₁)⟩
  let π : (Fin (k + 1) → ZMod 2) → (Fin (k + 1) → ZMod 2) :=
    fun y' ↦ if y' (Fin.last k) = 0 then π₁ (Fin.init y') else π₂ (Fin.init y')
  let h : (Fin (k + 1) → ZMod 2) → ZMod 2 :=
    fun y' ↦ if y' (Fin.last k) = 0 then h₁ (Fin.init y') else h₂ (Fin.init y')
  have hf₀ : ∀ x y' : Fin (k + 1) → ZMod 2,
      f₀ (fun i ↦ Fin.addCases x y' (i.cast (by ring : 2 * (k + 1) = (k + 1) + (k + 1)))) =
        dotProduct x (π y') + h y' := fun x y' ↦ by
    have hA : A (fun i ↦ Fin.addCases x y'
        (i.cast (by ring : 2 * (k + 1) = (k + 1) + (k + 1)))) =
        fun i ↦ Fin.addCases x y' (i.cast (by omega : (2 * k + 1) + 1 = (k + 1) + (k + 1))) :=
      funext fun _ ↦ rfl
    change concat2 f₁ f₂ (A _) = _; rw [hA]; exact concat2_halfMM_eq hf₁ hf₂ x y'
  rw [hbent_eq, isBent_mm_iff_bijective hf₀]
  constructor
  · intro hbij
    have hinj := hbij.injective
    refine ⟨Set.disjoint_left.mpr ?_, fun y₁ y₂ hy ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
    · rintro z ⟨y₁, rfl⟩ ⟨y₂, hy₂⟩
      have hsnoc := hinj (by simpa [π] using hy₂.symm : π (Fin.snoc y₁ 0) = π (Fin.snoc y₂ 1))
      have hlast := congrFun hsnoc (Fin.last k); simp at hlast
    · have hsnoc := hinj (by simpa [π] using hy : π (Fin.snoc y₁ 0) = π (Fin.snoc y₂ 0))
      ext i; simpa using congrFun hsnoc i.castSucc
    · have hsnoc := hinj (by simpa [π] using hy : π (Fin.snoc y₁ 1) = π (Fin.snoc y₂ 1))
      ext i; simpa using congrFun hsnoc i.castSucc
  · rintro ⟨hdisj, hinj₁, hinj₂⟩
    refine (Fintype.bijective_iff_injective_and_card π).mpr ⟨fun u₁ u₂ hu ↦ ?_, rfl⟩
    rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂] at hu ⊢
    rcases zmod2_eq_zero_or_one (u₁ (Fin.last k)) with hb₁ | hb₁ <;>
      rcases zmod2_eq_zero_or_one (u₂ (Fin.last k)) with hb₂ | hb₂ <;>
      rw [hb₁, hb₂] at hu ⊢
    · have hy : π₁ (Fin.init u₁) = π₁ (Fin.init u₂) := by simpa [π] using hu
      rw [hinj₁ hy]
    · have hy : π₁ (Fin.init u₁) = π₂ (Fin.init u₂) := by simpa [π] using hu
      exact False.elim (Set.disjoint_left.mp hdisj ⟨Fin.init u₁, rfl⟩ ⟨Fin.init u₂, hy.symm⟩)
    · have hy : π₂ (Fin.init u₁) = π₁ (Fin.init u₂) := by simpa [π] using hu
      exact False.elim (Set.disjoint_left.mp hdisj ⟨Fin.init u₂, rfl⟩ ⟨Fin.init u₁, hy⟩)
    · have hy : π₂ (Fin.init u₁) = π₂ (Fin.init u₂) := by simpa [π] using hu
      rw [hinj₂ hy]

/-- Direct form of `isBent_concat2_iff_of_halfMM` for `halfMMFun`. -/
theorem isBent_concat2_halfMMFun_iff {k : ℕ}
    (π₁ π₂ : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2))
    (h₁ h₂ : (Fin k → ZMod 2) → ZMod 2) :
    IsBent (concat2 (halfMMFun π₁ h₁) (halfMMFun π₂ h₂)) ↔
      Disjoint (Set.range π₁) (Set.range π₂) ∧
        Function.Injective π₁ ∧ Function.Injective π₂ :=
  isBent_concat2_iff_of_halfMM (halfMMFun_addCases π₁ h₁) (halfMMFun_addCases π₂ h₂)

/-- The canonical $(k + 1)$-dimensional subspace $\mathbb{F}_2^{k+1} \times \{0_k\}$ in
$\mathbb{F}_2^{2k+1}$. -/
def canonicalHalfSubspace (k : ℕ) : Submodule (ZMod 2) (Fin (2 * k + 1) → ZMod 2) where
  carrier := {w | ∀ j : Fin k, w ((Fin.natAdd (k + 1) j).cast (by omega)) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun {u v} hu hv j ↦ by
    change u ((Fin.natAdd (k + 1) j).cast (by omega)) +
      v ((Fin.natAdd (k + 1) j).cast (by omega)) = 0
    rw [hu j, hv j, add_zero]
  smul_mem' := fun c {u} hu j ↦ by
    change c * u ((Fin.natAdd (k + 1) j).cast (by omega)) = 0
    rw [hu j, mul_zero]

@[simp]
lemma finrank_canonicalHalfSubspace (k : ℕ) :
    Module.finrank (ZMod 2) (canonicalHalfSubspace k) = k + 1 := by
  let hm : 2 * k + 1 = (k + 1) + k := by omega
  let s := splitEquiv (k + 1) k (2 * k + 1) hm
  let joinLin : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k + 1) → ZMod 2) :=
    { toFun := fun x ↦ s.symm (x, 0)
      map_add' := fun x₁ x₂ ↦ by
        rw [show (x₁ + x₂, (0 : Fin k → ZMod 2)) = (x₁, 0) + (x₂, 0) from
          Prod.ext rfl (add_zero _).symm, map_add]
      map_smul' := fun c x ↦ by
        rw [show (c • x, (0 : Fin k → ZMod 2)) = c • (x, 0) from
          Prod.ext rfl (smul_zero _).symm, s.symm.map_smul]
        rfl }
  have hinj : Function.Injective joinLin :=
    fun x₁ x₂ h ↦ congrArg Prod.fst (s.symm.injective h)
  have hmap : (⊤ : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)).map joinLin =
      canonicalHalfSubspace k := by
    ext v; simp only [Submodule.mem_map, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨x, rfl⟩ j; exact congrFun (congrArg Prod.snd (s.apply_symm_apply (x, 0))) j
    · intro hv
      refine ⟨(s v).1, ?_⟩
      have hp : ((s v).1, (0 : Fin k → ZMod 2)) = s v := Prod.ext rfl (funext fun j ↦ (hv j).symm)
      change s.symm ((s v).1, 0) = v; rw [hp, s.symm_apply_apply]
  rw [← hmap, finrank_map_of_injOn joinLin ⊤ hinj.injOn, finrank_top, Module.finrank_fin_fun]

/-- The canonical $(k + 1)$-dimensional subspace $\mathbb{F}_2^{k+1} \times \{0_k\}$ is an
$\mathcal{M}$-subspace of every function of the form $f(x, y) = x \cdot \pi(y) + h(y)$. -/
theorem isMSubspace_canonicalHalfSubspace_of_halfMM {k : ℕ}
    {f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2}
    {π : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2)}
    {h : (Fin k → ZMod 2) → ZMod 2}
    (hf : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π y) + h y) :
    IsMSubspace f (canonicalHalfSubspace k) := by
  intro a ha b hb; ext w
  let hm : 2 * k + 1 = (k + 1) + k := by omega
  let s := splitEquiv (k + 1) k (2 * k + 1) hm
  let splitL : (Fin (2 * k + 1) → ZMod 2) → (Fin (k + 1) → ZMod 2) := fun u ↦ (s u).1
  let splitR : (Fin (2 * k + 1) → ZMod 2) → (Fin k → ZMod 2) := fun u ↦ (s u).2
  have hrec : ∀ u : Fin (2 * k + 1) → ZMod 2,
      f u = dotProduct (π (splitR u)) (splitL u) + h (splitR u) := fun u ↦ by
    conv_lhs => rw [← s.symm_apply_apply u]
    change f (fun i ↦ Fin.addCases (splitL u) (splitR u) (i.cast hm)) = _
    rw [hf (splitL u) (splitR u), dotProduct_comm]
  have hsplitR : ∀ c ∈ canonicalHalfSubspace k, splitR (w + c) = splitR w := fun c hc ↦
    funext fun j ↦ by
      change w ((Fin.natAdd (k + 1) j).cast hm.symm) +
        c ((Fin.natAdd (k + 1) j).cast hm.symm) = w ((Fin.natAdd (k + 1) j).cast hm.symm)
      rw [hc j, add_zero]
  simp only [secondDeriv_apply, Pi.zero_apply]
  rw [hrec w, hrec (w + b), hrec (w + a), hrec (w + a + b),
    hsplitR b hb, hsplitR a ha, add_assoc w a b,
    hsplitR (a + b) ((canonicalHalfSubspace k).add_mem ha hb),
    show splitL (w + (a + b)) = splitL w + splitL a + splitL b from (add_assoc _ _ _).symm,
    show splitL (w + a) = splitL w + splitL a from rfl,
    show splitL (w + b) = splitL w + splitL b from rfl]
  have hsec := congrFun
    (secondDeriv_dotProduct_add_const (π (splitR w)) (h (splitR w)) (splitL a) (splitL b))
    (splitL w)
  simpa only [secondDeriv_apply, Pi.zero_apply] using hsec

/-- Whenever $f_1, f_2$ have the form $f_i(x, y) = x \cdot \pi_i(y) + h_i(y)$ with
$x \in \mathbb{F}_2^{k+1}$ and $y \in \mathbb{F}_2^k$, any bent concatenation $f_1 \Vert f_2$
belongs to the completed Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem inCompletedMM_concat2_of_isBent_of_halfMM {k : ℕ}
    {f₁ f₂ : (Fin (2 * k + 1) → ZMod 2) → ZMod 2}
    {π₁ π₂ : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2)}
    {h₁ h₂ : (Fin k → ZMod 2) → ZMod 2}
    (hf₁ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₁ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₁ y) + h₁ y)
    (hf₂ : ∀ (x : Fin (k + 1) → ZMod 2) (y : Fin k → ZMod 2),
      f₂ (fun i ↦ Fin.addCases x y (i.cast (by omega : 2 * k + 1 = (k + 1) + k))) =
        dotProduct x (π₂ y) + h₂ y)
    (hbent : IsBent (concat2 f₁ f₂)) :
    InCompletedMM (concat2 f₁ f₂) := by
  by_contra hnot
  have hcond := (not_inCompletedMM_concat2_odd_iff hbent).mp hnot
  exact hcond.1 ⟨canonicalHalfSubspace k,
    isMSubspace_canonicalHalfSubspace_of_halfMM hf₁,
    isMSubspace_canonicalHalfSubspace_of_halfMM hf₂,
    finrank_canonicalHalfSubspace k⟩

/-- Direct form of `inCompletedMM_concat2_of_isBent_of_halfMM` for `halfMMFun`. -/
theorem inCompletedMM_concat2_halfMMFun_of_isBent {k : ℕ}
    (π₁ π₂ : (Fin k → ZMod 2) → (Fin (k + 1) → ZMod 2))
    (h₁ h₂ : (Fin k → ZMod 2) → ZMod 2)
    (hbent : IsBent (concat2 (halfMMFun π₁ h₁) (halfMMFun π₂ h₂))) :
    InCompletedMM (concat2 (halfMMFun π₁ h₁) (halfMMFun π₂ h₂)) :=
  inCompletedMM_concat2_of_isBent_of_halfMM
    (halfMMFun_addCases π₁ h₁) (halfMMFun_addCases π₂ h₂) hbent

end HalfMMConcat2

end Papers.arxiv_2404_16220
