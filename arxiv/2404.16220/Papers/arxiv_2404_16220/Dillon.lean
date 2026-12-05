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

public import Papers.arxiv_2404_16220.MaioranaMcFarland
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# $\mathcal{M}$-Subspaces and Dillon's Characterization of $\mathcal{M}^\#$

This module formalizes $\mathcal{M}$-subspaces of Boolean functions over $\mathbb{F}_2^n$, the
dimension upper bound $\dim V \le n / 2$ for $\mathcal{M}$-subspaces of bent functions, Dillon's
characterization $f \in \mathcal{M}^\# \iff \exists V,\ \dim V = n/2 \text{ and } D_a D_b f = 0$
for all $a, b \in V$, and $\mathbb{F}_2$-linear subspace-mapping utilities.

## Main declarations

- `IsMSubspace`, `isMSubspace_span_iff`, `isMSubspace_sup_span_singleton`,
  `isMSubspace_comp_affineEquiv`, `isMSubspace_of_isEAEquiv`: $\mathcal{M}$-subspaces and their
  span and EA-equivalence properties.
- `finrank_le_half_of_isMSubspace`: every $\mathcal{M}$-subspace of a bent function on
  $\mathbb{F}_2^n$ has dimension at most $n / 2$.
- `inCompletedMM_iff_exists_isMSubspace`, `inCompletedMM_iff_isBent_and_exists_isMSubspace`:
  Dillon's theorem characterizing $\mathcal{M}^\#$.
- `exists_secondDeriv_ne_zero_of_isBent`, `exists_linearEquiv_map_eq`,
  `exists_linearEquiv_pair_mem`: linear-algebraic tools for $\mathcal{M}$-subspace placement.

## Source correspondence

Section 1 (`\label{sec:pre}`, Dillon's characterization and $\mathcal{M}$-subspace definition)
of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16220

section MSubspacesAndDillon

variable {n : ℕ}

/-- A vector subspace $V \subseteq \mathbb{F}_2^n$ is an *$\mathcal{M}$-subspace* of $f$ if
$D_a D_b f = 0$ for all $a, b \in V$. -/
def IsMSubspace (f : (Fin n → ZMod 2) → ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, secondDeriv a b f = 0

/-- Definitional unfolding of `IsMSubspace`. -/
lemma isMSubspace_def (f : (Fin n → ZMod 2) → ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace f V = ∀ a ∈ V, ∀ b ∈ V, secondDeriv a b f = 0 :=
  rfl

/-- Logical equivalence for `IsMSubspace`. -/
@[grind =]
lemma isMSubspace_iff {f : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    IsMSubspace f V ↔ ∀ a ∈ V, ∀ b ∈ V, secondDeriv a b f = 0 :=
  Iff.rfl

lemma isMSubspace_of_le {f : (Fin n → ZMod 2) → ZMod 2}
    {U V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hUV : U ≤ V) (hV : IsMSubspace f V) :
    IsMSubspace f U :=
  fun a ha b hb ↦ hV a (hUV ha) b (hUV hb)

@[simp]
lemma isMSubspace_add_const (f : (Fin n → ZMod 2) → ZMod 2) (c : ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace (fun x ↦ f x + c) V ↔ IsMSubspace f V := by
  simp [isMSubspace_iff]

@[simp]
lemma isMSubspace_add_affine (f : (Fin n → ZMod 2) → ZMod 2)
    (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace (fun x ↦ f x + l x) V ↔ IsMSubspace f V := by
  simp only [isMSubspace_iff]
  have hsec : ∀ a b : Fin n → ZMod 2,
      secondDeriv a b (fun x ↦ f x + l x) = secondDeriv a b f := by
    intro a b
    ext x
    have hl := congrFun (secondDeriv_affineMap l a b) x
    simp only [secondDeriv_apply, Pi.zero_apply] at hl ⊢
    linear_combination hl
  simp_rw [hsec]

/-- Checking `IsMSubspace f (Submodule.span (ZMod 2) S)` reduces to pairs in `S`. -/
theorem isMSubspace_span_iff (f : (Fin n → ZMod 2) → ZMod 2) (S : Set (Fin n → ZMod 2)) :
    IsMSubspace f (Submodule.span (ZMod 2) S) ↔
      ∀ a ∈ S, ∀ b ∈ S, secondDeriv a b f = 0 := by
  refine ⟨fun h a ha b hb ↦ h a (Submodule.subset_span ha) b (Submodule.subset_span hb),
    fun h a ha b hb ↦ ?_⟩
  have hleft : ∀ x ∈ Submodule.span (ZMod 2) S, ∀ y ∈ S, secondDeriv x y f = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun y hy ↦ h x hx y hy
    | zero => intro y _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      exact secondDeriv_add_left_of_eq_zero (ih₁ y hy) (ih₂ y hy)
    | smul c x _ ih =>
      intro y hy
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul]
        simp
      · rw [one_smul]
        exact ih y hy
  induction hb using Submodule.span_induction with
  | mem y hy => exact hleft a ha y hy
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ => exact secondDeriv_add_right_of_eq_zero ih₁ ih₂
  | smul c y _ ih =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]
      simp
    · rw [one_smul]
      exact ih

/-- Adjoining a vector `a` to an $\mathcal{M}$-subspace `V` yields an $\mathcal{M}$-subspace
`V ⊔ Submodule.span (ZMod 2) {a}` whenever $D_a D_v f = 0$ for all $v \in V$. -/
theorem isMSubspace_sup_span_singleton {f : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hV : IsMSubspace f V)
    {a : Fin n → ZMod 2} (ha : ∀ v ∈ V, secondDeriv a v f = 0) :
    IsMSubspace f (V ⊔ Submodule.span (ZMod 2) {a}) := by
  have hspan : V ⊔ Submodule.span (ZMod 2) {a} =
      Submodule.span (ZMod 2) (insert a (V : Set (Fin n → ZMod 2))) := by
    rw [Submodule.span_insert, sup_comm]
    simp
  rw [hspan, isMSubspace_span_iff]
  rintro u (rfl | hu) w (rfl | hw)
  · simp
  · exact ha w hw
  · rw [secondDeriv_comm]
    exact ha u hu
  · exact hV u hu w hw

/-- Transport of $\mathcal{M}$-subspaces under an affine equivalence $A$. -/
theorem isMSubspace_comp_affineEquiv (f : (Fin n → ZMod 2) → ZMod 2)
    (A : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace (fun x ↦ f (A x)) V ↔
      IsMSubspace f (V.map A.linear.toLinearMap) := by
  have hsec : ∀ a b x : Fin n → ZMod 2,
      secondDeriv a b (fun z ↦ f (A z)) x =
        secondDeriv (A.linear a) (A.linear b) f (A x) := by
    intro a b x
    simp only [secondDeriv_apply]
    have h1 : A (x + b) = A x + A.linear b := by
      simpa [vadd_eq_add, add_comm] using A.map_vadd x b
    have h2 : A (x + a) = A x + A.linear a := by
      simpa [vadd_eq_add, add_comm] using A.map_vadd x a
    have h3 : A (x + a + b) = A x + A.linear a + A.linear b := by
      have ha : A (x + a + b) = A (x + a) + A.linear b := by
        simpa [vadd_eq_add, add_comm] using A.map_vadd (x + a) b
      rw [ha, h2]
    rw [h1, h2, h3]
  constructor
  · intro hV u hu w hw
    rcases Submodule.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases Submodule.mem_map.mp hw with ⟨b, hb, rfl⟩
    ext y
    have h := congrFun (hV a ha b hb) (A.symm y)
    rw [hsec, AffineEquiv.apply_symm_apply] at h
    exact h
  · intro hV a ha b hb
    ext x
    have h := congrFun (hV (A.linear a) (Submodule.mem_map_of_mem ha)
      (A.linear b) (Submodule.mem_map_of_mem hb)) (A x)
    rw [← hsec] at h
    exact h

/-- Transport of $\mathcal{M}$-subspaces under a linear equivalence $A$. -/
theorem isMSubspace_comp_linearEquiv (f : (Fin n → ZMod 2) → ZMod 2)
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace (fun x ↦ f (A x)) V ↔
      IsMSubspace f (V.map A.toLinearMap) :=
  isMSubspace_comp_affineEquiv f A.toAffineEquiv V

/-- Transport of $\mathcal{M}$-subspaces under extended-affine equivalence. -/
theorem isMSubspace_of_isEAEquiv {f f' : (Fin n → ZMod 2) → ZMod 2}
    (A : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2)
    (hfl : ∀ x : Fin n → ZMod 2, f (A x) + l x = f' x)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace f' V ↔ IsMSubspace f (V.map A.linear.toLinearMap) := by
  have hfun : f' = fun x ↦ f (A x) + l x := funext fun x ↦ (hfl x).symm
  rw [hfun, isMSubspace_add_affine, isMSubspace_comp_affineEquiv]

/-- Existence of a linear equivalence splitting $\mathbb{F}_2^n$ into a subspace $V$ of
dimension $r$ and a complement of dimension $n - r$. -/
private lemma exists_linearEquiv_prod_of_subspace
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ Φ : ((Fin (Module.finrank (ZMod 2) V) → ZMod 2) ×
        (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2)) ≃ₗ[ZMod 2]
        (Fin n → ZMod 2),
      (∀ x, Φ (x, 0) ∈ V) ∧ (∀ v ∈ V, ∃ x, Φ (x, 0) = v) := by
  classical
  set r := Module.finrank (ZMod 2) V
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl (K := ZMod 2) (V := Fin n → ZMod 2) V
  have hdim_sum := Submodule.finrank_add_eq_of_isCompl hVW
  have hdim_tot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n :=
    Module.finrank_fin_fun (ZMod 2)
  have hdimW : Module.finrank (ZMod 2) W = n - r := by omega
  let e₁ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (Fin r → ZMod 2) V (by simp [r])
  let e₂ : (Fin (n - r) → ZMod 2) ≃ₗ[ZMod 2] W :=
    LinearEquiv.ofFinrankEq (Fin (n - r) → ZMod 2) W (by simp [hdimW])
  let eProd : (V × W) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    V.prodEquivOfIsCompl W hVW
  let Φ : ((Fin r → ZMod 2) × (Fin (n - r) → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (LinearEquiv.prodCongr e₁ e₂).trans eProd
  refine ⟨Φ, fun x ↦ ?_, fun v hv ↦ ?_⟩
  · change eProd (e₁ x, e₂ 0) ∈ V
    have he2 : (e₂ 0 : W) = 0 := map_zero e₂
    rw [he2]
    have hcoe : (eProd (e₁ x, 0) : Fin n → ZMod 2) = (e₁ x : Fin n → ZMod 2) := by
      simp [eProd, Submodule.coe_prodEquivOfIsCompl']
    rw [hcoe]
    exact (e₁ x).2
  · refine ⟨e₁.symm ⟨v, hv⟩, ?_⟩
    change eProd (e₁ (e₁.symm ⟨v, hv⟩), e₂ 0) = v
    have he2 : (e₂ 0 : W) = 0 := map_zero e₂
    rw [e₁.apply_symm_apply, he2]
    have hcoe : (eProd (⟨v, hv⟩, 0) : Fin n → ZMod 2) = v := by
      simp [eProd, Submodule.coe_prodEquivOfIsCompl']
    exact hcoe

/-- Fiber decomposition for a Boolean function $f$ admitting an $\mathcal{M}$-subspace $V$ of
dimension $r$: under a splitting $\Phi : \mathbb{F}_2^r \times \mathbb{F}_2^{n-r} \xrightarrow{\sim}
\mathbb{F}_2^n$ sending $\mathbb{F}_2^r \times \{0\}$ onto $V$,
$f(\Phi(x, y)) = x \cdot \pi(y) + g(y)$. -/
private lemma exists_mm_decomp_of_isMSubspace {f : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hV : IsMSubspace f V) :
    ∃ (Φ : ((Fin (Module.finrank (ZMod 2) V) → ZMod 2) ×
        (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2)) ≃ₗ[ZMod 2]
        (Fin n → ZMod 2))
      (π : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) →
        (Fin (Module.finrank (ZMod 2) V) → ZMod 2))
      (g : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) → ZMod 2),
      (∀ x, Φ (x, 0) ∈ V) ∧
      (∀ v ∈ V, ∃ x, Φ (x, 0) = v) ∧
      (∀ x y, f (Φ (x, y)) = dotProduct x (π y) + g y) := by
  obtain ⟨Φ, hmem, hsurj⟩ := exists_linearEquiv_prod_of_subspace V
  let g : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) → ZMod 2 :=
    fun y ↦ f (Φ (0, y))
  let L : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) →
      (Fin (Module.finrank (ZMod 2) V) → ZMod 2) → ZMod 2 :=
    fun y x ↦ f (Φ (x, y)) + g y
  have hL_add : ∀ y x₁ x₂, L y (x₁ + x₂) = L y x₁ + L y x₂ := by
    intro y x₁ x₂
    have hsec := congrFun (hV (Φ (x₁, 0)) (hmem x₁) (Φ (x₂, 0)) (hmem x₂)) (Φ (0, y))
    simp only [secondDeriv_apply, Pi.zero_apply] at hsec
    have hp1 : Φ (0, y) + Φ (x₂, 0) = Φ (x₂, y) := by
      rw [← map_add]
      simp
    have hp2 : Φ (0, y) + Φ (x₁, 0) = Φ (x₁, y) := by
      rw [← map_add]
      simp
    have hp3 : Φ (x₁, y) + Φ (x₂, 0) = Φ (x₁ + x₂, y) := by
      rw [← map_add]
      simp
    rw [hp1, hp2, hp3] at hsec
    simp only [L, g]
    generalize f (Φ (0, y)) = u at hsec ⊢
    generalize f (Φ (x₂, y)) = v at hsec ⊢
    generalize f (Φ (x₁, y)) = w at hsec ⊢
    generalize f (Φ (x₁ + x₂, y)) = z at hsec ⊢
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one w with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
      revert hsec <;> decide
  let π : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) →
      (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    fun y i ↦ L y (Pi.single i 1)
  have hL_dot : ∀ y x, L y x = dotProduct x (π y) := by
    intro y x
    let lin : (Fin (Module.finrank (ZMod 2) V) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := L y
        map_add' := hL_add y
        map_smul' := fun c z ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · have h0 := hL_add y 0 0
            rw [add_zero] at h0
            rw [zero_smul, RingHom.id_apply, zero_smul]
            generalize L y 0 = u at h0 ⊢
            rcases zmod2_eq_zero_or_one u with rfl | rfl <;> revert h0 <;> decide
          · simp }
    have hx_eq : x = ∑ i, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin_eq : lin x = dotProduct x (π y) := by
      conv_lhs => rw [hx_eq, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, π, lin, LinearMap.coe_mk, AddHom.coe_mk]
    exact hlin_eq
  refine ⟨Φ, π, g, hmem, hsurj, fun x y ↦ ?_⟩
  have hfg : f (Φ (x, y)) = L y x + g y := by
    simp only [L, g]
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [hfg, hL_dot y x]

/-- Surjectivity of $\pi$ in the fiber decomposition of an $\mathcal{M}$-subspace of a bent
function. -/
private lemma surjective_pi_of_isBent_of_isMSubspace {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hV : IsMSubspace f V) :
    ∃ (Φ : ((Fin (Module.finrank (ZMod 2) V) → ZMod 2) ×
        (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2)) ≃ₗ[ZMod 2]
        (Fin n → ZMod 2))
      (π : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) →
        (Fin (Module.finrank (ZMod 2) V) → ZMod 2))
      (g : (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) → ZMod 2),
      (∀ x, Φ (x, 0) ∈ V) ∧
      (∀ v ∈ V, ∃ x, Φ (x, 0) = v) ∧
      (∀ x y, f (Φ (x, y)) = dotProduct x (π y) + g y) ∧
      Function.Surjective π := by
  obtain ⟨Φ, π, g, hmem, hsurj, hdecomp⟩ := exists_mm_decomp_of_isMSubspace hV
  refine ⟨Φ, π, g, hmem, hsurj, hdecomp, fun α ↦ ?_⟩
  let ω : Fin n → ZMod 2 := fun i ↦ dotProduct α (Φ.symm (Pi.single i 1)).1
  have hω_eq : ∀ u : Fin n → ZMod 2, dotProduct ω u = dotProduct α (Φ.symm u).1 := by
    intro u
    let lin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z ↦ dotProduct α (Φ.symm z).1
        map_add' := fun z₁ z₂ ↦ by simp [dotProduct_add]
        map_smul' := fun c z ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
    have hu_eq : u = ∑ i, u i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin_eq : dotProduct ω u = lin u := by
      conv_rhs => rw [hu_eq, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, ω, lin, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hlin_eq
  have hwalsh : walshTransform f ω =
      (2 : ℤ) ^ (Module.finrank (ZMod 2) V) *
        ∑ y ∈ Finset.univ.filter (fun y ↦ π y = α), (-1 : ℤ) ^ (g y).val := by
    rw [walshTransform_def, ← Equiv.sum_comp Φ.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, hdecomp, hω_eq, LinearEquiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ y : Fin (n - Module.finrank (ZMod 2) V) → ZMod 2,
        (∑ x : Fin (Module.finrank (ZMod 2) V) → ZMod 2,
            (-1 : ℤ) ^ (dotProduct x (π y) + g y + dotProduct α x).val) =
          (2 : ℤ) ^ (Module.finrank (ZMod 2) V) *
            if π y = α then (-1 : ℤ) ^ (g y).val else 0 := by
      intro y
      have hdot : ∀ x, dotProduct x (π y) + g y + dotProduct α x =
          g y + dotProduct x (π y + α) := by
        intro x
        rw [dotProduct_add, dotProduct_comm α x]
        ring
      simp_rw [hdot, neg_one_pow_add_zmod2, ← Finset.mul_sum,
        sum_neg_one_pow_dotProduct (π y + α)]
      by_cases hy : π y = α
      · subst hy
        simp [mul_comm]
      · have hne : π y + α ≠ 0 := by
          intro h0
          apply hy
          have := congrArg (· + α) h0
          simpa [add_assoc] using this
        simp [hy, hne]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_filter]
  by_contra hnone
  push Not at hnone
  have hfilt : (Finset.univ.filter (fun y ↦ π y = α)) = ∅ := by
    ext y
    simp [hnone y]
  have hzero : walshTransform f ω = 0 := by
    rw [hwalsh, hfilt, Finset.sum_empty, mul_zero]
  have habs := hf.2 ω
  rw [hzero, abs_zero] at habs
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (n / 2) := by positivity
  omega

/-- Every $\mathcal{M}$-subspace $V$ of a bent function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ has
dimension at most $n / 2$. -/
theorem finrank_le_half_of_isMSubspace {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (hV : IsMSubspace f V) :
    Module.finrank (ZMod 2) V ≤ n / 2 := by
  obtain ⟨_, π, _, _, _, _, hsurj⟩ := surjective_pi_of_isBent_of_isMSubspace hf hV
  have hcard : Fintype.card (Fin (Module.finrank (ZMod 2) V) → ZMod 2) ≤
      Fintype.card (Fin (n - Module.finrank (ZMod 2) V) → ZMod 2) :=
    Fintype.card_le_of_surjective π hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hexp : Module.finrank (ZMod 2) V ≤ n - Module.finrank (ZMod 2) V :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  omega

/-- For $n \ge 2$, every bent function $g : \mathbb{F}_2^n \to \mathbb{F}_2$ has a nonzero
second-order derivative $D_a D_b g \neq 0$. -/
theorem exists_secondDeriv_ne_zero_of_isBent (hn : 2 ≤ n)
    {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g) :
    ∃ a b : Fin n → ZMod 2, secondDeriv a b g ≠ 0 := by
  by_contra hall
  push Not at hall
  have htop : IsMSubspace g (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    fun a _ b _ ↦ hall a b
  have hle := finrank_le_half_of_isMSubspace hg htop
  rw [finrank_top, Module.finrank_fin_fun] at hle
  omega

/-- **Dillon's Theorem**: a bent Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ belongs to
the completed Maiorana–McFarland class $\mathcal{M}^\#$ if and only if $f$ admits an
$(n / 2)$-dimensional $\mathcal{M}$-subspace. -/
theorem inCompletedMM_iff_exists_isMSubspace {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) :
    InCompletedMM f ↔
      ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f V ∧ Module.finrank (ZMod 2) V = n / 2 := by
  constructor
  · rintro ⟨m, rfl, f₀, ⟨π, g, hf₀⟩, ⟨A, l, hfl⟩⟩
    have hm2 : m + m = 2 * m := by ring
    let V₀ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
      { carrier := {w | ∀ j : Fin m, w ((Fin.natAdd m j).cast hm2) = 0}
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun {u₁ u₂} hu₁ hu₂ j ↦ by
          change u₁ ((Fin.natAdd m j).cast hm2) + u₂ ((Fin.natAdd m j).cast hm2) = 0
          rw [hu₁ j, hu₂ j, add_zero]
        smul_mem' := fun c {u} hu j ↦ by
          change c * u ((Fin.natAdd m j).cast hm2) = 0
          rw [hu j, mul_zero] }
    have hV₀_sub : IsMSubspace f₀ V₀ := by
      intro a ha b hb
      ext w
      let splitL : (Fin (2 * m) → ZMod 2) → (Fin m → ZMod 2) :=
        fun u i ↦ u ((Fin.castAdd m i).cast hm2)
      let splitR : (Fin (2 * m) → ZMod 2) → (Fin m → ZMod 2) :=
        fun u j ↦ u ((Fin.natAdd m j).cast hm2)
      have hrec : ∀ (u : Fin (2 * m) → ZMod 2) (x y : Fin m → ZMod 2),
          (∀ i, splitL u i = x i) → (∀ j, splitR u j = y j) →
          f₀ u = dotProduct x (π y) + g y := by
        intro u x y hx hy
        have hu : u = fun i ↦ Fin.addCases x y (i.cast hm2.symm) := by
          ext k
          have hk : (k.cast hm2.symm).cast hm2 = k := by ext; simp
          rw [← hk]
          refine Fin.addCases (m := m) (n := m)
            (fun i ↦ by rw [Fin.addCases_left]; simpa [splitL] using hx i)
            (fun j ↦ by rw [Fin.addCases_right]; simpa [splitR] using hy j) (k.cast hm2.symm)
        rw [hu]
        exact hf₀ x y
      have hrb : ∀ j, splitR (w + b) j = splitR w j := fun j ↦ by
        change w ((Fin.natAdd m j).cast hm2) + b ((Fin.natAdd m j).cast hm2) =
          w ((Fin.natAdd m j).cast hm2)
        rw [hb j, add_zero]
      have hra : ∀ j, splitR (w + a) j = splitR w j := fun j ↦ by
        change w ((Fin.natAdd m j).cast hm2) + a ((Fin.natAdd m j).cast hm2) =
          w ((Fin.natAdd m j).cast hm2)
        rw [ha j, add_zero]
      have hrab : ∀ j, splitR (w + a + b) j = splitR w j := fun j ↦ by
        change w ((Fin.natAdd m j).cast hm2) + a ((Fin.natAdd m j).cast hm2) +
          b ((Fin.natAdd m j).cast hm2) = w ((Fin.natAdd m j).cast hm2)
        rw [ha j, hb j, add_zero, add_zero]
      have hw : f₀ w = dotProduct (splitL w) (π (splitR w)) + g (splitR w) :=
        hrec w (splitL w) (splitR w) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hwb : f₀ (w + b) =
          dotProduct (splitL w + splitL b) (π (splitR w)) + g (splitR w) :=
        hrec (w + b) (splitL w + splitL b) (splitR w) (fun _ ↦ rfl) hrb
      have hwa : f₀ (w + a) =
          dotProduct (splitL w + splitL a) (π (splitR w)) + g (splitR w) :=
        hrec (w + a) (splitL w + splitL a) (splitR w) (fun _ ↦ rfl) hra
      have hwab : f₀ (w + a + b) =
          dotProduct (splitL w + splitL a + splitL b) (π (splitR w)) + g (splitR w) :=
        hrec (w + a + b) (splitL w + splitL a + splitL b) (splitR w) (fun _ ↦ rfl) hrab
      simp only [secondDeriv_apply, Pi.zero_apply]
      rw [hw, hwb, hwa, hwab]
      have hsub : ∀ p q r c : ZMod 2,
          (p + c) + (p + q + c) + (p + r + c) + (p + r + q + c) = 0 := by
        intro p q r c
        fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases c <;> rfl
      rw [add_dotProduct (splitL w + splitL a) (splitL b), add_dotProduct (splitL w) (splitL a),
        add_dotProduct (splitL w) (splitL b)]
      exact hsub _ _ _ _
    have hV₀_dim : Module.finrank (ZMod 2) V₀ = m := by
      let join : (Fin m → ZMod 2) → Fin (2 * m) → ZMod 2 :=
        fun x k ↦ Fin.addCases x 0 (k.cast hm2.symm)
      have hnat : ∀ j : Fin m,
          ((Fin.natAdd m j).cast hm2).cast hm2.symm = Fin.natAdd m j := fun j ↦ by
        ext; simp
      have hcast : ∀ i : Fin m,
          ((Fin.castAdd m i).cast hm2).cast hm2.symm = Fin.castAdd m i := fun i ↦ by
        ext; simp
      have hjoin_mem : ∀ x, join x ∈ V₀ := fun x j ↦ by
        dsimp only [join]
        rw [hnat j, Fin.addCases_right]
        rfl
      let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] V₀ :=
        { toFun := fun x ↦ ⟨join x, hjoin_mem x⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
            ext k
            have hk : (k.cast hm2.symm).cast hm2 = k := by ext; simp
            rw [← hk]
            refine Fin.addCases (m := m) (n := m) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast hm2.symm)
            · change join (x₁ + x₂) ((Fin.castAdd m i).cast hm2) =
                join x₁ ((Fin.castAdd m i).cast hm2) + join x₂ ((Fin.castAdd m i).cast hm2)
              simp only [join, hcast i, Fin.addCases_left, Pi.add_apply]
            · change join (x₁ + x₂) ((Fin.natAdd m j).cast hm2) =
                join x₁ ((Fin.natAdd m j).cast hm2) + join x₂ ((Fin.natAdd m j).cast hm2)
              simp only [join, hnat j, Fin.addCases_right, Pi.zero_apply, add_zero]
          map_smul' := fun c x ↦ Subtype.ext <| by
            ext k
            have hk : (k.cast hm2.symm).cast hm2 = k := by ext; simp
            rw [← hk]
            refine Fin.addCases (m := m) (n := m) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast hm2.symm)
            · change join (c • x) ((Fin.castAdd m i).cast hm2) =
                c * join x ((Fin.castAdd m i).cast hm2)
              simp only [join, hcast i, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
            · change join (c • x) ((Fin.natAdd m j).cast hm2) =
                c * join x ((Fin.natAdd m j).cast hm2)
              simp only [join, hnat j, Fin.addCases_right, Pi.zero_apply, mul_zero]
          invFun := fun v i ↦ v.1 ((Fin.castAdd m i).cast hm2)
          left_inv := fun x ↦ by
            ext i
            change join x ((Fin.castAdd m i).cast hm2) = x i
            simp only [join, hcast i, Fin.addCases_left]
          right_inv := fun v ↦ Subtype.ext <| by
            ext k
            have hk : (k.cast hm2.symm).cast hm2 = k := by ext; simp
            rw [← hk]
            refine Fin.addCases (m := m) (n := m) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast hm2.symm)
            · change join (fun i' ↦ v.1 ((Fin.castAdd m i').cast hm2))
                  ((Fin.castAdd m i).cast hm2) = v.1 ((Fin.castAdd m i).cast hm2)
              simp only [join, hcast i, Fin.addCases_left]
            · change join (fun i' ↦ v.1 ((Fin.castAdd m i').cast hm2))
                  ((Fin.natAdd m j).cast hm2) = v.1 ((Fin.natAdd m j).cast hm2)
              simp only [join, hnat j, Fin.addCases_right, Pi.zero_apply]
              exact (v.2 j).symm }
      rw [e.symm.finrank_eq, Module.finrank_fin_fun]
    let V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
      V₀.map A.linear.toLinearMap
    refine ⟨V, ?_, ?_⟩
    · have hfl' : ∀ x : Fin (2 * m) → ZMod 2, f (A x) + l x = f₀ x := fun x ↦ by
        simpa using hfl x
      exact (isMSubspace_of_isEAEquiv A l hfl' V₀).mp hV₀_sub
    · trans m
      · rw [LinearEquiv.finrank_map_eq A.linear V₀, hV₀_dim]
      · omega
  · rintro ⟨V, hV, hdim⟩
    rcases hf.1 with ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv] at hdim
    obtain ⟨Φ, π, g, _, _, hdecomp, hsurj⟩ := surjective_pi_of_isBent_of_isMSubspace hf hV
    have hnr : m + m - Module.finrank (ZMod 2) V = m := by omega
    let π' : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun y i ↦ π (fun j ↦ y (j.cast hnr)) (i.cast hdim.symm)
    have hπ'_surj : Function.Surjective π' := by
      intro α
      obtain ⟨y, hy⟩ := hsurj (fun i ↦ α (i.cast hdim))
      refine ⟨fun j ↦ y (j.cast hnr.symm), ?_⟩
      ext i
      have hyi := congrFun hy (i.cast hdim.symm)
      simpa [π'] using hyi
    have hπ'_bij : Function.Bijective π' :=
      (Fintype.bijective_iff_surjective_and_card π').mpr ⟨hπ'_surj, rfl⟩
    let π_perm : Equiv.Perm (Fin m → ZMod 2) := Equiv.ofBijective π' hπ'_bij
    let g' : (Fin m → ZMod 2) → ZMod 2 := fun y ↦ g (fun j ↦ y (j.cast hnr))
    have hm_eq : m + m = 2 * m := by ring
    let f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
      fun w ↦ dotProduct (fun i ↦ w ((Fin.castAdd m i).cast hm_eq))
        (π_perm (fun j ↦ w ((Fin.natAdd m j).cast hm_eq))) +
        g' (fun j ↦ w ((Fin.natAdd m j).cast hm_eq))
    have hf₀_mm : IsMaioranaMcFarland f₀ := by
      refine ⟨π_perm, g', fun x y ↦ ?_⟩
      simp only [f₀]
      have hx : (fun i : Fin m ↦
          Fin.addCases x y (((Fin.castAdd m i).cast hm_eq).cast hm_eq.symm)) = x := by
        ext i
        have hi : (((Fin.castAdd m i).cast hm_eq).cast hm_eq.symm) = Fin.castAdd m i := by
          ext; simp
        rw [hi, Fin.addCases_left]
      have hy : (fun j : Fin m ↦
          Fin.addCases x y (((Fin.natAdd m j).cast hm_eq).cast hm_eq.symm)) = y := by
        ext j
        have hj : (((Fin.natAdd m j).cast hm_eq).cast hm_eq.symm) = Fin.natAdd m j := by
          ext; simp
        rw [hj, Fin.addCases_right]
      rw [hx, hy]
    let splitEquiv : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2]
        ((Fin (Module.finrank (ZMod 2) V) → ZMod 2) ×
          (Fin (m + m - Module.finrank (ZMod 2) V) → ZMod 2)) :=
      { toFun := fun w ↦
          (fun i ↦ w ((Fin.castAdd m (i.cast hdim)).cast hm_eq),
           fun j ↦ w ((Fin.natAdd m (j.cast hnr)).cast hm_eq))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p k ↦
          Fin.addCases (fun i ↦ p.1 (i.cast hdim.symm)) (fun j ↦ p.2 (j.cast hnr.symm))
            (k.cast hm_eq.symm)
        left_inv := fun w ↦ by
          ext k
          have hk : (k.cast hm_eq.symm).cast hm_eq = k := by ext; simp
          rw [← hk]
          refine Fin.addCases (m := m) (n := m) (fun i ↦ ?_) (fun j ↦ ?_) (k.cast hm_eq.symm)
          · have hi : ((Fin.castAdd m i).cast hm_eq).cast hm_eq.symm = Fin.castAdd m i := by
              ext; simp
            dsimp only
            rw [hi, Fin.addCases_left]
            rfl
          · have hj : ((Fin.natAdd m j).cast hm_eq).cast hm_eq.symm = Fin.natAdd m j := by
              ext; simp
            dsimp only
            rw [hj, Fin.addCases_right]
            rfl
        right_inv := fun p ↦ by
          rcases p with ⟨x, y⟩
          ext i
          · have hi : ((Fin.castAdd m (i.cast hdim)).cast hm_eq).cast hm_eq.symm =
                Fin.castAdd m (i.cast hdim) := by
              ext; simp
            dsimp only
            rw [hi, Fin.addCases_left]
            simp
          · have hj : ((Fin.natAdd m (i.cast hnr)).cast hm_eq).cast hm_eq.symm =
                Fin.natAdd m (i.cast hnr) := by
              ext; simp
            dsimp only
            rw [hj, Fin.addCases_right]
            simp }
    let recast : (Fin (m + m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
      { toFun := fun u k ↦ u (k.cast hm_eq.symm)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun u i ↦ u (i.cast hm_eq)
        left_inv := fun u ↦ by ext i; simp
        right_inv := fun u ↦ by ext k; simp }
    let Ψ : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
      (splitEquiv.trans Φ).trans recast
    refine ⟨m, hm_eq, f₀, hf₀_mm, Ψ.toAffineEquiv, AffineMap.const (ZMod 2) _ 0, fun w ↦ ?_⟩
    simp only [Ψ, recast, LinearEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, AffineMap.const_apply, add_zero]
    have hcast : ∀ i : Fin (m + m),
        Φ (splitEquiv w) ((i.cast hm_eq).cast hm_eq.symm) = Φ (splitEquiv w) i := fun i ↦ by
      congr 1
    simp_rw [hcast, hdecomp]
    simp only [f₀, splitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      π_perm, Equiv.coe_ofBijective, π', g']
    congr 1
    simp only [dotProduct]
    refine (Fintype.sum_equiv (finCongr hdim.symm)
      (fun i : Fin m ↦ w ((Fin.castAdd m i).cast hm_eq) *
        π (fun j ↦ w ((Fin.natAdd m (j.cast hnr)).cast hm_eq)) (i.cast hdim.symm))
      (fun j : Fin (Module.finrank (ZMod 2) V) ↦
        w ((Fin.castAdd m (j.cast hdim)).cast hm_eq) *
          π (fun k ↦ w ((Fin.natAdd m (k.cast hnr)).cast hm_eq)) j)
      fun i ↦ ?_).symm
    simp

/-- Full characterization of $\mathcal{M}^\#$ without a separate bentness hypothesis. -/
theorem inCompletedMM_iff_isBent_and_exists_isMSubspace (f : (Fin n → ZMod 2) → ZMod 2) :
    InCompletedMM f ↔
      IsBent f ∧ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f V ∧ Module.finrank (ZMod 2) V = n / 2 :=
  ⟨fun h ↦ ⟨h.isBent, (inCompletedMM_iff_exists_isMSubspace h.isBent).mp h⟩,
   fun ⟨hf, hex⟩ ↦ (inCompletedMM_iff_exists_isMSubspace hf).mpr hex⟩

/-- Any two subspaces $W, V \subseteq \mathbb{F}_2^n$ of the same dimension are related by a
linear equivalence $A : \mathbb{F}_2^n \simeq_{\mathbb{F}_2} \mathbb{F}_2^n$ with $A(W) = V$. -/
theorem exists_linearEquiv_map_eq
    (W V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) V) :
    ∃ A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      W.map A.toLinearMap = V := by
  classical
  obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl (K := ZMod 2) (V := Fin n → ZMod 2) W
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl (K := ZMod 2) (V := Fin n → ZMod 2) V
  have h1 := Submodule.finrank_add_eq_of_isCompl hWc
  have h2 := Submodule.finrank_add_eq_of_isCompl hVc
  have hdim_c : Module.finrank (ZMod 2) Wc = Module.finrank (ZMod 2) Vc := by omega
  let e₁ : W ≃ₗ[ZMod 2] V := LinearEquiv.ofFinrankEq W V hdim
  let e₂ : Wc ≃ₗ[ZMod 2] Vc := LinearEquiv.ofFinrankEq Wc Vc hdim_c
  let pW := W.prodEquivOfIsCompl Wc hWc
  let pV := V.prodEquivOfIsCompl Vc hVc
  let A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    pW.symm.trans ((LinearEquiv.prodCongr e₁ e₂).trans pV)
  refine ⟨A, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hproj : pW.symm w = (⟨w, hw⟩, 0) := by
      apply pW.injective
      rw [pW.apply_symm_apply]
      have hcoe : (pW (⟨w, hw⟩, 0) : Fin n → ZMod 2) = w := by
        simp [pW, Submodule.coe_prodEquivOfIsCompl']
      exact hcoe.symm
    change (pV (e₁ (pW.symm w).1, e₂ (pW.symm w).2) : Fin n → ZMod 2) ∈ V
    rw [hproj]
    have he2 : (e₂ 0 : Vc) = 0 := map_zero e₂
    rw [he2]
    have hcoe : (pV (e₁ ⟨w, hw⟩, 0) : Fin n → ZMod 2) = (e₁ ⟨w, hw⟩ : Fin n → ZMod 2) := by
      simp [pV, Submodule.coe_prodEquivOfIsCompl']
    rw [hcoe]
    exact (e₁ ⟨w, hw⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hproj : pW.symm (e₁.symm ⟨y, hy⟩).1 = (e₁.symm ⟨y, hy⟩, 0) := by
      apply pW.injective
      rw [pW.apply_symm_apply]
      have hcoe : (pW (e₁.symm ⟨y, hy⟩, 0) : Fin n → ZMod 2) =
          (e₁.symm ⟨y, hy⟩ : Fin n → ZMod 2) := by
        simp [pW, Submodule.coe_prodEquivOfIsCompl']
      exact hcoe.symm
    change pV (e₁ (pW.symm (e₁.symm ⟨y, hy⟩).1).1, e₂ (pW.symm (e₁.symm ⟨y, hy⟩).1).2) = y
    rw [hproj]
    have he2 : (e₂ 0 : Vc) = 0 := map_zero e₂
    rw [e₁.apply_symm_apply, he2]
    simp [pV, Submodule.coe_prodEquivOfIsCompl']

/-- Given a subspace $V \subseteq \mathbb{F}_2^n$ of dimension $\ge 2$ and arbitrary vectors
$a, b \in \mathbb{F}_2^n$, there exists a linear equivalence $B$ of $\mathbb{F}_2^n$ such that
$B(a) \in V$ and $B(b) \in V$. -/
theorem exists_linearEquiv_pair_mem
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hV : 2 ≤ Module.finrank (ZMod 2) V) (a b : Fin n → ZMod 2) :
    ∃ B : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      B a ∈ V ∧ B b ∈ V := by
  classical
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {a, b}
  have hU_le : Module.finrank (ZMod 2) U ≤ 2 := by
    refine (finrank_span_le_card (R := ZMod 2) ({a, b} : Set (Fin n → ZMod 2))).trans ?_
    calc
      ({a, b} : Set (Fin n → ZMod 2)).toFinset.card
        = ({a, b} : Finset (Fin n → ZMod 2)).card := by simp
      _ ≤ 2 := Finset.card_le_two
  have hW_exists : ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      W ≤ V ∧ Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) U := by
    rcases Nat.lt_trichotomy (Module.finrank (ZMod 2) U) 1 with h0 | h1 | hgt
    · have hu0 : Module.finrank (ZMod 2) U = 0 := by omega
      exact ⟨⊥, bot_le, by simp [hu0]⟩
    · have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV; omega
      obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      refine ⟨Submodule.span (ZMod 2) {v₁},
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁), ?_⟩
      exact (finrank_span_singleton hv₁0).trans h1.symm
    · have hu2 : Module.finrank (ZMod 2) U = 2 := by omega
      have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV; omega
      obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
      have hv₂_ex : ∃ v₂ ∈ V, v₂ ∉ Submodule.span (ZMod 2) {v₁} := by
        by_contra hall
        push Not at hall
        have hle : V ≤ Submodule.span (ZMod 2) {v₁} := hall
        have hdim_le := Submodule.finrank_mono hle
        have hdim1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁}) = 1 :=
          finrank_span_singleton hv₁0
        omega
      rcases hv₂_ex with ⟨v₂, hv₂, hv₂L₁⟩
      have hli : LinearIndependent (ZMod 2) ![v₂, v₁] := by
        rw [linearIndependent_fin2]
        refine ⟨hv₁0, fun c hc ↦ hv₂L₁ ?_⟩
        change c • v₁ = v₂ at hc
        rw [← hc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      refine ⟨Submodule.span (ZMod 2) {v₁, v₂}, Submodule.span_le.mpr ?_, ?_⟩
      · intro x hx
        rcases hx with rfl | rfl <;> assumption
      · have hspan_eq : Submodule.span (ZMod 2) {v₁, v₂} =
            Submodule.span (ZMod 2) (Set.range ![v₂, v₁]) := by
          congr 1
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          tauto
        rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin, hu2]
  obtain ⟨W, hWV, hdimW⟩ := hW_exists
  obtain ⟨B, hBW⟩ := exists_linearEquiv_map_eq U W hdimW.symm
  have haW : B a ∈ W := by
    rw [← hBW]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
  have hbW : B b ∈ W := by
    rw [← hBW]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
  exact ⟨B, hWV haW, hWV hbW⟩

end MSubspacesAndDillon

end Papers.arxiv_2404_16220
