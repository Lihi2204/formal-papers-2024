module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MvPolynomial

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Topological Genericity and Polynomial Nonvanishing

Topological genericity definitions and multivariate polynomial nonvanishing lemmas for
*Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Topological genericity (`\label{subsec:conventions}`)**: open dense subsets (`IsGeneric`),
   generic conditions (`IsGenericCond`), finite intersections, product and coordinate-tuple
   pullbacks, and homeomorphism invariance.
2. **Polynomial nonvanishing (`\label{subsec:conventions}`)**: nonvanishing loci of nonzero
   multivariate polynomials in real coordinates on finite-dimensional real normed spaces, and
   ready-to-use genericity criteria for nonzero linear maps, Hermitian/symmetric quadratic forms,
   bilinear inner products, and distinct norms on finite-dimensional `ℝ`/`ℂ` inner product spaces.

## Main declarations

- Genericity: `Papers.arxiv_2411_17434.IsGeneric`, `Papers.arxiv_2411_17434.IsGenericCond`,
  `Papers.arxiv_2411_17434.isGeneric_biInter_finset`,
  `Papers.arxiv_2411_17434.isGeneric_iInter`,
  `Papers.arxiv_2411_17434.isGenericCond_forall_finite`,
  `Papers.arxiv_2411_17434.isGeneric_preimage_homeomorph`,
  `Papers.arxiv_2411_17434.isGenericCond_comp_homeomorph`.
- Polynomial & normed-space genericity:
  `Papers.arxiv_2411_17434.isGeneric_mvPolynomial_eval_ne_zero`,
  `Papers.arxiv_2411_17434.isGeneric_of_mvPolynomial_exists_ne_zero`,
  `Papers.arxiv_2411_17434.isGeneric_linearMap_ne_zero`,
  `Papers.arxiv_2411_17434.isGeneric_inner_self_ne_zero_complex`,
  `Papers.arxiv_2411_17434.isGeneric_inner_self_ne_zero_real_of_isSymmetric`,
  `Papers.arxiv_2411_17434.isGeneric_inner_self_ne_zero_of_I_ne_zero`,
  `Papers.arxiv_2411_17434.isGeneric_inner_self_ne_zero_of_I_eq_zero`,
  `Papers.arxiv_2411_17434.isGeneric_inner_prod_ne_zero`,
  `Papers.arxiv_2411_17434.isGeneric_norm_ne_norm`.

## Source correspondence

- Section 1.2 (`\label{subsec:conventions}`): `IsGeneric`, `IsGenericCond`,
  `isGeneric_biInter_finset`, `isGeneric_iInter`, `isGeneric_mvPolynomial_eval_ne_zero`.
- Section 2 (`\label{Gram-graph-characterization}`, `\label{thm.generic gram graph}`):
  `isGeneric_inner_self_ne_zero_of_I_ne_zero`, `isGeneric_inner_self_ne_zero_of_I_eq_zero`.
- Section 3.1 (`\label{lem:pairing}`): `isGeneric_inner_prod_ne_zero`, `isGeneric_norm_ne_norm`.
-/

@[expose] public section

open Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Topological Genericity -/

section TopologicalGenericity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `U` of a topological space `X` is *generic* if it is open and dense in `X`. -/
def IsGeneric (U : Set X) : Prop :=
  IsOpen U ∧ Dense U

theorem isGeneric_def (U : Set X) : IsGeneric U = (IsOpen U ∧ Dense U) := rfl

@[grind =]
theorem isGeneric_iff {U : Set X} : IsGeneric U ↔ IsOpen U ∧ Dense U := Iff.rfl

/-- Every generic set is open. -/
theorem IsGeneric.isOpen {U : Set X} (hU : IsGeneric U) : IsOpen U := hU.1

/-- Every generic set is dense. -/
theorem IsGeneric.dense {U : Set X} (hU : IsGeneric U) : Dense U := hU.2

/-- On a nonempty topological space, every generic subset is nonempty. -/
theorem IsGeneric.nonempty [Nonempty X] {U : Set X} (hU : IsGeneric U) : U.Nonempty :=
  hU.dense.nonempty

/-- The whole space `Set.univ` is generic. -/
@[simp]
theorem isGeneric_univ : IsGeneric (Set.univ : Set X) := ⟨isOpen_univ, dense_univ⟩

/-- An open superset of a generic set is generic. -/
theorem IsGeneric.mono_isOpen {U V : Set X} (hU : IsGeneric U) (hUV : U ⊆ V) (hV : IsOpen V) :
    IsGeneric V :=
  ⟨hV, hU.dense.mono hUV⟩

/-- The intersection of two generic subsets is generic. -/
theorem IsGeneric.inter {U V : Set X} (hU : IsGeneric U) (hV : IsGeneric V) :
    IsGeneric (U ∩ V) := by
  refine ⟨hU.isOpen.inter hV.isOpen, dense_iff_inter_open.2 fun W hW hWne ↦ ?_⟩
  have hWU : (W ∩ U).Nonempty := dense_iff_inter_open.1 hU.dense W hW hWne
  obtain ⟨x, ⟨hxW, hxU⟩, hxV⟩ :=
    dense_iff_inter_open.1 hV.dense (W ∩ U) (hW.inter hU.isOpen) hWU
  exact ⟨x, hxW, hxU, hxV⟩

/-- Any `Finset`-indexed intersection of generic sets is generic. -/
theorem isGeneric_biInter_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsGeneric (U i)) : IsGeneric (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- Any finite intersection of generic sets is generic. -/
theorem isGeneric_iInter {ι : Sort*} [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsGeneric (U i)) : IsGeneric (⋂ i, U i) := by
  cases nonempty_fintype (PLift ι)
  have hEq : (⋂ i, U i) = ⋂ j ∈ (Finset.univ : Finset (PLift ι)), U j.down := by
    ext x
    simp [PLift.forall]
  rw [hEq]
  exact isGeneric_biInter_finset Finset.univ fun j _ ↦ hU j.down

/-- A predicate `P : X → Prop` is a *generic condition* on `X` if `P` holds on some generic
(open and dense) subset of `X`. -/
def IsGenericCond (P : X → Prop) : Prop :=
  ∃ U : Set X, IsGeneric U ∧ ∀ x ∈ U, P x

theorem isGenericCond_def (P : X → Prop) :
    IsGenericCond P = (∃ U : Set X, IsGeneric U ∧ ∀ x ∈ U, P x) := rfl

/-- Membership in a generic subset is a generic condition. -/
theorem IsGeneric.isGenericCond {U : Set X} (hU : IsGeneric U) :
    IsGenericCond (fun x ↦ x ∈ U) :=
  ⟨U, hU, fun _ hx ↦ hx⟩

/-- The identically true predicate is a generic condition. -/
@[simp]
theorem isGenericCond_true : IsGenericCond (fun _ : X ↦ True) :=
  ⟨Set.univ, isGeneric_univ, fun _ _ ↦ trivial⟩

/-- On a nonempty space, every generic condition has at least one witness. -/
theorem IsGenericCond.exists_mem [Nonempty X] {P : X → Prop} (hP : IsGenericCond P) :
    ∃ x : X, P x := by
  obtain ⟨U, hU, hUP⟩ := hP
  obtain ⟨x, hx⟩ := hU.nonempty
  exact ⟨x, hUP x hx⟩

/-- Generic conditions are upward closed under pointwise implication. -/
theorem IsGenericCond.mono {P Q : X → Prop} (hP : IsGenericCond P) (hPQ : ∀ x, P x → Q x) :
    IsGenericCond Q := by
  obtain ⟨U, hU, hUP⟩ := hP
  exact ⟨U, hU, fun x hx ↦ hPQ x (hUP x hx)⟩

/-- The conjunction of two generic conditions is a generic condition. -/
theorem IsGenericCond.and {P Q : X → Prop} (hP : IsGenericCond P) (hQ : IsGenericCond Q) :
    IsGenericCond (fun x ↦ P x ∧ Q x) := by
  obtain ⟨U, hU, hUP⟩ := hP
  obtain ⟨V, hV, hVQ⟩ := hQ
  exact ⟨U ∩ V, hU.inter hV, fun x hx ↦ ⟨hUP x hx.1, hVQ x hx.2⟩⟩

/-- Finite universal quantification preserves generic conditions. -/
theorem isGenericCond_forall_finite {ι : Sort*} [Finite ι] {P : ι → X → Prop}
    (hP : ∀ i, IsGenericCond (P i)) : IsGenericCond (fun x ↦ ∀ i, P i x) := by
  choose U hU hUP using hP
  exact ⟨⋂ i, U i, isGeneric_iInter hU, fun x hx i ↦ hUP i x (Set.mem_iInter.1 hx i)⟩

/-- The product of two generic subsets is generic in the product space. -/
theorem IsGeneric.prod {U : Set X} {V : Set Y} (hU : IsGeneric U) (hV : IsGeneric V) :
    IsGeneric (U ×ˢ V) :=
  ⟨hU.isOpen.prod hV.isOpen, hU.dense.prod hV.dense⟩

/-- Combining generic conditions on `X` and `Y` yields a generic condition on `X × Y`. -/
theorem IsGenericCond.prod {P : X → Prop} {Q : Y → Prop}
    (hP : IsGenericCond P) (hQ : IsGenericCond Q) :
    IsGenericCond (fun p : X × Y ↦ P p.1 ∧ Q p.2) := by
  obtain ⟨U, hU, hUP⟩ := hP
  obtain ⟨V, hV, hVQ⟩ := hQ
  exact ⟨U ×ˢ V, hU.prod hV, fun p hp ↦ ⟨hUP p.1 hp.1, hVQ p.2 hp.2⟩⟩

/-- Pulling back a generic condition along `Prod.fst` yields a generic condition on `X × Y`. -/
theorem IsGenericCond.fst {P : X → Prop} (hP : IsGenericCond P) :
    IsGenericCond (fun p : X × Y ↦ P p.1) :=
  (hP.prod isGenericCond_true).mono fun _ hp ↦ hp.1

/-- Pulling back a generic condition along `Prod.snd` yields a generic condition on `X × Y`. -/
theorem IsGenericCond.snd {Q : Y → Prop} (hQ : IsGenericCond Q) :
    IsGenericCond (fun p : X × Y ↦ Q p.2) :=
  (isGenericCond_true.prod hQ).mono fun _ hp ↦ hp.2

/-- A finite product of generic subsets is generic in `Fin k → X`. -/
theorem IsGeneric.pi {k : ℕ} {U : Fin k → Set X} (hU : ∀ i, IsGeneric (U i)) :
    IsGeneric (Set.univ.pi U) := by
  refine ⟨isOpen_set_pi Set.finite_univ fun i _ ↦ (hU i).isOpen, ?_⟩
  rw [dense_iff_inter_open]
  intro W hW ⟨a, ha⟩
  obtain ⟨I, s, hs, hsW⟩ := isOpen_pi_iff.1 hW a ha
  choose b hb using fun i : Fin k ↦
    dense_iff_inter_open.1 (hU i).dense (if i ∈ I then s i else Set.univ)
      (by by_cases hi : i ∈ I <;> simp [hi, hs i])
      ⟨a i, by by_cases hi : i ∈ I <;> simp [hi, hs i]⟩
  refine ⟨b, hsW fun i hi ↦ ?_, fun i _ ↦ (hb i).2⟩
  have hi' : i ∈ I := Finset.mem_coe.1 hi
  simpa [hi'] using (hb i).1

/-- Coordinatewise generic conditions on `X` lift to a generic condition on `Fin k → X`. -/
theorem IsGenericCond.pi {k : ℕ} {P : Fin k → X → Prop} (hP : ∀ i, IsGenericCond (P i)) :
    IsGenericCond (fun v : Fin k → X ↦ ∀ i, P i (v i)) := by
  choose U hU hUP using hP
  exact ⟨Set.univ.pi U, IsGeneric.pi hU, fun v hv i ↦ hUP i (v i) (hv i trivial)⟩

/-- Pulling back a generic subset along a single coordinate `v ↦ v i` yields a generic subset of
`ι → X`. -/
theorem IsGeneric.preimage_eval {ι : Type*} (i : ι) {U : Set X} (hU : IsGeneric U) :
    IsGeneric {v : ι → X | v i ∈ U} := by
  classical
  refine ⟨hU.isOpen.preimage (continuous_apply i), dense_iff_inter_open.2 fun W hW ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨I, s, hs, hsW⟩ := isOpen_pi_iff.1 hW a ha
  obtain ⟨xi, hxi_s, hxi_U⟩ :=
    dense_iff_inter_open.1 hU.dense (if i ∈ I then s i else Set.univ)
      (by by_cases hi : i ∈ I <;> simp [hi, hs i])
      ⟨a i, by by_cases hi : i ∈ I <;> simp [hi, hs i]⟩
  refine ⟨Function.update a i xi, hsW fun l hl ↦ ?_, by simp [hxi_U]⟩
  by_cases hli : l = i
  · subst hli
    have hl' : l ∈ I := Finset.mem_coe.1 hl
    simpa [hl'] using hxi_s
  · simp [hli, (hs l hl).2]

/-- Pulling back a generic condition along evaluation at `i` yields a generic condition on
`ι → X`. -/
theorem IsGenericCond.comp_eval {ι : Type*} (i : ι) {P : X → Prop} (hP : IsGenericCond P) :
    IsGenericCond (fun v : ι → X ↦ P (v i)) := by
  obtain ⟨U, hU, hUP⟩ := hP
  exact ⟨{v | v i ∈ U}, hU.preimage_eval i, fun v hv ↦ hUP (v i) hv⟩

/-- For distinct indices `i ≠ j`, pulling back a generic subset of `X × X` along `v ↦ (v i, v j)`
yields a generic subset of `ι → X`. -/
theorem IsGeneric.preimage_pair_of_ne {ι : Type*} {i j : ι} (hij : i ≠ j) {W : Set (X × X)}
    (hW : IsGeneric W) : IsGeneric {v : ι → X | (v i, v j) ∈ W} := by
  classical
  have hcont : Continuous (fun v : ι → X ↦ (v i, v j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  refine ⟨hW.isOpen.preimage hcont, dense_iff_inter_open.2 fun O hO ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨I, s, hs, hsO⟩ := isOpen_pi_iff.1 hO a ha
  let Ui : Set X := if i ∈ I then s i else Set.univ
  let Uj : Set X := if j ∈ I then s j else Set.univ
  have hUi_open : IsOpen Ui := by by_cases hi : i ∈ I <;> simp [Ui, hi, hs i]
  have hUj_open : IsOpen Uj := by by_cases hj : j ∈ I <;> simp [Uj, hj, hs j]
  have hai : a i ∈ Ui := by by_cases hi : i ∈ I <;> simp [Ui, hi, hs i]
  have haj : a j ∈ Uj := by by_cases hj : j ∈ I <;> simp [Uj, hj, hs j]
  obtain ⟨⟨xi, xj⟩, ⟨hxi, hxj⟩, hW_mem⟩ :=
    dense_iff_inter_open.1 hW.dense (Ui ×ˢ Uj) (hUi_open.prod hUj_open) ⟨(a i, a j), hai, haj⟩
  let b : ι → X := fun l ↦ if l = i then xi else if l = j then xj else a l
  refine ⟨b, hsO fun l hl ↦ ?_, ?_⟩
  · have hl' : l ∈ I := Finset.mem_coe.1 hl
    by_cases hli : l = i
    · subst hli
      simpa [b, Ui, hl'] using hxi
    · by_cases hlj : l = j
      · subst hlj
        simpa [b, hli, Uj, hl'] using hxj
      · simp [b, hli, hlj, (hs l hl).2]
  · simpa [Set.mem_ofPred_eq, b, hij.symm] using hW_mem

/-- For distinct indices `i ≠ j`, pulling back a generic condition on `X × X` along
`v ↦ (v i, v j)` yields a generic condition on `ι → X`. -/
theorem IsGenericCond.comp_pair_of_ne {ι : Type*} {i j : ι} (hij : i ≠ j) {P : X × X → Prop}
    (hP : IsGenericCond P) : IsGenericCond (fun v : ι → X ↦ P (v i, v j)) := by
  obtain ⟨W, hW, hWP⟩ := hP
  exact ⟨{v | (v i, v j) ∈ W}, hW.preimage_pair_of_ne hij, fun v hv ↦ hWP (v i, v j) hv⟩

private lemma dense_preimage_homeomorph (e : X ≃ₜ Y) {U : Set Y} (hU : Dense U) :
    Dense (e ⁻¹' U) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨x, hxW⟩
  obtain ⟨y, hyW, hyU⟩ := dense_iff_inter_open.1 hU (e.symm ⁻¹' W)
    (hW.preimage e.symm.continuous) ⟨e x, by simpa using hxW⟩
  exact ⟨e.symm y, hyW, by simpa using hyU⟩

/-- Preimage under a homeomorphism preserves and reflects genericity. -/
@[simp]
theorem isGeneric_preimage_homeomorph (e : X ≃ₜ Y) {U : Set Y} :
    IsGeneric (e ⁻¹' U) ↔ IsGeneric U := by
  rw [isGeneric_iff, isGeneric_iff, e.isOpen_preimage]
  refine and_congr_right fun _ ↦ ⟨fun hd ↦ ?_, dense_preimage_homeomorph e⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' U) = U := by ext y; simp
  rw [← hpre]
  exact dense_preimage_homeomorph e.symm hd

/-- Precomposition with a homeomorphism preserves and reflects generic conditions. -/
@[simp]
theorem isGenericCond_comp_homeomorph (e : X ≃ₜ Y) {P : Y → Prop} :
    IsGenericCond (fun x ↦ P (e x)) ↔ IsGenericCond P := by
  constructor
  · rintro ⟨U, hU, hUP⟩
    refine ⟨e.symm ⁻¹' U, (isGeneric_preimage_homeomorph e.symm).2 hU, fun y hy ↦ ?_⟩
    simpa using hUP (e.symm y) hy
  · rintro ⟨V, hV, hVP⟩
    exact ⟨e ⁻¹' V, (isGeneric_preimage_homeomorph e).2 hV, fun x hx ↦ hVP (e x) hx⟩

end TopologicalGenericity

/-! ### 2. Polynomial and Normed-Space Genericity -/

section PolynomialGenericity

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed space `E` with finite basis `b : Module.Basis ι ℝ E`, the nonvanishing locus
of any nonzero multivariate polynomial `p` in the `b`-coordinates is generic. -/
theorem isGeneric_mvPolynomial_eval_ne_zero (b : Module.Basis ι ℝ E)
    {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    IsGeneric {x : E | MvPolynomial.eval (b.equivFun x) p ≠ 0} := by
  have hY : IsGeneric {y : ι → ℝ | MvPolynomial.eval y p ≠ 0} :=
    ⟨isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval p),
      MvPolynomial.dense_setOf_eval_ne_zero p hp⟩
  have heq : {x : E | MvPolynomial.eval (b.equivFun x) p ≠ 0} =
      b.equivFunL.toHomeomorph ⁻¹' {y : ι → ℝ | MvPolynomial.eval y p ≠ 0} := rfl
  rw [heq]
  exact (isGeneric_preimage_homeomorph b.equivFunL.toHomeomorph).2 hY

/-- If `f : E → ℝ` is represented in the coordinates of a finite basis `b` of a real normed space
`E` by some multivariate polynomial and `f x₀ ≠ 0` at a single point `x₀`, then
`{x : E | f x ≠ 0}` is generic. -/
theorem isGeneric_of_mvPolynomial_exists_ne_zero (b : Module.Basis ι ℝ E) {f : E → ℝ}
    (hpoly : ∃ p : MvPolynomial ι ℝ, ∀ x : E, f x = MvPolynomial.eval (b.equivFun x) p)
    (hne : ∃ x₀ : E, f x₀ ≠ 0) : IsGeneric {x : E | f x ≠ 0} := by
  obtain ⟨p, hp⟩ := hpoly
  obtain ⟨x₀, hx₀⟩ := hne
  have hp_ne : p ≠ 0 := by rintro rfl; simp [hp x₀] at hx₀
  have hset : {x : E | f x ≠ 0} = {x : E | MvPolynomial.eval (b.equivFun x) p ≠ 0} := by
    ext x; simp [hp x]
  rw [hset]
  exact isGeneric_mvPolynomial_eval_ne_zero b hp_ne

private lemma exists_mvPolynomial_of_real_bilinear_fun (b : Module.Basis ι ℝ E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ∃ p : MvPolynomial ι ℝ, ∀ x : E, B x x = MvPolynomial.eval (b.equivFun x) p := by
  cases nonempty_fintype ι
  refine ⟨∑ i : ι, ∑ j : ι,
      MvPolynomial.C (B (b i) (b j)) * MvPolynomial.X i * MvPolynomial.X j, fun x ↦ ?_⟩
  conv_lhs => rw [← b.sum_equivFun x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma isGeneric_rclike_quad_ne_zero {𝕜 : Type*}
    [FiniteDimensional ℝ E] [RCLike 𝕜] (f : E → E → 𝕜)
    (hadd_l : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul_l : ∀ (r : ℝ) x y, f (r • x) y = conj (r : 𝕜) * f x y ∨ f (r • x) y = (r : 𝕜) * f x y)
    (hadd_r : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul_r : ∀ x (r : ℝ) y, f x (r • y) = (r : 𝕜) * f x y)
    (hne : ∃ x₀ : E, f x₀ x₀ ≠ 0) : IsGeneric {x : E | f x x ≠ 0} := by
  have hsmul_re_l : ∀ (r : ℝ) x y, RCLike.re (f (r • x) y) = r * RCLike.re (f x y) := by
    intro r x y
    rcases hsmul_l r x y with h | h <;> simp [h]
  have hsmul_im_l : ∀ (r : ℝ) x y, RCLike.im (f (r • x) y) = r * RCLike.im (f x y) := by
    intro r x y
    rcases hsmul_l r x y with h | h <;> simp [h]
  let Bre : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ RCLike.re (f x y)
          map_add' := fun y₁ y₂ ↦ by simp [hadd_r]
          map_smul' := fun r y ↦ by simp [hsmul_r] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [hadd_l]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [hsmul_re_l] }
  let Bim : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ RCLike.im (f x y)
          map_add' := fun y₁ y₂ ↦ by simp [hadd_r]
          map_smul' := fun r y ↦ by simp [hsmul_r] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [hadd_l]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp [hsmul_im_l] }
  let b := Module.finBasis ℝ E
  obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_of_real_bilinear_fun b Bre
  obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_of_real_bilinear_fun b Bim
  let g : E → ℝ := fun x ↦ (RCLike.re (f x x)) ^ 2 + (RCLike.im (f x x)) ^ 2
  have hg_iff : ∀ x : E, g x ≠ 0 ↔ f x x ≠ 0 := by
    intro x
    have hnorm : g x = ‖f x x‖ ^ 2 := by
      simpa [g, sq] using (RCLike.norm_sq_eq_def_ax (f x x)).symm
    rw [hnorm, ne_eq, sq_eq_zero_iff, norm_eq_zero]
  obtain ⟨x₀, hx₀⟩ := hne
  have hgen : IsGeneric {x : E | g x ≠ 0} :=
    isGeneric_of_mvPolynomial_exists_ne_zero b
      ⟨p₁ ^ 2 + p₂ ^ 2, fun x ↦ by
        rw [MvPolynomial.eval_add, MvPolynomial.eval_pow, MvPolynomial.eval_pow,
          ← hp₁ x, ← hp₂ x]
        rfl⟩
      ⟨x₀, (hg_iff x₀).2 hx₀⟩
  convert hgen using 1
  ext x
  exact (hg_iff x).symm

end PolynomialGenericity

section NormedLinearGenericity

/-- For any nonzero linear map `T : V →ₗ[𝕜] W` out of a finite-dimensional `𝕜`-normed space `V`
(`𝕜 ∈ {ℝ, ℂ}`), the set `{x : V | T x ≠ 0}` is generic. -/
theorem isGeneric_linearMap_ne_zero {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {T : V →ₗ[𝕜] W} (hT : T ≠ 0) :
    IsGeneric {x : V | T x ≠ 0} := by
  have hopen : IsOpen {x : V | T x ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage T.continuous_of_finiteDimensional
  refine ⟨hopen, dense_iff_inter_open.2 fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  by_cases hx : T x ≠ 0
  · exact ⟨x, hxU, hx⟩
  · push Not at hx
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, T v₀ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hT (LinearMap.ext hzero)
    have hcont : Continuous (fun t : ℝ ↦ x + (t : 𝕜) • v₀) := by fun_prop
    have hmem : {t : ℝ | x + (t : 𝕜) • v₀ ∈ U} ∈ 𝓝 (0 : ℝ) :=
      (hU.preimage hcont).mem_nhds (by simpa using hxU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have ht_ne : ((ε / 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
    refine ⟨x + ((ε / 2 : ℝ) : 𝕜) • v₀, hball ht_mem, ?_⟩
    rw [Set.mem_ofPred_eq, map_add, hx, zero_add, map_smul]
    exact smul_ne_zero ht_ne hv₀

/-- For a nonzero `𝕜`-linear endomorphism `T` of a finite-dimensional `𝕜`-inner product space `V`
with `(RCLike.I : 𝕜) ≠ 0` (the complex case), `{x : V | ⟪x, T x⟫_𝕜 ≠ 0}` is generic. -/
theorem isGeneric_inner_self_ne_zero_of_I_ne_zero {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (hI : (RCLike.I : 𝕜) ≠ 0) {T : V →ₗ[𝕜] V} (hT : T ≠ 0) :
    IsGeneric {x : V | ⟪x, T x⟫_𝕜 ≠ 0} := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  have him : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  have hconjI : conj (RCLike.I : 𝕜) = -(RCLike.I : 𝕜) := by
    rw [RCLike.conj_eq_re_sub_im, RCLike.I_re, him]
    simp
  have hne : ∃ x₀ : V, ⟪x₀, T x₀⟫_𝕜 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpol : ∀ u v : V, ⟪u, T v⟫_𝕜 + ⟪v, T u⟫_𝕜 = 0 := by
      intro u v
      have h := hall (u + v)
      rw [inner_add_left, map_add, inner_add_right, inner_add_right, hall u, hall v] at h
      simpa [add_assoc, add_left_comm, add_comm] using h
    have hzero_ip : ∀ u v : V, ⟪v, T u⟫_𝕜 = 0 := by
      intro u v
      have h1 := hpol u v
      have h2 := hpol ((RCLike.I : 𝕜) • u) v
      rw [inner_smul_left, hconjI, map_smul, inner_smul_right] at h2
      have h3 : (RCLike.I : 𝕜) * (⟪u, T v⟫_𝕜 + ⟪v, T u⟫_𝕜) +
          (-(RCLike.I : 𝕜) * ⟪u, T v⟫_𝕜 + (RCLike.I : 𝕜) * ⟪v, T u⟫_𝕜) = 0 := by
        rw [h1, h2]
        ring
      have h4 : (2 : 𝕜) * (RCLike.I : 𝕜) * ⟪v, T u⟫_𝕜 = 0 := by
        calc
          (2 : 𝕜) * (RCLike.I : 𝕜) * ⟪v, T u⟫_𝕜
            = (RCLike.I : 𝕜) * (⟪u, T v⟫_𝕜 + ⟪v, T u⟫_𝕜) +
                (-(RCLike.I : 𝕜) * ⟪u, T v⟫_𝕜 + (RCLike.I : 𝕜) * ⟪v, T u⟫_𝕜) := by ring
          _ = 0 := h3
      rcases mul_eq_zero.1 h4 with h2I | hvu
      · rcases mul_eq_zero.1 h2I with h2_0 | hI_0
        · exact absurd h2_0 two_ne_zero
        · exact absurd hI_0 hI
      · exact hvu
    apply hT
    ext u
    exact inner_self_eq_zero.1 (hzero_ip u (T u))
  exact isGeneric_rclike_quad_ne_zero (fun u w : V ↦ ⟪u, T w⟫_𝕜)
    (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun r u w ↦ Or.inl (by change ⟪(r : 𝕜) • u, T w⟫_𝕜 = _; rw [inner_smul_left]))
    (fun _ w₁ w₂ ↦ by rw [map_add, inner_add_right])
    (fun u r w ↦ by
      change ⟪u, T ((r : 𝕜) • w)⟫_𝕜 = (r : 𝕜) * ⟪u, T w⟫_𝕜
      rw [map_smul, inner_smul_right])
    hne

/-- For a nonzero symmetric `𝕜`-linear endomorphism `T` of a finite-dimensional `𝕜`-inner product
space `V` with `(RCLike.I : 𝕜) = 0` (the real case), `{x : V | ⟪x, T x⟫_𝕜 ≠ 0}` is generic. -/
theorem isGeneric_inner_self_ne_zero_of_I_eq_zero {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (hI : (RCLike.I : 𝕜) = 0) {T : V →ₗ[𝕜] V}
    (hTsym : ∀ u v : V, ⟪T u, v⟫_𝕜 = ⟪u, T v⟫_𝕜) (hT : T ≠ 0) :
    IsGeneric {x : V | ⟪x, T x⟫_𝕜 ≠ 0} := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  have hconj : ∀ z : 𝕜, conj z = z := by
    intro z
    rw [RCLike.conj_eq_re_sub_im]
    have hz : z = (RCLike.re z : 𝕜) := by
      simpa [hI] using (RCLike.re_add_im z).symm
    conv_rhs => rw [hz]
    simp [hI]
  have hne : ∃ x₀ : V, ⟪x₀, T x₀⟫_𝕜 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero_ip : ∀ u v : V, ⟪u, T v⟫_𝕜 = 0 := by
      intro u v
      have h := hall (u + v)
      rw [inner_add_left, map_add, inner_add_right, inner_add_right, hall u, hall v] at h
      have hsym : ⟪v, T u⟫_𝕜 = ⟪u, T v⟫_𝕜 := by
        rw [← inner_conj_symm, hconj, hTsym]
      rw [hsym] at h
      have h2 : (2 : 𝕜) * ⟪u, T v⟫_𝕜 = 0 := by
        calc
          (2 : 𝕜) * ⟪u, T v⟫_𝕜 = 0 + ⟪u, T v⟫_𝕜 + (⟪u, T v⟫_𝕜 + 0) := by ring
          _ = 0 := h
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    apply hT
    ext u
    exact inner_self_eq_zero.1 (hzero_ip (T u) u)
  exact isGeneric_rclike_quad_ne_zero (fun u w : V ↦ ⟪u, T w⟫_𝕜)
    (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun r u w ↦ Or.inl (by change ⟪(r : 𝕜) • u, T w⟫_𝕜 = _; rw [inner_smul_left]))
    (fun _ w₁ w₂ ↦ by rw [map_add, inner_add_right])
    (fun u r w ↦ by
      change ⟪u, T ((r : 𝕜) • w)⟫_𝕜 = (r : 𝕜) * ⟪u, T w⟫_𝕜
      rw [map_smul, inner_smul_right])
    hne

/-- For a nonzero `ℂ`-linear endomorphism `T` of a finite-dimensional complex inner product space
`Vc`, `{x : Vc | ⟪x, T x⟫_ℂ ≠ 0}` is generic. -/
theorem isGeneric_inner_self_ne_zero_complex {Vc : Type*} [NormedAddCommGroup Vc]
    [InnerProductSpace ℂ Vc] [FiniteDimensional ℂ Vc] {T : Vc →ₗ[ℂ] Vc} (hT : T ≠ 0) :
    IsGeneric {x : Vc | ⟪x, T x⟫_ℂ ≠ 0} :=
  isGeneric_inner_self_ne_zero_of_I_ne_zero Complex.I_ne_zero hT

/-- For a nonzero symmetric `ℝ`-linear endomorphism `T` of a finite-dimensional real inner product
space `Vr`, `{x : Vr | ⟪x, T x⟫_ℝ ≠ 0}` is generic. -/
theorem isGeneric_inner_self_ne_zero_real_of_isSymmetric {Vr : Type*} [NormedAddCommGroup Vr]
    [InnerProductSpace ℝ Vr] [FiniteDimensional ℝ Vr] {T : Vr →ₗ[ℝ] Vr}
    (hTsym : T.IsSymmetric) (hT : T ≠ 0) : IsGeneric {x : Vr | ⟪x, T x⟫_ℝ ≠ 0} :=
  isGeneric_inner_self_ne_zero_of_I_eq_zero rfl hTsym hT

/-- For a nonzero `𝕜`-linear endomorphism `T` of a finite-dimensional `𝕜`-inner product space `V`
(`𝕜 ∈ {ℝ, ℂ}`), `{p : V × V | ⟪p.1, T p.2⟫_𝕜 ≠ 0}` is generic. -/
theorem isGeneric_inner_prod_ne_zero {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] {T : V →ₗ[𝕜] V} (hT : T ≠ 0) :
    IsGeneric {p : V × V | ⟪p.1, T p.2⟫_𝕜 ≠ 0} := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, T w₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hT (LinearMap.ext hzero)
  exact isGeneric_rclike_quad_ne_zero (fun p q : V × V ↦ ⟪p.1, T q.2⟫_𝕜)
    (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun r p q ↦ Or.inl (by change ⟪(r : 𝕜) • p.1, T q.2⟫_𝕜 = _; rw [inner_smul_left]))
    (fun _ q₁ q₂ ↦ by rw [Prod.snd_add, map_add, inner_add_right])
    (fun p r q ↦ by
      change ⟪p.1, T ((r : 𝕜) • q.2)⟫_𝕜 = (r : 𝕜) * ⟪p.1, T q.2⟫_𝕜
      rw [map_smul, inner_smul_right])
    ⟨(T w₀, w₀), inner_self_ne_zero.2 hw₀⟩

/-- On a nontrivial finite-dimensional `𝕜`-inner product space `V` (`𝕜 ∈ {ℝ, ℂ}`),
`{p : V × V | ‖p.1‖ ≠ ‖p.2‖}` is generic. -/
theorem isGeneric_norm_ne_norm {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [Nontrivial V] :
    IsGeneric {p : V × V | ‖p.1‖ ≠ ‖p.2‖} := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  let f : (V × V) → (V × V) → ℝ :=
    fun p q ↦ RCLike.re ⟪p.1, q.1⟫_𝕜 - RCLike.re ⟪p.2, q.2⟫_𝕜
  have hiff : ∀ p : V × V, f p p ≠ 0 ↔ ‖p.1‖ ≠ ‖p.2‖ := by
    intro p
    have hdiag : f p p = ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
      simp [f, inner_self_eq_norm_sq_to_K]
    rw [hdiag, sub_ne_zero]
    exact ⟨fun h heq ↦ h (by rw [heq]), fun h hsq ↦
      h ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)⟩
  have hgen : IsGeneric {p : V × V | f p p ≠ 0} :=
    isGeneric_rclike_quad_ne_zero (𝕜 := ℝ) f
      (fun p₁ p₂ q ↦ by simp only [f, Prod.fst_add, Prod.snd_add, inner_add_left, map_add]; ring)
      (fun r p q ↦ Or.inr <| by
        change RCLike.re ⟪(r : 𝕜) • p.1, q.1⟫_𝕜 - RCLike.re ⟪(r : 𝕜) • p.2, q.2⟫_𝕜 =
          r * (RCLike.re ⟪p.1, q.1⟫_𝕜 - RCLike.re ⟪p.2, q.2⟫_𝕜)
        simp only [inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re, RCLike.ofReal_re,
          RCLike.ofReal_im, zero_mul, sub_zero]
        ring)
      (fun p q₁ q₂ ↦ by simp only [f, Prod.fst_add, Prod.snd_add, inner_add_right, map_add]; ring)
      (fun p r q ↦ by
        change RCLike.re ⟪p.1, (r : 𝕜) • q.1⟫_𝕜 - RCLike.re ⟪p.2, (r : 𝕜) • q.2⟫_𝕜 =
          r * (RCLike.re ⟪p.1, q.1⟫_𝕜 - RCLike.re ⟪p.2, q.2⟫_𝕜)
        simp only [inner_smul_right, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
          zero_mul, sub_zero]
        ring)
      ⟨(x₀, 0), (hiff (x₀, 0)).2 (by simp [hx₀])⟩
  convert hgen using 1
  ext p
  exact (hiff p).symm

end NormedLinearGenericity

end Papers.arxiv_2411_17434
