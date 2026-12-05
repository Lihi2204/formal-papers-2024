module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.LinearAlgebra.Matrix.GershgorinComponent
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2410_19161.Preliminaries

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Preorder on Modifiers, Gershgorin Equivalence, Modified Annihilators, and Block Inversion

This module formalizes Section 2.5, the first half of Section 2.6, and Appendix A of Falkowski and
Lidgren (`arXiv:2410.19161v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.19161».ModLe`, `Papers.«arxiv-2410.19161».ModEquiv`,
  `Papers.«arxiv-2410.19161».modLe_iff_exists_conjInvariant`,
  `Papers.«arxiv-2410.19161».limsup_comp_le_of_monotone_rightContinuous`,
  `Papers.«arxiv-2410.19161».modLe_iff_forall_limsup_lt_top`: modifier preorder/equivalence,
  conjugacy-invariant family equivalence, monotone right-continuous `limsup` inequality, and
  pathwise `limsup < ⊤` characterization.
* `Papers.«arxiv-2410.19161».modLe_comp_left`,
  `Papers.«arxiv-2410.19161».modEquiv_comp_left_of_norm_le`,
  `Papers.«arxiv-2410.19161».exists_endomorphism_modEquiv`,
  `Papers.«arxiv-2410.19161».frakSPw_subset_of_modLe`,
  `Papers.«arxiv-2410.19161».frakSCap_and_frakSCup_subset_of_modLe`: composition laws, reduction to
  endomorphisms when `V` is finite-dimensional, and boundedness set inclusions.
* `Papers.«arxiv-2410.19161».hadamardModOfBasis`, `Papers.«arxiv-2410.19161».hadamardStdMod`,
  `Papers.«arxiv-2410.19161».offDiagOnesMatrix`, `Papers.«arxiv-2410.19161».classJ`,
  `Papers.«arxiv-2410.19161».gershgorin_circle_theorem`,
  `Papers.«arxiv-2410.19161».modEquiv_offDiagOnes_id`,
  `Papers.«arxiv-2410.19161».frakSCup_eq_frakSIdCup_of_mem_classJ`,
  `Papers.«arxiv-2410.19161».mem_frakSPw_offDiagOnes_iff`: Hadamard modifiers, Gershgorin
  equivalence `J * - ≃ id`, local infimum invariance, and Appendix A pathwise equivalence.
* `Papers.«arxiv-2410.19161».frakSCMod_mul_unit`,
  `Papers.«arxiv-2410.19161».frakSCMod_subset_frakSCup`,
  `Papers.«arxiv-2410.19161».frakSCModDual_subset_frakSCupModDual`,
  `Papers.«arxiv-2410.19161».BanachModifiedCupUnionConjecture`,
  `Papers.«arxiv-2410.19161».blockLinMap`, `Papers.«arxiv-2410.19161».isUnit_blockLinMap_iff`,
  `Papers.«arxiv-2410.19161».inverse_blockLinMap`, `Papers.«arxiv-2410.19161».isUnit_blockOp_iff`,
  `Papers.«arxiv-2410.19161».inverse_blockOp`,
  `Papers.«arxiv-2410.19161».frakSCMod_offDiagOnes_eq_frakSC`: modified annihilators, conjecture
  predicate, algebraic/`WithLp 2` block Schur inversion, and nilpotent Hadamard annihilator law.

## Source correspondence

* `notation:preorder-relation`, Proposition, `prop:preceq-composition-relations-1`,
  `corollary:finite-dimensional-banach-algebras-only-require-endomorphisms`, Lemma,
  `lemma:right-continuous-monotone-limsup-inequality`, `lemma:preceq-yields-finite-implies-finite`,
  `prop:hadamard-pathwise-inclusions`, `corollary:phi-simeq-psi-implies-same-S`
  (`conjugating-by-singular-operators-v11.tex`, lines 1098–1216).
* Gershgorin's circle theorem, `lemma:J-is-equivalent-to-id`,
  `thm:hadamard-local-infimum-J-theorem`, `prop:hadamard-S_C^H-conjugation`, Proposition,
  `corollary:hadamard-S-vee-contains-union-of-hadamard-SC`, `conjecture:hadamard-general`,
  `lemma:inverse-of-block-map`, `lemma:CZ=0-implies-ZAC-nilpotent`, `prop:J-hadamard-Ann-is-Ann`,
  and `lemma:inf-J-bounded-paths-are-inf-bounded` (lines 1224–1327, 1388–1403, 1834–1852).

## Formalization notes

None in this module (`BanachModifiedCupUnionConjecture` states the open conjecture of Section 2.6
as a `Prop` predicate; see `Refutations.lean` for its status when `dim ker Z ≥ 2`).
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Matrix

/-! ### Section 2.5: A Preorder on Bounded Linear Maps -/

section PreorderDefs

variable {V X Y Z : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Preorder comparison `φ ≼ ψ` on bounded linear modifiers from a normed `ℂ`-algebra `V`. -/
def ModLe (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) : Prop :=
  ∀ a : V, ∃ f : ℝ≥0 → ℝ≥0, Monotone f ∧
    (∀ x₀ : ℝ≥0, ContinuousWithinAt f (Set.Ici x₀) x₀) ∧
    ∀ u : Vˣ, ‖φ (↑u * a * ↑u⁻¹)‖₊ ≤ f ‖ψ (↑u * a * ↑u⁻¹)‖₊

theorem modLe_def (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModLe φ ψ = ∀ a : V, ∃ f : ℝ≥0 → ℝ≥0, Monotone f ∧
      (∀ x₀ : ℝ≥0, ContinuousWithinAt f (Set.Ici x₀) x₀) ∧
      ∀ u : Vˣ, ‖φ (↑u * a * ↑u⁻¹)‖₊ ≤ f ‖ψ (↑u * a * ↑u⁻¹)‖₊ := by rfl

@[simp, grind =] theorem modLe_iff (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModLe φ ψ ↔ ∀ a : V, ∃ f : ℝ≥0 → ℝ≥0, Monotone f ∧
      (∀ x₀ : ℝ≥0, ContinuousWithinAt f (Set.Ici x₀) x₀) ∧
      ∀ u : Vˣ, ‖φ (↑u * a * ↑u⁻¹)‖₊ ≤ f ‖ψ (↑u * a * ↑u⁻¹)‖₊ := by rfl

/-- Mutual modifier equivalence `φ ≃ ψ`, holding when `ModLe φ ψ` and `ModLe ψ φ`. -/
def ModEquiv (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) : Prop := ModLe φ ψ ∧ ModLe ψ φ

theorem modEquiv_def (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModEquiv φ ψ = (ModLe φ ψ ∧ ModLe ψ φ) := by rfl

@[simp, grind =] theorem modEquiv_iff (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModEquiv φ ψ ↔ ModLe φ ψ ∧ ModLe ψ φ := by rfl

private def conjSetoid (V : Type*) [Monoid V] : Setoid V where
  r a b := ∃ u : Vˣ, b = (u : V) * a * ↑u⁻¹
  iseqv := ⟨fun _ ↦ ⟨1, by simp⟩,
    fun ⟨u, h⟩ ↦ ⟨u⁻¹, by rw [h]; simp [mul_assoc]⟩,
    fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by rw [hv, hu]; simp [Units.val_mul, mul_inv_rev, mul_assoc]⟩⟩

/-- `ModLe φ ψ` is equivalent to the existence of a `Vˣ`-conjugacy-invariant family
`f : V → ℝ≥0 → ℝ≥0` of monotone right-continuous functions with `‖φ a‖₊ ≤ f a ‖ψ a‖₊`. -/
theorem modLe_iff_exists_conjInvariant (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModLe φ ψ ↔
      ∃ f : V → ℝ≥0 → ℝ≥0, (∀ a : V, Monotone (f a)) ∧
        (∀ a : V, ∀ x₀ : ℝ≥0, ContinuousWithinAt (f a) (Set.Ici x₀) x₀) ∧
        (∀ a : V, ∀ u : Vˣ, f (↑u * a * ↑u⁻¹) = f a) ∧ ∀ a : V, ‖φ a‖₊ ≤ f a ‖ψ a‖₊ := by
  constructor
  · intro h
    let s := conjSetoid V
    choose g hg_mono hg_cont hg_le using fun q : Quotient s ↦ h (Quotient.out q)
    refine ⟨fun a ↦ g (Quotient.mk s a), fun _ ↦ hg_mono _, fun _ ↦ hg_cont _, ?_, ?_⟩
    · exact fun a u ↦ congrArg g (Quotient.sound ⟨u⁻¹, by simp [mul_assoc]⟩)
    · intro a
      obtain ⟨u, ha⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s a))
      simpa [← ha] using hg_le (Quotient.mk s a) u
  · rintro ⟨f, hf_mono, hf_cont, hf_conj, hf_le⟩ a
    exact ⟨f a, hf_mono a, hf_cont a, fun u ↦ by simpa [hf_conj a u] using hf_le (↑u * a * ↑u⁻¹)⟩

/-- Reflexivity of `ModLe`. -/
theorem modLe_refl (φ : V →L[ℂ] X) : ModLe φ φ :=
  fun _ ↦ ⟨id, monotone_id, fun _ ↦ continuousAt_id.continuousWithinAt, fun _ ↦ le_rfl⟩

/-- Transitivity of `ModLe`. -/
theorem modLe_trans {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} {χ : V →L[ℂ] Z}
    (h₁ : ModLe φ ψ) (h₂ : ModLe ψ χ) : ModLe φ χ := by
  intro a
  obtain ⟨f, hf_mono, hf_cont, hf_le⟩ := h₁ a
  obtain ⟨g, hg_mono, hg_cont, hg_le⟩ := h₂ a
  exact ⟨f ∘ g, hf_mono.comp hg_mono,
    fun x₀ ↦ (hf_cont (g x₀)).comp (hg_cont x₀) fun _ ht ↦ hg_mono ht,
    fun u ↦ (hf_le u).trans (hf_mono (hg_le u))⟩

/-- Reflexivity of `ModEquiv`. -/
theorem modEquiv_refl (φ : V →L[ℂ] X) : ModEquiv φ φ := ⟨modLe_refl φ, modLe_refl φ⟩

/-- Symmetry of `ModEquiv`. -/
theorem modEquiv_symm {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} (h : ModEquiv φ ψ) : ModEquiv ψ φ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `ModEquiv`. -/
theorem modEquiv_trans {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} {χ : V →L[ℂ] Z}
    (h₁ : ModEquiv φ ψ) (h₂ : ModEquiv ψ χ) : ModEquiv φ χ :=
  ⟨modLe_trans h₁.1 h₂.1, modLe_trans h₂.2 h₁.2⟩

/-- `ModLe` defines a preorder on `V →L[ℂ] X` (and in particular on `V →L[ℂ] V`). -/
theorem isPreorder_modLe : IsPreorder (V →L[ℂ] X) ModLe :=
  { refl := modLe_refl, trans := fun _ _ _ ↦ modLe_trans }

/-- `ModEquiv` is an equivalence relation on `V →L[ℂ] X` (and in particular on `V →L[ℂ] V`). -/
theorem equivalence_modEquiv : Equivalence (ModEquiv (V := V) (X := X) (Y := X)) :=
  { refl := modEquiv_refl, symm := modEquiv_symm, trans := modEquiv_trans }

/-- Post-composing `φ : V →L[ℂ] X` with `ρ : X →L[ℂ] Y` satisfies `ModLe (ρ.comp φ) φ`. -/
theorem modLe_comp_left (φ : V →L[ℂ] X) (ρ : X →L[ℂ] Y) : ModLe (ρ.comp φ) φ :=
  fun a ↦ ⟨fun t ↦ ‖ρ‖₊ * t, fun _ _ h ↦ mul_le_mul' le_rfl h,
    fun _ ↦ (continuous_const.mul continuous_id).continuousAt.continuousWithinAt,
    fun u ↦ ρ.le_opNNNorm (φ (↑u * a * ↑u⁻¹))⟩

/-- If `ρ : X →L[ℂ] Y` admits `C > 0` with `‖x‖ ≤ C * ‖ρ x‖` for all `x : X`, then
`ModEquiv (ρ.comp φ) φ`. -/
theorem modEquiv_comp_left_of_norm_le (φ : V →L[ℂ] X) {ρ : X →L[ℂ] Y}
    (hρ : ∃ C > (0 : ℝ), ∀ x : X, ‖x‖ ≤ C * ‖ρ x‖) : ModEquiv (ρ.comp φ) φ := by
  refine ⟨modLe_comp_left φ ρ, fun a ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hρ
  let c : ℝ≥0 := ⟨C, hC_pos.le⟩
  refine ⟨fun t ↦ c * t, fun _ _ h ↦ mul_le_mul' le_rfl h,
    fun _ ↦ (continuous_const.mul continuous_id).continuousAt.continuousWithinAt, fun u ↦ ?_⟩
  rw [← NNReal.coe_le_coe]; exact hC (φ (↑u * a * ↑u⁻¹))

/-- If `ρ : X →L[ℂ] Y` is an isometry, then `ModEquiv (ρ.comp φ) φ`. -/
theorem modEquiv_comp_left_of_isometry (φ : V →L[ℂ] X) {ρ : X →L[ℂ] Y} (hρ : Isometry ρ) :
    ModEquiv (ρ.comp φ) φ :=
  modEquiv_comp_left_of_norm_le φ
    ⟨1, zero_lt_one, fun x ↦ by simp [hρ.norm_map_of_map_zero ρ.map_zero]⟩

/-- Over a finite-dimensional normed `ℂ`-algebra `V`, every `φ : V →L[ℂ] X` is `ModEquiv` to a
continuous linear endomorphism `φ' : V →L[ℂ] V`. -/
theorem exists_endomorphism_modEquiv [FiniteDimensional ℂ V] (φ : V →L[ℂ] X) :
    ∃ φ' : V →L[ℂ] V, ModEquiv φ φ' := by
  let R : Submodule ℂ X := LinearMap.range (φ : V →ₗ[ℂ] X)
  let φTilde : V →L[ℂ] R := φ.codRestrict R fun v ↦ LinearMap.mem_range_self _ v
  have hsub_eq : R.subtypeL.comp φTilde = φ := by ext v; rfl
  have h_tilde : ModEquiv φ φTilde := hsub_eq ▸ modEquiv_comp_left_of_isometry φTilde
    (AddMonoidHomClass.isometry_of_norm R.subtypeL fun _ ↦ rfl)
  let bR := Module.finBasis ℂ R
  let bV := Module.finBasis ℂ V
  let emb := Fin.castLEEmb (LinearMap.finrank_range_le (φ : V →ₗ[ℂ] X))
  let ιLin : R →ₗ[ℂ] V := bR.constr ℂ fun i ↦ bV (emb i)
  have hι_ker : LinearMap.ker ιLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, ← bR.sum_repr y, map_sum] at hy
    have hli := bV.linearIndependent.comp emb emb.injective
    have hcoeff := Fintype.linearIndependent_iff.mp hli (bR.repr y) (by simpa [ιLin] using hy)
    rw [← bR.sum_repr y]; simp [hcoeff]
  obtain ⟨πLin, hπ⟩ := LinearMap.exists_leftInverse_of_injective ιLin hι_ker
  let ι : R →L[ℂ] V := ιLin.toContinuousLinearMap
  let π : V →L[ℂ] R := πLin.toContinuousLinearMap
  have h_ι : ModEquiv (ι.comp φTilde) φTilde :=
    modEquiv_comp_left_of_norm_le φTilde ⟨‖π‖ + 1, by positivity, fun y ↦ by
      have hπy : π (ι y) = y := LinearMap.congr_fun hπ y
      calc
        ‖y‖ = ‖π (ι y)‖ := by rw [hπy]
        _ ≤ ‖π‖ * ‖ι y‖ := π.le_opNorm (ι y)
        _ ≤ (‖π‖ + 1) * ‖ι y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)⟩
  exact ⟨ι.comp φTilde, modEquiv_trans h_tilde (modEquiv_symm h_ι)⟩

/-- Every continuous linear endomorphism `φ : V →L[ℂ] V` satisfies `ModLe φ (.id ℂ V)`. -/
theorem modLe_id (φ : V →L[ℂ] V) : ModLe φ (.id ℂ V) := by
  simpa using modLe_comp_left (.id ℂ V) φ

end PreorderDefs

/-! ### Right-Continuous Monotone `limsup` Inequality and Pathwise Characterization -/

section LimsupCharacterization

/-- For a monotone right-continuous function `f : ℝ → ℝ` and a sequence `x : ℕ → ℝ` that is
bounded and cobounded above along `Filter.atTop`, `limsup (f ∘ x) ≤ f (limsup x)`. -/
theorem limsup_apply_le_of_monotone_rightContinuous {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf_rc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t) {x : ℕ → ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x)
    (hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop x) :
    Filter.limsup (fun k : ℕ ↦ f (x k)) Filter.atTop ≤ f (Filter.limsup x Filter.atTop) := by
  have hbdd_f : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ f (x k)) := by
    obtain ⟨M, hM⟩ := hbdd; rw [Filter.eventually_map] at hM
    exact ⟨f M, Filter.eventually_map.mpr (hM.mono fun _ hk ↦ hf_mono hk)⟩
  have hcobdd_f : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ f (x k)) := by
    obtain ⟨b, hb⟩ := hcobdd
    have hfreq : ∃ᶠ k in Filter.atTop, b - 1 ≤ x k := by
      by_contra! hnot
      linarith [hb (b - 1) (Filter.eventually_map.mpr (hnot.mono fun _ h ↦ h.le))]
    exact Filter.IsCoboundedUnder.of_frequently_ge (a := f (b - 1))
      (hfreq.mono fun _ hk ↦ hf_mono hk)
  let L : ℝ := Filter.limsup x Filter.atTop
  refine (Filter.limsup_le_iff' hcobdd_f hbdd_f).mpr fun y hy ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_rc L) (y - f L) (sub_pos.mpr hy)
  let t : ℝ := L + δ / 2
  have ht_gt : L < t := by dsimp [t]; linarith
  have ht_le : f t ≤ y := by
    have hdist := hδ ht_gt.le (by
      rw [Real.dist_eq, show t - L = δ / 2 by dsimp [t]; ring, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)
    rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
  exact (Filter.eventually_lt_of_limsup_lt ht_gt hbdd).mono fun _ hk ↦ (hf_mono hk.le).trans ht_le

/-- For an order-preserving right-continuous function `f : ℝ → ℝ` and a bounded sequence
`x : ℕ → ℝ`, `limsup (fun k ↦ f (x k)) ≤ f (limsup x)`. -/
theorem limsup_comp_le_of_monotone_rightContinuous {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf_rc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t) {x : ℕ → ℝ}
    (hbddBelow : BddBelow (Set.range x)) (hbddAbove : BddAbove (Set.range x)) :
    Filter.limsup (fun k : ℕ ↦ f (x k)) Filter.atTop ≤ f (Filter.limsup x Filter.atTop) := by
  obtain ⟨M, hM⟩ := hbddAbove
  obtain ⟨m, hm⟩ := hbddBelow
  refine limsup_apply_le_of_monotone_rightContinuous hf_mono hf_rc
    ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ hM ⟨k, rfl⟩)⟩
    (Filter.IsCoboundedUnder.of_frequently_ge (a := m)
      ((Filter.Eventually.of_forall fun k ↦ hm ⟨k, rfl⟩).frequently))

/-- `ℝ≥0` specialization of the monotone right-continuous `limsup` inequality. -/
theorem limsup_apply_le_of_monotone_rightContinuous_nnreal {f : ℝ≥0 → ℝ≥0} (hf_mono : Monotone f)
    (hf_rc : ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t) {x : ℕ → ℝ≥0}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x) :
    Filter.limsup (fun k : ℕ ↦ f (x k)) Filter.atTop ≤ f (Filter.limsup x Filter.atTop) := by
  have hbdd_f : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ f (x k)) := by
    obtain ⟨M, hM⟩ := hbdd; rw [Filter.eventually_map] at hM
    exact ⟨f M, Filter.eventually_map.mpr (hM.mono fun _ hk ↦ hf_mono hk)⟩
  let L : ℝ≥0 := Filter.limsup x Filter.atTop
  refine (Filter.limsup_le_iff' (by isBoundedDefault) hbdd_f).mpr fun y hy ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_rc L) ((y : ℝ) - f L)
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr hy))
  let η : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  let t : ℝ≥0 := L + η
  have ht_gt : L < t := lt_add_of_pos_right L (NNReal.coe_pos.mp (half_pos hδ_pos))
  have ht_le : f t ≤ y := by
    have htd : dist t L = δ / 2 := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left]
      exact abs_of_pos (half_pos hδ_pos)
    have hdist := hδ ht_gt.le (htd ▸ half_lt_self hδ_pos)
    rw [NNReal.dist_eq] at hdist; exact NNReal.coe_le_coe.mp (by linarith [(abs_lt.mp hdist).2])
  exact (Filter.eventually_lt_of_limsup_lt ht_gt hbdd).mono fun _ hk ↦ (hf_mono hk.le).trans ht_le

/-- `ℝ≥0∞` version of the monotone right-continuous `limsup` inequality when `limsup x < ⊤`. -/
theorem limsup_apply_le_of_monotone_rightContinuous_ennreal {f : ℝ≥0 → ℝ≥0} (hf_mono : Monotone f)
    (hf_rc : ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t) (x : ℕ → ℝ≥0)
    (hx : Filter.limsup (fun k : ℕ ↦ (x k : ℝ≥0∞)) Filter.atTop < ⊤) :
    Filter.limsup (fun k : ℕ ↦ (f (x k) : ℝ≥0∞)) Filter.atTop ≤
      (f (Filter.limsup (fun k : ℕ ↦ (x k : ℝ≥0∞)) Filter.atTop).toNNReal : ℝ≥0∞) := by
  let L : ℝ≥0 := (Filter.limsup (fun k : ℕ ↦ (x k : ℝ≥0∞)) Filter.atTop).toNNReal
  have hL : (L : ℝ≥0∞) = Filter.limsup (fun k : ℕ ↦ (x k : ℝ≥0∞)) Filter.atTop :=
    ENNReal.coe_toNNReal hx.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_rc L) (ε : ℝ)
    (NNReal.coe_pos.mpr hε)
  let η : ℝ≥0 := ⟨δ / 2, (half_pos hδ_pos).le⟩
  let t : ℝ≥0 := L + η
  have hLt : L ≤ t := le_add_of_nonneg_right (zero_le : 0 ≤ η)
  have ht_gt : Filter.limsup (fun k : ℕ ↦ (x k : ℝ≥0∞)) Filter.atTop < (t : ℝ≥0∞) := by
    rw [← hL]
    exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right L (NNReal.coe_pos.mp (half_pos hδ_pos)))
  have ht_le : (f t : ℝ≥0∞) ≤ (f L : ℝ≥0∞) + ε := by
    have htd : dist t L = δ / 2 := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left]
      exact abs_of_pos (half_pos hδ_pos)
    have hdist := hδ hLt (htd ▸ half_lt_self hδ_pos)
    rw [NNReal.dist_eq] at hdist
    have hnn : f t ≤ f L + ε := NNReal.coe_le_coe.mp (by push_cast; linarith [(abs_lt.mp hdist).2])
    rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr hnn
  refine Filter.limsup_le_of_le (by isBoundedDefault)
    ((Filter.eventually_lt_of_limsup_lt ht_gt).mono fun k hk ↦ ?_)
  exact (ENNReal.coe_le_coe.mpr (hf_mono (ENNReal.coe_lt_coe.mp hk).le)).trans ht_le

section PreorderCharacterization

variable {V X Y : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Fundamental `limsup` characterization of `ModLe`: `φ ≼ ψ` holds if and only if for every
`a : V` and unit sequence `u : ℕ → Vˣ`, `limsup ‖ψ (u_k a u_k⁻¹)‖₊ < ⊤` implies
`limsup ‖φ (u_k a u_k⁻¹)‖₊ < ⊤`. -/
theorem modLe_iff_forall_limsup_lt_top (φ : V →L[ℂ] X) (ψ : V →L[ℂ] Y) :
    ModLe φ ψ ↔
      ∀ (a : V) (u : ℕ → Vˣ),
        Filter.limsup (fun k : ℕ ↦ (‖ψ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞)) Filter.atTop < ⊤ →
          Filter.limsup (fun k : ℕ ↦ (‖φ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞)) Filter.atTop < ⊤ := by
  constructor
  · intro h a u hψ
    obtain ⟨f, hf_mono, hf_rc, hf_le⟩ := h a
    have h1 := Filter.limsup_le_limsup (f := Filter.atTop)
      (u := fun k : ℕ ↦ (‖φ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞))
      (v := fun k : ℕ ↦ (f ‖ψ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞))
      (Filter.Eventually.of_forall fun k ↦ ENNReal.coe_le_coe.mpr (hf_le (u k)))
    exact (h1.trans
      (limsup_apply_le_of_monotone_rightContinuous_ennreal hf_mono hf_rc _ hψ)).trans_lt
      ENNReal.coe_lt_top
  · intro h a
    let S : ℝ≥0 → Set ℝ≥0 := fun x ↦
      insert 0 {y : ℝ≥0 | ∃ u : Vˣ, ‖ψ (↑u * a * ↑u⁻¹)‖₊ ≤ x ∧ y = ‖φ (↑u * a * ↑u⁻¹)‖₊}
    have hS_ne : ∀ x : ℝ≥0, (S x).Nonempty := fun _ ↦ ⟨0, Set.mem_insert 0 _⟩
    have hS_bdd : ∀ x : ℝ≥0, BddAbove (S x) := by
      intro x; rw [bddAbove_insert]; by_contra hnot; rw [not_bddAbove_iff] at hnot
      have hex : ∀ k : ℕ, ∃ u : Vˣ,
          ‖ψ (↑u * a * ↑u⁻¹)‖₊ ≤ x ∧ (k : ℝ≥0) < ‖φ (↑u * a * ↑u⁻¹)‖₊ := fun k ↦ by
        obtain ⟨_, ⟨u, hu_le, rfl⟩, hk_lt⟩ := hnot k; exact ⟨u, hu_le, hk_lt⟩
      choose u hu_ψ hu_φ using hex
      have hψ_lt :
          Filter.limsup (fun k : ℕ ↦ (‖ψ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞)) Filter.atTop < ⊤ :=
        lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
          (Filter.Eventually.of_forall fun k ↦ ENNReal.coe_le_coe.mpr (hu_ψ k))) ENNReal.coe_lt_top
      obtain ⟨M, hM⟩ := (mem_frakSPw_iff φ u a).mp (h a u hψ_lt)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
      let k : ℕ := max N ⌈(M : ℝ)⌉₊
      have hMk : M ≤ (k : ℝ≥0) := by
        exact_mod_cast (Nat.le_ceil (M : ℝ)).trans (Nat.cast_le.mpr (le_max_right N _))
      exact lt_irrefl M ((hMk.trans_lt (hu_φ k)).trans_le (hN k (le_max_left N _)))
    let fPre : ℝ≥0 → ℝ≥0 := fun x ↦ sSup (S x)
    have hfPre_mono : Monotone fPre := fun x y hxy ↦
      csSup_le_csSup (hS_bdd y) (hS_ne x)
        (Set.insert_subset_insert fun _ ⟨u, hu, hy⟩ ↦ ⟨u, hu.trans hxy, hy⟩)
    let f : ℝ≥0 → ℝ≥0 := fun x₀ ↦ sInf (fPre '' Set.Ioi x₀)
    have hIoi_ne : ∀ x₀ : ℝ≥0, (fPre '' Set.Ioi x₀).Nonempty :=
      fun x₀ ↦ ⟨fPre (x₀ + 1), x₀ + 1, lt_add_one x₀, rfl⟩
    have hfPre_le_f : ∀ x₀ : ℝ≥0, fPre x₀ ≤ f x₀ := fun x₀ ↦
      le_csInf (hIoi_ne x₀) (by rintro _ ⟨t, ht, rfl⟩; exact hfPre_mono ht.le)
    have hf_mono : Monotone f := fun x₀ x₁ hx ↦
      csInf_le_csInf (OrderBot.bddBelow _) (hIoi_ne x₁)
        (Set.image_mono fun _ ht ↦ lt_of_le_of_lt hx ht)
    have hf_rc : ∀ x₀ : ℝ≥0, ContinuousWithinAt f (Set.Ici x₀) x₀ := by
      intro x₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
      let ε' : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
      obtain ⟨_, ⟨t, ht_gt, rfl⟩, ht_lt⟩ :=
        (csInf_lt_iff (OrderBot.bddBelow _) (hIoi_ne x₀)).mp
          (lt_add_of_pos_right (f x₀) (NNReal.coe_pos.mp (half_pos hε)) :
            sInf (fPre '' Set.Ioi x₀) < f x₀ + ε')
      refine ⟨(t : ℝ) - x₀, sub_pos.mpr (NNReal.coe_lt_coe.mpr ht_gt), fun z hz hdist ↦ ?_⟩
      have hzt : z < t := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz))] at hdist
        exact NNReal.coe_lt_coe.mp (by linarith)
      have hfz_le : f z ≤ fPre t := csInf_le (OrderBot.bddBelow _) ⟨t, hzt, rfl⟩
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hf_mono hz)))]
      have hfz_lt : (f z : ℝ) < (f x₀ : ℝ) + ε / 2 := by exact_mod_cast hfz_le.trans_lt ht_lt
      linarith
    exact ⟨f, hf_mono, hf_rc, fun u ↦
      (le_csSup (hS_bdd _) (Set.mem_insert_of_mem 0 ⟨u, le_rfl, rfl⟩)).trans (hfPre_le_f _)⟩

/-- If `ModLe φ ψ`, then `frakSPw ψ u ⊆ frakSPw φ u` along every unit sequence `u : ℕ → Vˣ`. -/
theorem frakSPw_subset_of_modLe {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} (h : ModLe φ ψ) (u : ℕ → Vˣ) :
    frakSPw ψ u ⊆ frakSPw φ u :=
  fun a ha ↦ (modLe_iff_forall_limsup_lt_top φ ψ).mp h a u ha

/-- If `ModEquiv φ ψ`, then `frakSPw ψ u = frakSPw φ u` along every unit sequence `u : ℕ → Vˣ`. -/
theorem frakSPw_eq_of_modEquiv {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} (h : ModEquiv φ ψ) (u : ℕ → Vˣ) :
    frakSPw ψ u = frakSPw φ u :=
  Set.Subset.antisymm (frakSPw_subset_of_modLe h.1 u) (frakSPw_subset_of_modLe h.2 u)

/-- For every continuous linear endomorphism `φ : V →L[ℂ] V` and unit sequence `u : ℕ → Vˣ`,
`frakSIdPw u ⊆ frakSPw φ u`. -/
theorem frakSIdPw_subset_frakSPw (φ : V →L[ℂ] V) (u : ℕ → Vˣ) : frakSIdPw u ⊆ frakSPw φ u :=
  frakSPw_subset_of_modLe (modLe_id φ) u

/-- If `ModLe φ ψ`, then `frakSCap ψ z ⊆ frakSCap φ z` and `frakSCup ψ z ⊆ frakSCup φ z`. -/
theorem frakSCap_and_frakSCup_subset_of_modLe {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} (h : ModLe φ ψ)
    (z : V) :
    frakSCap ψ z ⊆ frakSCap φ z ∧ frakSCup ψ z ⊆ frakSCup φ z :=
  ⟨by rw [frakSCap_eq_biInter_frakSPw, frakSCap_eq_biInter_frakSPw]
      exact Set.iInter₂_mono fun u _ ↦ frakSPw_subset_of_modLe h u,
    by rw [frakSCup_eq_biUnion_frakSPw, frakSCup_eq_biUnion_frakSPw]
       exact Set.iUnion₂_mono fun u _ ↦ frakSPw_subset_of_modLe h u⟩

/-- If `ModEquiv φ ψ`, then `frakSCap ψ z = frakSCap φ z` and `frakSCup ψ z = frakSCup φ z`. -/
theorem frakSCap_and_frakSCup_eq_of_modEquiv {φ : V →L[ℂ] X} {ψ : V →L[ℂ] Y} (h : ModEquiv φ ψ)
    (z : V) :
    frakSCap ψ z = frakSCap φ z ∧ frakSCup ψ z = frakSCup φ z :=
  ⟨Set.Subset.antisymm (frakSCap_and_frakSCup_subset_of_modLe h.1 z).1
      (frakSCap_and_frakSCup_subset_of_modLe h.2 z).1,
    Set.Subset.antisymm (frakSCap_and_frakSCup_subset_of_modLe h.1 z).2
      (frakSCap_and_frakSCup_subset_of_modLe h.2 z).2⟩

end PreorderCharacterization

end LimsupCharacterization

/-! ### Section 2.6 (Part 1) & Appendix A: Gershgorin Equivalence of `J = 1 - I` -/

section HadamardGershgorin

private def hadamardLeftLin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := H ⊙ M
  map_add' B C := Matrix.hadamard_add H B C
  map_smul' c M := by
    ext i j
    simp [Matrix.hadamard_apply, mul_left_comm]

/-- Continuous linear Hadamard product modifier `A ↦ H ⊙ A` on
`EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)` with respect to a `ℂ`-basis `b`. -/
def hadamardModOfBasis {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((Matrix.toLin b b).toLinearMap.comp
      ((hadamardLeftLin H).comp
        ((LinearMap.toMatrix b b).toLinearMap.comp
          (ContinuousLinearMap.coeLM ℂ))))).toContinuousLinearMap

@[simp] theorem toLinearMap_hadamardModOfBasis_apply {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (hadamardModOfBasis b H A).toLinearMap =
      Matrix.toLin b b (H ⊙ LinearMap.toMatrix b b A.toLinearMap) := by
  simp [hadamardModOfBasis, hadamardLeftLin]

theorem toMatrix_hadamardModOfBasis {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    LinearMap.toMatrix b b (hadamardModOfBasis b H A).toLinearMap =
      H ⊙ LinearMap.toMatrix b b A.toLinearMap := by simp

/-- Continuous linear Hadamard product modifier `A ↦ H ⊙ A` in the standard orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
def hadamardStdMod {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  hadamardModOfBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis H

theorem hadamardStdMod_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    hadamardStdMod H = hadamardModOfBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis H := by rfl

/-- The `n × n` hollow all-ones matrix `J = 1 - I` with zeros on the diagonal and ones off the
diagonal. -/
def offDiagOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem offDiagOnesMatrix_def (n : ℕ) :
    offDiagOnesMatrix n = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

@[simp, grind =] theorem offDiagOnesMatrix_apply (n : ℕ) (i j : Fin n) :
    offDiagOnesMatrix n i j = if i = j then 0 else 1 := by rfl

/-- The class `𝕁` of continuous linear modifiers on `End(ℂ^n)` represented in some `ℂ`-basis of
`EuclideanSpace ℂ (Fin n)` by Hadamard multiplication with `offDiagOnesMatrix n`. -/
def classJ (n : ℕ) :
    Set ((EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  {φ | ∃ b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
    φ = hadamardModOfBasis b (offDiagOnesMatrix n)}

theorem classJ_def (n : ℕ) :
    classJ n = {φ | ∃ b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      φ = hadamardModOfBasis b (offDiagOnesMatrix n)} := by rfl

@[simp, grind =] theorem mem_classJ_iff {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :
    φ ∈ classJ n ↔ ∃ b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      φ = hadamardModOfBasis b (offDiagOnesMatrix n) := by rfl

/-- Standard-basis Hadamard multiplication by `offDiagOnesMatrix n` belongs to `classJ n`. -/
theorem hadamardStdMod_offDiagOnes_mem_classJ (n : ℕ) :
    hadamardStdMod (offDiagOnesMatrix n) ∈ classJ n :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis, rfl⟩

/-- Gershgorin's circle theorem on `Matrix (Fin n) (Fin n) ℂ`: every spectral value lies in
`A.gershgorinRegion`, and every connected component of `A.gershgorinRegion` contains as many roots
of `A.charpoly` (counted with algebraic multiplicity) as diagonal entries `A j j`. -/
theorem gershgorin_circle_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectrum ℂ A ⊆ A.gershgorinRegion ∧
      ∀ (z : ℂ) [DecidablePred (· ∈ connectedComponentIn A.gershgorinRegion z)],
        (A.charpoly.roots.filter (· ∈ connectedComponentIn A.gershgorinRegion z)).card =
          (Finset.univ.filter fun j : Fin n ↦
            A j j ∈ connectedComponentIn A.gershgorinRegion z).card :=
  ⟨A.spectrum_subset_gershgorinRegion,
    fun z _ ↦ A.card_roots_charpoly_mem_connectedComponentIn_gershgorinRegion z⟩

private lemma charpoly_toMatrix_conj_unit {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ) :
    (LinearMap.toMatrix b b
      ((U : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
        A * ↑U⁻¹).toLinearMap).charpoly =
      (LinearMap.toMatrix b b A.toLinearMap).charpoly := by
  let E := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)
  have hcoe : ((U : E) * A * ↑U⁻¹).toLinearMap =
      (U : E).toLinearMap * (A.toLinearMap * (↑U⁻¹ : E).toLinearMap) := by
    rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul, mul_assoc]
  have hinv :
      LinearMap.toMatrix b b (↑U⁻¹ : E).toLinearMap *
        LinearMap.toMatrix b b (U : E).toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hu : (↑U⁻¹ : E).toLinearMap * (U : E).toLinearMap = 1 := by
      rw [← ContinuousLinearMap.toLinearMap_mul, Units.inv_mul,
        ContinuousLinearMap.toLinearMap_one]
    rw [hu, LinearMap.toMatrix_one]
  rw [hcoe, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.charpoly_mul_comm,
    Matrix.mul_assoc, hinv, Matrix.mul_one]

private lemma basis_matrix_norm_equiv {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    ∃ (c₁ c₂ : ℝ), 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      (∀ (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (i j : Fin n),
        ‖LinearMap.toMatrix b b T.toLinearMap i j‖ ≤ c₁ * ‖T‖) ∧
      (∀ T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        ‖T‖ ≤ c₂ * ∑ i : Fin n, ∑ j : Fin n, ‖LinearMap.toMatrix b b T.toLinearMap i j‖) := by
  let E := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)
  let coord : E →L[ℂ] (Fin n → Fin n → ℂ) :=
    ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap.comp
      ((LinearMap.toMatrix b b).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℂ))).toContinuousLinearMap
  let invCoord : (Fin n → Fin n → ℂ) →L[ℂ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((Matrix.toLin b b).toLinearMap.comp
        (Matrix.ofLinearEquiv ℂ).toLinearMap)).toContinuousLinearMap
  refine ⟨‖coord‖, ‖invCoord‖, norm_nonneg coord, norm_nonneg invCoord, ?_, ?_⟩
  · intro T i j
    exact (norm_le_pi_norm (coord T i) j).trans
      ((norm_le_pi_norm (coord T) i).trans (coord.le_opNorm T))
  · intro T
    have hleft : invCoord (coord T) = T := by
      apply ContinuousLinearMap.coe_injective
      change Matrix.toLin b b (Matrix.of (coord T)) = T.toLinearMap
      have hm : Matrix.of (coord T) = LinearMap.toMatrix b b T.toLinearMap := by ext i j; rfl
      rw [hm, Matrix.toLin_toMatrix]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        ‖LinearMap.toMatrix b b T.toLinearMap i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsup : ‖coord T‖ ≤ ∑ i : Fin n, ∑ j : Fin n,
        ‖LinearMap.toMatrix b b T.toLinearMap i j‖ := by
      refine (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun i ↦
        (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun j ↦ ?_
      have hj : ‖coord T i j‖ ≤ ∑ k : Fin n, ‖LinearMap.toMatrix b b T.toLinearMap i k‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖LinearMap.toMatrix b b T.toLinearMap i k‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      exact hj.trans (Finset.single_le_sum
        (f := fun r ↦ ∑ k : Fin n, ‖LinearMap.toMatrix b b T.toLinearMap r k‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    calc
      ‖T‖ = ‖invCoord (coord T)‖ := by rw [hleft]
      _ ≤ ‖invCoord‖ * ‖coord T‖ := invCoord.le_opNorm (coord T)
      _ ≤ ‖invCoord‖ * ∑ i : Fin n, ∑ j : Fin n, ‖LinearMap.toMatrix b b T.toLinearMap i j‖ :=
        mul_le_mul_of_nonneg_left hsup (norm_nonneg invCoord)

private lemma offDiagRowSum_toMatrix_le {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hentry : ∀ (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (i j : Fin n),
      ‖LinearMap.toMatrix b b T.toLinearMap i j‖ ≤ c₁ * ‖T‖)
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (LinearMap.toMatrix b b B.toLinearMap).offDiagRowSum j ≤
      (n : ℝ) * (c₁ * ‖hadamardModOfBasis b (offDiagOnesMatrix n) B‖) := by
  let φ := hadamardModOfBasis b (offDiagOnesMatrix n)
  let MB := LinearMap.toMatrix b b B.toLinearMap
  rw [Matrix.offDiagRowSum_def]
  calc
    (∑ k ∈ Finset.univ.erase j, ‖MB j k‖)
        ≤ ∑ _k ∈ Finset.univ.erase j, (c₁ * ‖φ B‖) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hjk : j ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
      have heq : LinearMap.toMatrix b b (φ B).toLinearMap j k = MB j k := by
        simp [φ, MB, hjk]
      rw [← heq]
      exact hentry (φ B) j k
    _ ≤ ∑ _k : Fin n, (c₁ * ‖φ B‖) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg hc₁ (norm_nonneg _)
    _ = (n : ℝ) * (c₁ * ‖φ B‖) := by simp

/-- Off-diagonal Hadamard multiplication `A ↦ (1 - I) ⊙ A` in any basis `b` of `ℂ^n` is
`ModEquiv`-equivalent to the identity endomorphism on `End(ℂ^n)`. -/
theorem modEquiv_hadamardModOfBasis_offDiagOnes_id {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    ModEquiv (hadamardModOfBasis b (offDiagOnesMatrix n))
      (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  let E := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)
  let φ := hadamardModOfBasis b (offDiagOnesMatrix n)
  refine ⟨modLe_id φ, fun A ↦ ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hentry, hsum_op⟩ := basis_matrix_norm_equiv b
  let MA : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b A.toLinearMap
  let eigSum : ℝ := (MA.charpoly.roots.map (‖·‖)).sum
  have heigSum_nn : 0 ≤ eigSum := Multiset.sum_nonneg fun _ hr ↦ by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg z
  let K₁ : ℝ := c₂ * ((2 * (n : ℝ) + 1) * ((n : ℝ) * (n : ℝ) * c₁))
  let k₁ : ℝ≥0 := ⟨K₁, by positivity⟩
  let k₀ : ℝ≥0 := ⟨c₂ * eigSum, mul_nonneg hc₂ heigSum_nn⟩
  refine ⟨fun t ↦ k₁ * t + k₀, fun _ _ hxy ↦ add_le_add (mul_le_mul' le_rfl hxy) le_rfl,
    fun _ ↦
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.continuousWithinAt,
    fun U ↦ ?_⟩
  rw [← NNReal.coe_le_coe]; push_cast
  let B : E := (U : E) * A * ↑U⁻¹
  let MB : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b B.toLinearMap
  obtain ⟨eig, heig_roots, heig_dist⟩ :=
    Matrix.exists_map_univ_eq_roots_charpoly_and_norm_diag_sub_le MB
  have hsum_eig : (∑ i : Fin n, ‖eig i‖) = eigSum := by
    have hm : Multiset.map (fun i : Fin n ↦ ‖eig i‖) Finset.univ.val =
        MA.charpoly.roots.map (‖·‖) := by
      rw [← charpoly_toMatrix_conj_unit b A U, ← heig_roots, Multiset.map_map]; rfl
    exact congrArg Multiset.sum hm
  have hoff_sum : (∑ j : Fin n, MB.offDiagRowSum j) ≤ (n : ℝ) * (n : ℝ) * c₁ * ‖φ B‖ := by
    calc
      (∑ j : Fin n, MB.offDiagRowSum j) ≤ ∑ _j : Fin n, ((n : ℝ) * (c₁ * ‖φ B‖)) :=
        Finset.sum_le_sum fun j _ ↦ offDiagRowSum_toMatrix_le b hc₁ hentry B j
      _ = (n : ℝ) * (n : ℝ) * c₁ * ‖φ B‖ := by simp [mul_assoc]
  have hdiag_sum :
      (∑ i : Fin n, ‖MB i i‖) ≤ 2 * (n : ℝ) * (∑ j : Fin n, MB.offDiagRowSum j) + eigSum := by
    calc
      (∑ i : Fin n, ‖MB i i‖) ≤ ∑ i : Fin n, (‖MB i i - eig i‖ + ‖eig i‖) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [norm_le_insert' (MB i i) (eig i)]
      _ = (∑ i : Fin n, ‖MB i i - eig i‖) + eigSum := by rw [Finset.sum_add_distrib, hsum_eig]
      _ ≤ (∑ _i : Fin n, (2 * ∑ j : Fin n, MB.offDiagRowSum j)) + eigSum :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ heig_dist i) le_rfl
      _ = 2 * (n : ℝ) * (∑ j : Fin n, MB.offDiagRowSum j) + eigSum := by
        simp [mul_comm (n : ℝ), mul_assoc]
  have hfull_sum :
      (∑ i : Fin n, ∑ j : Fin n, ‖MB i j‖) =
        (∑ i : Fin n, ‖MB i i‖) + ∑ i : Fin n, MB.offDiagRowSum i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.offDiagRowSum_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖MB i j‖) (Finset.mem_univ i)]
  calc
    ‖(ContinuousLinearMap.id ℂ E) B‖ = ‖B‖ := rfl
    _ ≤ c₂ * ((∑ i : Fin n, ‖MB i i‖) + ∑ i : Fin n, MB.offDiagRowSum i) := by
      rw [← hfull_sum]; exact hsum_op B
    _ ≤ c₂ * ((2 * (n : ℝ) + 1) * ((n : ℝ) * (n : ℝ) * c₁ * ‖φ B‖) + eigSum) := by
      refine mul_le_mul_of_nonneg_left ?_ hc₂
      have h2n : 0 ≤ 2 * (n : ℝ) + 1 := by positivity
      linarith [mul_le_mul_of_nonneg_left hoff_sum h2n]
    _ = (k₁ : ℝ) * ‖φ B‖ + (k₀ : ℝ) := by
      change _ = K₁ * ‖φ B‖ + c₂ * eigSum
      dsimp [K₁]
      ring

/-- In the standard basis of `ℂ^n`, `hadamardStdMod (offDiagOnesMatrix n)` is `ModEquiv`-equivalent
to the identity endomorphism on `End(ℂ^n)`. -/
theorem modEquiv_offDiagOnes_id (n : ℕ) :
    ModEquiv (hadamardStdMod (offDiagOnesMatrix n))
      (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  modEquiv_hadamardModOfBasis_offDiagOnes_id (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

/-- Every modifier `φ ∈ classJ n` is `ModEquiv`-equivalent to the identity endomorphism on
`End(ℂ^n)`. -/
theorem modEquiv_id_of_mem_classJ {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n) :
    ModEquiv φ (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  obtain ⟨b, rfl⟩ := hφ; exact modEquiv_hadamardModOfBasis_offDiagOnes_id b

/-- For any `φ ∈ classJ n` and `Z : End(ℂ^n)`, `frakSCup φ Z = frakSIdCup Z`. -/
theorem frakSCup_eq_frakSIdCup_of_mem_classJ {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n) (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCup φ Z = frakSIdCup Z := by
  rw [frakSIdCup_def]
  exact ((frakSCap_and_frakSCup_eq_of_modEquiv (modEquiv_id_of_mem_classJ hφ) Z).2).symm

/-- For any `φ ∈ classJ n` and `Z : End(ℂ^n)`, `frakSCap φ Z = frakSIdCap Z`. -/
theorem frakSCap_eq_frakSIdCap_of_mem_classJ {n : ℕ}
    {φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hφ : φ ∈ classJ n) (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSCap φ Z = frakSIdCap Z := by
  rw [frakSIdCap_def]
  exact ((frakSCap_and_frakSCup_eq_of_modEquiv (modEquiv_id_of_mem_classJ hφ) Z).1).symm

/-- Appendix A variant: along any sequence of invertible operators `U : ℕ → End(ℂ^n)ˣ`,
`A ∈ frakSPw (hadamardStdMod (offDiagOnesMatrix n)) U ↔ A ∈ frakSIdPw U`, proved directly from
Gershgorin disc containment of `A` and connected-component root existence on `B_k = U_k A U_k⁻¹`. -/
theorem mem_frakSPw_offDiagOnes_iff {n : ℕ}
    (U : ℕ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSPw (hadamardStdMod (offDiagOnesMatrix n)) U ↔ A ∈ frakSIdPw U := by
  let E := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let φ := hadamardStdMod (offDiagOnesMatrix n)
  refine ⟨fun hA ↦ ?_, fun hA ↦ frakSIdPw_subset_frakSPw φ U hA⟩
  obtain ⟨M, hM⟩ := (mem_frakSPw_iff φ U A).mp hA
  obtain ⟨c₁, c₂, hc₁, hc₂, hentry, hsum_op⟩ := basis_matrix_norm_equiv b
  let MA : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b A.toLinearMap
  let R_A : ℝ := ∑ i : Fin n, (‖MA i i‖ + MA.offDiagRowSum i)
  have hroot_bound : ∀ μ : ℂ, MA.charpoly.IsRoot μ → ‖μ‖ ≤ R_A := by
    intro μ hμ
    obtain ⟨i, hi⟩ := Matrix.mem_gershgorinRegion_iff.mp
      (Matrix.isRoot_charpoly_mem_gershgorinRegion hμ)
    rw [Matrix.mem_gershgorinDisc_iff] at hi
    have htri : ‖μ‖ ≤ ‖MA i i‖ + MA.offDiagRowSum i := by
      linarith [norm_le_insert' μ (MA i i)]
    exact htri.trans (Finset.single_le_sum (f := fun j : Fin n ↦ ‖MA j j‖ + MA.offDiagRowSum j)
      (fun j _ ↦ add_nonneg (norm_nonneg _) (MA.offDiagRowSum_nonneg j)) (Finset.mem_univ i))
  let bound : ℝ := c₂ * ((n : ℝ) * (R_A + (2 * (n : ℝ) + 1) * ((n : ℝ) * c₁ * (M : ℝ))))
  have hbound_nn : 0 ≤ bound := by
    have hRA_nn : 0 ≤ R_A :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (MA.offDiagRowSum_nonneg j)
    positivity
  let bnd : ℝ≥0 := ⟨bound, hbound_nn⟩
  rw [mem_frakSIdPw_iff]
  refine ⟨bnd, hM.mono fun k hk ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  let B : E := (U k : E) * A * ↑(U k)⁻¹
  let MB : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b B.toLinearMap
  have hk_real : ‖φ B‖ ≤ (M : ℝ) := by exact_mod_cast hk
  have hoff_row : ∀ j : Fin n, MB.offDiagRowSum j ≤ (n : ℝ) * c₁ * (M : ℝ) := fun j ↦ by
    calc
      MB.offDiagRowSum j ≤ (n : ℝ) * (c₁ * ‖φ B‖) := offDiagRowSum_toMatrix_le b hc₁ hentry B j
      _ ≤ (n : ℝ) * (c₁ * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_real hc₁) (by positivity)
      _ = (n : ℝ) * c₁ * (M : ℝ) := by ring
  have hdiag : ∀ i : Fin n, ‖MB i i‖ ≤ R_A + 2 * (n : ℝ) * ((n : ℝ) * c₁ * (M : ℝ)) := by
    intro i
    obtain ⟨μ, hμ_comp, hμ_root⟩ :=
      Matrix.exists_isRoot_charpoly_mem_connectedComponentIn_gershgorinRegion
        (MB.diag_mem_gershgorinRegion i)
    have hμ_A : MA.charpoly.IsRoot μ := by rwa [← charpoly_toMatrix_conj_unit b A (U k)]
    have hdist_μ := Matrix.norm_sub_le_two_mul_sum_offDiagRowSum_univ_of_mem_connectedComponentIn
      (mem_connectedComponentIn (MB.diag_mem_gershgorinRegion i)) hμ_comp
    have hsum_off : (∑ j : Fin n, MB.offDiagRowSum j) ≤ (n : ℝ) * ((n : ℝ) * c₁ * (M : ℝ)) := by
      calc
        (∑ j : Fin n, MB.offDiagRowSum j) ≤ ∑ _j : Fin n, ((n : ℝ) * c₁ * (M : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hoff_row j
        _ = (n : ℝ) * ((n : ℝ) * c₁ * (M : ℝ)) := by simp
    linarith [norm_le_insert' (MB i i) μ, hroot_bound μ hμ_A]
  calc
    ‖B‖ ≤ c₂ * ∑ i : Fin n, ∑ j : Fin n, ‖MB i j‖ := hsum_op B
    _ = c₂ * ∑ i : Fin n, (‖MB i i‖ + MB.offDiagRowSum i) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.offDiagRowSum_def,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖MB i j‖) (Finset.mem_univ i)]
    _ ≤ c₂ * ∑ _i : Fin n, (R_A + (2 * (n : ℝ) + 1) * ((n : ℝ) * c₁ * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by linarith [hdiag i, hoff_row i]) hc₂
    _ = (bnd : ℝ) := by
      change _ = bound
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end HadamardGershgorin

/-! ### Modified Annihilator Sets `frakSCMod` and Polar Residue Inclusions -/

section ModifiedAnnihilators

private lemma mem_conj_image_dual {M : Type*} [Monoid M] (p : Mˣ) (S : Set M) (b : M) :
    b ∈ (fun a : M ↦ (p : M) * a * ↑p⁻¹) '' S ↔ (↑p⁻¹ : M) * b * ↑p ∈ S := by
  refine ⟨?_, fun hb ↦ ⟨(↑p⁻¹ : M) * b * ↑p, hb, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    have h : (↑p⁻¹ : M) * ((p : M) * a * ↑p⁻¹) * ↑p = a := by
      rw [← mul_assoc (↑p⁻¹ : M), ← mul_assoc (↑p⁻¹ : M), Units.inv_mul, one_mul,
        mul_assoc, Units.inv_mul, mul_one]
    rwa [h]
  · dsimp only
    rw [← mul_assoc (p : M), ← mul_assoc (p : M), Units.mul_inv, one_mul,
      mul_assoc, Units.mul_inv, mul_one]

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Right-multiplying `z` by a unit `p : Vˣ` left-translates `frakSCMod φ c z` by `p⁻¹`. -/
theorem frakSCMod_mul_unit (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCMod φ c (z * ↑p) = (fun a ↦ (↑p⁻¹ : V) * a) '' frakSCMod φ c z := by
  ext b; simp only [mem_frakSCMod_iff, Set.mem_image]
  exact ⟨fun hb ↦ ⟨(p : V) * b, by simpa [mul_assoc] using hb, by simp⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [mul_assoc] using ha⟩

/-- Left-multiplying `c` by `p⁻¹` right-translates `frakSCMod φ c z` by `p`. -/
theorem frakSCMod_unit_inv_mul (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCMod φ ((↑p⁻¹ : V) * c) z = (fun a ↦ a * (p : V)) '' frakSCMod φ c z := by
  ext b; simp only [mem_frakSCMod_iff, Set.mem_image]
  exact ⟨fun hb ↦ ⟨b * ↑p⁻¹, by simpa [mul_assoc] using hb, by simp [mul_assoc]⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [mul_assoc] using ha⟩

/-- Simultaneous transformation `c ↦ p⁻¹ * c`, `z ↦ z * p` conjugates `frakSCMod φ c z` by `p`. -/
theorem frakSCMod_unit_inv_mul_mul_unit (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCMod φ ((↑p⁻¹ : V) * c) (z * ↑p) =
      (fun a ↦ (↑p⁻¹ : V) * a * ↑p) '' frakSCMod φ c z := by
  rw [frakSCMod_mul_unit, frakSCMod_unit_inv_mul, Set.image_image]; simp [mul_assoc]

/-- Dual left-multiplication law for `frakSCModDual`:
`frakSCModDual φ c (p * z) = frakSCModDual φ c z * p⁻¹`. -/
theorem frakSCModDual_unit_mul (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCModDual φ c ((p : V) * z) = (fun a ↦ a * (↑p⁻¹ : V)) '' frakSCModDual φ c z := by
  ext b; simp only [mem_frakSCModDual_iff, Set.mem_image]
  exact ⟨fun hb ↦ ⟨b * ↑p, by simpa [mul_assoc] using hb, by simp [mul_assoc]⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [mul_assoc] using ha⟩

/-- Dual right-multiplication law for `frakSCModDual`:
`frakSCModDual φ (c * p⁻¹) z = p * frakSCModDual φ c z`. -/
theorem frakSCModDual_mul_unit_inv (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCModDual φ (c * (↑p⁻¹ : V)) z = (fun a ↦ (p : V) * a) '' frakSCModDual φ c z := by
  ext b; simp only [mem_frakSCModDual_iff, Set.mem_image]
  exact ⟨fun hb ↦ ⟨(↑p⁻¹ : V) * b, by simpa [mul_assoc] using hb, by simp⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ by simpa [mul_assoc] using ha⟩

/-- Dual simultaneous transformation `c ↦ c * p⁻¹`, `z ↦ p * z` for `frakSCModDual`. -/
theorem frakSCModDual_mul_unit_inv_unit_mul (φ : V →L[ℂ] X) (c z : V) (p : Vˣ) :
    frakSCModDual φ (c * (↑p⁻¹ : V)) ((p : V) * z) =
      (fun a ↦ (p : V) * a * ↑p⁻¹) '' frakSCModDual φ c z := by
  rw [frakSCModDual_unit_mul, frakSCModDual_mul_unit_inv, Set.image_image]

/-- Dual left-multiplication conjugation law for `frakSCupModDual`:
`frakSCupModDual φ (p * z) = p * frakSCupModDual φ z * p⁻¹`. -/
theorem frakSCupModDual_unit_mul (φ : V →L[ℂ] X) (z : V) (p : Vˣ) :
    frakSCupModDual φ ((p : V) * z) = (fun a ↦ (p : V) * a * ↑p⁻¹) '' frakSCupModDual φ z := by
  ext b
  rw [mem_conj_image_dual p, mem_frakSCupModDual_iff φ ((p : V) * z) b,
    mem_frakSCupModDual_iff φ z ((↑p⁻¹ : V) * b * ↑p),
    frakNCupModDual_lt_top_iff φ b ((p : V) * z),
    frakNCupModDual_lt_top_iff φ ((↑p⁻¹ : V) * b * ↑p) z]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    let d : ℝ := ‖(↑p⁻¹ : V)‖ + 1
    have hd_pos : 0 < d := by positivity
    obtain ⟨v, hv_dist, hv_le⟩ := hM (r / d) (div_pos hr hd_pos)
    have hconj : (↑(p⁻¹ * v)⁻¹ : V) * ((↑p⁻¹ : V) * b * ↑p) * ↑(p⁻¹ * v) =
        (↑v⁻¹ : V) * b * ↑v := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
      calc
        ((↑v⁻¹ : V) * ↑p) * ((↑p⁻¹ : V) * b * ↑p) * ((↑p⁻¹ : V) * ↑v)
            = (↑v⁻¹ : V) * ((p : V) * ↑p⁻¹) * b * ((p : V) * ↑p⁻¹) * ↑v := by
          simp only [mul_assoc]
        _ = (↑v⁻¹ : V) * b * ↑v := by rw [Units.mul_inv, mul_one, mul_one]
    refine ⟨p⁻¹ * v, ?_, by rwa [hconj]⟩
    have hsub : ((↑(p⁻¹ * v) : V) - z) = (↑p⁻¹ : V) * ((v : V) - (p : V) * z) := by
      rw [Units.val_mul, mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hsub]
    calc
      ‖(↑p⁻¹ : V) * ((v : V) - (p : V) * z)‖ ≤ d * ‖(v : V) - (p : V) * z‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (norm_nonneg _))
      _ < d * (r / d) := mul_lt_mul_of_pos_left hv_dist hd_pos
      _ = r := mul_div_cancel₀ r hd_pos.ne'
  · rintro ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    let d : ℝ := ‖(p : V)‖ + 1
    have hd_pos : 0 < d := by positivity
    obtain ⟨u, hu_dist, hu_le⟩ := hM (r / d) (div_pos hr hd_pos)
    have hconj : (↑(p * u)⁻¹ : V) * b * ↑(p * u) =
        (↑u⁻¹ : V) * ((↑p⁻¹ : V) * b * ↑p) * ↑u := by
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    refine ⟨p * u, ?_, by rwa [hconj]⟩
    have hsub : ((↑(p * u) : V) - (p : V) * z) = (p : V) * ((u : V) - z) := by
      rw [Units.val_mul, mul_sub]
    rw [hsub]
    calc
      ‖(p : V) * ((u : V) - z)‖ ≤ d * ‖(u : V) - z‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) (norm_nonneg _))
      _ < d * (r / d) := mul_lt_mul_of_pos_left hu_dist hd_pos
      _ = r := mul_div_cancel₀ r hd_pos.ne'

private lemma eventually_nnnorm_apply_le_of_tendsto (φ : V →L[ℂ] X) {r : ℝ → V} {r₀ : V}
    (hr : Filter.Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (𝓝 r₀)) :
    ∃ M : ℝ≥0, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖φ (r t)‖₊ ≤ M := by
  have hlim : Filter.Tendsto (fun t ↦ ‖φ (r t)‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖φ r₀‖) :=
    (continuous_norm.comp φ.continuous).continuousAt.tendsto.comp hr
  refine ⟨‖φ r₀‖₊ + 1, (Metric.tendsto_nhds.mp hlim 1 zero_lt_one).mono fun _ ht ↦ ?_⟩
  rw [← NNReal.coe_le_coe]; push_cast
  rw [Real.dist_eq] at ht; linarith [(abs_lt.mp ht).2]

/-- Every polar residue `c ∈ frakCInv z` yields the inclusion `frakSCMod φ c z ⊆ frakSCup φ z`. -/
theorem frakSCMod_subset_frakSCup (φ : V →L[ℂ] X) {z c : V} (hc : c ∈ frakCInv z) :
    frakSCMod φ c z ⊆ frakSCup φ z := by
  obtain ⟨g, rfl⟩ := hc
  intro a ha; rw [mem_frakSCMod_iff] at ha
  refine frakSPwCont_subset_frakSCup φ g.tendsto_eval g.eventually_isUnit_eval ?_
  rw [mem_frakSPwCont_iff]
  let rem : ℝ → V := fun t ↦ (z * a) * g.c t + (g.e t * a * g.cInv + t • (g.e t * a * g.c t))
  have he : Filter.Tendsto g.e (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.e 0)) :=
    g.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc0 : Filter.Tendsto g.c (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.c 0)) :=
    g.c_hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨M, hM⟩ := eventually_nnnorm_apply_le_of_tendsto φ (r := rem)
    ((hc0.const_mul (z * a)).add (((he.mul_const a).mul_const g.cInv).add
      (hid.smul ((he.mul_const a).mul hc0))))
  refine ⟨M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, g.inverse_eval, hM] with t ht hinv hnorm
  have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  have hexpand : g.eval t * a * Ring.inverse (g.eval t) = t⁻¹ • (z * a * g.cInv) + rem t := by
    rw [hinv, AdmissiblePath.eval_apply]
    have h1 : (z + t • g.e t) * a * (t⁻¹ • g.cInv + g.c t) =
        z * a * (t⁻¹ • g.cInv) + (z * a) * g.c t +
          (t • g.e t) * a * (t⁻¹ • g.cInv) + (t • g.e t) * a * g.c t := by
      rw [add_mul, add_mul, mul_add, mul_add]; abel
    rw [h1, mul_smul_comm t⁻¹ (z * a) g.cInv,
      show (t • g.e t) * a * (t⁻¹ • g.cInv) = g.e t * a * g.cInv by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ht_ne,
          one_smul],
      show (t • g.e t) * a * g.c t = t • (g.e t * a * g.c t) by
        rw [smul_mul_assoc, smul_mul_assoc]]
    dsimp [rem]; abel
  have hφ_smul : φ (t⁻¹ • (z * a * g.cInv)) = 0 := by
    rw [show t⁻¹ • (z * a * g.cInv) = ((t⁻¹ : ℝ) : ℂ) • (z * a * g.cInv) from
      (Complex.coe_smul t⁻¹ _).symm, map_smul, ha, smul_zero]
  rw [hexpand, map_add, hφ_smul, zero_add]; exact hnorm

/-- Dual polar-residue inclusion: every `c ∈ frakCInv z` satisfies
`frakSCModDual φ c z ⊆ frakSCupModDual φ z`. -/
theorem frakSCModDual_subset_frakSCupModDual (φ : V →L[ℂ] X) {z c : V} (hc : c ∈ frakCInv z) :
    frakSCModDual φ c z ⊆ frakSCupModDual φ z := by
  obtain ⟨g, rfl⟩ := hc
  intro a ha; rw [mem_frakSCModDual_iff] at ha
  rw [mem_frakSCupModDual_iff, frakNCupModDual_lt_top_iff]
  let rem : ℝ → V := fun t ↦ (g.cInv * a) * g.e t + (g.c t * a * z + t • (g.c t * a * g.e t))
  have he : Filter.Tendsto g.e (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.e 0)) :=
    g.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc0 : Filter.Tendsto g.c (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.c 0)) :=
    g.c_hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨M, hM⟩ := eventually_nnnorm_apply_le_of_tendsto φ (r := rem)
    ((he.const_mul (g.cInv * a)).add (((hc0.mul_const a).mul_const z).add
      (hid.smul ((hc0.mul_const a).mul he))))
  refine ⟨M, fun r hr ↦ ?_⟩
  have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖g.eval t - z‖ < r := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp g.tendsto_eval r hr
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∈ Set.Ioi (0 : ℝ) ∧ ‖g.eval t - z‖ < r ∧
        (g.eval t * (t⁻¹ • g.cInv + g.c t) = 1 ∧ (t⁻¹ • g.cInv + g.c t) * g.eval t = 1) ∧
        ‖φ (rem t)‖₊ ≤ M := by
    filter_upwards [self_mem_nhdsWithin, hball, g.mul_inv, g.inv_mul, hM] with t ht hr' h1 h2 hm
    exact ⟨ht, hr', ⟨h1, h2⟩, hm⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t : ℝ := δ / 2
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos,
      half_pos hδ_pos⟩
  obtain ⟨ht_pos, ht_r, ⟨h1, h2⟩, hnorm⟩ := hδ ht_mem
  let u : Vˣ := ⟨g.eval t, t⁻¹ • g.cInv + g.c t, h1, h2⟩
  refine ⟨u, ht_r, ?_⟩
  have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht_pos).ne'
  have hexpand : (↑u⁻¹ : V) * a * (u : V) = t⁻¹ • (g.cInv * a * z) + rem t := by
    change (t⁻¹ • g.cInv + g.c t) * a * (z + t • g.e t) = t⁻¹ • (g.cInv * a * z) + rem t
    have h1' : (t⁻¹ • g.cInv + g.c t) * a * (z + t • g.e t) =
        (t⁻¹ • g.cInv) * a * z + (t⁻¹ • g.cInv) * a * (t • g.e t) +
          g.c t * a * z + (g.c t * a) * (t • g.e t) := by
      rw [add_mul, add_mul, mul_add, mul_add]; abel
    rw [h1',
      show (t⁻¹ • g.cInv) * a * z = t⁻¹ • (g.cInv * a * z) by rw [smul_mul_assoc, smul_mul_assoc],
      show (t⁻¹ • g.cInv) * a * (t • g.e t) = (g.cInv * a) * g.e t by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht_ne,
          one_smul],
      mul_smul_comm t (g.c t * a) (g.e t)]
    dsimp [rem]; abel
  have hφ_smul : φ (t⁻¹ • (g.cInv * a * z)) = 0 := by
    rw [show t⁻¹ • (g.cInv * a * z) = ((t⁻¹ : ℝ) : ℂ) • (g.cInv * a * z) from
      (Complex.coe_smul t⁻¹ _).symm, map_smul, ha, smul_zero]
  rw [hexpand, map_add, hφ_smul, zero_add]; exact hnorm

/-- Union inclusion `(⋃ c ∈ frakCInv z, frakSCMod φ c z) ⊆ frakSCup φ z`. -/
theorem biUnion_frakSCMod_subset_frakSCup (φ : V →L[ℂ] X) (z : V) :
    (⋃ c ∈ frakCInv z, frakSCMod φ c z) ⊆ frakSCup φ z :=
  Set.iUnion₂_subset fun _ hc ↦ frakSCMod_subset_frakSCup φ hc

/-- Dual union inclusion `(⋃ c ∈ frakCInv z, frakSCModDual φ c z) ⊆ frakSCupModDual φ z`. -/
theorem biUnion_frakSCModDual_subset_frakSCupModDual (φ : V →L[ℂ] X) (z : V) :
    (⋃ c ∈ frakCInv z, frakSCModDual φ c z) ⊆ frakSCupModDual φ z :=
  Set.iUnion₂_subset fun _ hc ↦ frakSCModDual_subset_frakSCupModDual φ hc

end ModifiedAnnihilators

section GeneralConjecture

universe u v

/-- Conjecture from Section 2.6 of Falkowski and Lidgren (`arXiv:2410.19161v1`), asking whether
`frakSCup φ z = ⋃ c ∈ frakCInv z, frakSCMod φ c z` holds for every complex Banach algebra `V`,
complex Banach space `X`, bounded linear map `φ : V →L[ℂ] X`, and element `z : V`. -/
def BanachModifiedCupUnionConjecture : Prop :=
  ∀ (V : Type u) (X : Type v) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (φ : V →L[ℂ] X) (z : V),
    frakSCup φ z = ⋃ c ∈ frakCInv z, frakSCMod φ c z

theorem banachModifiedCupUnionConjecture_def :
    BanachModifiedCupUnionConjecture.{u, v} =
      ∀ (V : Type u) (X : Type v) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
        [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (φ : V →L[ℂ] X) (z : V),
        frakSCup φ z = ⋃ c ∈ frakCInv z, frakSCMod φ c z := by rfl

@[simp, grind =] theorem banachModifiedCupUnionConjecture_iff :
    BanachModifiedCupUnionConjecture.{u, v} ↔
      ∀ (V : Type u) (X : Type v) [NormedRing V] [NormedAlgebra ℂ V] [CompleteSpace V]
        [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (φ : V →L[ℂ] X) (z : V),
        frakSCup φ z = ⋃ c ∈ frakCInv z, frakSCMod φ c z := by rfl

end GeneralConjecture

/-! ### Block-Map Schur Inversion (Algebraic and Bounded `WithLp 2` Forms) -/

section BlockInversion

section AlgebraicBlock

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]

/-- `2 × 2` block linear endomorphism `[[Q, R], [S, T]]` on `E₁ × E₂`. -/
def blockLinMap (Q : E₁ →ₗ[ℂ] E₁) (R : E₂ →ₗ[ℂ] E₁) (S : E₁ →ₗ[ℂ] E₂) (T : E₂ →ₗ[ℂ] E₂) :
    (E₁ × E₂) →ₗ[ℂ] (E₁ × E₂) :=
  LinearMap.prod
    (Q.comp (LinearMap.fst ℂ E₁ E₂) + R.comp (LinearMap.snd ℂ E₁ E₂))
    (S.comp (LinearMap.fst ℂ E₁ E₂) + T.comp (LinearMap.snd ℂ E₁ E₂))

theorem blockLinMap_def (Q : E₁ →ₗ[ℂ] E₁) (R : E₂ →ₗ[ℂ] E₁) (S : E₁ →ₗ[ℂ] E₂)
    (T : E₂ →ₗ[ℂ] E₂) :
    blockLinMap Q R S T =
      LinearMap.prod
        (Q.comp (LinearMap.fst ℂ E₁ E₂) + R.comp (LinearMap.snd ℂ E₁ E₂))
        (S.comp (LinearMap.fst ℂ E₁ E₂) + T.comp (LinearMap.snd ℂ E₁ E₂)) := by rfl

@[simp, grind =] theorem blockLinMap_apply (Q : E₁ →ₗ[ℂ] E₁) (R : E₂ →ₗ[ℂ] E₁) (S : E₁ →ₗ[ℂ] E₂)
    (T : E₂ →ₗ[ℂ] E₂) (x : E₁ × E₂) :
    blockLinMap Q R S T x = (Q x.1 + R x.2, S x.1 + T x.2) := by rfl

private lemma blockLinMap_one :
    blockLinMap (1 : E₁ →ₗ[ℂ] E₁) (0 : E₂ →ₗ[ℂ] E₁) (0 : E₁ →ₗ[ℂ] E₂) (1 : E₂ →ₗ[ℂ] E₂) = 1 :=
  LinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)

private lemma blockLinMap_mul (Q₁ : E₁ →ₗ[ℂ] E₁) (R₁ : E₂ →ₗ[ℂ] E₁) (S₁ : E₁ →ₗ[ℂ] E₂)
    (T₁ : E₂ →ₗ[ℂ] E₂) (Q₂ : E₁ →ₗ[ℂ] E₁) (R₂ : E₂ →ₗ[ℂ] E₁) (S₂ : E₁ →ₗ[ℂ] E₂)
    (T₂ : E₂ →ₗ[ℂ] E₂) :
    blockLinMap Q₁ R₁ S₁ T₁ * blockLinMap Q₂ R₂ S₂ T₂ =
      blockLinMap (Q₁ ∘ₗ Q₂ + R₁ ∘ₗ S₂) (Q₁ ∘ₗ R₂ + R₁ ∘ₗ T₂)
        (S₁ ∘ₗ Q₂ + T₁ ∘ₗ S₂) (S₁ ∘ₗ R₂ + T₁ ∘ₗ T₂) :=
  LinearMap.ext fun x ↦ by
    change blockLinMap Q₁ R₁ S₁ T₁ (blockLinMap Q₂ R₂ S₂ T₂ x) = _
    exact Prod.ext (by simp; abel) (by simp; abel)

private lemma blockLinMap_eq_iff {Q₁ Q₂ : E₁ →ₗ[ℂ] E₁} {R₁ R₂ : E₂ →ₗ[ℂ] E₁}
    {S₁ S₂ : E₁ →ₗ[ℂ] E₂} {T₁ T₂ : E₂ →ₗ[ℂ] E₂} :
    blockLinMap Q₁ R₁ S₁ T₁ = blockLinMap Q₂ R₂ S₂ T₂ ↔
      Q₁ = Q₂ ∧ R₁ = R₂ ∧ S₁ = S₂ ∧ T₁ = T₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩
  · ext x₁; simpa using congrArg Prod.fst (LinearMap.congr_fun h (x₁, 0))
  · ext x₂; simpa using congrArg Prod.fst (LinearMap.congr_fun h (0, x₂))
  · ext x₁; simpa using congrArg Prod.snd (LinearMap.congr_fun h (x₁, 0))
  · ext x₂; simpa using congrArg Prod.snd (LinearMap.congr_fun h (0, x₂))

/-- Algebraic block Schur criterion: when `Q` is invertible, `blockLinMap Q R S T` is invertible if
and only if its Schur complement `P = T - S ∘ₗ Ring.inverse Q ∘ₗ R` is invertible. -/
theorem isUnit_blockLinMap_iff {Q : E₁ →ₗ[ℂ] E₁} (R : E₂ →ₗ[ℂ] E₁) (S : E₁ →ₗ[ℂ] E₂)
    (T : E₂ →ₗ[ℂ] E₂) (hQ : IsUnit Q) :
    IsUnit (blockLinMap Q R S T) ↔ IsUnit (T - S ∘ₗ Ring.inverse Q ∘ₗ R) := by
  let Qinv : E₁ →ₗ[ℂ] E₁ := Ring.inverse Q
  have hQx (x : E₁) : Q (Qinv x) = x := LinearMap.congr_fun (Ring.mul_inverse_cancel Q hQ) x
  have hQ'x (x : E₁) : Qinv (Q x) = x := LinearMap.congr_fun (Ring.inverse_mul_cancel Q hQ) x
  let P : E₂ →ₗ[ℂ] E₂ := T - S ∘ₗ Qinv ∘ₗ R
  change IsUnit (blockLinMap Q R S T) ↔ IsUnit P
  let L : (E₁ × E₂) →ₗ[ℂ] (E₁ × E₂) := blockLinMap 1 0 (S ∘ₗ Qinv) 1
  let U : (E₁ × E₂) →ₗ[ℂ] (E₁ × E₂) := blockLinMap 1 (Qinv ∘ₗ R) 0 1
  have hL_unit : IsUnit L := isUnit_iff_exists.mpr ⟨blockLinMap 1 0 (-(S ∘ₗ Qinv)) 1,
    by rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
       exact ⟨by ext x; simp, by ext x; simp, by ext x; simp, by ext x; simp⟩,
    by rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
       exact ⟨by ext x; simp, by ext x; simp, by ext x; simp, by ext x; simp⟩⟩
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨blockLinMap 1 (-(Qinv ∘ₗ R)) 0 1,
    by rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
       exact ⟨by ext x; simp, by ext x; simp, by ext x; simp, by ext x; simp⟩,
    by rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
       exact ⟨by ext x; simp, by ext x; simp, by ext x; simp, by ext x; simp⟩⟩
  have hldu : blockLinMap Q R S T = L * blockLinMap Q 0 0 P * U := by
    rw [blockLinMap_mul, blockLinMap_mul, blockLinMap_eq_iff]
    exact ⟨by ext x; simp, by ext x; simp [hQx], by ext x; simp [hQ'x], by ext x; simp [P, hQx]⟩
  rw [hldu, IsUnit.mul_right_iff hU_unit, IsUnit.mul_left_iff hL_unit]
  constructor
  · rintro ⟨v, hv⟩
    let N : (E₁ × E₂) →ₗ[ℂ] (E₁ × E₂) := ↑v⁻¹
    have hN_decomp : N = blockLinMap
        ((LinearMap.fst ℂ E₁ E₂).comp (N.comp (LinearMap.inl ℂ E₁ E₂)))
        ((LinearMap.fst ℂ E₁ E₂).comp (N.comp (LinearMap.inr ℂ E₁ E₂)))
        ((LinearMap.snd ℂ E₁ E₂).comp (N.comp (LinearMap.inl ℂ E₁ E₂)))
        ((LinearMap.snd ℂ E₁ E₂).comp (N.comp (LinearMap.inr ℂ E₁ E₂))) :=
      LinearMap.ext fun x ↦ by
        have h := map_add N (x.1, 0) (0, x.2)
        rw [Prod.mk_add_mk, add_zero, zero_add] at h
        exact Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)
    have hmul : blockLinMap Q 0 0 P * N = 1 := hv ▸ v.mul_inv
    have hinv : N * blockLinMap Q 0 0 P = 1 := hv ▸ v.inv_mul
    rw [hN_decomp, blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff] at hmul hinv
    let Pinv : E₂ →ₗ[ℂ] E₂ := (LinearMap.snd ℂ E₁ E₂).comp (N.comp (LinearMap.inr ℂ E₁ E₂))
    have hP_right : P * Pinv = 1 := by
      have h4 := hmul.2.2.2
      simp only [LinearMap.zero_comp, zero_add] at h4
      exact h4
    have hP_left : Pinv * P = 1 := by
      have h4 := hinv.2.2.2
      simp only [LinearMap.comp_zero, zero_add] at h4
      exact h4
    exact isUnit_iff_exists.mpr ⟨Pinv, hP_right, hP_left⟩
  · rintro ⟨uP, huP⟩
    obtain ⟨uQ, hQ_eq⟩ := hQ
    refine isUnit_iff_exists.mpr ⟨blockLinMap ↑uQ⁻¹ 0 0 ↑uP⁻¹, ?_, ?_⟩
    · rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff, ← hQ_eq, ← huP]
      exact ⟨by simp only [LinearMap.zero_comp, add_zero]; exact uQ.mul_inv,
        by ext x; simp, by ext x; simp,
        by simp only [LinearMap.zero_comp, zero_add]; exact uP.mul_inv⟩
    · rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff, ← hQ_eq, ← huP]
      exact ⟨by simp only [LinearMap.zero_comp, add_zero]; exact uQ.inv_mul,
        by ext x; simp, by ext x; simp,
        by simp only [LinearMap.zero_comp, zero_add]; exact uP.inv_mul⟩

/-- Explicit Schur inverse formula for `blockLinMap Q R S T` when `Q` and `blockLinMap Q R S T` are
invertible. -/
theorem inverse_blockLinMap {Q : E₁ →ₗ[ℂ] E₁} {R : E₂ →ₗ[ℂ] E₁} {S : E₁ →ₗ[ℂ] E₂}
    {T : E₂ →ₗ[ℂ] E₂} (hQ : IsUnit Q) (hU : IsUnit (blockLinMap Q R S T)) :
    let Qinv := Ring.inverse Q
    let P := T - S ∘ₗ Qinv ∘ₗ R
    let Pinv := Ring.inverse P
    Ring.inverse (blockLinMap Q R S T) =
      blockLinMap (Qinv + Qinv ∘ₗ R ∘ₗ Pinv ∘ₗ S ∘ₗ Qinv) (-(Qinv ∘ₗ R ∘ₗ Pinv))
        (-(Pinv ∘ₗ S ∘ₗ Qinv)) Pinv := by
  dsimp only
  let Qinv := Ring.inverse Q
  let P := T - S ∘ₗ Qinv ∘ₗ R
  let Pinv := Ring.inverse P
  have hP : IsUnit P := (isUnit_blockLinMap_iff R S T hQ).mp hU
  have hQx (x : E₁) : Q (Qinv x) = x := LinearMap.congr_fun (Ring.mul_inverse_cancel Q hQ) x
  have hQ'x (x : E₁) : Qinv (Q x) = x := LinearMap.congr_fun (Ring.inverse_mul_cancel Q hQ) x
  have hPy (y : E₂) : T (Pinv y) = S (Qinv (R (Pinv y))) + y := by
    have h : (P ∘ₗ Pinv) y = LinearMap.id y :=
      LinearMap.congr_fun (Ring.mul_inverse_cancel P hP) y
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
    exact sub_eq_iff_eq_add'.mp h
  have hPy' (y : E₂) : Pinv (T y) = Pinv (S (Qinv (R y))) + y := by
    have h : (Pinv ∘ₗ P) y = LinearMap.id y :=
      LinearMap.congr_fun (Ring.inverse_mul_cancel P hP) y
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply] at h
    exact sub_eq_iff_eq_add'.mp h
  let cand := blockLinMap (Qinv + Qinv ∘ₗ R ∘ₗ Pinv ∘ₗ S ∘ₗ Qinv) (-(Qinv ∘ₗ R ∘ₗ Pinv))
    (-(Pinv ∘ₗ S ∘ₗ Qinv)) Pinv
  have hright : blockLinMap Q R S T * cand = 1 := by
    rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
    refine ⟨by ext z; simp [hQx], by ext z; simp [hQx], ?_, by ext z; simp [hPy]⟩
    ext z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, map_add, map_neg, hPy]
    abel
  have hleft : cand * blockLinMap Q R S T = 1 := by
    rw [blockLinMap_mul, ← blockLinMap_one, blockLinMap_eq_iff]
    refine ⟨by ext z; simp [hQ'x], ?_, by ext z; simp [hQ'x], by ext z; simp [hPy']⟩
    ext z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, map_add, hPy']
    abel
  let u : ((E₁ × E₂) →ₗ[ℂ] (E₁ × E₂))ˣ := ⟨blockLinMap Q R S T, cand, hright, hleft⟩
  exact Ring.inverse_unit u

end AlgebraicBlock

section BoundedBlockOp

variable {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Bounded block Schur criterion on `WithLp 2 (E₁ × E₂)`: when `Q` is invertible,
`ContinuousLinearMap.blockOp Q R S T` is invertible if and only if
`T - S ∘L Ring.inverse Q ∘L R` is invertible. -/
theorem isUnit_blockOp_iff {Q : E₁ →L[ℂ] E₁} (R : E₂ →L[ℂ] E₁) (S : E₁ →L[ℂ] E₂)
    (T : E₂ →L[ℂ] E₂) (hQ : IsUnit Q) :
    IsUnit (ContinuousLinearMap.blockOp Q R S T) ↔ IsUnit (T - S ∘L Ring.inverse Q ∘L R) :=
  ContinuousLinearMap.isUnit_blockOp_iff_of_inverse11 R S T
    (Ring.mul_inverse_cancel Q hQ) (Ring.inverse_mul_cancel Q hQ)

/-- Explicit Schur inverse formula for `ContinuousLinearMap.blockOp Q R S T` on
`WithLp 2 (E₁ × E₂)` when `Q` and `blockOp Q R S T` are invertible. -/
theorem inverse_blockOp {Q : E₁ →L[ℂ] E₁} {R : E₂ →L[ℂ] E₁} {S : E₁ →L[ℂ] E₂}
    {T : E₂ →L[ℂ] E₂} (hQ : IsUnit Q) (hU : IsUnit (ContinuousLinearMap.blockOp Q R S T)) :
    let Qinv := Ring.inverse Q
    let P := T - S ∘L Qinv ∘L R
    let Pinv := Ring.inverse P
    Ring.inverse (ContinuousLinearMap.blockOp Q R S T) =
      ContinuousLinearMap.blockOp (Qinv + Qinv ∘L R ∘L Pinv ∘L S ∘L Qinv)
        (-(Qinv ∘L R ∘L Pinv)) (-(Pinv ∘L S ∘L Qinv)) Pinv := by
  dsimp only
  let Qinv := Ring.inverse Q
  let P := T - S ∘L Qinv ∘L R
  let Pinv := Ring.inverse P
  have hP : IsUnit P := (isUnit_blockOp_iff R S T hQ).mp hU
  have hright : ContinuousLinearMap.blockOp Q R S T *
      ContinuousLinearMap.opSchurInv11 Qinv R S Pinv = 1 :=
    ContinuousLinearMap.blockOp_comp_opSchurInv11 (Ring.mul_inverse_cancel Q hQ)
      (Ring.mul_inverse_cancel P hP)
  have hleft : ContinuousLinearMap.opSchurInv11 Qinv R S Pinv *
      ContinuousLinearMap.blockOp Q R S T = 1 :=
    ContinuousLinearMap.opSchurInv11_comp_blockOp (Ring.inverse_mul_cancel Q hQ)
      (Ring.inverse_mul_cancel P hP)
  let u : (WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))ˣ :=
    ⟨ContinuousLinearMap.blockOp Q R S T,
      ContinuousLinearMap.opSchurInv11 Qinv R S Pinv, hright, hleft⟩
  exact Ring.inverse_unit u

end BoundedBlockOp

end BlockInversion

/-! ### Nilpotency of `Z * A * C` Under `C * Z = 0` and Off-Diagonal Hadamard Annihilators -/

section NilpotentHadamard

/-- In any ring `V`, if `c * z = 0`, then `(z * a * c) ^ 2 = 0` and `z * a * c` is nilpotent for
every `a : V`. -/
theorem sq_eq_zero_and_isNilpotent_of_mul_eq_zero {V : Type*} [Ring V] {z c : V}
    (hcz : c * z = 0) (a : V) :
    (z * a * c) ^ 2 = 0 ∧ IsNilpotent (z * a * c) := by
  have hsq : (z * a * c) ^ 2 = 0 := by
    calc
      (z * a * c) ^ 2 = z * a * (c * z) * a * c := by rw [sq]; simp [mul_assoc]
      _ = 0 := by rw [hcz]; simp
  exact ⟨hsq, ⟨2, hsq⟩⟩

/-- For any basis `b` of `ℂ^n` and operators `Z C : End(ℂ^n)` satisfying `C * Z = 0`,
`frakSCMod (hadamardModOfBasis b (offDiagOnesMatrix n)) C Z = frakSC C Z`. -/
theorem frakSCMod_hadamardModOfBasis_offDiagOnes_eq_frakSC {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {Z C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hCZ : C * Z = 0) :
    frakSCMod (hadamardModOfBasis b (offDiagOnesMatrix n)) C Z = frakSC C Z := by
  ext A
  simp only [mem_frakSCMod_iff, mem_frakSC_iff]
  refine ⟨fun hJ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (Z * A * C).toLinearMap
  have hoff : ∀ i j : Fin n, i ≠ j → M i j = 0 := fun i j hij ↦ by
    have hm := congrArg (LinearMap.toMatrix b b ∘ ContinuousLinearMap.toLinearMap) hJ
    simpa [M, hij] using congrFun (congrFun hm i) j
  have hsq : M * M = 0 := by
    have hZAC : (Z * A * C) * (Z * A * C) = 0 := by
      simpa [sq] using (sq_eq_zero_and_isNilpotent_of_mul_eq_zero hCZ A).1
    change LinearMap.toMatrix b b (Z * A * C).toLinearMap *
        LinearMap.toMatrix b b (Z * A * C).toLinearMap = 0
    rw [← LinearMap.toMatrix_mul, ← ContinuousLinearMap.toLinearMap_mul, hZAC]
    simp
  have hM_zero : M = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hdiag_sq : (M * M) i i = 0 := by simp [hsq]
      rw [Matrix.mul_apply, Finset.sum_eq_single i
        (fun k _ hki ↦ by rw [hoff k i hki, mul_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), mul_eq_zero, or_self] at hdiag_sq
      exact hdiag_sq
    · exact hoff i j hij
  exact ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrix b b).injective (by simpa [M] using hM_zero))

/-- For `Z C : End(ℂ^n)` satisfying `C * Z = 0`, `frakSCMod (hadamardStdMod J) C Z = frakSC C Z`. -/
theorem frakSCMod_offDiagOnes_eq_frakSC {n : ℕ}
    {Z C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hCZ : C * Z = 0) :
    frakSCMod (hadamardStdMod (offDiagOnesMatrix n)) C Z = frakSC C Z :=
  frakSCMod_hadamardModOfBasis_offDiagOnes_eq_frakSC
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis hCZ

end NilpotentHadamard

end

end Papers.arxiv_2410_19161
