module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.FaithfulReduction
public import PaperLib.Algebra.Lie.OuterAction
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Applications to Reductive Lie Algebras (`arXiv:2407.05581` §4.2)

Formalizes Section 4.2 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), characterizing all symmetric biderivations on
`1`-dimensional central extensions `g = g₀ ⊕ ℂ c` of a finite-dimensional complex semisimple
Lie algebra `g₀`, on canonical reductive Lie algebras (`HasCentralRadical ℂ g`) with
`finrank ℂ (center ℂ g) = 1`, and on direct products `g₀ × LieAlgebra.AbelianLie ℂ`.

## Main declarations

- `Papers.arxiv_2407_05581.reductiveCentralCoord`,
  `Papers.arxiv_2407_05581.reductiveCentralBiderivation`: the linear central coordinate along
  `c` in `g = g₀ ⊕ ℂ c` and the explicit family of symmetric biderivations
  `(x + μ₁ c, y + μ₂ c) ↦ (λ μ₁ μ₂) c`.
- `Papers.arxiv_2407_05581.isSymmetricBiderivation_reductiveCentralBiderivation`,
  `Papers.arxiv_2407_05581.isSymmetricBiderivation_reductive_exists_unique`,
  `Papers.arxiv_2407_05581.isSymmetricBiderivation_reductive_iff`: complete classification of
  symmetric biderivations on `g = g₀ ⊕ ℂ c`.
- `Papers.arxiv_2407_05581.isSymmetricBiderivation_of_hasCentralRadical_finrank_center_eq_one`:
  specialization to any finite-dimensional complex reductive Lie algebra (`HasCentralRadical`)
  with `1`-dimensional center via `TauCeti.isCompl_center_derivedSeries`.
- `Papers.arxiv_2407_05581.isSymmetricBiderivation_semisimple_prod_abelianLie_iff`:
  characterization on the direct product `g₀ × LieAlgebra.AbelianLie ℂ`.

## Source correspondence

- Section 4.2 (`main.tex`, lines 562–593):
  `reductiveCentralBiderivation`, `isSymmetricBiderivation_reductiveCentralBiderivation`,
  `isSymmetricBiderivation_reductive_exists_unique`, `isSymmetricBiderivation_reductive_iff`,
  `isSymmetricBiderivation_of_hasCentralRadical_finrank_center_eq_one`,
  `isSymmetricBiderivation_semisimple_prod_abelianLie_iff`.

## Formalization notes

In Section 4.2 (`main.tex`, line 590), the theorem statement prints
`δ(x + μ₁ c, y + μ₁ c) = λ μ₁ μ₂ c` as a typographical slip for `y + μ₂ c` (matching line 583).
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti

private theorem isSemisimple_of_equiv {K L L' : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
    [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L'] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.IsSemisimple K L' := by
  have _instK : LieAlgebra.IsKilling K L := isKilling_of_isSemisimple
  have _instK' : LieAlgebra.IsKilling K L' := LieAlgebra.isKilling_of_equiv e
  exact inferInstance

/-! ### Section 4.2: Reductive Lie algebras -/

section Reductive

section InternalCentralExtension

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The linear coordinate onto `ℂ` along the central generator `c` in a decomposition
`g = g₀ ⊕ ℂ c`. -/
noncomputable def reductiveCentralCoord (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) : g →ₗ[ℂ] ℂ :=
  (LinearEquiv.toSpanNonzeroSingleton ℂ g c hc0).symm.toLinearMap.comp
    ((Submodule.span ℂ {c}).projectionOnto g₀.toSubmodule hcompl.symm)

theorem reductiveCentralCoord_def (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) :
    reductiveCentralCoord g₀ c hc0 hcompl =
      (LinearEquiv.toSpanNonzeroSingleton ℂ g c hc0).symm.toLinearMap.comp
        ((Submodule.span ℂ {c}).projectionOnto g₀.toSubmodule hcompl.symm) := by
  rfl

@[simp]
theorem reductiveCentralCoord_mem_subalgebra (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) {x : g} (hx : x ∈ g₀) :
    reductiveCentralCoord g₀ c hc0 hcompl x = 0 := by
  rw [reductiveCentralCoord_def, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_right hcompl.symm ⟨x, hx⟩, map_zero]

@[simp]
theorem reductiveCentralCoord_self (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) :
    reductiveCentralCoord g₀ c hc0 hcompl c = 1 := by
  rw [reductiveCentralCoord_def, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hproj : (Submodule.span ℂ {c}).projectionOnto g₀.toSubmodule hcompl.symm c =
      LinearEquiv.toSpanNonzeroSingleton ℂ g c hc0 1 := by
    apply Subtype.ext
    change ((Submodule.span ℂ {c}).projection g₀.toSubmodule hcompl.symm c) = (1 : ℂ) • c
    rw [one_smul]
    exact Submodule.projection_apply_of_mem_left hcompl.symm (Submodule.subset_span rfl)
  rw [hproj, LinearEquiv.symm_apply_apply]

theorem reductiveCentralCoord_smul_self (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (μ : ℂ) :
    reductiveCentralCoord g₀ c hc0 hcompl (μ • c) = μ := by
  simp

theorem reductiveCentralCoord_add_smul (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (x : g₀) (μ : ℂ) :
    reductiveCentralCoord g₀ c hc0 hcompl (x.1 + μ • c) = μ := by
  simp

@[simp]
theorem reductiveCentralCoord_bracket (g₀ : LieSubalgebra ℂ g) {c : g}
    (hc : c ∈ LieAlgebra.center ℂ g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (u v : g) :
    reductiveCentralCoord g₀ c hc0 hcompl ⁅u, v⁆ = 0 := by
  have hmem (z : g) : ∃ x ∈ g₀, ∃ μ : ℂ, z = x + μ • c := by
    have hz : z ∈ g₀.toSubmodule ⊔ Submodule.span ℂ {c} := by
      rw [hcompl.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, w, hw, rfl⟩
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨x, hx, μ, rfl⟩
  obtain ⟨x₁, hx₁, μ₁, rfl⟩ := hmem u
  obtain ⟨x₂, hx₂, μ₂, rfl⟩ := hmem v
  have hc_left (w : g) : ⁅c, w⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℂ g g c).mp hc w, neg_zero]
  have hc_right (w : g) : ⁅w, c⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ g g c).mp hc w
  have hbr : ⁅x₁ + μ₁ • c, x₂ + μ₂ • c⁆ = ⁅x₁, x₂⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, hc_left, hc_right, smul_zero, add_zero]
  rw [hbr]
  exact reductiveCentralCoord_mem_subalgebra g₀ c hc0 hcompl (g₀.lie_mem hx₁ hx₂)

/-- The symmetric biderivation on a `1`-dimensional central extension `g = g₀ ⊕ ℂ c`
associated to `lam : ℂ`, sending `(x + μ₁ • c, y + μ₂ • c) ↦ (lam * μ₁ * μ₂) • c`. -/
noncomputable def reductiveCentralBiderivation (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (lam : ℂ) :
    g →ₗ[ℂ] g →ₗ[ℂ] g :=
  let φ := reductiveCentralCoord g₀ c hc0 hcompl
  LinearMap.mk₂ ℂ (fun u v ↦ (lam * φ u * φ v) • c)
    (fun u₁ u₂ v ↦ by simp only [map_add]; module)
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul]; module)
    (fun u v₁ v₂ ↦ by simp only [map_add]; module)
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul]; module)

@[simp, grind =]
theorem reductiveCentralBiderivation_apply (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (lam : ℂ) (u v : g) :
    reductiveCentralBiderivation g₀ c hc0 hcompl lam u v =
      (lam * reductiveCentralCoord g₀ c hc0 hcompl u *
        reductiveCentralCoord g₀ c hc0 hcompl v) • c := by
  simp [reductiveCentralBiderivation]

theorem reductiveCentralBiderivation_add_smul (g₀ : LieSubalgebra ℂ g) (c : g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (lam : ℂ)
    (x y : g₀) (μ₁ μ₂ : ℂ) :
    reductiveCentralBiderivation g₀ c hc0 hcompl lam (x.1 + μ₁ • c) (y.1 + μ₂ • c) =
      (lam * μ₁ * μ₂) • c := by
  simp only [reductiveCentralBiderivation_apply, reductiveCentralCoord_add_smul]

theorem isSymmetricBiderivation_reductiveCentralBiderivation (g₀ : LieSubalgebra ℂ g) {c : g}
    (hc : c ∈ LieAlgebra.center ℂ g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c})) (lam : ℂ) :
    IsSymmetricBiderivation (reductiveCentralBiderivation g₀ c hc0 hcompl lam) := by
  refine isSymmetricBiderivation_of_left_of_symm (fun u v w ↦ ?_) (fun u v ↦ ?_)
  · have hc_right (z : g) : ⁅z, c⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ g g c).mp hc z
    simp only [reductiveCentralBiderivation_apply,
      reductiveCentralCoord_bracket g₀ hc hc0 hcompl u v, mul_zero, zero_mul, zero_smul,
      lie_smul, hc_right, smul_zero, sub_self]
  · simp only [reductiveCentralBiderivation_apply]
    ring_nf

/-- Forward characterization for symmetric biderivations on a `1`-dimensional central extension
`g = g₀ ⊕ ℂ c` with `g₀` semisimple (`main.tex` §4.2). -/
theorem isSymmetricBiderivation_reductive_exists_unique [FiniteDimensional ℂ g]
    (g₀ : LieSubalgebra ℂ g) [LieAlgebra.IsSemisimple ℂ g₀]
    {c : g} (hc : c ∈ LieAlgebra.center ℂ g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c}))
    {δ : g →ₗ[ℂ] g →ₗ[ℂ] g} (hδ : IsSymmetricBiderivation δ) :
    ∃! lam : ℂ,
      (∀ (x y : g₀) (μ₁ μ₂ : ℂ), δ (x.1 + μ₁ • c) (y.1 + μ₂ • c) = (lam * μ₁ * μ₂) • c) ∧
        δ = reductiveCentralBiderivation g₀ c hc0 hcompl lam := by
  have hg₀_left (x : g₀) (z : g) : δ x.1 z = 0 :=
    symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero g₀ hδ x.2 z
  have hg₀_right (z : g) (y : g₀) : δ z y.1 = 0 := by
    rw [(isSymmetricBiderivation_iff.mp hδ).2 z y.1]
    exact hg₀_left y z
  have hcc_mem : δ c c ∈ Submodule.span ℂ {c} := by
    have htop : δ c c ∈ g₀.toSubmodule ⊔ Submodule.span ℂ {c} := by
      rw [hcompl.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨w, hw, z, hz, hwz⟩
    have hw_cent : (⟨w, hw⟩ : g₀) ∈ LieAlgebra.center ℂ g₀ := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro u
      ext
      change ⁅u.1, w⁆ = 0
      have h0 : ⁅u.1, δ c c⁆ = 0 := by
        have hbid := isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1
        have hleib := hbid.1 u.1 c c
        have huc : ⁅u.1, c⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ g g c).mp hc u.1
        rw [huc, map_zero, LinearMap.zero_apply, hg₀_left u c, lie_zero, sub_zero] at hleib
        exact hleib.symm
      have hz_cent : ⁅u.1, z⁆ = 0 := by
        obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [lie_smul, (LieModule.mem_maxTrivSubmodule ℂ g g c).mp hc u.1, smul_zero]
      rw [← hwz, lie_add, hz_cent, add_zero] at h0
      exact h0
    have _inst_triv : LieAlgebra.HasTrivialRadical ℂ g₀ := inferInstance
    have hw0 : (⟨w, hw⟩ : g₀) = 0 := by
      rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hw_cent
    have hw0' : w = 0 := congrArg Subtype.val hw0
    rwa [← hwz, hw0', zero_add]
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hcc_mem
  refine ⟨lam, ⟨fun x y μ₁ μ₂ ↦ ?_, ?_⟩, fun lam' ⟨hlam', _⟩ ↦ ?_⟩
  · simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hg₀_left x y.1, hg₀_left x c, hg₀_right c y, smul_zero, add_zero, zero_add, ← hlam]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · ext u v
    have hmem (z : g) : ∃ x : g₀, ∃ μ : ℂ, z = x.1 + μ • c := by
      have hz : z ∈ g₀.toSubmodule ⊔ Submodule.span ℂ {c} := by
        rw [hcompl.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨x, hx, w, hw, rfl⟩
      obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨⟨x, hx⟩, μ, rfl⟩
    obtain ⟨x, μ₁, rfl⟩ := hmem u
    obtain ⟨y, μ₂, rfl⟩ := hmem v
    rw [reductiveCentralBiderivation_add_smul]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hg₀_left x y.1, hg₀_left x c, hg₀_right c y, smul_zero, add_zero, zero_add, ← hlam]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · have h1 := hlam' 0 0 1 1
    simp only [ZeroMemClass.coe_zero, one_smul, zero_add, mul_one] at h1
    exact smul_left_injective ℂ hc0 (h1.symm.trans hlam.symm)

/-- **Characterization of symmetric biderivations on a `1`-dimensional central extension**
`g = g₀ ⊕ ℂ c` with `g₀` semisimple (`main.tex` §4.2). -/
theorem isSymmetricBiderivation_reductive_iff [FiniteDimensional ℂ g]
    (g₀ : LieSubalgebra ℂ g) [LieAlgebra.IsSemisimple ℂ g₀]
    {c : g} (hc : c ∈ LieAlgebra.center ℂ g) (hc0 : c ≠ 0)
    (hcompl : IsCompl g₀.toSubmodule (Submodule.span ℂ {c}))
    (δ : g →ₗ[ℂ] g →ₗ[ℂ] g) :
    IsSymmetricBiderivation δ ↔
      ∃ lam : ℂ, ∀ (x y : g₀) (μ₁ μ₂ : ℂ),
        δ (x.1 + μ₁ • c) (y.1 + μ₂ • c) = (lam * μ₁ * μ₂) • c := by
  constructor
  · intro hδ
    obtain ⟨lam, ⟨hlam, _⟩, _⟩ :=
      isSymmetricBiderivation_reductive_exists_unique g₀ hc hc0 hcompl hδ
    exact ⟨lam, hlam⟩
  · rintro ⟨lam, hlam⟩
    have heq : δ = reductiveCentralBiderivation g₀ c hc0 hcompl lam := by
      ext u v
      have hmem (z : g) : ∃ x : g₀, ∃ μ : ℂ, z = x.1 + μ • c := by
        have hz : z ∈ g₀.toSubmodule ⊔ Submodule.span ℂ {c} := by
          rw [hcompl.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨x, hx, w, hw, rfl⟩
        obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨⟨x, hx⟩, μ, rfl⟩
      obtain ⟨x, μ₁, rfl⟩ := hmem u
      obtain ⟨y, μ₂, rfl⟩ := hmem v
      rw [hlam x y μ₁ μ₂, reductiveCentralBiderivation_add_smul]
    rw [heq]
    exact isSymmetricBiderivation_reductiveCentralBiderivation g₀ hc hc0 hcompl lam

end InternalCentralExtension

section CanonicalReductive

/-- **Characterization of symmetric biderivations on a reductive Lie algebra with `1`-dimensional
center**, using `TauCeti.isCompl_center_derivedSeries` and `TauCeti.isKilling_derivedSeries`. -/
theorem isSymmetricBiderivation_of_hasCentralRadical_finrank_center_eq_one
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.HasCentralRadical ℂ g]
    (hdim : Module.finrank ℂ (LieAlgebra.center ℂ g) = 1)
    {c : g} (hc : c ∈ LieAlgebra.center ℂ g) (hc0 : c ≠ 0)
    (δ : g →ₗ[ℂ] g →ₗ[ℂ] g) :
    IsSymmetricBiderivation δ ↔
      ∃ lam : ℂ, ∀ (x y : LieAlgebra.derivedSeries ℂ g 1) (μ₁ μ₂ : ℂ),
        δ (x.1 + μ₁ • c) (y.1 + μ₂ • c) = (lam * μ₁ * μ₂) • c := by
  have hc_span : (LieAlgebra.center ℂ g).toSubmodule = Submodule.span ℂ {c} := by
    have hc_sub_ne : (⟨c, hc⟩ : LieAlgebra.center ℂ g) ≠ 0 := by
      intro h; exact hc0 (congrArg Subtype.val h)
    have htop := (finrank_eq_one_iff_of_ne_zero (⟨c, hc⟩ : LieAlgebra.center ℂ g) hc_sub_ne).mp
      hdim
    ext x
    constructor
    · intro hx
      have hx_top : (⟨x, hx⟩ : LieAlgebra.center ℂ g) ∈
          Submodule.span ℂ ({(⟨c, hc⟩ : LieAlgebra.center ℂ g)} : Set (LieAlgebra.center ℂ g)) :=
        by rw [htop]; trivial
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hx_top
      exact Submodule.mem_span_singleton.mpr ⟨μ, congrArg Subtype.val hμ⟩
    · intro hx
      obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact (LieAlgebra.center ℂ g).smul_mem μ hc
  have hcompl_ideal : IsCompl (LieAlgebra.center ℂ g) (LieAlgebra.derivedSeries ℂ g 1) :=
    TauCeti.isCompl_center_derivedSeries ℂ g
  have hcompl_sub :
      IsCompl (LieAlgebra.derivedSeries ℂ g 1).toLieSubalgebra.toSubmodule
        (Submodule.span ℂ {c}) := by
    rw [← hc_span, LieIdeal.toLieSubalgebra_toSubmodule]
    exact (LieSubmodule.isCompl_toSubmodule.mpr hcompl_ideal).symm
  have _instKilling : LieAlgebra.IsKilling ℂ (LieAlgebra.derivedSeries ℂ g 1) :=
    TauCeti.isKilling_derivedSeries
  let e : ↥(LieAlgebra.derivedSeries ℂ g 1) ≃ₗ⁅ℂ⁆
      ↥(LieAlgebra.derivedSeries ℂ g 1).toLieSubalgebra :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have _instKilling' :
      LieAlgebra.IsKilling ℂ ↥(LieAlgebra.derivedSeries ℂ g 1).toLieSubalgebra :=
    LieAlgebra.isKilling_of_equiv e
  have _instSemi :
      LieAlgebra.IsSemisimple ℂ ↥(LieAlgebra.derivedSeries ℂ g 1).toLieSubalgebra :=
    inferInstance
  have hiff := isSymmetricBiderivation_reductive_iff
    (LieAlgebra.derivedSeries ℂ g 1).toLieSubalgebra hc hc0 hcompl_sub δ
  refine hiff.trans ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam, fun x y μ₁ μ₂ ↦ ?_⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨lam, fun x y μ₁ μ₂ ↦ ?_⟩⟩
  · exact hlam ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ μ₁ μ₂
  · exact hlam ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ μ₁ μ₂

end CanonicalReductive

section AbelianProd

/-- Direct product characterization of symmetric biderivations on
`g₀ × LieAlgebra.AbelianLie ℂ` for any finite-dimensional complex semisimple Lie algebra `g₀`
(`main.tex` §4.2). -/
theorem isSymmetricBiderivation_semisimple_prod_abelianLie_iff
    {g₀ : Type*} [LieRing g₀] [LieAlgebra ℂ g₀] [FiniteDimensional ℂ g₀]
    [LieAlgebra.IsSemisimple ℂ g₀]
    (δ : (g₀ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ]
      (g₀ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ] (g₀ × LieAlgebra.AbelianLie ℂ)) :
    IsSymmetricBiderivation δ ↔
      ∃ lam : ℂ, ∀ (x y : g₀) (μ₁ μ₂ : ℂ),
        δ (x, ⟨μ₁⟩) (y, ⟨μ₂⟩) = (0, ⟨lam * μ₁ * μ₂⟩) := by
  have _instFin : FiniteDimensional ℂ (LieAlgebra.AbelianLie ℂ) :=
    (LieAlgebra.AbelianLie.linearEquiv ℂ ℂ).finiteDimensional
  let g₀Sub : LieSubalgebra ℂ (g₀ × LieAlgebra.AbelianLie ℂ) :=
    (LieHom.inl ℂ g₀ (LieAlgebra.AbelianLie ℂ)).range
  let e : g₀ ≃ₗ⁅ℂ⁆ g₀Sub :=
    LieHom.equivRangeOfInjective _ LieHom.inl_injective
  have _instSemi : LieAlgebra.IsSemisimple ℂ g₀Sub := isSemisimple_of_equiv e
  let c : g₀ × LieAlgebra.AbelianLie ℂ := (0, ⟨1⟩)
  have hc : c ∈ LieAlgebra.center ℂ (g₀ × LieAlgebra.AbelianLie ℂ) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro ⟨y, μ⟩
    ext <;> simp [c]
  have hc0 : c ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = 0 := congrArg (fun p : g₀ × LieAlgebra.AbelianLie ℂ ↦ p.2.val) h
    exact one_ne_zero h1
  have hcompl : IsCompl g₀Sub.toSubmodule (Submodule.span ℂ {c}) := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun p hp ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun p _ ↦ ?_)⟩
    · rcases hp with ⟨hp1, hp2⟩
      obtain ⟨x, hx⟩ := hp1
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hp2
      have hfst : p.1 = 0 := by
        have := congrArg Prod.fst hμ
        simpa [c] using this.symm
      have hsnd : p.2 = 0 := by
        have := congrArg Prod.snd hx
        simpa [LieHom.inl_apply] using this.symm
      exact Prod.ext hfst hsnd
    · refine Submodule.mem_sup.mpr ⟨(p.1, 0), ⟨p.1, rfl⟩, (0, p.2), ?_, ?_⟩
      · refine Submodule.mem_span_singleton.mpr ⟨p.2.val, ?_⟩
        ext <;> simp [c]
      · ext <;> simp
  rw [isSymmetricBiderivation_reductive_iff g₀Sub hc hc0 hcompl δ]
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun x y μ₁ μ₂ ↦ ?_⟩
    have hx := hlam ⟨(x, 0), ⟨x, rfl⟩⟩ ⟨(y, 0), ⟨y, rfl⟩⟩ μ₁ μ₂
    have heq1 : (x, (0 : LieAlgebra.AbelianLie ℂ)) + μ₁ • c = (x, ⟨μ₁⟩) := by
      ext <;> simp [c]
    have heq2 : (y, (0 : LieAlgebra.AbelianLie ℂ)) + μ₂ • c = (y, ⟨μ₂⟩) := by
      ext <;> simp [c]
    have heq3 : (lam * μ₁ * μ₂) • c = ((0 : g₀), ⟨lam * μ₁ * μ₂⟩) := by
      ext <;> simp [c]
    rwa [heq1, heq2, heq3] at hx
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun x y μ₁ μ₂ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := x.2
    obtain ⟨y₀, hy₀⟩ := y.2
    have hx_eq : x.1 = (x₀, 0) := hx₀.symm
    have hy_eq : y.1 = (y₀, 0) := hy₀.symm
    have heq1 : x.1 + μ₁ • c = (x₀, ⟨μ₁⟩) := by rw [hx_eq]; ext <;> simp [c]
    have heq2 : y.1 + μ₂ • c = (y₀, ⟨μ₂⟩) := by rw [hy_eq]; ext <;> simp [c]
    have heq3 : (lam * μ₁ * μ₂) • c = ((0 : g₀), ⟨lam * μ₁ * μ₂⟩) := by
      ext <;> simp [c]
    rw [heq1, heq2, heq3, hlam x₀ y₀ μ₁ μ₂]

end AbelianProd

section NonVacuity

/-- **Non-vacuity witness** on `sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ`: taking `lam = 1` produces
a genuinely **nonzero** symmetric biderivation sending `((0, 1), (0, 1))` to `(0, 1)`, witnessing
that non-semisimple reductive Lie algebras admit nontrivial symmetric biderivations. -/
theorem reductive_sl2_prod_abelianLie_witness :
    ∃ δ : (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ]
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ]
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ),
      IsSymmetricBiderivation δ ∧ δ ≠ 0 ∧ δ (0, ⟨1⟩) (0, ⟨1⟩) = (0, ⟨1⟩) := by
  have _instKill : LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    isKilling_sl2C
  have _instSemi : LieAlgebra.IsSemisimple ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    inferInstance
  let δ : (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ]
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ) →ₗ[ℂ]
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ) :=
    LinearMap.mk₂ ℂ (fun u v ↦ (0, ⟨u.2.val * v.2.val⟩))
      (fun _ _ _ ↦ Prod.ext (by simp) (LieAlgebra.AbelianLie.ext (by simp [add_mul])))
      (fun _ _ _ ↦ Prod.ext (by simp) (LieAlgebra.AbelianLie.ext (by simp [mul_assoc])))
      (fun _ _ _ ↦ Prod.ext (by simp) (LieAlgebra.AbelianLie.ext (by simp [mul_add])))
      (fun _ _ _ ↦ Prod.ext (by simp) (LieAlgebra.AbelianLie.ext (by simp [mul_left_comm])))
  have hδ : IsSymmetricBiderivation δ := by
    rw [isSymmetricBiderivation_semisimple_prod_abelianLie_iff]
    refine ⟨1, fun x y μ₁ μ₂ ↦ ?_⟩
    exact Prod.ext (by simp [δ]) (LieAlgebra.AbelianLie.ext (by simp [δ]))
  refine ⟨δ, hδ, fun h0 ↦ ?_, Prod.ext (by simp [δ]) (LieAlgebra.AbelianLie.ext (by simp [δ]))⟩
  have hval := LinearMap.congr_fun (LinearMap.congr_fun h0 (0, ⟨1⟩)) (0, ⟨1⟩)
  have h1 : (1 : ℂ) = 0 := by
    simpa [δ] using congrArg
      (fun p : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ ↦ p.2.val) hval
  exact one_ne_zero h1

end NonVacuity

end Reductive

end Papers.arxiv_2407_05581

