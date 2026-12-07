module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v2),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_17340.LieDModuleN2
public import Papers.arxiv_2402_17340.RealOrbits
public import Papers.arxiv_2402_17340.WirtingerDModule
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Relatively Invariant Distributions and Solution Spaces for $n = 2$

Formalization of Section 2.5 of Hiroyuki Ochiai, *A D-module approach to invariant distributions
with finitely many orbits* (`arXiv:2402.17340v2`), under standard Lean axioms:

- Abstract and distributional solution-space inclusion square (`main.tex` Theorem on lines
  579–595), including the $\bigoplus_{l \in \mathbb{N}}$ direct-sum independence of both
  $(\rho - \chi_l)(\mathfrak{h}_1)$- and $\mathcal{I}_{1l}$-solution spaces and the
  $\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, \cdot)$ identification.
- Wirtinger $\mathcal{D}$-module action on $\mathcal{D}'(X_\mathbb{R})$ via
  `xRealEquiv : XReal ≃L[ℝ] (Fin 2 → ℂ)`, the Dirac hyperplane distribution
  $\delta(z_2, \overline{z_2})$, and the injective $\mathcal{D}$-module homomorphism
  $\mathcal{B}_{Y|X} \hookrightarrow \mathcal{D}'(X_\mathbb{R})$.
- Tauchi's family of distributions
  $T_2^l = z_1^l \partial_{z_2}^l \delta(z_2, \overline{z_2}) =
  (z_1 \partial_{z_2})^l \delta(z_2, \overline{z_2})$ (`tauchiT2`), proof that each
  $T_2^l \in \mathrm{Sol}(\mathcal{I}_{1l})$ is nonzero, linear independence of
  $\{T_2^l\}_{l \in \mathbb{N}}$, relative invariance under $\mathfrak{h}_1$,
  $\mathfrak{h}_{1\mathbb{R}}$, $\mathfrak{h}_3$, and $\mathfrak{h}_{3\mathbb{R}}$ with
  characters $\chi_l$ and $\chi$, and exact distributional support
  $\mathrm{supp}(T_2^l) = \overline{O_{11\mathbb{R}}} = O_{11\mathbb{R}} \cup O_{00\mathbb{R}}$.

## Main declarations

- `Papers.arxiv_2402_17340.solH3N2`, `Papers.arxiv_2402_17340.solI3N2`,
  `Papers.arxiv_2402_17340.solH1N2`, `Papers.arxiv_2402_17340.solI1N2`,
  `Papers.arxiv_2402_17340.iSupIndep_solH1N2`, `Papers.arxiv_2402_17340.iSupIndep_solI1N2`,
  `Papers.arxiv_2402_17340.diagram_solutionSpaces_n2`,
  `Papers.arxiv_2402_17340.homQuotientEquivSolSpace_M1N2`.
- `Papers.arxiv_2402_17340.xRealEquiv`, `Papers.arxiv_2402_17340.instModuleWeylN2Dist`,
  `Papers.arxiv_2402_17340.deltaZ2ConjDist`, `Papers.arxiv_2402_17340.byxN2ToDist`,
  `Papers.arxiv_2402_17340.injective_byxN2ToDist`.
- `Papers.arxiv_2402_17340.tauchiT2`, `Papers.arxiv_2402_17340.tauchiT2_eq_pow_mul`,
  `Papers.arxiv_2402_17340.tauchiT2_eq_byxN2ToDist`,
  `Papers.arxiv_2402_17340.tauchiT2_ne_zero`,
  `Papers.arxiv_2402_17340.linearIndependent_tauchiT2`,
  `Papers.arxiv_2402_17340.dsupport_tauchiT2_eq`,
  `Papers.arxiv_2402_17340.tauchiT2_mem_solI1N2`,
  `Papers.arxiv_2402_17340.tauchiT2_relInvariant_h1Real`,
  `Papers.arxiv_2402_17340.tauchiT2_relInvariant_h3Real`,
  `Papers.arxiv_2402_17340.diagram_solutionSpaces_n2_dist`.

## Source correspondence

- `main.tex` (§2.5, lines 574–617; Theorem on lines 579–595 and
  Proposition on lines 607–613).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17340

open LineDeriv MeasureTheory
open scoped Distributions DirectSum Topology Papers.arxiv_2402_17340

/-! ### Abstract solution-space diagram theorem for $n = 2$ (`main.tex` L579–595) -/

section AbstractDiagramN2

variable (F : Type*) [AddCommGroup F] [Module (WeylAlgebra ℂ (Fin 4)) F] [Module ℂ F]
  [IsScalarTower ℂ (WeylAlgebra ℂ (Fin 4)) F]

/-- Solutions in `F` to the $(\rho - \chi)(\mathfrak{h}_3)$ system for $n = 2$. -/
noncomputable def solH3N2 : Submodule ℂ F :=
  solSpace 4 (Set.range (rhoSubChi 4 charChiN2)) F

/-- Solutions in `F` to the $\mathcal{I}_3$ system for $n = 2$. -/
noncomputable def solI3N2 : Submodule ℂ F :=
  solSpace 4 (idealI3N2 : Set (WeylAlgebra ℂ (Fin 4))) F

/-- Solutions in `F` to the $(\rho - \chi_l)(\mathfrak{h}_1)$ system for $n = 2$. -/
noncomputable def solH1N2 (l : ℕ) : Submodule ℂ F :=
  solSpace 4 (Set.range (rhoSubChi 4 (charChiLN2 l))) F

/-- Solutions in `F` to the $\mathcal{I}_{1l}$ system for $n = 2$. -/
noncomputable def solI1N2 (l : ℕ) : Submodule ℂ F :=
  solSpace 4 (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))) F

@[simp]
theorem mem_solH3N2_iff (u : F) :
    u ∈ solH3N2 F ↔ ∀ P ∈ Set.range (rhoSubChi 4 charChiN2), P • u = 0 := by
  rw [solH3N2, mem_solSpace_iff]

@[simp]
theorem mem_solI3N2_iff (u : F) :
    u ∈ solI3N2 F ↔ ∀ P ∈ idealI3N2, P • u = 0 := by
  rw [solI3N2, mem_solSpace_iff]; rfl

@[simp]
theorem mem_solH1N2_iff (l : ℕ) (u : F) :
    u ∈ solH1N2 F l ↔ ∀ P ∈ Set.range (rhoSubChi 4 (charChiLN2 l)), P • u = 0 := by
  rw [solH1N2, mem_solSpace_iff]

@[simp]
theorem mem_solI1N2_iff (l : ℕ) (u : F) :
    u ∈ solI1N2 F l ↔ ∀ P ∈ idealI1N2 l, P • u = 0 := by
  rw [solI1N2, mem_solSpace_iff]; rfl

/-- Top horizontal inclusion $\mathrm{Sol}(\mathcal{I}_3) \le
\mathrm{Sol}((\rho - \chi)(\mathfrak{h}_3))$ for $n = 2$. -/
theorem solI3N2_le_solH3N2 : solI3N2 F ≤ solH3N2 F :=
  solSpace_antitone 4 F range_rhoSubChi_charChiN2_subset_idealI3N2

/-- Bottom summand inclusion $\mathrm{Sol}(\mathcal{I}_{1l}) \le
\mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))$ for $n = 2$. -/
theorem solI1N2_le_solH1N2 (l : ℕ) : solI1N2 F l ≤ solH1N2 F l :=
  solSpace_antitone 4 F (range_rhoSubChi_charChiLN2_subset_idealI1N2 l)

/-- Direct-sum independence of $\{\mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))\}_{l \in
\mathbb{N}}$ via the Euler operator $-z_1 \partial_1$. -/
theorem iSupIndep_solH1N2 : iSupIndep (solH1N2 F) := by
  refine iSupIndep_solSpace_of_eigen (fun l ↦ Set.range (rhoSubChi 4 (charChiLN2 l)))
    (-(WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 0)) (fun l ↦ -(l : ℂ))
    (fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)) fun l ↦ ?_
  refine ⟨⟨E4 0 0, by simp⟩, ?_⟩
  simp [rhoSubChi_def, (charChiLN2_diag l).1, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

/-- Injectivity of `DirectSum.coeLinearMap` on
$\bigoplus_{l \in \mathbb{N}} \mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))$. -/
theorem injective_coeLinearMap_solH1N2 :
    Function.Injective (DirectSum.coeLinearMap (solH1N2 F)) :=
  (iSupIndep_solH1N2 F).dfinsupp_lsum_injective

/-- Direct-sum independence of $\{\mathrm{Sol}(\mathcal{I}_{1l})\}_{l \in \mathbb{N}}$ via
the Euler operator $z_1 \partial_1$. -/
theorem iSupIndep_solI1N2 : iSupIndep (solI1N2 F) := by
  refine iSupIndep_solSpace_of_eigen (fun l ↦ (idealI1N2 l : Set (WeylAlgebra ℂ (Fin 4))))
    (WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 0) (fun l ↦ (l : ℂ))
    Nat.cast_injective fun l ↦ ?_
  change WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 - (l : ℂ) • 1 ∈ idealI1N2 l
  rw [idealI1N2_def]; exact Submodule.subset_span (by simp)

/-- Injectivity of `DirectSum.coeLinearMap` on
$\bigoplus_{l \in \mathbb{N}} \mathrm{Sol}(\mathcal{I}_{1l})$. -/
theorem injective_coeLinearMap_solI1N2 :
    Function.Injective (DirectSum.coeLinearMap (solI1N2 F)) :=
  (iSupIndep_solI1N2 F).dfinsupp_lsum_injective

/-- Theorem (`main.tex` lines 579–595): the commutative inclusion square of solution spaces
together with internal direct-sum independence of the bottom rows. -/
theorem diagram_solutionSpaces_n2 :
    (solI3N2 F ≤ solH3N2 F) ∧
      (⨆ l : ℕ, solH1N2 F l ≤ solH3N2 F) ∧
      (⨆ l : ℕ, solI1N2 F l ≤ solI3N2 F) ∧
      (⨆ l : ℕ, solI1N2 F l ≤ ⨆ l : ℕ, solH1N2 F l) ∧
      iSupIndep (solH1N2 F) ∧
      iSupIndep (solI1N2 F) ∧
      Function.Injective (DirectSum.coeLinearMap (solH1N2 F)) ∧
      Function.Injective (DirectSum.coeLinearMap (solI1N2 F)) :=
  ⟨solI3N2_le_solH3N2 F,
   iSup_le fun l ↦ solSpace_antitone 4 F (range_rhoSubChi_charChiN2_subset_range_charChiLN2 l),
   iSup_le fun l ↦ solSpace_antitone 4 F (coe_idealI3N2_subset_idealI1N2 l),
   iSup_mono fun l ↦ solI1N2_le_solH1N2 F l,
   iSupIndep_solH1N2 F,
   iSupIndep_solI1N2 F,
   injective_coeLinearMap_solH1N2 F,
   injective_coeLinearMap_solI1N2 F⟩

/-- Identification $\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, F) \simeq_{\mathbb{C}}
\mathrm{Sol}(\mathcal{I}_{1l}, F)$ (`main.tex` line 610). -/
noncomputable def homQuotientEquivSolSpace_M1N2 (l : ℕ) :
    (moduleM1N2 l →ₗ[WeylAlgebra ℂ (Fin 4)] F) ≃ₗ[ℂ] solI1N2 F l :=
  homQuotientEquivSolSpace 4 (idealI1N2 l) F

end AbstractDiagramN2

/-! ### Wirtinger $\mathcal{D}$-module structure on $\mathcal{D}'(X_\mathbb{R})$ -/

section WirtingerN2Dist

/-- Continuous $\mathbb{R}$-linear coordinate isomorphism $X_\mathbb{R} \xrightarrow{\sim}
\mathbb{C}^2$ sending $(z_1, z_2, \overline{z_1}, \overline{z_2}) \mapsto (z_1, z_2)$. -/
noncomputable def xRealEquiv : XReal ≃L[ℝ] (Fin 2 → ℂ) where
  toFun z := ![z.1 0, z.1 1]
  invFun w := ⟨![w 0, w 1, star (w 0), star (w 1)], (mem_XReal_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv z := Subtype.ext (by
    obtain ⟨hz2, hz3⟩ := (mem_XReal_iff z.1).mp z.2
    ext i; fin_cases i <;> simp [hz2, hz3])
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' z₁ z₂ := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have hc (k : Fin 4) : Continuous fun z : XReal ↦ z.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    exact continuous_pi fun i ↦ by fin_cases i <;> [exact hc 0; exact hc 1]
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_star.comp (continuous_apply 0)
    · exact continuous_star.comp (continuous_apply 1)) _

@[simp]
theorem xRealEquiv_apply (z : XReal) : xRealEquiv z = ![z.1 0, z.1 1] := by rfl

@[simp]
theorem xRealEquiv_symm_apply (w : Fin 2 → ℂ) :
    (xRealEquiv.symm w : Fin 4 → ℂ) = ![w 0, w 1, star (w 0), star (w 1)] := by rfl

/-- Scoped left `WeylAlgebra ℂ (Fin 4)`-module action on `𝓓'((⊤ : Opens XReal), ℂ)` via
`wirtingerAlgHom xRealEquiv`. -/
noncomputable scoped instance instModuleWeylN2Dist :
    Module (WeylAlgebra ℂ (Fin 4)) 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  Module.compHom _ (wirtingerAlgHom xRealEquiv).toRingHom

/-- Scoped `IsScalarTower ℂ (WeylAlgebra ℂ (Fin 4))` instance on `𝓓'((⊤ : Opens XReal), ℂ)`.
-/
noncomputable scoped instance instIsScalarTowerWeylN2Dist :
    IsScalarTower ℂ (WeylAlgebra ℂ (Fin 4)) 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  instIsScalarTowerComplexWeylOfAlgHom (wirtingerAlgHom xRealEquiv)

/-- Unfolding of the Weyl-algebra scalar action on `𝓓'((⊤ : Opens XReal), ℂ)`. -/
theorem weylN2_smul_dist_eq (P : WeylAlgebra ℂ (Fin 4))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) :
    P • T = wirtingerAlgHom xRealEquiv P T := by rfl

/-- The hyperplane Dirac distribution $\delta(z_2, \overline{z_2})$ on $X_\mathbb{R}$. -/
noncomputable def deltaZ2ConjDist : 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  wirtingerDelta xRealEquiv

/-- Unfolding of `deltaZ2ConjDist`. -/
theorem deltaZ2ConjDist_def : deltaZ2ConjDist = wirtingerDelta xRealEquiv := by rfl

/-- `deltaZ2ConjDist` is nonzero in $\mathcal{D}'(X_\mathbb{R})$. -/
theorem deltaZ2ConjDist_ne_zero : deltaZ2ConjDist ≠ 0 :=
  wirtingerDelta_ne_zero xRealEquiv

private lemma idealJYXN2_le_ker_deltaZ2ConjDist :
    idealJYXN2 ≤ LinearMap.ker
      (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 4))
        𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) deltaZ2ConjDist) := by
  rw [idealJYXN2_def, Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.toSpanSingleton_apply]
  · simpa [weylN2_smul_dist_eq, deltaZ2ConjDist] using
      wirtinger_D_castSucc_smul_delta xRealEquiv (0 : Fin 1)
  · simpa [weylN2_smul_dist_eq, deltaZ2ConjDist] using wirtinger_X_last_smul_delta xRealEquiv
  · simpa [weylN2_smul_dist_eq, deltaZ2ConjDist] using
      wirtinger_D_conj_castSucc_smul_delta xRealEquiv (0 : Fin 1)
  · simpa [weylN2_smul_dist_eq, deltaZ2ConjDist] using wirtinger_X_conj_last_smul_delta xRealEquiv

/-- Canonical `WeylAlgebra ℂ (Fin 4)`-linear map $\mathcal{B}_{Y|X} \to
\mathcal{D}'(X_\mathbb{R})$ sending $\delta(z_2, z_4) \mapsto \delta(z_2, \overline{z_2})$. -/
noncomputable def byxN2ToDist :
    moduleBYXN2 →ₗ[WeylAlgebra ℂ (Fin 4)] 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  Submodule.liftQ idealJYXN2
    (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 4)) _ deltaZ2ConjDist)
    idealJYXN2_le_ker_deltaZ2ConjDist

@[simp]
theorem byxN2ToDist_delta24 : byxN2ToDist delta24 = deltaZ2ConjDist := by
  rw [delta24_def, byxN2ToDist, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

@[simp]
theorem byxN2ToDist_mk (P : WeylAlgebra ℂ (Fin 4)) :
    byxN2ToDist (Submodule.Quotient.mk P) = P • deltaZ2ConjDist := by
  rw [byxN2ToDist, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]

/-- `byxN2ToDist` is injective by simplicity of $\mathcal{B}_{Y|X}$ and
$\delta(z_2, \overline{z_2}) \neq 0$. -/
theorem injective_byxN2ToDist : Function.Injective byxN2ToDist := by
  rw [← LinearMap.ker_eq_bot]
  refine (eq_bot_or_eq_top (LinearMap.ker byxN2ToDist)).resolve_right fun htop ↦ ?_
  have hmem : delta24 ∈ LinearMap.ker byxN2ToDist := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, byxN2ToDist_delta24] at hmem
  exact deltaZ2ConjDist_ne_zero hmem

end WirtingerN2Dist

/-! ### Tauchi's distributions $T_2^l$ and support / invariance theorem -/

section TauchiN2

/-- Tauchi's distribution $T_2^l = z_1^l \partial_{z_2}^l \delta(z_2, \overline{z_2})$ on
$X_\mathbb{R}$ (`main.tex` lines 600–603). -/
noncomputable def tauchiT2 (l : ℕ) : 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  (WeylAlgebra.X ℂ (0 : Fin 4) ^ l * WeylAlgebra.D ℂ 1 ^ l) • deltaZ2ConjDist

/-- Definitional unfolding of `tauchiT2`. -/
theorem tauchiT2_def (l : ℕ) :
    tauchiT2 l = (WeylAlgebra.X ℂ (0 : Fin 4) ^ l * WeylAlgebra.D ℂ 1 ^ l) • deltaZ2ConjDist := by
  rfl

/-- Second expression $T_2^l = (z_1 \partial_{z_2})^l \delta(z_2, \overline{z_2})$ (`main.tex`
line 602). -/
theorem tauchiT2_eq_pow_mul (l : ℕ) :
    tauchiT2 l = ((WeylAlgebra.X ℂ (0 : Fin 4) * WeylAlgebra.D ℂ 1) ^ l) • deltaZ2ConjDist := by
  rw [tauchiT2_def,
    ← (WeylAlgebra.commute_D_X_of_ne (k := ℂ) (by decide : (1 : Fin 4) ≠ 0)).symm.mul_pow]

/-- Identification $T_2^l = \mathrm{byxN2ToDist}(T_l)$ with the section $T_l \in
\mathcal{B}_{Y|X}$. -/
theorem tauchiT2_eq_byxN2ToDist (l : ℕ) : tauchiT2 l = byxN2ToDist (sectionTlN2 l) := by
  rw [tauchiT2_eq_pow_mul, sectionTlN2_def, ← byxN2ToDist_delta24, ← map_smul]

/-- Every $T_2^l$ belongs to $\mathrm{Sol}(\mathcal{I}_{1l}) \simeq
\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, \mathcal{D}'(X_\mathbb{R}))$ (`main.tex` lines
608–610). -/
theorem tauchiT2_mem_solI1N2 (l : ℕ) :
    tauchiT2 l ∈ solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l := by
  rw [mem_solI1N2_iff]
  intro P hP
  have hP' : P • sectionTlN2 l = 0 := by
    change P ∈ {Q : WeylAlgebra ℂ (Fin 4) | Q • sectionTlN2 l = 0}
    rw [annihilator_sectionTlN2 l]
    exact hP
  rw [tauchiT2_eq_byxN2ToDist, ← map_smul, hP', map_zero]

/-- $T_2^l$ is relatively invariant under $\mathfrak{h}_1$ with character $\chi_l$. -/
theorem tauchiT2_mem_solH1N2 (l : ℕ) :
    tauchiT2 l ∈ solH1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l :=
  solI1N2_le_solH1N2 _ l (tauchiT2_mem_solI1N2 l)

/-- $T_2^l$ is relatively invariant under the real subalgebra $\mathfrak{h}_{1\mathbb{R}}$ with
character $\chi_l$ (`main.tex` line 611). -/
theorem tauchiT2_relInvariant_h1Real (l : ℕ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ h1Real) :
    rhoSubChi 4 (charChiLN2 l) ⟨A, ((mem_h1Real_iff_inf A).mp hA).1⟩ • tauchiT2 l = 0 :=
  (mem_solH1N2_iff _ _ _).mp (tauchiT2_mem_solH1N2 l) _
    ⟨⟨A, ((mem_h1Real_iff_inf A).mp hA).1⟩, rfl⟩

/-- $T_2^l$ is annihilated by $\mathcal{I}_3$ (`main.tex` lines 584, 592). -/
theorem tauchiT2_mem_solI3N2 (l : ℕ) :
    tauchiT2 l ∈ solI3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) := by
  rw [mem_solI3N2_iff]
  intro P hP
  exact (mem_solI1N2_iff _ _ _).mp (tauchiT2_mem_solI1N2 l) P
    (coe_idealI3N2_subset_idealI1N2 l hP)

/-- $T_2^l$ is relatively invariant under $\mathfrak{h}_3$ with character $\chi$ (`main.tex` line
612). -/
theorem tauchiT2_mem_solH3N2 (l : ℕ) :
    tauchiT2 l ∈ solH3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) :=
  solI3N2_le_solH3N2 _ (tauchiT2_mem_solI3N2 l)

/-- $T_2^l$ is relatively invariant under the real subalgebra $\mathfrak{h}_{3\mathbb{R}}$ with
character $\chi$ (`main.tex` line 612). -/
theorem tauchiT2_relInvariant_h3Real (l : ℕ) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ h3Real) :
    rhoSubChi 4 charChiN2 ⟨A, ((mem_h3Real_iff_inf A).mp hA).1⟩ • tauchiT2 l = 0 :=
  (mem_solH3N2_iff _ _).mp (tauchiT2_mem_solH3N2 l) _
    ⟨⟨A, ((mem_h3Real_iff_inf A).mp hA).1⟩, rfl⟩

/-! ### Pairing calculation, nonvanishing, linear independence, and support of $T_2^l$ -/

private lemma testFun_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}
    (f g : 𝓓(Ω, F)) (x : E) : (f + g) x = f x + g x := rfl

private lemma testFun_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}
    (f g : 𝓓(Ω, F)) (x : E) : (f - g) x = f x - g x := rfl

private lemma testFun_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (c : ℂ) (f : 𝓓(Ω, ℂ)) (x : E) :
    (c • f) x = c * f x := rfl

private lemma complexPairing_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (T - S).complexPairing φ = T.complexPairing φ - S.complexPairing φ := by
  rw [sub_eq_add_neg, Distribution.complexPairing_add, ← neg_one_smul ℂ S,
    Distribution.complexPairing_smul]
  ring

private lemma tsupport_prodSMulCLM_real_subset {E D : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω : TopologicalSpace.Opens E} {O : TopologicalSpace.Opens D}
    {V : TopologicalSpace.Opens (E × D)} (ψ : 𝓓(O, ℝ)) (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V)
    (φ : 𝓓(Ω, ℝ)) :
    tsupport ((TestFunction.prodSMulCLM ψ hV φ : 𝓓(V, ℝ)) : E × D → ℝ) ⊆
      tsupport (φ : E → ℝ) ×ˢ tsupport (ψ : D → ℝ) :=
  TestFunction.tsupport_prodSMulCLM_subset φ

private noncomputable def prodTestComplex {m : ℕ}
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ) :=
  (splitLastCLE m).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE m).symm _)
    (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ)))
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ₂) Set.univ_prod_univ.le ψ₁ +
      Complex.I • TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ)))
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ₂) Set.univ_prod_univ.le ψ₁)

private lemma prodTestComplex_apply {m : ℕ}
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (w : Fin (m + 1) → ℂ) :
    prodTestComplex ψ₁ ψ₂ w = ψ₁ (Fin.init w) * ψ₂ (w (Fin.last m)) := by
  simp only [prodTestComplex, ContinuousLinearEquiv.transportTestFunction_apply,
    ContinuousLinearEquiv.symm_symm, splitLastCLE_apply, testFun_add_apply, testFun_smul_apply,
    TestFunction.prodSMulCLM_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (ψ₂ (w (Fin.last m)))]
  ring

private lemma prodTestComplex_ofReal {m : ℕ}
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    prodTestComplex (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        ((splitLastCLE m).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE m).symm _)
          (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ)))
            φ₂ Set.univ_prod_univ.le φ₁)) := by
  ext w
  rw [prodTestComplex_apply]
  simp [splitLastCLE_apply, mul_comm]

private lemma complexPairing_wirtingerDeltaBase_prodTest {m : ℕ}
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerDeltaBase m).complexPairing (prodTestComplex ψ₁ ψ₂) =
      ((1 : ℂ) / (-2 * Complex.I)) * (∫ w₁ : Fin m → ℂ, ψ₁ w₁ ∂volume) * ψ₂ 0 := by
  let S : 𝓓'((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ) :=
    Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) volume ⊤
  let T : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
    Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℂ))
  have hbase : wirtingerDeltaBase m = ((1 : ℂ) / (-2 * Complex.I)) •
      transportDistEquiv (splitLastCLE m) (S.tensorProduct T
        (V := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) Set.univ_prod_univ.ge) := by
    rw [wirtingerDeltaBase_def, transportDistEquiv_def]
  rw [hbase, Distribution.complexPairing_smul, complexPairing_transportDistEquiv]
  have hχ : ∀ p : (Fin m → ℂ) × ℂ,
      ((splitLastCLE m).transportTestFunction
        (Ω := (⊤ : TopologicalSpace.Opens ((Fin m → ℂ) × ℂ))) (Set.mapsTo_univ _ _)
        (prodTestComplex ψ₁ ψ₂)) p = ψ₁ p.1 * ψ₂ p.2 := by
    intro p
    rw [ContinuousLinearEquiv.transportTestFunction_apply, splitLastCLE_symm_apply,
      prodTestComplex_apply]
    simp
  rw [Distribution.complexPairing_tensorProduct_eq_mul S T Set.univ_prod_univ.ge
    Set.univ_prod_univ.le hχ,
    Distribution.complexPairing_ofFun (locallyIntegrableOn_const (1 : ℂ)),
    Distribution.complexPairing_mapCLM_ofRealCLM_delta]
  simp [mul_assoc]

private noncomputable def mulCoordTest {m : ℕ} (j : Fin m)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ) :=
  TestFunction.smulLeftCLM
      (wirtingerReCoord (ContinuousLinearEquiv.refl ℝ (Fin m → ℂ)) j).contDiff ψ₁ +
    Complex.I • TestFunction.smulLeftCLM
      (wirtingerImCoord (ContinuousLinearEquiv.refl ℝ (Fin m → ℂ)) j).contDiff ψ₁

private lemma mulCoordTest_apply {m : ℕ} (j : Fin m)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ)) (w₁ : Fin m → ℂ) :
    mulCoordTest j ψ₁ w₁ = w₁ j * ψ₁ w₁ := by
  simp only [mulCoordTest, testFun_add_apply, testFun_smul_apply,
    TestFunction.smulLeftCLM_apply, wirtingerReCoord_apply, wirtingerImCoord_apply,
    ContinuousLinearEquiv.refl_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (w₁ j)]
  ring

private lemma complexPairing_wirtingerX_castSucc_prod {m : ℕ} (j : Fin m)
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ))
        (WeylAlgebra.X ℂ (Fin.castAdd (m + 1) j.castSucc)) U).complexPairing
        (prodTestComplex ψ₁ ψ₂) =
      U.complexPairing (prodTestComplex (mulCoordTest j ψ₁) ψ₂) := by
  rw [wirtingerAlgHom_X, wirtingerXOp_castAdd_apply, Distribution.complexPairing_add,
    Distribution.complexPairing_smul, Distribution.complexPairing_smulLeftCLM,
    Distribution.complexPairing_smulLeftCLM]
  rw [show U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex ψ₁ ψ₂)) +
      Complex.I * U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex ψ₁ ψ₂)) =
      U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex ψ₁ ψ₂) +
        Complex.I • TestFunction.smulLeftCLM _ (prodTestComplex ψ₁ ψ₂)) by
    rw [map_add, map_smul, smul_eq_mul]]
  congr 1; ext w
  simp only [testFun_add_apply, testFun_smul_apply, TestFunction.smulLeftCLM_apply,
    wirtingerReCoord_apply, wirtingerImCoord_apply, ContinuousLinearEquiv.refl_apply,
    prodTestComplex_apply, mulCoordTest_apply, Complex.real_smul, Fin.init_def]
  conv_rhs => rw [← Complex.re_add_im (w j.castSucc)]
  ring

private noncomputable def wirtingerAdjDTest (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
  (-(2 : ℂ)⁻¹) • (∂_{(1 : ℂ)} ψ₂ - Complex.I • ∂_{Complex.I} ψ₂)

private lemma complexPairing_wirtingerD_last_prod {m : ℕ}
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ))
        (WeylAlgebra.D ℂ (Fin.castAdd (m + 1) (Fin.last m))) U).complexPairing
        (prodTestComplex ψ₁ ψ₂) =
      U.complexPairing (prodTestComplex ψ₁ (wirtingerAdjDTest ψ₂)) := by
  let e0 := ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ)
  rw [wirtingerAlgHom_D, wirtingerDOp_castAdd_apply, Distribution.complexPairing_smul,
    complexPairing_sub, Distribution.complexPairing_smul, Distribution.complexPairing_lineDerivOp,
    Distribution.complexPairing_lineDerivOp]
  rw [show (2 : ℂ)⁻¹ * (-U.complexPairing (∂_{wirtingerReVec e0 (Fin.last m)}
        (prodTestComplex ψ₁ ψ₂)) -
      Complex.I * -U.complexPairing (∂_{wirtingerImVec e0 (Fin.last m)}
        (prodTestComplex ψ₁ ψ₂))) =
      U.complexPairing ((-(2 : ℂ)⁻¹) •
        (∂_{wirtingerReVec e0 (Fin.last m)} (prodTestComplex ψ₁ ψ₂) -
          Complex.I • ∂_{wirtingerImVec e0 (Fin.last m)} (prodTestComplex ψ₁ ψ₂))) by
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]; ring]
  congr 1; ext w
  let L₁ : (Fin (m + 1) → ℂ) →L[ℝ] (Fin m → ℂ) :=
    (ContinuousLinearMap.fst ℝ (Fin m → ℂ) ℂ).comp (splitLastCLE m).toContinuousLinearMap
  let L₂ : (Fin (m + 1) → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℂ) ℂ).comp (splitLastCLE m).toContinuousLinearMap
  have hL₁_val (y : Fin (m + 1) → ℂ) : L₁ y = Fin.init y := by simp [L₁, splitLastCLE_apply]
  have hL₂_val (y : Fin (m + 1) → ℂ) : L₂ y = y (Fin.last m) := by simp [L₂, splitLastCLE_apply]
  have hL₁_eq : (fun y ↦ ψ₁ (Fin.init y)) = (ψ₁ : (Fin m → ℂ) → ℂ) ∘ L₁ := by
    ext y; simp [hL₁_val]
  have hL₂_eq : (fun y ↦ ψ₂ (y (Fin.last m))) = (ψ₂ : ℂ → ℂ) ∘ L₂ := by
    ext y; simp [hL₂_val]
  have hmul_eq : (prodTestComplex ψ₁ ψ₂ : (Fin (m + 1) → ℂ) → ℂ) =
      (fun y ↦ ψ₁ (Fin.init y)) * (fun y ↦ ψ₂ (y (Fin.last m))) := by
    ext y; exact prodTestComplex_apply ψ₁ ψ₂ y
  have hderiv (v : Fin (m + 1) → ℂ) (hv : Fin.init v = 0) :
      (∂_{v} (prodTestComplex ψ₁ ψ₂)) w = ψ₁ (Fin.init w) * (∂_{v (Fin.last m)} ψ₂)
        (w (Fin.last m)) := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ ψ₁ (Fin.init y)) w := by
      rw [hL₁_eq]; exact ((ψ₁.contDiff.differentiable (by simp)) _).comp w L₁.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y ↦ ψ₂ (y (Fin.last m))) w := by
      rw [hL₂_eq]; exact ((ψ₂.contDiff.differentiable (by simp)) _).comp w L₂.differentiableAt
    have hfd1 : fderiv ℝ (fun y ↦ ψ₁ (Fin.init y)) w v = 0 := by
      rw [hL₁_eq, fderiv_comp w ((ψ₁.contDiff.differentiable (by simp)) _) L₁.differentiableAt,
        ContinuousLinearMap.comp_apply, L₁.fderiv, hL₁_val, hL₁_val, hv, map_zero]
    have hfd2 : fderiv ℝ (fun y ↦ ψ₂ (y (Fin.last m))) w v =
        fderiv ℝ (ψ₂ : ℂ → ℂ) (w (Fin.last m)) (v (Fin.last m)) := by
      rw [hL₂_eq, fderiv_comp w ((ψ₂.contDiff.differentiable (by simp)) _) L₂.differentiableAt,
        ContinuousLinearMap.comp_apply, L₂.fderiv, hL₂_val, hL₂_val]
    have hdP : DifferentiableAt ℝ (prodTestComplex ψ₁ ψ₂ : (Fin (m + 1) → ℂ) → ℂ) w :=
      (prodTestComplex ψ₁ ψ₂).contDiff.differentiable (by simp) w
    have hfd : fderiv ℝ (prodTestComplex ψ₁ ψ₂ : (Fin (m + 1) → ℂ) → ℂ) w v =
        ψ₁ (Fin.init w) * fderiv ℝ (ψ₂ : ℂ → ℂ) (w (Fin.last m)) (v (Fin.last m)) := by
      rw [hmul_eq, fderiv_mul hd1 hd2]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd1, hfd2, zero_mul, add_zero, mul_comm]
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hdP.lineDeriv_eq_fderiv, hfd, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivCLM_apply_of_le le_top,
      ((ψ₂.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv]
  have hre_init : Fin.init (wirtingerReVec e0 (Fin.last m)) = 0 := by
    ext i; simp [wirtingerReVec_def, Fin.init, Fin.castSucc_ne_last, e0]
  have him_init : Fin.init (wirtingerImVec e0 (Fin.last m)) = 0 := by
    ext i; simp [wirtingerImVec_def, Fin.init, Fin.castSucc_ne_last, e0]
  have hre_last : wirtingerReVec e0 (Fin.last m) (Fin.last m) = 1 := by
    simp [wirtingerReVec_def, e0]
  have him_last : wirtingerImVec e0 (Fin.last m) (Fin.last m) = Complex.I := by
    simp [wirtingerImVec_def, e0]
  simp only [testFun_smul_apply, testFun_sub_apply, prodTestComplex_apply, wirtingerAdjDTest]
  rw [hderiv _ hre_init, hderiv _ him_init, hre_last, him_last]
  ring

private lemma complexPairing_wirtinger_pow_mul_pow_prod {m : ℕ} (j : Fin m) (k p : ℕ)
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ))
        (WeylAlgebra.X ℂ (Fin.castAdd (m + 1) j.castSucc) ^ k *
          WeylAlgebra.D ℂ (Fin.castAdd (m + 1) (Fin.last m)) ^ p) U).complexPairing
        (prodTestComplex ψ₁ ψ₂) =
      U.complexPairing
        (prodTestComplex ((mulCoordTest j)^[k] ψ₁) (wirtingerAdjDTest^[p] ψ₂)) := by
  have hX (k : ℕ) (V : 𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ))
      (η₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ)) :
      (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ))
          (WeylAlgebra.X ℂ (Fin.castAdd (m + 1) j.castSucc) ^ k) V).complexPairing
          (prodTestComplex η₁ ψ₂) =
        V.complexPairing (prodTestComplex ((mulCoordTest j)^[k] η₁) ψ₂) := by
    induction k generalizing V η₁ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp,
        complexPairing_wirtingerX_castSucc_prod, ih, Function.iterate_succ_apply]
  have hD (p : ℕ) (V : 𝓓'((⊤ : TopologicalSpace.Opens (Fin (m + 1) → ℂ)), ℂ))
      (η₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ))
      (η₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
      (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℂ))
          (WeylAlgebra.D ℂ (Fin.castAdd (m + 1) (Fin.last m)) ^ p) V).complexPairing
          (prodTestComplex η₁ η₂) =
        V.complexPairing (prodTestComplex η₁ (wirtingerAdjDTest^[p] η₂)) := by
    induction p generalizing V η₂ with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp,
        complexPairing_wirtingerD_last_prod, ih, Function.iterate_succ_apply]
  rw [map_mul, mul_apply_eq_comp, hX, hD]

private lemma mulCoordTest_iter {m : ℕ} (j : Fin m) (k : ℕ)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin m → ℂ)), ℂ)) (w₁ : Fin m → ℂ) :
    ((mulCoordTest j)^[k] ψ₁) w₁ = w₁ j ^ k * ψ₁ w₁ := by
  induction k generalizing ψ₁ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mulCoordTest_apply, ih, pow_succ', mul_assoc]

private lemma wirtingerAdjDTest_eventuallyEq_rePow_succ {ψ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)}
    {c : ℂ} {k : ℕ} (hψ : (ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * (z.re : ℂ) ^ (k + 1)) :
    (wirtingerAdjDTest ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((-(2 : ℂ)⁻¹) * (k + 1 : ℂ) * c) * (z.re : ℂ) ^ k := by
  let reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hreC_fderiv (z : ℂ) : fderiv ℝ reC z = reC := reC.fderiv
  have hg_fderiv (z v : ℂ) :
      fderiv ℝ (fun w : ℂ ↦ c * (w.re : ℂ) ^ (k + 1)) z v =
        c * ((k + 1 : ℂ) * (z.re : ℂ) ^ k * reC v) := by
    have hsm :
        fderiv ℝ (fun w : ℂ ↦ c • (reC w ^ (k + 1))) z =
          c • fderiv ℝ (fun w : ℂ ↦ reC w ^ (k + 1)) z :=
      fderiv_const_smul (reC.differentiableAt.pow (k + 1)) c
    have hpow :
        fderiv ℝ (fun w : ℂ ↦ reC w ^ (k + 1)) z =
          ((k + 1) • reC z ^ k) • fderiv ℝ reC z :=
      fderiv_pow (k + 1) reC.differentiableAt
    change fderiv ℝ (fun w : ℂ ↦ c • (reC w ^ (k + 1))) z v = _
    rw [hsm, smul_apply, hpow, smul_apply, hreC_fderiv]
    simp only [reC, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  filter_upwards [hψ.eventually_nhds] with z hz
  have hd_ψ : DifferentiableAt ℝ (ψ : ℂ → ℂ) z := (ψ.contDiff.differentiable (by simp)) z
  have h1 : (∂_{(1 : ℂ)} ψ) z = c * ((k + 1 : ℂ) * (z.re : ℂ) ^ k) := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hd_ψ.lineDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hz, hg_fderiv]
    simp [reC]
  have hI : (∂_{Complex.I} ψ) z = 0 := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hd_ψ.lineDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hz, hg_fderiv]
    simp [reC]
  simp only [wirtingerAdjDTest, testFun_smul_apply, testFun_sub_apply, h1, hI, mul_zero, sub_zero]
  ring

private lemma wirtingerAdjDTest_iter_rePow_zero (n : ℕ)
    {ψ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)}
    (hψ : (ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (z.re : ℂ) ^ n) :
    ∀ j ≤ n, (wirtingerAdjDTest^[j] ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((-(2 : ℂ)⁻¹) ^ j * (Nat.descFactorial n j : ℂ)) * (z.re : ℂ) ^ (n - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [Nat.descFactorial_zero] using hψ
  | succ j ih =>
    intro hj
    have hjle : j ≤ n := Nat.le_of_succ_le hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj
    have hsub : n - j = m + 1 := by omega
    have hih := ih hjle
    rw [hsub] at hih
    have hstep := wirtingerAdjDTest_eventuallyEq_rePow_succ hih
    have hsub' : n - (j + 1) = m := by omega
    rw [Function.iterate_succ_apply', hsub']
    refine hstep.mono fun z hz ↦ ?_
    rw [hz, pow_succ', Nat.descFactorial_succ, hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma tauchiT2_pairing_explicit (l : ℕ)
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 1 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    let ψ : 𝓓((⊤ : TopologicalSpace.Opens ((Fin 1 → ℂ) × ℂ)), ℝ) :=
      TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 1 → ℂ) × ℂ)))
        φ₂ Set.univ_prod_univ.le φ₁
    let χ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ) :=
      (splitLastCLE 1).symm.transportTestFunction (Set.mapsTo_univ _ _) ψ
    let φ : 𝓓((⊤ : TopologicalSpace.Opens XReal), ℝ) :=
      xRealEquiv.symm.transportTestFunction (Set.mapsTo_univ _ _) χ
    tauchiT2 l φ =
      ((1 : ℂ) / (-2 * Complex.I)) *
        (∫ w₁ : Fin 1 → ℂ, (w₁ 0) ^ l * (φ₁ w₁ : ℂ) ∂volume) *
        ((wirtingerAdjDTest^[l] (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0) := by
  intro ψ χ φ
  have htrans_eq :
      xRealEquiv.transportTestFunction (Set.mapsTo_univ xRealEquiv _) φ = χ := by
    ext w; simp [φ]
  have hpost :
      xRealEquiv.transportTestFunction (Set.mapsTo_univ xRealEquiv _)
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
        TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ := by
    ext w
    rw [ContinuousLinearEquiv.transportTestFunction_apply, TestFunction.postcompCLM_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, TestFunction.postcompCLM_apply,
      Function.comp_apply, Complex.ofRealCLM_apply]
    simp [φ, ContinuousLinearEquiv.transportTestFunction_apply]
  have hcomp :
      tauchiT2 l φ =
        (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℂ))
            (WeylAlgebra.X ℂ (0 : Fin 4) ^ l * WeylAlgebra.D ℂ 1 ^ l)
            (wirtingerDeltaBase 1)).complexPairing
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM χ) := by
    rw [tauchiT2_def, weylN2_smul_dist_eq, deltaZ2ConjDist_def, wirtingerDelta_def,
      ← transportDistEquiv_wirtingerAlgHom, ← Distribution.complexPairing_postcompCLM_ofRealCLM,
      complexPairing_transportDistEquiv, hpost]
  rw [hcomp, ← prodTestComplex_ofReal φ₁ φ₂]
  have hX0 : (WeylAlgebra.X ℂ (0 : Fin 4) : WeylAlgebra ℂ (Fin 4)) =
      WeylAlgebra.X ℂ (Fin.castAdd 2 (0 : Fin 1).castSucc) := rfl
  have hD1 : (WeylAlgebra.D ℂ (1 : Fin 4) : WeylAlgebra ℂ (Fin 4)) =
      WeylAlgebra.D ℂ (Fin.castAdd 2 (Fin.last 1)) := rfl
  rw [hX0, hD1, complexPairing_wirtinger_pow_mul_pow_prod (m := 1) 0 l l,
    complexPairing_wirtingerDeltaBase_prodTest]
  congr 2
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w₁ ↦ ?_)
  rw [mulCoordTest_iter]
  simp

private lemma O11Real_subset_dsupport_tauchiT2 (l : ℕ) :
    O11Real ⊆ Distribution.dsupport (tauchiT2 l) := by
  intro z₀ hz₀
  rw [Distribution.mem_dsupport_iff_forall_exists_ne]
  intro s hzs hs_open
  obtain ⟨hz1, hz0ne⟩ := (mem_O11Real_iff z₀).mp hz₀
  let e : XReal ≃L[ℝ] ((Fin 1 → ℂ) × ℂ) := xRealEquiv.trans (splitLastCLE 1)
  have he_z₀ : e z₀ = (fun _ ↦ z₀.1 0, 0) := by
    ext i
    · fin_cases i; simp [e, splitLastCLE_apply, Fin.init]
    · simp [e, splitLastCLE_apply, hz1]
  have hs'_open : IsOpen (e.symm ⁻¹' s) := hs_open.preimage e.symm.continuous
  have he_mem : (fun _ : Fin 1 ↦ z₀.1 0, (0 : ℂ)) ∈ e.symm ⁻¹' s := by
    rw [Set.mem_preimage, ← he_z₀, e.symm_apply_apply]; exact hzs
  obtain ⟨U₁, U₂, hU₁, hU₂, hw₀U₁, h0U₂, hprod⟩ := isOpen_prod_iff.mp hs'_open _ _ he_mem
  let w₀ : Fin 1 → ℂ := fun _ ↦ z₀.1 0
  let c₀ : ℂ := (w₀ 0) ^ l
  have hc₀ : c₀ ≠ 0 := pow_ne_zero l hz0ne
  let V₁ : Set (Fin 1 → ℂ) := U₁ ∩ {w | 0 < ((w 0) ^ l * star c₀).re}
  have hV₁_open : IsOpen V₁ :=
    hU₁.inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp ((((continuous_apply 0).pow l).mul continuous_const))))
  have hw₀V₁ : w₀ ∈ V₁ := by
    refine ⟨hw₀U₁, ?_⟩
    change 0 < (c₀ * star c₀).re
    have hns : (c₀ * star c₀).re = Complex.normSq c₀ := by simp [Complex.normSq_apply]
    rw [hns]
    exact Complex.normSq_pos.mpr hc₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU₂ 0 h0U₂
  obtain ⟨φ₁, hφ₁_supp, hφ₁_nonneg, hφ₁_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (E := Fin 1 → ℂ)
      (Ω := (⊤ : TopologicalSpace.Opens (Fin 1 → ℂ))) (n := ⊤) (μ := volume)
      hV₁_open ⟨w₀, hw₀V₁⟩ (Set.subset_univ V₁)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  let b₂ : ContDiffBump (0 : ℂ) := ⟨r' / 2, r', half_pos hr'_pos, half_lt_self hr'_pos⟩
  let g₂ : ℂ → ℝ := fun z ↦ b₂ z * z.re ^ l
  have hg₂_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
    b₂.contDiff.mul ((Complex.reCLM.contDiff).pow l)
  have hg₂_supp : HasCompactSupport g₂ := b₂.hasCompactSupport.mul_right
  have hg₂_tsupp : tsupport g₂ ⊆ U₂ := by
    refine (tsupport_mul_subset_left (f := fun z : ℂ ↦ (b₂ z : ℝ))
      (g := fun z : ℂ ↦ z.re ^ l)).trans ?_
    rw [b₂.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball
  let φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ) := ⟨g₂, hg₂_cd, hg₂_supp, Set.subset_univ _⟩
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens ((Fin 1 → ℂ) × ℂ)), ℝ) :=
    TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 1 → ℂ) × ℂ)))
      φ₂ Set.univ_prod_univ.le φ₁
  let χ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ) :=
    (splitLastCLE 1).symm.transportTestFunction (Set.mapsTo_univ _ _) ψ
  let φ : 𝓓((⊤ : TopologicalSpace.Opens XReal), ℝ) :=
    xRealEquiv.symm.transportTestFunction (Set.mapsTo_univ _ _) χ
  have hφ_supp : tsupport (φ : XReal → ℝ) ⊆ s := by
    have hψ_supp : tsupport (ψ : (Fin 1 → ℂ) × ℂ → ℝ) ⊆ V₁ ×ˢ U₂ :=
      (tsupport_prodSMulCLM_real_subset φ₂ Set.univ_prod_univ.le φ₁).trans
        (Set.prod_mono hφ₁_supp hg₂_tsupp)
    have hφ_eq : (φ : XReal → ℝ) = ψ ∘ e := by
      ext z; simp [φ, χ, e, ContinuousLinearEquiv.transportTestFunction_apply]
    rw [hφ_eq]
    refine (tsupport_comp_subset_preimage (ψ : (Fin 1 → ℂ) × ℂ → ℝ) e.continuous).trans ?_
    intro z hz
    have hez : e z ∈ V₁ ×ˢ U₂ := hψ_supp hz
    have hmem_pre : e z ∈ e.symm ⁻¹' s := hprod ⟨hez.1.1, hez.2⟩
    simpa [Set.mem_preimage] using hmem_pre
  refine ⟨φ, hφ_supp, ?_⟩
  rw [tauchiT2_pairing_explicit l φ₁ φ₂]
  have hpref_ne : ((1 : ℂ) / (-2 * Complex.I)) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hint_ne : ∫ w₁ : Fin 1 → ℂ, (w₁ 0) ^ l * (φ₁ w₁ : ℂ) ∂volume ≠ 0 := by
    intro h0
    let f : (Fin 1 → ℂ) → ℝ := fun w₁ ↦ ((w₁ 0) ^ l * star c₀).re * φ₁ w₁
    have hf_cont : Continuous f :=
      (Complex.continuous_re.comp (((continuous_apply 0).pow l).mul continuous_const)).mul
        φ₁.continuous
    have hf_supp : HasCompactSupport f := φ₁.hasCompactSupport.mul_left
    have hf_nonneg : 0 ≤ f := fun w₁ ↦ by
      change 0 ≤ f w₁
      by_cases hw : w₁ ∈ tsupport (φ₁ : (Fin 1 → ℂ) → ℝ)
      · exact mul_nonneg (le_of_lt (hφ₁_supp hw).2) (hφ₁_nonneg w₁)
      · simp [f, image_eq_zero_of_notMem_tsupport hw]
    have hφ₁_ne : ∃ wstar, φ₁ wstar ≠ 0 := by
      by_contra hall; push Not at hall
      have hint0 : ∫ w₁ : Fin 1 → ℂ, φ₁ w₁ ∂volume = 0 :=
        MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall hall)
      linarith
    obtain ⟨wstar, hwstar⟩ := hφ₁_ne
    have hwstar_supp : wstar ∈ V₁ := hφ₁_supp (subset_tsupport _ hwstar)
    have hf_pos_pt : f wstar ≠ 0 :=
      mul_ne_zero (ne_of_gt hwstar_supp.2) hwstar
    have hf_int_pos : 0 < ∫ w₁ : Fin 1 → ℂ, f w₁ ∂volume :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont
        (hf_cont.integrable_of_hasCompactSupport hf_supp) hf_nonneg hf_pos_pt
    have hf_eq : ∫ w₁ : Fin 1 → ℂ, f w₁ ∂volume =
        ((∫ w₁ : Fin 1 → ℂ, (w₁ 0) ^ l * (φ₁ w₁ : ℂ) ∂volume) * star c₀).re := by
      have hintC : Integrable (fun w₁ : Fin 1 → ℂ ↦ (w₁ 0) ^ l * (φ₁ w₁ : ℂ)) volume := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact ((continuous_apply 0).pow l).mul (Complex.continuous_ofReal.comp φ₁.continuous)
        · exact (φ₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
      let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star c₀))
      have hcomm := L.integral_comp_comm hintC
      have hL : (fun w₁ ↦ L ((w₁ 0) ^ l * (φ₁ w₁ : ℂ))) = f := by
        ext w₁
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          Complex.reCLM_apply, f]
        rw [show star c₀ * ((w₁ 0) ^ l * (φ₁ w₁ : ℂ)) =
            (φ₁ w₁ : ℝ) • ((w₁ 0) ^ l * star c₀) by simp [Complex.real_smul]; ring,
          Complex.smul_re, smul_eq_mul, mul_comm]
      rw [← hL, hcomm]
      simp [L, mul_comm]
    rw [hf_eq, h0, zero_mul, Complex.zero_re] at hf_int_pos
    exact lt_irrefl 0 hf_int_pos
  have hderiv_ne :
      (wirtingerAdjDTest^[l] (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0 ≠ 0 := by
    have hball_nhds : Metric.closedBall (0 : ℂ) b₂.rIn ∈ 𝓝 (0 : ℂ) :=
      Metric.closedBall_mem_nhds 0 b₂.rIn_pos
    have hφ₂_nhds :
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
          fun z ↦ (z.re : ℂ) ^ l := by
      filter_upwards [hball_nhds] with z hz
      simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply]
      change ((b₂ z * z.re ^ l : ℝ) : ℂ) = (z.re : ℂ) ^ l
      rw [b₂.one_of_mem_closedBall hz, one_mul, Complex.ofReal_pow]
    have hiter := wirtingerAdjDTest_iter_rePow_zero l hφ₂_nhds l le_rfl
    have h0 := hiter.eq_of_nhds
    simp only [Nat.sub_self, pow_zero, Complex.zero_re, Complex.ofReal_zero, mul_one,
      Nat.descFactorial_self] at h0
    rw [h0]
    exact mul_ne_zero (pow_ne_zero l (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  exact mul_ne_zero (mul_ne_zero hpref_ne hint_ne) hderiv_ne

/-- Exact distributional support $\mathrm{supp}(T_2^l) = \overline{O_{11\mathbb{R}}} =
O_{11\mathbb{R}} \cup O_{00\mathbb{R}}$ (`main.tex` line 606). -/
theorem dsupport_tauchiT2_eq (l : ℕ) :
    Distribution.dsupport (tauchiT2 l) = closure O11Real := by
  refine Set.Subset.antisymm ?_
    (closure_minimal (O11Real_subset_dsupport_tauchiT2 l) Distribution.isClosed_dsupport)
  rw [closure_O11Real_eq, tauchiT2_def, weylN2_smul_dist_eq]
  refine (dsupport_wirtingerAlgHom_subset xRealEquiv _ deltaZ2ConjDist).trans ?_
  refine (dsupport_wirtingerDelta_subset xRealEquiv).trans fun z hz ↦ ?_
  have hz1 : z.1 1 = 0 := by simpa [xRealEquiv_apply] using hz
  simp only [Set.mem_union, mem_O11Real_iff, mem_O00Real_iff]
  by_cases hz0 : z.1 0 = 0
  · exact Or.inr ⟨hz1, hz0⟩
  · exact Or.inl ⟨hz1, hz0⟩

/-- Every Tauchi distribution $T_2^l$ is nonzero (`main.tex` line 600). -/
theorem tauchiT2_ne_zero (l : ℕ) : tauchiT2 l ≠ 0 := by
  intro h0
  have hmem : rep11R ∈ Distribution.dsupport (tauchiT2 l) :=
    O11Real_subset_dsupport_tauchiT2 l rep11R_mem_O11Real
  rw [h0, Distribution.mem_dsupport_iff_forall_exists_ne] at hmem
  obtain ⟨φ, _, hne⟩ := hmem Set.univ trivial isOpen_univ
  exact hne rfl

/-- Linear independence of the family $\{T_2^l\}_{l \in \mathbb{N}}$ in
$\mathcal{D}'(X_\mathbb{R})$. -/
theorem linearIndependent_tauchiT2 : LinearIndependent ℂ tauchiT2 :=
  (iSupIndep_solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)).linearIndependent
    (solI1N2 _) tauchiT2_mem_solI1N2 tauchiT2_ne_zero

/-- Concrete distributional specialization of the solution-space diagram theorem (`main.tex`
lines 579–595) to $\mathcal{D}'(X_\mathbb{R})$. -/
theorem diagram_solutionSpaces_n2_dist :
    (solI3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) ≤
        solH3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) ∧
      (⨆ l : ℕ, solH1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l ≤
        solH3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) ∧
      (⨆ l : ℕ, solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l ≤
        solI3N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) ∧
      (⨆ l : ℕ, solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l ≤
        ⨆ l : ℕ, solH1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ) l) ∧
      iSupIndep (solH1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) ∧
      iSupIndep (solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)) ∧
      Function.Injective
        (DirectSum.coeLinearMap (solH1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ))) ∧
      Function.Injective
        (DirectSum.coeLinearMap (solI1N2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ))) :=
  diagram_solutionSpaces_n2 𝓓'((⊤ : TopologicalSpace.Opens XReal), ℂ)

end TauchiN2

end Papers.arxiv_2402_17340
