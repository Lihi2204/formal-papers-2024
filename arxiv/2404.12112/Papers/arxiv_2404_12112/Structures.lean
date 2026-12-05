module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.LieSuperalgebra.Basic

/-!
# Core Structures for BiHom-Supertrialgebras

Foundational `R`-superspace direct-product grading, Hom/BiHom-associative supertrialgebras,
Hom-superdialgebras, associative supertrialgebras, BiHom-associative superalgebras,
BiHom-dendriform and BiHom-tridendriform superalgebras, and operator/subalgebra predicates.

## Main declarations

- `Papers.arxiv_2404_12112.directProdGrading`,
  `Papers.arxiv_2404_12112.instDecompositionDirectProdGrading`,
  `Papers.arxiv_2404_12112.proj_directProdGrading`: binary direct-product superspace grading.
- `Papers.arxiv_2404_12112.HomSuperTrialgebra`, `Papers.arxiv_2404_12112.HomSuperDialgebra`,
  `Papers.arxiv_2404_12112.AssocSuperTrialgebra`: Hom-supertrialgebras, Hom-superdialgebras,
  and associative supertrialgebras.
- `Papers.arxiv_2404_12112.BiHomSuperAlgebra`,
  `Papers.arxiv_2404_12112.BiHomSuperTrialgebra`,
  `Papers.arxiv_2404_12112.BiHomSuperDendriform`,
  `Papers.arxiv_2404_12112.BiHomSuperTridendriform`: BiHom superalgebraic structures.
- `Papers.arxiv_2404_12112.BiHomSuperTrialgebra.IsMultiplicative`,
  `Papers.arxiv_2404_12112.BiHomSuperTrialgebra.IsRotaBaxterOp`,
  `Papers.arxiv_2404_12112.BiHomSuperTrialgebra.IsAveragingOp`,
  `Papers.arxiv_2404_12112.BiHomSuperTrialgebra.IsBiHomSubalgebra`:
  multiplicativity, Rota–Baxter operators, averaging operators, and BiHom-subalgebras.
- `Papers.arxiv_2404_12112.IsLiteralDef2`,
  `Papers.arxiv_2404_12112.IsLiteralRotaBaxterOp`: literal source axiom predicates.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`):
  Section 2 (Definition 2.1, Remark 2.1, Definition 2.2 `\label{def2}`, Remark 2.2 `\label{rq1}`,
  Definition 2.7 at lines 353–362, and Definition 2.13 at lines 471–480).

## Formalization Notes

- In Definition 2.2 (`\label{def2}`, `main.tex:166-178`), clause `(ii)` writes an unbound `r` and
  omits `(d ⊣ q) ⊣ ξ(y) = γ(d) ⊣ (q ⊣ y)`, clause `(iii)` writes `d ⊣ q` instead of `d ⊢ q`,
  clause `(iv)` swaps `γ` and `ξ` in the first two terms and omits
  `(d ⊢ q) ⊢ ξ(y) = γ(d) ⊢ (q ⊢ y)`, and `(d ⊥ q) ⊥ ξ(y) = γ(d) ⊥ (q ⊥ y)` is omitted.
  `BiHomSuperTrialgebra` uses the canonical 11 axioms matching Hom-supertrialgebras and the proofs
  in `main.tex`; `IsLiteralDef2` preserves the literal seven-clause display.
- In Definition 2.7 (`main.tex:353-362`), the first two Rota–Baxter identities swap `⊢`/`⊣` on
  the left-hand side and add an extra `λ`; `IsRotaBaxterOp` records the consistent weight-`c`
  identities, while `IsLiteralRotaBaxterOp` records the literal display.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra

/-! ### Direct product of two superspaces -/

section DirectProdGrading
variable (R : Type*) {N M : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M] [Module R M]

/-- Direct-product `R`-superspace grading `i ↦ (𝒮₁ i).prod (𝒮₂ i)` on `N × M`. -/
@[expose] def directProdGrading (𝒮₁ : ZMod 2 → Submodule R N) (𝒮₂ : ZMod 2 → Submodule R M)
    (i : ZMod 2) : Submodule R (N × M) := (𝒮₁ i).prod (𝒮₂ i)
/-- Definitional unfolding of `directProdGrading`. -/
theorem directProdGrading_def (𝒮₁ : ZMod 2 → Submodule R N) (𝒮₂ : ZMod 2 → Submodule R M)
    (i : ZMod 2) : directProdGrading R 𝒮₁ 𝒮₂ i = (𝒮₁ i).prod (𝒮₂ i) := rfl
@[simp, grind =] theorem mem_directProdGrading_iff {𝒮₁ : ZMod 2 → Submodule R N}
    {𝒮₂ : ZMod 2 → Submodule R M} {i : ZMod 2} {x : N × M} :
    x ∈ directProdGrading R 𝒮₁ 𝒮₂ i ↔ x.1 ∈ 𝒮₁ i ∧ x.2 ∈ 𝒮₂ i := Submodule.mem_prod

/-- Computable internal `ZMod 2`-decomposition on `N × M` induced by `𝒮₁` and `𝒮₂`. -/
instance instDecompositionDirectProdGrading (𝒮₁ : ZMod 2 → Submodule R N)
    (𝒮₂ : ZMod 2 → Submodule R M) [DirectSum.Decomposition 𝒮₁] [DirectSum.Decomposition 𝒮₂] :
    DirectSum.Decomposition (directProdGrading R 𝒮₁ 𝒮₂) :=
  let p (i : ZMod 2) : (N × M) →ₗ[R] ↥(directProdGrading R 𝒮₁ 𝒮₂ i) :=
    ((proj 𝒮₁ i).prodMap (proj 𝒮₂ i)).codRestrict (directProdGrading R 𝒮₁ 𝒮₂ i) fun x ↦
      (mem_directProdGrading_iff R).mpr ⟨proj_mem 𝒮₁ i x.1, proj_mem 𝒮₂ i x.2⟩
  DirectSum.Decomposition.ofLinearMap (directProdGrading R 𝒮₁ 𝒮₂)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(directProdGrading R 𝒮₁ 𝒮₂ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(directProdGrading R 𝒮₁ 𝒮₂ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Prod.ext
      (by simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.prodMap_apply,
          LinearMap.id_apply, Prod.fst_add]; exact proj_zero_add_proj_one 𝒮₁ x.1)
      (by simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.prodMap_apply,
          LinearMap.id_apply, Prod.snd_add]; exact proj_zero_add_proj_one 𝒮₂ x.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hy := (mem_directProdGrading_iff R).mp y.2
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show p 0 (y : N × M) = y from Subtype.ext (Prod.ext
            (proj_of_mem_same 𝒮₁ hy.1) (proj_of_mem_same 𝒮₂ hy.2)),
          show p 1 (y : N × M) = 0 from Subtype.ext (Prod.ext
            (proj_of_mem_ne 𝒮₁ hy.1 (by decide)) (proj_of_mem_ne 𝒮₂ hy.2 (by decide))),
          map_zero, add_zero]
      · rw [show p 0 (y : N × M) = 0 from Subtype.ext (Prod.ext
            (proj_of_mem_ne 𝒮₁ hy.1 (by decide)) (proj_of_mem_ne 𝒮₂ hy.2 (by decide))),
          show p 1 (y : N × M) = y from Subtype.ext (Prod.ext
            (proj_of_mem_same 𝒮₁ hy.1) (proj_of_mem_same 𝒮₂ hy.2)),
          map_zero, zero_add])

@[simp, grind =] theorem proj_directProdGrading (𝒮₁ : ZMod 2 → Submodule R N)
    (𝒮₂ : ZMod 2 → Submodule R M) [DirectSum.Decomposition 𝒮₁] [DirectSum.Decomposition 𝒮₂]
    (i : ZMod 2) (x : N × M) :
    proj (directProdGrading R 𝒮₁ 𝒮₂) i x = (proj 𝒮₁ i x.1, proj 𝒮₂ i x.2) := by
  have hx : (proj 𝒮₁ 0 x.1, proj 𝒮₂ 0 x.2) + (proj 𝒮₁ 1 x.1, proj 𝒮₂ 1 x.2) = x :=
    Prod.ext (proj_zero_add_proj_one 𝒮₁ x.1) (proj_zero_add_proj_one 𝒮₂ x.2)
  have h0 : (proj 𝒮₁ 0 x.1, proj 𝒮₂ 0 x.2) ∈ directProdGrading R 𝒮₁ 𝒮₂ 0 :=
    (mem_directProdGrading_iff R).mpr ⟨proj_mem 𝒮₁ 0 x.1, proj_mem 𝒮₂ 0 x.2⟩
  have h1 : (proj 𝒮₁ 1 x.1, proj 𝒮₂ 1 x.2) ∈ directProdGrading R 𝒮₁ 𝒮₂ 1 :=
    (mem_directProdGrading_iff R).mpr ⟨proj_mem 𝒮₁ 1 x.1, proj_mem 𝒮₂ 1 x.2⟩
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end DirectProdGrading

/-! ### Core superalgebraic structures -/

section CoreStructures
variable (R : Type*) {S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
  (𝒮 : ZMod 2 → Submodule R S)

/-- A Hom-associative supertrialgebra structure on an `R`-superspace `(S, 𝒮)`. -/
@[ext] structure HomSuperTrialgebra where
  /-- Left operation `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right operation `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Middle operation `botOp` (`⊥`). -/
  botOp : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Evenness of `botOp`. -/
  even_botOp : IsHomogeneousBilinearMap 𝒮 0 botOp
  /-- Twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- `gamma` preserves `dashv`. -/
  gamma_dashv : ∀ d q : S, gamma (dashv d q) = dashv (gamma d) (gamma q)
  /-- `gamma` preserves `vdash`. -/
  gamma_vdash : ∀ d q : S, gamma (vdash d q) = vdash (gamma d) (gamma q)
  /-- `gamma` preserves `botOp`. -/
  gamma_botOp : ∀ d q : S, gamma (botOp d q) = botOp (gamma d) (gamma q)
  /-- Hom-trialgebra axiom `(d ⊣ q) ⊣ γ y = γ d ⊣ (q ⊣ y)`. -/
  dashv_dashv_eq_dashv_dashv : ∀ d q y, dashv (dashv d q) (gamma y) = dashv (gamma d) (dashv q y)
  /-- Hom-trialgebra axiom `(d ⊣ q) ⊣ γ y = γ d ⊣ (q ⊢ y)`. -/
  dashv_dashv_eq_dashv_vdash : ∀ d q y, dashv (dashv d q) (gamma y) = dashv (gamma d) (vdash q y)
  /-- Hom-trialgebra axiom `(d ⊣ q) ⊣ γ y = γ d ⊣ (q ⊥ y)`. -/
  dashv_dashv_eq_dashv_botOp : ∀ d q y, dashv (dashv d q) (gamma y) = dashv (gamma d) (botOp q y)
  /-- Hom-trialgebra axiom `(d ⊢ q) ⊣ γ y = γ d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y, dashv (vdash d q) (gamma y) = vdash (gamma d) (dashv q y)
  /-- Hom-trialgebra axiom `(d ⊥ q) ⊣ γ y = γ d ⊥ (q ⊣ y)`. -/
  botOp_dashv_eq_botOp_dashv : ∀ d q y, dashv (botOp d q) (gamma y) = botOp (gamma d) (dashv q y)
  /-- Hom-trialgebra axiom `(d ⊣ q) ⊢ γ y = γ d ⊢ (q ⊢ y)`. -/
  dashv_vdash_eq_vdash_vdash : ∀ d q y, vdash (dashv d q) (gamma y) = vdash (gamma d) (vdash q y)
  /-- Hom-trialgebra axiom `(d ⊢ q) ⊢ γ y = γ d ⊢ (q ⊢ y)`. -/
  vdash_vdash_eq_vdash_vdash : ∀ d q y, vdash (vdash d q) (gamma y) = vdash (gamma d) (vdash q y)
  /-- Hom-trialgebra axiom `(d ⊥ q) ⊢ γ y = γ d ⊢ (q ⊢ y)`. -/
  botOp_vdash_eq_vdash_vdash : ∀ d q y, vdash (botOp d q) (gamma y) = vdash (gamma d) (vdash q y)
  /-- Hom-trialgebra axiom `(d ⊣ q) ⊥ γ y = γ d ⊥ (q ⊢ y)`. -/
  dashv_botOp_eq_botOp_vdash : ∀ d q y, botOp (dashv d q) (gamma y) = botOp (gamma d) (vdash q y)
  /-- Hom-trialgebra axiom `(d ⊢ q) ⊥ γ y = γ d ⊢ (q ⊥ y)`. -/
  vdash_botOp_eq_vdash_botOp : ∀ d q y, botOp (vdash d q) (gamma y) = vdash (gamma d) (botOp q y)
  /-- Hom-trialgebra axiom `(d ⊥ q) ⊥ γ y = γ d ⊥ (q ⊥ y)`. -/
  botOp_botOp_eq_botOp_botOp : ∀ d q y, botOp (botOp d q) (gamma y) = botOp (gamma d) (botOp q y)

/-- A Hom-associative superdialgebra structure on an `R`-superspace `(S, 𝒮)`. -/
@[ext] structure HomSuperDialgebra where
  /-- Left operation `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right operation `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- `gamma` preserves `dashv`. -/
  gamma_dashv : ∀ d q : S, gamma (dashv d q) = dashv (gamma d) (gamma q)
  /-- `gamma` preserves `vdash`. -/
  gamma_vdash : ∀ d q : S, gamma (vdash d q) = vdash (gamma d) (gamma q)
  /-- Hom-dialgebra axiom `(d ⊣ q) ⊣ γ y = γ d ⊣ (q ⊣ y)`. -/
  dashv_dashv_eq_dashv_dashv : ∀ d q y, dashv (dashv d q) (gamma y) = dashv (gamma d) (dashv q y)
  /-- Hom-dialgebra axiom `(d ⊣ q) ⊣ γ y = γ d ⊣ (q ⊢ y)`. -/
  dashv_dashv_eq_dashv_vdash : ∀ d q y, dashv (dashv d q) (gamma y) = dashv (gamma d) (vdash q y)
  /-- Hom-dialgebra axiom `(d ⊢ q) ⊣ γ y = γ d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y, dashv (vdash d q) (gamma y) = vdash (gamma d) (dashv q y)
  /-- Hom-dialgebra axiom `(d ⊣ q) ⊢ γ y = γ d ⊢ (q ⊢ y)`. -/
  dashv_vdash_eq_vdash_vdash : ∀ d q y, vdash (dashv d q) (gamma y) = vdash (gamma d) (vdash q y)
  /-- Hom-dialgebra axiom `(d ⊢ q) ⊢ γ y = γ d ⊢ (q ⊢ y)`. -/
  vdash_vdash_eq_vdash_vdash : ∀ d q y, vdash (vdash d q) (gamma y) = vdash (gamma d) (vdash q y)

/-- An associative supertrialgebra structure on an `R`-superspace `(S, 𝒮)`. -/
@[ext] structure AssocSuperTrialgebra where
  /-- Left operation `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right operation `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Middle operation `botOp` (`⊥`). -/
  botOp : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Evenness of `botOp`. -/
  even_botOp : IsHomogeneousBilinearMap 𝒮 0 botOp
  /-- Trialgebra axiom `(d ⊣ q) ⊣ y = d ⊣ (q ⊣ y)`. -/
  dashv_dashv_eq_dashv_dashv : ∀ d q y : S, dashv (dashv d q) y = dashv d (dashv q y)
  /-- Trialgebra axiom `(d ⊣ q) ⊣ y = d ⊣ (q ⊢ y)`. -/
  dashv_dashv_eq_dashv_vdash : ∀ d q y : S, dashv (dashv d q) y = dashv d (vdash q y)
  /-- Trialgebra axiom `(d ⊣ q) ⊣ y = d ⊣ (q ⊥ y)`. -/
  dashv_dashv_eq_dashv_botOp : ∀ d q y : S, dashv (dashv d q) y = dashv d (botOp q y)
  /-- Trialgebra axiom `(d ⊢ q) ⊣ y = d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y : S, dashv (vdash d q) y = vdash d (dashv q y)
  /-- Trialgebra axiom `(d ⊥ q) ⊣ y = d ⊥ (q ⊣ y)`. -/
  botOp_dashv_eq_botOp_dashv : ∀ d q y : S, dashv (botOp d q) y = botOp d (dashv q y)
  /-- Trialgebra axiom `(d ⊣ q) ⊢ y = d ⊢ (q ⊢ y)`. -/
  dashv_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (dashv d q) y = vdash d (vdash q y)
  /-- Trialgebra axiom `(d ⊢ q) ⊢ y = d ⊢ (q ⊢ y)`. -/
  vdash_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (vdash d q) y = vdash d (vdash q y)
  /-- Trialgebra axiom `(d ⊥ q) ⊢ y = d ⊢ (q ⊢ y)`. -/
  botOp_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (botOp d q) y = vdash d (vdash q y)
  /-- Trialgebra axiom `(d ⊣ q) ⊥ y = d ⊥ (q ⊢ y)`. -/
  dashv_botOp_eq_botOp_vdash : ∀ d q y : S, botOp (dashv d q) y = botOp d (vdash q y)
  /-- Trialgebra axiom `(d ⊢ q) ⊥ y = d ⊢ (q ⊥ y)`. -/
  vdash_botOp_eq_vdash_botOp : ∀ d q y : S, botOp (vdash d q) y = vdash d (botOp q y)
  /-- Trialgebra axiom `(d ⊥ q) ⊥ y = d ⊥ (q ⊥ y)`. -/
  botOp_botOp_eq_botOp_botOp : ∀ d q y : S, botOp (botOp d q) y = botOp d (botOp q y)

/-- A BiHom-associative superalgebra structure on an `R`-superspace `(S, 𝒮)`. -/
@[ext] structure BiHomSuperAlgebra where
  /-- Binary multiplication `mul`. -/
  mul : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `mul`. -/
  even_mul : IsHomogeneousBilinearMap 𝒮 0 mul
  /-- Left twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Right twisting even linear endomorphism `ξ`. -/
  xi : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- Evenness of `xi`. -/
  even_xi : TauCeti.LinearMap.IsHomogeneous xi 𝒮 𝒮 0
  /-- Commutativity `γ ∘ ξ = ξ ∘ γ`. -/
  gamma_comp_xi : gamma.comp xi = xi.comp gamma
  /-- BiHom-associativity `(d * q) * ξ y = γ d * (q * y)`. -/
  mul_assoc_bihom : ∀ d q y : S, mul (mul d q) (xi y) = mul (gamma d) (mul q y)

/-- A BiHom-associative supertrialgebra structure on `(S, 𝒮)` with the canonical 11 axioms. -/
@[ext] structure BiHomSuperTrialgebra where
  /-- Left operation `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right operation `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Middle operation `botOp` (`⊥`). -/
  botOp : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Evenness of `botOp`. -/
  even_botOp : IsHomogeneousBilinearMap 𝒮 0 botOp
  /-- Left twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Right twisting even linear endomorphism `ξ`. -/
  xi : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- Evenness of `xi`. -/
  even_xi : TauCeti.LinearMap.IsHomogeneous xi 𝒮 𝒮 0
  /-- Commutativity `γ ∘ ξ = ξ ∘ γ`. -/
  gamma_comp_xi : gamma.comp xi = xi.comp gamma
  /-- BiHom-trialgebra axiom `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊣ y)`. -/
  dashv_dashv_eq_dashv_dashv : ∀ d q y : S, dashv (dashv d q) (xi y) = dashv (gamma d) (dashv q y)
  /-- BiHom-trialgebra axiom `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊢ y)`. -/
  dashv_dashv_eq_dashv_vdash : ∀ d q y : S, dashv (dashv d q) (xi y) = dashv (gamma d) (vdash q y)
  /-- BiHom-trialgebra axiom `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊥ y)`. -/
  dashv_dashv_eq_dashv_botOp : ∀ d q y : S, dashv (dashv d q) (xi y) = dashv (gamma d) (botOp q y)
  /-- BiHom-trialgebra axiom `(d ⊢ q) ⊣ ξ y = γ d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y : S, dashv (vdash d q) (xi y) = vdash (gamma d) (dashv q y)
  /-- BiHom-trialgebra axiom `(d ⊥ q) ⊣ ξ y = γ d ⊥ (q ⊣ y)`. -/
  botOp_dashv_eq_botOp_dashv : ∀ d q y : S, dashv (botOp d q) (xi y) = botOp (gamma d) (dashv q y)
  /-- BiHom-trialgebra axiom `(d ⊣ q) ⊢ ξ y = γ d ⊢ (q ⊢ y)`. -/
  dashv_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (dashv d q) (xi y) = vdash (gamma d) (vdash q y)
  /-- BiHom-trialgebra axiom `(d ⊢ q) ⊢ ξ y = γ d ⊢ (q ⊢ y)`. -/
  vdash_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (vdash d q) (xi y) = vdash (gamma d) (vdash q y)
  /-- BiHom-trialgebra axiom `(d ⊥ q) ⊢ ξ y = γ d ⊢ (q ⊢ y)`. -/
  botOp_vdash_eq_vdash_vdash : ∀ d q y : S, vdash (botOp d q) (xi y) = vdash (gamma d) (vdash q y)
  /-- BiHom-trialgebra axiom `(d ⊣ q) ⊥ ξ y = γ d ⊥ (q ⊢ y)`. -/
  dashv_botOp_eq_botOp_vdash : ∀ d q y : S, botOp (dashv d q) (xi y) = botOp (gamma d) (vdash q y)
  /-- BiHom-trialgebra axiom `(d ⊢ q) ⊥ ξ y = γ d ⊢ (q ⊥ y)`. -/
  vdash_botOp_eq_vdash_botOp : ∀ d q y : S, botOp (vdash d q) (xi y) = vdash (gamma d) (botOp q y)
  /-- BiHom-trialgebra axiom `(d ⊥ q) ⊥ ξ y = γ d ⊥ (q ⊥ y)`. -/
  botOp_botOp_eq_botOp_botOp : ∀ d q y : S, botOp (botOp d q) (xi y) = botOp (gamma d) (botOp q y)

/-- A BiHom-dendriform superalgebra structure on `(S, 𝒮)`. -/
@[ext] structure BiHomSuperDendriform where
  /-- Left dendriform product `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right dendriform product `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Left twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Right twisting even linear endomorphism `ξ`. -/
  xi : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- Evenness of `xi`. -/
  even_xi : TauCeti.LinearMap.IsHomogeneous xi 𝒮 𝒮 0
  /-- Commutativity `γ ∘ ξ = ξ ∘ γ`. -/
  gamma_comp_xi : gamma.comp xi = xi.comp gamma
  /-- BiHom-dendriform axiom `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊣ y + q ⊢ y)`. -/
  dashv_dashv_eq_dashv_add :
    ∀ d q y : S, dashv (dashv d q) (xi y) = dashv (gamma d) (dashv q y + vdash q y)
  /-- BiHom-dendriform axiom `(d ⊢ q) ⊣ ξ y = γ d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y : S, dashv (vdash d q) (xi y) = vdash (gamma d) (dashv q y)
  /-- BiHom-dendriform axiom `(d ⊣ q + d ⊢ q) ⊢ ξ y = γ d ⊢ (q ⊢ y)`. -/
  add_vdash_eq_vdash_vdash :
    ∀ d q y : S, vdash (dashv d q + vdash d q) (xi y) = vdash (gamma d) (vdash q y)

/-- A BiHom-tridendriform superalgebra structure on `(S, 𝒮)`. -/
@[ext] structure BiHomSuperTridendriform where
  /-- Left tridendriform product `dashv` (`⊣`). -/
  dashv : S →ₗ[R] S →ₗ[R] S
  /-- Right tridendriform product `vdash` (`⊢`). -/
  vdash : S →ₗ[R] S →ₗ[R] S
  /-- Middle tridendriform product `botOp` (`⊥`). -/
  botOp : S →ₗ[R] S →ₗ[R] S
  /-- Evenness of `dashv`. -/
  even_dashv : IsHomogeneousBilinearMap 𝒮 0 dashv
  /-- Evenness of `vdash`. -/
  even_vdash : IsHomogeneousBilinearMap 𝒮 0 vdash
  /-- Evenness of `botOp`. -/
  even_botOp : IsHomogeneousBilinearMap 𝒮 0 botOp
  /-- Left twisting even linear endomorphism `γ`. -/
  gamma : S →ₗ[R] S
  /-- Right twisting even linear endomorphism `ξ`. -/
  xi : S →ₗ[R] S
  /-- Evenness of `gamma`. -/
  even_gamma : TauCeti.LinearMap.IsHomogeneous gamma 𝒮 𝒮 0
  /-- Evenness of `xi`. -/
  even_xi : TauCeti.LinearMap.IsHomogeneous xi 𝒮 𝒮 0
  /-- Commutativity `γ ∘ ξ = ξ ∘ γ`. -/
  gamma_comp_xi : gamma.comp xi = xi.comp gamma
  /-- BiHom-tridendriform axiom `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊣ y + q ⊢ y + q ⊥ y)`. -/
  dashv_dashv_eq_dashv_add :
    ∀ d q y : S, dashv (dashv d q) (xi y) = dashv (gamma d) (dashv q y + vdash q y + botOp q y)
  /-- BiHom-tridendriform axiom `(d ⊢ q) ⊣ ξ y = γ d ⊢ (q ⊣ y)`. -/
  vdash_dashv_eq_vdash_dashv : ∀ d q y : S, dashv (vdash d q) (xi y) = vdash (gamma d) (dashv q y)
  /-- BiHom-tridendriform axiom `(d ⊣ q + d ⊢ q + d ⊥ q) ⊢ ξ y = γ d ⊢ (q ⊢ y)`. -/
  add_vdash_eq_vdash_vdash :
    ∀ d q y : S, vdash (dashv d q + vdash d q + botOp d q) (xi y) = vdash (gamma d) (vdash q y)
  /-- BiHom-tridendriform axiom `(d ⊣ q) ⊥ ξ y = γ d ⊥ (q ⊢ y)`. -/
  dashv_botOp_eq_botOp_vdash : ∀ d q y : S, botOp (dashv d q) (xi y) = botOp (gamma d) (vdash q y)
  /-- BiHom-tridendriform axiom `(d ⊢ q) ⊥ ξ y = γ d ⊢ (q ⊥ y)`. -/
  vdash_botOp_eq_vdash_botOp : ∀ d q y : S, botOp (vdash d q) (xi y) = vdash (gamma d) (botOp q y)
  /-- BiHom-tridendriform axiom `(d ⊥ q) ⊣ ξ y = γ d ⊥ (q ⊣ y)`. -/
  botOp_dashv_eq_botOp_dashv : ∀ d q y : S, dashv (botOp d q) (xi y) = botOp (gamma d) (dashv q y)
  /-- BiHom-tridendriform axiom `(d ⊥ q) ⊥ ξ y = γ d ⊥ (q ⊥ y)`. -/
  botOp_botOp_eq_botOp_botOp : ∀ d q y : S, botOp (botOp d q) (xi y) = botOp (gamma d) (botOp q y)

end CoreStructures

/-! ### Predicates, operators, substructures, and Remark 2.1 bridges -/

namespace HomSuperTrialgebra
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

@[simp, grind =] theorem gamma_dashv_apply (H : HomSuperTrialgebra R 𝒮) (d q : S) :
    H.gamma (H.dashv d q) = H.dashv (H.gamma d) (H.gamma q) := H.gamma_dashv d q
@[simp, grind =] theorem gamma_vdash_apply (H : HomSuperTrialgebra R 𝒮) (d q : S) :
    H.gamma (H.vdash d q) = H.vdash (H.gamma d) (H.gamma q) := H.gamma_vdash d q
@[simp, grind =] theorem gamma_botOp_apply (H : HomSuperTrialgebra R 𝒮) (d q : S) :
    H.gamma (H.botOp d q) = H.botOp (H.gamma d) (H.gamma q) := H.gamma_botOp d q

/-- Forgetful conversion from a `HomSuperTrialgebra` to a `HomSuperDialgebra` (omitting `botOp`). -/
def toHomSuperDialgebra (H : HomSuperTrialgebra R 𝒮) : HomSuperDialgebra R 𝒮 where
  dashv := H.dashv; vdash := H.vdash; even_dashv := H.even_dashv; even_vdash := H.even_vdash
  gamma := H.gamma; even_gamma := H.even_gamma
  gamma_dashv := H.gamma_dashv; gamma_vdash := H.gamma_vdash
  dashv_dashv_eq_dashv_dashv := H.dashv_dashv_eq_dashv_dashv
  dashv_dashv_eq_dashv_vdash := H.dashv_dashv_eq_dashv_vdash
  vdash_dashv_eq_vdash_dashv := H.vdash_dashv_eq_vdash_dashv
  dashv_vdash_eq_vdash_vdash := H.dashv_vdash_eq_vdash_vdash
  vdash_vdash_eq_vdash_vdash := H.vdash_vdash_eq_vdash_vdash

@[simp, grind =] theorem toHomSuperDialgebra_dashv (H : HomSuperTrialgebra R 𝒮) :
    H.toHomSuperDialgebra.dashv = H.dashv := by rfl
@[simp, grind =] theorem toHomSuperDialgebra_vdash (H : HomSuperTrialgebra R 𝒮) :
    H.toHomSuperDialgebra.vdash = H.vdash := by rfl
@[simp, grind =] theorem toHomSuperDialgebra_gamma (H : HomSuperTrialgebra R 𝒮) :
    H.toHomSuperDialgebra.gamma = H.gamma := by rfl

end HomSuperTrialgebra

namespace HomSuperDialgebra
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

@[simp, grind =] theorem gamma_dashv_apply (D : HomSuperDialgebra R 𝒮) (d q : S) :
    D.gamma (D.dashv d q) = D.dashv (D.gamma d) (D.gamma q) := D.gamma_dashv d q
@[simp, grind =] theorem gamma_vdash_apply (D : HomSuperDialgebra R 𝒮) (d q : S) :
    D.gamma (D.vdash d q) = D.vdash (D.gamma d) (D.gamma q) := D.gamma_vdash d q

end HomSuperDialgebra

namespace BiHomSuperAlgebra
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

/-- Pointwise commutativity of `A.gamma` and `A.xi`. -/
theorem gamma_xi_apply (A : BiHomSuperAlgebra R 𝒮) (x : S) :
    A.gamma (A.xi x) = A.xi (A.gamma x) := LinearMap.congr_fun A.gamma_comp_xi x

/-- A `BiHomSuperAlgebra` is multiplicative if `gamma` and `xi` preserve `mul`. -/
def IsMultiplicative (A : BiHomSuperAlgebra R 𝒮) : Prop :=
  (∀ d q, A.gamma (A.mul d q) = A.mul (A.gamma d) (A.gamma q)) ∧
    (∀ d q, A.xi (A.mul d q) = A.mul (A.xi d) (A.xi q))
/-- Definitional unfolding of `BiHomSuperAlgebra.IsMultiplicative`. -/
theorem isMultiplicative_def (A : BiHomSuperAlgebra R 𝒮) :
    A.IsMultiplicative = ((∀ d q, A.gamma (A.mul d q) = A.mul (A.gamma d) (A.gamma q)) ∧
      (∀ d q, A.xi (A.mul d q) = A.mul (A.xi d) (A.xi q))) := by rfl
@[simp, grind =] theorem isMultiplicative_iff {A : BiHomSuperAlgebra R 𝒮} :
    A.IsMultiplicative ↔ (∀ d q, A.gamma (A.mul d q) = A.mul (A.gamma d) (A.gamma q)) ∧
      (∀ d q, A.xi (A.mul d q) = A.mul (A.xi d) (A.xi q)) := by rfl
/-- `gamma` preserves `mul` for a multiplicative `BiHomSuperAlgebra`. -/
theorem IsMultiplicative.gamma_mul {A : BiHomSuperAlgebra R 𝒮} (hA : A.IsMultiplicative)
    (d q : S) : A.gamma (A.mul d q) = A.mul (A.gamma d) (A.gamma q) := hA.1 d q
/-- `xi` preserves `mul` for a multiplicative `BiHomSuperAlgebra`. -/
theorem IsMultiplicative.xi_mul {A : BiHomSuperAlgebra R 𝒮} (hA : A.IsMultiplicative)
    (d q : S) : A.xi (A.mul d q) = A.mul (A.xi d) (A.xi q) := hA.2 d q

/-- An even linear endomorphism `lam` commuting with `gamma` and `xi` is a Rota–Baxter operator
of weight `c` on `A` if it satisfies the weight-`c` Rota–Baxter identity for `A.mul`. -/
def IsRotaBaxterOp (A : BiHomSuperAlgebra R 𝒮) (c : R) (lam : S →ₗ[R] S) : Prop :=
  TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧ A.gamma.comp lam = lam.comp A.gamma ∧
    A.xi.comp lam = lam.comp A.xi ∧
    ∀ d v, A.mul (lam d) (lam v) = lam (A.mul (lam d) v + A.mul d (lam v) + c • A.mul d v)
/-- Definitional unfolding of `BiHomSuperAlgebra.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (A : BiHomSuperAlgebra R 𝒮) (c : R) (lam : S →ₗ[R] S) :
    A.IsRotaBaxterOp c lam = (TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      A.gamma.comp lam = lam.comp A.gamma ∧ A.xi.comp lam = lam.comp A.xi ∧
      ∀ d v, A.mul (lam d) (lam v) = lam (A.mul (lam d) v + A.mul d (lam v) + c • A.mul d v)) :=
  by rfl
@[simp, grind =] theorem isRotaBaxterOp_iff {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S} :
    A.IsRotaBaxterOp c lam ↔ TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      A.gamma.comp lam = lam.comp A.gamma ∧ A.xi.comp lam = lam.comp A.xi ∧
      ∀ d v, A.mul (lam d) (lam v) = lam (A.mul (lam d) v + A.mul d (lam v) + c • A.mul d v) :=
  by rfl
/-- Homogeneity of a Rota–Baxter operator on a `BiHomSuperAlgebra`. -/
theorem IsRotaBaxterOp.isHomogeneous {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S}
    (h : A.IsRotaBaxterOp c lam) : TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 := h.1
/-- Commutation with `gamma` for a Rota–Baxter operator on a `BiHomSuperAlgebra`. -/
theorem IsRotaBaxterOp.gamma_comm {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S}
    (h : A.IsRotaBaxterOp c lam) (x : S) : A.gamma (lam x) = lam (A.gamma x) :=
  LinearMap.congr_fun h.2.1 x
/-- Commutation with `xi` for a Rota–Baxter operator on a `BiHomSuperAlgebra`. -/
theorem IsRotaBaxterOp.xi_comm {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S}
    (h : A.IsRotaBaxterOp c lam) (x : S) : A.xi (lam x) = lam (A.xi x) :=
  LinearMap.congr_fun h.2.2.1 x
/-- Weight-`c` Rota–Baxter identity for `A.mul`. -/
theorem IsRotaBaxterOp.mul_eq {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S}
    (h : A.IsRotaBaxterOp c lam) (d v : S) :
    A.mul (lam d) (lam v) = lam (A.mul (lam d) v + A.mul d (lam v) + c • A.mul d v) := h.2.2.2 d v

end BiHomSuperAlgebra

/-- Seven-clause literal BiHom-trialgebra axiom predicate with an unbound variable and swapped
operation and twist clauses as printed in the source display. -/
def IsLiteralDef2 {R S : Type*} [CommSemiring R] [AddCommMonoid S] [Module R S]
    (dashv vdash botOp : S →ₗ[R] S →ₗ[R] S) (gamma xi : S →ₗ[R] S) : Prop :=
  gamma.comp xi = xi.comp gamma ∧
    (∀ d q y r, dashv (dashv d q) (xi y) = dashv (gamma d) (vdash q r) ∧
      dashv (gamma d) (vdash q r) = dashv (gamma d) (botOp q y)) ∧
    (∀ d q y, dashv (dashv d q) (xi y) = vdash (gamma d) (dashv q y)) ∧
    (∀ d q y, vdash (dashv d q) (gamma y) = vdash (xi d) (vdash q y) ∧
      vdash (xi d) (vdash q y) = vdash (botOp d q) (xi y)) ∧
    (∀ d q y, dashv (botOp d q) (xi y) = botOp (gamma d) (dashv q y)) ∧
    (∀ d q y, botOp (dashv d q) (xi y) = botOp (gamma d) (vdash q y)) ∧
    (∀ d q y, botOp (vdash d q) (xi y) = vdash (gamma d) (botOp q y))
/-- Definitional unfolding of `IsLiteralDef2`. -/
theorem isLiteralDef2_def {R S : Type*} [CommSemiring R] [AddCommMonoid S] [Module R S]
    (dashv vdash botOp : S →ₗ[R] S →ₗ[R] S) (gamma xi : S →ₗ[R] S) :
    IsLiteralDef2 dashv vdash botOp gamma xi = (gamma.comp xi = xi.comp gamma ∧
      (∀ d q y r, dashv (dashv d q) (xi y) = dashv (gamma d) (vdash q r) ∧
        dashv (gamma d) (vdash q r) = dashv (gamma d) (botOp q y)) ∧
      (∀ d q y, dashv (dashv d q) (xi y) = vdash (gamma d) (dashv q y)) ∧
      (∀ d q y, vdash (dashv d q) (gamma y) = vdash (xi d) (vdash q y) ∧
        vdash (xi d) (vdash q y) = vdash (botOp d q) (xi y)) ∧
      (∀ d q y, dashv (botOp d q) (xi y) = botOp (gamma d) (dashv q y)) ∧
      (∀ d q y, botOp (dashv d q) (xi y) = botOp (gamma d) (vdash q y)) ∧
      (∀ d q y, botOp (vdash d q) (xi y) = vdash (gamma d) (botOp q y))) := by rfl
@[simp, grind =] theorem isLiteralDef2_iff {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    [Module R S] {dashv vdash botOp : S →ₗ[R] S →ₗ[R] S} {gamma xi : S →ₗ[R] S} :
    IsLiteralDef2 dashv vdash botOp gamma xi ↔ gamma.comp xi = xi.comp gamma ∧
      (∀ d q y r, dashv (dashv d q) (xi y) = dashv (gamma d) (vdash q r) ∧
        dashv (gamma d) (vdash q r) = dashv (gamma d) (botOp q y)) ∧
      (∀ d q y, dashv (dashv d q) (xi y) = vdash (gamma d) (dashv q y)) ∧
      (∀ d q y, vdash (dashv d q) (gamma y) = vdash (xi d) (vdash q y) ∧
        vdash (xi d) (vdash q y) = vdash (botOp d q) (xi y)) ∧
      (∀ d q y, dashv (botOp d q) (xi y) = botOp (gamma d) (dashv q y)) ∧
      (∀ d q y, botOp (dashv d q) (xi y) = botOp (gamma d) (vdash q y)) ∧
      (∀ d q y, botOp (vdash d q) (xi y) = vdash (gamma d) (botOp q y)) := by rfl

/-- Literal Rota–Baxter predicate with swapped `vdash`/`dashv` and iterated `lam (lam v)` on the
left-hand side as printed in the source display. -/
def IsLiteralRotaBaxterOp {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) (c : R)
    (lam : S →ₗ[R] S) : Prop :=
  T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
    (∀ d v, T.vdash (lam d) (lam v) =
      lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
    (∀ d v, T.dashv (lam d) (lam (lam v)) =
      lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
    (∀ d v, T.botOp (lam d) (lam v) =
      lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v))
/-- Definitional unfolding of `IsLiteralRotaBaxterOp`. -/
theorem isLiteralRotaBaxterOp_def {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) (c : R)
    (lam : S →ₗ[R] S) :
    IsLiteralRotaBaxterOp T c lam =
      (T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
        (∀ d v, T.vdash (lam d) (lam v) =
          lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
        (∀ d v, T.dashv (lam d) (lam (lam v)) =
          lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
        (∀ d v, T.botOp (lam d) (lam v) =
          lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v))) := by rfl
@[simp, grind =] theorem isLiteralRotaBaxterOp_iff {R S : Type*} [CommRing R] [AddCommGroup S]
    [Module R S] {𝒮 : ZMod 2 → Submodule R S} {T : BiHomSuperTrialgebra R 𝒮} {c : R}
    {lam : S →ₗ[R] S} :
    IsLiteralRotaBaxterOp T c lam ↔
      T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
        (∀ d v, T.vdash (lam d) (lam v) =
          lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
        (∀ d v, T.dashv (lam d) (lam (lam v)) =
          lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
        (∀ d v, T.botOp (lam d) (lam v) =
          lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v)) := by rfl

namespace BiHomSuperTrialgebra
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

/-- Pointwise commutativity of `T.gamma` and `T.xi`. -/
theorem gamma_xi_apply (T : BiHomSuperTrialgebra R 𝒮) (x : S) :
    T.gamma (T.xi x) = T.xi (T.gamma x) := LinearMap.congr_fun T.gamma_comp_xi x

/-- A `BiHomSuperTrialgebra` is multiplicative if `gamma` and `xi` preserve all three
operations `dashv`, `vdash`, and `botOp`. -/
def IsMultiplicative (T : BiHomSuperTrialgebra R 𝒮) : Prop :=
  (∀ d q, T.gamma (T.dashv d q) = T.dashv (T.gamma d) (T.gamma q)) ∧
    (∀ d q, T.xi (T.dashv d q) = T.dashv (T.xi d) (T.xi q)) ∧
    (∀ d q, T.gamma (T.vdash d q) = T.vdash (T.gamma d) (T.gamma q)) ∧
    (∀ d q, T.xi (T.vdash d q) = T.vdash (T.xi d) (T.xi q)) ∧
    (∀ d q, T.gamma (T.botOp d q) = T.botOp (T.gamma d) (T.gamma q)) ∧
    (∀ d q, T.xi (T.botOp d q) = T.botOp (T.xi d) (T.xi q))
/-- Definitional unfolding of `BiHomSuperTrialgebra.IsMultiplicative`. -/
theorem isMultiplicative_def (T : BiHomSuperTrialgebra R 𝒮) :
    T.IsMultiplicative = ((∀ d q, T.gamma (T.dashv d q) = T.dashv (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.dashv d q) = T.dashv (T.xi d) (T.xi q)) ∧
      (∀ d q, T.gamma (T.vdash d q) = T.vdash (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.vdash d q) = T.vdash (T.xi d) (T.xi q)) ∧
      (∀ d q, T.gamma (T.botOp d q) = T.botOp (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.botOp d q) = T.botOp (T.xi d) (T.xi q))) := by rfl
@[simp, grind =] theorem isMultiplicative_iff {T : BiHomSuperTrialgebra R 𝒮} :
    T.IsMultiplicative ↔ (∀ d q, T.gamma (T.dashv d q) = T.dashv (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.dashv d q) = T.dashv (T.xi d) (T.xi q)) ∧
      (∀ d q, T.gamma (T.vdash d q) = T.vdash (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.vdash d q) = T.vdash (T.xi d) (T.xi q)) ∧
      (∀ d q, T.gamma (T.botOp d q) = T.botOp (T.gamma d) (T.gamma q)) ∧
      (∀ d q, T.xi (T.botOp d q) = T.botOp (T.xi d) (T.xi q)) := by rfl
/-- `gamma` preserves `dashv` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.gamma_dashv {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.gamma (T.dashv d q) = T.dashv (T.gamma d) (T.gamma q) := hT.1 d q
/-- `xi` preserves `dashv` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.xi_dashv {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.xi (T.dashv d q) = T.dashv (T.xi d) (T.xi q) := hT.2.1 d q
/-- `gamma` preserves `vdash` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.gamma_vdash {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.gamma (T.vdash d q) = T.vdash (T.gamma d) (T.gamma q) := hT.2.2.1 d q
/-- `xi` preserves `vdash` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.xi_vdash {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.xi (T.vdash d q) = T.vdash (T.xi d) (T.xi q) := hT.2.2.2.1 d q
/-- `gamma` preserves `botOp` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.gamma_botOp {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.gamma (T.botOp d q) = T.botOp (T.gamma d) (T.gamma q) := hT.2.2.2.2.1 d q
/-- `xi` preserves `botOp` for a multiplicative `BiHomSuperTrialgebra`. -/
theorem IsMultiplicative.xi_botOp {T : BiHomSuperTrialgebra R 𝒮} (hT : T.IsMultiplicative)
    (d q : S) : T.xi (T.botOp d q) = T.botOp (T.xi d) (T.xi q) := hT.2.2.2.2.2 d q

/-- An even linear endomorphism `lam` commuting with `gamma` and `xi` is a Rota–Baxter operator
of weight `c` on `T` if it satisfies the weight-`c` Rota–Baxter laws for all three products. -/
def IsRotaBaxterOp (T : BiHomSuperTrialgebra R 𝒮) (c : R) (lam : S →ₗ[R] S) : Prop :=
  TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧ T.gamma.comp lam = lam.comp T.gamma ∧
    T.xi.comp lam = lam.comp T.xi ∧
    (∀ d v, T.dashv (lam d) (lam v) =
      lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
    (∀ d v, T.vdash (lam d) (lam v) =
      lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
    (∀ d v, T.botOp (lam d) (lam v) =
      lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v))
/-- Definitional unfolding of `BiHomSuperTrialgebra.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (T : BiHomSuperTrialgebra R 𝒮) (c : R) (lam : S →ₗ[R] S) :
    T.IsRotaBaxterOp c lam = (TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
      (∀ d v, T.dashv (lam d) (lam v) =
        lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
      (∀ d v, T.vdash (lam d) (lam v) =
        lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
      (∀ d v, T.botOp (lam d) (lam v) =
        lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v))) := by rfl
@[simp, grind =] theorem isRotaBaxterOp_iff {T : BiHomSuperTrialgebra R 𝒮} {c : R}
    {lam : S →ₗ[R] S} : T.IsRotaBaxterOp c lam ↔ TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
      (∀ d v, T.dashv (lam d) (lam v) =
        lam (T.dashv (lam d) v + T.dashv d (lam v) + c • T.dashv d v)) ∧
      (∀ d v, T.vdash (lam d) (lam v) =
        lam (T.vdash (lam d) v + T.vdash d (lam v) + c • T.vdash d v)) ∧
      (∀ d v, T.botOp (lam d) (lam v) =
        lam (T.botOp (lam d) v + T.botOp d (lam v) + c • T.botOp d v)) := by rfl

/-- An even linear endomorphism `lam` commuting with `gamma` and `xi` is an averaging operator
on `T` if `lam (lam d ∘ r) = lam d ∘ lam r = lam (d ∘ lam r)` for all three products. -/
def IsAveragingOp (T : BiHomSuperTrialgebra R 𝒮) (lam : S →ₗ[R] S) : Prop :=
  TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧ T.gamma.comp lam = lam.comp T.gamma ∧
    T.xi.comp lam = lam.comp T.xi ∧
    (∀ d r, lam (T.dashv (lam d) r) = T.dashv (lam d) (lam r) ∧
      T.dashv (lam d) (lam r) = lam (T.dashv d (lam r))) ∧
    (∀ d r, lam (T.vdash (lam d) r) = T.vdash (lam d) (lam r) ∧
      T.vdash (lam d) (lam r) = lam (T.vdash d (lam r))) ∧
    (∀ d r, lam (T.botOp (lam d) r) = T.botOp (lam d) (lam r) ∧
      T.botOp (lam d) (lam r) = lam (T.botOp d (lam r)))
/-- Definitional unfolding of `BiHomSuperTrialgebra.IsAveragingOp`. -/
theorem isAveragingOp_def (T : BiHomSuperTrialgebra R 𝒮) (lam : S →ₗ[R] S) :
    T.IsAveragingOp lam = (TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
      (∀ d r, lam (T.dashv (lam d) r) = T.dashv (lam d) (lam r) ∧
        T.dashv (lam d) (lam r) = lam (T.dashv d (lam r))) ∧
      (∀ d r, lam (T.vdash (lam d) r) = T.vdash (lam d) (lam r) ∧
        T.vdash (lam d) (lam r) = lam (T.vdash d (lam r))) ∧
      (∀ d r, lam (T.botOp (lam d) r) = T.botOp (lam d) (lam r) ∧
        T.botOp (lam d) (lam r) = lam (T.botOp d (lam r)))) := by rfl
@[simp, grind =] theorem isAveragingOp_iff {T : BiHomSuperTrialgebra R 𝒮} {lam : S →ₗ[R] S} :
    T.IsAveragingOp lam ↔ TauCeti.LinearMap.IsHomogeneous lam 𝒮 𝒮 0 ∧
      T.gamma.comp lam = lam.comp T.gamma ∧ T.xi.comp lam = lam.comp T.xi ∧
      (∀ d r, lam (T.dashv (lam d) r) = T.dashv (lam d) (lam r) ∧
        T.dashv (lam d) (lam r) = lam (T.dashv d (lam r))) ∧
      (∀ d r, lam (T.vdash (lam d) r) = T.vdash (lam d) (lam r) ∧
        T.vdash (lam d) (lam r) = lam (T.vdash d (lam r))) ∧
      (∀ d r, lam (T.botOp (lam d) r) = T.botOp (lam d) (lam r) ∧
        T.botOp (lam d) (lam r) = lam (T.botOp d (lam r))) := by rfl

/-- A submodule `A ≤ S` is a BiHom-subalgebra of `T` if it is closed under `dashv`, `vdash`,
`botOp`, `gamma`, and `xi`. -/
def IsBiHomSubalgebra (T : BiHomSuperTrialgebra R 𝒮) (A : Submodule R S) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, T.dashv x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, T.vdash x y ∈ A) ∧
    (∀ x ∈ A, ∀ y ∈ A, T.botOp x y ∈ A) ∧ (∀ x ∈ A, T.gamma x ∈ A) ∧ (∀ x ∈ A, T.xi x ∈ A)
/-- Definitional unfolding of `BiHomSuperTrialgebra.IsBiHomSubalgebra`. -/
theorem isBiHomSubalgebra_def (T : BiHomSuperTrialgebra R 𝒮) (A : Submodule R S) :
    T.IsBiHomSubalgebra A = ((∀ x ∈ A, ∀ y ∈ A, T.dashv x y ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, T.vdash x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, T.botOp x y ∈ A) ∧
      (∀ x ∈ A, T.gamma x ∈ A) ∧ (∀ x ∈ A, T.xi x ∈ A)) := by rfl
@[simp, grind =] theorem isBiHomSubalgebra_iff {T : BiHomSuperTrialgebra R 𝒮} {A : Submodule R S} :
    T.IsBiHomSubalgebra A ↔ (∀ x ∈ A, ∀ y ∈ A, T.dashv x y ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, T.vdash x y ∈ A) ∧ (∀ x ∈ A, ∀ y ∈ A, T.botOp x y ∈ A) ∧
      (∀ x ∈ A, T.gamma x ∈ A) ∧ (∀ x ∈ A, T.xi x ∈ A) := by rfl

end BiHomSuperTrialgebra

end Papers.arxiv_2404_12112
