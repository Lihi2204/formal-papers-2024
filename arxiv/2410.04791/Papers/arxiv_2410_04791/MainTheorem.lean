module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04791.AbelianKahler
public import Papers.arxiv_2410_04791.CompactManifold
public import Papers.arxiv_2410_04791.LieSymmetrization

/-!
# Main Theorem: Streets–Tian Conjecture for Codimension-$2$ Abelian Ideals

Complete manifold-level and Lie-algebraic formalization of Proposition 1 of
Kexiang Cao and Fangyang Zheng, *"Streets-Tian Conjecture on Lie algebras with codimension $2$
abelian ideals"* (`arXiv:2410.04791v1`), together with the $3$-step solvability observation
for Lie algebras with a codimension-$2$ abelian ideal (`main.tex:154`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_04791.derivedSeries_three_eq_bot_of_codimensionTwo`: any real Lie algebra
  containing a codimension-$2$ abelian ideal is solvable of step at most $3$.
- `Papers.arxiv_2410_04791.AdmitsLeftInvariantKahlerMetric`: existence of a Kähler structure
  and Kähler form on `M` pulling back along `φ⁻¹ ∘ Quotient.mk` to a left-invariant Kähler metric
  and Kähler form on `G`.
- `Papers.arxiv_2410_04791.exists_kahler_of_lieComplexQuotient_of_taming`: given a compact
  complex manifold $M$ diffeomorphic to $\Gamma \backslash G$ whose complex structure lifts to a
  left-invariant complex structure on $G$ with a codimension-$2$ abelian ideal $\mathfrak{a}$
  satisfying $J\mathfrak{a} \neq \mathfrak{a}$, any $d$-closed $2$-form taming $J$ produces a
  left-invariant Kähler metric (and Kähler structure) on $M$.
- `Papers.arxiv_2410_04791.exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm`,
  `Papers.arxiv_2410_04791.exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold`:
  Proposition 1 in Hermitian-symplectic form and Hermitian-symplectic metric
  formulations.
- `Papers.arxiv_2410_04791.exists_kahler_of_quotient_of_isHermitianSymplecticForm`,
  `Papers.arxiv_2410_04791.exists_kahler_of_quotient_of_isHermitianSymplecticManifold`:
  direct specializations to the quotient manifold $M = \Gamma \backslash G$ itself
  ($\varphi = \mathrm{id}$).

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 1):
- Lines 148–150:
  `exists_kahler_of_lieComplexQuotient_of_taming`,
  `exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm`,
  `exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold`, and their `Quotient`
  specializations.
- Line 154: `derivedSeries_three_eq_bot_of_codimensionTwo` and
  `isSolvable_of_codimensionTwo_abelianIdeal`.

## Formalization Notes

None in Proposition 1 itself (see `AbelianReduction.lean`, `AbelianKahler.lean`, and
`ErrataWitnesses.lean` for the two computational errata in Section 4).
-/

@[expose] public section

open Bundle FiberBundle Module Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold
open scoped Papers.arxiv_2410_04791

namespace Papers.arxiv_2410_04791

noncomputable section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Solvability of Step at Most 3 -/

section Solvability

/-- Every finite-dimensional real Lie algebra `Q` of dimension at most `2` has at most
`1`-dimensional derived ideal `[Q, Q]` and hence is `2`-step solvable
(`derivedSeries ℝ Q 2 = ⊥`). -/
theorem derivedSeries_two_eq_bot_of_finrank_le_two {Q : Type*} [LieRing Q] [LieAlgebra ℝ Q]
    [FiniteDimensional ℝ Q] (hQ : Module.finrank ℝ Q ≤ 2) :
    LieAlgebra.derivedSeries ℝ Q 2 = ⊥ := by
  let D : LieIdeal ℝ Q := LieAlgebra.derivedSeries ℝ Q 1
  have hD_fin : FiniteDimensional ℝ D := inferInstance
  have hD_abel : IsLieAbelian D := by
    by_cases hD0 : Module.finrank ℝ D = 0
    · have : Subsingleton D := Module.finrank_zero_iff.mp hD0
      exact ⟨fun x y ↦ Subsingleton.elim _ _⟩
    · by_cases hD1 : Module.finrank ℝ D ≤ 1
      · have hDeq : Module.finrank ℝ D = 1 := by omega
        obtain ⟨u, hu⟩ := finrank_eq_one_iff'.mp hDeq
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨a, ha⟩ := hu.2 x
        obtain ⟨b, hb⟩ := hu.2 y
        rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      · have hle : Module.finrank ℝ D ≤ Module.finrank ℝ Q := D.toSubmodule.finrank_le
        have hDeq : Module.finrank ℝ D = 2 := by omega
        have hQeq : Module.finrank ℝ Q = 2 := by omega
        exfalso
        have hD_top : D.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hDeq.trans hQeq.symm)
        let B : Module.Basis (Fin 2) ℝ Q := Module.finBasisOfFinrankEq ℝ Q hQeq
        let w : Q := ⁅B 0, B 1⁆
        have hD_span : D.toSubmodule ≤ Submodule.span ℝ {w} := by
          change (LieAlgebra.derivedSeries ℝ Q 1).toSubmodule ≤ Submodule.span ℝ {w}
          rw [show (LieAlgebra.derivedSeries ℝ Q 1).toSubmodule =
              Submodule.span ℝ {⁅x, y⁆ | (x : Q) (y : Q)} from by
            simpa only [LieIdeal.toLieSubalgebra_toSubmodule] using
              LieAlgebra.coe_derivedSeries_one_eq ℝ Q,
            Submodule.span_le]
          rintro _ ⟨x, y, rfl⟩
          have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 := by
            simpa only [Fin.sum_univ_two] using (B.sum_repr x).symm
          have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 := by
            simpa only [Fin.sum_univ_two] using (B.sum_repr y).symm
          rw [hx, hy]
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
            ← lie_skew (B 1) (B 0), smul_neg]
          have hcomb : -(B.repr y 0 • B.repr x 1 • ⁅B 0, B 1⁆) +
              B.repr y 1 • B.repr x 0 • ⁅B 0, B 1⁆ =
              (B.repr x 0 * B.repr y 1 - B.repr x 1 * B.repr y 0) • w := by
            dsimp only [w]; module
          rw [hcomb]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have htop_le : (⊤ : Submodule ℝ Q) ≤ Submodule.span ℝ {w} := hD_top ▸ hD_span
        have htop_fin : Module.finrank ℝ Q ≤ Module.finrank ℝ (Submodule.span ℝ {w}) := by
          simpa using Submodule.finrank_mono htop_le
        have hspan_le : Module.finrank ℝ (Submodule.span ℝ {w}) ≤ 1 :=
          (finrank_span_le_card ({w} : Set Q)).trans (by simp)
        omega
  exact (LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1).mp hD_abel

/-- Every real Lie algebra `L` containing a codimension-`2` abelian ideal `𝔞` satisfies
`derivedSeries ℝ L 3 = ⊥` (hence is solvable of step at most `3`, `main.tex:154`). -/
theorem derivedSeries_three_eq_bot_of_codimensionTwo {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2) :
    LieAlgebra.derivedSeries ℝ L 3 = ⊥ := by
  have _ : FiniteDimensional ℝ (L ⧸ 𝔞) := Module.finite_of_finrank_pos (by omega)
  have hQ2 : LieAlgebra.derivedSeries ℝ (L ⧸ 𝔞) 2 = ⊥ :=
    derivedSeries_two_eq_bot_of_finrank_le_two hcodim.le
  have hL2_le : LieAlgebra.derivedSeries ℝ L 2 ≤ 𝔞 := by
    have hmap : (LieAlgebra.derivedSeries ℝ L 2).map 𝔞.mkQ = ⊥ :=
      le_bot_iff.mp ((LieIdeal.derivedSeries_map_le (f := 𝔞.mkQ) 2).trans hQ2.le)
    rw [LieIdeal.map_eq_bot_iff] at hmap
    intro x hx
    exact (𝔞.mkQ_eq_zero).mp (LieHom.mem_ker.mp (hmap hx))
  rw [LieAlgebra.derivedSeries_def, show (3 : ℕ) = 2 + 1 from rfl,
    LieAlgebra.derivedSeriesOfIdeal_succ, eq_bot_iff]
  have hbot : ⁅𝔞, 𝔞⁆ = ⊥ :=
    (LieAlgebra.abelian_iff_derived_one_eq_bot (R := ℝ) (L := L) (I := 𝔞)).mp inferInstance
  exact le_trans (LieSubmodule.mono_lie hL2_le hL2_le) hbot.le

/-- Every real Lie algebra `L` containing a codimension-`2` abelian ideal `𝔞` is solvable. -/
theorem isSolvable_of_codimensionTwo_abelianIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞] (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2) :
    LieAlgebra.IsSolvable L :=
  LieAlgebra.IsSolvable.mk (derivedSeries_three_eq_bot_of_codimensionTwo hcodim)

end Solvability

/-! ### 2. Proposition 1: Compact Lie-Complex Quotients -/

section Proposition1

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
  {Eℂ M : Type*} [NormedAddCommGroup Eℂ] [NormedSpace ℂ Eℂ] [FiniteDimensional ℂ Eℂ]
  [TopologicalSpace M] [ChartedSpace Eℂ M] [IsManifold 𝓘(ℂ, Eℂ) ∞ M]
  (φ : M ≃ₘ⟮𝓘(ℝ, Eℂ), 𝓘(ℝ, E)⟯ MulAction.orbitRel.Quotient Γ G)

/-- Existence of a Kähler metric and Kähler form on `M` pulling back along `φ⁻¹ ∘ Quotient.mk`
to a left-invariant Kähler metric and Kähler form on `G`. -/
abbrev AdmitsLeftInvariantKahlerMetric
    (J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G) : Prop :=
  have _ : FiniteDimensional ℝ Eℂ := .trans ℝ ℂ Eℂ
  let proj : G → M := fun g ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g)
  let hproj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) ∞ proj :=
    φ.symm.contMDiff.comp (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
  let hproj' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (∞ + 1) proj := by simpa using hproj
  ∃ (b : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hb_symm : b.IsSymm) (hb_pos : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < b X X)
    (hb_J : ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      b (J_G.toEndomorphism 1 X) (J_G.toEndomorphism 1 Y) = b X Y)
    (ω_M : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M) (hωM : ω_M.IsKahler Eℂ)
    (hproj_inj : ∀ g : G, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) proj g)),
    let g_M := hωM.isHermitian.toContMDiffRiemannianMetric
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g_M.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g_M
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).IsKahlerStructure ∧
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).fundamentalTwoForm = ω_M ∧
    TauCeti.SmoothForm.mpullback proj hproj ω_M =
      TauCeti.leftInvariantTwoForm
        (hermitianFundamentalBilin (J_G.toEndomorphism 1).toLinearMap b)
        (isAlt_hermitianFundamentalBilin (J_G.apply_apply 1) hb_symm hb_J) ∧
    g_M.pullback proj hproj' hproj_inj =
      TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp)
        (LinearMap.toContinuousBilinearMap (show LinearMap.BilinForm ℝ E from b))
        (fun X Y ↦ hb_symm.eq X Y) hb_pos

/-- **Proposition 1 (`\label{thm1}`, taming closed 2-form version)**:
Let $M$ be a compact complex manifold diffeomorphic via $\varphi$ to $\Gamma \backslash G$ whose
complex structure lifts along $\varphi^{-1} \circ q$ to a left-invariant complex structure $J_G$
on $G$. Suppose $\mathfrak{g} = \mathrm{Lie}(G)$ contains an abelian ideal $\mathfrak{a}$ of
codimension $2$ with $J_0 \mathfrak{a} \neq \mathfrak{a}$. If $M$ admits a closed real $2$-form
$\Omega_M$ taming its complex structure, then $M$ admits a Kähler metric $g_M$ and Kähler form
$\omega_M$ pulling back to a left-invariant Kähler metric and Kähler form on $G$. -/
theorem exists_kahler_of_lieComplexQuotient_of_taming [CompactSpace M]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v))
    {𝔞 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map (J_G.toEndomorphism 1).toLinearMap 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {Ω_M : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M} (hΩ_closed : Ω_M.IsClosed)
    (hΩ_tames : Ω_M.Tames (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M)) :
    AdmitsLeftInvariantKahlerMetric Γ φ J_G := by
  have _ : FiniteDimensional ℝ Eℂ := .trans ℝ ℂ Eℂ
  have _ : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨hunim, hJ₀⟩ := lieComplexQuotient_unimodular_and_isComplexLieStructure Γ φ hJG hπJ
  obtain ⟨Ω₀, hΩ₀_alt, hΩ₀_coc, hΩ₀_tame⟩ :=
    exists_isLieTwoCocycle_tames_of_lieComplexQuotient Γ φ hJG hπJ hΩ_closed hΩ_tames
  let J₀ := (J_G.toEndomorphism 1).toLinearMap
  obtain ⟨hg₀, hpart⟩ := isHermitianMetric_metricOfTamingForm hJ₀.1 hΩ₀_alt hΩ₀_tame
  have hHS : IsHermitianSymplecticMetric J₀ (metricOfTamingForm J₀ Ω₀) :=
    ⟨hJ₀, hg₀, Ω₀, hΩ₀_alt, hΩ₀_coc, hpart⟩
  obtain ⟨b, _, hb, hω₀_coc⟩ :=
    exists_isKahlerMetric_of_isHermitianSymplecticMetric hJ₀ hcodim hJ𝔞 ⟨_, hHS⟩
  obtain ⟨ω_M, hωM, hproj_inj, hpull_ω, hpull_g⟩ :=
    kahler_descent_of_isHermitian_isLieTwoCocycle Γ φ hJG hπJ b hb.isSymm
      (fun X hX ↦ hb.self_pos hX) hb.apply_J_J hω₀_coc
  refine ⟨b, hb.isSymm, fun X hX ↦ hb.self_pos hX, hb.apply_J_J, ω_M, hωM, hproj_inj, ?_⟩
  let g_M := hωM.isHermitian.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g_M.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g_M
  let JM := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
  have hinner (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x) : ⟪u, v⟫ = ω_M.eval₂ x u (JM x v) :=
    hωM.isHermitian.toContMDiffRiemannianMetric_inner x u v
  have hinv := TauCeti.SmoothTwoForm.invariant_iff.mp
    (TauCeti.SmoothTwoForm.isRealOneOne_iff.mp hωM.isHermitian.isRealOneOne)
  have hHerm : JM.IsRiemannianHermitian := fun x u v ↦ by
    rw [hinner x (JM x u) (JM x v), hinner x u v]; exact hinv x u (JM x v)
  have hfund : JM.fundamentalTwoForm = ω_M :=
    TauCeti.SmoothBundleForm.ext_eval₂ fun x u v ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq x u v, hinner x (JM x u) v]; exact hinv x u v
  have hKS : JM.IsKahlerStructure :=
    (TauCeti.SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm).mpr
      (hfund ▸ hωM)
  exact ⟨hKS, hfund, hpull_ω, hpull_g⟩

/-- **Proposition 1 (`\label{thm1}`, Hermitian-symplectic 2-form version)**:
if $M$ admits a Hermitian-symplectic $2$-form `σ`, then $M$ admits a Kähler metric pulling back to a
left-invariant Kähler metric on $G$. -/
theorem exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm [CompactSpace M]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v))
    {𝔞 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map (J_G.toEndomorphism 1).toLinearMap 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hHS : ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M, IsHermitianSymplecticForm Eℂ σ) :
    AdmitsLeftInvariantKahlerMetric Γ φ J_G := by
  obtain ⟨Ω_M, hΩ_symp, hΩ_tames⟩ :=
    exists_isHermitianSymplecticForm_iff_exists_isSymplectic_tames.mp hHS
  exact exists_kahler_of_lieComplexQuotient_of_taming Γ φ hJG hπJ hcodim hJ𝔞
    hΩ_symp.isClosed hΩ_tames

/-- **Proposition 1 (`\label{thm1}`, Hermitian-symplectic metric version)**:
Let $M = G / \Gamma$ be a compact complex manifold which is the quotient of a Lie group $G$ by a
discrete subgroup $\Gamma$, with left-invariant complex structure $J$ on $G$, whose Lie algebra
contains a codimension-$2$ abelian ideal $\mathfrak{a}$ with $J\mathfrak{a} \neq \mathfrak{a}$.
If $M$ admits a Hermitian-symplectic metric, then $M$ admits a left-invariant Kähler metric. -/
theorem exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold [CompactSpace M]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v))
    {𝔞 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map (J_G.toEndomorphism 1).toLinearMap 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hHS : have _ : FiniteDimensional ℝ Eℂ := .trans ℝ ℂ Eℂ
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Eℂ) ∞ Eℂ
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x),
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
          (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g
        IsHermitianSymplecticManifold Eℂ M) :
    AdmitsLeftInvariantKahlerMetric Γ φ J_G := by
  have _ : FiniteDimensional ℝ Eℂ := .trans ℝ ℂ Eℂ
  obtain ⟨Ω_M, hΩ_symp, hΩ_tames⟩ :=
    exists_isHermitianSymplecticManifold_iff_exists_isSymplectic_tames.mp hHS
  exact exists_kahler_of_lieComplexQuotient_of_taming Γ φ hJG hπJ hcodim hJ𝔞
    hΩ_symp.isClosed hΩ_tames

end Proposition1

section QuotientRefl

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
  [IsManifold 𝓘(ℂ, E) ∞ (MulAction.orbitRel.Quotient Γ G)]
  [CompactSpace (MulAction.orbitRel.Quotient Γ G)]

/-- Direct `Γ \ G` specialization of
`exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm` ($\varphi = \mathrm{id}$). -/
theorem exists_kahler_of_quotient_of_isHermitianSymplecticForm
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
          (MulAction.orbitRel.Quotient Γ G) (Quotient.mk (MulAction.orbitRel Γ G) g)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g v))
    {𝔞 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map (J_G.toEndomorphism 1).toLinearMap 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hHS : ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G),
      IsHermitianSymplecticForm E σ) :
    have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    AdmitsLeftInvariantKahlerMetric Γ
      (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞) J_G := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticForm Γ
    (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞)
    hJG hπJ hcodim hJ𝔞 hHS

/-- Direct `Γ \ G` specialization of
`exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold` ($\varphi = \mathrm{id}$). -/
theorem exists_kahler_of_quotient_of_isHermitianSymplecticManifold
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
          (MulAction.orbitRel.Quotient Γ G) (Quotient.mk (MulAction.orbitRel Γ G) g)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g v))
    {𝔞 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map (J_G.toEndomorphism 1).toLinearMap 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hHS : have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
      ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
        (fun x : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace 𝓘(ℝ, E) x),
        let _ : RiemannianBundle
          (fun x : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace 𝓘(ℝ, E) x) :=
            ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
          (fun x : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace 𝓘(ℝ, E) x) :=
            Bundle.instIsContMDiffRiemannianBundle g
        IsHermitianSymplecticManifold E (MulAction.orbitRel.Quotient Γ G)) :
    have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    AdmitsLeftInvariantKahlerMetric Γ
      (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞) J_G := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  exact exists_kahler_of_lieComplexQuotient_of_isHermitianSymplecticManifold Γ
    (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞)
    hJG hπJ hcodim hJ𝔞 hHS

end QuotientRefl

end

end Papers.arxiv_2410_04791
