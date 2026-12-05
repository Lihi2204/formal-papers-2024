module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpatiallyDecayingStates
public import Papers.arxiv_2404_17577.SpinSystem
public import TauCeti.Analysis.CStarAlgebra.State.Space

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Counterexample to Literal `thm:g_decaying` (`arxiv-2404.17577`)

2-qutrit counterexample showing that the literal inequality `(942)` of `thm:g_decaying` with the
coupled error `corrGen` (`C_{A,B}^Λ(r, t)` using `T_t^{(X ∪ Y)(r)}(AB)`) fails when the interaction
contains terms bridging `X(r)` and `Y(r)`.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{thm:g_decaying}`, `(942)`, `(946)-(947)`, `L961`:
  `thm_g_decaying_literal_counterexample`.

## Formalization Notes

In `thm:g_decaying`, proof line `L961` asserts `T_t^{(X ∪ Y)(r)}(AB) = T_t^{X(r)}(A) T_t^{Y(r)}(B)`.
Because `(X ∪ Y)(r) = X(r) ∪ Y(r)` contains pairs of sites in both `X(r)` and `Y(r)`, multi-site
interactions bridging `X(r)` and `Y(r)` remain active in `T_t^{(X ∪ Y)(r)}`, generating
correlations even when `corrGen = 0` (`thm_g_decaying_literal_counterexample`). The sharp repair
is proved in `SpatiallyDecayingStates.lean` (`thm_g_decaying`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder Topology
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

/-! ### Counterexample to literal `thm:g_decaying` `(942)` with coupled `corrGen` -/

section Counterexample

private def ceLambda : Finset ℤ := {0, 3}
private def ceX : Finset ℤ := {0}
private def ceY : Finset ℤ := {3}
private abbrev ceS : ℤ → Type := fun _ ↦ Fin 3

private lemma ceX_sub : ceX ⊆ ceLambda := by decide
private lemma ceY_sub : ceY ⊆ ceLambda := by decide

private def ceDiagVal : Fin 3 → ℂ
  | 0 => -1
  | 1 => 0
  | 2 => 1

private def ceA : LocalAlg ceS ceX :=
  CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    if σ = τ then ceDiagVal (σ ⟨0, by decide⟩) else 0

private def ceB : LocalAlg ceS ceY :=
  CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    if σ = τ then ceDiagVal (σ ⟨3, by decide⟩) else 0

private def ceCfg (k : Fin 3) : Config ceS ceLambda := fun _ ↦ k

private def ceStdBasis (σ τ : Config ceS ceLambda) : LocalAlg ceS ceLambda :=
  CStarMatrix.ofMatrix <| Matrix.of fun a b ↦ if a = σ ∧ b = τ then 1 else 0

private lemma ceStdBasis_apply (σ τ a b : Config ceS ceLambda) :
    ceStdBasis σ τ a b = if a = σ ∧ b = τ then 1 else 0 := rfl

private lemma ceStdBasis_star (σ τ : Config ceS ceLambda) :
    star (ceStdBasis σ τ) = ceStdBasis τ σ := by
  ext a b
  simp only [CStarMatrix.star_apply, ceStdBasis_apply, and_comm]
  split_ifs <;> simp

private lemma ceStdBasis_mul (σ τ ρ : Config ceS ceLambda) :
    ceStdBasis σ τ * ceStdBasis τ ρ = ceStdBasis σ ρ := by
  ext a b
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single τ]
  · by_cases ha : a = σ <;> by_cases hb : b = ρ <;> simp [ceStdBasis_apply, ha, hb]
  · intro c _ hc; simp [ceStdBasis_apply, hc]
  · intro h; exact absurd (Finset.mem_univ τ) h

private lemma ceStdBasis_mul_mat_mul (σ τ : Config ceS ceLambda) (M : LocalAlg ceS ceLambda) :
    ceStdBasis τ σ * M * ceStdBasis σ τ = M σ σ • ceStdBasis τ τ := by
  ext a b
  simp only [CStarMatrix.mul_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single σ]
    · simp only [ceStdBasis_apply]
      by_cases ha : a = τ
      · by_cases hb : b = τ
        · simp [ha, hb]
        · simp [ha, hb]
      · simp [ha]
    · intro c _ hc; simp [ceStdBasis_apply, hc]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro c _ hc; simp [ceStdBasis_apply, hc]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma ceStdBasis_diag_mul (τ : Config ceS ceLambda) (D : LocalAlg ceS ceLambda)
    (hD : ∀ a b, a ≠ b → D a b = 0) :
    ceStdBasis τ τ * D = D τ τ • ceStdBasis τ τ := by
  ext a b
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single τ]
  · simp only [ceStdBasis_apply, CStarMatrix.smul_apply, smul_eq_mul]
    by_cases ha : a = τ
    · by_cases hb : b = τ
      · simp [ha, hb]
      · simp [ha, hb, hD τ b (Ne.symm hb)]
    · simp [ha]
  · intro c _ hc; simp [ceStdBasis_apply, hc]
  · intro h; exact absurd (Finset.mem_univ τ) h

private lemma ceDiag_mul_stdBasis (τ : Config ceS ceLambda) (D : LocalAlg ceS ceLambda)
    (hD : ∀ a b, a ≠ b → D a b = 0) :
    D * ceStdBasis τ τ = D τ τ • ceStdBasis τ τ := by
  ext a b
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single τ]
  · simp only [ceStdBasis_apply, CStarMatrix.smul_apply, smul_eq_mul]
    by_cases ha : a = τ
    · by_cases hb : b = τ
      · simp [ha, hb]
      · simp [ha, hb]
    · by_cases hb : b = τ
      · simp [ha, hb, hD a τ ha]
      · simp [ha, hb]
  · intro c _ hc; simp [ceStdBasis_apply, hc]
  · intro h; exact absurd (Finset.mem_univ τ) h

private def ceK : Fin 2 → LocalAlg ceS ceLambda
  | ⟨0, _⟩ => ceStdBasis (ceCfg 0) (ceCfg 1)
  | ⟨1, _⟩ => ceStdBasis (ceCfg 2) (ceCfg 1)

private def ceL0 : CompletelyBoundedMap ℂ (LocalAlg ceS ceLambda) (LocalAlg ceS ceLambda) :=
  heisenbergLindblad 0 ceK

private lemma ceL0_diag (D : LocalAlg ceS ceLambda) (hD : ∀ a b, a ≠ b → D a b = 0) :
    ceL0 D = (D (ceCfg 0) (ceCfg 0) + D (ceCfg 2) (ceCfg 2) - 2 * D (ceCfg 1) (ceCfg 1)) •
      ceStdBasis (ceCfg 1) (ceCfg 1) := by
  rw [ceL0, heisenbergLindblad_apply]
  simp only [zero_mul, mul_zero, sub_self, smul_zero, zero_add, Fin.sum_univ_two]
  have hK0 : ceK 0 = ceStdBasis (ceCfg 0) (ceCfg 1) := rfl
  have hK1 : ceK 1 = ceStdBasis (ceCfg 2) (ceCfg 1) := rfl
  rw [hK0, hK1, ceStdBasis_star, ceStdBasis_star,
    ceStdBasis_mul_mat_mul, ceStdBasis_mul_mat_mul,
    ceStdBasis_mul, ceStdBasis_mul,
    ceStdBasis_diag_mul (ceCfg 1) D hD, ceDiag_mul_stdBasis (ceCfg 1) D hD]
  ext a b
  simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply, smul_eq_mul]
  ring

private def ceInteraction : DissipativeInteraction ceS where
  L Z := if h : Z = ceLambda then h ▸ ceL0 else 0
  isLindblad Z := by
    by_cases h : Z = ceLambda
    · subst h
      exact ⟨0, 2, ceK, IsSelfAdjoint.zero _, by simp [ceL0]⟩
    · refine ⟨0, 0, fun i ↦ Fin.elim0 i, IsSelfAdjoint.zero _, ?_⟩
      simp only [h, ↓reduceDIte]
      refine CompletelyBoundedMap.ext fun A ↦ ?_
      simp [heisenbergLindblad_apply]

private lemma extendMap_refl {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Λ : Finset Γ}
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ)) :
    extendMap (subset_refl Λ) Φ = Φ := by
  classical
  refine CompletelyBoundedMap.ext fun M ↦ ?_
  have h := extendMap_localInclusion_self (subset_refl Λ) Φ M
  simpa [localInclusion_self] using h

private lemma ceSubGen_eq_ceL0 :
    subGen ceInteraction ceLambda ceLambda.powerset = ceL0 := by
  rw [subGen_def, Finset.sum_eq_single ceLambda]
  · simp [ceInteraction, extendMap_refl]
  · intro Z _ hZ
    split_ifs with hsub
    · simp [ceInteraction, hZ, extendMap_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_powerset.mpr (subset_refl _)) h

private lemma ceSubGen_eq_zero_of_ne {Y : Finset ℤ} (hY : ceLambda ∉ Y.powerset) :
    subGen ceInteraction Y Y.powerset = 0 := by
  rw [subGen_def]
  refine Finset.sum_eq_zero fun Z hZ ↦ ?_
  have hne : Z ≠ ceLambda := fun heq ↦ hY (heq ▸ hZ)
  split_ifs with hsub
  · simp [ceInteraction, hne, extendMap_zero]
  · rfl

private lemma ce_localInflation_X : localInflation ceLambda ceX 1 = ceX := by
  ext z
  simp only [mem_localInflation, ceLambda, ceX, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_left]
  constructor
  · rintro ⟨(rfl | rfl), hd⟩
    · rfl
    · exfalso
      have : dist (3 : ℤ) 0 = 3 := by rw [Int.dist_eq]; norm_num
      linarith
  · rintro rfl; exact ⟨Or.inl rfl, by simp⟩

private lemma ce_localInflation_Y : localInflation ceLambda ceY 1 = ceY := by
  ext z
  simp only [mem_localInflation, ceLambda, ceY, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_left]
  constructor
  · rintro ⟨(rfl | rfl), hd⟩
    · exfalso
      have : dist (0 : ℤ) 3 = 3 := by rw [Int.dist_eq]; norm_num
      linarith
    · rfl
  · rintro rfl; exact ⟨Or.inr rfl, by simp⟩

private lemma ce_localInflation_XY : localInflation ceLambda (ceX ∪ ceY) 1 = ceLambda := by
  rw [localInflation_union, ce_localInflation_X, ce_localInflation_Y]
  decide

private lemma ce_setDist_XY : setDist ceX ceY = 3 := by
  have hne : (ceX ×ˢ ceY).Nonempty := ⟨(0, 3), by decide⟩
  simp only [setDist_def, hne, ↓reduceDIte]
  have hprod : ceX ×ˢ ceY = {(0, 3)} := by decide
  simp [hprod, Int.dist_eq]

private lemma ce_qdsSemigroup_of_gen_zero {M : LocalAlg ceS ceLambda}
    (h0 : ceL0 M = 0) (t : ℝ) :
    qdsSemigroup ceInteraction ceLambda t M = M := by
  have hf : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ M)
      (subGen ceInteraction ceLambda ceLambda.powerset M + (0 : LocalAlg ceS ceLambda)) u := by
    intro u
    rw [ceSubGen_eq_ceL0, h0, add_zero]
    exact hasDerivAt_const u M
  have heq := eq_qdsSubSemigroup_add_integral_of_hasDerivAt ceInteraction ceLambda
    ceLambda.powerset hf continuous_const t
  simpa [qdsSemigroup_def] using heq.symm

/-- **Case-1 erratum counterexample to literal `thm:g_decaying` (`(942)` with `corrGen`)**:
on the 2-site qutrit system `Λ = {0, 3} ⊂ ℤ` with `X = {0}`, `Y = {3}`, `r = 1`, `t = 1`,
`d(X, Y) = 3 ≥ 2`, `2 ≤ 2r < d(X, Y)`, pure product state `ω = |1, 1⟩⟨1, 1|`,
`A = diag(-1, 0, 1)` on `{0}`, `B = diag(-1, 0, 1)` on `{3}`, and a 2-jump Lindblad term on
`{0, 3}`, all hypotheses of `thm:g_decaying` hold while the literal `(942)` inequality with
`corrGen` fails strictly (`0 < 1 - exp(-2)`). -/
theorem thm_g_decaying_literal_counterexample :
    let S : ℤ → Type := fun _ ↦ Fin 3
    ∃ (Λ X Y : Finset ℤ) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
      (ℒ : DissipativeInteraction S) (ω : WeakDual ℂ (LocalAlg S Λ))
      (G : ℝ → ℝ → ℝ → ℝ) (A : LocalAlg S X) (B : LocalAlg S Y)
      (t r : ℝ) (hr : 0 ≤ r),
      HasSpatialCorrelationsGovernedBy Λ ω G ∧
      IsProductState Λ ω ∧
      2 ≤ setDist X Y ∧
      0 ≤ t ∧
      2 ≤ 2 * r ∧
      2 * r < setDist X Y ∧
      ‖A‖ * ‖B‖ * G ((localInflation Λ X r).card : ℝ) ((localInflation Λ Y r).card : ℝ)
          (setDist (localInflation Λ X r) (localInflation Λ Y r)) +
        corrGen ℒ hX hY A B r t hr <
      ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
        ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
          ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ := by
  let ω : WeakDual ℂ (LocalAlg ceS ceLambda) := pureBasisState ceLambda (ceCfg 1)
  let G : ℝ → ℝ → ℝ → ℝ := fun _ _ d ↦ if 0 < d then 0 else 2
  refine ⟨ceLambda, ceX, ceY, ceX_sub, ceY_sub,
    ceInteraction, ω, G, ceA, ceB, 1, 1, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · exact (pureBasisState_isProductState ceLambda (ceCfg 1)).hasSpatialCorrelationsGovernedBy
  · exact pureBasisState_isProductState ceLambda (ceCfg 1)
  · rw [ce_setDist_XY]; norm_num
  · rw [ce_setDist_XY]; norm_num
  let DA : LocalAlg ceS ceLambda := localInclusion ceX_sub ceA
  let DB : LocalAlg ceS ceLambda := localInclusion ceY_sub ceB
  let DAB : LocalAlg ceS ceLambda := DA * DB
  let E11 : LocalAlg ceS ceLambda := ceStdBasis (ceCfg 1) (ceCfg 1)
  have hDA_diag : ∀ a b, a ≠ b → DA a b = 0 := fun a b hab ↦ by
    simp only [DA, localInclusion_apply, ceA, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      apply hab
      funext i
      by_cases hi : i.1 ∈ ceX
      · exact congrArg (fun f : Config ceS ceX ↦ f ⟨i.1, hi⟩) h2
      · exact (configEquiv_snd_eq_iff ceX_sub a b).mp h1 i hi
    · rfl
    · rfl
  have hDB_diag : ∀ a b, a ≠ b → DB a b = 0 := fun a b hab ↦ by
    simp only [DB, localInclusion_apply, ceB, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      apply hab
      funext i
      by_cases hi : i.1 ∈ ceY
      · exact congrArg (fun f : Config ceS ceY ↦ f ⟨i.1, hi⟩) h2
      · exact (configEquiv_snd_eq_iff ceY_sub a b).mp h1 i hi
    · rfl
    · rfl
  have hDAB_diag : ∀ a b, a ≠ b → DAB a b = 0 := fun a b hab ↦ by
    change (DA * DB) a b = 0
    rw [CStarMatrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : a = c
    · subst hac; rw [hDB_diag a b hab, mul_zero]
    · rw [hDA_diag a c hac, zero_mul]
  have hE11_diag : ∀ a b, a ≠ b → E11 a b = 0 := fun a b hab ↦ by
    simp only [E11, ceStdBasis_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hab
    · rfl
  have hDA_val (k : Fin 3) : DA (ceCfg k) (ceCfg k) = ceDiagVal k := by
    simp [DA, localInclusion_apply, ceA, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ceCfg,
      Finset.restrict₂]
  have hDB_val (k : Fin 3) : DB (ceCfg k) (ceCfg k) = ceDiagVal k := by
    simp [DB, localInclusion_apply, ceB, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ceCfg,
      Finset.restrict₂]
  have hDAB_val (k : Fin 3) : DAB (ceCfg k) (ceCfg k) = ceDiagVal k * ceDiagVal k := by
    change (DA * DB) (ceCfg k) (ceCfg k) = _
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (ceCfg k)]
    · rw [hDA_val, hDB_val]
    · intro c _ hc; rw [hDA_diag _ _ hc.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL_DA : ceL0 DA = 0 := by
    rw [ceL0_diag DA hDA_diag, hDA_val 0, hDA_val 2, hDA_val 1]
    simp [ceDiagVal]
  have hL_DB : ceL0 DB = 0 := by
    rw [ceL0_diag DB hDB_diag, hDB_val 0, hDB_val 2, hDB_val 1]
    simp [ceDiagVal]
  have hL_E11 : ceL0 E11 = (-2 : ℂ) • E11 := by
    rw [ceL0_diag E11 hE11_diag]
    have h01 : ceCfg 0 ≠ ceCfg 1 := fun h ↦ by
      have := congrArg (fun f : Config ceS ceLambda ↦ f ⟨0, by decide⟩) h
      simp [ceCfg] at this
    have h21 : ceCfg 2 ≠ ceCfg 1 := fun h ↦ by
      have := congrArg (fun f : Config ceS ceLambda ↦ f ⟨0, by decide⟩) h
      simp [ceCfg] at this
    simp [E11, ceStdBasis_apply, h01, h21]
  have hL_DAB : ceL0 DAB = (2 : ℂ) • E11 := by
    rw [ceL0_diag DAB hDAB_diag, hDAB_val 0, hDAB_val 2, hDAB_val 1]
    dsimp [E11]
    simp [ceDiagVal]
    norm_num
  have hTA : qdsSemigroup ceInteraction ceLambda 1 DA = DA := ce_qdsSemigroup_of_gen_zero hL_DA 1
  have hTB : qdsSemigroup ceInteraction ceLambda 1 DB = DB := ce_qdsSemigroup_of_gen_zero hL_DB 1
  have hTAB : qdsSemigroup ceInteraction ceLambda 1 DAB =
      DAB + ((1 - Real.exp (-2 : ℝ) : ℝ) : ℂ) • E11 := by
    have hreal_smul (r : ℝ) (M : LocalAlg ceS ceLambda) : r • M = (r : ℂ) • M := by
      ext a b; simp [Complex.real_smul]
    let smulE11 : ℝ →L[ℝ] LocalAlg ceS ceLambda :=
      LinearMap.mkContinuous
        { toFun := fun r ↦ r • E11
          map_add' := fun x y ↦ add_smul x y E11
          map_smul' := fun r x ↦ by dsimp; rw [smul_smul] }
        ‖E11‖
        (fun r ↦ by
          change ‖r • E11‖ ≤ ‖E11‖ * ‖r‖
          rw [hreal_smul, norm_smul, Complex.norm_real, mul_comm])
    let f : ℝ → LocalAlg ceS ceLambda :=
      fun u ↦ DAB + smulE11 (1 - Real.exp (-2 * u))
    have hf : ∀ u : ℝ, HasDerivAt f
        (subGen ceInteraction ceLambda ceLambda.powerset (f u) + (0 : LocalAlg ceS ceLambda)) u :=
      fun u ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) u := by
          simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
        have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) (2 * Real.exp (-2 * u)) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp _).comp u hd1)).congr_deriv
            (by ring)
        have hd3 : HasDerivAt f (smulE11 (2 * Real.exp (-2 * u))) u :=
          (smulE11.hasFDerivAt.comp_hasDerivAt u hd2).const_add DAB
        refine hd3.congr_deriv ?_
        rw [add_zero, ceSubGen_eq_ceL0]
        change (2 * Real.exp (-2 * u)) • E11 =
          ceL0 (DAB + ((1 - Real.exp (-2 * u) : ℝ) • E11))
        rw [hreal_smul, hreal_smul, map_add, map_smul, hL_DAB, hL_E11, smul_smul, ← add_smul]
        congr 1
        push_cast
        ring
    have heq := eq_qdsSubSemigroup_add_integral_of_hasDerivAt ceInteraction ceLambda
      ceLambda.powerset hf continuous_const 1
    have hf0 : f 0 = DAB := by simp [f]
    rw [hf0] at heq
    have heq' : f 1 = qdsSemigroup ceInteraction ceLambda 1 DAB := by
      simpa [qdsSemigroup_def] using heq
    rw [← hreal_smul, ← heq']
    change DAB + smulE11 (1 - Real.exp (-2 * 1)) = DAB + (1 - Real.exp (-2)) • E11
    dsimp [smulE11]
    rw [mul_one]
  have hG_zero : G ((localInflation ceLambda ceX 1).card : ℝ)
      ((localInflation ceLambda ceY 1).card : ℝ)
      (setDist (localInflation ceLambda ceX 1) (localInflation ceLambda ceY 1)) = 0 := by
    rw [ce_localInflation_X, ce_localInflation_Y, ce_setDist_XY]
    simp [G]
  have hTXr : localInclusion localInflation_subset
      (qdsSemigroup ceInteraction (localInflation ceLambda ceX 1) 1
        (localInclusion (subset_localInflation ceX_sub (by norm_num)) ceA)) = DA := by
    have hnot : ceLambda ∉ (localInflation ceLambda ceX 1).powerset := by
      rw [ce_localInflation_X]; decide
    rw [qdsSemigroup_def, qdsSubSemigroup_def, ceSubGen_eq_zero_of_ne hnot, smul_zero,
      NormedSpace.exp_zero, CompletelyBoundedMap.one_apply, localInclusion_trans]
  have hTYr : localInclusion localInflation_subset
      (qdsSemigroup ceInteraction (localInflation ceLambda ceY 1) 1
        (localInclusion (subset_localInflation ceY_sub (by norm_num)) ceB)) = DB := by
    have hnot : ceLambda ∉ (localInflation ceLambda ceY 1).powerset := by
      rw [ce_localInflation_Y]; decide
    rw [qdsSemigroup_def, qdsSubSemigroup_def, ceSubGen_eq_zero_of_ne hnot, smul_zero,
      NormedSpace.exp_zero, CompletelyBoundedMap.one_apply, localInclusion_trans]
  have hTXYr : localInclusion localInflation_subset
      (qdsSemigroup ceInteraction (localInflation ceLambda (ceX ∪ ceY) 1) 1
        (localInclusion (subset_localInflation (Finset.union_subset ceX_sub ceY_sub) (by norm_num))
          (localInclusion Finset.subset_union_left ceA *
            localInclusion Finset.subset_union_right ceB))) =
      qdsSemigroup ceInteraction ceLambda 1 DAB := by
    have harg : localInclusion
        ((subset_localInflation (Finset.union_subset ceX_sub ceY_sub)
          (by norm_num : (0 : ℝ) ≤ 1)).trans localInflation_subset)
        (localInclusion Finset.subset_union_left ceA *
          localInclusion Finset.subset_union_right ceB) = DAB := by
      rw [map_mul, localInclusion_trans, localInclusion_trans]
    rw [qdsSemigroup_def, ← qdsSubSemigroup_localInclusion_of_subset ceInteraction
        localInflation_subset (fun _ hz ↦ Finset.mem_powerset.mp hz),
      localInclusion_trans, harg, ce_localInflation_XY, qdsSemigroup_def]
  have hcorr_zero : corrGen ceInteraction ceX_sub ceY_sub ceA ceB 1 1 (by norm_num) = 0 := by
    rw [corrGen_def]
    change ‖ceA‖ * ‖qdsSemigroup ceInteraction ceLambda 1 DB - _‖ +
        ‖ceB‖ * ‖qdsSemigroup ceInteraction ceLambda 1 DA - _‖ +
        ‖qdsSemigroup ceInteraction ceLambda 1 DAB - _‖ = 0
    rw [hTA, hTB, hTXr, hTYr, hTXYr, sub_self, sub_self, sub_self, norm_zero]
    ring
  rw [hG_zero, hcorr_zero, mul_zero, add_zero]
  change (0 : ℝ) < ‖ω (qdsSemigroup ceInteraction ceLambda 1 DAB) -
    ω (qdsSemigroup ceInteraction ceLambda 1 DA) *
      ω (qdsSemigroup ceInteraction ceLambda 1 DB)‖
  rw [hTA, hTB, hTAB]
  simp only [ω, pureBasisState_apply, CStarMatrix.add_apply,
    CStarMatrix.smul_apply, smul_eq_mul, hDA_val 1, hDB_val 1, hDAB_val 1, ceDiagVal, E11,
    ceStdBasis_apply, and_self, ↓reduceIte, mul_one, zero_mul, zero_add, sub_zero,
    Complex.norm_real]
  have hpos : 0 < 1 - Real.exp (-2 : ℝ) := by
    have : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at this
    exact sub_pos.mpr this
  rw [Real.norm_of_nonneg hpos.le]
  exact hpos

end Counterexample

end Papers.arxiv_2404_17577
