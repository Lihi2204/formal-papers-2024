module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod A. Afanasev, "On axial algebras
   with $3$ eigenvalues", arXiv:2410.02034, https://arxiv.org/abs/2410.02034, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.06.008.. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02034.FrobeniusForm
public import Papers.arxiv_2410_02034.TwoDimModels
public import Papers.arxiv_2410_02034.TwoGeneratedProp2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Frobenius Eigenprojection Pairings, Associator Identity, and Seress Identity (`arXiv:2410.02034`)

Formalization of Section 2 (Lemma 1, Lemma 2 `\label{assoc}`, and Statement 1 `\label{Seress}`)
of Vsevolod A. Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`), over
arbitrary fields `K` (including $\mathrm{char}\, K = 2$):
- Frobenius form pairings between $\alpha$- and $\beta$-eigenspace projections
  (`lemma_1_frobenius_eigenProj_alpha`, `lemma_1_frobenius_eigenProj_beta`).
- Associator identity helper `psiAssoc` (`psiAssoc_def`, `psiAssoc_apply`), literal disproof
  `lemma_2_literal_false` on `TwoDimBetaAlg ℚ 2 (-1)` (fixing the `-4αβ` sign flip and missing
  `α` factor in `α (α - 2β + 1) Ψ β`), repaired identity `lemma_2_repaired`, span corollary
  `lemma_2_assoc_span_cor`, and non-vacuity witness `lemma_2_witness`.
- Seress identity: literal disproof `seress_literal_false` when `eigenspace K a α = ⊥`,
  `starCondition_of_alpha_zero` (via `prop_2_repaired`), `seress_of_alpha_zero`,
  `alpha_zero_of_seress`, equivalence `seress_iff`, and witness `seress_witness` on
  `TwoDimAlphaAlg ℚ 0 3`.
-/

public section

namespace Papers.arxiv_2410_02034

open AxialAlgebra

section Lemma1

private lemma frobeniusForm_decomp_identities {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (d f : A) :
    let B := frobeniusForm hAX hStar
    let γ := B d a
    let ε := B f a
    let dα := eigenProj ha.isAxis α d
    let dβ := eigenProj ha.isAxis β d
    let fα := eigenProj ha.isAxis α f
    let fβ := eigenProj ha.isAxis β f
    B d f = γ * ε + B dα fα + B dβ fβ ∧
      B a (d * f) = γ * ε + α * B dα fα + β * B dβ fβ := by
  let B := frobeniusForm hAX hStar
  have hB : IsFrobeniusForm B := frobeniusForm_isFrobeniusForm hAX hStar
  have hγ : axisProj ha d = B d a := by
    rw [← frobeniusForm_apply_axis hAX hStar ha d, hB.isSymm.eq]
  have hε : axisProj ha f = B f a := by
    rw [← frobeniusForm_apply_axis hAX hStar ha f, hB.isSymm.eq]
  set dα := eigenProj ha.isAxis α d; set dβ := eigenProj ha.isAxis β d
  set fα := eigenProj ha.isAxis α f; set fβ := eigenProj ha.isAxis β f
  have hd : d = B d a • a + dα + dβ := by
    simpa only [hγ] using eq_axisProj_add_eigenProj_threeEigen ha d
  have hf : f = B f a • a + fα + fβ := by
    simpa only [hε] using eq_axisProj_add_eigenProj_threeEigen ha f
  have had : a * d = B d a • a + α • dα + β • dβ := by
    simpa only [hγ] using mul_eq_axisProj_add_eigenProj_threeEigen ha d
  have ha1 := ha.self_mem_eigenspace_one
  have hdα_m := eigenProj_mem_eigenspace ha.isAxis α d
  have hdβ_m := eigenProj_mem_eigenspace ha.isAxis β d
  have hfα_m := eigenProj_mem_eigenspace ha.isAxis α f
  have hfβ_m := eigenProj_mem_eigenspace ha.isAxis β f
  have haa : B a a = 1 := frobeniusForm_self hAX hStar ha
  have hafα : B a fα = 0 := frobenius_orthogonal_eigenspace hB hα1.symm ha1 hfα_m
  have hafβ : B a fβ = 0 := frobenius_orthogonal_eigenspace hB hβ1.symm ha1 hfβ_m
  have hdαa : B dα a = 0 := frobenius_orthogonal_eigenspace hB hα1 hdα_m ha1
  have hdβa : B dβ a = 0 := frobenius_orthogonal_eigenspace hB hβ1 hdβ_m ha1
  have hdαfβ : B dα fβ = 0 := frobenius_orthogonal_eigenspace hB hαβ hdα_m hfβ_m
  have hdβfα : B dβ fα = 0 := frobenius_orthogonal_eigenspace hB hαβ.symm hdβ_m hfα_m
  constructor
  · calc B d f = B (B d a • a + dα + dβ) (B f a • a + fα + fβ) := by nth_rw 1 [hd, hf]
      _ = B d a * B f a + B dα fα + B dβ fβ := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            haa, hafα, hafβ, hdαa, hdβa, hdαfβ, hdβfα]
          ring
  · calc B a (d * f) = B (a * d) f := (hB.mul_left a d f).symm
      _ = B (B d a • a + α • dα + β • dβ) (B f a • a + fα + fβ) := by rw [had]; nth_rw 1 [hf]
      _ = B d a * B f a + α * B dα fα + β * B dβ fβ := by
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            haa, hafα, hafβ, hdαa, hdβa, hdαfβ, hdβfα]
          ring

/-- Frobenius form pairing between the $\alpha$-eigenspace projections of `d` and `f` along a
primitive $\mathcal{J}(\alpha, \beta)$-axis `a` over any field `K`. -/
theorem lemma_1_frobenius_eigenProj_alpha {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (d f : A) :
    let B := frobeniusForm hAX hStar
    let γ := B d a
    let ε := B f a
    B (eigenProj ha.isAxis α d) (eigenProj ha.isAxis α f) =
      (γ * ε * (β - 1) - β * B d f + B a (d * f)) / (α - β) := by
  obtain ⟨h1, h2⟩ := frobeniusForm_decomp_identities hAX hStar ha d f
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  rw [eq_div_iff hne]
  linear_combination β * h1 - h2

/-- Frobenius form pairing between the $\beta$-eigenspace projections of `d` and `f` along a
primitive $\mathcal{J}(\alpha, \beta)$-axis `a` over any field `K`. -/
theorem lemma_1_frobenius_eigenProj_beta {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (d f : A) :
    let B := frobeniusForm hAX hStar
    let γ := B d a
    let ε := B f a
    B (eigenProj ha.isAxis β d) (eigenProj ha.isAxis β f) =
      -((γ * ε * (α - 1) - α * B d f + B a (d * f)) / (α - β)) := by
  obtain ⟨h1, h2⟩ := frobeniusForm_decomp_identities hAX hStar ha d f
  have hne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  dsimp only
  rw [← neg_div, eq_div_iff hne]
  linear_combination h2 - α * h1

end Lemma1

section Lemma2

/-- Auxiliary scalar function
$\Psi(t) = \frac{(d,a)(f,a)(t - 1) - t(d, f) + (a, df)}{\alpha - \beta}$
appearing in the associator identity along a primitive $\mathcal{J}(\alpha, \beta)$-axis `a`. -/
noncomputable def psiAssoc {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (a d f : A) (t : K) : K :=
  let B := frobeniusForm hAX hStar
  (B d a * B f a * (t - 1) - t * B d f + B a (d * f)) / (α - β)

/-- Function-level unfolding of `psiAssoc`. -/
theorem psiAssoc_def {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (a d f : A) :
    psiAssoc hAX hStar a d f = fun t ↦
      let B := frobeniusForm hAX hStar
      (B d a * B f a * (t - 1) - t * B d f + B a (d * f)) / (α - β) := by
  funext t; rw [psiAssoc]

/-- Pointwise evaluation of `psiAssoc`. -/
@[simp]
theorem psiAssoc_apply {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (a d f : A) (t : K) :
    psiAssoc hAX hStar a d f t =
      let B := frobeniusForm hAX hStar
      (B d a * B f a * (t - 1) - t * B d f + B a (d * f)) / (α - β) := by
  rw [psiAssoc]

private lemma twoDimBeta_2_neg1_data :
    let h21 : (2 : ℚ) ≠ 1 := by norm_num
    let hm11 : (-1 : ℚ) ≠ 1 := by norm_num
    let h2m1 : (2 : ℚ) ≠ -1 := by norm_num
    let X : Set (TwoDimBetaAlg ℚ 2 (-1)) := {TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB}
    ∃ (hAX : IsPrimitiveAxialAlgebra ℚ (threeEigenFusionLaw 2 (-1) h21 hm11 h2m1).toFusionLaw X)
      (hStar : StarCondition (TwoDimBetaAlg ℚ 2 (-1)) 2 (-1) h21 hm11 h2m1),
      let ha := hAX.isPrimitiveAxis (Set.mem_insert TwoDimAlphaAlg.axisA _)
      let B := frobeniusForm hAX hStar
      eigenspace ℚ (TwoDimAlphaAlg.axisA : TwoDimBetaAlg ℚ 2 (-1)) 2 = ⊥ ∧
      eigenProj ha.isAxis 2 TwoDimAlphaAlg.axisB *
          eigenProj ha.isAxis 2 TwoDimAlphaAlg.axisB ∈
        eigenspace ℚ (TwoDimAlphaAlg.axisA : TwoDimBetaAlg ℚ 2 (-1)) 1 ∧
      B TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisA = (-1 / 2 : ℚ) ∧
      B TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB = 1 ∧
      B TwoDimAlphaAlg.axisA (TwoDimAlphaAlg.axisB * TwoDimAlphaAlg.axisB) = (-1 / 2 : ℚ) ∧
      psiAssoc hAX hStar TwoDimAlphaAlg.axisA TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB 2 =
        (-3 / 4 : ℚ) ∧
      psiAssoc hAX hStar TwoDimAlphaAlg.axisA TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB (-1) =
        0 := by
  have h21 : (2 : ℚ) ≠ 1 := by norm_num
  have hm11 : (-1 : ℚ) ≠ 1 := by norm_num
  have h2m1 : (2 : ℚ) ≠ -1 := by norm_num
  obtain ⟨hAX, hStar, -, -⟩ := prop_4_converse_beta (K := ℚ) h21 hm11 h2m1 (Or.inl rfl)
  have ha := hAX.isPrimitiveAxis (Set.mem_insert TwoDimAlphaAlg.axisA _)
  have hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem TwoDimAlphaAlg.axisA rfl)
  obtain ⟨_, _, he2, hvm⟩ := TwoDimAlphaAlg.axisA_eigenspaces (K := ℚ) hm11 h21 h2m1.symm
  have hproj : axisProj ha (TwoDimAlphaAlg.axisB : TwoDimBetaAlg ℚ 2 (-1)) = (-1 / 2 : ℚ) := by
    apply axisProj_eq_of_sub_smul_mem ha
    have hsub : (TwoDimAlphaAlg.axisB : TwoDimBetaAlg ℚ 2 (-1)) -
        (-1 / 2 : ℚ) • TwoDimAlphaAlg.axisA =
          (-1 / 2 : ℚ) • (⟨-1, -2⟩ : TwoDimBetaAlg ℚ 2 (-1)) := by
      ext <;> simp
    rw [hsub, threeEigenFusionLaw_carrier]
    have hvm' : (⟨-1, -2⟩ : TwoDimBetaAlg ℚ 2 (-1)) ∈
        eigenspace ℚ (TwoDimAlphaAlg.axisA : TwoDimBetaAlg ℚ 2 (-1)) (-1) := by
      simpa [show (-1 - 1 : ℚ) = -2 by norm_num] using hvm
    exact mem_eigenspaceSum_of_mem ℚ (μ := -1) (by simp [hm11])
      (Submodule.smul_mem _ _ hvm')
  have hd2 : eigenProj ha.isAxis 2 (TwoDimAlphaAlg.axisB : TwoDimBetaAlg ℚ 2 (-1)) = 0 := by
    have hm := eigenProj_mem_eigenspace ha.isAxis 2 (TwoDimAlphaAlg.axisB : TwoDimBetaAlg ℚ 2 (-1))
    rwa [he2, Submodule.mem_bot] at hm
  have hba : frobeniusForm hAX hStar TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisA = (-1 / 2 : ℚ) := by
    rw [(frobeniusForm_isFrobeniusForm hAX hStar).isSymm.eq,
      frobeniusForm_apply_axis hAX hStar ha, hproj]
  have hbb : frobeniusForm hAX hStar TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB = 1 :=
    frobeniusForm_self hAX hStar hb
  have habb :
      frobeniusForm hAX hStar TwoDimAlphaAlg.axisA
        (TwoDimAlphaAlg.axisB * TwoDimAlphaAlg.axisB) = (-1 / 2 : ℚ) := by
    rw [hb.mul_self, (frobeniusForm_isFrobeniusForm hAX hStar).isSymm.eq, hba]
  refine ⟨hAX, hStar, he2, ?_, hba, hbb, habb, ?_, ?_⟩
  · rw [hd2, mul_zero]; exact Submodule.zero_mem _
  · simp only [psiAssoc_apply, hba, hbb, habb]; norm_num
  · simp only [psiAssoc_apply, hba, hbb, habb]; norm_num

/-- Literal disproof of the printed associator identity: the published statement flips the sign of
$4 \alpha \beta$ in the $(d, a)(f, a) a$ coefficient and omits the leading factor $\alpha$ on
$(\alpha - 2\beta + 1)\Psi(\beta) a$, which fails on `TwoDimBetaAlg ℚ 2 (-1)` with `a = axisA` and
`d = f = axisB`. -/
theorem lemma_2_literal_false :
    ¬ (∀ (K A : Type) [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
      (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A)
      (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
      (hStar : StarCondition A α β hα1 hβ1 hαβ) (a d f : A)
      (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a),
      eigenProj ha.isAxis α d * eigenProj ha.isAxis α f ∈ eigenspace K a 1 →
      let B := frobeniusForm hAX hStar
      let γ := B d a
      let ε := B f a
      let Ψ := psiAssoc hAX hStar a d f
      a * (d * f) + d * (a * f) + f * (d * a) =
        (α + 2 * β) • (d * f) +
        γ • ((1 + α) • (a * f) - (2 * α * β) • f) +
        ε • ((1 + α) • (a * d) - (2 * α * β) • d) +
        ((1 - 3 * α - 2 * β - 4 * α * β) * γ * ε +
          (α - 2 * β + 1) * Ψ β - β * (1 - α) * Ψ α) • a) := by
  intro h
  obtain ⟨hAX, hStar, -, hdαfα, hba, -, -, hΨα, hΨβ⟩ := twoDimBeta_2_neg1_data
  have h21 : (2 : ℚ) ≠ 1 := by norm_num
  have hm11 : (-1 : ℚ) ≠ 1 := by norm_num
  have h2m1 : (2 : ℚ) ≠ -1 := by norm_num
  have ha := hAX.isPrimitiveAxis (Set.mem_insert TwoDimAlphaAlg.axisA _)
  have heq := h ℚ (TwoDimBetaAlg ℚ 2 (-1)) 2 (-1) h21 hm11 h2m1
    {TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} hAX hStar
    TwoDimAlphaAlg.axisA TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB ha hdαfα
  have hc0 := congrArg TwoDimAlphaAlg.c0 heq
  simp only [TwoDimAlphaAlg.add_c0, TwoDimAlphaAlg.sub_c0, TwoDimAlphaAlg.smul_c0,
    TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.axisA_c0, TwoDimAlphaAlg.axisA_c1,
    TwoDimAlphaAlg.axisB_c0, TwoDimAlphaAlg.axisB_c1, smul_eq_mul, hba, hΨα, hΨβ] at hc0
  norm_num at hc0

/-- Repaired associator identity along a primitive $\mathcal{J}(\alpha, \beta)$-axis `a` over any
field `K`: when `eigenProj ha.isAxis α d * eigenProj ha.isAxis α f ∈ eigenspace K a 1`, the sum
$a(df) + d(af) + f(da)$ expands explicitly in terms of $d f$, $a f$, $f$, $a d$, $d$, and $a$. -/
theorem lemma_2_repaired {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (d f : A)
    (hα_prod : eigenProj ha.isAxis α d * eigenProj ha.isAxis α f ∈ eigenspace K a 1) :
    let B := frobeniusForm hAX hStar
    let γ := B d a
    let ε := B f a
    let Ψ := psiAssoc hAX hStar a d f
    a * (d * f) + d * (a * f) + f * (d * a) =
      (α + 2 * β) • (d * f) +
      γ • ((1 + α) • (a * f) - (2 * α * β) • f) +
      ε • ((1 + α) • (a * d) - (2 * α * β) • d) +
      ((1 - 3 * α - 2 * β + 4 * α * β) * γ * ε +
        α * (α - 2 * β + 1) * Ψ β - β * (1 - α) * Ψ α) • a := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  let B := frobeniusForm hAX hStar
  have hB : IsFrobeniusForm B := frobeniusForm_isFrobeniusForm hAX hStar
  set γ := B d a; set ε := B f a
  set dα := eigenProj ha.isAxis α d; set dβ := eigenProj ha.isAxis β d
  set fα := eigenProj ha.isAxis α f; set fβ := eigenProj ha.isAxis β f
  have hγ : axisProj ha d = γ := by rw [← frobeniusForm_apply_axis hAX hStar ha d, hB.isSymm.eq]
  have hε : axisProj ha f = ε := by rw [← frobeniusForm_apply_axis hAX hStar ha f, hB.isSymm.eq]
  have hd : d = γ • a + dα + dβ := by
    simpa only [hγ] using eq_axisProj_add_eigenProj_threeEigen ha d
  have hf : f = ε • a + fα + fβ := by
    simpa only [hε] using eq_axisProj_add_eigenProj_threeEigen ha f
  have had : a * d = γ • a + α • dα + β • dβ := by
    simpa only [hγ] using mul_eq_axisProj_add_eigenProj_threeEigen ha d
  have haf : a * f = ε • a + α • fα + β • fβ := by
    simpa only [hε] using mul_eq_axisProj_add_eigenProj_threeEigen ha f
  have hadα : a * dα = α • dα := (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace ha.isAxis α d)
  have hadβ : a * dβ = β • dβ := (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace ha.isAxis β d)
  have hafα : a * fα = α • fα := (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace ha.isAxis α f)
  have hafβ : a * fβ = β • fβ := (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace ha.isAxis β f)
  have hdαa : dα * a = α • dα := mul_comm dα a ▸ hadα
  have hdβa : dβ * a = β • dβ := mul_comm dβ a ▸ hadβ
  have hfαa : fα * a = α • fα := mul_comm fα a ▸ hafα
  have hfβa : fβ * a = β • fβ := mul_comm fβ a ▸ hafβ
  have hdf : d * f = (γ * ε) • a + (α * γ) • fα + (α * ε) • dα + (β * γ) • fβ +
      (β * ε) • dβ + dα * fα + dα * fβ + dβ * fα + dβ * fβ := by
    nth_rw 1 [hd, hf]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self,
      hafα, hafβ, hdαa, hdβa, smul_smul]
    module
  have hdαfα_eq : dα * fα = (α * psiAssoc hAX hStar a d f β) • a := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (ha.eigenspace_one ▸ hα_prod)
    have hr_val : r = α * psiAssoc hAX hStar a d f β := by
      calc r = r * B a a := by rw [frobeniusForm_self hAX hStar ha, mul_one]
        _ = B a (r • a) := by rw [map_smul, smul_eq_mul]
        _ = B a (dα * fα) := by rw [hr]
        _ = B (a * dα) fα := (hB.mul_left a dα fα).symm
        _ = α * B dα fα := by rw [hadα, LinearMap.map_smul₂, smul_eq_mul]
        _ = α * psiAssoc hAX hStar a d f β := by
            rw [lemma_1_frobenius_eigenProj_alpha hAX hStar ha d f, psiAssoc_apply]
    rw [← hr, hr_val]
  have ha_dαfα : a * (dα * fα) = dα * fα := by
    simpa only [one_smul] using (mem_eigenspace_iff K).mp hα_prod
  have ha_dαfβ : a * (dα * fβ) = β • (dα * fβ) := by
    have hm : dα * fβ ∈ eigenspace K a β := by
      simpa only [threeEigenFusionLaw_star_alpha_beta, eigenspaceSum_singleton] using
        ha.mul_mem_eigenspaceSum (by simp) (by simp)
          (eigenProj_mem_eigenspace ha.isAxis α d) (eigenProj_mem_eigenspace ha.isAxis β f)
    exact (mem_eigenspace_iff K).mp hm
  have ha_dβfα : a * (dβ * fα) = β • (dβ * fα) := by
    have hm : dβ * fα ∈ eigenspace K a β := by
      simpa only [threeEigenFusionLaw_star_beta_alpha, eigenspaceSum_singleton] using
        ha.mul_mem_eigenspaceSum (by simp) (by simp)
          (eigenProj_mem_eigenspace ha.isAxis β d) (eigenProj_mem_eigenspace ha.isAxis α f)
    exact (mem_eigenspace_iff K).mp hm
  have ha_dβfβ : a * (dβ * fβ) =
      (-(β * (1 - α) * psiAssoc hAX hStar a d f α)) • a + α • (dβ * fβ) := by
    have hm : dβ * fβ ∈ eigenspace K a 1 ⊔ eigenspace K a α := by
      simpa only [threeEigenFusionLaw_star_beta_beta, eigenspaceSum_insert,
        eigenspaceSum_singleton] using ha.mul_mem_eigenspaceSum (by simp) (by simp)
        (eigenProj_mem_eigenspace ha.isAxis β d) (eigenProj_mem_eigenspace ha.isAxis β f)
    obtain ⟨u₁, hu₁, uα, huα, hsum⟩ := Submodule.mem_sup.mp hm
    have hβ_zero : eigenProj ha.isAxis β (dβ * fβ) = 0 := by
      rw [← hsum, map_add, eigenProj_eq_zero_of_mem_other ha.isAxis (by simp) hβ1 hu₁,
        eigenProj_eq_zero_of_mem_other ha.isAxis (by simp) hαβ.symm huα, add_zero]
    have hproj_val : axisProj ha (dβ * fβ) = -(β * psiAssoc hAX hStar a d f α) := by
      calc axisProj ha (dβ * fβ) = B a (dβ * fβ) := (frobeniusForm_apply_axis hAX hStar ha _).symm
        _ = B (a * dβ) fβ := (hB.mul_left a dβ fβ).symm
        _ = β * B dβ fβ := by rw [hadβ, LinearMap.map_smul₂, smul_eq_mul]
        _ = -(β * psiAssoc hAX hStar a d f α) := by
            rw [lemma_1_frobenius_eigenProj_beta hAX hStar ha d f, psiAssoc_apply]; ring
    rw [mul_of_eigenProj_beta_eq_zero ha hβ_zero, hproj_val]
    congr 2; ring
  have ha_df : a * (d * f) = (γ * ε) • a + (α ^ 2 * γ) • fα + (α ^ 2 * ε) • dα +
      (β ^ 2 * γ) • fβ + (β ^ 2 * ε) • dβ + dα * fα + β • (dα * fβ) + β • (dβ * fα) +
      a * (dβ * fβ) := by
    nth_rw 1 [hdf]
    simp only [mul_add, mul_smul_comm, ha.mul_self, hafα, hadα, hafβ, hadβ, ha_dαfα, ha_dαfβ,
      ha_dβfα, smul_smul]
    module
  have hd_af : d * (a * f) = (γ * ε) • a + (α ^ 2 * γ) • fα + (β ^ 2 * γ) • fβ +
      (α * ε) • dα + (β * ε) • dβ + α • (dα * fα) + β • (dα * fβ) + α • (dβ * fα) +
      β • (dβ * fβ) := by
    nth_rw 1 [hd, haf]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self, hafα, hafβ,
      hdαa, hdβa, smul_smul]
    module
  have hf_da : f * (d * a) = (γ * ε) • a + (α ^ 2 * ε) • dα + (β ^ 2 * ε) • dβ +
      (α * γ) • fα + (β * γ) • fβ + α • (dα * fα) + β • (dβ * fα) + α • (dα * fβ) +
      β • (dβ * fβ) := by
    rw [mul_comm d a]
    nth_rw 1 [hf, had]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self, hadα, hadβ,
      hfαa, hfβa, mul_comm fα dα, mul_comm fβ dα, mul_comm fα dβ, mul_comm fβ dβ, smul_smul]
    module
  dsimp only
  rw [ha_df, hd_af, hf_da, ha_dβfβ, hdf, haf, had, hdαfα_eq,
    show (2 * α * β) • f = (2 * α * β) • (ε • a + fα + fβ) by nth_rw 1 [hf],
    show (2 * α * β) • d = (2 * α * β) • (γ • a + dα + dβ) by nth_rw 1 [hd]]
  module

/-- Span corollary of the associator identity: under the hypotheses of the associator identity,
$a(df) + d(af) + f(da)$ lies in $\mathrm{span}_K\{a, d, f, ad, af, df\}$. -/
theorem lemma_2_assoc_span_cor {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) {a : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a) (d f : A)
    (hα_prod : eigenProj ha.isAxis α d * eigenProj ha.isAxis α f ∈ eigenspace K a 1) :
    a * (d * f) + d * (a * f) + f * (d * a) ∈
      Submodule.span K ({a, d, f, a * d, a * f, d * f} : Set A) := by
  rw [lemma_2_repaired hAX hStar ha d f hα_prod]
  set S := Submodule.span K ({a, d, f, a * d, a * f, d * f} : Set A)
  have haS : a ∈ S := Submodule.subset_span (by simp)
  have hdS : d ∈ S := Submodule.subset_span (by simp)
  have hfS : f ∈ S := Submodule.subset_span (by simp)
  have hadS : a * d ∈ S := Submodule.subset_span (by simp)
  have hafS : a * f ∈ S := Submodule.subset_span (by simp)
  have hdfS : d * f ∈ S := Submodule.subset_span (by simp)
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hdfS)
    (S.smul_mem _ (S.sub_mem (S.smul_mem _ hafS) (S.smul_mem _ hfS))))
    (S.smul_mem _ (S.sub_mem (S.smul_mem _ hadS) (S.smul_mem _ hdS))))
    (S.smul_mem _ haS)

/-- Non-vacuity witness for the repaired associator identity on `TwoDimBetaAlg ℚ 2 (-1)` with
`a = axisA` and `d = f = axisB`. -/
theorem lemma_2_witness :
    ∃ (A : Type) (_ : NonUnitalNonAssocCommRing A) (_ : Module ℚ A) (_ : SMulCommClass ℚ A A)
      (α β : ℚ) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A)
      (hAX : IsPrimitiveAxialAlgebra ℚ (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
      (hStar : StarCondition A α β hα1 hβ1 hαβ) (a d f : A)
      (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a),
      X.Nonempty ∧
      eigenProj ha.isAxis α d * eigenProj ha.isAxis α f ∈ eigenspace ℚ a 1 ∧
      let B := frobeniusForm hAX hStar
      let γ := B d a
      let ε := B f a
      let Ψ := psiAssoc hAX hStar a d f
      a * (d * f) + d * (a * f) + f * (d * a) =
        (α + 2 * β) • (d * f) +
        γ • ((1 + α) • (a * f) - (2 * α * β) • f) +
        ε • ((1 + α) • (a * d) - (2 * α * β) • d) +
        ((1 - 3 * α - 2 * β + 4 * α * β) * γ * ε +
          α * (α - 2 * β + 1) * Ψ β - β * (1 - α) * Ψ α) • a := by
  have h21 : (2 : ℚ) ≠ 1 := by norm_num
  have hm11 : (-1 : ℚ) ≠ 1 := by norm_num
  have h2m1 : (2 : ℚ) ≠ -1 := by norm_num
  obtain ⟨hAX, hStar, -, hdαfα, -, -, -, -, -⟩ := twoDimBeta_2_neg1_data
  have ha := hAX.isPrimitiveAxis (Set.mem_insert TwoDimAlphaAlg.axisA _)
  exact ⟨TwoDimBetaAlg ℚ 2 (-1), inferInstance, inferInstance, inferInstance, 2, (-1),
    h21, hm11, h2m1, {TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB}, hAX, hStar,
    TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB, TwoDimAlphaAlg.axisB, ha,
    ⟨TwoDimAlphaAlg.axisA, Set.mem_insert _ _⟩, hdαfα,
    lemma_2_repaired hAX hStar ha TwoDimAlphaAlg.axisB TwoDimAlphaAlg.axisB hdαfα⟩

end Lemma2

section SeressIdentity

/-- Literal disproof of the forward Seress implication when the $\alpha$-eigenspace is trivial:
on `TwoDimBetaAlg ℚ 2 (-1)` with `a = axisA`, `eigenspace ℚ a 2 = ⊥`, so every
`y ∈ eigenspace ℚ a 1 ⊔ eigenspace ℚ a 2` is a scalar multiple of `a` and hence associates with
`a` and every `x`, even though `α = 2 ≠ 0`. -/
theorem seress_literal_false :
    ¬ (∀ (K A : Type) [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
      (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A),
      IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X →
      StarCondition A α β hα1 hβ1 hαβ → ∀ a : A,
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a →
      (∀ y ∈ eigenspace K a 1 ⊔ eigenspace K a α, ∀ x : A, a * (x * y) = (a * x) * y) →
        α = 0) := by
  intro h
  have h21 : (2 : ℚ) ≠ 1 := by norm_num
  have hm11 : (-1 : ℚ) ≠ 1 := by norm_num
  have h2m1 : (2 : ℚ) ≠ -1 := by norm_num
  obtain ⟨hAX, hStar, he2, -, -, -, -, -, -⟩ := twoDimBeta_2_neg1_data
  have ha := hAX.isPrimitiveAxis (Set.mem_insert TwoDimAlphaAlg.axisA _)
  have h20 : (2 : ℚ) = 0 := h ℚ (TwoDimBetaAlg ℚ 2 (-1)) 2 (-1) h21 hm11 h2m1
    {TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} hAX hStar TwoDimAlphaAlg.axisA ha fun y hy x ↦ by
      rw [he2, sup_bot_eq, ha.eigenspace_one, Submodule.mem_span_singleton] at hy
      rcases hy with ⟨r, rfl⟩
      calc TwoDimAlphaAlg.axisA * (x * (r • TwoDimAlphaAlg.axisA))
          = r • (TwoDimAlphaAlg.axisA * (x * TwoDimAlphaAlg.axisA)) := by
            rw [mul_smul_comm, mul_smul_comm]
        _ = r • ((TwoDimAlphaAlg.axisA * x) * TwoDimAlphaAlg.axisA) := by
            rw [mul_comm x TwoDimAlphaAlg.axisA,
              mul_comm TwoDimAlphaAlg.axisA (TwoDimAlphaAlg.axisA * x)]
        _ = (TwoDimAlphaAlg.axisA * x) * (r • TwoDimAlphaAlg.axisA) :=
            (mul_smul_comm r (TwoDimAlphaAlg.axisA * x) TwoDimAlphaAlg.axisA).symm
  norm_num at h20

/-- Over any field `K` (including $\mathrm{char}\, K = 2$), every primitive
$\mathcal{J}(0, \beta)$-axial algebra satisfies `StarCondition`. -/
theorem starCondition_of_alpha_zero {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {β : K} {hβ1 : β ≠ 1} {h0β : (0 : K) ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K
      (threeEigenFusionLaw (0 : K) β zero_ne_one hβ1 h0β).toFusionLaw X) :
    StarCondition A 0 β zero_ne_one hβ1 h0β := by
  rw [starCondition_iff]
  intro a b ha hb
  by_cases hli : LinearIndependent K ![a, b]
  · rcases prop_2_repaired hAX ha hb hli with h1 | ⟨_, hrel, _⟩
    · have hsub : (axisProj hb a - axisProj ha b) • b = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hb.ne_zero)).symm
    · exfalso
      simp only [mul_zero, zero_mul] at hrel
      exact hβ1 (by linear_combination hrel)
  · rw [LinearIndependent.pair_iff] at hli
    push Not at hli
    obtain ⟨s, t, hsum, hne⟩ := hli
    have ht0 : t ≠ 0 := fun ht ↦ by
      have hs0 : s ≠ 0 := fun hs ↦ hne hs ht
      rw [ht, zero_smul, add_zero] at hsum
      exact ha.ne_zero ((smul_eq_zero.mp hsum).resolve_left hs0)
    set r := -(t⁻¹ * s)
    have hb_eq : b = r • a := by
      have htb : t • b = -(s • a) := eq_neg_of_add_eq_zero_right hsum
      have := congrArg (t⁻¹ • ·) htb
      rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_neg, smul_smul, ← neg_smul] at this
    have hr0 : r ≠ 0 := fun hr ↦ hb.ne_zero (by rw [hb_eq, hr, zero_smul])
    have hr_sq : r * r = r := by
      let _ : IsScalarTower K A A := isScalarTower_comm
      have hmul : (r * r - r) • a = 0 := by
        calc (r * r - r) • a = (r • a) * (r • a) - r • a := by
              rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul, sub_smul]
          _ = b * b - b := by rw [hb_eq]
          _ = 0 := by rw [hb.mul_self, sub_self]
      linear_combination (smul_eq_zero.mp hmul).resolve_right ha.ne_zero
    have hr1 : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hr_sq : r * (r - 1) = 0)).resolve_left hr0)
    have hba : b = a := by rw [hb_eq, hr1, one_smul]
    subst hba
    simp only [axisProj_self]

/-- Backward Seress implication over any field `K` (including $\mathrm{char}\, K = 2$): for any
primitive $\mathcal{J}(0, \beta)$-axial algebra and primitive axis `a`, every
`y ∈ eigenspace K a 1 ⊔ eigenspace K a 0` satisfies $a(xy) = (ax)y$ for all `x : A`. -/
theorem seress_of_alpha_zero {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {β : K} {hβ1 : β ≠ 1} {h0β : (0 : K) ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K
      (threeEigenFusionLaw (0 : K) β zero_ne_one hβ1 h0β).toFusionLaw X)
    {a : A} (ha : IsPrimitiveAxis
      (threeEigenFusionLaw (0 : K) β zero_ne_one hβ1 h0β).toFusionLaw a) :
    ∀ y ∈ eigenspace K a 1 ⊔ eigenspace K a 0, ∀ x : A, a * (x * y) = (a * x) * y := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have hStar := starCondition_of_alpha_zero hAX
  let B := frobeniusForm hAX hStar
  have hB : IsFrobeniusForm B := frobeniusForm_isFrobeniusForm hAX hStar
  have h_one : ∀ {y₁ : A}, y₁ ∈ eigenspace K a 1 → ∀ x : A, a * (x * y₁) = (a * x) * y₁ := by
    intro y₁ hy₁ x
    rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hy₁
    rcases hy₁ with ⟨r, rfl⟩
    calc a * (x * (r • a)) = r • (a * (x * a)) := by rw [mul_smul_comm, mul_smul_comm]
      _ = r • ((a * x) * a) := by rw [mul_comm x a, mul_comm a (a * x)]
      _ = (a * x) * (r • a) := (mul_smul_comm r (a * x) a).symm
  have h_zero : ∀ {y₀ : A}, y₀ ∈ eigenspace K a 0 → ∀ x : A, a * (x * y₀) = (a * x) * y₀ := by
    intro y₀ hy₀ x
    have hay₀ : a * y₀ = 0 := by simpa only [zero_smul] using (mem_eigenspace_iff K).mp hy₀
    refine eigenspaceSum_induction K (motive := fun z ↦ a * (z * y₀) = (a * z) * y₀)
      (ha.eigenspaceSum_eq_top ▸ Submodule.mem_top) (fun μ hμ z hz ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, h₁, h₂])
    simp only [threeEigenFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl | hμβ
    · rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩
      rw [smul_mul_assoc, hay₀, smul_zero, mul_zero, mul_smul_comm, ha.mul_self, smul_mul_assoc,
        hay₀, smul_zero]
    · have haz : a * z = 0 := by simpa only [zero_smul] using (mem_eigenspace_iff K).mp hz
      have hzy_mem : z * y₀ ∈ eigenspace K a 1 ⊔ eigenspace K a 0 := by
        simpa only [threeEigenFusionLaw_star_alpha_alpha, eigenspaceSum_insert,
          eigenspaceSum_singleton] using ha.mul_mem_eigenspaceSum (by simp) (by simp) hz hy₀
      obtain ⟨u₁, hu₁, u₀, hu₀, hzy_eq⟩ := Submodule.mem_sup.mp hzy_mem
      rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hu₁
      rcases hu₁ with ⟨r, rfl⟩
      have hr : r = 0 := by
        have hBu₀ : B a u₀ = 0 :=
          frobenius_orthogonal_eigenspace hB zero_ne_one.symm ha.self_mem_eigenspace_one hu₀
        calc r = r * B a a + B a u₀ := by
                rw [frobeniusForm_self hAX hStar ha, mul_one, hBu₀, add_zero]
          _ = B a (r • a + u₀) := by simp only [map_add, map_smul, smul_eq_mul]
          _ = B a (z * y₀) := by rw [hzy_eq]
          _ = B (a * z) y₀ := (hB.mul_left a z y₀).symm
          _ = 0 := by rw [haz, map_zero, LinearMap.zero_apply]
      have hau₀ : a * u₀ = 0 := by simpa only [zero_smul] using (mem_eigenspace_iff K).mp hu₀
      rw [← hzy_eq, hr, zero_smul, zero_add, hau₀, haz, zero_mul]
    · rw [hμβ] at hz
      have hzy_mem : z * y₀ ∈ eigenspace K a β := by
        simpa only [threeEigenFusionLaw_star_beta_alpha, eigenspaceSum_singleton] using
          ha.mul_mem_eigenspaceSum (by simp) (by simp) hz hy₀
      rw [(mem_eigenspace_iff K).mp hzy_mem, (mem_eigenspace_iff K).mp hz, smul_mul_assoc]
  intro y hy x
  obtain ⟨y₁, hy₁, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp hy
  rw [mul_add, mul_add, mul_add, h_one hy₁ x, h_zero hy₀ x]

/-- Forward Seress implication: if `eigenspace K a α ≠ ⊥` and every element of
`eigenspace K a 1 ⊔ eigenspace K a α` satisfies $a(xy) = (ax)y$ for all `x : A`, then `α = 0`. -/
theorem alpha_zero_of_seress {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hne : eigenspace K a α ≠ ⊥)
    (hser : ∀ y ∈ eigenspace K a 1 ⊔ eigenspace K a α, ∀ x : A, a * (x * y) = (a * x) * y) :
    α = 0 := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hid := hser y (Submodule.mem_sup_right hy) a
  have hay : a * y = α • y := (mem_eigenspace_iff K).mp hy
  rw [hay, mul_smul_comm, hay, ha.mul_self, hay, smul_smul] at hid
  have hsc : (α * (α - 1)) • y = 0 := by
    calc (α * (α - 1)) • y = (α * α) • y - α • y := by rw [mul_sub, mul_one, sub_smul]
      _ = 0 := by rw [hid, sub_self]
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hsc).resolve_right hy0)).resolve_right
    (sub_ne_zero.mpr hα1)

/-- Repaired Seress identity equivalence: in a primitive $\mathcal{J}(\alpha, \beta)$-axial algebra
with nontrivial $\alpha$-eigenspace $A_\alpha(a) \ne \bot$, $a(xy) = (ax)y$ holds for all
$y \in A_1(a) \oplus A_\alpha(a)$ and $x \in A$ if and only if $\alpha = 0$. -/
theorem seress_iff {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
    [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    {a : A} (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hne : eigenspace K a α ≠ ⊥) :
    (∀ y ∈ eigenspace K a 1 ⊔ eigenspace K a α, ∀ x : A, a * (x * y) = (a * x) * y) ↔ α = 0 :=
  ⟨alpha_zero_of_seress ha hne, fun hα0 ↦ by subst hα0; exact seress_of_alpha_zero hAX ha⟩

/-- Unconditional non-vacuity witness for the Seress identity on `TwoDimAlphaAlg ℚ 0 3` with
`a = axisA` and `A₀(a) ≠ ⊥`. -/
theorem seress_witness :
    ∃ (A : Type) (_ : NonUnitalNonAssocCommRing A) (_ : Module ℚ A) (_ : SMulCommClass ℚ A A)
      (α β : ℚ) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A)
      (a : A),
      IsPrimitiveAxialAlgebra ℚ (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X ∧
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a ∧
      eigenspace ℚ a α ≠ ⊥ ∧
      (∀ y ∈ eigenspace ℚ a 1 ⊔ eigenspace ℚ a α, ∀ x : A, a * (x * y) = (a * x) * y) ∧
      α = 0 := by
  have h01 : (0 : ℚ) ≠ 1 := zero_ne_one
  have h31 : (3 : ℚ) ≠ 1 := by norm_num
  have h03 : (0 : ℚ) ≠ 3 := by norm_num
  have hAX := TwoDimAlphaAlg.isPrimitiveAxialAlgebra (K := ℚ) h01 h31 h03
  have ha := TwoDimAlphaAlg.isPrimitiveAxis_axisA (K := ℚ) h01 h31 h03
  obtain ⟨_, _, _, hvm⟩ := TwoDimAlphaAlg.axisA_eigenspaces (K := ℚ) h01 h31 h03
  have hne : eigenspace ℚ (TwoDimAlphaAlg.axisA : TwoDimAlphaAlg ℚ 0 3) 0 ≠ ⊥ := by
    intro hbot
    have h0 : (⟨0, 0 - 1⟩ : TwoDimAlphaAlg ℚ 0 3) = 0 := by
      rw [← Submodule.mem_bot (R := ℚ), ← hbot]; exact hvm
    have h1 := congrArg TwoDimAlphaAlg.c1 h0
    norm_num at h1
  exact ⟨TwoDimAlphaAlg ℚ 0 3, inferInstance, inferInstance, inferInstance, 0, 3,
    h01, h31, h03, {TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB}, TwoDimAlphaAlg.axisA,
    hAX, ha, hne, seress_of_alpha_zero hAX ha, rfl⟩

end SeressIdentity

end Papers.arxiv_2410_02034
